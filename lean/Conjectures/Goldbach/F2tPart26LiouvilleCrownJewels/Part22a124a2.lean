import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part2DoubleFrobenius
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part45Bridge
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part16EndToEndFullSpaceChowla
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17aPolyStratificationAndCounting
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17bDoubleFrobeniusLocalPhase
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17cDoubleFrobeniusGlobalBridge
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part17fGlobalPhaseClosure
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part18c19a
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part20a1OddLocalization
import Mathlib.LinearAlgebra.Dimension.Finrank
import Conjectures.Goldbach.F2tPart26LiouvilleCrownJewels.Part24a125b1

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part22a1HypercubeLocalChar + Part24a2GenKPlusOneWalsh) for the Goldbach proof bundle.

section Merged_Part22a1HypercubeLocalChar

namespace Char2Chowla.Part22a1

open Polynomial Finset

section IteratedFrobenius

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

omit [Fintype E] in
theorem two_eq_zero_E : (2 : E) = 0 := by
  exact_mod_cast CharP.cast_eq_zero E 2

omit [Fintype E] in
theorem add_self_E (x : E) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype E] in
theorem add_eq_zero_iff_E (a b : E) : a + b = 0 ↔ a = b :=
  Char2Chowla.Part17b.add_eq_zero_iff_eq a b

omit [Fintype E] in
theorem add_pow_two_pow (k : ℕ) (a b : E) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

omit [Fintype E] in
theorem sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

noncomputable def rt2Pow : ℕ → E → E
  | 0, x => x
  | k + 1, x => Char2Chowla.Part19a.rt2 (rt2Pow k x)

theorem rt2Pow_zero (x : E) : rt2Pow 0 x = x := rfl

theorem rt2Pow_succ (k : ℕ) (x : E) :
    rt2Pow (k + 1) x = Char2Chowla.Part19a.rt2 (rt2Pow k x) := rfl

theorem rt2Pow_pow_two_pow (k : ℕ) (x : E) : (rt2Pow k x) ^ (2 ^ k) = x := by
  induction k with
  | zero => simp [rt2Pow]
  | succ k ih =>
    rw [rt2Pow_succ, pow_succ', pow_mul, Char2Chowla.Part19a.rt2_sq, ih]

theorem pow_two_pow_injective (k : ℕ) : Function.Injective (fun x : E => x ^ (2 ^ k)) := by
  intro a b h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply (Char2Chowla.Part2.frobEquiv E).injective
    change (a ^ (2 ^ k)) ^ 2 = (b ^ (2 ^ k)) ^ 2
    rw [← pow_mul, ← pow_mul, ← pow_succ]
    exact h

theorem rt2Pow_of_pow_two_pow (k : ℕ) (x : E) : rt2Pow k (x ^ (2 ^ k)) = x :=
  pow_two_pow_injective k (rt2Pow_pow_two_pow k (x ^ (2 ^ k)))

theorem rt2Pow_add (k : ℕ) (a b : E) : rt2Pow k (a + b) = rt2Pow k a + rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, add_pow_two_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

theorem rt2Pow_mul (k : ℕ) (a b : E) : rt2Pow k (a * b) = rt2Pow k a * rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, mul_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

theorem rt2Pow_zero_arg (k : ℕ) : rt2Pow k (0 : E) = 0 := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]

theorem rt2Pow_ne_zero {k : ℕ} {x : E} (hx : x ≠ 0) : rt2Pow k x ≠ 0 := fun h => by
  have h1 := rt2Pow_pow_two_pow k x
  rw [h, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))] at h1
  exact hx h1.symm

theorem rt2Pow_add_idx (a b : ℕ) (x : E) : rt2Pow (a + b) x = rt2Pow a (rt2Pow b x) := by
  apply pow_two_pow_injective (a + b)
  dsimp only
  rw [rt2Pow_pow_two_pow, pow_add, pow_mul, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

omit [CharP E 2] [Fintype E] in
theorem tr_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (x ^ (2 ^ k)) = tr x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, htr_sq, ih]

theorem tr_rt2Pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (rt2Pow k x) = tr x := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k x), rt2Pow_pow_two_pow]

theorem tr_mul_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (a x : E) : tr (a * x ^ (2 ^ k)) = tr (rt2Pow k a * x) := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k a * x), mul_pow, rt2Pow_pow_two_pow]

noncomputable def powTwoPowEquiv (k : ℕ) : E ≃ E where
  toFun x := x ^ (2 ^ k)
  invFun := rt2Pow k
  left_inv := rt2Pow_of_pow_two_pow k
  right_inv := rt2Pow_pow_two_pow k

end IteratedFrobenius

section AbstractHypercubeChar

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]
noncomputable def subspaceFinset (V : Submodule (ZMod 2) E) : Finset E :=
  Finset.univ.filter (· ∈ V)

omit [CharP E 2] in
theorem mem_subspaceFinset (V : Submodule (ZMod 2) E) (x : E) :
    x ∈ subspaceFinset V ↔ x ∈ V := by
  simp [subspaceFinset]

omit [CharP E 2] in

theorem card_subspaceFinset (V : Submodule (ZMod 2) E) :
    (subspaceFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have hcard : (subspaceFinset V).card = Fintype.card V := by
    rw [subspaceFinset, ← Fintype.card_subtype]
  rw [hcard]
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem sum_signZ2_subspace (tr : E →+ ZMod 2) (V : Submodule (ZMod 2) E) (u : E) :
    ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η)) =
      if ∀ η ∈ V, tr (u * η) = 0 then ((subspaceFinset V).card : ℤ) else 0 := by
  by_cases hperp : ∀ η ∈ V, tr (u * η) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hperp)]
    calc ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η))
        = ∑ _η ∈ subspaceFinset V, (1 : ℤ) :=
          Finset.sum_congr rfl (fun η hη => by
            rw [hperp η ((mem_subspaceFinset V η).mp hη)]; rfl)
      _ = ((subspaceFinset V).card : ℤ) := by simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hperp)]
    push Not at hperp
    obtain ⟨η₀, hη₀V, hne⟩ := hperp
    have h1 : tr (u * η₀) = 1 :=
      ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (tr (u * η₀))).resolve_left hne
    set S := ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η))
    have hshift : S = -S := by
      have hre : S = ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * (η + η₀))) := by
        refine (Finset.sum_bij (fun η _ => η + η₀) ?_ ?_ ?_ ?_).symm
        · intro η hη
          rw [mem_subspaceFinset] at hη ⊢
          exact V.add_mem hη hη₀V
        · intro a _ b _ h; exact add_right_cancel h
        · intro η hη
          refine ⟨η + η₀, ?_, by rw [add_assoc, add_self_E, add_zero]⟩
          rw [mem_subspaceFinset] at hη ⊢
          exact V.add_mem hη hη₀V
        · intro η _; rfl
      calc S = ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * (η + η₀))) := hre
        _ = ∑ η ∈ subspaceFinset V, -(Char2Chowla.Part2.signZ2 (tr (u * η))) := by
            refine Finset.sum_congr rfl (fun η _ => ?_)
            rw [mul_add, map_add, h1, Char2Chowla.Part2.signZ2_add]
            change Char2Chowla.Part2.signZ2 _ * (-1 : ℤ) = _; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

noncomputable def chiHyper (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) : ℤ :=
  let x := a + σ ^ 2 * b
  if x ∈ V then 0
  else Char2Chowla.Part2.signZ2
    (tr (∑ η ∈ subspaceFinset V, (b + s η + σ * D) ^ 3 / (D ^ 2 * (x + η))))

noncomputable def chiHyperXY (tr : E →+ ZMod 2) (D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (x y : E) : ℤ :=
  if x ∈ V then 0
  else Char2Chowla.Part2.signZ2
    (tr (∑ η ∈ subspaceFinset V, (y + s η) ^ 3 / (D ^ 2 * (x + η))))

noncomputable def walshHyper (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (u v : E) : ℤ :=
  ∑ a : E, ∑ b : E,
    chiHyper tr σ D V s a b * Char2Chowla.Part2.signZ2 (tr (u * a + v * b))

noncomputable def gHyperShift (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ a b : E) : ℤ :=
  chiHyper tr σ D V s a b * chiHyper tr σ D V s (a + δ₁) (b + δ₂)

noncomputable def walshHyperShift (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ ζ₁ ζ₂ : E) : ℤ :=
  ∑ a : E, ∑ b : E,
    gHyperShift tr σ D V s δ₁ δ₂ a b * Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))

theorem chiHyper_W_invariant (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    {η₀ r₀ : E} (hη₀ : η₀ ∈ V) (hr₀ : r₀ + σ ^ 2 * s η₀ = η₀) (a b : E) :
    chiHyper tr σ D V s (a + r₀) (b + s η₀) = chiHyper tr σ D V s a b := by
  unfold chiHyper
  dsimp only
  have hx : (a + r₀) + σ ^ 2 * (b + s η₀) = (a + σ ^ 2 * b) + η₀ := by
    linear_combination hr₀
  rw [hx]
  have hmem : (a + σ ^ 2 * b) + η₀ ∈ V ↔ a + σ ^ 2 * b ∈ V := by
    constructor
    · intro h
      have h1 := V.add_mem h hη₀
      rwa [add_assoc, add_self_E, add_zero] at h1
    · intro h; exact V.add_mem h hη₀
  by_cases hc : a + σ ^ 2 * b ∈ V
  · simp only [hmem.mpr hc, hc, ↓reduceIte]
  · simp only [show ¬ (a + σ ^ 2 * b + η₀ ∈ V) from fun h => hc (hmem.mp h), hc, ↓reduceIte]
    congr 2
    refine Finset.sum_bij (fun η _ => η + η₀) ?_ ?_ ?_ ?_
    · intro η hη
      rw [mem_subspaceFinset] at hη ⊢; exact V.add_mem hη hη₀
    · intro x _ y _ h; exact add_right_cancel h
    · intro η hη
      refine ⟨η + η₀, ?_, by rw [add_assoc, add_self_E, add_zero]⟩
      rw [mem_subspaceFinset] at hη ⊢; exact V.add_mem hη hη₀
    · intro η hη
      have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
      rw [hs_add η hηV η₀ hη₀]
      congr 1
      · congr 1; ring
      · congr 1; ring

omit [CharP E 2] in

theorem chiHyper_eq_chiHyperXY (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) :
    chiHyper tr σ D V s a b = chiHyperXY tr D V s (a + σ ^ 2 * b) (b + σ * D) := by
  unfold chiHyper chiHyperXY
  dsimp only
  split_ifs
  · rfl
  · congr 2
    refine Finset.sum_congr rfl (fun η _ => ?_)
    congr 1; congr 1; ring

omit [CharP E 2] in

theorem abs_chiHyper_le_one (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) : |chiHyper tr σ D V s a b| ≤ 1 := by
  unfold chiHyper; dsimp only
  split_ifs
  · simp
  · rw [Char2Chowla.Part2.abs_signZ2]

omit [CharP E 2] in

theorem abs_walshHyperShift_le_card_sq (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ ζ₁ ζ₂ : E) :
    |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂| ≤ (Fintype.card E : ℤ) ^ 2 := by
  unfold walshHyperShift
  calc |∑ a : E, ∑ b : E, gHyperShift tr σ D V s δ₁ δ₂ a b *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))|
      ≤ ∑ a : E, ∑ b : E, |gHyperShift tr σ D V s δ₁ δ₂ a b *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _a : E, ∑ _b : E, (1 : ℤ) := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
        rw [abs_mul, Char2Chowla.Part2.abs_signZ2, mul_one]
        unfold gHyperShift
        rw [abs_mul]
        exact (mul_le_mul (abs_chiHyper_le_one tr σ D V s a b)
          (abs_chiHyper_le_one tr σ D V s (a + δ₁) (b + δ₂))
          (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card E : ℤ) ^ 2 := by simp [sq]

end AbstractHypercubeChar

section PolynomialHypercube

open scoped Classical

theorem split0_add (f g : (ZMod 2)[X]) :
    Char2Chowla.Part5.split0 (f + g) =
      Char2Chowla.Part5.split0 f + Char2Chowla.Part5.split0 g := by
  ext j
  rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq,
    Char2Chowla.Part17d.coeff_split0_eq, Char2Chowla.Part17d.coeff_split0_eq,
    Polynomial.coeff_add]

theorem split1_add (f g : (ZMod 2)[X]) :
    Char2Chowla.Part5.split1 (f + g) =
      Char2Chowla.Part5.split1 f + Char2Chowla.Part5.split1 g := by
  ext j
  rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split1_eq,
    Char2Chowla.Part17d.coeff_split1_eq, Char2Chowla.Part17d.coeff_split1_eq,
    Polynomial.coeff_add]

theorem split0_zero : Char2Chowla.Part5.split0 0 = 0 := by
  ext j; rw [Char2Chowla.Part17d.coeff_split0_eq, Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem split1_zero : Char2Chowla.Part5.split1 0 = 0 := by
  ext j; rw [Char2Chowla.Part17d.coeff_split1_eq, Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem finite_of_finiteDimensional (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : (V : Set (ZMod 2)[X]).Finite := by
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  have _ : Finite V := Finite.of_equiv _ e.symm
  exact Set.toFinite (V : Set (ZMod 2)[X])

noncomputable def hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : Finset (ZMod 2)[X] :=
  (finite_of_finiteDimensional V).toFinset

theorem mem_hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (ν : (ZMod 2)[X]) :
    ν ∈ hypercubeFinset V ↔ ν ∈ V :=
  Set.Finite.mem_toFinset _

theorem card_hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] :
    (hypercubeFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  have _ : Finite V := Finite.of_equiv _ e.symm
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (hypercubeFinset V).card = Fintype.card V := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (mem_hypercubeFinset V x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (mem_hypercubeFinset V x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard]
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

noncomputable def hypercubeMaxDeg (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : ℕ :=
  (hypercubeFinset V).sup Polynomial.natDegree

theorem natDegree_le_hypercubeMaxDeg (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    ν.natDegree ≤ hypercubeMaxDeg V :=
  Finset.le_sup (f := Polynomial.natDegree) ((mem_hypercubeFinset V ν).mpr hν)

noncomputable def hypercubeBadPoly (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : (ZMod 2)[X] :=
  ∏ ν ∈ (hypercubeFinset V).erase 0, ν

theorem hypercubeBadPoly_ne_zero (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : hypercubeBadPoly V ≠ 0 := by
  unfold hypercubeBadPoly
  exact Finset.prod_ne_zero_iff.mpr (fun ν hν => (Finset.mem_erase.mp hν).1)

theorem not_dvd_of_not_dvd_badPoly (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] {P ν : (ZMod 2)[X]}
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) (hνV : ν ∈ V) (hν0 : ν ≠ 0) : ¬ (P ∣ ν) := fun hPν =>
  hPB (dvd_trans hPν (Finset.dvd_prod_of_mem (fun x => x)
    (Finset.mem_erase.mpr ⟨hν0, (mem_hypercubeFinset V ν).mpr hνV⟩)))

noncomputable def fullSpaceHypercubeCorr (n : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F : Char2Chowla.Part16.MonicDeg n,
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)

noncomputable def evenHypercubeFibreSum (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
    ∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)

noncomputable def oddHypercubeFibreSum (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
    ∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)

theorem abs_fullSpaceHypercubeCorr_le_one (n : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : |fullSpaceHypercubeCorr n V| ≤ 1 := by
  unfold fullSpaceHypercubeCorr
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  have hsum : |∑ F : Char2Chowla.Part16.MonicDeg n,
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ n := by
    calc _ ≤ ∑ F : Char2Chowla.Part16.MonicDeg n,
            |((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F : Char2Chowla.Part16.MonicDeg n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun F _ => ?_)
          rw [← Int.cast_abs, Finset.abs_prod]
          have h1 : (∏ ν ∈ hypercubeFinset V, |Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2)|) ≤ 1 :=
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
          exact_mod_cast h1
      _ = (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
  calc (1 / (2 : ℝ) ^ n) * _ ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

theorem abs_evenHypercubeFibreSum_le_pow (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) :
    |evenHypercubeFibreSum m V F₁| ≤ (2 : ℤ) ^ m := by
  unfold evenHypercubeFibreSum
  calc _ ≤ ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          |∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (1 : ℤ) := by
        refine Finset.sum_le_sum (fun F₀ _ => ?_)
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
    _ = (2 : ℤ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp

theorem abs_oddHypercubeFibreSum_le_pow (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) :
    |oddHypercubeFibreSum m V F₁| ≤ (2 : ℤ) ^ (m + 1) := by
  unfold oddHypercubeFibreSum
  calc _ ≤ ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
          |∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℤ) := by
        refine Finset.sum_le_sum (fun F₀ _ => ?_)
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
    _ = (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]; simp

theorem fullSpaceHypercubeCorr_even_frobenius (m : ℕ) (hm : 1 ≤ m)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V] :
    fullSpaceHypercubeCorr (2 * m) V =
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, (evenHypercubeFibreSum m V F₁.1 : ℝ) := by
  unfold fullSpaceHypercubeCorr evenHypercubeFibreSum
  congr 1
  rw [Char2Chowla.Part16.full_space_sum_frobenius m hm
    (fun F => ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F + ν ^ 2) : ℤ) : ℝ)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun F₁ _ => ?_)
  push_cast
  refine Finset.sum_congr rfl (fun F₀ _ => ?_)
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  congr 2
  rw [CharTwo.add_sq]; ring

theorem fullSpaceHypercubeCorr_odd_frobenius (m : ℕ)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V] :
    fullSpaceHypercubeCorr (2 * m + 1) V =
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (oddHypercubeFibreSum m V F₁.1 : ℝ) := by
  unfold fullSpaceHypercubeCorr oddHypercubeFibreSum
  congr 1
  have hsum : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) (m + 1) × Char2Chowla.Part16.MonicDeg m,
        ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2
          (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + ν ^ 2) : ℤ) : ℝ) := by
    refine Fintype.sum_equiv (Char2Chowla.Part20a1.oddFrobSplitEquiv m) _ _ (fun F => ?_)
    have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
    change ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ) =
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2
        ((Char2Chowla.Part5.split0 F.1) ^ 2 + Polynomial.X * (Char2Chowla.Part5.split1 F.1) ^ 2 + ν ^ 2) : ℤ) : ℝ)
    rw [← hsp]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun F₁ _ => ?_)
  push_cast
  refine Finset.sum_congr rfl (fun F₀ _ => ?_)
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  congr 2
  rw [CharTwo.add_sq]; ring

noncomputable def etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (ZMod 2)[X] →ₗ[ZMod 2] AdjoinRoot P where
  toFun ν := Char2Chowla.Part17b.etaLocal P ν
  map_add' a b := by
    unfold Char2Chowla.Part17b.etaLocal
    rw [split0_add, split1_add, map_add, map_add]
    ring
  map_smul' c a := by
    fin_cases c
    · change Char2Chowla.Part17b.etaLocal P ((0 : ZMod 2) • a) = (0 : ZMod 2) • Char2Chowla.Part17b.etaLocal P a
      rw [zero_smul, zero_smul]
      unfold Char2Chowla.Part17b.etaLocal
      rw [split0_zero, split1_zero, map_zero, mul_zero, add_zero]
    · change Char2Chowla.Part17b.etaLocal P ((1 : ZMod 2) • a) = (1 : ZMod 2) • Char2Chowla.Part17b.etaLocal P a
      rw [one_smul, one_smul]

theorem etaLinearMap_injOn (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Set.InjOn (etaLinearMap P) (V : Set (ZMod 2)[X]) := by
  intro ν₁ hν₁ ν₂ hν₂ hEq
  have hdiff0 : etaLinearMap P (ν₁ + ν₂) = 0 := by
    rw [map_add, hEq, add_self_E]
  have hsq : AdjoinRoot.mk P (ν₁ + ν₂) = 0 := by
    have h := Char2Chowla.Part17b.etaLocal_sq P (ν₁ + ν₂)
    change (etaLinearMap P (ν₁ + ν₂)) ^ 2 = _ at h
    rw [hdiff0, zero_pow (by decide : 2 ≠ 0)] at h
    exact h.symm
  have hdvd : P ∣ (ν₁ + ν₂) := (AdjoinRoot.mk_eq_zero (f := P) (g := ν₁ + ν₂)).mp hsq
  by_contra hne
  have hsum_ne : ν₁ + ν₂ ≠ 0 := fun h => hne ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h)
  exact not_dvd_of_not_dvd_badPoly V hPB (V.add_mem hν₁ hν₂) hsum_ne hdvd

noncomputable def localSubspace (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) : Submodule (ZMod 2) (AdjoinRoot P) :=
  V.map (etaLinearMap P)

theorem finrank_localSubspace (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Module.finrank (ZMod 2) (localSubspace P V) = Module.finrank (ZMod 2) V := by
  have hinj : Function.Injective ((etaLinearMap P).domRestrict V) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (etaLinearMap_injOn P V hPB ha hb h)
  have hrange : LinearMap.range ((etaLinearMap P).domRestrict V) = localSubspace P V := by
    ext x
    simp [localSubspace, Submodule.mem_map]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

theorem good_prime_card_ge_two_pow_d (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    2 ^ Module.finrank (ZMod 2) V ≤ Fintype.card (AdjoinRoot P) := by
  rw [← finrank_localSubspace P V hPB, ← card_subspaceFinset (localSubspace P V)]
  exact (Finset.card_le_univ (subspaceFinset (localSubspace P V)))

theorem good_prime_deg_ge_d (P : (ZMod 2)[X]) (hP : P.Monic) (hIrr : Irreducible P)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Module.finrank (ZMod 2) V ≤ P.natDegree := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  have h1 := good_prime_card_ge_two_pow_d P V hPB
  rw [Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP] at h1
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1

noncomputable def localS (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) (η : AdjoinRoot P) : AdjoinRoot P :=
  if h : ∃ ν ∈ V, etaLinearMap P ν = η then
    AdjoinRoot.mk P (Char2Chowla.Part5.split1 h.choose)
  else 0

noncomputable def localR (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) (η : AdjoinRoot P) : AdjoinRoot P :=
  if h : ∃ ν ∈ V, etaLinearMap P ν = η then
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 h.choose)
  else 0

theorem localS_etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    localS P V (etaLinearMap P ν) = AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) := by
  unfold localS
  have hex : ∃ μ ∈ V, etaLinearMap P μ = etaLinearMap P ν := ⟨ν, hν, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : hex.choose = ν :=
    etaLinearMap_injOn P V hPB hex.choose_spec.1 hν hex.choose_spec.2
  rw [hEq]

theorem localR_etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    localR P V (etaLinearMap P ν) = AdjoinRoot.mk P (Char2Chowla.Part5.split0 ν) := by
  unfold localR
  have hex : ∃ μ ∈ V, etaLinearMap P μ = etaLinearMap P ν := ⟨ν, hν, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : hex.choose = ν :=
    etaLinearMap_injOn P V hPB hex.choose_spec.1 hν hex.choose_spec.2
  rw [hEq]

theorem localS_add (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V))
    {η₁ η₂ : AdjoinRoot P} (h₁ : η₁ ∈ localSubspace P V) (h₂ : η₂ ∈ localSubspace P V) :
    localS P V (η₁ + η₂) = localS P V η₁ + localS P V η₂ := by
  obtain ⟨ν₁, hν₁, rfl⟩ := h₁
  obtain ⟨ν₂, hν₂, rfl⟩ := h₂
  rw [← map_add, localS_etaLinearMap P V hPB (V.add_mem hν₁ hν₂),
    localS_etaLinearMap P V hPB hν₁, localS_etaLinearMap P V hPB hν₂,
    split1_add, map_add]

theorem localR_add_sigma_sq_localS (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V))
    {η : AdjoinRoot P} (hη : η ∈ localSubspace P V) :
    localR P V η + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * localS P V η = η := by
  obtain ⟨ν, hν, rfl⟩ := hη
  rw [localR_etaLinearMap P V hPB hν, localS_etaLinearMap P V hPB hν]
  rfl

end PolynomialHypercube

section HypercubeCharAndFactorization

open scoped Classical

theorem exists_hypercube_split (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ (δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X]),
      δ₁ ∈ V ∧ δ₁ ≠ 0 ∧ V' ≤ V ∧ δ₁ ∉ V' ∧
      (∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') := by
  have hcard : 2 ≤ (hypercubeFinset V).card := by
    rw [card_hypercubeFinset]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have hne : ((hypercubeFinset V).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_hypercubeFinset V 0).mpr V.zero_mem)]
    omega
  obtain ⟨δ₁, hδ₁_er⟩ := hne
  have hδ₁0 : δ₁ ≠ 0 := (Finset.mem_erase.mp hδ₁_er).1
  have hδ₁V : δ₁ ∈ V := (mem_hypercubeFinset V δ₁).mp (Finset.mem_erase.mp hδ₁_er).2
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨δ₁, hδ₁V⟩}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
  let V' : Submodule (ZMod 2) (ZMod 2)[X] := W.map V.subtype
  have hV'le : V' ≤ V := fun x hx => by
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx; exact hy
  have hδ₁not : δ₁ ∉ V' := fun hmem => by
    obtain ⟨⟨y, hy⟩, hyW, hyEq⟩ := hmem
    have hEq : (⟨y, hy⟩ : V) = ⟨δ₁, hδ₁V⟩ := Subtype.ext hyEq
    have hL : (⟨δ₁, hδ₁V⟩ : V) ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hW : (⟨δ₁, hδ₁V⟩ : V) ∈ W := hEq ▸ hyW
    have hbot : (⟨δ₁, hδ₁V⟩ : V) ∈ (⊥ : Submodule (ZMod 2) V) :=
      hcompl.inf_eq_bot ▸ ⟨hL, hW⟩
    have h0 : (⟨δ₁, hδ₁V⟩ : V) = 0 := by simpa using hbot
    exact hδ₁0 (congrArg Subtype.val h0)
  refine ⟨δ₁, V', hδ₁V, hδ₁0, hV'le, hδ₁not, fun ν => ⟨fun hν => ?_, fun h => ?_⟩⟩
  · have htop : (⟨ν, hν⟩ : V) ∈ L ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, haL, b, hbW, hab⟩ := Submodule.mem_sup.mp htop
    rw [Submodule.mem_span_singleton] at haL
    obtain ⟨c, rfl⟩ := haL
    rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c) with rfl | rfl
    · left
      rw [zero_smul, zero_add] at hab
      exact ⟨b, hbW, congrArg Subtype.val hab⟩
    · right
      rw [one_smul] at hab
      have h1 : δ₁ + b.1 = ν := congrArg Subtype.val hab
      have h2 : ν + δ₁ = b.1 := by
        rw [← h1, add_comm δ₁ b.1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨b, hbW, h2.symm⟩
  · rcases h with h | h
    · exact hV'le h
    · have h1 := V.add_mem (hV'le h) hδ₁V
      have h2 : ν + δ₁ + δ₁ = ν := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rwa [h2] at h1

theorem hypercubeFinset_eq_disjUnion_split {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (_hV'le : V' ≤ V) (_hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') :
    hypercubeFinset V = hypercubeFinset V' ∪ (hypercubeFinset V').image (· + δ₁) ∧
      Disjoint (hypercubeFinset V') ((hypercubeFinset V').image (· + δ₁)) := by
  constructor
  · ext ν
    rw [mem_hypercubeFinset, hsplit, Finset.mem_union, mem_hypercubeFinset, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨ν + δ₁, (mem_hypercubeFinset V' _).mpr h, ?_⟩
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    · rintro (h | ⟨μ, hμ, rfl⟩)
      · exact Or.inl h
      · right
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        exact (mem_hypercubeFinset V' μ).mp hμ
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := (mem_hypercubeFinset V' _).mp hx1
    have h2 := (mem_hypercubeFinset V' μ).mp hμ
    have h3 := V'.add_mem h1 h2
    have h4 : μ + δ₁ + μ = δ₁ := by
      rw [add_comm μ δ₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [h4] at h3
    exact hδ₁not h3

theorem prod_hypercube_split {α : Type*} [CommMonoid α]
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') (f : (ZMod 2)[X] → α) :
    ∏ ν ∈ hypercubeFinset V, f ν =
      ∏ ν ∈ hypercubeFinset V', (f ν * f (ν + δ₁)) := by
  obtain ⟨hun, hdisj⟩ := hypercubeFinset_eq_disjUnion_split hV'le hδ₁V hδ₁not hsplit
  rw [hun, Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h => add_right_cancel h), Finset.prod_mul_distrib]

noncomputable def chiPHyper (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) : ℤ :=
  ∏ ν ∈ hypercubeFinset V',
    Char2Chowla.Part17c.chiP F₁ δ₁ P
      (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν)

noncomputable def chiHcanHyper (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (A B : (ZMod 2)[X]) : ℤ :=
  ∏ ν ∈ hypercubeFinset V',
    Char2Chowla.Part17f.chiHcan F₁ δ₁
      (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν)

theorem abs_chiPHyper_le_one (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) :
    |chiPHyper F₁ δ₁ V' P A B| ≤ 1 := by
  unfold chiPHyper
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun ν _ => Char2Chowla.Part17c.abs_chiP_le_one F₁ δ₁ P _ _)).trans_eq Finset.prod_const_one

theorem abs_chiHcanHyper_le_one (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (A B : (ZMod 2)[X]) :
    |chiHcanHyper F₁ δ₁ V' A B| ≤ 1 := by
  unfold chiHcanHyper
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun ν _ => ?_)).trans_eq Finset.prod_const_one
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]

theorem chiPHyper_modByMonic (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) :
    chiPHyper F₁ δ₁ V' P A B = chiPHyper F₁ δ₁ V' P (A %ₘ P) (B %ₘ P) := by
  unfold chiPHyper
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  unfold Char2Chowla.Part17c.chiP
  split_ifs with hIrr
  · simp only [Char2Chowla.Part17c.chiPaux, Char2Chowla.Part17c.localPhiSimple,
      map_add, Char2Chowla.Part17c.mk_modByMonic]
  · rfl

private lemma finset_prod_signZ2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, Char2Chowla.Part2.signZ2 (f i) = Char2Chowla.Part2.signZ2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Char2Chowla.Part2.signZ2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Char2Chowla.Part2.signZ2_add]

theorem prod_chiP_eq_chiHyper {F₁ P : (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P)
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) (A B : (ZMod 2)[X]) :
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    chiPHyper F₁ δ₁ V' P A B =
      chiHyper (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
        (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
        (AdjoinRoot.mk P A) (AdjoinRoot.mk P B) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set D := Char2Chowla.Part17b.dLocal P F₁
  set tr := Char2Chowla.Part17b.trE P hP
  set x := AdjoinRoot.mk P A + σ ^ 2 * AdjoinRoot.mk P B
  have hfactor : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part17c.chiP F₁ δ₁ P
        (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν) =
      if x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁) then 0
      else Char2Chowla.Part2.signZ2
        (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
              (D ^ 2 * (x + etaLinearMap P ν))) +
         tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
              (D ^ 2 * (x + etaLinearMap P (ν + δ₁))))) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνδV : ν + δ₁ ∈ V := V.add_mem hνV hδ₁V
    unfold Char2Chowla.Part17c.chiP
    rw [dite_eq_left_of_eq_true (eq_true hIrr), Char2Chowla.Part17c.chiPaux_eq_chiPfield]
    unfold Char2Chowla.Part17c.chiPfield
    dsimp only
    have hxν : AdjoinRoot.mk P (A + Char2Chowla.Part5.split0 ν) +
        σ ^ 2 * AdjoinRoot.mk P (B + Char2Chowla.Part5.split1 ν) = x + etaLinearMap P ν := by
      simp only [map_add, etaLinearMap, Char2Chowla.Part17b.etaLocal, x, LinearMap.coe_mk,
        AddHom.coe_mk]; ring
    have hηδ : Char2Chowla.Part17b.etaLocal P δ₁ = etaLinearMap P δ₁ := rfl
    have hcond : (x + etaLinearMap P ν = 0 ∨ x + etaLinearMap P ν + etaLinearMap P δ₁ = 0) ↔
        (x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)) := by
      rw [add_eq_zero_iff_E, show x + etaLinearMap P ν + etaLinearMap P δ₁ =
        x + etaLinearMap P (ν + δ₁) by rw [map_add]; ring, add_eq_zero_iff_E]
    rw [hxν, hηδ]
    by_cases hc : x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)
    · simp only [hcond.mpr hc, hc, ↓reduceIte]
    · simp only [show ¬ (x + etaLinearMap P ν = 0 ∨ x + etaLinearMap P ν + etaLinearMap P δ₁ = 0) from
        fun h => hc (hcond.mp h), hc, ↓reduceIte]
      rw [localS_etaLinearMap P V hPB hνV, localS_etaLinearMap P V hPB hνδV,
        split1_add, map_add (AdjoinRoot.mk P), map_add (AdjoinRoot.mk P)]
      have hn2 : AdjoinRoot.mk P B + AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 δ₁) + σ * D =
          AdjoinRoot.mk P B + (AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 δ₁)) + σ * D := by ring
      have hd2 : x + etaLinearMap P ν + etaLinearMap P δ₁ = x + etaLinearMap P (ν + δ₁) := by
        rw [map_add]; ring
      rw [hn2, hd2]
  unfold chiPHyper chiHyper
  dsimp only
  change (∏ ν ∈ hypercubeFinset V', _) = if x ∈ localSubspace P V then 0 else _
  rw [Finset.prod_congr rfl hfactor]
  by_cases hxV : x ∈ localSubspace P V
  · simp only [hxV, ↓reduceIte]
    obtain ⟨ν₀, hν₀V, hν₀eq⟩ := hxV
    rcases (hsplit ν₀).mp hν₀V with h1 | h2
    · refine Finset.prod_eq_zero ((mem_hypercubeFinset V' ν₀).mpr h1) ?_
      simp only [hν₀eq.symm, true_or, ↓reduceIte]
    · refine Finset.prod_eq_zero ((mem_hypercubeFinset V' (ν₀ + δ₁)).mpr h2) ?_
      have hadd : ν₀ + δ₁ + δ₁ = ν₀ := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rw [hadd]
      simp only [hν₀eq.symm, or_true, ↓reduceIte]
  · simp only [hxV, ↓reduceIte]
    have hnone : ∀ ν ∈ hypercubeFinset V',
        ¬ (x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)) := by
      intro ν hν h
      have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
      rcases h with h1 | h2
      · exact hxV ⟨ν, hνV, h1.symm⟩
      · exact hxV ⟨ν + δ₁, V.add_mem hνV hδ₁V, h2.symm⟩
    have hprod_ne : ∏ ν ∈ hypercubeFinset V',
        (if x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁) then (0 : ℤ)
         else Char2Chowla.Part2.signZ2
           (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
                 (D ^ 2 * (x + etaLinearMap P ν))) +
            tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
                 (D ^ 2 * (x + etaLinearMap P (ν + δ₁)))))) =
        ∏ ν ∈ hypercubeFinset V',
          Char2Chowla.Part2.signZ2
            (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
                  (D ^ 2 * (x + etaLinearMap P ν))) +
             tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
                  (D ^ 2 * (x + etaLinearMap P (ν + δ₁))))) :=
      Finset.prod_congr rfl (fun ν hν => ite_eq_right_of_eq_false _ _ (eq_false (hnone ν hν)))
    rw [hprod_ne, finset_prod_signZ2]
    congr 1
    rw [map_sum]
    have hsum_V : ∑ η ∈ subspaceFinset (localSubspace P V),
        tr ((AdjoinRoot.mk P B + localS P V η + σ * D) ^ 3 / (D ^ 2 * (x + η))) =
        ∑ ν ∈ hypercubeFinset V,
          tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
            (D ^ 2 * (x + etaLinearMap P ν))) := by
      refine (Finset.sum_bij (fun ν _ => etaLinearMap P ν) ?_ ?_ ?_ ?_).symm
      · intro ν hν
        rw [mem_subspaceFinset]; exact ⟨ν, (mem_hypercubeFinset V ν).mp hν, rfl⟩
      · intro a ha b hb h
        exact etaLinearMap_injOn P V hPB ((mem_hypercubeFinset V a).mp ha)
          ((mem_hypercubeFinset V b).mp hb) h
      · intro η hη
        obtain ⟨ν, hν, rfl⟩ := (mem_subspaceFinset (localSubspace P V) η).mp hη
        exact ⟨ν, (mem_hypercubeFinset V ν).mpr hν, rfl⟩
      · intro ν _; rfl
    rw [hsum_V]
    obtain ⟨hun, hdisj⟩ := hypercubeFinset_eq_disjUnion_split hV'le hδ₁V hδ₁not hsplit
    rw [hun, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => add_right_cancel h), ← Finset.sum_add_distrib]

theorem even_hypercube_box_factorization {m : ℕ} {F₁ : (ZMod 2)[X]}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmH : m + hypercubeMaxDeg V ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m) :
    (∏ ν ∈ hypercubeFinset V,
        Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2) : ℤ) =
      chiHcanHyper F₁ δ₁ V' (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          chiPHyper F₁ δ₁ V' P (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) := by
  rw [prod_hypercube_split hV'le hδ₁V hδ₁not hsplit]
  have hmh : m + δ₁.natDegree ≤ 2 * F₁.natDegree :=
    le_trans (Nat.add_le_add_left (natDegree_le_hypercubeMaxDeg V hδ₁V) m) hmH
  have hfac : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2) *
        Char2Chowla.Part5.muZMod2 ((F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁ ^ 2) =
      Char2Chowla.Part17f.chiHcan F₁ δ₁
          (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
          (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ δ₁ P
            (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
            (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνlt : ν.natDegree < m := lt_of_le_of_lt (natDegree_le_hypercubeMaxDeg V hνV) (by omega)
    have hdeg_lt : ν.degree < F₀.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hνlt)
    let F₀ν : Char2Chowla.Part16.MonicDeg m :=
      ⟨F₀.1 + ν, F₀.2.1.add_of_left hdeg_lt,
        by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀.2.2]; exact hνlt), F₀.2.2]⟩
    have hsq : (F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁ ^ 2 =
        F₀ν.1 ^ 2 + Polynomial.X * F₁ ^ 2 + δ₁ ^ 2 := by
      dsimp only [F₀ν]; rw [show F₀.1 + (ν + δ₁) = (F₀.1 + ν) + δ₁ by ring, CharTwo.add_sq]; ring
    rw [hsq]
    have hb := Char2Chowla.Part18c.box_factorization_canonical (h₀ := δ₁) hF₁ hd1 hdm hmh F₀ν
    dsimp only [F₀ν] at hb
    rw [split0_add, split1_add] at hb
    exact hb
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

theorem odd_hypercube_box_factorization {m : ℕ}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m)
    (hHm : hypercubeMaxDeg V ≤ m)
    (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1)) :
    (∏ ν ∈ hypercubeFinset V,
        Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁.1 ^ 2) : ℤ) =
      chiHcanHyper F₁.1 δ₁ V' (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          chiPHyper F₁.1 δ₁ V' P (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) := by
  rw [prod_hypercube_split hV'le hδ₁V hδ₁not hsplit]
  have hδm : δ₁.natDegree ≤ m := le_trans (natDegree_le_hypercubeMaxDeg V hδ₁V) hHm
  have hfac : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁.1 ^ 2) *
        Char2Chowla.Part5.muZMod2 ((F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁.1 ^ 2) =
      Char2Chowla.Part17f.chiHcan F₁.1 δ₁
          (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
          (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          Char2Chowla.Part17c.chiP F₁.1 δ₁ P
            (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
            (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνlt : ν.natDegree < m + 1 := Nat.lt_succ_of_le
      (le_trans (natDegree_le_hypercubeMaxDeg V hνV) hHm)
    have hνmem : ν ∈ Polynomial.degreeLT (ZMod 2) (m + 1) := by
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hνlt)
    let F₀ν : Polynomial.degreeLT (ZMod 2) (m + 1) := ⟨F₀.1 + ν, add_mem F₀.2 hνmem⟩
    have hsq : (F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁.1 ^ 2 =
        F₀ν.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + δ₁ ^ 2 := by
      dsimp only [F₀ν]; rw [show F₀.1 + (ν + δ₁) = (F₀.1 + ν) + δ₁ by ring, CharTwo.add_sq]; ring
    rw [hsq]
    have hb := Char2Chowla.Part20a1.odd_box_factorization_canonical (h₀ := δ₁) hm F₁ hδm F₀ν
    dsimp only [F₀ν] at hb
    rw [split0_add, split1_add] at hb
    exact hb
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

end HypercubeCharAndFactorization

end Char2Chowla.Part22a1

end Merged_Part22a1HypercubeLocalChar

section Merged_Part24a2GenKPlusOneWalsh

namespace Char2Chowla.Part24a2

open Polynomial Finset
open Char2Chowla.Part24a1
open scoped Classical

def iterSymmDiff {E : Type*} [AddCommGroup E] [DecidableEq E] :
    List E → Finset E → Finset E
  | [], S => S
  | d :: ds, S => iterSymmDiff ds (symmDiff S (S.image (· + d)))

def poleStab {E : Type*} [AddCommGroup E] [DecidableEq E] [Fintype E] (S : Finset E) :
    Finset E :=
  Finset.univ.filter (fun t => symmDiff S (S.image (· + t)) = ∅)

@[simp] theorem iterSymmDiff_nil {E : Type*} [AddCommGroup E] [DecidableEq E] (S : Finset E) :
    iterSymmDiff [] S = S := rfl

@[simp] theorem iterSymmDiff_cons {E : Type*} [AddCommGroup E] [DecidableEq E]
    (d : E) (ds : List E) (S : Finset E) :
    iterSymmDiff (d :: ds) S = iterSymmDiff ds (symmDiff S (S.image (· + d))) := rfl

theorem card_symmDiff_le {E : Type*} [DecidableEq E] (A B : Finset E) :
    (symmDiff A B).card ≤ A.card + B.card := by
  have hsub : symmDiff A B ⊆ A ∪ B := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Finset.mem_union_left B hA
    · exact Finset.mem_union_right A hB
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)

theorem card_iterSymmDiff_le {E : Type*} [AddCommGroup E] [DecidableEq E]
    (ds : List E) (S : Finset E) :
    (iterSymmDiff ds S).card ≤ 2 ^ ds.length * S.card := by
  induction ds generalizing S with
  | nil => simp
  | cons d ds ih =>
    simp only [iterSymmDiff_cons, List.length_cons]
    have hstep : (symmDiff S (S.image (· + d))).card ≤ 2 * S.card := by
      have h1 := card_symmDiff_le S (S.image (· + d))
      have h2 := Finset.card_image_le (f := (· + d)) (s := S)
      omega
    calc (iterSymmDiff ds (symmDiff S (S.image (· + d)))).card
        ≤ 2 ^ ds.length * (symmDiff S (S.image (· + d))).card := ih _
      _ ≤ 2 ^ ds.length * (2 * S.card) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (ds.length + 1) * S.card := by ring

theorem card_poleStab_le {E : Type*} [AddCommGroup E] [DecidableEq E] [Fintype E]
    {S : Finset E} (hS : S.Nonempty) : (poleStab S).card ≤ S.card := by
  obtain ⟨a, ha⟩ := hS
  refine Finset.card_le_card_of_injOn (fun t => a + t) ?_ ?_
  · intro t ht
    have hsd : symmDiff S (S.image (· + t)) = ∅ := (Finset.mem_filter.mp ht).2
    have heq : S = S.image (· + t) := symmDiff_eq_bot.mp hsd
    have hmem : a + t ∈ S.image (· + t) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (heq ▸ hmem)
  · intro t₁ _ t₂ _ h
    exact add_left_cancel h

theorem exists_mem_poleStab_of_iterSymmDiff_empty {E : Type*} [AddCommGroup E] [DecidableEq E]
    [Fintype E] (ds : List E) {S : Finset E} (hS : S.Nonempty)
    (hemp : iterSymmDiff ds S = ∅) :
    ∃ j : Fin ds.length,
      (iterSymmDiff (ds.take j.1) S).Nonempty ∧
      ds[j.1] ∈ poleStab (iterSymmDiff (ds.take j.1) S) := by
  induction ds generalizing S with
  | nil => simp [iterSymmDiff] at hemp; exact absurd hemp hS.ne_empty
  | cons d ds ih =>
    rw [iterSymmDiff_cons] at hemp
    by_cases h1 : symmDiff S (S.image (· + d)) = ∅
    · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
      · simpa using hS
      · simp only [poleStab, List.take_zero, iterSymmDiff_nil, List.getElem_cons_zero]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · have hne1 : (symmDiff S (S.image (· + d))).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr h1
      obtain ⟨j, hjne, hjmem⟩ := ih hne1 hemp
      refine ⟨⟨j.1 + 1, by simp [j.2]⟩, ?_, ?_⟩
      · simpa [iterSymmDiff_cons] using hjne
      · simpa [iterSymmDiff_cons] using hjmem

theorem sum_symmDiff_char2 {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (A B : Finset E) (φ : E → E) :
    (∑ η ∈ A, φ η) + (∑ η ∈ B, φ η) = ∑ η ∈ symmDiff A B, φ η := by
  have hA : ∑ η ∈ A, φ η = (∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ η ∈ B, φ η = (∑ η ∈ B \ A, φ η) + (∑ η ∈ B ∩ A, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, hsd, Finset.sum_union hdisj, Finset.inter_comm B A]
  have hcancel : (∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η) = 0 := CharTwo.add_self_eq_zero _
  calc ((∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η)) +
        ((∑ η ∈ B \ A, φ η) + (∑ η ∈ A ∩ B, φ η))
      = ((∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η)) +
        ((∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η)) := by abel
    _ = (∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η) := by rw [hcancel, add_zero]

theorem sum_bits_eq_sum_iterSymmDiff {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (ds : List E) (S : Finset E) (φ : E → E) :
    (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, φ (η + bitShiftSum ds ε)) =
      ∑ η ∈ iterSymmDiff ds S, φ η := by
  induction ds generalizing S with
  | nil =>
    simp [bitShiftSum, iterSymmDiff]
  | cons d ds ih =>
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (d :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun ε => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.sum_equiv e (fun p => ∑ η ∈ S, φ (η + bitShiftSum (d :: ds) (e p)))
      (fun ε => ∑ η ∈ S, φ (η + bitShiftSum (d :: ds) ε)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ g : Fin ds.length → Bool,
        bitShiftSum (d :: ds) (e (false, g)) = bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (false, g) i then (d :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    have htrue : ∀ g : Fin ds.length → Bool,
        bitShiftSum (d :: ds) (e (true, g)) = d + bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (true, g) i then (d :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    simp_rw [hfalse, htrue]
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ g : Fin ds.length → Bool,
        (∑ η ∈ S, φ (η + (d + bitShiftSum ds g))) + (∑ η ∈ S, φ (η + bitShiftSum ds g)) =
          ∑ η ∈ symmDiff S (S.image (· + d)), φ (η + bitShiftSum ds g) := fun g => by
      have himg : (∑ η ∈ S, φ (η + (d + bitShiftSum ds g))) =
          ∑ η ∈ S.image (· + d), φ (η + bitShiftSum ds g) := by
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
        refine Finset.sum_congr rfl (fun η _ => by rw [add_assoc])
      rw [himg, add_comm]
      exact sum_symmDiff_char2 S (S.image (· + d)) (fun η => φ (η + bitShiftSum ds g))
    simp_rw [hstep]
    rw [iterSymmDiff_cons]
    exact ih (symmDiff S (S.image (· + d)))

theorem mem_iterSymmDiff_subset_shifts {E : Type*} [AddCommGroup E] [DecidableEq E]
    (ds : List E) (S : Finset E) {η : E} (hη : η ∈ iterSymmDiff ds S) :
    ∃ (ε : Fin ds.length → Bool) (η₀ : E), η₀ ∈ S ∧ η = η₀ + bitShiftSum ds ε := by
  induction ds generalizing S with
  | nil =>
    exact ⟨Fin.elim0, η, hη, by simp [bitShiftSum]⟩
  | cons d ds ih =>
    rw [iterSymmDiff_cons] at hη
    obtain ⟨ε, η₁, hη₁, rfl⟩ := ih (symmDiff S (S.image (· + d))) hη
    rcases Finset.mem_symmDiff.mp hη₁ with ⟨hS, _⟩ | ⟨himg, _⟩
    · refine ⟨fun i => Fin.cases false ε i, η₁, hS, ?_⟩
      congr 1; unfold bitShiftSum
      change _ = ∑ i : Fin (ds.length + 1), if (Fin.cases false ε i : Bool) = true then (d :: ds)[i] else 0
      rw [Fin.sum_univ_succ]; simp; rfl
    · obtain ⟨η₀, hη₀, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨fun i => Fin.cases true ε i, η₀, hη₀, ?_⟩
      rw [add_assoc]; congr 1; unfold bitShiftSum
      change _ = ∑ i : Fin (ds.length + 1), if (Fin.cases true ε i : Bool) = true then (d :: ds)[i] else 0
      rw [Fin.sum_univ_succ]; simp; rfl

noncomputable def pfRecipPoly {E : Type*} [Field E] [DecidableEq E]
    (S : Finset E) (c : E) : E[X] :=
  Polynomial.C c * (∏ η ∈ S, (Polynomial.X + Polynomial.C η)) +
    ∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')

theorem pfRecipPoly_natDegree_le {E : Type*} [Field E] [DecidableEq E]
    (S : Finset E) (c : E) : (pfRecipPoly S c).natDegree ≤ S.card := by
  unfold pfRecipPoly
  have hdeg_prod : ∀ T : Finset E, (∏ η ∈ T, (Polynomial.X + Polynomial.C η)).natDegree ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hlin : (Polynomial.X + Polynomial.C a : E[X]).natDegree ≤ 1 := by
        calc (Polynomial.X + Polynomial.C a).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      exact (Polynomial.natDegree_mul_le).trans (by omega)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by
      have := hdeg_prod S; simp only [Polynomial.natDegree_C, zero_add]; exact this)
  · exact Polynomial.natDegree_sum_le_of_forall_le S _ (fun η hη =>
      (hdeg_prod (S.erase η)).trans (by rw [Finset.card_erase_of_mem hη]; omega))

theorem pfRecipPoly_ne_zero {E : Type*} [Field E] [CharP E 2] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (c : E) : pfRecipPoly S c ≠ 0 := by
  obtain ⟨η₀, hη₀⟩ := hS
  intro hzero
  have heval : (pfRecipPoly S c).eval η₀ = 0 := by rw [hzero, Polynomial.eval_zero]
  unfold pfRecipPoly at heval
  have hsum_ev : (∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀ =
      ∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀ :=
    map_sum (Polynomial.evalRingHom η₀) (fun η => ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')) S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, hsum_ev] at heval
  have hprod0 : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval η₀) = 0 := by
    refine Finset.prod_eq_zero hη₀ ?_
    simp [CharTwo.add_self_eq_zero]
  have hsum_single : (∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀) =
      ∏ η' ∈ S.erase η₀, (η₀ + η') := by
    rw [Finset.sum_eq_single η₀]
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl (fun η' _ => by simp)
    · intro η hη hne
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hη₀⟩) ?_
      simp [CharTwo.add_self_eq_zero]
    · intro hnot; exact absurd hη₀ hnot
  rw [hprod0, mul_zero, zero_add, hsum_single] at heval
  have hne0 : (∏ η' ∈ S.erase η₀, (η₀ + η')) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun η' hη' => ?_)
    have hne : η' ≠ η₀ := (Finset.mem_erase.mp hη').1
    intro h0
    exact hne ((Char2Chowla.Part17b.add_eq_zero_iff_eq η₀ η').mp h0).symm
  exact hne0 heval

theorem pfRecipPoly_eval_eq_zero_of_recip_eq {E : Type*} [Field E] [CharP E 2] [DecidableEq E]
    (S : Finset E) (c u : E) (hu : u ∉ S) (hsum : (∑ η ∈ S, (u + η)⁻¹) = c) :
    (pfRecipPoly S c).eval u = 0 := by
  unfold pfRecipPoly
  have hsum_ev : (∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      ∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u :=
    map_sum (Polynomial.evalRingHom u) (fun η => ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')) S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, hsum_ev]
  have hne : ∀ η ∈ S, u + η ≠ 0 := fun η hη h0 =>
    hu (((Char2Chowla.Part17b.add_eq_zero_iff_eq u η).mp h0) ▸ hη)
  have hterm : ∀ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      (u + η)⁻¹ * ∏ η' ∈ S, (u + η') := fun η hη => by
    rw [Polynomial.eval_prod]
    have hfac : (∏ η' ∈ S, (u + η')) = (u + η) * ∏ η' ∈ S.erase η, (u + η') :=
      (Finset.mul_prod_erase S (fun η' => u + η') hη).symm
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (hne η hη), one_mul]
    refine Finset.prod_congr rfl (fun η' _ => by simp)
  have hP : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval u) = ∏ η ∈ S, (u + η) :=
    Finset.prod_congr rfl (fun η _ => by simp)
  rw [hP, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, CharTwo.add_self_eq_zero]

theorem card_recip_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (c : E) :
    (Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c)).card ≤ S.card := by
  have hsub : Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c) ⊆
      Finset.univ.filter (fun u : E => (pfRecipPoly S c).eval u = 0) := by
    intro u hu
    obtain ⟨hnu, heq⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, pfRecipPoly_eval_eq_zero_of_recip_eq S c u hnu heq⟩
  exact (Finset.card_le_card hsub).trans
    (Char2Chowla.Part19a.card_filter_eval_eq_zero_le (pfRecipPoly S c)
      (pfRecipPoly_ne_zero hS c) S.card (pfRecipPoly_natDegree_le S c))

theorem card_beta_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (D s₀ w : E) (hD : D ≠ 0) (hs : s₀ ≠ 0) :
    (Finset.univ.filter (fun u : E =>
      u ∉ S ∧
      Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) +
        s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)).card ≤ 2 * S.card := by
  set F := Finset.univ.filter (fun u : E =>
    u ∉ S ∧
    Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)
  let U : E → E := fun u => Char2Chowla.Part19a.rt2 (∑ η ∈ S, (u + η)⁻¹)
  set c₂ : E := s₀ ^ 2 / D ^ 2
  set c₁ : E := Char2Chowla.Part19a.rt2 (s₀ / D ^ 2)
  have hc₂ : c₂ ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hD)
  set Q : E[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C w
  have hQdeg : Q.natDegree = 2 := by
    have hlt : (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree < 2 := by
      calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree
          ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C w).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp)
        _ < 2 := by decide
    have hlead : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc₂, Polynomial.natDegree_X_pow]
    rw [show Q = Polynomial.C c₂ * Polynomial.X ^ 2 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C w) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  set T := Finset.univ.filter (fun W : E => Q.eval W = 0)
  have hTcard : T.card ≤ 2 :=
    Char2Chowla.Part19a.card_filter_eval_eq_zero_le Q hQ0 2 (le_of_eq hQdeg)
  have hmaps : ∀ u ∈ F, U u ∈ T := by
    intro u hu
    obtain ⟨_, hβ⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hU2 : (U u) ^ 2 = ∑ η ∈ S, (u + η)⁻¹ := Char2Chowla.Part19a.rt2_sq _
    have hrt : Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) = c₁ * U u :=
      Char2Chowla.Part19a.rt2_mul _ _
    rw [hU2, ← hrt]
    change c₂ * (∑ η ∈ S, (u + η)⁻¹) +
      Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) + w = 0
    rw [add_comm (c₂ * _), hβ, CharTwo.add_self_eq_zero]
  have hfib : ∀ W ∈ T, (F.filter (fun u => U u = W)).card ≤ S.card := by
    intro W _
    have hsub : F.filter (fun u => U u = W) ⊆
        Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = W ^ 2) := by
      intro u hu
      have hm := Finset.mem_filter.mp hu
      have hnu : u ∉ S := (Finset.mem_filter.mp hm.1).2.1
      have hsq : (∑ η ∈ S, (u + η)⁻¹) = W ^ 2 := by
        rw [← hm.2]; exact (Char2Chowla.Part19a.rt2_sq _).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu, hsq⟩
    exact (Finset.card_le_card hsub).trans (card_recip_eq_le hS (W ^ 2))
  calc F.card ≤ T.card * S.card :=
        Char2Chowla.Part19a.card_le_mul_of_fiber_bound F T U S.card hmaps hfib
    _ ≤ 2 * S.card := Nat.mul_le_mul_right S.card hTcard

noncomputable def chiAbstractWithOffset {E : Type*} [Field E] [CharP E 2] [Fintype E]
    [DecidableEq E] (trE : E →+ ZMod 2) (D σ : E) (S : Finset E) (sMap : E → E)
    (x : E × E) : ℤ :=
  let u := x.1 + σ ^ 2 * x.2
  if u ∈ S then 0
  else Char2Chowla.Part2.signZ2
    (trE (∑ η ∈ S, (x.2 + sMap η + σ * D) ^ 3 / (D ^ 2 * (u + η))))

noncomputable def chiAbstract {E : Type*} [Field E] [CharP E 2] [Fintype E]
    [DecidableEq E] (trE : E →+ ZMod 2) (D σ : E) (S : Finset E) (x : E × E) : ℤ :=
  chiAbstractWithOffset trE D σ S (fun _ => 0) x

noncomputable def walsh2 {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (f : E × E → ℤ) (ζ : E × E) : ℤ :=
  ∑ x : E × E, f x * Char2Chowla.Part2.signZ2 (trE (ζ.1 * x.1 + ζ.2 * x.2))

private theorem sum_signZ2_tr_mul_eq_zero {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (htr : ∃ z, trE z ≠ 0) {c : E} (hc : c ≠ 0) :
    (∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * y))) = 0 := by
  obtain ⟨z, hz⟩ := htr
  have h1 : trE z = 1 :=
    ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (trE z)).resolve_left hz
  set y₀ : E := c⁻¹ * z
  have hcy₀ : trE (c * y₀) = 1 := by
    dsimp only [y₀]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, h1]
  set S := ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * y))
  have hshift : S = -S := by
    have hre : S = ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * (y + y₀))) :=
      (Fintype.sum_equiv (Equiv.addRight y₀) _ _ (fun _ => rfl)).symm
    calc S = ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * (y + y₀))) := hre
      _ = ∑ y : E, -(Char2Chowla.Part2.signZ2 (trE (c * y))) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [mul_add, map_add, hcy₀, Char2Chowla.Part2.signZ2_add]
          change Char2Chowla.Part2.signZ2 _ * (-1 : ℤ) = _; ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

private def castBits {α β : Type*} (f : α → β) (ds : List α)
    (ε : Fin ds.length → Bool) : Fin (ds.map f).length → Bool :=
  fun i => ε (i.cast (List.length_map f))

private theorem bitShiftSum_coord {E : Type*} [Field E] [CharP E 2]
    (σ : E) (ds : List (E × E)) (ε : Fin ds.length → Bool) :
    (bitShiftSum ds ε).1 + σ ^ 2 * (bitShiftSum ds ε).2 =
      bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2))
        (castBits (fun d => d.1 + σ ^ 2 * d.2) ds ε) := by
  unfold bitShiftSum castBits
  have h1 : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).1 =
      ∑ i : Fin ds.length, if ε i then ds[i].1 else 0 := by
    rw [Prod.fst_sum]; refine Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  have h2' : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).2 =
      ∑ i : Fin ds.length, if ε i then ds[i].2 else 0 := by
    rw [Prod.snd_sum]; refine Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  rw [h1, h2', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ => ⟨⟨b.1, by have := b.2; simp at this; exact this⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by cases hε : ε i <;> simp [hε])

private theorem gXY_phase_collapse {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z)
    (D σ : E) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0)
    (u : E) (hgood : ∀ ε : Fin (ds.map (fun d => d.1 + σ ^ 2 * d.2)).length → Bool,
      u + bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2)) ε ∉ S) :
    let du := ds.map (fun d => d.1 + σ ^ 2 * d.2)
    let Sk := iterSymmDiff du S
    let s₀ := δk.2
    let βu := Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
    ∃ c_u : ZMod 2, ∀ y : E,
      deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)
        (u + σ ^ 2 * (y + σ * D), y + σ * D) =
        Char2Chowla.Part2.signZ2 (trE (βu * y) + c_u) := by
  have h2 : (2 : E) = 0 := Char2Chowla.Part22a1.two_eq_zero_E
  intro du Sk s₀ βu
  let bShift : (Fin ds.length → Bool) → E := fun ε => (bitShiftSum ds ε).2
  let cB : (Fin ds.length → Bool) → (Fin du.length → Bool) :=
    castBits (fun d => d.1 + σ ^ 2 * d.2) ds
  let c_u : ZMod 2 := ∑ ε : Fin ds.length → Bool,
    trE (∑ η ∈ S,
      (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
        (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))
  refine ⟨c_u, fun y => ?_⟩
  set p : E × E := (u + σ ^ 2 * (y + σ * D), y + σ * D)
  have hp_u : p.1 + σ ^ 2 * p.2 = u := by
    dsimp only [p]; linear_combination (σ ^ 2 * (y + σ * D)) * h2
  have hp_y : p.2 + σ * D = y := by
    dsimp only [p]; linear_combination (σ * D) * h2
  rw [deltaList_append, deltaList_cons, deltaList_nil]
  unfold deltaOne
  rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits, ← Finset.prod_mul_distrib]
  have hpair : ∀ ε : Fin ds.length → Bool,
      chiAbstractWithOffset trE D σ S sMap (p + bitShiftSum ds ε) *
        chiAbstractWithOffset trE D σ S sMap (p + δk + bitShiftSum ds ε) =
      Char2Chowla.Part2.signZ2
        (trE ((s₀ * y ^ 2 + s₀ ^ 2 * y) * (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹)) +
          trE (∑ η ∈ S,
            (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
              (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))) := by
    intro ε
    have hsc : (bitShiftSum ds ε).1 + σ ^ 2 * (bitShiftSum ds ε).2 = bitShiftSum du (cB ε) :=
      bitShiftSum_coord σ ds ε
    have hu1 : (p + bitShiftSum ds ε).1 + σ ^ 2 * (p + bitShiftSum ds ε).2 = u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hsc
    have hu2 : (p + δk + bitShiftSum ds ε).1 + σ ^ 2 * (p + δk + bitShiftSum ds ε).2 =
        u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hku + hsc
    have hy1 : (p + bitShiftSum ds ε).2 + σ * D = y + bShift ε := by
      simp only [Prod.snd_add]; linear_combination hp_y
    have hy2 : (p + δk + bitShiftSum ds ε).2 + σ * D = y + s₀ + bShift ε := by
      simp only [Prod.snd_add]; linear_combination hp_y
    unfold chiAbstractWithOffset; dsimp only
    rw [hu1, hu2, ite_eq_right (hgood (cB ε)), ite_eq_right (hgood (cB ε)), ← Char2Chowla.Part2.signZ2_add]
    congr 1; rw [← map_add, ← map_add]; congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    have hb1 : (p + bitShiftSum ds ε).2 + sMap η + σ * D = y + (bShift ε + sMap η) := by
      linear_combination hy1
    have hb2 : (p + δk + bitShiftSum ds ε).2 + sMap η + σ * D = y + s₀ + (bShift ε + sMap η) := by
      linear_combination hy2
    rw [hb1, hb2]
    set c := bShift ε + sMap η
    have hcub : (y + c) ^ 3 + (y + s₀ + c) ^ 3 =
        (s₀ * y ^ 2 + s₀ ^ 2 * y) + (s₀ * c ^ 2 + s₀ ^ 2 * c + s₀ ^ 3) := by
      linear_combination ((y + c) ^ 3 + s₀ * (y ^ 2 + c ^ 2) + s₀ ^ 2 * (y + c) + 3 * s₀ * y * c) * h2
    calc (y + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) +
          (y + s₀ + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η))
        = ((y + c) ^ 3 + (y + s₀ + c) ^ 3) / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) := by ring
      _ = _ := by rw [hcub]; ring
  simp_rw [hpair, Char2Chowla.Part17f.prod_signZ2, Finset.sum_add_distrib]
  congr 1; dsimp only [c_u]; congr 1; rw [← map_sum]
  have hsum_inv : (∑ ε : Fin ds.length → Bool,
      (s₀ * y ^ 2 + s₀ ^ 2 * y) * ∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
      (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y ^ 2 +
        (s₀ ^ 2 / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y := by
    rw [← Finset.mul_sum]
    have hDinv : ∀ ε : Fin ds.length → Bool,
        (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
          (D ^ 2)⁻¹ * ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹ := fun ε => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun η _ => by rw [mul_inv]; congr 2; ring)
    simp_rw [hDinv, ← Finset.mul_sum]
    have hbij : (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹) =
        ∑ ε : Fin du.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du ε))⁻¹ := by
      refine Finset.sum_bij (fun ε _ => cB ε) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => funext (fun i => by
          have := congrFun h (i.cast (List.length_map _).symm)
          simpa [cB, castBits] using this))
        (fun b _ => ⟨fun i => b (i.cast (List.length_map _).symm), Finset.mem_univ _,
          funext (fun i => by simp [cB, castBits])⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_bits_eq_sum_iterSymmDiff du S (fun z => (u + z)⁻¹)]
    dsimp only [Sk]; ring
  rw [hsum_inv, map_add, Char2Chowla.Part19a.tr_mul_sq trE htr_sq, ← map_add, ← add_mul]

theorem lem_gen_kplus1_walsh_general {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| ≤
      2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
        (Fintype.card E : ℤ) := by
  have h2 : (2 : E) = 0 := Char2Chowla.Part22a1.two_eq_zero_E
  set du : List E := ds.map (fun d => d.1 + σ ^ 2 * d.2)
  set Sk : Finset E := iterSymmDiff du S
  set s₀ : E := δk.2
  set w : E := ζ.1 * σ ^ 2 + ζ.2
  let e : (E × E) ≃ (E × E) :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D)
      invFun := fun q => (q.1 + σ ^ 2 * (q.2 + σ * D), q.2 + σ * D)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * b + σ ^ 2 * (σ * D)) * h2)
        (by linear_combination (σ * D) * h2)
      right_inv := fun ⟨u, y⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * (y + σ * D)) * h2)
        (by linear_combination (σ * D) * h2) }
  let gXY : E → E → ℤ := fun u y =>
    deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap) (e.symm (u, y))
  have hwalsh_eq : |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| =
      |∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| := by
    have hsum : walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ =
        Char2Chowla.Part2.signZ2 (trE (w * (σ * D))) *
          ∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y)) := by
      unfold walsh2
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
      dsimp only [gXY]
      change _ = Char2Chowla.Part2.signZ2 (trE (w * (σ * D))) *
        (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap) (e.symm (e (a, b))) *
          Char2Chowla.Part2.signZ2 (trE (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D))))
      rw [e.symm_apply_apply]
      have hlin : ζ.1 * a + ζ.2 * b =
          w * (σ * D) + (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D)) := by
        dsimp only [w]; linear_combination -(ζ.1 * σ ^ 2 * b + (ζ.1 * σ ^ 2 + ζ.2) * (σ * D)) * h2
      rw [hlin, map_add, Char2Chowla.Part2.signZ2_add]; ring
    rw [hsum, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
  rw [hwalsh_eq]
  let β : E → E := fun u =>
    Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
  set Fsurv : Finset E := Finset.univ.filter (fun u : E => u ∉ Sk ∧ β u = w)
  have hcardF : Fsurv.card ≤ 2 * Sk.card := card_beta_eq_le hne D s₀ w hD hks
  have hinner : ∀ u : E,
      |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| ≤
        if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := by
    intro u
    by_cases hgood : ∀ ε : Fin du.length → Bool, u + bitShiftSum du ε ∉ S
    · have hu_not_Sk : u ∉ Sk := fun huSk => by
        obtain ⟨ε, η₀, hη₀, heq⟩ := mem_iterSymmDiff_subset_shifts du S huSk
        exact hgood ε (by rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact hη₀)
      obtain ⟨c_u, hc_u⟩ := gXY_phase_collapse trE htr_sq D σ S sMap ds δk hku u hgood
      by_cases hβ : β u = w
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not_Sk, hβ⟩)]
        calc |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))|
            ≤ ∑ y : E, |gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : E, (1 : ℤ) := Finset.sum_le_sum (fun y _ => by
              rw [show gXY u y = Char2Chowla.Part2.signZ2 (trE (β u * y) + c_u) from hc_u y,
                abs_mul, Char2Chowla.Part2.abs_signZ2, Char2Chowla.Part2.abs_signZ2, mul_one])
          _ = (Fintype.card E : ℤ) := by simp
      · rw [ite_eq_right (fun hm => hβ (Finset.mem_filter.mp hm).2.2)]
        have hzero : (∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))) = 0 := by
          have hrew : ∀ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y)) =
              Char2Chowla.Part2.signZ2 (c_u + trE (ζ.1 * u)) *
                Char2Chowla.Part2.signZ2 (trE ((β u + w) * y)) := fun y => by
            have hgy : gXY u y = Char2Chowla.Part2.signZ2 (trE (β u * y) + c_u) := hc_u y
            have hlin1 : trE (ζ.1 * u + w * y) = trE (ζ.1 * u) + trE (w * y) := map_add _ _ _
            have hlin2 : trE ((β u + w) * y) = trE (β u * y) + trE (w * y) := by rw [add_mul, map_add]
            rw [hgy, ← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add, hlin1, hlin2]
            congr 1; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [sum_signZ2_tr_mul_eq_zero trE htr
            (fun h0 => hβ ((Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp h0)), mul_zero]
        rw [hzero, abs_zero]
    · push Not at hgood; obtain ⟨ε₀, hε₀⟩ := hgood
      let ε₁ : Fin ds.length → Bool := fun i => ε₀ (i.cast (by simp [du]))
      have hcB_eq : castBits (fun d => d.1 + σ ^ 2 * d.2) ds ε₁ = ε₀ :=
        funext (fun i => by simp [castBits, ε₁])
      have hg0 : ∀ y : E, gXY u y = 0 := fun y => by
        dsimp only [gXY]
        rw [deltaList_append, deltaList_cons, deltaList_nil]; unfold deltaOne
        rw [deltaList_eq_prod_bits]
        have h1 : (∏ ε : Fin ds.length → Bool,
            chiAbstractWithOffset trE D σ S sMap (e.symm (u, y) + bitShiftSum ds ε)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ε₁) ?_
          unfold chiAbstractWithOffset; dsimp only
          have hcoord : (e.symm (u, y) + bitShiftSum ds ε₁).1 +
              σ ^ 2 * (e.symm (u, y) + bitShiftSum ds ε₁).2 = u + bitShiftSum du ε₀ := by
            have he0 : (e.symm (u, y)).1 + σ ^ 2 * (e.symm (u, y)).2 = u :=
              congrArg Prod.fst (e.apply_symm_apply (u, y))
            have hsc : (bitShiftSum ds ε₁).1 + σ ^ 2 * (bitShiftSum ds ε₁).2 = bitShiftSum du ε₀ := by
              have := bitShiftSum_coord σ ds ε₁; rwa [hcB_eq] at this
            simp only [Prod.fst_add, Prod.snd_add]; linear_combination he0 + hsc
          rw [hcoord, ite_eq_left hε₀]
        rw [h1, zero_mul]
      simp_rw [hg0, zero_mul, Finset.sum_const_zero, abs_zero]; split_ifs <;> positivity
  calc |∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))|
      ≤ ∑ u : E, |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : E, if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := Finset.sum_le_sum (fun u _ => hinner u)
    _ = (Fsurv.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Sk.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (Nat.cast_nonneg _)
    _ = 2 * (Sk.card : ℤ) * (Fintype.card E : ℤ) := by ring

theorem lem_gen_kplus1_walsh {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstract trE D σ S)) ζ| ≤
      2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
        (Fintype.card E : ℤ) :=
  lem_gen_kplus1_walsh_general trE htr_sq htr D σ hD S (fun _ => 0) ds δk hku hks hne ζ

theorem lem_gen_kplus1_walsh_cor {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| ≤
      2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by
  have h1 := lem_gen_kplus1_walsh_general trE htr_sq htr D σ hD S sMap ds δk hku hks hne ζ
  have h2 : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card ≤ 2 ^ ds.length * S.card := by
    have := card_iterSymmDiff_le (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S
    simpa using this
  have h2z : ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) ≤
      2 ^ ds.length * (S.card : ℤ) := by exact_mod_cast h2
  calc |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ|
      ≤ 2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
          (Fintype.card E : ℤ) := h1
    _ ≤ 2 * (2 ^ ds.length * (S.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2z (by norm_num)) (Nat.cast_nonneg _)
    _ = 2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by rw [pow_succ]; ring

private theorem chiMultiP_eq_chiAbstract
    {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    ∃ sMap : AdjoinRoot P → AdjoinRoot P,
      (poleSet P U).card = U.card ∧
      ∀ x : (ZMod 2)[X] × (ZMod 2)[X],
        chiMultiP M U P x =
          chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2) := by
  let sMap : AdjoinRoot P → AdjoinRoot P := fun η =>
    if h : ∃ v ∈ U, Char2Chowla.Part17b.etaLocal P v = η then
      AdjoinRoot.mk P (Char2Chowla.Part5.split1 (Classical.choose h))
    else 0
  have heta_inj : Set.InjOn (fun v => Char2Chowla.Part17b.etaLocal P v) (U : Set (ZMod 2)[X]) := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne'
    have h0 : Char2Chowla.Part17b.etaLocal P v₁ + Char2Chowla.Part17b.etaLocal P v₂ = 0 := by
      dsimp only at heq; rw [heq, CharTwo.add_self_eq_zero]
    have hpc : poleCoord P (splitPair (v₁ + v₂)) = 0 := by
      rw [splitPair_add, poleCoord_add]; exact h0
    have hdvd := (poleCoord_eq_zero_iff P _).mp hpc
    rw [frobNormMap_splitPair] at hdvd
    exact hUinj v₁ hv₁ v₂ hv₂ hne' hdvd
  have hsMap_spec : ∀ v ∈ U, sMap (Char2Chowla.Part17b.etaLocal P v) =
      AdjoinRoot.mk P (Char2Chowla.Part5.split1 v) := by
    intro v hv
    have hex : ∃ w ∈ U, Char2Chowla.Part17b.etaLocal P w = Char2Chowla.Part17b.etaLocal P v :=
      ⟨v, hv, rfl⟩
    unfold sMap; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [heta_inj hspec.1 hv hspec.2]
  refine ⟨sMap, Finset.card_image_of_injOn heta_inj, fun x => ?_⟩
  unfold chiMultiP; rw [dite_eq_left hIrr]
  have haux : @chiMultiPaux P M U (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
      (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) x =
      chiMultiPaux P M U hP x := by
    unfold chiMultiPaux poleCoord poleSet Char2Chowla.Part17c.localPhiSimple
      Char2Chowla.Part17b.sigmaRoot Char2Chowla.Part17b.etaLocal
    have hsub : ∀ (a b : Fintype (AdjoinRoot P)), a = b := fun a b => Subsingleton.elim a b
    cases hsub (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) ‹_›
    rfl
  rw [haux]; unfold chiMultiPaux chiAbstractWithOffset poleCoord; dsimp only
  split_ifs with hc
  · rfl
  · congr 1
    unfold Char2Chowla.Part17c.localPhiSimple
    rw [← map_sum (Char2Chowla.Part17b.trE P hP)]; congr 1
    unfold poleSet; rw [Finset.sum_image (fun a ha b hb h => heta_inj ha hb h)]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hsMap_spec v hv]; unfold Char2Chowla.Part17b.etaLocal
    simp only [map_add]; congr 1; congr 1; ring

theorem abs_localWalsh_deltaList_chiMultiP_le
    {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hP1 : P ∣ M) (hP2 : ¬ (P ^ 2 ∣ M))
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List ((ZMod 2)[X] × (ZMod 2)[X])) (δk : (ZMod 2)[X] × (ZMod 2)[X])
    (hku : P ∣ frobNormMap δk) (hks : ¬ (P ∣ δk.2))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (poleCoord P)) (poleSet P U)).Nonempty)
    (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P
      (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) u t| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (2 : ℤ) ^ P.natDegree := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  obtain ⟨ι, hι⟩ := Char2Chowla.Part17g.exists_inv_derivative hP h1 hIrr
  rw [Char2Chowla.Part17g.localWalsh_eq_walshAdjoin hP h1
    (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) hι u t]
  set p₁ : AdjoinRoot P := AdjoinRoot.mk P (ι * u)
  set p₂ : AdjoinRoot P := AdjoinRoot.mk P (ι * t)
  obtain ⟨sMap, hcardU, hchi_eq⟩ := chiMultiP_eq_chiAbstract (M := M) hP hIrr hUinj
  let mkPair : ((ZMod 2)[X] × (ZMod 2)[X]) → (AdjoinRoot P × AdjoinRoot P) :=
    fun x => (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2)
  have hmk_add : ∀ x y, mkPair (x + y) = mkPair x + mkPair y := fun x y =>
    Prod.ext (map_add _ _ _) (map_add _ _ _)
  have hdelta_eq : ∀ (l : List ((ZMod 2)[X] × (ZMod 2)[X])) (x : (ZMod 2)[X] × (ZMod 2)[X]),
      deltaList l (chiMultiP M U P) x =
        deltaList (l.map mkPair)
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (mkPair x) := by
    intro l
    have hgen : ∀ (f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ)
        (g : (AdjoinRoot P × AdjoinRoot P) → ℤ),
        (∀ y, f y = g (mkPair y)) →
        ∀ y, deltaList l f y = deltaList (l.map mkPair) g (mkPair y) := by
      induction l with
      | nil => intro f g hfg y; exact hfg y
      | cons d l' ih =>
        intro f g hfg y
        simp only [List.map_cons, deltaList_cons]
        exact ih (deltaOne d f) (deltaOne (mkPair d) g)
          (fun z => by unfold deltaOne; rw [hfg z, hfg (z + d), hmk_add]) y
    exact hgen (chiMultiP M U P) _ hchi_eq
  have hbridge : Char2Chowla.Part17g.walshAdjoin P hP
      (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) p₁ p₂ =
      walsh2 (Char2Chowla.Part17b.trE P hP)
        (deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap)) (p₁, p₂) := by
    unfold Char2Chowla.Part17g.walshAdjoin walsh2
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hpt : ∀ (a b : Polynomial.degreeLT (ZMod 2) P.natDegree),
        deltaList (ds ++ [δk]) (chiMultiP M U P) (a.1, b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) =
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) := fun a b => by
      congr 1; simpa [mkPair] using hdelta_eq (ds ++ [δk]) (a.1, b.1)
    simp_rw [hpt]
    have hinner : ∀ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
              (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
              (poleSet P U) sMap) (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))) =
        ∑ b : AdjoinRoot P,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
              (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
              (poleSet P U) sMap) (AdjoinRoot.mk P a.1, b) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)) := fun a =>
      Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun b =>
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (AdjoinRoot.mk P a.1, b) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)))
    simp_rw [hinner]
    exact Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun a =>
      ∑ b : AdjoinRoot P,
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (a, b) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (p₁ * a + p₂ * b)))
  rw [hbridge]
  have hD : Char2Chowla.Part17b.dLocal P M ≠ 0 := Char2Chowla.Part17b.dLocal_ne_zero P M hP1 hP2
  have hku' : (mkPair δk).1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * (mkPair δk).2 = 0 :=
    (poleCoord_eq_zero_iff P δk).mpr hku
  have hks' : (mkPair δk).2 ≠ 0 := fun h0 => hks (AdjoinRoot.mk_eq_zero.mp h0)
  have hmap_eq : (ds.map mkPair).map (fun d => d.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * d.2) =
      ds.map (poleCoord P) := by rw [List.map_map]; rfl
  have hne' : (iterSymmDiff ((ds.map mkPair).map
      (fun d => d.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * d.2)) (poleSet P U)).Nonempty := by
    rwa [hmap_eq]
  have hbound := lem_gen_kplus1_walsh_cor (Char2Chowla.Part17b.trE P hP)
    (Char2Chowla.Part17b.trE_sq hP h1) (Char2Chowla.Part17b.trE_ne_zero hP h1 hIrr)
    (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P) hD
    (poleSet P U) sMap (ds.map mkPair) (mkPair δk) hku' hks' hne' (p₁, p₂)
  rw [List.length_map, Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP, Nat.cast_pow, Nat.cast_ofNat] at hbound
  rwa [hcardU] at hbound

end Char2Chowla.Part24a2

end Merged_Part24a2GenKPlusOneWalsh
