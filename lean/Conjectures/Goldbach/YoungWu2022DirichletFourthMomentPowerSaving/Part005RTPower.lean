import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M05
import Mathlib.Analysis.Complex.Polynomial.Basic
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M07

-- RTPower. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section
namespace RamanujanPeterssonGeneral
open ModularForm UpperHalfPlane CongruenceSubgroup
noncomputable def coeff {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff n
def IsHeckeEigenformAt {N : ℕ} {k : ℤ} (f : CuspForm (Gamma0 N) k) (p : ℕ) (c : ℂ) : Prop :=
  ∀ n : ℕ, coeff f (p * n) + (if p ∣ n then (p : ℂ) ^ (k - 1) * coeff f (n / p) else 0) =
    c * coeff f n
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
def ramanujanRadius (p : ℕ) (k : ℤ) : ℝ := (p : ℝ) ^ (((k : ℝ) - 1) / 2)
def heckeSeq {V : Type*} [AddCommGroup V] [Module ℂ V] (Tp D : V →ₗ[ℂ] V) (p : ℕ) (k : ℤ) :
    ℕ → (V →ₗ[ℂ] V)
  | 0 => (2 : ℂ) • LinearMap.id
  | 1 => Tp
  | (n + 2) => Tp ∘ₗ heckeSeq Tp D p k (n + 1) - ((p : ℂ) ^ (k - 1)) • (D ∘ₗ heckeSeq Tp D p k n)
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open Finset
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
end RamanujanPeterssonGeneral
end
end

-- RTAction. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def polyActW (w : ℕ) (M : Mat2) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring
abbrev PVec (N : ℕ) := Fin 2 → ZMod N
def matN (N : ℕ) (M : Mat2) : Matrix (Fin 2) (Fin 2) (ZMod N) := M.map (Int.cast)
def rowAct (N : ℕ) (x : PVec N) (M : Mat2) : PVec N := Matrix.vecMul x (matN N M)
abbrev FunN (N : ℕ) := PVec N → ℂ[X]
def actN (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : FunN N →ₗ[ℂ] FunN N where
  toFun Φ y := ∑ x with rowAct N x M = y, polyActW w M (Φ x)
  map_add' Φ Ψ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Φ := by ext1 y; simp [Finset.smul_sum]
def algActN (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : FunN N →ₗ[ℂ] FunN N :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • actN N w M
def VN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  { carrier := {Φ | ∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧ (addOrderOf v ≠ N → Φ v = 0) ∧ Φ (-v) = Φ v}, add_mem' := fun {Φ Ψ} hΦ hΨ v =>
      ⟨add_mem (hΦ v).1 (hΨ v).1, fun h => by simp [(hΦ v).2.1 h, (hΨ v).2.1 h],
        by simp [(hΦ v).2.2, (hΨ v).2.2]⟩
    zero_mem' v := ⟨zero_mem _, fun _ => rfl, rfl⟩
    smul_mem' c {Φ} hΦ v :=
      ⟨Submodule.smul_mem _ c (hΦ v).1, fun h => by simp [(hΦ v).2.1 h], by simp [(hΦ v).2.2]⟩ }
def WN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS)) ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
def IndT (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (actN N w matT - LinearMap.id)
def CN (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (FunN N) :=
  (IndT N w).map (algActN N w (hk matS - 1))
def CNW (N : ℕ) [NeZero N] (w : ℕ) : Submodule ℂ (WN N w) :=
  (CN N w).comap (WN N w).subtype
abbrev VMod (N : ℕ) [NeZero N] (w : ℕ) := WN N w ⧸ CNW N w
open Classical in
def restrictOp {N : ℕ} (W : Submodule ℂ (FunN N)) (f : FunN N →ₗ[ℂ] FunN N) : W →ₗ[ℂ] W :=
  if h : ∀ x ∈ W, f x ∈ W then f.restrict h else 0
open Classical in
def opV (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : VMod N w →ₗ[ℂ] VMod N w :=
  if h : CNW N w ≤ (CNW N w).comap (restrictOp (WN N w) (algActN N w ξ)) then
    (CNW N w).mapQ (CNW N w) (restrictOp (WN N w) (algActN N w ξ)) h
  else 0
def pScal (s : ℕ) : Mat2 := !![(s : ℤ), 0; 0, (s : ℤ)]
def Dalg (p w : ℕ) : HeckeAlg := ((p : ℚ) ^ w)⁻¹ • hk (pScal p)
def pzT (n : ℕ) : HeckeAlg := if h : 1 ≤ n then pzElem n h else 0
def bdryTr (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) (algActN N w (hk (pScal s) * heckeInfty m)))
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem polyActW_eq_hom (w : ℕ) (M : Mat2) (P : ℂ[X]) :
    polyActW w M P =
      hom w (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) P := by
  simp only [polyActW, hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hom_polyActW (w : ℕ) (M : Mat2) (s t P : ℂ[X]) :
    hom w s t (polyActW w M P) =
      hom w (C (M 0 0 : ℂ) * s + C (M 0 1 : ℂ) * t) (C (M 1 0 : ℂ) * s + C (M 1 1 : ℂ) * t) P := by
  have hlin : ∀ a b : ℂ, hom 1 s t (C a * X + C b) = C a * s + C b * t := by
    intro a b
    simp [hom_apply, Finset.sum_range_succ, coeff_C_mul, coeff_X, coeff_C]
    ring
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom w M P]
  conv_rhs => rw [hom_apply w _ _ P]
  conv_lhs => rw [hom_apply w _ _ P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [hom_C_mul]
  have hm := hom_mul i (w - i) s t ((C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    ((C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)]))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)]))
  rw [Nat.add_sub_cancel' (by omega)] at hm
  rw [hm, hom_pow _ _ _ (hdeg _ _), hom_pow _ _ _ (hdeg _ _), hlin, hlin]
theorem polyActW_mul (w : ℕ) (M N : Mat2) (P : ℂ[X]) :
    polyActW w (M * N) P = polyActW w N (polyActW w M P) := by
  rw [polyActW_eq_hom w N, hom_polyActW, polyActW_eq_hom w (M * N)]
  refine congrArg₂ (fun x y : ℂ[X] => hom w x y P) ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem polyActW_mem (w : ℕ) (M : Mat2) (P : ℂ[X]) : polyActW w M P ∈ degreeLT ℂ (w + 1) := by
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom, hom_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := w) ?_) (by exact_mod_cast Nat.lt_succ_self w)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_pow_le (p := C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (n := i)
  have h2 := natDegree_pow_le (p := C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) (n := w - i)
  have h3 := hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)
  have h4 := hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)
  have h5 := natDegree_mul_le (p := (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    (q := (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
  have h6 : (C (P.coeff i)).natDegree = 0 := natDegree_C _
  have : i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)).natDegree ≤ i := by nlinarith
  have : (w - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)).natDegree ≤ w - i := by nlinarith
  omega
theorem polyActW_one (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hd : P.natDegree < w + 1 := by
    rw [mem_degreeLT] at hP
    exact (natDegree_lt_iff_degree_lt hP0).mpr hP
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  simp [polyActW, ← C_mul_X_pow_eq_monomial]
theorem polyActW_neg (w : ℕ) (hw : Even w) (M : Mat2) : polyActW w (-M) = polyActW w M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (w - i)]
  have h10 : (-1 : ℂ[X]) ^ i * (-1) ^ (w - i) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; exact hw.neg_one_pow
  calc _ = C (P.coeff i) * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
        (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) * ((-1 : ℂ[X]) ^ i * (-1) ^ (w - i)) := by ring
    _ = _ := by rw [h10, mul_one]
theorem matN_mul (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem matN_one (N : ℕ) : matN N 1 = 1 := by
  unfold matN
  exact Matrix.map_one (Int.castRingHom (ZMod N)) (map_zero _) (map_one _)
theorem matN_neg (N : ℕ) (M : Mat2) : matN N (-M) = -matN N M := by
  ext i j; simp [matN]
theorem rowAct_mul (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N x (M * M') = rowAct N (rowAct N x M) M' := by
  simp [rowAct, matN_mul, Matrix.vecMul_vecMul]
theorem rowAct_one (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  simp [rowAct, matN_one]
theorem rowAct_neg_mat (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N x (-M) = -rowAct N x M := by
  simp [rowAct, matN_neg, Matrix.vecMul_neg]
theorem rowAct_neg_vec (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem actN_apply (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ : FunN N) (y : PVec N) :
    actN N w M Φ y = ∑ x with rowAct N x M = y, polyActW w M (Φ x) := rfl
theorem actN_mul (N : ℕ) [NeZero N] (w : ℕ) (M M' : Mat2) (Φ : FunN N) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  classical
  ext1 y
  rw [actN_apply, actN_apply]
  simp only [actN_apply, map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := {x | rowAct N x (M * M') = y})
    (t := {z | rowAct N z M' = y}) (g := fun x => rowAct N x M)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : rowAct N x M = z
    · simp [h, rowAct_mul, hz, polyActW_mul]
    · simp [h]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx, rowAct_mul]
theorem algActN_eq_sum (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (s : Finset Mat2)
    (h : ξ.coeff.support ⊆ s) :
    algActN N w ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) • actN N w M := by
  unfold algActN
  refine Finset.sum_subset h fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]; simp
theorem rowAct_inj (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective fun x : PVec N => rowAct N x M := by
  have hd : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      unfold matN
      exact (RingHom.map_det (Int.castRingHom (ZMod N)) M).symm
    rw [this]; exact hM
  intro x y h
  have h1 : (matN N M) * (matN N M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have := congrArg (fun z => Matrix.vecMul z (matN N M)⁻¹) h
  simpa [rowAct, Matrix.vecMul_vecMul, h1] using this
theorem rowAct_addOrderOf (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let f : PVec N →+ PVec N :=
    AddMonoidHom.mk' (fun x : PVec N => rowAct N x M) (fun a b => by simp [rowAct, Matrix.add_vecMul])
  exact addOrderOf_injective f (rowAct_inj N M hM) x
theorem actN_neg_mat (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2) (Φ : FunN N)
    (hΦ : ∀ v, Φ (-v) = Φ v) : actN N w (-M) Φ = actN N w M Φ := by
  ext1 y
  rw [actN_apply, actN_apply, polyActW_neg w hw]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec]; rw [rowAct_neg_mat] at hx; exact hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec, rowAct_neg_mat, hx, neg_neg]
  · intro x _; simp
  · intro x _; simp
  · intro x _; rw [hΦ]
theorem algActN_add (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) :
    algActN N w (ξ + η) = algActN N w ξ + algActN N w η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActN_eq_sum N w (ξ + η) _ hs, algActN_eq_sum N w ξ (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_left, algActN_eq_sum N w η (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; push_cast; rw [add_smul]
theorem algActN_zero (N : ℕ) [NeZero N] (w : ℕ) : algActN N w 0 = 0 := by
  have := algActN_add N w 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this
theorem algActN_sub (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) :
    algActN N w (ξ - η) = algActN N w ξ - algActN N w η := by
  have := algActN_add N w (ξ - η) η
  rw [sub_add_cancel] at this
  rw [this]; abel
theorem algActN_smul (N : ℕ) [NeZero N] (w : ℕ) (c : ℚ) (ξ : HeckeAlg) :
    algActN N w (c • ξ) = (c : ℂ) • algActN N w ξ := by
  classical
  rw [algActN_eq_sum N w (c • ξ) ξ.coeff.support (by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul)]
  unfold algActN
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]; push_cast; rfl
theorem algActN_hk (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : algActN N w (hk M) = actN N w M := by
  classical
  have hs : (hk M).coeff.support ⊆ {M} := by
    simp only [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [algActN_eq_sum N w _ _ hs, Finset.sum_singleton]
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
theorem algActN_one (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w 1 Φ = Φ := by
  have h1 : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algActN_hk]
  ext1 y
  rw [actN_apply]
  simp [rowAct_one, Finset.filter_eq', polyActW_one w _ (hΦ y).1]
theorem algActN_mul (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction η using MonoidAlgebra.induction_on with
    | of N' =>
      have : hk M * hk N' = hk (M * N') := (map_mul (MonoidAlgebra.of ℚ Mat2) M N').symm
      rw [this, algActN_hk, algActN_hk, algActN_hk, actN_mul]
    | add x y hx hy =>
      rw [mul_add, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]
theorem actN_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w := by
  refine fun v => ⟨?_, fun h => ?_, ?_⟩
  · rw [actN_apply]
    exact Submodule.sum_mem _ fun x _ => polyActW_mem w M _
  · rw [actN_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x ≠ N := by
      rw [← rowAct_addOrderOf N M hM x, hx]; exact h
    rw [(hΦ x).2.1 hx']; simp
  · rw [actN_apply, actN_apply]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x _; simp
    · intro x _; simp
    · intro x _; rw [(hΦ x).2.2]
theorem algActN_pmEq (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) {ξ η : HeckeAlg} (h : PMEq ξ η)
    (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = algActN N w η Φ := by
  have key : ∀ x ∈ pmSpan, algActN N w x Φ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algActN_sub, algActN_hk, algActN_hk, LinearMap.sub_apply,
        actN_neg_mat N w hw M Φ (fun v => (hΦ v).2.2), sub_self]
    | zero => rw [algActN_zero]; rfl
    | add x y _ _ hx hy => rw [algActN_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [algActN_smul, LinearMap.smul_apply, hx, smul_zero]
  have := key _ h
  rwa [algActN_sub, LinearMap.sub_apply, sub_eq_zero] at this
theorem finiteDimensional_VMod (N : ℕ) [NeZero N] (w : ℕ) : FiniteDimensional ℂ (VMod N w) := by
  haveI : FiniteDimensional ℂ (VN N w) := by
    let f : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
      { toFun := fun Φ v => ⟨Φ.1 v, (Φ.2 v).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    haveI : FiniteDimensional ℂ (degreeLT ℂ (w + 1)) :=
      LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
    refine Module.Finite.of_injective f fun Φ Ψ h => Subtype.ext (funext fun v => ?_)
    exact congrArg Subtype.val (congrFun h v)
  haveI : FiniteDimensional ℂ (WN N w) :=
    Module.Finite.of_injective (Submodule.inclusion (show WN N w ≤ VN N w from fun Φ h => h.1.1))
      (Submodule.inclusion_injective _)
  unfold VMod
  infer_instance
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def matTinv : Mat2 := !![1, -1; 0, 1]
theorem matT_mul_matTinv : matT * matTinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, matTinv, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_matS : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_eq : matS = matTinv * matU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_matU : matS * matU = matTinv * (matU * matU) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_UU : matS * (matU * matU) = -matTinv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem hk_mul_hk (a b : Mat2) : hk a * hk b = hk (a * b) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) a b).symm
theorem hk_one_eq : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
theorem algActN_sub_apply (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Φ : FunN N) :
    algActN N w (ξ - η) Φ = algActN N w ξ Φ - algActN N w η Φ := by
  rw [algActN_sub, LinearMap.sub_apply]
theorem actN_one_apply (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w 1 Φ = Φ := by
  rw [← algActN_hk, ← hk_one_eq]; exact algActN_one N w Φ hΦ
theorem det_unit_of_coprime (N : ℕ) (m : ℕ) (hm : m.Coprime N) (M : Mat2) (h : M.det = m) :
    IsUnit ((M.det : ℤ) : ZMod N) := by
  rw [h, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime m N).mpr hm
theorem algActN_mem_VN_of_supp (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w ξ Φ ∈ VN N w := by
  rw [algActN_eq_sum N w ξ ξ.coeff.support le_rfl, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (actN_mem_VN N w hw M (det_unit_of_coprime N m hm M (hS M hM)) Φ hΦ)
theorem algActN_sum {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (f : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, f i) = ∑ i ∈ s, algActN N w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]
theorem algActN_heckeInfty_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  rw [Nat.mem_divisors] at ha
  have : (!![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] : Mat2).det = (m : ℤ) := by
    rw [Matrix.det_fin_two_of]
    have := Nat.mul_div_cancel' ha.1
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  exact det_unit_of_coprime N m hm _ this
theorem pScal_det_unit (N s : ℕ) (hs : s.Coprime N) : IsUnit (((pScal s).det : ℤ) : ZMod N) :=
  det_unit_of_coprime N (s * s) (Nat.Coprime.mul_left hs hs) _ (by
    simp [pScal, Matrix.det_fin_two_of])
theorem pScal_commute (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    rw [hk_mul_hk, hk_mul_hk]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]
theorem algActN_comm_pScal (N : ℕ) [NeZero N] (w : ℕ) (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s)) (algActN N w ξ Φ) = algActN N w ξ (algActN N w (hk (pScal s)) Φ) := by
  rw [← algActN_mul N w ξ _ Φ hΦ, ← algActN_mul N w _ ξ Φ hΦ, pScal_commute]
end RamanujanPeterssonGeneral
end

noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def Lleft : Submodule ℚ HeckeAlg := LinearMap.range (LinearMap.mulLeft ℚ (1 - hk matT))
def Gm (A : ℕ) (c : ℤ) (D : ℕ) : HeckeAlg := hk !![(A : ℤ), c; 0, (D : ℤ)]
lemma Gm_mul (A : ℕ) (c : ℤ) (D : ℕ) (A' : ℕ) (c' : ℤ) (D' : ℕ) :
    Gm A c D * Gm A' c' D' = Gm (A * A') (A * c' + c * D') (D * D') := by
  unfold Gm
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma hk_matT : hk matT = Gm 1 1 1 := by
  unfold Gm matT; congr 1
lemma T_mul_Gm (A : ℕ) (c : ℤ) (D : ℕ) : hk matT * Gm A c D = Gm A (c + D) D := by
  rw [hk_matT, Gm_mul]; congr 1 <;> simp
lemma mem_Lleft_of {x η : HeckeAlg} (h : x = (1 - hk matT) * η) : x ∈ Lleft :=
  ⟨η, h.symm⟩
lemma Gm_red (A : ℕ) (c : ℤ) (D : ℕ) : Gm A c D - Gm A (c + D) D ∈ Lleft := by
  refine mem_Lleft_of (η := Gm A c D) ?_
  rw [sub_mul, one_mul, T_mul_Gm]
lemma Gm_shift (A : ℕ) (c : ℤ) (D : ℕ) (j : ℤ) :
    Lleft.mkQ (Gm A (c + j * D) D) = Lleft.mkQ (Gm A c D) := by
  have key : ∀ c : ℤ, Lleft.mkQ (Gm A (c + D) D) = Lleft.mkQ (Gm A c D) := by
    intro c
    have := Gm_red A c D
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa using neg_mem this
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have := key (c + i * D)
    rw [show c + ((i : ℤ) + 1) * D = c + i * D + D by ring, this, ih]
  | pred i ih =>
    have := key (c + (-(i : ℤ) - 1) * D)
    rw [show c + (-(i : ℤ) - 1) * D + D = c + -(i : ℤ) * D by ring] at this
    rw [← this, ih]
lemma sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d s : ℕ) (hd : 0 < d) :
    ∑ b ∈ range d, f ((s + b) % d) = ∑ b ∈ range d, f b := by
  have hinj : Set.InjOn (fun b => (s + b) % d) (range d : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    have : (s + x) ≡ (s + y) [MOD d] := hxy
    have := Nat.ModEq.add_left_cancel' s this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  have himg : (range d).image (fun b => (s + b) % d) = range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨b, _, rfl⟩ := hx
      exact Nat.mod_lt _ hd
    · rw [card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [sum_image hinj]
lemma Gm_mod (A q d : ℕ) (n : ℕ) :
    Lleft.mkQ (Gm A (q * n) (q * d)) = Lleft.mkQ (Gm A (q * (n % d : ℕ)) (q * d)) := by
  have h := Gm_shift A (q * (n % d : ℕ)) (q * d) (n / d : ℕ)
  rw [← h]
  congr 2
  have : (n % d : ℕ) + d * (n / d : ℕ) = n := Nat.mod_add_div n d
  have h2 : ((n % d : ℕ) : ℤ) + d * ((n / d : ℕ) : ℤ) = n := by exact_mod_cast this
  simp only [Nat.cast_mul]
  linear_combination (q : ℤ) * (-h2)
lemma sum_Gm_shift (A q d s : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (∑ b ∈ range d, Gm A (q * (b : ℤ)) (q * d)) := by
  rw [map_sum, map_sum]
  have : ∀ b ∈ range d, Lleft.mkQ (Gm A (q * ((s + b : ℕ) : ℤ)) (q * d)) =
      Lleft.mkQ (Gm A (q * (((s + b) % d : ℕ) : ℤ)) (q * d)) := fun b _ => Gm_mod A q d (s + b)
  rw [sum_congr rfl this]
  exact sum_range_shift (fun b => Lleft.mkQ (Gm A (q * (b : ℤ)) (q * d))) d s hd
lemma heckeInfty_eq (n : ℕ) :
    heckeInfty n = ∑ a ∈ n.divisors, ∑ b ∈ range (n / a), Gm a b (n / a) := rfl
lemma heckeInfty_mul_T_class (n : ℕ) (hn : 1 ≤ n) :
    Lleft.mkQ (heckeInfty n * hk matT) = Lleft.mkQ (heckeInfty n) := by
  rw [heckeInfty_eq, Finset.sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun a ha => ?_
  have hd : 0 < n / a := Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha)
  rw [Finset.sum_mul, hk_matT]
  have : ∀ b ∈ range (n / a), Gm a b (n / a) * Gm 1 1 1 =
      Gm a (((1 : ℕ) : ℤ) * ((a + b : ℕ) : ℤ)) (1 * (n / a)) := by
    intro b _
    rw [Gm_mul]; congr 1 <;> simp
  rw [sum_congr rfl this, sum_Gm_shift a 1 (n / a) a hd, map_sum]
  simp
lemma Yblock (p A d : ℕ) (hd : 0 < d) :
    Lleft.mkQ (∑ b ∈ range d, ∑ b' ∈ range p,
        Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (p • ∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
  rw [sum_comm, map_sum]
  have h1 : ∀ b' ∈ range p, Lleft.mkQ (∑ b ∈ range d,
      Gm (p * A) (((p * A : ℕ) : ℤ) * b' + b * p) (d * p)) =
      Lleft.mkQ (∑ c ∈ range d, Gm (p * A) (p * (c : ℤ)) (p * d)) := by
    intro b' _
    rw [← sum_Gm_shift (p * A) p d (A * b') hd]
    refine congrArg Lleft.mkQ (sum_congr rfl fun b _ => ?_)
    rw [mul_comm d p]
    congr 2
    push_cast; ring
  rw [sum_congr rfl h1, sum_const, card_range, map_nsmul]
lemma sum_range_mul_add {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p N : ℕ) :
    ∑ b ∈ range N, ∑ b' ∈ range p, f (b' + p * b) = ∑ c ∈ range (p * N), f c := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [add_comm]
lemma heckeInfty_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    heckeInfty (p ^ k) = ∑ i ∈ range (k + 1), ∑ b ∈ range (p ^ (k - i)),
      Gm (p ^ i) b (p ^ (k - i)) := by
  rw [heckeInfty_eq, Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  simp [Nat.pow_div this hp.pos]
lemma heckeInfty_prime (p : ℕ) (hp : p.Prime) :
    heckeInfty p = (∑ b ∈ range p, Gm 1 b p) + Gm p 0 1 := by
  have := heckeInfty_pow p hp 1
  rw [pow_one] at this
  rw [this]
  simp [sum_range_succ]
def rowP (p m i : ℕ) : HeckeAlg :=
  ∑ b ∈ range (p ^ (m + 1 - i)), Gm (p ^ i) b (p ^ (m + 1 - i))
lemma rowP_mul_diag (p m i : ℕ) (hi : i ≤ m + 1) :
    rowP p m i * Gm p 0 1 =
      ∑ b ∈ range (p ^ (m + 2 - (i + 1))), Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) := by
  have h : m + 2 - (i + 1) = m + 1 - i := by omega
  rw [h, rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ]
lemma rowP_mul_off (p m i : ℕ) :
    rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ b ∈ range (p ^ (m + 1 - i)), ∑ b' ∈ range p,
        Gm (p ^ i) (((p ^ i : ℕ) : ℤ) * b' + b * p) (p ^ (m + 1 - i) * p) := by
  rw [rowP, Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [Gm_mul]; congr 1 <;> simp
lemma rowP_succ_class (p m k : ℕ) (hp : 0 < p) (hk : k ≤ m) :
    Lleft.mkQ (rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p * ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
  have h : m + 1 - (k + 1) = m - k := by omega
  rw [rowP_mul_off, h]
  have := Yblock p (p ^ k) (p ^ (m - k)) (pow_pos hp _)
  rw [← pow_succ'] at this
  rw [this, Finset.mul_sum, Nat.cast_smul_eq_nsmul]
  congr 2
  refine sum_congr rfl fun c _ => ?_
  rw [Gm_mul]; congr 1 <;> simp [pow_succ']
lemma rowP_zero_class (p m : ℕ) (hp : 0 < p) :
    rowP p m 0 * (∑ b' ∈ range p, Gm 1 b' p) =
      ∑ c ∈ range (p ^ (m + 2 - 0)), Gm (p ^ 0) c (p ^ (m + 2 - 0)) := by
  rw [rowP_mul_off]
  simp only [Nat.sub_zero, pow_zero]
  have e2 : p ^ (m + 1) * p = p ^ (m + 2) := (pow_succ p (m + 1)).symm
  have := sum_range_mul_add (fun c : ℕ => Gm 1 (c : ℤ) (p ^ (m + 2))) p (p ^ (m + 1))
  rw [← pow_succ'] at this
  rw [e2, ← this]
  refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
  congr 1
  push_cast; ring
lemma prime_pow_class (p : ℕ) (hp : p.Prime) (m : ℕ) :
    Lleft.mkQ (heckeInfty (p ^ (m + 1)) * heckeInfty p) =
      Lleft.mkQ (heckeInfty (p ^ (m + 2)) +
        (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m))) := by
  have hLHS : heckeInfty (p ^ (m + 1)) * heckeInfty p =
      ∑ i ∈ range (m + 2), (rowP p m i * (∑ b' ∈ range p, Gm 1 b' p) + rowP p m i * Gm p 0 1) := by
    rw [heckeInfty_pow p hp (m + 1), heckeInfty_prime p hp, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add]; rfl
  have hhk : hk (pScal p) = Gm p 0 p := rfl
  have hB : ∑ i ∈ range (m + 2), rowP p m i * Gm p 0 1 =
      ∑ i ∈ range (m + 2), ∑ b ∈ range (p ^ (m + 2 - (i + 1))),
        Gm (p ^ (i + 1)) b (p ^ (m + 2 - (i + 1))) :=
    sum_congr rfl fun i hi => rowP_mul_diag p m i (by simpa [Nat.lt_succ_iff] using hi)
  have hC : Lleft.mkQ (∑ k ∈ range (m + 1), rowP p m (k + 1) * (∑ b' ∈ range p, Gm 1 b' p)) =
      Lleft.mkQ ((p : ℚ) • (Gm p 0 p *
        ∑ k ∈ range (m + 1), ∑ c ∈ range (p ^ (m - k)), Gm (p ^ k) c (p ^ (m - k)))) := by
    rw [Finset.mul_sum, Finset.smul_sum, map_sum, map_sum]
    exact sum_congr rfl fun k hk' =>
      rowP_succ_class p m k hp.pos (by simpa [Nat.lt_succ_iff] using hk')
  rw [hLHS, heckeInfty_pow p hp (m + 2), heckeInfty_pow p hp m, hhk, sum_add_distrib,
    sum_range_succ' (fun i => rowP p m i * (∑ b' ∈ range p, Gm 1 b' p)) (m + 1), hB,
    sum_range_succ' _ (m + 2), rowP_zero_class p m hp.pos, map_add, map_add, hC]
  simp only [map_add]
  abel
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem heckeInfty_mul_one_sub_T (n : ℕ) (hn : 1 ≤ n) :
    ∃ η : HeckeAlg, PMEq (heckeInfty n * (1 - hk matT)) ((1 - hk matT) * η) := by
  have h : heckeInfty n * (1 - hk matT) ∈ Lleft := by
    have := heckeInfty_mul_T_class n hn
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    rw [mul_sub, mul_one]
    simpa using neg_mem this
  obtain ⟨η, hη⟩ := h
  exact ⟨η, by
    have : heckeInfty n * (1 - hk matT) - (1 - hk matT) * η = 0 := by
      simp only [LinearMap.mulLeft_apply] at hη; rw [hη, sub_self]
    unfold PMEq; rw [this]; exact zero_mem _⟩
theorem heckeInfty_prime_pow_mul (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ η : HeckeAlg, PMEq (heckeInfty (p ^ (m + 1)) * heckeInfty p)
      (heckeInfty (p ^ (m + 2)) + (p : ℚ) • (hk (pScal p) * heckeInfty (p ^ m)) +
        (1 - hk matT) * η) := by
  have h := prime_pow_class p (Fact.out) m
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  obtain ⟨η, hη⟩ := h
  refine ⟨η, ?_⟩
  simp only [LinearMap.mulLeft_apply] at hη
  unfold PMEq
  rw [sub_add_eq_sub_sub, hη, sub_self]
  exact zero_mem _
theorem heckeInfty_one : heckeInfty 1 = 1 := by
  simp [heckeInfty]
  rw [MonoidAlgebra.one_def, Matrix.one_fin_two.symm]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem algActN_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hB : PropB ξ) :
    ∀ Φ ∈ WN N w, algActN N w ξ Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨algActN_mem_VN_of_supp N w hw m hm ξ hS Φ hV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w ξ Φ) = 0
    obtain ⟨η, hη⟩ := hB.1
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ η Φ hV, k2,
      map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w ξ Φ) = 0
    obtain ⟨η, hη⟩ := hB.2
    rw [← algActN_mul N w ξ _ Φ hV, algActN_pmEq N w hw hη Φ hV, algActN_mul N w _ η Φ hV, k1,
      map_zero]
theorem CN_le_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) : CN N w ≤ WN N w := by
  rintro _ ⟨Q, hQ, rfl⟩
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hT' : actN N w matTinv Q = Q := by
    have := actN_mul N w matT matTinv Q
    rw [matT_mul_matTinv, actN_one_apply N w Q hV, hT] at this
    exact this.symm
  have hSV : algActN N w (hk matS - 1) Q ∈ VN N w := by
    rw [algActN_sub_apply, algActN_hk, algActN_one N w Q hV]
    exact sub_mem (actN_mem_VN N w hw _ (by simp [matS]) Q hV) hV
  refine ⟨⟨hSV, ?_⟩, ?_⟩
  · show algActN N w (1 + hk matS) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have : (hk matS - 1) * (1 + hk matS) = hk (matS * matS) - 1 := by
      rw [← hk_mul_hk]; noncomm_ring
    rw [this, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, matS_mul_matS]
    rw [actN_neg_mat N w hw 1 Q (fun v => (hV v).2.2), actN_one_apply N w Q hV, sub_self]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk matS - 1) Q) = 0
    rw [← algActN_mul N w _ _ Q hV]
    have h1 : PMEq ((hk matS - 1) * (1 + hk matU + hk (matU * matU)))
        ((hk matTinv - 1) * (1 + hk matU + hk (matU * matU))) := by
      unfold PMEq
      rw [← sub_mul, sub_sub_sub_cancel_right]
      have : (hk matS - hk matTinv) * (1 + hk matU + hk (matU * matU)) =
          hk (-matTinv) - hk matTinv := by
        rw [sub_mul]
        simp only [mul_add, mul_one, hk_mul_hk]
        rw [matS_mul_UU, matS_mul_matU, matS_eq]
        abel
      rw [this, show hk (-matTinv) - hk matTinv = -(hk matTinv - hk (-matTinv)) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨matTinv, rfl⟩)
    rw [algActN_pmEq N w hw h1 Q hV, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
      algActN_one N w Q hV, hT', sub_self, map_zero]
theorem algActN_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hA : PropA m ξ) :
    ∀ Φ ∈ CN N w, algActN N w ξ Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  obtain ⟨η, hη⟩ := hA
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q0 = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk, algActN_one N w Q0 hV, hT,
      sub_self, map_zero]
  set Q1 := algActN N w (heckeInfty m) Q0 with hQ1
  have hQ1V : Q1 ∈ VN N w := algActN_heckeInfty_mem_VN N w hw m hm Q0 hV
  refine ⟨Q1, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT Q1 - Q1 = 0
    obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
    have h1 := algActN_pmEq N w hw hθ Q0 hV
    rw [hkill θ, algActN_mul N w _ _ Q0 hV, algActN_sub_apply, algActN_hk,
      algActN_one N w _ hQ1V] at h1
    exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  · have hPE : PMEq ((hk matS - 1) * ξ) (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) := by
      unfold PMEq
      unfold PMEq at hη
      have e : (hk matS - 1) * ξ - (heckeInfty m * (hk matS - 1) - (1 - hk matT) * η) =
          -((1 - hk matS) * ξ - heckeInfty m * (1 - hk matS) - (1 - hk matT) * η) := by
        noncomm_ring
      rw [e]; exact Submodule.neg_mem _ hη
    rw [show algActN N w (hk matS - 1) Q1 = algActN N w (heckeInfty m * (hk matS - 1)) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm,
      show algActN N w ξ (algActN N w (hk matS - 1) Q0) = algActN N w ((hk matS - 1) * ξ) Q0 from
      (algActN_mul N w _ _ Q0 hV).symm, algActN_pmEq N w hw hPE Q0 hV, algActN_sub_apply, hkill,
      sub_zero]
theorem algActN_pScal_mem_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ WN N w, algActN N w (hk (pScal s)) Φ ∈ WN N w := by
  intro Φ hΦ
  have hV : Φ ∈ VN N w := hΦ.1.1
  have k1 : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have k2 : algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := hΦ.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [algActN_hk]
    exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Φ hV
  · show algActN N w (1 + hk matS) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k1, map_zero]
  · show algActN N w (1 + hk matU + hk (matU * matU)) (algActN N w (hk (pScal s)) Φ) = 0
    rw [← algActN_comm_pScal N w s _ Φ hV, k2, map_zero]
theorem algActN_pScal_mem_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N) :
    ∀ Φ ∈ CN N w, algActN N w (hk (pScal s)) Φ ∈ CN N w := by
  intro Φ hΦ
  obtain ⟨Q0, hQ0, rfl⟩ := Submodule.mem_map.mp hΦ
  have hV : Q0 ∈ VN N w := hQ0.1
  have hT : actN N w matT Q0 = Q0 := sub_eq_zero.mp hQ0.2
  have hQ1V : algActN N w (hk (pScal s)) Q0 ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q0 hV
  refine ⟨algActN N w (hk (pScal s)) Q0, ⟨hQ1V, ?_⟩, ?_⟩
  · show actN N w matT (algActN N w (hk (pScal s)) Q0) - algActN N w (hk (pScal s)) Q0 = 0
    have : actN N w matT (algActN N w (hk (pScal s)) Q0) = algActN N w (hk (pScal s)) Q0 := by
      calc actN N w matT (algActN N w (hk (pScal s)) Q0)
          = algActN N w (hk matT) (algActN N w (hk (pScal s)) Q0) := by rw [algActN_hk N w matT]
        _ = algActN N w (hk (pScal s)) (algActN N w (hk matT) Q0) :=
            (algActN_comm_pScal N w s _ Q0 hV).symm
        _ = _ := by rw [algActN_hk N w matT, hT]
    rw [this, sub_self]
  · exact (algActN_comm_pScal N w s _ Q0 hV).symm
end RamanujanPeterssonGeneral
end
end

-- RTInvariant. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Module LinearMap
theorem trace_comap_eq_trw {E : Type*} [AddCommGroup E] [Module ℂ E] {A B : Submodule ℂ E}
    (hAB : A ≤ B) (f : E →ₗ[ℂ] E) (hB : ∀ x ∈ B, f x ∈ B) (hA : ∀ x ∈ A, f x ∈ A) :
    LinearMap.trace ℂ (A.comap B.subtype)
        ((f.restrict hB).restrict (p := A.comap B.subtype) (q := A.comap B.subtype)
          (fun x hx => hA x hx)) =
      LinearMap.trace ℂ A (f.restrict hA) := by
  let e : (A.comap B.subtype) ≃ₗ[ℂ] A := Submodule.comapSubtypeEquivOfLe hAB
  rw [← LinearMap.trace_conj' _ e]
  congr 1
theorem trace_eq_inf_add_quot_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (A B : Submodule ℂ M) (f : M →ₗ[ℂ] M)
    (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ x ∈ B, f x ∈ A)
    (hK : A ⊔ B ≤ (A ⊔ B).comap f) (hC : ∀ x ∈ A ⊓ B, f x ∈ A ⊓ B) :
    LinearMap.trace ℂ M f =
      LinearMap.trace ℂ (A ⊓ B : Submodule ℂ M) (f.restrict hC) +
        LinearMap.trace ℂ (M ⧸ (A ⊔ B)) ((A ⊔ B).mapQ (A ⊔ B) f hK) := by
  rw [trace_eq_restrict_add_mapQ (A ⊔ B) f hK]
  congr 1
  set K := A ⊔ B with hKdef
  let A' : Submodule ℂ K := A.comap K.subtype
  let B' : Submodule ℂ K := B.comap K.subtype
  have hK' : ∀ x ∈ K, f x ∈ K := fun x hx => hK hx
  have hAB' : ∀ x ∈ A', f.restrict hK' x ∈ B' := fun x hx => hAB x hx
  have hBA' : ∀ x ∈ B', f.restrict hK' x ∈ A' := fun x hx => hBA x hx
  have htop : A' ⊔ B' = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    have : (⟨x, hx⟩ : K) = ⟨a, Submodule.mem_sup_left ha⟩ + ⟨b, Submodule.mem_sup_right hb⟩ :=
      Subtype.ext hab.symm
    rw [this]
    exact Submodule.add_mem_sup (show (⟨a, _⟩ : K) ∈ A' from ha) (show (⟨b, _⟩ : K) ∈ B' from hb)
  have hC' : ∀ x ∈ A' ⊓ B', f.restrict hK' x ∈ A' ⊓ B' := fun x hx => hC x hx
  have key := trace_inf_eq_trace A' B' (f.restrict hK') hAB' hBA' htop hC'
  have hle : A ⊓ B ≤ K := fun x hx => Submodule.mem_sup_left hx.1
  have hcomap : A' ⊓ B' = (A ⊓ B).comap K.subtype := by
    ext x; rfl
  rw [← key]
  let e : (A' ⊓ B' : Submodule ℂ K) ≃ₗ[ℂ] (A ⊓ B : Submodule ℂ M) :=
    (LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)
  rw [← LinearMap.trace_conj' ((f.restrict hK').restrict hC') e]
  congr 1
theorem trace_mapQ_of_functional_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (h : LinearMap.ker l ≤ (LinearMap.ker l).comap f) :
    LinearMap.trace ℂ (M ⧸ LinearMap.ker l) ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) = c := by
  let e : (M ⧸ LinearMap.ker l) ≃ₗ[ℂ] ℂ := l.quotKerEquivOfSurjective hl
  rw [← LinearMap.trace_conj' _ e]
  have : (e : (M ⧸ LinearMap.ker l) →ₗ[ℂ] ℂ) ∘ₗ ((LinearMap.ker l).mapQ (LinearMap.ker l) f h) ∘ₗ
      (e.symm : ℂ →ₗ[ℂ] (M ⧸ LinearMap.ker l)) = c • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨x, hx⟩ := hl z
    subst hx
    have : e.symm (l x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [this, e, hf]
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, this]
  simp
theorem trace_mapQ_of_functional_ker_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (l : M →ₗ[ℂ] ℂ) (hl : Function.Surjective l) (f : M →ₗ[ℂ] M) (c : ℂ)
    (hf : ∀ x, l (f x) = c * l x) (K : Submodule ℂ M) (hKe : K = LinearMap.ker l)
    (h : K ≤ K.comap f) : LinearMap.trace ℂ (M ⧸ K) (K.mapQ K f h) = c := by
  subst hKe
  exact trace_mapQ_of_functional_trw l hl f c hf h
theorem trace_restrict_congr_trw {M : Type*} [AddCommGroup M] [Module ℂ M] {p q : Submodule ℂ M}
    (h : p = q) (T : M →ₗ[ℂ] M) (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    LinearMap.trace ℂ p (T.restrict hp) = LinearMap.trace ℂ q (T.restrict hq) := by
  subst h; rfl
theorem trace_eq_ker_add_trw {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] (ψ : M →ₗ[ℂ] N) (hψ : Function.Surjective ψ) (g : M →ₗ[ℂ] M)
    (f : N →ₗ[ℂ] N) (h : ∀ x, ψ (g x) = f (ψ x)) :
    LinearMap.trace ℂ M g =
      LinearMap.trace ℂ (LinearMap.ker ψ) (g.restrict (p := LinearMap.ker ψ) (q := LinearMap.ker ψ)
        (fun x hx => by
          simp only [LinearMap.mem_ker] at hx ⊢
          rw [h, hx, map_zero])) +
      LinearMap.trace ℂ N f := by
  have hk : LinearMap.ker ψ ≤ (LinearMap.ker ψ).comap g := fun x hx => by
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    rw [h, hx, map_zero]
  rw [trace_eq_restrict_add_mapQ (LinearMap.ker ψ) g hk]
  congr 1
  let e : (M ⧸ LinearMap.ker ψ) ≃ₗ[ℂ] N := ψ.quotKerEquivOfSurjective hψ
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := hψ z
  have : e.symm (ψ x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [e, LinearEquiv.conj_apply, this, h]
theorem trace_of_subsingleton_trw {M : Type*} [AddCommGroup M] [Module ℂ M] [Subsingleton M]
    (f : M →ₗ[ℂ] M) : LinearMap.trace ℂ M f = 0 := by
  rw [Subsingleton.elim f 0, map_zero]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section PM
theorem mul_mem_pmSpan_trw (c x : HeckeAlg) (hx : x ∈ pmSpan) : c * x ∈ pmSpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨M, rfl⟩ := hx
    induction c using MonoidAlgebra.induction_on with
    | of L =>
      refine Submodule.subset_span ⟨L * M, ?_⟩
      rw [mul_sub, ← map_mul, ← map_mul, mul_neg]
    | add a b ha hb => rw [add_mul]; exact add_mem ha hb
    | smul r a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
theorem PMEq.mul_left_trw {x y : HeckeAlg} (c : HeckeAlg) (h : PMEq x y) : PMEq (c * x) (c * y) := by
  unfold PMEq at *
  rw [← mul_sub]
  exact mul_mem_pmSpan_trw c _ h
theorem pScal_mul_comm_trw (s : ℕ) (M : Mat2) : pScal s * M = M * pScal s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem hk_pScal_mul_comm_trw (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M => rw [← map_mul, ← map_mul, pScal_mul_comm_trw]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [mul_smul_comm, smul_mul_assoc, ha]
end PM
section Alg
variable (N : ℕ) [NeZero N] (w : ℕ)
theorem algActN_zero_trw : algActN N w 0 = 0 := by
  simp [algActN]
theorem algActN_neg_trw (ξ : HeckeAlg) : algActN N w (-ξ) = -algActN N w ξ := by
  apply eq_neg_of_add_eq_zero_left
  rw [←algActN_add, neg_add_cancel, algActN_zero_trw]
theorem algActN_sub_trw (ξ η : HeckeAlg) :
    algActN N w (ξ - η) = algActN N w ξ - algActN N w η := by
  rw [sub_eq_add_neg, algActN_add, algActN_neg_trw, sub_eq_add_neg]
theorem algActN_of_pmEq_zero_trw (hw : Even w) {ξ : HeckeAlg} (h : PMEq ξ 0) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = 0 := by
  rw [algActN_pmEq N w hw h Φ hΦ, algActN_zero_trw]; rfl
theorem algActN_one_sub_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) (M : Mat2) :
    algActN N w (1 - hk M) Φ = Φ - actN N w M Φ := by
  rw [algActN_sub_trw, LinearMap.sub_apply, algActN_one N w Φ hΦ, algActN_hk]
theorem algActN_mem_VN_trw (hw : Even w) (m : ℕ) (hm : m.Coprime N) (ξ : HeckeAlg)
    (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ ∈ VN N w := by
  unfold algActN
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (actN_mem_VN N w hw M ?_ Φ hΦ)
  rw [hS M hM]
  simpa using (ZMod.isUnit_iff_coprime m N).2 hm
theorem actN_pScal_mem_VN_trw (hw : Even w) (s : ℕ) (hs : s.Coprime N) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w (pScal s) Φ ∈ VN N w := by
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  have : (pScal s).det = (s : ℤ) * s := by simp [pScal, Matrix.det_fin_two]
  rw [this]
  have hu := (ZMod.isUnit_iff_coprime s N).2 hs
  simpa using hu.mul hu
theorem algActN_scal_mul_trw (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s) * ξ) Φ = algActN N w ξ (actN N w (pScal s) Φ) := by
  rw [algActN_mul N w _ _ Φ hΦ, algActN_hk]
end Alg
def coeffSum_trw (ξ : HeckeAlg) : ℚ := ∑ M ∈ ξ.coeff.support, ξ.coeff M
noncomputable def epsHom_trw : HeckeAlg →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Mat2 1
theorem epsHom_eq_trw (ξ : HeckeAlg) : epsHom_trw ξ = coeffSum_trw ξ := by
  unfold epsHom_trw coeffSum_trw
  rw [MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]
theorem polyActW_zero_coeff_trw (M : Mat2) (P : ℂ[X]) :
    polyActW 0 M P = C (P.coeff 0) := by
  simp [polyActW]
noncomputable def lamN_trw (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] ℂ where
  toFun Φ := ∑ x : PVec N, (Φ x).coeff 0
  map_add' Φ Ψ := by simp [Finset.sum_add_distrib]
  map_smul' c Φ := by simp [Finset.mul_sum]
theorem lamN_actN_trw (N : ℕ) [NeZero N] (M : Mat2) (Φ : FunN N) :
    lamN_trw N (actN N 0 M Φ) = lamN_trw N Φ := by
  change (∑ y : PVec N, (actN N 0 M Φ y).coeff 0) = ∑ y : PVec N, (Φ y).coeff 0
  simp only [LinearMap.coe_mk, AddHom.coe_mk, actN, finsetSum_coeff, polyActW_zero_coeff_trw,
    coeff_C_zero]
  exact Finset.sum_fiberwise (Finset.univ) (fun x => rowAct N x M) (fun x => (Φ x).coeff 0)
theorem lamN_algActN_trw (N : ℕ) [NeZero N] (ξ : HeckeAlg) (Φ : FunN N) :
    lamN_trw N (algActN N 0 ξ Φ) = (coeffSum_trw ξ : ℂ) * lamN_trw N Φ := by
  unfold algActN
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, lamN_actN_trw, smul_eq_mul, coeffSum_trw]
  push_cast
  rw [Finset.sum_mul]
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def matTN_trw (N : ℕ) : Mat2 := !![1, (N : ℤ); 0, 1]
def matLN_trw (N : ℕ) : Mat2 := !![1, 0; (N : ℤ), 1]
theorem polyActW_matTN_X_pow_trw (N w j : ℕ) (hj : j ≤ w) :
    polyActW w (matTN_trw N) (X ^ j) = (X + C (N : ℂ)) ^ j := by
  simp only [polyActW, matTN_trw, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  simp [Matrix.of_apply]
  intro h; exact absurd h (by omega)
theorem remainder_mem_degreeLT_trw (N j : ℕ) :
    (X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) - C (((j + 1 : ℕ) : ℂ) * N) * X ^ j ∈ degreeLT ℂ j := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  simp only [coeff_sub, coeff_X_add_C_pow, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge j m with h | h
  · rcases Nat.lt_or_ge (j + 1) m with h2 | h2
    · have a : m ≠ j + 1 := by omega
      have b : m ≠ j := by omega
      simp [Nat.choose_eq_zero_of_lt h2, a, b]
    · have : m = j + 1 := by omega
      subst this; simp
  · have : m = j := by omega
    subst this
    simp [Nat.choose_succ_self_right]
    ring
theorem X_pow_mem_map_T_trw (N w : ℕ) (hN : N ≠ 0) :
    ∀ j, j < w → (X : ℂ[X]) ^ j ∈
      (degreeLT ℂ (w + 1)).map (LinearMap.id - polyActW w (matTN_trw N)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set D := LinearMap.id - polyActW w (matTN_trw N) with hD
    have hQ : (X : ℂ[X]) ^ (j + 1) ∈ degreeLT ℂ (w + 1) := by
      rw [mem_degreeLT, degree_X_pow]; exact_mod_cast (by omega : j + 1 < w + 1)
    have hDQ : D (X ^ (j + 1)) ∈ (degreeLT ℂ (w + 1)).map D := Submodule.mem_map_of_mem hQ
    have hr := remainder_mem_degreeLT_trw N j
    have hle : degreeLT ℂ j ≤ (degreeLT ℂ (w + 1)).map D := by
      rw [degreeLT_eq_span_X_pow, Submodule.span_le]
      intro y hy
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact ih i hi (by omega)
    have hr' := hle hr
    have hDQ_eq : D (X ^ (j + 1)) = X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) := by
      rw [hD, LinearMap.sub_apply, polyActW_matTN_X_pow_trw N w (j + 1) (by omega)]; rfl
    have hc : (((j + 1 : ℕ) : ℂ) * N) ≠ 0 := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) this
    have key : (X : ℂ[X]) ^ j = (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) •
        (D (X ^ (j + 1)) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j)) := by
      rw [hDQ_eq, smul_eq_C_mul]
      have e : X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) = -(C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) := by ring
      rw [e, mul_neg, ← mul_assoc, ← C_mul]
      have h1 : (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) * (((j + 1 : ℕ) : ℂ) * N) = -1 := by
        field_simp
      rw [h1]; simp
    rw [key]
    exact Submodule.smul_mem _ _ (add_mem hDQ hr')
theorem polyActW_matLN_one_trw (N w : ℕ) :
    polyActW w (matLN_trw N) 1 = (C (N : ℂ) * X + 1) ^ w := by
  simp only [polyActW, matLN_trw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [Matrix.of_apply]
  · intro i _ hi; simp [coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
theorem lowerRemainder_mem_trw (N w : ℕ) (hw : 0 < w) :
    (1 - (C (N : ℂ) * X + 1) ^ w) + C ((N : ℂ) ^ w) * X ^ w ∈ degreeLT ℂ w := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one]
  rcases Nat.lt_or_ge w m with h | h
  · have a : m ≠ 0 := by omega
    have b : m ≠ w := by omega
    simp [Nat.choose_eq_zero_of_lt h, a, b]
  · have : m = w := by omega
    subst this
    have a : m ≠ 0 := by omega
    simp [a]
theorem degreeLT_le_of_gens_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (S : Submodule ℂ ℂ[X])
    (hT : ∀ P ∈ degreeLT ℂ (w + 1), P - polyActW w (matTN_trw N) P ∈ S)
    (hL : (1 : ℂ[X]) - polyActW w (matLN_trw N) 1 ∈ S) : degreeLT ℂ (w + 1) ≤ S := by
  have hmap : ∀ k, k < w → (X : ℂ[X]) ^ k ∈ S := by
    intro k hk
    obtain ⟨P, hP, hPk⟩ := Submodule.mem_map.1 (X_pow_mem_map_T_trw N w hN k hk)
    rw [← hPk]
    simpa using hT P hP
  have hlow : degreeLT ℂ w ≤ S := by
    rw [degreeLT_eq_span_X_pow, Submodule.span_le]
    intro y hy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hmap i hi
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  intro y hy
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rcases Nat.lt_or_ge i w with h | h
  · exact hmap i h
  · have : i = w := by omega
    subst this
    rw [polyActW_matLN_one_trw] at hL
    have hr := hlow (lowerRemainder_mem_trw N i hw)
    have hN' : ((N : ℂ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN)
    have key : (X : ℂ[X]) ^ i = (((N : ℂ) ^ i)⁻¹) •
        (((1 - (C (N : ℂ) * X + 1) ^ i) + C ((N : ℂ) ^ i) * X ^ i) -
          (1 - (C (N : ℂ) * X + 1) ^ i)) := by
      rw [add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hN']
      simp
    rw [key]
    exact Submodule.smul_mem _ _ (sub_mem hr hL)
theorem polyActW_matTN_comp_trw (N w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w (matTN_trw N) P = P.comp (X + C (N : ℂ)) := by
  have hd : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · rw [mem_degreeLT] at hP
      exact (natDegree_lt_iff_degree_lt h0).2 hP
  conv_lhs => rw [as_sum_range' P (w + 1) hd]
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  rw [map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, polyActW_matTN_X_pow_trw N w i hi']
  simp [smul_eq_C_mul]
theorem const_of_comp_eq_trw (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.eval 0) := by
  have key : ∀ k : ℕ, P.eval ((k : ℂ) * N) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := congrArg (fun q => q.eval ((k : ℂ) * N)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at this
      rw [← this]
      congr 1
      push_cast; ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ) * N)
  · intro a b hab
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have := mul_right_cancel₀ this hab
    exact_mod_cast this
  · intro k
    simpa using key k
theorem fixed_zero_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) (h1 : polyActW w (matTN_trw N) P = P)
    (h2 : polyActW w (matLN_trw N) P = P) : P = 0 := by
  rw [polyActW_matTN_comp_trw N w P hP] at h1
  have hc := const_of_comp_eq_trw N hN P h1
  set c := P.eval 0
  rw [hc] at h2
  have hC : (C c : ℂ[X]) = c • (1 : ℂ[X]) := by simp [smul_eq_C_mul]
  rw [hC, map_smul, polyActW_matLN_one_trw] at h2
  have := congrArg (fun q => q.coeff w) h2
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [AddMonoidAlgebra.coeff_smul_apply, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one] at this
  have hw' : w ≠ 0 := by omega
  simp [hw'] at this
  rw [hc]
  rcases this with h | h
  · simp [h]
  · exact absurd h hN
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section Basic
variable (N : ℕ) [NeZero N] (w : ℕ)
noncomputable def Asp_trw : Submodule ℂ (FunN N) := VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS))
noncomputable def Bsp_trw : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
theorem WN_eq_inf_trw : WN N w = Asp_trw N w ⊓ Bsp_trw N w := by
  ext Φ
  simp only [WN, Asp_trw, Bsp_trw, Submodule.mem_inf]
  tauto
theorem WN_le_VN_trw : WN N w ≤ VN N w := fun _ h => h.1.1
theorem hk_mul_trw (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm
theorem pmEq_neg_hk_trw (M : Mat2) : PMEq (hk (-M)) (hk M) := by
  unfold PMEq pmSpan
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)
theorem pmEq_one_sub_U_trw : PMEq ((1 - hk matU) * (1 + hk matU + hk (matU * matU))) 0 := by
  have e : matU * (matU * matU) = -1 := by rw [← mul_assoc]; exact matU_mul_matU_mul_matU
  have : (1 - hk matU) * (1 + hk matU + hk (matU * matU)) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩
theorem pmEq_one_sub_S_trw : PMEq ((1 - hk matS) * (1 + hk matS)) 0 := by
  have e : matS * matS = -1 := matS_mul_matS
  have : (1 - hk matS) * (1 + hk matS) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩
theorem actN_mul_trw (M M' : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  rw [← algActN_hk, ← algActN_hk, ← algActN_hk, ← hk_mul_trw, algActN_mul N w _ _ Φ hΦ]
theorem actN_neg_eq_trw (hw : Even w) (M : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (-M) Φ = actN N w M Φ := by
  rw [← algActN_hk, ← algActN_hk]
  exact algActN_pmEq N w hw (pmEq_neg_hk_trw M) Φ hΦ
theorem actN_mem_VN_of_det_trw (hw : Even w) (M : Mat2) (hM : M.det = 1) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w :=
  actN_mem_VN N w hw M (by rw [hM]; simp) Φ hΦ
theorem det_matS_trw : matS.det = 1 := by simp [matS, Matrix.det_fin_two]
theorem det_matU_trw : matU.det = 1 := by simp [matU, Matrix.det_fin_two]
theorem sub_actN_S_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matS Φ ∈ Asp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matS_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_S_trw Φ hΦ
theorem sub_actN_U_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matU Φ ∈ Bsp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_U_trw Φ hΦ
theorem sub_actN_T_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matT Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hUS : actN N w matT Φ = actN N w matS (actN N w matU Φ) := by
    rw [← actN_mul_trw N w matU matS Φ hΦ, matU_mul_matS, actN_neg_eq_trw N w hw _ Φ hΦ]
  have hΨ : actN N w matU Φ ∈ VN N w := actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ
  have : Φ - actN N w matT Φ = (Φ - actN N w matU Φ) +
      (actN N w matU Φ - actN N w matS (actN N w matU Φ)) := by
    rw [hUS]; abel
  rw [this]
  exact add_mem (Submodule.mem_sup_right (sub_actN_U_mem_trw N w hw Φ hΦ))
    (Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw _ hΨ))
theorem actN_one_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w 1 Φ = Φ := by
  have h1 : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
  rw [← algActN_hk, h1, algActN_one N w Φ hΦ]
theorem sub_actN_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ Φ ∈ VN N w, Φ - actN N w (g : Mat2) Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro Φ hΦ
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw Φ hΦ)
    · exact sub_actN_T_mem_trw N w hw Φ hΦ
  | one => intro Φ hΦ; simp [actN_one_trw N w Φ hΦ]
  | mul x y _ _ hx hy =>
    intro Φ hΦ
    have hΨ : actN N w (x : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe x) Φ hΦ
    have : Φ - actN N w ((x * y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        (Φ - actN N w (x : Mat2) Φ) +
          (actN N w (x : Mat2) Φ - actN N w (y : Mat2) (actN N w (x : Mat2) Φ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Φ hΦ]; abel
    rw [this]
    exact add_mem (hx Φ hΦ) (hy _ hΨ)
  | inv x _ hx =>
    intro Φ hΦ
    have hΨ : actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe _) Φ hΦ
    have h1 : actN N w (x : Mat2)
        (actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ) = Φ := by
      rw [← actN_mul_trw N w _ _ Φ hΦ, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, actN_one_trw N w Φ hΦ]
    have := hx _ hΨ
    rw [h1] at this
    have e : Φ - actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        -(actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ - Φ) := by abel
    rw [e]
    exact neg_mem this
end Basic
section Basis
variable (N : ℕ) [NeZero N] (w : ℕ)
noncomputable def eL_trw (x : PVec N) : ℂ[X] →ₗ[ℂ] FunN N :=
  LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) x + LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) (-x)
theorem eL_apply_trw (x v : PVec N) (P : ℂ[X]) :
    eL_trw N x P v = (Pi.single x P : FunN N) v + (Pi.single (-x) P : FunN N) v := by
  simp [eL_trw]
theorem rowAct_neg_trw (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]
theorem actN_single_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (Pi.single x P) = Pi.single (rowAct N x M) (polyActW w M P) := by
  funext y
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : rowAct N x M = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Pi.single_apply, hz]
    · intro hx; exact absurd (by simp) hx
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, h]
    · intro z hz
      have : z ≠ x := by
        rintro rfl; simp at hz; exact h hz
      simp [Pi.single_apply, this]
theorem actN_eL_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (eL_trw N x P) = eL_trw N (rowAct N x M) (polyActW w M P) := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by funext v; simp [eL_apply_trw]
  rw [this, map_add, actN_single_trw, actN_single_trw, rowAct_neg_trw]
  funext v; simp [eL_apply_trw]
theorem eL_mem_VN_trw (x : PVec N) (hx : addOrderOf x = N) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x P ∈ VN N w := by
  intro v
  simp only [eL_apply_trw]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Pi.single x P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    have h2 : (Pi.single (-x) P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = -x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    exact add_mem h1 h2
  · intro hv
    have h1 : v ≠ x := by rintro rfl; exact hv hx
    have h2 : v ≠ -x := by rintro rfl; exact hv (by rw [addOrderOf_neg]; exact hx)
    simp [Pi.single_apply, h1, h2]
  · simp only [Pi.single_apply]
    have e1 : (-v = x) ↔ (v = -x) := by rw [neg_eq_iff_eq_neg]
    have e2 : (-v = -x) ↔ (v = x) := by rw [neg_inj]
    simp only [e1, e2]
    rw [add_comm]
theorem eL_sum_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ = (1 / 2 : ℂ) • ∑ x : PVec N, eL_trw N x (Φ x) := by
  funext v
  simp only [Pi.smul_apply, Finset.sum_apply, eL_apply_trw, Finset.sum_add_distrib]
  have h1 : ∑ x, (Pi.single x (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx; simp [Pi.single_apply, Ne.symm hx]
    · simp
  have h2 : ∑ x, (Pi.single (-x) (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single (-v)]
    · simp [(hΦ v).2.2]
    · intro x _ hx
      have : v ≠ -x := fun h => hx (by rw [h, neg_neg])
      simp [Pi.single_apply, this]
    · simp
  rw [h1, h2, ← two_smul ℂ (Φ v), smul_smul]
  norm_num
theorem VN_le_of_eL_trw (K : Submodule ℂ (FunN N))
    (h : ∀ x : PVec N, addOrderOf x = N → ∀ P ∈ degreeLT ℂ (w + 1), eL_trw N x P ∈ K) :
    VN N w ≤ K := by
  intro Φ hΦ
  rw [eL_sum_trw N w Φ hΦ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  by_cases hx : addOrderOf x = N
  · exact h x hx _ (hΦ x).1
  · rw [(hΦ x).2.1 hx, map_zero]; exact zero_mem _
theorem eL_sub_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PVec N)
    (hx : addOrderOf x = N) (hg : rowAct N x (g : Mat2) = x) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x (P - polyActW w (g : Mat2) P) ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have h := sub_actN_mem_sup_trw N w hw g _ (eL_mem_VN_trw N w x hx P hP)
  rw [actN_eL_trw, hg] at h
  rwa [map_sub]
theorem rowAct_matTN_trw (x : PVec N) : rowAct N x (matTN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matTN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem rowAct_matLN_trw (x : PVec N) : rowAct N x (matLN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matLN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem VN_le_sup_of_pos_trw (hw : Even w) (hw0 : 0 < w) : VN N w ≤ Asp_trw N w ⊔ Bsp_trw N w := by
  refine VN_le_of_eL_trw N w _ fun x hx P hP => ?_
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, by simp [matTN_trw, Matrix.det_fin_two]⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, by simp [matLN_trw, Matrix.det_fin_two]⟩
  have key := degreeLT_le_of_gens_trw N w (NeZero.ne N) hw0 ((Asp_trw N w ⊔ Bsp_trw N w).comap (eL_trw N x))
    (fun P hP => eL_sub_mem_sup_trw N w hw gT x hx (rowAct_matTN_trw N x) P hP)
    (by
      have := eL_sub_mem_sup_trw N w hw gL x hx (rowAct_matLN_trw N x) 1 (by
        rw [mem_degreeLT, degree_one]; exact_mod_cast Nat.succ_pos w)
      exact this)
  exact key hP
end Basis
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem smul_div_eq_zero_trw (N : ℕ) [NeZero N] (g : ℕ) (hN : g ∣ N) (y : ZMod N) (hy : g ∣ y.val) :
    (N / g) • y = 0 := by
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨a, ha⟩ := hy
  obtain ⟨n, hn⟩ := hN
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hn; exact absurd hn (NeZero.ne N)
    · exact h
  rw [ha, hn, Nat.mul_div_cancel_left _ hg]
  exact ⟨a, by ring⟩
theorem gcd_eq_one_of_addOrderOf_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    Nat.gcd (x 0).val (Nat.gcd (x 1).val N) = 1 := by
  set g := Nat.gcd (x 0).val (Nat.gcd (x 1).val N) with hg
  have h0 : g ∣ (x 0).val := Nat.gcd_dvd_left _ _
  have h1 : g ∣ (x 1).val := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hN : g ∣ N := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hN (Nat.pos_of_ne_zero (NeZero.ne N))
  have key : (N / g) • x = 0 := by
    funext i
    fin_cases i
    · exact smul_div_eq_zero_trw N g hN _ h0
    · exact smul_div_eq_zero_trw N g hN _ h1
  have hdvd : N ∣ N / g := by
    have := addOrderOf_dvd_of_nsmul_eq_zero key
    rwa [hx] at this
  have hle : N / g ≤ N := Nat.div_le_self _ _
  have hpos : 0 < N / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hN) hgpos
  have heq : N / g = N := le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  by_contra hne
  have : 2 ≤ g := by omega
  have : N / g < N := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) this
  omega
theorem exists_coprime_mul_add_trw (a b d : ℕ) (hd : d ≠ 0)
    (h : Nat.gcd a (Nat.gcd b d) = 1) : ∃ p, Nat.Coprime (a * p + b) d := by
  refine ⟨∏ q ∈ d.primeFactors with ¬ q ∣ b, q, ?_⟩
  refine Nat.coprime_of_dvd fun q hq hqab hqd => ?_
  have hqd' : q ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqd, hd⟩
  by_cases hqb : q ∣ b
  · have hqa : q ∣ a * (∏ q ∈ d.primeFactors with ¬ q ∣ b, q) := (Nat.dvd_add_left hqb).1 hqab
    have hq1 : ¬ q ∣ a := fun hqa' =>
      hq.one_lt.ne' (Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hqa' (Nat.dvd_gcd hqb hqd)))
    rcases (Nat.Prime.dvd_mul hq).1 hqa with h1 | h1
    · exact hq1 h1
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h1
      have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1)).1 hqr
      subst this
      exact (Finset.mem_filter.1 hr).2 hqb
  · have hqp : q ∣ ∏ q ∈ d.primeFactors with ¬ q ∣ b, q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hqd', hqb⟩)
    exact hqb ((Nat.dvd_add_right (Dvd.dvd.mul_left hqp a)).1 hqab)
theorem exists_coprime_lift_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hg := gcd_eq_one_of_addOrderOf_trw N x hx
  by_cases hb : (x 1).val = 0
  · refine ⟨((x 0).val : ℕ), N, ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      rw [hb] at hg
      simpa using hg
    · simp
    · have : x 1 = 0 := (ZMod.val_eq_zero _).1 hb
      simp [this]
  · obtain ⟨p, hp⟩ := exists_coprime_mul_add_trw
      (a := N) (b := (x 0).val) (d := (x 1).val) hb
      (by simpa [Nat.gcd_comm, Nat.gcd_assoc, Nat.gcd_left_comm] using hg)
    refine ⟨((N * p + (x 0).val : ℕ) : ℤ), ((x 1).val : ℕ), ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact hp
    · simp
    · simp
theorem exists_sl2_rowAct_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, rowAct N ![0, 1] (g : Mat2) = x := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_trw N x hx
  obtain ⟨u, v, huv⟩ := hcd
  refine ⟨⟨!![v, -u; c, d], by simp [Matrix.det_fin_two]; linarith⟩, ?_⟩
  ext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc, hd]
theorem addOrderOf_zero_one_trw (N : ℕ) [NeZero N] : addOrderOf (![0, 1] : PVec N) = N := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    funext i
    fin_cases i <;> simp
  · have h := addOrderOf_nsmul_eq_zero (![0, 1] : PVec N)
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1
    simpa [ZMod.natCast_eq_zero_iff] using h1
end RamanujanPeterssonGeneral
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem epsHom_hk_trw (M : Mat2) : epsHom_trw (hk M) = 1 := by
  simp [epsHom_trw, hk]
theorem coeffSum_hk_trw (M : Mat2) : coeffSum_trw (hk M) = 1 := by
  rw [← epsHom_eq_trw, epsHom_hk_trw]
theorem coeffSum_add_trw (ξ η : HeckeAlg) : coeffSum_trw (ξ + η) = coeffSum_trw ξ + coeffSum_trw η := by
  simp [← epsHom_eq_trw]
theorem coeffSum_one_trw : coeffSum_trw 1 = 1 := by
  simp [← epsHom_eq_trw]
theorem coeffSum_mul_trw (ξ η : HeckeAlg) : coeffSum_trw (ξ * η) = coeffSum_trw ξ * coeffSum_trw η := by
  simp [← epsHom_eq_trw]
section Zero
variable (N : ℕ) [NeZero N]
theorem lamN_eL_trw (x : PVec N) (P : ℂ[X]) : lamN_trw N (eL_trw N x P) = 2 * P.coeff 0 := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by
    funext v; simp [eL_apply_trw]
  rw [this, map_add]
  have h : ∀ y : PVec N, lamN_trw N (Pi.single y P) = P.coeff 0 := by
    intro y
    change (∑ z : PVec N, ((Pi.single y P : FunN N) z).coeff 0) = P.coeff 0
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [Pi.single_apply, hz]
    · simp
  rw [h, h]; ring
theorem Asp_le_ker_lam_trw : Asp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw] at h
  have : (2 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this
theorem Bsp_le_ker_lam_trw : Bsp_trw N 0 ≤ LinearMap.ker (lamN_trw N) := by
  intro Φ hΦ
  have h := hΦ.2
  rw [SetLike.mem_coe, LinearMap.mem_ker] at h
  rw [LinearMap.mem_ker]
  replace h := congrArg (lamN_trw N) h
  rw [map_zero, lamN_algActN_trw, coeffSum_add_trw, coeffSum_add_trw, coeffSum_one_trw, coeffSum_hk_trw, coeffSum_hk_trw] at h
  have : (3 : ℂ) * lamN_trw N Φ = 0 := by
    push_cast at h; linear_combination h
  simpa using this
theorem eL_zero_one_sub_mem_trw (x : PVec N) (hx : addOrderOf x = N) (c : ℂ) :
    eL_trw N ![0, 1] (C c) - eL_trw N x (C c) ∈ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  obtain ⟨g, hg⟩ := exists_sl2_rowAct_trw N x hx
  have hΦ := eL_mem_VN_trw N 0 ![0, 1] (addOrderOf_zero_one_trw N) (C c) (mem_degreeLT.2 (lt_of_le_of_lt degree_C_le (by norm_num)))
  have h := sub_actN_mem_sup_trw N 0 ⟨0, by simp⟩ g _ hΦ
  rw [actN_eL_trw, hg] at h
  simpa [polyActW_zero_coeff_trw] using h
theorem ker_lam_le_sup_trw : VN N 0 ⊓ LinearMap.ker (lamN_trw N) ≤ Asp_trw N 0 ⊔ Bsp_trw N 0 := by
  rintro Φ ⟨hΦ, hl⟩
  set K := Asp_trw N 0 ⊔ Bsp_trw N 0 with hK
  have hc : ∀ x, Φ x = C ((Φ x).coeff 0) := by
    intro x
    have := (hΦ x).1
    rw [mem_degreeLT] at this
    exact eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 (by simpa using this))
  have h1 : ∀ x : PVec N, eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x) ∈ K := by
    intro x
    by_cases hx : addOrderOf x = N
    · rw [hc x]
      exact (neg_sub (eL_trw N ![0,1] (C ((Φ x).coeff 0))) _ ▸ neg_mem
        (eL_zero_one_sub_mem_trw N x hx ((Φ x).coeff 0)))
    · rw [(hΦ x).2.1 hx]; simp
  have h2 : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) ∈ K := by
    have e : Φ - (1 / 2 : ℂ) • eL_trw N ![0, 1] (∑ x, Φ x) =
        (1 / 2 : ℂ) • ∑ x : PVec N, (eL_trw N x (Φ x) - eL_trw N ![0, 1] (Φ x)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, smul_sub, ← eL_sum_trw N 0 Φ hΦ]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => h1 x)
  have h3 : ∑ x, Φ x = 0 := by
    have : ∑ x, Φ x = C (∑ x, (Φ x).coeff 0) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ => hc x
    rw [this]
    have : ∑ x, (Φ x).coeff 0 = 0 := hl
    rw [this]; simp
  rw [h3, map_zero, smul_zero, sub_zero] at h2
  exact h2
end Zero
end RamanujanPeterssonGeneral
end
end

-- RTPoly. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
noncomputable def rho (w : ℕ) (a b c d : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, C_mul,
      RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring
lemma rho_X_pow (w : ℕ) (a b c d : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a b c d (X ^ i) = (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i) := by
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
lemma natDegree_lin_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le
lemma natDegree_lin_pow_mul_le (a b c d : ℂ) (w i : ℕ) (hi : i ≤ w) :
    ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)).natDegree ≤ w := by
  refine (natDegree_mul_le).trans ?_
  have h1 := (natDegree_pow_le (p := C a * X + C b) (n := i)).trans
    (Nat.mul_le_mul_left i (natDegree_lin_le a b))
  have h2 := (natDegree_pow_le (p := C c * X + C d) (n := w - i)).trans
    (Nat.mul_le_mul_left (w - i) (natDegree_lin_le c d))
  omega
lemma mem_degreeLT_of_natDegree_le {w : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ w) :
    p ∈ degreeLT ℂ (w + 1) := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt (degree_le_of_natDegree_le h) (by exact_mod_cast Nat.lt_succ_self w)
lemma natDegree_le_of_mem_degreeLT {w : ℕ} {p : ℂ[X]} (h : p ∈ degreeLT ℂ (w + 1)) :
    p.natDegree ≤ w := by
  rw [mem_degreeLT] at h
  by_cases hp : p = 0
  · simp [hp]
  · have := (natDegree_lt_iff_degree_lt hp).2 h
    omega
lemma rho_mem (w : ℕ) (a b c d : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a b c d P ∈ degreeLT ℂ (w + 1) := by
  apply mem_degreeLT_of_natDegree_le
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_lin_pow_mul_le a b c d w i hi'
lemma eq_sum_of_mem_degreeLT {w : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' (w + 1) (by
    have := natDegree_le_of_mem_degreeLT hP
    omega)]
  simp [C_mul_X_pow_eq_monomial]
lemma rho_mul_poly (w₁ w₂ : ℕ) (a b c d : ℂ) {P Q : ℂ[X]} (hP : P ∈ degreeLT ℂ (w₁ + 1))
    (hQ : Q ∈ degreeLT ℂ (w₂ + 1)) :
    rho (w₁ + w₂) a b c d (P * Q) = rho w₁ a b c d P * rho w₂ a b c d Q := by
  rw [eq_sum_of_mem_degreeLT hP, eq_sum_of_mem_degreeLT hQ]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have e : (C (P.coeff j) * X ^ j) * (C (Q.coeff i) * X ^ i) =
      C (P.coeff j * Q.coeff i) * X ^ (j + i) := by rw [C_mul, pow_add]; ring
  have rC : ∀ (w : ℕ) (c' : ℂ) (k : ℕ), rho w a b c d (C c' * X ^ k) = C c' * rho w a b c d (X ^ k) := by
    intro w c' k; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  rw [e, rC, rC, rC, rho_X_pow _ _ _ _ _ _ (by omega), rho_X_pow _ _ _ _ _ _ (by omega),
    rho_X_pow _ _ _ _ _ _ (by omega), C_mul, show w₁ + w₂ - (j + i) = (w₁ - j) + (w₂ - i) by omega,
    pow_add, pow_add]
  ring
lemma rho_zero_one (a b c d : ℂ) : rho 0 a b c d 1 = 1 := by
  simp [rho]
lemma rho_pow (a b c d : ℂ) {Q : ℂ[X]} (hQ : Q ∈ degreeLT ℂ (1 + 1)) (n : ℕ) :
    rho n a b c d (Q ^ n) = (rho 1 a b c d Q) ^ n := by
  induction n with
  | zero => simpa using rho_zero_one a b c d
  | succ n ih =>
    have hQn : Q ^ n ∈ degreeLT ℂ (n + 1) := by
      apply mem_degreeLT_of_natDegree_le
      have := natDegree_le_of_mem_degreeLT hQ
      exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n this |>.trans (by omega))
    rw [pow_succ, rho_mul_poly n 1 a b c d hQn hQ, ih, pow_succ]
lemma rho_one_lin (a b a' b' c' d' : ℂ) :
    rho 1 a' b' c' d' (C a * X + C b) =
      C (a * a' + b * c') * X + C (a * b' + b * d') := by
  have h0 : (C a * X + C b).coeff 0 = b := by simp
  have h1 : (C a * X + C b).coeff 1 = a := by simp
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, h0, h1]
  simp only [C_add, C_mul]
  ring
lemma rho_lin_pow_mul (w : ℕ) (a b c d : ℂ) (a' b' c' d' : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a' b' c' d' ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)) =
      (C (a * a' + b * c') * X + C (a * b' + b * d')) ^ i *
        (C (c * a' + d * c') * X + C (c * b' + d * d')) ^ (w - i) := by
  have hL : ∀ x y : ℂ, C x * X + C y ∈ degreeLT ℂ (1 + 1) := fun x y =>
    mem_degreeLT_of_natDegree_le (natDegree_lin_le x y)
  have hLp : ∀ (x y : ℂ) (n : ℕ), (C x * X + C y) ^ n ∈ degreeLT ℂ (n + 1) := fun x y n => by
    apply mem_degreeLT_of_natDegree_le
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n (natDegree_lin_le x y)|>.trans (by omega))
  have := rho_mul_poly i (w - i) a' b' c' d' (hLp a b i) (hLp c d (w - i))
  rw [show i + (w - i) = w by omega] at this
  rw [this, rho_pow a' b' c' d' (hL a b), rho_pow a' b' c' d' (hL c d), rho_one_lin,
    rho_one_lin]
lemma rho_rho (w : ℕ) (a b c d a' b' c' d' : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a' b' c' d' (rho w a b c d P) =
      rho w (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') P := by
  have rC : ∀ (w : ℕ) (a b c d : ℂ) (c' : ℂ) (Q : ℂ[X]), rho w a b c d (C c' * Q) =
      C c' * rho w a b c d Q := by
    intro w a b c d c' Q; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  conv_lhs => rw [eq_sum_of_mem_degreeLT hP]
  conv_rhs => rw [eq_sum_of_mem_degreeLT hP]
  simp only [map_sum, rC]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi', rho_lin_pow_mul _ _ _ _ _ _ _ _ _ _ hi',
    rho_X_pow _ _ _ _ _ _ hi']
noncomputable def rhoE (w : ℕ) (a b c d : ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  (rho w a b c d).restrict (fun _ hP => rho_mem w a b c d hP)
lemma rhoE_apply (w : ℕ) (a b c d : ℂ) (P : degreeLT ℂ (w + 1)) :
    ((rhoE w a b c d P : degreeLT ℂ (w + 1)) : ℂ[X]) = rho w a b c d P := rfl
noncomputable def rhoM (w : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  rhoE w (A 0 0) (A 0 1) (A 1 0) (A 1 1)
lemma rhoM_mul (w : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoM w (A * B) = rhoM w B * rhoM w A := by
  ext P : 2
  simp only [rhoM, Module.End.mul_apply, rhoE_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact (rho_rho w _ _ _ _ _ _ _ _ P.2).symm
lemma rhoM_one (w : ℕ) : rhoM w 1 = 1 := by
  ext P : 2
  simp only [rhoM, rhoE_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.isValue,
    ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true, Module.End.one_apply]
  conv_rhs => rw [eq_sum_of_mem_degreeLT P.2]
  simp [rho]
lemma trace_rhoM_conj (w : ℕ) (A B g g' : Matrix (Fin 2) (Fin 2) ℂ) (h : A * g = g * B)
    (h1 : g' * g = 1) (h2 : g * g' = 1) :
    LinearMap.trace ℂ _ (rhoM w A) = LinearMap.trace ℂ _ (rhoM w B) := by
  have hA : A = g * (B * g') := by
    calc A = A * (g * g') := by rw [h2, Matrix.mul_one]
      _ = (A * g) * g' := by rw [Matrix.mul_assoc]
      _ = g * (B * g') := by rw [h, Matrix.mul_assoc]
  have : rhoM w A = rhoM w g' * (rhoM w B * rhoM w g) := by
    rw [hA, rhoM_mul, rhoM_mul]; simp [mul_assoc]
  rw [this, LinearMap.trace_mul_comm, mul_assoc, ← rhoM_mul, h1, rhoM_one, mul_one]
noncomputable def degLTbasis (w : ℕ) : Module.Basis (Fin (w + 1)) ℂ (degreeLT ℂ (w + 1)) :=
  (Pi.basisFun ℂ (Fin (w + 1))).map (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
lemma degLTbasis_coe (w : ℕ) (i : Fin (w + 1)) : (degLTbasis w i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [degLTbasis, Module.Basis.map_apply]
  show (∑ j : Fin (w + 1), monomial (j : ℕ) (Pi.basisFun ℂ (Fin (w + 1)) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]
lemma degLTbasis_repr (w : ℕ) (p : degreeLT ℂ (w + 1)) (i : Fin (w + 1)) :
    (degLTbasis w).repr p i = (p : ℂ[X]).coeff i := by
  simp [degLTbasis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]
lemma trace_rhoE_eq_sum (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) =
      ∑ i : Fin (w + 1), (rho w a b c d (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (degLTbasis w), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, degLTbasis_repr, rhoE_apply, degLTbasis_coe]
lemma coeff_lin_pow' (a b : ℂ) (m : ℕ) : ((C a * X + C b) ^ m).coeff m = a ^ m := by
  have := coeff_pow_of_natDegree_le (p := C a * X + C b) (n := 1) (m := m) (natDegree_lin_le a b)
  simpa using this
noncomputable def symTraceC : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTraceC (k + 1) a q - q * symTraceC k a q
lemma symTrace_cast (w : ℕ) (a q : ℤ) : ((symTrace w a q : ℤ) : ℂ) = symTraceC w a q := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTrace, symTraceC]
  | one => simp [symTrace, symTraceC]
  | more k ih1 ih2 => simp [symTrace, symTraceC, ih1, ih2]
lemma geom_two_succ (α β : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), α ^ i * β ^ (n + 1 - i) =
      β * ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) + α ^ (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
  · simp
lemma geom_two_eq (α β : ℂ) (w : ℕ) :
    ∑ i ∈ Finset.range (w + 1), α ^ i * β ^ (w - i) = symTraceC w (α + β) (α * β) := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTraceC]
  | one => simp [symTraceC, Finset.sum_range_succ]; ring
  | more k ih1 ih2 =>
    rw [symTraceC, ← ih1, ← ih2]
    have h1 := geom_two_succ α β (k + 1)
    have h2 := geom_two_succ α β k
    linear_combination h1 - α * h2
lemma trace_rhoE_upper (w : ℕ) (α e β : ℂ) :
    LinearMap.trace ℂ _ (rhoE w α e 0 β) = symTraceC w (α + β) (α * β) := by
  rw [trace_rhoE_eq_sum, Fin.sum_univ_eq_sum_range (fun i => (rho w α e 0 β (X ^ i)).coeff i)
    (w + 1), ← geom_two_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi']
  simp only [map_zero, zero_mul, zero_add, ← C_pow, coeff_mul_C, coeff_lin_pow']
lemma exists_triangular (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (α β e : ℂ) (g g' : Matrix (Fin 2) (Fin 2) ℂ), A * g = g * !![α, e; 0, β] ∧
      g' * g = 1 ∧ g * g' = 1 ∧ α + β = A 0 0 + A 1 1 ∧ α * β = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  by_cases hc : c = 0
  · refine ⟨a, d, b, 1, 1, ?_, by simp, by simp, rfl, by simp [hc]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hc]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * (b * c))
      (by norm_num : 0 < 2)
    obtain ⟨α, hα⟩ : ∃ α : ℂ, α = (a + d + s) / 2 := ⟨_, rfl⟩
    have hroot : α ^ 2 - (a + d) * α + (a * d - b * c) = 0 := by
      rw [hα]; linear_combination (1 / 4 : ℂ) * hs
    refine ⟨α, a + d - α, 1, !![α - d, 1; c, 0], !![0, 1 / c; 1, -(α - d) / c], ?_, ?_, ?_,
      by show α + (a + d - α) = a + d; ring,
      by show α * (a + d - α) = a * d - b * c; linear_combination -hroot⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hroot | linear_combination -hroot
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)
theorem trace_rhoE (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) = symTraceC w (a + d) (a * d - b * c) := by
  obtain ⟨α, β, e, g, g', h, h1, h2, h3, h4⟩ := exists_triangular !![a, b; c, d]
  have := trace_rhoM_conj w _ _ g g' h h1 h2
  simp only [rhoM] at this
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at this h3 h4
  rw [this, trace_rhoE_upper, h3, h4]
theorem trace_polyActW (w : ℕ) (M : Mat2) :
    LinearMap.trace ℂ (degreeLT ℂ (w + 1))
      ((polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP)) =
      (symTrace w M.trace M.det : ℂ) := by
  rw [symTrace_cast]
  have e : (polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP) =
      rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ) := rfl
  rw [e, trace_rhoE, Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast; rfl
end RamanujanPeterssonGeneral.TrVN
end

noncomputable section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
abbrev Vw (w : ℕ) := degreeLT ℂ (w + 1)
def blockOp {ι : Type*} [Fintype ι] (w : ℕ) (R : Module.End ℂ (Vw w)) (K : ι → ι → ℂ) :
    Module.End ℂ (ι → Vw w) where
  toFun Ψ y := ∑ x, K y x • R (Ψ x)
  map_add' Ψ Φ := by ext1 y; simp [Finset.sum_add_distrib]
  map_smul' c Ψ := by
    ext1 y; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
theorem trace_blockOp {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) (R : Module.End ℂ (Vw w))
    (K : ι → ι → ℂ) :
    LinearMap.trace ℂ _ (blockOp w R K) = (∑ y, K y y) * LinearMap.trace ℂ _ R := by
  let b := degLTbasis w
  let B := Pi.basis (fun _ : ι => b)
  rw [LinearMap.trace_eq_matrix_trace ℂ B, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
    Matrix.trace, Fintype.sum_sigma, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hB : B ⟨y, i⟩ = Pi.single y (b i) := by simp [B, Pi.basis_apply]
  have hrepr : ∀ z : ι → Vw w, B.repr z ⟨y, i⟩ = b.repr (z y) i := fun z => by
    simp [B, Pi.basis_repr]
  have : blockOp w R K (Pi.single y (b i)) y = K y y • R (b i) := by
    simp only [blockOp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hB, hrepr, this]
  simp
end RamanujanPeterssonGeneral.TrVN
end

noncomputable section
namespace RamanujanPeterssonGeneral.TrVN
open RamanujanPetersson Polynomial Finset
variable (N : ℕ) [NeZero N] (w : ℕ)
def iV : VN N w →ₗ[ℂ] (PVec N → Vw w) where
  toFun Φ v := ⟨Φ.1 v, (Φ.2 v).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def rV : (PVec N → Vw w) →ₗ[ℂ] VN N w where
  toFun Ψ := ⟨fun v => if addOrderOf v = N then
      (((1 / 2 : ℂ) • (Ψ v + Ψ (-v)) : Vw w) : ℂ[X]) else 0, by
    intro v
    refine ⟨?_, fun h => by simp [h], ?_⟩
    · show (if addOrderOf v = N then _ else 0) ∈ _
      split_ifs
      · exact Subtype.property _
      · exact zero_mem _
    · simp only [addOrderOf_neg, neg_neg, add_comm (Ψ (-v))]⟩
  map_add' Ψ Φ := by
    ext1; funext v
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs
    · simp only [Pi.add_apply, Submodule.coe_smul, Submodule.coe_add, smul_add]; abel
    · simp
  map_smul' c Ψ := by
    ext1; funext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [Pi.smul_apply, Submodule.coe_smul, Submodule.coe_add, smul_add, smul_comm c]
    · simp
lemma rV_iV : rV N w ∘ₗ iV N w = LinearMap.id := by
  ext1 Φ
  apply Subtype.ext; funext v
  by_cases h : addOrderOf v = N
  · simp only [rV, iV, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      LinearMap.id_apply, ite_eq_left h, Submodule.coe_smul, Submodule.coe_add]
    rw [(Φ.2 v).2.2]
    rw [← two_smul ℂ (Φ.1 v), smul_smul]; norm_num
  · simp [rV, iV, h, (Φ.2 v).2.1 h]
lemma iV_injective : Function.Injective (iV N w) := by
  intro Φ Ψ h
  apply Subtype.ext; funext v
  have := congrFun h v
  exact congrArg Subtype.val this
instance : Module.Finite ℂ (Vw w) := Module.Finite.of_basis (degLTbasis w)
instance : Module.Finite ℂ (VN N w) := Module.Finite.of_injective (iV N w) (iV_injective N w)
def RM (w : ℕ) (M : Mat2) : Module.End ℂ (Vw w) :=
  rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ)
lemma RM_coe (M : Mat2) (P : Vw w) : ((RM w M P : Vw w) : ℂ[X]) = polyActW w M P := rfl
def K1 (M : Mat2) (y x : PVec N) : ℂ := if rowAct N x M = y then 1 else 0
def Kfull (M : Mat2) (y x : PVec N) : ℂ :=
  if addOrderOf y = N then
    ((if rowAct N x M = y then 1 else 0) + (if rowAct N x M = -y then 1 else 0)) / 2 else 0
lemma key (M : Mat2) (y : PVec N) (Ψ : PVec N → Vw w) :
    (if addOrderOf y = N then (1 / 2 : ℂ) • (∑ x, K1 N M y x • RM w M (Ψ x) +
        ∑ x, K1 N M (-y) x • RM w M (Ψ x)) else 0 : Vw w) =
      ∑ x, Kfull N M y x • RM w M (Ψ x) := by
  split_ifs with h
  · rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    simp only [K1, Kfull, ite_eq_left h]
    ring
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [Kfull, h]
lemma iV_rV_blockOp (M : Mat2) :
    iV N w ∘ₗ rV N w ∘ₗ blockOp w (RM w M) (K1 N M) = blockOp w (RM w M) (Kfull N M) := by
  refine LinearMap.ext fun Ψ => ?_
  funext y
  apply Subtype.ext
  show _ = ((∑ x, Kfull N M y x • RM w M (Ψ x) : Vw w) : ℂ[X])
  rw [← key N w M y Ψ]
  simp only [LinearMap.coe_comp, Function.comp_apply, iV, rV, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [blockOp]
lemma iV_restrict (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) (Φ : VN N w) :
    iV N w ((actN N w M).restrict h Φ) = blockOp w (RM w M) (K1 N M) (iV N w Φ) := by
  funext y
  apply Subtype.ext
  show (actN N w M Φ.1) y = ((∑ x, K1 N M y x • RM w M (iV N w Φ x) : Vw w) : ℂ[X])
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : rowAct N x M = y <;> simp [K1, hx, RM_coe, iV]
lemma restrict_eq (hw : Even w) (M : Mat2) (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    (actN N w M).restrict h = rV N w ∘ₗ blockOp w (RM w M) (K1 N M) ∘ₗ iV N w := by
  refine LinearMap.ext fun Φ => ?_
  have := congrArg (rV N w) (iV_restrict N w hw M hM h Φ)
  rw [← LinearMap.comp_apply (rV N w) (iV N w), rV_iV] at this
  simpa using this
lemma trace_restrict_actN (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) :
    LinearMap.trace ℂ (VN N w) ((actN N w M).restrict h) =
      (∑ y, Kfull N M y y) * (symTrace w M.trace M.det : ℂ) := by
  rw [restrict_eq N w hw M h hM, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (iV N w) (rV N w ∘ₗ blockOp w (RM w M) (K1 N M)),
    iV_rV_blockOp, trace_blockOp]
  congr 1
  exact trace_polyActW w M
end RamanujanPeterssonGeneral.TrVN
end

section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset RamanujanPeterssonGeneral.TrVN
theorem trace_restrict_VN (N : ℕ) [NeZero N] (hN : ∀ M, ∑ y, Kfull N M y y = 1) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) :
    LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w ξ)) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace M.det : ℂ) := by
  have hunit : ∀ M ∈ ξ.coeff.support, IsUnit ((M.det : ℤ) : ZMod N) := by
    intro M hM
    rw [hS M hM, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime m N).2 hm
  have hM : ∀ M ∈ ξ.coeff.support, ∀ x ∈ VN N w, actN N w M x ∈ VN N w :=
    fun M hM x hx => actN_mem_VN N w hw M (hunit M hM) x hx
  have hξ : ∀ x ∈ VN N w, algActN N w ξ x ∈ VN N w := by
    intro x hx
    simp only [algActN, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun M hMs => Submodule.smul_mem _ _ (hM M hMs x hx)
  have happ : ∀ (f : FunN N →ₗ[ℂ] FunN N) (h : ∀ x ∈ VN N w, f x ∈ VN N w) (x : VN N w),
      ((restrictOp (VN N w) f x : VN N w) : FunN N) = f x := by
    intro f h x
    simp [restrictOp, dite_eq_left h]
  have hres : restrictOp (VN N w) (algActN N w ξ) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • restrictOp (VN N w) (actN N w M) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [happ _ hξ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      algActN]
    refine Finset.sum_congr rfl fun M hMs => ?_
    rw [happ _ (hM M hMs)]
  rw [hres, map_sum]
  refine Finset.sum_congr rfl fun M hMs => ?_
  rw [map_smul, restrictOp, dite_eq_left (hM M hMs), trace_restrict_actN N w hw M (hunit M hMs) _,
    hN M, smul_eq_mul]
  ring
end RamanujanPeterssonGeneral
end
end

-- RTDivision. Positive even weight, level-one adaptation.
-- Based on AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b
-- and RedTeamAHeckeProgressionMoments 678b40a3141e83178ebcb6e3d2623892d908981c
-- including material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the full even-weight trace with the two period directions kept together.
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset

lemma class_sum_trace (w : ℕ) (hw : Even w) (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hC : PropC n ξ) :
    ∑ M ∈ ξ.coeff.support, ξ.coeff M * (symTrace w M.trace n : ℚ) =
      -∑ t ∈ Icc (-(2 * n : ℤ)) (2 * n),
        (symTrace w t n : ℚ) * (hurwitzExt (4 * n - t ^ 2) : ℚ) := by
  classical
  set q : ℤ → ℚ := fun t => (symTrace w t n : ℚ) with hq
  have hqe : ∀ t, q (-t) = q t := fun t => by
    simp only [hq]; rw [symTrace_neg_of_even w hw]
  set N : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * n with hN
  set F : ℕ → ℚ :=
    fun t => if t = 0 then -hurwitzExt (4 * n) else -2 * hurwitzExt (4 * n - (t : ℤ) ^ 2) with hF
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ range (N + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, ξ.coeff M * q M.trace =
      ∑ t ∈ range (N + 1), q t * F t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfib : ∀ M ∈ ξ.coeff.support.filter (fun M => M.trace.natAbs = t),
        ξ.coeff M * q M.trace = q t * ξ.coeff M := by
      intro M hM
      have h := (Finset.mem_filter.1 hM).2
      have : q M.trace = q t := by
        rcases Int.natAbs_eq M.trace with h' | h'
        · rw [h', h]
        · rw [h', hqe, h]
      rw [this]; ring
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    congr 1
    exact classSum_hurwitzExt n hn ξ.coeff.support ξ.coeff hS hC t
  have step2 : ∑ t ∈ range (N + 1), q t * F t = ∑ t ∈ range (2 * n + 1), q t * F t := by
    symm
    refine Finset.sum_subset (by intro x; simp only [mem_range]; omega) ?_
    intro t ht ht2
    simp only [mem_range, not_lt] at ht ht2
    have : F t = 0 := by
      simp only [hF]
      rw [ite_eq_right (by omega), hurwitzExt_eq_zero_of_gt n hn t (by omega)]; ring
    rw [this]; ring
  rw [step1, step2]
  have := sum_Icc_even (fun t => q t * hurwitzExt (4 * n - t ^ 2)) (fun t => by
    simp [hqe]) (2 * n)
  push_cast at this
  rw [this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · subst ht; simp [hF]
  · simp [hF, ht]; ring

theorem sum_symTrace_hurwitz_div (w p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n), (symTrace w t (p ^ n) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ n - t ^ 2) / (p : ℤ) ^ 2) else 0) =
      if 2 ≤ n then (p : ℚ) ^ (w + 1) * ∑ s ∈ Icc (-(2 * p ^ (n - 2) : ℤ)) (2 * p ^ (n - 2)),
        (symTrace w s (p ^ (n - 2)) : ℚ) * hurwitz (4 * (p : ℤ) ^ (n - 2) - s ^ 2) else 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5' : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hp0 : (0 : ℤ) < p := by omega
  by_cases h2 : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [ite_eq_left h2]
    simp only [Nat.add_sub_cancel]
    set Q : ℤ := (p : ℤ) ^ m with hQ
    have hQpos : 0 < Q := by positivity
    have hq : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * Q := by rw [hQ]; ring
    set g : ℤ → ℚ := fun t => (symTrace w t (p ^ (m + 2)) : ℚ) *
        (if (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 then
          p * hurwitz ((4 * (p : ℤ) ^ (m + 2) - t ^ 2) / (p : ℤ) ^ 2) else 0) with hg
    set f : ℤ → ℚ := fun s => (symTrace w s Q : ℚ) * hurwitz (4 * Q - s ^ 2) with hf
    have vanish : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → g t = 0 := by
      intro t ht
      have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 := by
        intro h
        apply ht
        have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) - t ^ 2 :=
          dvd_trans (dvd_pow_self _ two_ne_zero) h
        have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ (m + 2) :=
          Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
        have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
        exact hpZ.dvd_of_dvd_pow h3
      simp [hg, this]
    have key : ∀ s : ℤ, g (p * s) = (p : ℚ) ^ (w + 1) * f s := by
      intro s
      have hd : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2 = (p : ℤ) ^ 2 * (4 * Q - s ^ 2) := by
        rw [hq]; ring
      have hdiv : (4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * s) ^ 2) / (p : ℤ) ^ 2 = 4 * Q - s ^ 2 := by
        rw [hd]; exact Int.mul_ediv_cancel_left _ (by positivity)
      have hsym : (symTrace w ((p : ℤ) * s) (p ^ (m + 2)) : ℚ) =
          (p : ℚ) ^ w * symTrace w s Q := by
        have := symTrace_mul_sq w (p : ℤ) s Q
        rw [← hq] at this
        have h' : ((p : ℤ) ^ (m + 2)) = ((p ^ (m + 2) : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; push_cast; ring
      simp only [hg, hf]
      rw [ite_eq_left (by rw [hd]; exact dvd_mul_right _ _), hdiv, hsym]
      ring
    have hsub : (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s) ⊆
        Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)) := by
      intro t ht
      simp only [mem_image, mem_Icc] at ht ⊢
      obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := ht
      push_cast
      rw [hq]
      constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 hp0.le]
    have step1 : ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t =
        ∑ t ∈ (Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q)).image (fun s => (p : ℤ) * s), g t := by
      symm
      apply Finset.sum_subset hsub
      intro t ht hnot
      apply vanish
      intro hdvd
      obtain ⟨s, rfl⟩ := hdvd
      apply hnot
      simp only [mem_image, mem_Icc] at ht ⊢
      refine ⟨s, ?_, rfl⟩
      push_cast at ht
      rw [hq] at ht
      have h3 : (p : ℤ) ^ 2 * Q = (p : ℤ) * ((p : ℤ) * Q) := by ring
      rw [h3] at ht
      have h4 := ht.1
      have h5 := ht.2
      constructor
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
      · by_contra hc
        push Not at hc
        nlinarith [mul_lt_mul_of_pos_left hc hp0]
    have hinj : Function.Injective (fun s : ℤ => (p : ℤ) * s) := fun a b h =>
      mul_left_cancel₀ hp0.ne' h
    have step2 : ∑ s ∈ Icc (-(2 * (p : ℤ) * Q)) (2 * (p : ℤ) * Q), f s =
        ∑ s ∈ Icc (-(2 * Q)) (2 * Q), f s := by
      symm
      apply Finset.sum_subset
      · intro s hs
        simp only [mem_Icc] at hs ⊢
        have h1 : (1 : ℤ) ≤ p := by omega
        constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hQpos.le]
      · intro s hs hnot
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have : 4 * Q - s ^ 2 < 0 := by
          have habs : 2 * Q < |s| := by
            rcases hnot with h | h
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; exact h
          have hsq : (2 * Q) ^ 2 < s ^ 2 :=
            sq_lt_sq.2 (by rwa [abs_of_pos (by positivity)])
          nlinarith
        simp [hf, hurwitz_of_neg this]
    change ∑ t ∈ Icc (-(2 * ((p ^ (m + 2) : ℕ) : ℤ))) (2 * ((p ^ (m + 2) : ℕ) : ℤ)), g t = _
    rw [step1, Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [key]
    rw [← Finset.mul_sum, step2]
  · have h1 : n = 1 := by omega
    subst h1
    rw [ite_eq_right h2]
    apply Finset.sum_eq_zero
    intro t _
    have : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := by
      intro h
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 - t ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) h
      have h2' : (p : ℤ) ∣ 4 * (p : ℤ) ^ 1 := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have h3 : (p : ℤ) ∣ t ^ 2 := (dvd_sub_right h2').1 h1
      obtain ⟨s, rfl⟩ := hpZ.dvd_of_dvd_pow h3
      have h4 : (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ 1 := by
        have : (p : ℤ) ^ 2 ∣ ((p : ℤ) * s) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
        exact (dvd_sub_left this).1 h
      have h5 : (p : ℤ) ∣ 4 := by
        have : (p : ℤ) * p ∣ p * 4 := by
          have : (p : ℤ) ^ 2 = p * p := sq _
          rw [← this]; simpa [mul_comm] using h4
        exact (mul_dvd_mul_iff_left hp0.ne').1 this
      have := Int.le_of_dvd (by norm_num) h5
      omega
    rw [ite_eq_right this, mul_zero]

end RamanujanPeterssonGeneral
end
