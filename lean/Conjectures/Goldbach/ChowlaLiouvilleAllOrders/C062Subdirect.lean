import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0042
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C050Lift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Subdirect.Height
/-! # Bounded spanning sets and adapted rational bases -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Vectors whose coordinates have bounded numerator and denominator. -/
def small (e : Basis (Fin m) ℚ L) (H : ℕ) : Set L :=
  {x | ∀ i, RationalHeightLE (e.repr x i) H}

/-- A bounded family of generators suffices, with no bound on its cardinality. -/
def Generated (e : Basis (Fin m) ℚ L) (U : Submodule ℚ L) (H : ℕ) : Prop :=
  Submodule.span ℚ (small e H ∩ (U : Set L)) = U

theorem Generated.of_span {ι : Type*} (v : ι → L)
    (h : Submodule.span ℚ (Set.range v) = U) (hv : ∀ i, v i ∈ small e H) :
    Generated e U H := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hv i, by rw [← h]; exact Submodule.subset_span (Set.mem_range_self i)⟩

theorem Generated.mono {F : ℕ} (h : Generated e U H) (hle : H ≤ F) :
    Generated e U F := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun x hx => ⟨fun i => (hx.1 i).mono hle, hx.2⟩

theorem Generated.subset (h : Generated e U H) (hle : U ≤ V) :
    U ≤ Submodule.span ℚ (small e H ∩ (V : Set L)) := by
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hle hx.2⟩

theorem Generated.sup (h : Generated e U H) (g : Generated e V H) :
    Generated e (U ⊔ V) H :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (sup_le (h.subset le_sup_left) (g.subset le_sup_right))

theorem span_small (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (small e H) = ⊤ := by
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact fun j => (basis_repr_height_one e i j).mono hH

theorem layer_generated (e : Basis (Fin m) ℚ L)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    Generated e (layer L n).toSubmodule (lieCoordinateHeight m H n) := by
  obtain ⟨r,_,v,hv,hb⟩ := exists_bounded_layer_spanning e hc n
  rw [Fintype.card_fin] at hb
  exact Generated.of_span v hv hb

theorem bounded_flag {n : ℕ} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (P : Fin n → Submodule ℚ L) (hP : Antitone P) (h : ∀ i, Generated e (P i) H) :
    ∃ (b : Basis (Fin m) ℚ L) (k : Fin n → ℕ),
      (∀ j, b j ∈ small e H) ∧ (∀ i, k i ≤ m) ∧ ∀ i, P i = basisTail b (k i) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set P hP (small e H) (span_small e hH) h
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,w,hw,_,hb,he⟩ := hf
  exact ⟨b, fun i => weightCut w i.val,hb,fun _ => weightCut_le _ _,
    fun i => (he i).trans (span_weight_gt_eq_basisTail b w hw i.val)⟩

/-- Any spanning family contains a basis. -/
theorem basis_from_span (e : Basis (Fin m) ℚ L) (S : Set L)
    (hS : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin m) ℚ L, ∀ j, b j ∈ S := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set (fun _ : Fin 0 => (⊤ : Submodule ℚ L))
    (fun _ _ _ => le_rfl) S hS (fun i => Fin.elim0 i)
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,_,_,_,hb,_⟩ := hf
  exact ⟨b,hb⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Bounded
/-! # Bounded annihilators and bounded maps from bounded generators -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Matrix-entry bound for a linear map in a specified basis. -/
def MapHeight (e : Basis (Fin m) ℚ L) (φ : L →ₗ[ℚ] L) (H : ℕ) : Prop :=
  ∀ i, φ (e i) ∈ small e H

def FormHeight (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (H : ℕ) : Prop :=
  ∀ i, RationalHeightLE (χ (e i)) H

theorem bounded_annihilator (hH : 1 ≤ H) (h : Generated e U H) (hu : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (rationalSolveHeight m H) := by
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e hH (fun _ : Fin 1 => U)
    (fun _ _ _ => le_rfl) (fun _ => h)
  have h₀ : 0 < k 0 := by
    by_contra! hn
    exact hu ((he 0).trans (by rw [Nat.eq_zero_of_le_zero hn, basisTail_zero]))
  let i : Fin m := ⟨0,h₀.trans_le (hk 0)⟩
  refine ⟨b.coord i,?_,?_,?_⟩
  · intro hzero
    have ht := DFunLike.congr_fun hzero (b i)
    simp [Basis.coord_apply] at ht
  · intro x hx
    rw [he 0] at hx
    exact hx i h₀
  · have hinv := inverse_basis_entries_height e b hH hb
    rw [Fintype.card_fin] at hinv
    exact fun j => hinv j i

def mapCost (m H : ℕ) : ℕ := (m+1) * (rationalSolveHeight m H * H)^m

theorem map_height_of_basis (e b : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (hb : ∀ i, b i ∈ small e H) (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (b i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  have hinv := inverse_basis_entries_height e b hH hb
  rw [Fintype.card_fin] at hinv
  intro i j
  have hsum := rationalHeightLE_sum (fun t => b.repr (e i) t * e.repr (φ (b t)) j)
    (fun t => (hinv i t).mul (hφ t j))
  rw [Fintype.card_fin] at hsum
  change RationalHeightLE (e.coord j (φ (e i))) _
  rw [← b.sum_repr (e i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hsum

theorem map_height_of_span {ι : Type*} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (v : ι → L) (h : Submodule.span ℚ (Set.range v) = ⊤) (hv : ∀ i, v i ∈ small e H)
    (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (v i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  obtain ⟨b,hb⟩ := basis_from_span e _ h
  refine map_height_of_basis e b hH ?_ φ ?_
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hv a
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hφ a

theorem span_projection {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (π : L × L →ₗ⁅ℚ⁆ L) :
    Submodule.span ℚ (Set.range (fun i => π (v i))) = (π.comp K.incl).range.toSubmodule := by
  change Submodule.span ℚ (Set.range (π.toLinearMap ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, h]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Choices
/-! # Height-controlled subdirect product choices -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem Graph.left_top (h : Graph K φ) : (left K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨(x,φ.symm x),(h _ _).mpr (φ.apply_symm_apply x).symm⟩,rfl⟩

theorem Graph.right_top (h : Graph K φ) : (right K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨⟨(φ y,y),(h _ _).mpr rfl⟩,rfl⟩

theorem Graph.bounded (hg : Graph K φ) (hH : 1 ≤ H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
      MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  have he (i : ι) : (v i).1 = φ (v i).2 := by
    apply (hg _ _).mp
    change v i ∈ K.toSubmodule
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hL : Submodule.span ℚ (Set.range (fun i => (v i).1)) = ⊤ :=
    (span_projection v h (LieHom.fst ℚ L L)).trans hg.left_top
  have hR : Submodule.span ℚ (Set.range (fun i => (v i).2)) = ⊤ :=
    (span_projection v h (LieHom.snd ℚ L L)).trans hg.right_top
  constructor
  · apply map_height_of_span e hH _ hR hr
    intro i
    change φ (v i).2 ∈ small e H
    rw [← he i]
    exact hl i
  · apply map_height_of_span e hH _ hL hl
    intro i
    change φ.symm (v i).1 ∈ small e H
    rw [he i, φ.symm_apply_apply]
    exact hr i

theorem input_le_layer_cost (m H n : ℕ) : H ≤ lieCoordinateHeight m H n := by
  refine le_trans ?_ (lieCoordinateHeight_mono_length m H (Nat.zero_le n))
  simp only [lieCoordinateHeight, pow_zero, pow_one]
  omega

def formCost (m H : ℕ) : ℕ := rationalSolveHeight m (lieCoordinateHeight m H 1)

theorem bounded_horizontal (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (h : Generated e U H) (hu : U ⊔ comm L ≠ ⊤) :
    ∃ χ, χ ≠ 0 ∧ Horizontal χ ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (formCost m H) := by
  have hg := (h.mono (input_le_layer_cost m H 1)).sup (layer_generated e hc 1)
  obtain ⟨χ,hχ,hker,hh⟩ := bounded_annihilator (lieCoordinateHeight_pos _ _ _) hg hu
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,h₁,hh⟩

/-- The horizontal obstructions and both directions of the graph have
    bounds independent of the size of the supplied spanning family. -/
theorem bounded_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    (∃ χ, Obstruction K χ ∧ FormHeight e χ (formCost m H)) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
        MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases h₁ : LeftCenter K
      · exact Or.inl h₁
      right
      by_cases h₂ : RightCenter K
      · exact Or.inl h₂
      obtain ⟨φ,hg⟩ := graph_of_abelianization hnil hd hL hR h₁ h₂
      exact Or.inr ⟨φ,hg,hg.bounded hH v h hl hr⟩
    have hgen : Generated e (right K).range.toSubmodule H :=
      Generated.of_span _ (span_projection v h (LieHom.snd ℚ L L)) hr
    obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hR
    exact Or.inl ⟨χ,⟨hχ,hh,Or.inr
      (fun x y hxy => hker ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩
  have hgen : Generated e (left K).range.toSubmodule H :=
    Generated.of_span _ (span_projection v h (LieHom.fst ℚ L L)) hl
  obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hL
  exact Or.inl ⟨χ,⟨hχ,hh,Or.inl
    (fun x y hxy => hker ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Frame
/-! # Bounded splitting at the first two commutator layers -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- In a nonabelian nilpotent Lie algebra the first two commutator
    layers are distinct. -/
theorem comm_not_le_next (hnil : layer L s = ⊥)
    (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0) :
    ¬ comm L ≤ (layer L 2).toSubmodule := by
  intro he
  have hstep : layer L 1 ≤ layer L 2 := he
  have hle (n : ℕ) : layer L 1 ≤ layer L n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      refine hstep.trans ?_
      change layer L (1+1) ≤ layer L (n+1)
      rw [layer, layer, lowerCentralSeries_succ, lowerCentralSeries_succ _ _ _ n]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨x,y,hxy⟩ := hna
  have h := hle s (show ⁅x,y⁆ ∈ layer L 1 from mem_comm _ _)
  rw [hnil, LieSubmodule.mem_bot] at h
  exact hxy h

/-- In the basis b the first k coordinates describe the abelianization,
    and coordinate k vanishes on the third term of the lower central series. -/
structure Frame (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) where
  b : Basis (Fin m) ℚ L
  k : ℕ
  hk : k < m
  first : comm L = basisTail b k
  second : (layer L 2).toSubmodule ≤ basisTail b (k+1)

theorem frame_exists (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ F : Frame L m, ∀ i, F.b i ∈ small e (lieCoordinateHeight m H 2) := by
  let P := fun i : Fin 2 => (layer L (i.val+1)).toSubmodule
  have hP : Antitone P := by
    intro i j hij
    exact antitone_lowerCentralSeries ℚ L L (Nat.succ_le_succ hij)
  have hgen (i : Fin 2) : Generated e (P i) (lieCoordinateHeight m H 2) :=
    (layer_generated e hc (i.val+1)).mono (lieCoordinateHeight_mono_length _ _ (by omega))
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e (lieCoordinateHeight_pos _ _ _) P hP hgen
  have h₀ : comm L = basisTail b (k 0) := he 0
  have h₁ : (layer L 2).toSubmodule = basisTail b (k 1) := he 1
  have hlt : k 0 < k 1 := by
    by_contra! hn
    apply comm_not_le_next hnil hna
    rw [h₀,h₁]
    exact basisTail_antitone b hn
  refine ⟨⟨b,k 0,hlt.trans_le (hk 1),h₀,?_⟩,hb⟩
  rw [h₁]
  exact basisTail_antitone b hlt

namespace Frame

variable (F : Frame L m)

/-- Index of the chosen commutator coordinate. -/
def central : Fin m := ⟨F.k,F.hk⟩

/-- Initial coordinates in the adapted basis. -/
def index (i : Fin F.k) : Fin m := i.castLE F.hk.le

def horizontal : L →ₗ[ℚ] (Fin F.k → ℚ) :=
  LinearMap.pi fun i => F.b.coord (F.index i)

def vertical : L →ₗ[ℚ] ℚ := F.b.coord F.central

theorem horizontal_kernel : LinearMap.ker F.horizontal = comm L := by
  rw [F.first]
  ext x
  constructor
  · intro h i hi
    exact congrFun (show F.horizontal x = 0 from h) ⟨i.val,hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ i.isLt

theorem horizontal_bracket (x y : L) : F.horizontal ⁅x,y⁆ = 0 := by
  rw [← LinearMap.mem_ker, F.horizontal_kernel]
  exact mem_comm _ _

theorem vertical_on_layer {x : L} (hx : x ∈ layer L 2) : F.vertical x = 0 :=
  F.second hx F.central (Nat.lt_succ_self _)

theorem vertical_mem : F.b F.central ∈ comm L := by
  rw [F.first]
  exact basis_mem_tail _ _ le_rfl

theorem vertical_self : F.vertical (F.b F.central) = 1 := by simp [vertical]

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Form
/-! # The alternating form through the abelianization -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Linear section of the horizontal projection. -/
def lift (x : Fin F.k → ℚ) : L := ∑ i, x i • F.b (F.index i)

theorem index_ne_central (i : Fin F.k) : F.index i ≠ F.central :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem index_injective : Function.Injective F.index :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)

theorem horizontal_lift (x : Fin F.k → ℚ) : F.horizontal (F.lift x) = x := by
  funext j
  change F.b.coord (F.index j) (F.lift x) = x j
  simp only [lift, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, F.index_injective.eq_iff, smul_eq_mul]
  simp

theorem vertical_lift (x : Fin F.k → ℚ) : F.vertical (F.lift x) = 0 := by
  simp [lift, vertical, F.index_ne_central]

theorem remainder_mem (x : L) : x - F.lift (F.horizontal x) ∈ comm L := by
  rw [← F.horizontal_kernel, LinearMap.mem_ker, map_sub, horizontal_lift, sub_self]

theorem bracket_right (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅x,F.lift (F.horizontal y)⁆ := by
  have h := F.vertical_on_layer (bracket_mem (n := 1) x (F.remainder_mem y))
  rw [lie_sub, map_sub, sub_eq_zero] at h
  exact h

theorem bracket_left (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅F.lift (F.horizontal x),y⁆ := by
  rw [← lie_skew x y, ← lie_skew (F.lift _) y, map_neg, map_neg, F.bracket_right y x]

/-- The rational array before the single common denominator is cleared. -/
def coeff (i j : Fin F.k) : ℚ := F.vertical ⁅F.b (F.index i), F.b (F.index j)⁆

theorem coeff_skew (i j : Fin F.k) : F.coeff i j = - F.coeff j i := by
  unfold coeff
  rw [← map_neg, lie_skew]

theorem coeff_formula (x y : L) :
    F.vertical ⁅x,y⁆ =
      ∑ j, (∑ i, F.coeff i j * F.horizontal x i) * F.horizontal y j := by
  rw [F.bracket_left x y, F.bracket_right _ y]
  simp only [lift, lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_nonzero : ∃ i j, F.coeff i j ≠ 0 := by
  by_contra! hn
  have h : comm L ≤ LinearMap.ker F.vertical := by
    apply comm_le
    intro x y
    rw [LinearMap.mem_ker, F.coeff_formula]
    simp [hn]
  have he : F.vertical (F.b F.central) = 0 := h F.vertical_mem
  exact one_ne_zero (F.vertical_self.symm.trans he)

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Budget
/-! # Polynomial log-height bounds for the rational graph and obstructions -/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

variable {p : ℝ}

lemma height_floor_exp (q : ℚ) (p : ℝ) :
    RationalHeightLE q ⌊exp p⌋₊ ↔ rationalLogHeight q ≤ p := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [RationalHeightLE, rationalLogHeight, log_le_iff_le_exp (hd.trans_le (le_max_right _ _)),
    max_le_iff, Nat.le_floor_iff (exp_pos p).le, Nat.le_floor_iff (exp_pos p).le]

lemma logHeight_le {q : ℚ} (hq : RationalHeightLE q H) (hH : (H : ℝ) ≤ exp p) :
    rationalLogHeight q ≤ p :=
  (height_floor_exp _ _).mp (hq.mono (Nat.le_floor hH))

lemma poly_ge (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) : p + 2 ≤ (p + 2)^a :=
  le_self_pow₀ (by linarith) (by omega)

lemma poly_step (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    (p+2)^a + 2 ≤ (p+2)^(a+1) := by
  have ht := poly_ge hp ha
  rw [pow_succ]
  nlinarith

lemma poly_iterate (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ((p+2)^a + 2)^b ≤ (p+2)^((a+1)*b) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (poly_step hp ha) b

lemma cost_product (hp : 0 ≤ p) {a : ℕ} {U V : ℕ}
    (hu : (U : ℝ) ≤ exp ((p+2)^a)) (hv : (V : ℝ) ≤ exp ((p+2)^a)) :
    ((U*V : ℕ) : ℝ) ≤ exp ((p+2)^(a+1)) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul hu hv (by positivity) (by positivity)).trans
  rw [← exp_add, exp_le_exp, pow_succ]
  nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ p+2) a) hp]

lemma mapCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (mapCost m H : ℝ) ≤ exp ((p+2)^8) := by
  have h₁ := rationalSolveHeight_le_budget m H hp hm hH
  have h₂ : (H : ℝ) ≤ exp ((p+2)^5) :=
    hH.trans (exp_le_exp.mpr (by linarith [poly_ge hp (show 1 ≤ 5 by decide)]))
  exact rational_sum_cost_le_exp _ _ hp 6 1 (cost_product hp h₁ h₂)
    (by rw [pow_one]; linarith)

lemma formCost_bound (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) (hH : (H : ℝ) ≤ exp p) :
    (formCost m H : ℝ) ≤ exp ((p+2)^30) := by
  have h₀ : (m : ℝ) ≤ (p+2)^5 := by linarith [poly_ge hp (show 1 ≤ 5 by decide)]
  have h₁ : (lieCoordinateHeight m H 1 : ℝ) ≤ exp ((p+2)^5) :=
    lieCoordinateHeight_le_exp _ _ _ hp hm hH
  exact (rationalSolveHeight_le_budget _ _ (by positivity) h₀ h₁).trans
    (exp_le_exp.mpr (poly_iterate hp (by decide : 1 ≤ 5) 5))

/-- Uniform bounds in the logarithmic normalization of the nilmanifold
    model. The cardinality of the spanning family plays no role. -/
theorem log_choices (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i j, rationalLogHeight (e.repr (v i).1 j) ≤ p)
    (hr : ∀ i j, rationalLogHeight (e.repr (v i).2 j) ≤ p) :
    (∃ χ, Obstruction K χ ∧ ∀ i, rationalLogHeight (χ (e i)) ≤ (p+2)^30) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8) ∧
        (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ (p+2)^8) := by
  let H := ⌊exp p⌋₊
  have hH : 1 ≤ H := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hp)
  have hU : (H : ℝ) ≤ exp p := Nat.floor_le (exp_pos p).le
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  rcases bounded_choices hnil hd hH hc' v h
      (fun i j => (height_floor_exp _ _).mpr (hl i j))
      (fun i j => (height_floor_exp _ _).mpr (hr i j)) with
      ⟨χ,hχ,hb⟩ | hl' | hr' | ⟨φ,hφ,h₁,h₂⟩
  · exact Or.inl ⟨χ,hχ,fun i => logHeight_le (hb i) (formCost_bound hp hm hU)⟩
  · exact Or.inr (Or.inl hl')
  · exact Or.inr (Or.inr (Or.inl hr'))
  · exact Or.inr (Or.inr (Or.inr ⟨φ,hφ,fun i j => logHeight_le (h₁ i j) (mapCost_bound hp hm hU),
      fun i j => logHeight_le (h₂ i j) (mapCost_bound hp hm hU)⟩))

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Quotient
/-! # A two-step quotient with an integral alternating form

The section, determinant clearing and factor of two use logarithmic
coordinates. In the group law the central cross term is exactly the
integral alternating form.
-/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Chowla.PrimeTwist.Spectrum

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

def array (ij : Fin F.k × Fin F.k) : ℚ := F.coeff ij.1 ij.2

def den : ℕ := arrayDenominator F.array

theorem den_pos : 0 < F.den := arrayDenominator_pos _

def entry (i j : Fin F.k) : ℤ := clearedArray F.array (i,j)

theorem entry_cast (i j : Fin F.k) :
    (F.entry i j : ℚ) = (F.den : ℚ) * F.coeff i j :=
  clearedArray_cast F.array (i,j)

def bracket : Chowla.PrimeTwist.Spectrum.Bracket (Fin F.k) where
  M := F.entry
  skew := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, F.entry_cast, F.entry_cast, F.coeff_skew i j, mul_neg]
  nonzero := by
    obtain ⟨i,j,h⟩ := F.coeff_nonzero
    refine ⟨i,j,?_⟩
    have h₀ : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
    intro he
    exact mul_ne_zero h₀ h ((F.entry_cast i j).symm.trans (by rw [he,Int.cast_zero]))

def scalar : L →ₗ[ℚ] ℚ := (2 * (F.den : ℚ)) • F.vertical

def quotient : L →ₗ[ℚ] (Fin F.k → ℚ) × ℚ := F.horizontal.prod F.scalar

theorem scalar_apply (x : L) : F.scalar x = 2 * (F.den : ℚ) * F.vertical x := rfl

theorem scalar_bracket (x y : L) :
    F.scalar ⁅x,y⁆ =
      2 * ∑ j, (∑ i, (F.bracket.M i j : ℚ) * F.horizontal x i) * F.horizontal y j := by
  rw [F.scalar_apply, F.coeff_formula]
  simp only [bracket, F.entry_cast, mul_assoc, ← Finset.mul_sum]

theorem scalar_layer {x : L} (hx : x ∈ layer L 2) : F.scalar x = 0 := by
  rw [F.scalar_apply, F.vertical_on_layer hx, mul_zero]

theorem quotient_kills_third : (layer L 2).toSubmodule ≤ LinearMap.ker F.quotient := by
  intro x hx
  have hu := antitone_lowerCentralSeries ℚ L L (by decide : 1 ≤ 2) hx
  have hh : F.horizontal x = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact hu
  exact Prod.ext hh (F.scalar_layer hx)

theorem quotient_surjective : Function.Surjective F.quotient := by
  rintro ⟨x,t⟩
  let z := F.b F.central
  have hz : F.horizontal z = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact F.vertical_mem
  have hd : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  let r : ℚ := t / (2 * F.den)
  refine ⟨F.lift x + r • z, Prod.ext ?_ ?_⟩
  · change F.horizontal (F.lift x + r • z) = x
    rw [map_add, F.horizontal_lift, map_smul, hz, smul_zero, add_zero]
  · change F.scalar (F.lift x + r • z) = t
    rw [F.scalar_apply, map_add, F.vertical_lift, map_smul, zero_add, smul_eq_mul]
    unfold z r
    rw [F.vertical_self, mul_one, mul_div_cancel₀ _ (by positivity : (2:ℚ) * F.den ≠ 0)]

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealQuotient
/-! # Real BCH laws in horizontal and scalar coordinates -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lieBCH_quadratic_mod (hs : 2 ≤ s) (x y : L) :
    lieBCH s x y - (x+y+(1/2:ℚ) • ⁅x,y⁆) ∈ layer L 2 := by
  let I := layer L 2
  have h₂ : LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) 2 = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq 2 (lieQuotientMap_surjective I),
      LieIdeal.map_eq_bot_iff]
    exact fun z hz => (lieQuotientMap_eq_zero I z).mpr hz
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, lieBCH_eq_quadratic_of_step_two hs h₂,
    map_add, map_add, map_smul, LieHom.map_lie, sub_self]

theorem linearMap_quadratic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : L →ₗ[ℚ] V) (hf : ∀ x y z : L, f ⁅x,⁅y,z⁆⁆ = 0)
    (hs : 2 ≤ s) (x y : L) :
    f (lieBCH s x y) = f x + f y + (1/2 : ℚ) • f ⁅x,y⁆ := by
  have h : (layer L 2).toSubmodule ≤ LinearMap.ker f := by
    refine layer_le (n := 1) ?_
    intro a b hb
    have hu : comm L ≤ LinearMap.ker (f.comp (LieAlgebra.ad ℚ L a)) :=
      comm_le (fun y z => hf a y z)
    exact hu hb
  have he := LinearMap.mem_ker.mp (h (lieBCH_quadratic_mod hs x y))
  rwa [map_sub, sub_eq_zero, map_add, map_add, map_smul] at he

end Chowla.Subdirect

namespace Chowla.Subdirect.Frame

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} (F : Frame L m)

def realHorizontal : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (Fin F.k → ℝ) :=
  LinearMap.pi fun i => realForm ((LinearMap.proj i).comp F.horizontal)

def realScalar : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ := realForm F.scalar

@[simp] theorem realHorizontal_tmul (r : ℝ) (x : L) :
    F.realHorizontal (r ⊗ₜ[ℚ] x) = r • fun i => (F.horizontal x i : ℝ) := by
  funext i
  exact realForm_tmul _ _ _

@[simp] theorem realScalar_tmul (r : ℝ) (x : L) :
    F.realScalar (r ⊗ₜ[ℚ] x) = r * F.scalar x :=
  realForm_tmul _ _ _

theorem realHorizontal_bracket (x y : ℝ ⊗[ℚ] L) : F.realHorizontal ⁅x,y⁆ = 0 := by
  funext i
  exact realForm_lie (χ := (LinearMap.proj i).comp F.horizontal)
    (fun a b => congrFun (F.horizontal_bracket a b) i) x y

theorem realScalar_bracket (x y : ℝ ⊗[ℚ] L) :
    F.realScalar ⁅x,y⁆ =
      2 * F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, F.realScalar_tmul, F.scalar_bracket,
        F.realHorizontal_tmul, F.realHorizontal_tmul,
        F.bracket.smul_left, F.bracket.smul_right]
      unfold Chowla.PrimeTwist.Spectrum.Bracket.apply
      push_cast
      ring
    | add x y hx hy =>
      rw [lie_add, map_add, map_add, F.bracket.add_right, hx, hy, mul_add]
  | add x y hx hy =>
    rw [add_lie, map_add, map_add, F.bracket.add_left, hx, hy, mul_add]

theorem realHorizontal_BCH (hs : 1 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realHorizontal (lieBCH s x y) = F.realHorizontal x + F.realHorizontal y :=
  linearMap_lieBCH_eq_add (F.realHorizontal.restrictScalars ℚ)
    F.realHorizontal_bracket hs x y

theorem realScalar_BCH (hs : 2 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realScalar (lieBCH s x y) = F.realScalar x + F.realScalar y +
      F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  have hz (a b c : ℝ ⊗[ℚ] L) : F.realScalar ⁅a,⁅b,c⁆⁆ = 0 := by
    rw [F.realScalar_bracket, F.realHorizontal_bracket]
    simp [Chowla.PrimeTwist.Spectrum.Bracket.apply]
  refine (linearMap_quadratic (F.realScalar.restrictScalars ℚ) hz hs x y).trans ?_
  simp only [LinearMap.restrictScalars_apply, F.realScalar_bracket, Rat.smul_def]
  push_cast
  ring

/-- The real quotient remains onto the entire product. -/
theorem real_surjective : Function.Surjective (F.realHorizontal.prod F.realScalar) := by
  classical
  rintro ⟨x,t⟩
  choose u hu using F.quotient_surjective
  let v (i : Fin F.k) := u (Pi.single i 1,0)
  let z := u (0,1)
  have hv (i) : F.horizontal (v i) = Pi.single i 1 :=
    congrArg Prod.fst (hu (Pi.single i 1,0))
  have hw (i) : F.scalar (v i) = 0 := congrArg Prod.snd (hu (Pi.single i 1,0))
  have hz : F.horizontal z = 0 := congrArg Prod.fst (hu (0,1))
  have ht : F.scalar z = 1 := congrArg Prod.snd (hu (0,1))
  refine ⟨(∑ i, x i ⊗ₜ[ℚ] v i) + t ⊗ₜ[ℚ] z, Prod.ext ?_ ?_⟩
  · change F.realHorizontal _ = x
    funext j
    simp [map_sum,hv,hz,Finset.sum_apply,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · change F.realScalar _ = t
    simp [map_sum,hw,ht]

end Chowla.Subdirect.Frame
end
end

-- Chowla.Subdirect.Projection
/-! # Log-height of the two-step projection -/

noncomputable section

noncomputable section

open scoped Classical
open Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

lemma array_budget {k T : ℕ} (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ exp ((p+2)^99)) :
    ((T ^ Fintype.card (Fin k × Fin k) : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hT (k*k)).trans
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_mul, show 101 = 2+99 by decide, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (Nat.cast_nonneg k) (by linarith)) (by positivity)

lemma scalar_budget {d D : ℕ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ exp ((p+2)^101)) (hD : (D : ℝ) ≤ exp ((p+2)^45)) :
    ((2*d*D : ℕ) : ℝ) ≤ exp ((p+2)^103) := by
  have h₂ : ((2 : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
    apply le_trans _ (add_one_le_exp _)
    have hp' := poly_ge hp (show 1 ≤ 101 by decide)
    norm_num
    linarith
  exact cost_product hp (cost_product hp h₂ hd) (hD.trans (exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith) (by decide : 45 ≤ 102))))

/-- The splitting, alternating matrix, and projection all have a single
    bound determined solely by dimension and input structure constants. -/
structure Frame.Bounds (F : Frame L m) (e : Basis (Fin m) ℚ L) (p : ℝ) : Prop where
  basis : ∀ i j, rationalLogHeight (e.repr (F.b i) j) ≤ (p+2)^8
  inverse : ∀ i j, rationalLogHeight (F.b.repr (e i) j) ≤ (p+2)^45
  horizontal : ∀ i j, rationalLogHeight (F.horizontal (e i) j) ≤ (p+2)^45
  scalar : ∀ i, rationalLogHeight (F.scalar (e i)) ≤ (p+2)^103
  denominator : (F.den : ℝ) ≤ exp ((p+2)^101)
  bracket : F.bracket.Bounded (exp ((p+2)^101))

theorem two_step (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ F : Frame L m, F.Bounds e p := by
  let H := ⌊exp p⌋₊
  let J := lieCoordinateHeight m H 2
  let D := rationalSolveHeight m J
  let T := rationalLieStructureHeight m (max J D)
  have h₀ : (m : ℝ) ≤ (p+2)^8 := by linarith [poly_ge hp (show 1 ≤ 8 by decide)]
  have hJ : (J:ℝ) ≤ exp ((p+2)^8) :=
    lieCoordinateHeight_le_exp m H 2 hp hm (Nat.floor_le (exp_pos p).le)
  have hD : (D:ℝ) ≤ exp ((p+2)^45) :=
    (rationalSolveHeight_le_budget _ _ (by positivity) h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 5))
  have hT : (T:ℝ) ≤ exp ((p+2)^99) :=
    (rationalLieStructureHeight_inverse_budget _ _ _ (by positivity) h₀ h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 11))
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  obtain ⟨F,hb⟩ := frame_exists hnil hna hc'
  have hJ₀ : 1 ≤ J := lieCoordinateHeight_pos _ _ _
  have hi := inverse_basis_entries_height e F.b hJ₀ hb
  have ht := basis_change_structure_height e F.b hJ₀ hb
    (fun i j k => (hc' i j k).mono (input_le_layer_cost m H 2))
  rw [Fintype.card_fin] at hi ht
  have ha : ∀ i, RationalHeightLE (F.array i) T :=
    fun i => ht (F.index i.1) (F.index i.2) F.central
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  have hA := array_budget hp hk hT
  have hd : (F.den : ℝ) ≤ exp ((p+2)^101) :=
    (Nat.cast_le.mpr (arrayDenominator_le F.array (fun i => (ha i).2))).trans hA
  refine ⟨F,⟨fun i j => logHeight_le (hb i j) hJ,fun i j => logHeight_le (hi i j) hD,
    fun i j => logHeight_le (hi i (F.index j)) hD,?_,hd,?_⟩⟩
  · intro i
    have hu : RationalHeightLE ((2 * F.den : ℕ) : ℚ) (2 * F.den) := by
      have hn (n : ℕ) (hn : 0 < n) : RationalHeightLE (n : ℚ) n := by
        simpa [RationalHeightLE] using (show 1 ≤ n from hn)
      exact hn _ (Nat.mul_pos (by decide) F.den_pos)
    push_cast at hu
    exact logHeight_le (hu.mul (hi i F.central)) (scalar_budget hp hd hD)
  · intro i j
    have hM : (((F.bracket.M i j).natAbs : ℕ) : ℝ) ≤ exp ((p+2)^101) :=
      (Nat.cast_le.mpr (clearedArray_natAbs_le F.array ha (i,j))).trans hA
    simpa using hM

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealGraph
/-! # Rational choices after extending scalars to the real numbers -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (L × L)}
  {χ : L →ₗ[ℚ] ℚ} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem LeftCenter.real_mem (h : LeftCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion (z,(0:L)) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem RightCenter.real_mem (h : RightCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion ((0:L),z) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem realForm_zero_of_zero (π : L × L →ₗ⁅ℚ⁆ L) (h : ∀ x ∈ K, χ (π x) = 0)
    (x : ℝ ⊗[ℚ] (L × L)) (hx : x ∈ realificationLieSubalgebra K) :
    realForm χ (realificationLieHom π x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] π x.val) = 0
    rw [realForm_tmul, h _ x.property, Rat.cast_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem Obstruction.real_zero (h : Obstruction K χ) :
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.fst ℚ L L) x) = 0) ∨
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.snd ℚ L L) x) = 0) := by
  rcases h.2.2 with hl | hr
  · exact Or.inl (realForm_zero_of_zero _ (fun x hx => hl _ _ hx))
  · exact Or.inr (realForm_zero_of_zero _ (fun x hx => hr _ _ hx))

theorem Graph.real_eq (h : Graph K φ) {x : ℝ ⊗[ℚ] (L × L)}
    (hx : x ∈ realificationLieSubalgebra K) :
    realificationLieHom (LieHom.fst ℚ L L) x =
      realificationLieHom φ.toLieHom (realificationLieHom (LieHom.snd ℚ L L) x) := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z) ((h x.val.1 x.val.2).mp x.property)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {s t : ℕ} {hnil : layer L s = ⊥} {hnil₂ : layer (L × L) t = ⊥}

open NilpotentLieBCHGroup

theorem Graph.group_eq (h : Graph K φ)
    {x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂)}
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L) x =
      realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
        (realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L) x) :=
  NilpotentLieBCHGroup.ext (h.real_eq (x := x.coord) hx)

/-- After comparison on the subgroup, all dependence on the original
    factors can be absorbed into a single left and right error. -/
theorem graph_factorization {G : Type*} [Group G] (ψ : G →* G) (u v : G) (h : G)
    (u' v' : G) :
    u * ψ h * v = (u * ψ u'⁻¹) * ψ (u' * h * v') * (ψ v'⁻¹ * v) := by
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem Graph.factor (h : Graph K φ)
    (u x v : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂))
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    let l := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L)
    let r := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L)
    let ψ := realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
    l (u*x*v) = (l u * ψ (r u)⁻¹) * ψ (r (u*x*v)) * (ψ (r v)⁻¹ * l v) := by
  intro l r ψ
  have he : l x = ψ (r x) := h.group_eq hx
  rw [map_mul l, map_mul l, he, map_mul r, map_mul r]
  exact graph_factorization ψ _ _ _ _ _

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Pull
/-! # Coordinates after an automorphism and horizontal obstructions -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem refl_bound (e : Basis (Fin m) ℚ L) (hp : 0 ≤ p) :
    ∀ i j, rationalLogHeight (e.repr ((LieEquiv.refl : L ≃ₗ⁅ℚ⁆ L) (e i)) j) ≤ (p+2)^8 := by
  intro i j
  have h : RationalHeightLE (e.repr (e i) j) 1 := by
    by_cases hij : i = j
    · subst j
      simp [RationalHeightLE]
    · simp [RationalHeightLE, hij]
  exact logHeight_le h (by simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p+2)^8 by positivity))

theorem log_sum_prod {x y : Fin k → ℚ} (hp : 0 ≤ p)
    (hk : (k:ℝ) ≤ p) {a : ℕ} (hx : ∀ i, rationalLogHeight (x i) ≤ (p+2)^a)
    (hy : ∀ i, rationalLogHeight (y i) ≤ (p+2)^a) :
    rationalLogHeight (∑ i, x i * y i) ≤ (p+2)^(a+3) := by
  have h := rationalHeightLE_sum (fun i => x i * y i) (fun i =>
    ((height_floor_exp _ _).mpr (hx i)).mul ((height_floor_exp _ _).mpr (hy i)))
  rw [Fintype.card_fin] at h
  have hc := Nat.floor_le (exp_pos ((p+2)^a)).le
  exact logHeight_le h (rational_sum_cost_le_exp k _ hp (a+1) 1 (cost_product hp hc hc)
    (by rw [pow_one]; linarith))

theorem log_apply (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) {a : ℕ}
    (f : L →ₗ[ℚ] ℚ) (hf : ∀ i, rationalLogHeight (f (e i)) ≤ (p+2)^a)
    {x : L} (hx : ∀ i, rationalLogHeight (e.repr x i) ≤ (p+2)^a) :
    rationalLogHeight (f x) ≤ (p+2)^(a+3) := by
  rw [← e.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact log_sum_prod hp hm hx hf

namespace Frame

variable (F : Frame L m) (c : Fin F.k → ℤ) (φ : L ≃ₗ⁅ℚ⁆ L)

def pullAlong : L →ₗ[ℚ] ℚ :=
  ∑ i, (c i : ℚ) • (((LinearMap.proj i).comp F.horizontal).comp φ.toLieHom.toLinearMap)

theorem pullAlong_apply (x : L) :
    F.pullAlong c φ x = ∑ i, (c i : ℚ) * F.horizontal (φ x) i := by
  simp [pullAlong, LinearMap.sum_apply]

theorem pullAlong_horizontal : Horizontal (F.pullAlong c φ) := by
  intro x y
  simp [F.pullAlong_apply, LieEquiv.map_lie, F.horizontal_bracket]

theorem pullAlong_ne (hc : c ≠ 0) : F.pullAlong c φ ≠ 0 := by
  intro hz
  apply hc
  funext i
  have he := DFunLike.congr_fun hz (φ.symm (F.lift (Pi.single i 1)))
  simpa [F.pullAlong_apply, F.horizontal_lift, Pi.single_apply] using he

theorem pullAlong_real (x : ℝ ⊗[ℚ] L) :
    realForm (F.pullAlong c φ) x =
      ∑ i, (c i : ℝ) * F.realHorizontal (realificationLieHom φ.toLieHom x) i := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [realForm_tmul, F.pullAlong_apply, realificationLieHom_tmul, F.realHorizontal_tmul]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [mul_left_comm])
  | add x y hx hy =>
    simp only [map_add, hx, hy, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The rows of the projection and its conjugate have the same
    uniform log-height. The optional index selects the scalar row. -/
def component (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  match i with
  | none => F.scalar
  | some i => (LinearMap.proj i).comp F.horizontal

def probe (i : Option (Fin F.k)) : L →ₗ[ℚ] ℚ :=
  (F.component i).comp φ.toLieHom.toLinearMap

theorem real_probe (i : Option (Fin F.k)) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ i) x = realForm (F.component i) (realificationLieHom φ.toLieHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t x => rw [realificationLieHom_tmul, realForm_tmul, realForm_tmul]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem real_probe_some (i : Fin F.k) (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ (some i)) x = F.realHorizontal (realificationLieHom φ.toLieHom x) i :=
  F.real_probe φ (some i) x

theorem real_probe_none (x : ℝ ⊗[ℚ] L) :
    realForm (F.probe φ none) x = F.realScalar (realificationLieHom φ.toLieHom x) :=
  F.real_probe φ none x

theorem probe_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    (i : Option (Fin F.k)) (j : Fin m) :
    rationalLogHeight (F.probe φ i (e j)) ≤ (p+2)^106 := by
  have h (u : Fin m) : rationalLogHeight (F.component i (e u)) ≤ (p+2)^103 := by
    cases i with
    | none => exact hF.scalar u
    | some a => exact (hF.horizontal u a).trans (pow_le_pow_right₀
        (by linarith) (by decide : 45 ≤ 103))
  exact log_apply hp hm _ h (x := φ (e j)) (fun k =>
    (hφ j k).trans (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 103)))

theorem pullAlong_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    {a : ℕ} (ha : 106 ≤ a) (hc : ∀ i, |(c i : ℝ)| ≤ exp ((p+2)^a))
    (j : Fin m) :
    rationalLogHeight (F.pullAlong c φ (e j)) ≤ (p+2)^(a+3) := by
  rw [F.pullAlong_apply]
  have hk : (F.k:ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  refine log_sum_prod hp hk (a := a) ?_ (fun i =>
    (F.probe_bound φ hp hm hF hφ (some i) j).trans (pow_le_pow_right₀ (by linarith) ha))
  intro i
  have hi : (c i).natAbs ≤ ⌊exp ((p+2)^a)⌋₊ :=
    Nat.le_floor (by simpa using hc i)
  have ho : 1 ≤ ⌊exp ((p+2)^a)⌋₊ := Nat.le_floor (by
    simpa using Real.one_le_exp_iff.mpr (show 0 ≤ (p+2)^a by positivity))
  apply (height_floor_exp _ _).mp
  simpa only [RationalHeightLE,Rat.num_intCast,Rat.den_intCast] using And.intro hi ho

end Frame

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Samples
/-! # Smooth and rational projections with a common denominator -/

noncomputable section

noncomputable section

open Module OAI.Erdos3 Real
open scoped TensorProduct Classical
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m k b D : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

theorem realForm_expand (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L) :
    realForm χ x = ∑ i, ((e.baseChange ℝ).repr x i) * (χ (e i) : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp [map_sum, Basis.baseChange_apply,realForm_tmul]

theorem realForm_scaled (χ : L →ₗ[ℚ] ℚ) (hχ : ∀ i, rationalLogHeight (χ (e i)) ≤ p)
    {x : ℝ ⊗[ℚ] L} {w K : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, |(e.baseChange ℝ).repr x i| * w ≤ K) :
    |realForm χ x| * w ≤ (m:ℝ) * (K * exp p) := by
  rw [realForm_expand e]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hw).trans
  rw [Finset.sum_mul]
  have hb (i) : |(χ (e i) : ℝ)| ≤ exp p :=
    ((height_floor_exp _ _).mpr (hχ i)).abs_real_le.trans (Nat.floor_le (exp_pos p).le)
  calc
    _ ≤ ∑ _ : Fin m, K * exp p := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx i) (hb i) (abs_nonneg _) ((mul_nonneg (abs_nonneg _) hw).trans (hx i))
    _ = _ := by simp

theorem realForm_grid (χ : L →ₗ[ℚ] ℚ)
    (hχ : ∀ i, ∃ z : ℤ, (z:ℚ) = D * χ (e i))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b) (hD : 0 < D)
    (hx : ∀ i, ∃ z : ℤ, (e.baseChange ℝ).repr x i = (z:ℝ)/b) :
    ∃ z : ℤ, realForm χ x = (z:ℝ)/(b*D : ℕ) := by
  choose u hu using hx
  choose v hv using hχ
  have hv' (i) : (v i:ℝ) = D * (χ (e i) : ℝ) := by exact_mod_cast hv i
  refine ⟨∑ i, u i * v i,?_⟩
  rw [realForm_expand e]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu,hv']
  field_simp

/-- Only the second endpoint is changed. -/
def transport (φ : L ≃ₗ⁅ℚ⁆ L) (i : Bool) : L ≃ₗ⁅ℚ⁆ L := if i then φ else .refl

theorem transport_bound {φ : L ≃ₗ⁅ℚ⁆ L} (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8)
    (i : Bool) :
    ∀ a b, rationalLogHeight (e.repr (transport φ i (e a)) b) ≤ (p+2)^8 := by
  cases i
  · exact refl_bound e hp
  · exact hφ

namespace Frame

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L)

/-- Clear the rows of the two projections once for the entire edge,
    independently of the number of coefficients of the right factor. -/
def allEntries (e : Basis (Fin m) ℚ L) (u : Bool × Option (Fin F.k) × Fin m) : ℚ :=
  F.probe (transport φ u.1) u.2.1 (e u.2.2)

def common (e : Basis (Fin m) ℚ L) := arrayDenominator (F.allEntries φ e)

theorem common_pos (e : Basis (Fin m) ℚ L) : 0 < F.common φ e :=
  arrayDenominator_pos _

theorem common_bound (hp : 0 ≤ p) (hm : (m:ℝ) ≤ p) (hF : F.Bounds e p)
    (hφ : ∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ (p+2)^8) :
    (F.common φ e:ℝ) ≤ exp ((p+2)^109) := by
  have hb := arrayDenominator_le (F.allEntries φ e) (H := ⌊exp ((p+2)^106)⌋₊)
    (fun i => ((height_floor_exp _ _).mpr
      (F.probe_bound _ hp hm hF (transport_bound hp hφ i.1) i.2.1 i.2.2)).2)
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_pow,Fintype.card_prod,Fintype.card_prod,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  apply (pow_le_pow_left₀ (by positivity) (Nat.floor_le (exp_pos _).le) _).trans
  rw [← exp_nat_mul,exp_le_exp,show 109 = 3+106 by decide,pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  have hk : (F.k:ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  rw [pow_succ, pow_two]
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    (by linarith) (by positivity) (by positivity)

theorem probe_grid (i : Bool) (j : Option (Fin F.k))
    {x : ℝ ⊗[ℚ] L} (hb : 0 < b)
    (hx : ∀ a, ∃ z : ℤ, (e.baseChange ℝ).repr x a = (z:ℝ)/b) :
    ∃ z : ℤ, realForm (F.probe (transport φ i) j) x = (z:ℝ)/(b*F.common φ e : ℕ) :=
  realForm_grid _ (fun a => ⟨_,clearedArray_cast (F.allEntries φ e) (i,j,a)⟩)
    hb (F.common_pos φ e) hx

end Frame

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Window
/-! # Bounds on a shifted cofactor window -/

noncomputable section

noncomputable section

open Real Finset
open Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {r Q H K : ℝ} {s d b m q u h : ℕ}

/-- The comparison center is less than one cofactor length from the
    origin used in the factorization. -/
theorem shifted_near (hQ : 0 < Q) (hq : Q ≤ q) (hb : u ≤ q*b) (hb' : q*b < u+h)
    {t : ℝ} (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) :
    |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' := hQ.trans_le hq
  have h₁ : (u:ℝ)/q ≤ b := (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast hb)
  have h₂ : (b:ℝ) ≤ (u:ℝ)/q + h/q := by
    rw [← add_div, le_div_iff₀ hq',mul_comm]
    exact_mod_cast hb'.le
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQ hq
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

theorem shifted_value_bound {v : ℕ → ℝ} (_hH : 0 < H) (hK : 0 ≤ K)
    (hv : ∀ n, |v n| * H^n ≤ K) {z : ℝ} (hz : |z| ≤ 2*H) :
    |coeffEval s v z| ≤ ((s:ℝ)+1) * (K * 2^s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s+1), K * 2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n)
        (abs_nonneg _)).trans ?_
      rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc]
      exact mul_le_mul (hv n) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity) hK
    _ = _ := by simp

def slowCost (d : ℕ) (r : ℝ) := (d:ℝ) * (exp r * exp ((r+2)^106))
def windowCost (s d : ℕ) (r : ℝ) :=
  ((s:ℝ)+1) * (slowCost d r * 2^s)

theorem slowCost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ slowCost d r := by
  unfold slowCost
  positivity

theorem windowCost_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ windowCost s d r := by
  unfold windowCost slowCost
  positivity

def cap (r : ℝ) (a : ℕ) := exp ((r+2)^a)

theorem cap_mono (hr : 0 ≤ r) {a c : ℕ} (hac : a ≤ c) : cap r a ≤ cap r c :=
  exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hac)

theorem cap_small (hr : 0 ≤ r) {a : ℕ} (ha : 1 ≤ a) : exp r ≤ cap r a :=
  exp_le_exp.mpr ((show r ≤ r+2 by linarith).trans (poly_ge hr ha))

theorem cap_two (hr : 0 ≤ r) (a : ℕ) : 2 ≤ cap r a :=
  (show (2:ℝ) ≤ (r+2)^a + 1 by
    linarith [one_le_pow₀ (show 1 ≤ r+2 by linarith) (n := a)]).trans (add_one_le_exp _)

theorem cap_mul (hr : 0 ≤ r) {a : ℕ} {x y : ℝ} (hy₀ : 0 ≤ y)
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x*y ≤ cap r (a+1) := by
  apply (mul_le_mul hx hy hy₀ (exp_pos _).le).trans
  unfold cap
  rw [← exp_add,exp_le_exp,pow_succ]
  have ht : 0 ≤ (r+2)^a := by positivity
  nlinarith [mul_nonneg ht hr]

theorem cap_add (hr : 0 ≤ r) {a : ℕ} {x y : ℝ}
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x+y ≤ cap r (a+1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (cap_mul hr (exp_pos _).le (cap_two hr a) le_rfl))

theorem window_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) :
    windowCost s d r ≤ cap r 110 := by
  have h := add_one_le_exp r
  have h₂ : (2:ℝ)^s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
      (by linarith [add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ exp 1) s).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr hs
  have hw : slowCost d r ≤ cap r 108 :=
    cap_mul hr (by positivity : 0 ≤ exp r * exp ((r+2)^106))
      ((show (d:ℝ) ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 107)))
      (cap_mul hr (exp_pos _).le (cap_small hr (by decide : 1 ≤ 106)) le_rfl)
  exact cap_mul hr (mul_nonneg (slowCost_nonneg _ _) (by positivity))
    ((show (s:ℝ)+1 ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 109)))
    (cap_mul hr (by positivity) hw (h₂.trans (cap_small hr (by decide : 1 ≤ 108))))

theorem final_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    2*windowCost s d r + (Fintype.card (Fin k):ℝ)^2 * exp ((r+2)^101) *
      (windowCost s d r)^2 ≤ exp ((r+2)^120) := by
  have hK := window_bound hr hs hd
  have hk' : (Fintype.card (Fin k):ℝ) ≤ cap r 110 := by
    rw [Fintype.card_fin]
    have h₁ := (Nat.cast_le.mpr hk).trans hd
    exact (show (k:ℝ) ≤ exp r by linarith [add_one_le_exp r]).trans
      (cap_small hr (by decide))
  rw [pow_two,pow_two]
  have hx := cap_mul hr (windowCost_nonneg _ _ _) (cap_two hr _) hK
  have h₁ := cap_mul hr (by positivity) hk' hk'
  have h₂ := cap_mul hr (windowCost_nonneg _ _ _) hK hK
  have h₃ := cap_mul hr (exp_pos _).le h₁ (cap_mono hr (by decide : 101 ≤ 111))
  have h₄ := cap_mul hr (mul_nonneg (windowCost_nonneg _ _ _) (windowCost_nonneg _ _ _)) h₃
    (h₂.trans (cap_mono hr (by decide : 111 ≤ 112)))
  exact (cap_add hr (hx.trans (cap_mono hr (by decide : 111 ≤ 113))) h₄).trans
    (cap_mono hr (by decide : 114 ≤ 120))

theorem denom_bound (hr : 0 ≤ r) {D : ℕ}
    (hm : (m:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp ((r+2)^109)) :
    (((m*D)^2 : ℕ):ℝ) ≤ exp ((r+2)^120) := by
  push_cast
  rw [pow_two]
  have ht := cap_mul hr (Nat.cast_nonneg D) (hm.trans
    (cap_small hr (by decide : 1 ≤ 109))) hD
  exact (cap_mul hr (by positivity) ht ht).trans (cap_mono hr (by decide : 111 ≤ 120))

end Chowla.Subdirect
end
end

-- Chowla.Forbidden.Forms
/-! # Counting possible horizontal forms and denominators -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
open scoped Classical
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def formBound (m H : ℕ) := ((2 * H + 1) * (H + 1)) ^ m

def candidates (e : Basis (Fin m) ℚ L) (H : ℕ) : Set (L →ₗ[ℚ] ℚ) :=
  {χ | χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H}

lemma count (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (candidates e H).Finite ∧ (candidates e H).ncard ≤ formBound m H := by
  let f : candidates e H → (Fin m → ↥(boundedRationalCandidates H)) :=
    fun χ i => ⟨χ.val (e i),mem_boundedRationalCandidates (χ.property.2.2 i)⟩
  have hf : Function.Injective f := by
    intro χ ψ he
    apply Subtype.ext
    apply e.ext
    intro i
    exact congrArg Subtype.val (congrFun he i)
  let : Finite (candidates e H) := Finite.of_injective f hf
  have hc := Nat.card_le_card_of_injective f hf
  refine ⟨Set.toFinite _,?_⟩
  have ht : (candidates e H).ncard ≤ (boundedRationalCandidates H).card ^ m := by
    simpa only [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hc
  exact ht.trans (Nat.pow_le_pow_left (boundedRationalCandidates_card H) m)

/-- Actual nonzero horizontal rational characters in the coefficient box. -/
def forms (e : Basis (Fin m) ℚ L) (H : ℕ) : Finset (L →ₗ[ℚ] ℚ) :=
  (count e H).1.toFinset

variable {e : Basis (Fin m) ℚ L} {H : ℕ} {χ : L →ₗ[ℚ] ℚ}

@[simp] theorem mem_forms :
    χ ∈ forms e H ↔ χ ≠ 0 ∧ Horizontal χ ∧ FormHeight e χ H := by
  rw [forms,Set.Finite.mem_toFinset]
  rfl

theorem card_forms (e : Basis (Fin m) ℚ L) (H : ℕ) :
    (forms e H).card ≤ formBound m H := by
  rw [forms,← Set.ncard_eq_toFinset_card _ (count e H).1]
  exact (count e H).2

theorem mem_forms_exp {p : ℝ} :
    χ ∈ forms e ⌊Real.exp p⌋₊ ↔ χ ≠ 0 ∧ Horizontal χ ∧
      ∀ j, rationalLogHeight (χ (e j)) ≤ p := by
  simp only [mem_forms,FormHeight,height_floor_exp]

/-- Explicit polynomial bound for the number of labels deleted at a vertex,
including all denominators between 1 and H. -/
def labelBound (m H : ℕ) := 2 * (formBound m H * H)

theorem formBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (formBound m H : ℝ) ≤ T^(3*m) := by
  have h0 : 0 ≤ T := by linarith
  rw [formBound,Nat.cast_pow,pow_mul]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3*T*(2*T) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hT (sq_nonneg T)]

theorem labelBound_le {T : ℝ} (hT : 6 ≤ T) (hH : (H:ℝ) ≤ T) :
    (labelBound m H : ℝ) ≤ T^(3*m+2) := by
  have h0 : 0 ≤ T := by linarith
  rw [labelBound,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
  calc
    _ ≤ T * (T^(3*m) * T) := mul_le_mul (by linarith)
      (mul_le_mul (formBound_le hT hH) hH (by positivity) (by positivity))
      (by positivity) h0
    _ = _ := by rw [pow_add]; ring

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Dichotomy
/-! # The horizontal dichotomy on a labelled graph -/

noncomputable section
noncomputable section
open Finset Module Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m d : ℕ}

/-- Either some test holds on many vertices or a small exceptional set
contains every occurrence. The number of tests is bounded by N. -/
private lemma split_tests {α : Type*} (A : Finset α) {N : ℕ} (hN : 0 < N) (hA : A.card ≤ N)
    (g : α → ι → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (∃ a ∈ A, ∃ V : Finset ι, Y < 16 * (N:ℝ) * V.card ∧ ∀ i ∈ V, g a i) ∨
    (∃ V : Finset ι, 16 * (V.card:ℝ) ≤ Y ∧ ∀ i ∉ V, ∀ a ∈ A, ¬g a i) := by
  let S (a : α) := univ.filter fun i => g a i
  by_cases hs : ∃ a ∈ A, Y < 16 * (N:ℝ) * (S a).card
  · obtain ⟨a,ha,hy⟩ := hs
    exact .inl ⟨a,ha,S a,hy,fun i hi => (mem_filter.mp hi).2⟩
  push Not at hs
  right
  refine ⟨A.biUnion S,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
    calc
      _ ≤ (N:ℝ) * (16 * (∑ a ∈ A, ((S a).card:ℝ))) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by norm_num)) (by positivity)
      _ = ∑ a ∈ A, 16 * (N:ℝ) * (S a).card := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ A, Y := sum_le_sum hs
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hY
  exact fun i hi a ha hg => hi (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ i,hg⟩⟩)

/-- Both orientations are available on the retained graph and both
labels avoid the exceptional set at each endpoint. -/
def Clear (E : Edges ι) (z : ι → ℕ) (e : Basis (Fin m) ℚ L)
    (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ) (d h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms e ⌊K⌋₊,
    ¬Approx d (F χ i) (z i) h K ∧
    ¬Cofactor d (F χ i) (z i) h K Q p ∧
    ¬Cofactor d (F χ i) (z i) h K Q q

/-- Either a common original obstruction occurs on many vertices, or
all cofactor obstructions disappear after a bounded loss of density. -/
theorem dichotomy (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (e : Basis (Fin m) ℚ L) (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < h)
    (hc : 32 * (labelBound m ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms e ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound m ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Approx d (F χ i) (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Clear E' z e F d h K Q) := by
  let H := ⌊K⌋₊
  have hN : 0 < formBound m H := by unfold formBound; positivity
  rcases split_tests (forms e H) hN (card_forms e H)
      (fun χ i => Approx d (F χ i) (z i) h K)
      (mul_nonneg hδ a.positions.ypos.le) with h | ⟨V,hv,hx⟩
  · exact .inl h
  right
  choose! B hsize hav using fun i hi =>
    cofactor_exclusion a.positions.primes a.positions.band a.positions.hQ hK hr
      (forms e H) (f := fun χ => F χ i) (hx i hi)
  have hsize' : ∀ i ∉ V, ((B i).card:ℝ) ≤ labelBound m H := by
    intro i hi
    exact Nat.cast_le.mpr ((hsize i hi).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right H (card_forms e H))))
  obtain ⟨E',hs,hg,he⟩ := prune_outside a hδ V B (by positivity) hv hc hsize'
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  obtain ⟨hi,_,hp,hq,_⟩ := he hm
  obtain ⟨hp',hq'⟩ := hg.positions.labels hm
  exact ⟨hx i hi χ hχ,hav i hi χ hχ p hp' hp,hav i hi χ hχ q hq' hq⟩

end Chowla.Forbidden
end
end

-- Chowla.Forbidden.Coordinates
/-! # A horizontal functional on slow and rational coefficient arrays -/

noncomputable section
noncomputable section
open Finset Module OAI.Erdos3 Real Chowla.Subdirect
open scoped TensorProduct
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ} {p r W B : ℝ}
  (e : Basis (Fin d) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L)

theorem repr_form :
    realForm χ x = ∑ j, (e.baseChange ℝ).repr x j * (χ (e j):ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.baseChange_apply,realForm_tmul,one_mul]

theorem denominator (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r) :
    (arrayDenominator (fun j => χ (e j)):ℝ) ≤ exp (d*r) := by
  rw [arrayDenominator,Nat.cast_prod,Real.exp_nat_mul]
  calc
    _ ≤ ∏ _j : Fin d, exp r := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
      ((rationalLogHeight_le_iff _ _).mp (hr j)).2
    _ = _ := by simp

theorem form_grid (hm : 0 < m)
    (hx : ∀ j, ∃ a : ℤ, (e.baseChange ℝ).repr x j = (a:ℝ) / m) :
    ∃ a : ℤ, ((m * arrayDenominator (fun j => χ (e j)) : ℕ) : ℝ) * realForm χ x = a := by
  choose z hz using hx
  let v (j : Fin d) := χ (e j)
  refine ⟨∑ j, z j * clearedArray v j,?_⟩
  rw [repr_form e,Nat.cast_mul,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (clearedArray v j : ℝ) = (arrayDenominator v : ℝ) * (v j:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (clearedArray_cast v j)
  rw [Int.cast_mul,he,hz]
  dsimp only [v]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem form_slow (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r)
    (hw : 0 ≤ W)
    (hx : ∀ j, |(e.baseChange ℝ).repr x j| * W ≤ exp p) :
    |realForm χ x| * W ≤ d * (exp p * exp r) := by
  rw [repr_form e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin d, exp p * exp r := by
      refine sum_le_sum fun j _ => ?_
      have hc : |(χ (e j):ℝ)| ≤ exp r := by
        let q := χ (e j)
        have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
        have hnum : |(q.num:ℝ)| ≤ exp r := by
          simpa using ((rationalLogHeight_le_iff _ _).mp (hr j)).1
        change |(q:ℝ)| ≤ exp r
        rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
        exact (div_le_self (abs_nonneg _) hden).trans hnum
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx j) hc (abs_nonneg _) (exp_nonneg _)
    _ = _ := by simp

def terms (s : ℕ) : ℕ := (s+1)*2^s

def loss (s : ℕ) (p : ℝ) : ℝ :=
  (p + p*(p+2)^30) + (terms s + p + p + (p+2)^30)

theorem loss_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → loss s p ≤ (p+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + Polynomial.C 2)^30
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((X + X*R) + (Polynomial.C (terms s) + X + X + R))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [loss,X,R,Polynomial.eval₂_pow] using h p hp

lemma loss_controls {p : ℝ} {d : ℕ} {M : ℝ} (s : ℕ) (hp : 0 ≤ p)
    (hd : (d:ℝ) ≤ p)
    (hm : M ≤ exp p * exp (d*(p+2)^30)) :
    M ≤ exp (loss s p) ∧
    M * (terms s * (d*(exp p * exp ((p+2)^30)))) ≤ exp (loss s p) := by
  have hr : 0 ≤ (p+2)^30 := by positivity
  have hM' : M ≤ exp (p+p*(p+2)^30) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd hr)) (exp_nonneg _))
  have ht : (terms s:ℝ) ≤ exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hd' : (d:ℝ) ≤ exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  constructor
  · exact hM'.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  rw [loss,exp_add]
  refine mul_le_mul hM' ?_ (by positivity) (exp_nonneg _)
  calc
    _ ≤ exp (terms s) * (exp p * (exp p * exp ((p+2)^30))) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity) (exp_nonneg _)
    _ = _ := by simp only [exp_add,mul_assoc]

lemma doubled {Q t : ℝ} {q b u h : ℕ} (hQ : 0 < Q) (hq : Q ≤ (q:ℝ))
    (hb : u ≤ q*b) (hu : q*b < u+h)
    (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) : |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' : 0 < (q:ℝ) := hQ.trans_le hq
  have hb' : (u:ℝ) ≤ (q:ℝ)*b := by exact_mod_cast hb
  have hu' : (q:ℝ)*b < (u:ℝ)+h := by exact_mod_cast hu
  have hs : |(u:ℝ)/q - b| ≤ (h:ℝ)/Q := by
    rw [show (u:ℝ)/q - b = ((u:ℝ)-(q:ℝ)*b)/q by field_simp,
      abs_div,abs_of_pos hq',abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (div_le_div_of_nonneg_right (by linarith : -((u:ℝ)-(q:ℝ)*b) ≤ h) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hq)
  rw [two_mul]
  exact (abs_sub_le t ((u:ℝ)/q) b).trans (add_le_add ht hs)

end Chowla.Forbidden
end
end
