import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.CutSmallTransferenceBase

/-!
# Auxiliary Convolution Algebra and Gauge Dual Norm for the 3-Variable Dense Model Theorem

Pure Mathlib module (zero `Main`, zero `P792`) establishing:
- normalized expectation `dmExpG`, inner product `dmInnerG`, and Riesz representation,
- generalized convolutions of order 3 (`dmGenConv3`, `dmBasicConv3`) and closure of `dmSymPhi3`
  under pointwise multiplication,
- cut norm `dmCutNorm3`, gauge dual norm `dmDualNorm3`, submultiplicativity, polynomial
  composition bound, and Hahn-Banach bipolar inequality.
-/

namespace MrtTt2018

open scoped BigOperators Pointwise Polynomial
open Finset Real

noncomputable section

variable {N : ℕ} [NeZero N]

def dmExpG (f : ZMod N → ℝ) : ℝ := (∑ x : ZMod N, f x) / (N : ℝ)
def dmInnerG (f g : ZMod N → ℝ) : ℝ := (∑ x : ZMod N, f x * g x) / (N : ℝ)

lemma dmInnerG_comm (f g : ZMod N → ℝ) : dmInnerG f g = dmInnerG g f := by
  simp only [dmInnerG, mul_comm]

lemma dmInnerG_add_left (f₁ f₂ g : ZMod N → ℝ) :
    dmInnerG (f₁ + f₂) g = dmInnerG f₁ g + dmInnerG f₂ g := by
  simp only [dmInnerG, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

lemma dmInnerG_sub_left (f₁ f₂ g : ZMod N → ℝ) :
    dmInnerG (f₁ - f₂) g = dmInnerG f₁ g - dmInnerG f₂ g := by
  simp only [dmInnerG, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div]

lemma dmInnerG_add_right (f g₁ g₂ : ZMod N → ℝ) :
    dmInnerG f (g₁ + g₂) = dmInnerG f g₁ + dmInnerG f g₂ := by
  rw [dmInnerG_comm, dmInnerG_add_left, dmInnerG_comm, dmInnerG_comm f g₂]

lemma dmInnerG_smul_left (c : ℝ) (f g : ZMod N → ℝ) :
    dmInnerG (c • f) g = c * dmInnerG f g := by
  simp only [dmInnerG, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

lemma dmInnerG_smul_right (c : ℝ) (f g : ZMod N → ℝ) :
    dmInnerG f (c • g) = c * dmInnerG f g := by
  rw [dmInnerG_comm, dmInnerG_smul_left, dmInnerG_comm]

lemma dmInnerG_neg_left (f g : ZMod N → ℝ) : dmInnerG (-f) g = -dmInnerG f g := by
  have h : -f = (-1 : ℝ) • f := by ext x; simp
  rw [h, dmInnerG_smul_left]; ring

lemma dmInnerG_neg_right (f g : ZMod N → ℝ) : dmInnerG f (-g) = -dmInnerG f g := by
  rw [dmInnerG_comm, dmInnerG_neg_left, dmInnerG_comm]

lemma dmInnerG_one_right (f : ZMod N → ℝ) : dmInnerG f (fun _ => 1) = dmExpG f := by
  simp [dmInnerG, dmExpG]

lemma dmInnerG_one_left (g : ZMod N → ℝ) : dmInnerG (fun _ => 1) g = dmExpG g := by
  simp [dmInnerG, dmExpG]

lemma dmInnerG_sum_right {ι : Type*} (s : Finset ι) (f : ZMod N → ℝ) (g : ι → ZMod N → ℝ) :
    dmInnerG f (∑ i ∈ s, g i) = ∑ i ∈ s, dmInnerG f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dmInnerG]
  | insert a s ha ih => rw [Finset.sum_insert ha, dmInnerG_add_right, ih, Finset.sum_insert ha]

lemma dmInnerG_le_right {f g₁ g₂ : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g₁ x ≤ g₂ x) :
    dmInnerG f g₁ ≤ dmInnerG f g₂ :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hg x) (hf x))
    (Nat.cast_nonneg N)

lemma dmInnerG_le_left {f₁ f₂ g : ZMod N → ℝ} (hf : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) :
    dmInnerG f₁ g ≤ dmInnerG f₂ g := by
  rw [dmInnerG_comm, dmInnerG_comm f₂]; exact dmInnerG_le_right hg hf

lemma dmExpG_const (c : ℝ) : dmExpG (N := N) (fun _ => c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [dmExpG, ZMod.card N, hN]

lemma dmExpG_add (f g : ZMod N → ℝ) : dmExpG (f + g) = dmExpG f + dmExpG g := by
  simp only [dmExpG, Pi.add_apply, Finset.sum_add_distrib, add_div]

lemma dmExpG_le {f g : ZMod N → ℝ} (h : ∀ x, f x ≤ g x) : dmExpG f ≤ dmExpG g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg N)

lemma dmInnerG_continuous_left (g : ZMod N → ℝ) :
    Continuous (fun f : ZMod N → ℝ => dmInnerG f g) := by
  unfold dmInnerG
  refine Continuous.div_const ?_ _
  have hsum : ∀ s : Finset (ZMod N), Continuous (fun f : ZMod N → ℝ => ∑ x ∈ s, f x * g x) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).mul continuous_const).add ih
  exact hsum Finset.univ

lemma dmStrongDual_eq_innerG (L : StrongDual ℝ (ZMod N → ℝ)) :
    ∃ ψ : ZMod N → ℝ, ∀ f : ZMod N → ℝ, L f = dmInnerG f ψ := by
  refine ⟨fun x => (N : ℝ) * L (Pi.single x (1 : ℝ)), fun f => ?_⟩
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hf : f = ∑ x : ZMod N, f x • Pi.single x (1 : ℝ) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, dmInnerG]
  rw [show ∑ x : ZMod N, f x * ((N : ℝ) * L (Pi.single x 1)) =
      (N : ℝ) * ∑ x : ZMod N, f x * L (Pi.single x 1) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring,
    mul_div_cancel_left₀ _ hN]

/-! ## Generalized Convolutions of Order 3 -/

def dmSumFiber3 (N : ℕ) [NeZero N] (x : ZMod N) : Finset (Fin 3 → ZMod N) :=
  Finset.univ.filter fun y => ∑ i : Fin 3, y i = x

lemma card_dmSumFiber3 (x : ZMod N) : (dmSumFiber3 N x).card = N ^ 2 := by
  let g : (ZMod N × ZMod N) → (Fin 3 → ZMod N) := fun p => ![x - p.1 - p.2, p.1, p.2]
  have hg : Function.Injective g := fun a b h => by
    have h1 : a.1 = b.1 := by simpa [g] using congrFun h 1
    have h2 : a.2 = b.2 := by simpa [g] using congrFun h 2
    exact Prod.ext h1 h2
  have hEq : dmSumFiber3 N x = Finset.univ.image g := by
    ext y; simp only [dmSumFiber3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy; refine ⟨(y 1, y 2), ?_⟩
      funext i; fin_cases i
      · rw [Fin.sum_univ_three] at hy; change x - y 1 - y 2 = y 0; linear_combination -hy
      · simp [g]
      · simp [g]
    · rintro ⟨⟨a, b⟩, rfl⟩; rw [Fin.sum_univ_three]; simp [g]; ring
  rw [hEq, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

def dmIndFn3 (S : Finset (Fin 3 → ZMod N)) : (Fin 3 → ZMod N) → ℝ :=
  fun y => if y ∈ S then 1 else 0

def dmGenConv3 (N : ℕ) [NeZero N] (u : Fin 3 → (Fin 3 → ZMod N) → ℝ) : ZMod N → ℝ :=
  fun x => (∑ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, u i (Function.update y i 0)) / (N : ℝ) ^ 2

def dmBasicConv3 (N : ℕ) [NeZero N] (A : Fin 3 → Finset (Fin 3 → ZMod N)) : ZMod N → ℝ :=
  dmGenConv3 N (fun i => dmIndFn3 (A i))

lemma dmInnerG_genConv3 (f : ZMod N → ℝ) (u : Fin 3 → (Fin 3 → ZMod N) → ℝ) :
    dmInnerG f (dmGenConv3 N u) =
      (∑ y : Fin 3 → ZMod N, f (∑ i : Fin 3, y i) * ∏ i : Fin 3, u i (Function.update y i 0)) /
        (N : ℝ) ^ 3 := by
  unfold dmInnerG dmGenConv3
  have hsum :
      ∑ x : ZMod N, f x * ((∑ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, u i (Function.update y i 0)) / (N : ℝ) ^ 2) =
      (∑ x : ZMod N, ∑ y ∈ dmSumFiber3 N x, f x * ∏ i : Fin 3, u i (Function.update y i 0)) / (N : ℝ) ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by rw [← mul_div_assoc, Finset.mul_sum]
  rw [hsum, div_div, show (N : ℝ) ^ 2 * (N : ℝ) = (N : ℝ) ^ 3 by ring]
  congr 1
  have hfib :
      ∑ x : ZMod N, ∑ y ∈ dmSumFiber3 N x, f x * ∏ i : Fin 3, u i (Function.update y i 0) =
      ∑ x : ZMod N, ∑ y ∈ dmSumFiber3 N x, f (∑ i : Fin 3, y i) * ∏ i : Fin 3, u i (Function.update y i 0) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [hfib]; unfold dmSumFiber3
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

lemma dmBasicConv3_univ : dmBasicConv3 N (fun _ => Finset.univ) = fun _ => 1 := by
  ext x
  have hN2 : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp only [dmBasicConv3, dmGenConv3, dmIndFn3, Finset.mem_univ, ↓reduceIte, Finset.prod_const_one,
    Finset.sum_const, nsmul_eq_mul, mul_one, card_dmSumFiber3, Nat.cast_pow]
  exact div_self hN2

lemma dmBasicConv3_bounds (A : Fin 3 → Finset (Fin 3 → ZMod N)) (x : ZMod N) :
    0 ≤ dmBasicConv3 N A x ∧ dmBasicConv3 N A x ≤ 1 := by
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  have hnn : ∀ y ∈ dmSumFiber3 N x, 0 ≤ ∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0) :=
    fun _ _ => Finset.prod_nonneg fun _ _ => by unfold dmIndFn3; split_ifs <;> norm_num
  have hle : ∀ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0) ≤ 1 :=
    fun _ _ => (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ))
      (fun _ _ => by unfold dmIndFn3; split_ifs <;> norm_num)
      (fun _ _ => by unfold dmIndFn3; split_ifs <;> norm_num)).trans_eq Finset.prod_const_one
  refine ⟨div_nonneg (Finset.sum_nonneg hnn) hN2.le, (div_le_one hN2).mpr ?_⟩
  calc ∑ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0)
      ≤ ∑ _y ∈ dmSumFiber3 N x, (1 : ℝ) := Finset.sum_le_sum hle
    _ = (N : ℝ) ^ 2 := by rw [Finset.sum_const, card_dmSumFiber3, nsmul_eq_mul, mul_one, Nat.cast_pow]

def dmBasicFinset3 (N : ℕ) [NeZero N] : Finset (ZMod N → ℝ) :=
  Finset.univ.image (dmBasicConv3 N)

def dmSymBasicFinset3 (N : ℕ) [NeZero N] : Finset (ZMod N → ℝ) :=
  dmBasicFinset3 N ∪ (dmBasicFinset3 N).image (fun v => -v)

def dmPhi3 (N : ℕ) [NeZero N] : Set (ZMod N → ℝ) :=
  convexHull ℝ (dmBasicFinset3 N : Set (ZMod N → ℝ))

def dmSymPhi3 (N : ℕ) [NeZero N] : Set (ZMod N → ℝ) :=
  convexHull ℝ (dmSymBasicFinset3 N : Set (ZMod N → ℝ))

lemma isCompact_dmSymPhi3 : IsCompact (dmSymPhi3 N) :=
  (dmSymBasicFinset3 N).finite_toSet.isCompact_convexHull (𝕜 := ℝ)

lemma convex_dmSymPhi3 : Convex ℝ (dmSymPhi3 N) := convex_convexHull ℝ _

lemma dmPhi3_subset_symPhi3 : dmPhi3 N ⊆ dmSymPhi3 N :=
  convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left)

lemma neg_mem_dmSymBasic {v : ZMod N → ℝ} (hv : v ∈ (dmSymBasicFinset3 N : Set (ZMod N → ℝ))) :
    -v ∈ (dmSymBasicFinset3 N : Set (ZMod N → ℝ)) := by
  simp only [Finset.mem_coe, dmSymBasicFinset3, Finset.mem_union, Finset.mem_image] at hv ⊢
  rcases hv with h | ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, h, rfl⟩
  · rw [neg_neg]; exact Or.inl hw

lemma neg_mem_dmSymPhi3 {θ : ZMod N → ℝ} (hθ : θ ∈ dmSymPhi3 N) : -θ ∈ dmSymPhi3 N := by
  classical
  rw [dmSymPhi3, mem_convexHull_iff_exists_fintype] at hθ
  rcases hθ with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  rw [← Finset.sum_neg_distrib]
  refine mem_convexHull_of_exists_fintype w (fun i => -z i) hw0 hw1
    (fun i => neg_mem_dmSymBasic (hz i)) ?_
  refine Finset.sum_congr rfl fun i _ => by simp

lemma one_mem_dmSymPhi3 : (fun _ : ZMod N => (1 : ℝ)) ∈ dmSymPhi3 N :=
  dmPhi3_subset_symPhi3 (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨fun _ => Finset.univ, Finset.mem_univ _, dmBasicConv3_univ⟩)))

lemma zero_mem_dmSymPhi3 : (0 : ZMod N → ℝ) ∈ dmSymPhi3 N := by
  have h := convex_dmSymPhi3 (N := N) one_mem_dmSymPhi3 (neg_mem_dmSymPhi3 one_mem_dmSymPhi3)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hz : (1 / 2 : ℝ) • (fun _ : ZMod N => (1 : ℝ)) +
      (1 / 2 : ℝ) • -(fun _ : ZMod N => (1 : ℝ)) = 0 := by ext x; simp
  rwa [hz] at h

lemma abs_le_one_of_mem_dmSymPhi3 {θ : ZMod N → ℝ} (hθ : θ ∈ dmSymPhi3 N) (x : ZMod N) :
    |θ x| ≤ 1 := by
  classical
  rw [dmSymPhi3, mem_convexHull_iff_exists_fintype] at hθ
  rcases hθ with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  rw [Finset.sum_apply]
  calc |∑ i : ι, (w i • z i) x| ≤ ∑ i : ι, |(w i • z i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, w i := Finset.sum_le_sum fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hw0 i)]
        have hzi : |z i x| ≤ 1 := by
          have h := hz i
          simp only [Finset.mem_coe, dmSymBasicFinset3, dmBasicFinset3, Finset.mem_union,
            Finset.mem_image, Finset.mem_univ, true_and] at h
          rcases h with ⟨A, hA⟩ | ⟨v, ⟨A, hA⟩, hv⟩
          · rw [← hA, abs_of_nonneg (dmBasicConv3_bounds A x).1]; exact (dmBasicConv3_bounds A x).2
          · rw [← hv, ← hA, Pi.neg_apply, abs_neg, abs_of_nonneg (dmBasicConv3_bounds A x).1]
            exact (dmBasicConv3_bounds A x).2
        exact (mul_le_mul_of_nonneg_left hzi (hw0 i)).trans_eq (mul_one _)
    _ = 1 := hw1

/-- Product of two basic convolutions lies in `dmPhi3`. -/
lemma dmBasicConv3_mul_mem_Phi3 (A B : Fin 3 → Finset (Fin 3 → ZMod N)) :
    dmBasicConv3 N A * dmBasicConv3 N B ∈ dmPhi3 N := by
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  let C : (Fin 3 → ZMod N) → Fin 3 → Finset (Fin 3 → ZMod N) := fun z i =>
    Finset.univ.filter fun w => w ∈ A i ∧ (Function.update (w + z) i 0) ∈ B i
  have hprod : dmBasicConv3 N A * dmBasicConv3 N B =
      ∑ z ∈ dmSumFiber3 N 0, (((N : ℝ) ^ 2)⁻¹) • dmBasicConv3 N (C z) := by
    ext x
    simp only [Pi.mul_apply, dmBasicConv3, dmGenConv3, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_div_comm]
    have hinv : ∀ z ∈ dmSumFiber3 N 0,
        ((N : ℝ) ^ 2)⁻¹ * ((∑ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, dmIndFn3 (C z i) (Function.update y i 0)) / (N : ℝ) ^ 2) =
        (∑ y ∈ dmSumFiber3 N x, ∏ i : Fin 3, dmIndFn3 (C z i) (Function.update y i 0)) / ((N : ℝ) ^ 2 * (N : ℝ) ^ 2) :=
      fun _ _ => by rw [inv_mul_eq_div, div_div]
    rw [Finset.sum_congr rfl hinv, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_mul]
    calc ∑ y ∈ dmSumFiber3 N x, (∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0)) *
            ∑ y' ∈ dmSumFiber3 N x, ∏ i : Fin 3, dmIndFn3 (B i) (Function.update y' i 0)
        = ∑ y ∈ dmSumFiber3 N x, ∑ y' ∈ dmSumFiber3 N x,
            (∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0)) *
            (∏ i : Fin 3, dmIndFn3 (B i) (Function.update y' i 0)) :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
      _ = ∑ y ∈ dmSumFiber3 N x, ∑ z ∈ dmSumFiber3 N 0,
            ∏ i : Fin 3, dmIndFn3 (C z i) (Function.update y i 0) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyx : ∑ i : Fin 3, y i = x := (Finset.mem_filter.mp hy).2
          refine Finset.sum_nbij (fun y' => y' - y)
            (fun y' hy' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Pi.sub_apply, Finset.sum_sub_distrib, (Finset.mem_filter.mp hy').2, hyx, sub_self]⟩)
            (fun _ _ _ _ h => sub_left_inj.mp h)
            (fun z hz => ⟨y + z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Pi.add_apply, Finset.sum_add_distrib, hyx, (Finset.mem_filter.mp hz).2, add_zero]⟩,
              by simp⟩)
            (fun y' _ => ?_)
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hupd : Function.update (Function.update y i 0 + (y' - y)) i 0 = Function.update y' i 0 := by
            ext j; by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          dsimp only [dmIndFn3, C]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hupd]
          by_cases h1 : Function.update y i 0 ∈ A i <;> by_cases h2 : Function.update y' i 0 ∈ B i <;>
            simp [h1, h2]
      _ = _ := Finset.sum_comm
  rw [hprod]
  let S := dmSumFiber3 N (0 : ZMod N)
  have hcard : (S.card : ℝ) = (N : ℝ) ^ 2 := by rw [card_dmSumFiber3, Nat.cast_pow]
  rw [← Finset.sum_coe_sort S]
  exact mem_convexHull_of_exists_fintype (fun _ : S => ((N : ℝ) ^ 2)⁻¹)
    (fun z : S => dmBasicConv3 N (C z.1)) (fun _ => inv_nonneg.mpr hN2pos.le)
    (by simp [hcard, mul_inv_cancel₀ hN2pos.ne'])
    (fun z => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C z.1, Finset.mem_univ _, rfl⟩)) rfl

lemma dmSymPhi3_mul_mem {f g : ZMod N → ℝ} (hf : f ∈ dmSymPhi3 N) (hg : g ∈ dmSymPhi3 N) :
    f * g ∈ dmSymPhi3 N := by
  classical
  rw [dmSymPhi3, mem_convexHull_iff_exists_fintype] at hf hg
  rcases hf with ⟨ι₁, _, w₁, z₁, hw₁0, hw₁1, hz₁, rfl⟩
  rcases hg with ⟨ι₂, _, w₂, z₂, hw₂0, hw₂1, hz₂, rfl⟩
  have hprod : (∑ i : ι₁, w₁ i • z₁ i) * (∑ j : ι₂, w₂ j • z₂ j) =
      ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • (z₁ p.1 * z₂ p.2) := by
    ext x; simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hprod]
  have hsum1 : ∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hw₂1, mul_one, hw₁1]
  have hmem : ∀ p : ι₁ × ι₂, z₁ p.1 * z₂ p.2 ∈ dmSymPhi3 N := fun p => by
    have h1 := hz₁ p.1; have h2 := hz₂ p.2
    simp only [Finset.mem_coe, dmSymBasicFinset3, dmBasicFinset3, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨A, hA⟩ | ⟨_, ⟨A, hA⟩, hv1⟩ <;> rcases h2 with ⟨B, hB⟩ | ⟨_, ⟨B, hB⟩, hv2⟩
    · rw [← hA, ← hB]; exact dmPhi3_subset_symPhi3 (dmBasicConv3_mul_mem_Phi3 A B)
    · rw [← hA, ← hv2, ← hB, mul_neg]
      exact neg_mem_dmSymPhi3 (dmPhi3_subset_symPhi3 (dmBasicConv3_mul_mem_Phi3 A B))
    · rw [← hv1, ← hA, ← hB, neg_mul]
      exact neg_mem_dmSymPhi3 (dmPhi3_subset_symPhi3 (dmBasicConv3_mul_mem_Phi3 A B))
    · rw [← hv1, ← hA, ← hv2, ← hB, neg_mul_neg]
      exact dmPhi3_subset_symPhi3 (dmBasicConv3_mul_mem_Phi3 A B)
  have hcm := convex_dmSymPhi3.centerMass_mem (t := Finset.univ)
    (fun p _ => mul_nonneg (hw₁0 p.1) (hw₂0 p.2)) (by rw [hsum1]; norm_num) (fun p _ => hmem p)
  rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum1] at hcm

/-! ## Cut Norm and Gauge Dual Norm -/

def dmCutNorm3 (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin 3 → Finset (Fin 3 → ZMod N))).sup'
    ⟨fun _ => ∅, Finset.mem_univ _⟩ (fun A => |dmInnerG f (dmBasicConv3 N A)|)

lemma dmCutNorm3_le_iff {f : ZMod N → ℝ} {C : ℝ} :
    dmCutNorm3 N f ≤ C ↔ ∀ A, |dmInnerG f (dmBasicConv3 N A)| ≤ C :=
  ⟨fun h A => (Finset.le_sup' (f := fun A => |dmInnerG f (dmBasicConv3 N A)|) (Finset.mem_univ A)).trans h,
   fun h => Finset.sup'_le _ _ fun A _ => h A⟩

lemma dmCutNorm3_nonneg (f : ZMod N → ℝ) : 0 ≤ dmCutNorm3 N f :=
  (abs_nonneg _).trans (Finset.le_sup' (f := fun A => |dmInnerG f (dmBasicConv3 N A)|) (Finset.mem_univ (fun _ => ∅)))

lemma dmCutNorm3_zero : dmCutNorm3 N (0 : ZMod N → ℝ) = 0 :=
  le_antisymm (dmCutNorm3_le_iff.mpr fun A => by simp [dmInnerG]) (dmCutNorm3_nonneg 0)

lemma dmCutNorm3_add_le (f g : ZMod N → ℝ) :
    dmCutNorm3 N (f + g) ≤ dmCutNorm3 N f + dmCutNorm3 N g :=
  dmCutNorm3_le_iff.mpr fun A => by
    rw [dmInnerG_add_left]
    exact (abs_add_le _ _).trans (add_le_add (dmCutNorm3_le_iff.mp le_rfl A) (dmCutNorm3_le_iff.mp le_rfl A))

lemma dmCutNorm3_smul (c : ℝ) (f : ZMod N → ℝ) :
    dmCutNorm3 N (c • f) = |c| * dmCutNorm3 N f := by
  apply le_antisymm
  · exact dmCutNorm3_le_iff.mpr fun A => by
      rw [dmInnerG_smul_left, abs_mul]
      exact mul_le_mul_of_nonneg_left (dmCutNorm3_le_iff.mp le_rfl A) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, dmCutNorm3_nonneg]
    · have hp : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hp, dmCutNorm3_le_iff]
      intro A; rw [le_div_iff₀' hp, ← abs_mul, ← dmInnerG_smul_left]
      exact dmCutNorm3_le_iff.mp le_rfl A

lemma abs_dmInnerG_le_cutNorm3 {f θ : ZMod N → ℝ} (hθ : θ ∈ dmSymPhi3 N) :
    |dmInnerG f θ| ≤ dmCutNorm3 N f := by
  classical
  rw [dmSymPhi3, mem_convexHull_iff_exists_fintype] at hθ
  rcases hθ with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
  rw [dmInnerG_sum_right]
  calc |∑ i : ι, dmInnerG f (w i • z i)| ≤ ∑ i : ι, |dmInnerG f (w i • z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, w i * dmCutNorm3 N f := Finset.sum_le_sum fun i _ => by
        rw [dmInnerG_smul_right, abs_mul, abs_of_nonneg (hw0 i)]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 i)
        have h := hz i
        simp only [Finset.mem_coe, dmSymBasicFinset3, dmBasicFinset3, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at h
        rcases h with ⟨A, hA⟩ | ⟨_, ⟨A, hA⟩, hv⟩
        · rw [← hA]; exact dmCutNorm3_le_iff.mp le_rfl A
        · rw [← hv, ← hA, dmInnerG_neg_right, abs_neg]; exact dmCutNorm3_le_iff.mp le_rfl A
    _ = dmCutNorm3 N f := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma single_mem_dmBasicFinset3 (a : ZMod N) :
    (((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ)) ∈ dmBasicFinset3 N := by
  let A : Fin 3 → Finset (Fin 3 → ZMod N) := fun i =>
    match i with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {![a, 0, 0]} | ⟨2, _⟩ => Finset.univ
  refine Finset.mem_image.mpr ⟨A, Finset.mem_univ _, ?_⟩
  ext x
  simp only [dmBasicConv3, dmGenConv3, Pi.smul_apply, smul_eq_mul, Pi.single_apply, div_eq_inv_mul]
  congr 1
  have hterm : ∀ y : Fin 3 → ZMod N,
      (∏ i : Fin 3, dmIndFn3 (A i) (Function.update y i 0)) = if y = ![a, 0, 0] then (1 : ℝ) else 0 := by
    intro y; rw [Fin.prod_univ_three]
    dsimp only [A, dmIndFn3]
    simp only [Finset.mem_singleton, Finset.mem_univ, ↓reduceIte, mul_one]
    by_cases hy : y = ![a, 0, 0]
    · subst hy
      have h0 : Function.update ![a, 0, 0] 0 0 = 0 := by funext i; fin_cases i <;> rfl
      have h1 : Function.update ![a, 0, 0] 1 0 = ![a, 0, 0] := by funext i; fin_cases i <;> rfl
      simp [h0, h1]
    · simp only [hy, ↓reduceIte]
      by_cases h0 : Function.update y 0 0 = 0
      · have h1 : Function.update y 1 0 ≠ ![a, 0, 0] := fun h => hy <| by
          funext i; fin_cases i
          · simpa using congrFun h 0
          · simpa using congrFun h0 1
          · simpa using congrFun h0 2
        simp [h0, h1]
      · simp [h0]
  simp_rw [hterm, Finset.sum_ite_eq']
  have hsum : ∑ i : Fin 3, (![a, 0, 0] : Fin 3 → ZMod N) i = a := by rw [Fin.sum_univ_three]; simp
  by_cases hxa : x = a
  · subst hxa; simp [dmSumFiber3, hsum]
  · simp [dmSumFiber3, hsum, hxa, Ne.symm hxa]

private lemma exists_mem_smul_dmSymPhi3 (ψ : ZMod N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ψ ∈ M • dmSymPhi3 N := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 2
  let M : ℝ := (N : ℝ) ^ 2 * ∑ a : ZMod N, |ψ a|
  refine ⟨M, mul_nonneg hN2pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  by_cases hM0 : M = 0
  · have hψ0 : ψ = 0 := by
      ext a
      have hsum0 : ∑ b : ZMod N, |ψ b| = 0 := (mul_eq_zero.mp hM0).resolve_left hN2pos.ne'
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp hsum0 a (Finset.mem_univ a))
    rw [hψ0, hM0]; exact ⟨0, zero_mem_dmSymPhi3, by simp⟩
  · have hMpos : 0 < M := lt_of_le_of_ne (mul_nonneg hN2pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (Ne.symm hM0)
    let w : ZMod N → ℝ := fun a => ((N : ℝ) ^ 2 * |ψ a|) / M
    let z : ZMod N → (ZMod N → ℝ) := fun a =>
      if 0 ≤ ψ a then ((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ) else -(((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ))
    have hθ : (∑ a : ZMod N, w a • z a) ∈ dmSymPhi3 N :=
      mem_convexHull_of_exists_fintype w z
        (fun a => div_nonneg (mul_nonneg hN2pos.le (abs_nonneg _)) hMpos.le)
        (by simp only [w, ← Finset.sum_div, ← Finset.mul_sum]; exact div_self hMpos.ne')
        (fun a => by
          have hm : (((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ)) ∈ (dmSymBasicFinset3 N : Set (ZMod N → ℝ)) :=
            Finset.mem_coe.mpr (Finset.subset_union_left (single_mem_dmBasicFinset3 a))
          dsimp only [z]; split_ifs; exact hm; exact neg_mem_dmSymBasic hm) rfl
    refine ⟨∑ a : ZMod N, w a • z a, hθ, ?_⟩
    ext x; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w, z]; rw [Finset.mul_sum]
    have hpt : ∀ a : ZMod N,
        M * ((N : ℝ) ^ 2 * |ψ a| / M *
          (if 0 ≤ ψ a then ((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ) else -(((N : ℝ) ^ 2)⁻¹ • Pi.single a (1 : ℝ))) x) =
        if x = a then ψ a else 0 := fun a => by
      by_cases hs : 0 ≤ ψ a <;> by_cases hxa : x = a
      · subst hxa; simp only [hs, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
          abs_of_nonneg hs]; field_simp [hMpos.ne', hNne]
      · simp [hs, hxa]
      · subst hxa; simp only [hs, ↓reduceIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, mul_one, abs_of_neg (lt_of_not_ge hs)]; field_simp [hMpos.ne', hNne]
      · simp [hs, hxa]
    simp_rw [hpt]; simp

def dmDualNorm3 (N : ℕ) [NeZero N] (ψ : ZMod N → ℝ) : ℝ :=
  sInf { M : ℝ | 0 ≤ M ∧ ψ ∈ M • dmSymPhi3 N }

lemma dmDualNorm3_mem (ψ : ZMod N → ℝ) :
    0 ≤ dmDualNorm3 N ψ ∧ ψ ∈ (dmDualNorm3 N ψ) • dmSymPhi3 N := by
  have hcl : IsClosed { M : ℝ | 0 ≤ M ∧ ψ ∈ M • dmSymPhi3 N } := by
    rw [← isSeqClosed_iff_isClosed]
    intro u M hu hlim
    choose θ hθm hθe using fun n => (hu n).2
    obtain ⟨θ₀, hθ₀m, φ, hφm, hφl⟩ := (isCompact_dmSymPhi3 (N := N)).tendsto_subseq hθm
    have hpl : Filter.Tendsto (fun n => u (φ n) • θ (φ n)) Filter.atTop (nhds (M • θ₀)) :=
      (hlim.comp hφm.tendsto_atTop).smul hφl
    have hconst : (fun n => u (φ n) • θ (φ n)) = fun _ => ψ := funext fun n => hθe (φ n)
    rw [hconst] at hpl
    exact ⟨ge_of_tendsto' hlim fun n => (hu n).1, θ₀, hθ₀m, tendsto_nhds_unique hpl tendsto_const_nhds⟩
  exact hcl.csInf_mem (exists_mem_smul_dmSymPhi3 ψ) ⟨0, fun _ h => h.1⟩

lemma dmDualNorm3_le {M : ℝ} (hM : 0 ≤ M) {ψ : ZMod N → ℝ} (hψ : ψ ∈ M • dmSymPhi3 N) :
    dmDualNorm3 N ψ ≤ M := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hM, hψ⟩

lemma dmDualNorm3_mul_le (ψ₁ ψ₂ : ZMod N → ℝ) :
    dmDualNorm3 N (ψ₁ * ψ₂) ≤ dmDualNorm3 N ψ₁ * dmDualNorm3 N ψ₂ := by
  rcases dmDualNorm3_mem ψ₁ with ⟨h1, θ₁, hθ₁, e1⟩
  rcases dmDualNorm3_mem ψ₂ with ⟨h2, θ₂, hθ₂, e2⟩
  refine dmDualNorm3_le (mul_nonneg h1 h2) ⟨θ₁ * θ₂, dmSymPhi3_mul_mem hθ₁ hθ₂, ?_⟩
  ext x; have a1 := congrFun e1 x; have a2 := congrFun e2 x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at a1 a2 ⊢; rw [← a1, ← a2]; ring

lemma dmDualNorm3_pow_le (ψ : ZMod N → ℝ) (n : ℕ) :
    dmDualNorm3 N (fun x => (ψ x) ^ n) ≤ (dmDualNorm3 N ψ) ^ n := by
  induction n with
  | zero => simpa using dmDualNorm3_le zero_le_one ⟨fun _ => 1, one_mem_dmSymPhi3, by simp⟩
  | succ m ih =>
    have heq : (fun x => (ψ x) ^ (m + 1)) = (fun x => (ψ x) ^ m) * ψ := by ext x; simp [pow_succ]
    rw [heq, pow_succ]
    exact (dmDualNorm3_mul_le _ ψ).trans (mul_le_mul_of_nonneg_right ih (dmDualNorm3_mem ψ).1)

lemma dmDualNorm3_smul_le (c : ℝ) (ψ : ZMod N → ℝ) :
    dmDualNorm3 N (c • ψ) ≤ |c| * dmDualNorm3 N ψ := by
  rcases dmDualNorm3_mem ψ with ⟨hM, θ, hθ, he⟩
  change dmDualNorm3 N ψ • θ = ψ at he
  refine dmDualNorm3_le (mul_nonneg (abs_nonneg c) hM) ?_
  by_cases hc : 0 ≤ c
  · exact ⟨θ, hθ, by change (|c| * dmDualNorm3 N ψ) • θ = c • ψ; rw [abs_of_nonneg hc, mul_smul, he]⟩
  · exact ⟨-θ, neg_mem_dmSymPhi3 hθ, by
      change (|c| * dmDualNorm3 N ψ) • (-θ) = c • ψ
      rw [abs_of_neg (lt_of_not_ge hc), smul_neg, neg_mul, neg_smul, neg_neg, mul_smul, he]⟩

lemma dmDualNorm3_add_le (ψ₁ ψ₂ : ZMod N → ℝ) :
    dmDualNorm3 N (ψ₁ + ψ₂) ≤ dmDualNorm3 N ψ₁ + dmDualNorm3 N ψ₂ := by
  rcases dmDualNorm3_mem ψ₁ with ⟨h1, θ₁, hθ₁, e1⟩
  rcases dmDualNorm3_mem ψ₂ with ⟨h2, θ₂, hθ₂, e2⟩
  set M₁ := dmDualNorm3 N ψ₁; set M₂ := dmDualNorm3 N ψ₂
  change M₁ • θ₁ = ψ₁ at e1; change M₂ • θ₂ = ψ₂ at e2
  by_cases hs : M₁ + M₂ = 0
  · have hM1 : M₁ = 0 := by linarith
    have hM2 : M₂ = 0 := by linarith
    have : ψ₁ + ψ₂ = 0 := by rw [← e1, ← e2, hM1, hM2, zero_smul, zero_smul, add_zero]
    rw [this, hs]; exact dmDualNorm3_le le_rfl ⟨0, zero_mem_dmSymPhi3, by simp⟩
  · have hp : 0 < M₁ + M₂ := lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hs)
    refine dmDualNorm3_le hp.le ⟨(M₁ / (M₁ + M₂)) • θ₁ + (M₂ / (M₁ + M₂)) • θ₂,
      convex_dmSymPhi3 hθ₁ hθ₂ (div_nonneg h1 hp.le) (div_nonneg h2 hp.le)
        (by rw [← add_div, div_self hp.ne']), ?_⟩
    change (M₁ + M₂) • ((M₁ / (M₁ + M₂)) • θ₁ + (M₂ / (M₁ + M₂)) • θ₂) = ψ₁ + ψ₂
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', e1, e2]

lemma dmDualNorm3_poly_le (P : ℝ[X]) (ψ : ZMod N → ℝ) :
    dmDualNorm3 N (fun x => P.eval (ψ x)) ≤ ∑ i ∈ P.support, |P.coeff i| * (dmDualNorm3 N ψ) ^ i := by
  have hfn : (fun x => P.eval (ψ x)) = ∑ i ∈ P.support, (P.coeff i) • (fun x => (ψ x) ^ i) := by
    ext x; rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => by simp [smul_eq_mul]
  rw [hfn]
  have hsum_le : ∀ (s : Finset ℕ) (g : ℕ → ZMod N → ℝ),
      dmDualNorm3 N (∑ i ∈ s, g i) ≤ ∑ i ∈ s, dmDualNorm3 N (g i) := fun s g => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using dmDualNorm3_le le_rfl ⟨0, zero_mem_dmSymPhi3, by simp⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (dmDualNorm3_add_le _ _).trans (add_le_add le_rfl ih)
  exact (hsum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (dmDualNorm3_smul_le _ _).trans (mul_le_mul_of_nonneg_left (dmDualNorm3_pow_le ψ i) (abs_nonneg _)))

lemma abs_le_dmDualNorm3 (ψ : ZMod N → ℝ) (x : ZMod N) : |ψ x| ≤ dmDualNorm3 N ψ := by
  rcases dmDualNorm3_mem ψ with ⟨hM, θ, hθ, he⟩
  have hx : ψ x = dmDualNorm3 N ψ * θ x := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun he x).symm
  rw [hx, abs_mul, abs_of_nonneg hM]
  exact (mul_le_mul_of_nonneg_left (abs_le_one_of_mem_dmSymPhi3 hθ x) hM).trans_eq (mul_one _)

lemma abs_dmInnerG_le_dualNorm3_mul_cutNorm3 (f ψ : ZMod N → ℝ) :
    |dmInnerG f ψ| ≤ dmDualNorm3 N ψ * dmCutNorm3 N f := by
  rcases dmDualNorm3_mem ψ with ⟨hM, θ, hθ, he⟩
  rw [show dmInnerG f ψ = dmDualNorm3 N ψ * dmInnerG f θ by
        conv_lhs => rw [← he]; exact dmInnerG_smul_right _ _ _,
      abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_dmInnerG_le_cutNorm3 hθ) hM

lemma dmDualNorm3_le_of_bipolar {ψ : ZMod N → ℝ} {M : ℝ} (hM : 0 < M)
    (hb : ∀ h : ZMod N → ℝ, dmCutNorm3 N h ≤ 1 → dmInnerG h ψ ≤ M) : dmDualNorm3 N ψ ≤ M := by
  apply dmDualNorm3_le hM.le
  by_contra hnot
  obtain ⟨L, u, hLu, huψ⟩ := geometric_hahn_banach_closed_point
    (convex_dmSymPhi3.smul M) (isCompact_dmSymPhi3.smul M).isClosed hnot
  obtain ⟨h, hL⟩ := dmStrongDual_eq_innerG L
  have hu : 0 < u := by simpa [map_zero] using hLu 0 ⟨0, zero_mem_dmSymPhi3, by simp⟩
  have hcut : dmCutNorm3 N h ≤ u / M := dmCutNorm3_le_iff.mpr fun A => by
    have hmA : dmBasicConv3 N A ∈ dmSymPhi3 N :=
      dmPhi3_subset_symPhi3 (subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, rfl⟩)))
    have h1 : M * dmInnerG h (dmBasicConv3 N A) < u := by
      have := hLu _ ⟨dmBasicConv3 N A, hmA, rfl⟩
      rwa [hL, dmInnerG_smul_left, dmInnerG_comm] at this
    have h2 : -(M * dmInnerG h (dmBasicConv3 N A)) < u := by
      have := hLu _ ⟨-dmBasicConv3 N A, neg_mem_dmSymPhi3 hmA, rfl⟩
      rw [hL, dmInnerG_smul_left, dmInnerG_neg_left, dmInnerG_comm] at this; linarith
    rw [abs_le]; constructor <;> [rw [neg_le, le_div_iff₀' hM]; rw [le_div_iff₀' hM]] <;> linarith
  have hleM := hb ((M / u) • h) (by
    rw [dmCutNorm3_smul, abs_of_pos (div_pos hM hu)]
    calc (M / u) * dmCutNorm3 N h ≤ (M / u) * (u / M) := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = 1 := by field_simp [hM.ne', hu.ne'])
  rw [dmInnerG_smul_left] at hleM
  have hLψ : u < dmInnerG h ψ := by rwa [dmInnerG_comm, ← hL]
  have hmul := mul_lt_mul_of_pos_left hLψ (div_pos hM hu)
  rw [div_mul_cancel₀ M hu.ne'] at hmul
  linarith

end

end MrtTt2018
