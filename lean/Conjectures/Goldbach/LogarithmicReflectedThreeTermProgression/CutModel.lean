import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CutDefs

/-! Adapted from the project GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.DenseModel. The finite argument is used with the arithmetic cut norm only. -/

namespace ShortGT
noncomputable section
open Finset BigOperators

section blk2_Internal
open scoped Pointwise Polynomial

/-!
Dense model theorem (Zhao; Conlon, Fox and Zhao, Section 5):
- generalized convolutions `(u_1, ..., u_r)*` and their finite set of basic functions,
- closure of `Phi = convexHull ℝ {basicConv A}` under pointwise multiplication,
- gauge dual norm with submultiplicativity and Hahn-Banach bipolarity,
- geometric Hahn-Banach separation (`geometric_hahn_banach_closed_point`), and
- Weierstrass polynomial approximation (`exists_polynomial_near_of_continuousOn`).
-/

section blk2_BasicDefs

variable {N : ℕ} [NeZero N]

/-- Normalized expectation on `ZMod N`. -/
private def blk2_expG (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x) / (N : ℝ)

/-- Normalized inner product on `ZMod N`. -/
private def blk2_innerG (f g : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x * g x) / (N : ℝ)

private theorem blk2_innerG_comm (f g : ZMod N → ℝ) : blk2_innerG f g = blk2_innerG g f := by
  simp only [blk2_innerG, mul_comm]

private theorem blk2_innerG_add_left (f₁ f₂ g : ZMod N → ℝ) :
    blk2_innerG (f₁ + f₂) g = blk2_innerG f₁ g + blk2_innerG f₂ g := by
  simp only [blk2_innerG, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

private theorem blk2_innerG_sub_left (f₁ f₂ g : ZMod N → ℝ) :
    blk2_innerG (f₁ - f₂) g = blk2_innerG f₁ g - blk2_innerG f₂ g := by
  simp only [blk2_innerG, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_div]

private theorem blk2_innerG_add_right (f g₁ g₂ : ZMod N → ℝ) :
    blk2_innerG f (g₁ + g₂) = blk2_innerG f g₁ + blk2_innerG f g₂ := by
  rw [blk2_innerG_comm, blk2_innerG_add_left, blk2_innerG_comm, blk2_innerG_comm f g₂]

private theorem blk2_innerG_sub_right (f g₁ g₂ : ZMod N → ℝ) :
    blk2_innerG f (g₁ - g₂) = blk2_innerG f g₁ - blk2_innerG f g₂ := by
  rw [blk2_innerG_comm, blk2_innerG_sub_left, blk2_innerG_comm, blk2_innerG_comm f g₂]

private theorem blk2_innerG_smul_left (c : ℝ) (f g : ZMod N → ℝ) :
    blk2_innerG (c • f) g = c * blk2_innerG f g := by
  simp only [blk2_innerG, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

private theorem blk2_innerG_smul_right (c : ℝ) (f g : ZMod N → ℝ) :
    blk2_innerG f (c • g) = c * blk2_innerG f g := by
  rw [blk2_innerG_comm, blk2_innerG_smul_left, blk2_innerG_comm]

private theorem blk2_innerG_neg_left (f g : ZMod N → ℝ) : blk2_innerG (-f) g = -blk2_innerG f g := by
  have h : -f = (-1 : ℝ) • f := by ext x; simp
  rw [h, blk2_innerG_smul_left]
  ring

private theorem blk2_innerG_neg_right (f g : ZMod N → ℝ) : blk2_innerG f (-g) = -blk2_innerG f g := by
  rw [blk2_innerG_comm, blk2_innerG_neg_left, blk2_innerG_comm]

private theorem blk2_innerG_zero_left (g : ZMod N → ℝ) : blk2_innerG 0 g = 0 := by
  simp [blk2_innerG]

private theorem blk2_innerG_zero_right (f : ZMod N → ℝ) : blk2_innerG f 0 = 0 := by
  simp [blk2_innerG]

private theorem blk2_innerG_one_right (f : ZMod N → ℝ) : blk2_innerG f (fun _ => 1) = blk2_expG f := by
  simp [blk2_innerG, blk2_expG]

private theorem blk2_innerG_one_left (g : ZMod N → ℝ) : blk2_innerG (fun _ => 1) g = blk2_expG g := by
  simp [blk2_innerG, blk2_expG]

private theorem blk2_innerG_sum_right {ι : Type*} (s : Finset ι) (f : ZMod N → ℝ) (g : ι → ZMod N → ℝ) :
    blk2_innerG f (∑ i ∈ s, g i) = ∑ i ∈ s, blk2_innerG f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blk2_innerG_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, blk2_innerG_add_right, ih, Finset.sum_insert ha]

private theorem blk2_innerG_le_innerG {f g₁ g₂ : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g₁ x ≤ g₂ x) :
    blk2_innerG f g₁ ≤ blk2_innerG f g₂ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold blk2_innerG
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hg x) (hf x)))
    (le_of_lt hNpos)

private theorem blk2_innerG_le_innerG_left {f₁ f₂ g : ZMod N → ℝ}
    (hf : ∀ x, f₁ x ≤ f₂ x) (hg : ∀ x, 0 ≤ g x) :
    blk2_innerG f₁ g ≤ blk2_innerG f₂ g := by
  rw [blk2_innerG_comm, blk2_innerG_comm f₂]
  exact blk2_innerG_le_innerG hg hf

private theorem blk2_expG_const (c : ℝ) : blk2_expG (N := N) (fun _ => c) = c := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simp [blk2_expG, ZMod.card N, hNne]

private theorem blk2_expG_add (f g : ZMod N → ℝ) : blk2_expG (f + g) = blk2_expG f + blk2_expG g := by
  simp only [blk2_expG, Pi.add_apply, Finset.sum_add_distrib, add_div]

private theorem blk2_expG_le_expG {f g : ZMod N → ℝ} (h : ∀ x, f x ≤ g x) : blk2_expG f ≤ blk2_expG g := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (le_of_lt hNpos)

private theorem blk2_innerG_continuous_left (g : ZMod N → ℝ) : Continuous (fun f : ZMod N → ℝ => blk2_innerG f g) := by
  unfold blk2_innerG
  refine Continuous.div_const ?_ _
  have hsum : ∀ s : Finset (ZMod N), Continuous (fun f : ZMod N → ℝ => ∑ x ∈ s, f x * g x) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_apply a).mul continuous_const).add ih
  exact hsum Finset.univ

/-- Riesz representation of any continuous linear functional on `ZMod N → ℝ` via `blk2_innerG`. -/
private theorem blk2_strongDual_eq_innerG (L : StrongDual ℝ (ZMod N → ℝ)) :
    ∃ ψ : ZMod N → ℝ, ∀ f : ZMod N → ℝ, L f = blk2_innerG f ψ := by
  refine ⟨fun x => (N : ℝ) * L (Pi.single x (1 : ℝ)), ?_⟩
  intro f
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hf : f = ∑ x : ZMod N, f x • Pi.single x (1 : ℝ) := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, blk2_innerG]
  have hterm : ∑ x : ZMod N, f x * ((N : ℝ) * L (Pi.single x 1)) =
      (N : ℝ) * ∑ x : ZMod N, f x * L (Pi.single x 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hterm, mul_div_cancel_left₀ _ hNne]

end blk2_BasicDefs

section blk2_GenConvAndCutNorm

variable {r N : ℕ} [NeZero N]

/-- Fiber of `y : Fin r → ZMod N` with coordinate sum `x`. -/
private def blk2_sumFiber (r N : ℕ) [NeZero N] (x : ZMod N) : Finset (Fin r → ZMod N) :=
  Finset.univ.filter (fun y => ∑ i : Fin r, y i = x)

/-- For `1 ≤ r`, every sum fiber has cardinality `N ^ (r - 1)`. -/
private theorem blk2_card_sumFiber (hr : 1 ≤ r) (x : ZMod N) :
    (blk2_sumFiber r N x).card = N ^ (r - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨m, rfl⟩
  let f : (Fin m → ZMod N) → (Fin (m + 1) → ZMod N) :=
    fun z => Fin.cons (x - ∑ j : Fin m, z j) z
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ h
    ext j
    have hsucc := congrArg (fun v => v j.succ) h
    simpa [f] using hsucc
  have hEq : blk2_sumFiber (m + 1) N x = Finset.univ.image f := by
    ext y
    simp only [blk2_sumFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨Fin.tail y, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => by simp [f, Fin.tail]) i
      simp only [f, Fin.cons_zero, Fin.tail]
      rw [Fin.sum_univ_succ] at hy
      exact (eq_sub_of_add_eq hy).symm
    · rintro ⟨z, rfl⟩
      rw [Fin.sum_univ_succ]
      simp [f]
  rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card N]
  simp

/-- Generalized convolution `(u_0, ..., u_{r-1})*` on `ZMod N`. -/
private def blk2_genConv (r N : ℕ) [NeZero N] (u : Fin r → ((Fin r → ZMod N) → ℝ)) : ZMod N → ℝ :=
  fun x =>
    (∑ y ∈ blk2_sumFiber r N x, ∏ i : Fin r, u i (Function.update y i 0)) / (N : ℝ) ^ (r - 1)

/-- Indicator function of a finset `S ⊆ (Fin r → ZMod N)`. -/
private def blk2_indFn (S : Finset (Fin r → ZMod N)) : (Fin r → ZMod N) → ℝ :=
  fun y => if y ∈ S then 1 else 0

/-- Basic generalized convolution from indicator functions `A : Fin r → Finset (Fin r → ZMod N)`. -/
private def blk2_basicConv (r N : ℕ) [NeZero N] (A : Fin r → Finset (Fin r → ZMod N)) : ZMod N → ℝ :=
  blk2_genConv r N (fun i => blk2_indFn (A i))

/-- Reindexing identity linking `blk2_innerG f (blk2_genConv u)` to the `r`-variable average. -/
private theorem blk2_innerG_genConv (hr : 1 ≤ r) (f : ZMod N → ℝ)
    (u : Fin r → ((Fin r → ZMod N) → ℝ)) :
    blk2_innerG f (blk2_genConv r N u) =
      (∑ y : Fin r → ZMod N, f (∑ i : Fin r, y i) * ∏ i : Fin r, u i (Function.update y i 0)) /
        (N : ℝ) ^ r := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hr1 : r = (r - 1) + 1 := by omega
  unfold blk2_innerG blk2_genConv
  have hsum :
      ∑ x : ZMod N, f x * ((∑ y ∈ blk2_sumFiber r N x, ∏ i : Fin r, u i (Function.update y i 0)) /
          (N : ℝ) ^ (r - 1)) =
        (∑ x : ZMod N, ∑ y ∈ blk2_sumFiber r N x,
          f x * ∏ i : Fin r, u i (Function.update y i 0)) / (N : ℝ) ^ (r - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← mul_div_assoc, Finset.mul_sum]
  rw [hsum, div_div]
  have hpow : (N : ℝ) ^ (r - 1) * (N : ℝ) = (N : ℝ) ^ r := by
    conv_rhs => rw [hr1]
    rw [pow_succ]
  rw [hpow]
  congr 1
  have hfiber :
      ∑ x : ZMod N, ∑ y ∈ blk2_sumFiber r N x, f x * ∏ i : Fin r, u i (Function.update y i 0) =
        ∑ x : ZMod N, ∑ y ∈ blk2_sumFiber r N x,
          f (∑ i : Fin r, y i) * ∏ i : Fin r, u i (Function.update y i 0) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y hy => ?_))
    have hx : ∑ i : Fin r, y i = x := (Finset.mem_filter.mp hy).2
    rw [hx]
  rw [hfiber]
  unfold blk2_sumFiber
  exact Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r → ZMod N)))
    (t := (Finset.univ : Finset (ZMod N)))
    (g := fun y : Fin r → ZMod N => ∑ i : Fin r, y i)
    (fun _ _ => Finset.mem_univ _)
    (fun y => f (∑ i : Fin r, y i) * ∏ i : Fin r, u i (Function.update y i 0))

/-- Constant `1` is a basic generalized convolution (taking every `A i = Finset.univ`). -/
private theorem blk2_basicConv_univ (hr : 1 ≤ r) :
    blk2_basicConv r N (fun _ => Finset.univ) = (fun _ => 1) := by
  ext x
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hpow : ((N : ℝ) ^ (r - 1)) ≠ 0 := pow_ne_zero _ hNne
  simp only [blk2_basicConv, blk2_genConv, blk2_indFn, Finset.mem_univ, ite_true, Finset.prod_const_one,
    Finset.sum_const, nsmul_eq_mul, mul_one, blk2_card_sumFiber hr x, Nat.cast_pow]
  exact div_self hpow

/-- Every basic generalized convolution takes values in `[0, 1]`. -/
private theorem blk2_basicConv_bounds (hr : 1 ≤ r) (A : Fin r → Finset (Fin r → ZMod N)) (x : ZMod N) :
    0 ≤ blk2_basicConv r N A x ∧ blk2_basicConv r N A x ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow : (0 : ℝ) < (N : ℝ) ^ (r - 1) := pow_pos hNpos _
  have hterm_nn : ∀ y ∈ blk2_sumFiber r N x,
      0 ≤ ∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0) := by
    intro y _
    refine Finset.prod_nonneg (fun i _ => ?_)
    dsimp [blk2_indFn]
    split_ifs <;> norm_num
  have hterm_le : ∀ y ∈ blk2_sumFiber r N x,
      ∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0) ≤ 1 := by
    intro y _
    calc ∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0)
        ≤ ∏ _i : Fin r, (1 : ℝ) :=
          Finset.prod_le_prod₀
            (fun i _ => by dsimp [blk2_indFn]; split_ifs <;> norm_num)
            (fun i _ => by dsimp [blk2_indFn]; split_ifs <;> norm_num)
      _ = 1 := by simp
  constructor
  · exact div_nonneg (Finset.sum_nonneg hterm_nn) (le_of_lt hpow)
  · rw [blk2_basicConv, blk2_genConv, div_le_one hpow]
    calc ∑ y ∈ blk2_sumFiber r N x, ∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0)
        ≤ ∑ _y ∈ blk2_sumFiber r N x, (1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = ((blk2_sumFiber r N x).card : ℝ) := by simp
      _ = (N : ℝ) ^ (r - 1) := by rw [blk2_card_sumFiber hr x]; norm_cast

/-- The finite set of all basic generalized convolutions on `ZMod N`. -/
private def blk2_basicFinset (r N : ℕ) [NeZero N] : Finset (ZMod N → ℝ) :=
  letI := Classical.decEq (ZMod N → ℝ)
  Finset.univ.image (blk2_basicConv r N)

/-- The convex hull `Φ` of all basic generalized convolutions. -/
private def blk2_Phi (r N : ℕ) [NeZero N] : Set (ZMod N → ℝ) :=
  convexHull ℝ (blk2_basicFinset r N : Set (ZMod N → ℝ))

/-- Symmetric generators `Φ₀ ∪ (-Φ₀)`. -/
private def blk2_symBasicFinset (r N : ℕ) [NeZero N] : Finset (ZMod N → ℝ) :=
  letI := Classical.decEq (ZMod N → ℝ)
  blk2_basicFinset r N ∪ (blk2_basicFinset r N).image Neg.neg

/-- The symmetric convex hull `blk2_symPhi = convexHull ℝ (Φ₀ ∪ -Φ₀)`. -/
private def blk2_symPhi (r N : ℕ) [NeZero N] : Set (ZMod N → ℝ) :=
  convexHull ℝ (blk2_symBasicFinset r N : Set (ZMod N → ℝ))

private theorem blk2_basicConv_mem_basicFinset (A : Fin r → Finset (Fin r → ZMod N)) :
    blk2_basicConv r N A ∈ blk2_basicFinset r N := by
  classical
  simp only [blk2_basicFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨A, rfl⟩

private theorem blk2_basicFinset_subset_symBasicFinset :
    (blk2_basicFinset r N : Set (ZMod N → ℝ)) ⊆ (blk2_symBasicFinset r N : Set (ZMod N → ℝ)) := by
  classical
  intro φ hφ
  simp only [blk2_symBasicFinset, Finset.coe_union, Set.mem_union]
  exact Or.inl hφ

private theorem blk2_Phi_subset_symPhi : blk2_Phi r N ⊆ blk2_symPhi r N :=
  convexHull_mono blk2_basicFinset_subset_symBasicFinset

private theorem blk2_one_mem_basicFinset (hr : 1 ≤ r) : (fun _ : ZMod N => (1 : ℝ)) ∈ blk2_basicFinset r N := by
  rw [← blk2_basicConv_univ (N := N) hr]
  exact blk2_basicConv_mem_basicFinset _

private theorem blk2_one_mem_Phi (hr : 1 ≤ r) : (fun _ : ZMod N => (1 : ℝ)) ∈ blk2_Phi r N :=
  subset_convexHull ℝ _ (blk2_one_mem_basicFinset hr)

private theorem blk2_one_mem_symPhi (hr : 1 ≤ r) : (fun _ : ZMod N => (1 : ℝ)) ∈ blk2_symPhi r N :=
  blk2_Phi_subset_symPhi (blk2_one_mem_Phi hr)

private theorem blk2_neg_mem_symBasicFinset {φ : ZMod N → ℝ} (hφ : φ ∈ blk2_symBasicFinset r N) :
    -φ ∈ blk2_symBasicFinset r N := by
  classical
  simp only [blk2_symBasicFinset, Finset.mem_union, Finset.mem_image] at hφ ⊢
  rcases hφ with h | ⟨ψ, hψ, rfl⟩
  · exact Or.inr ⟨φ, h, rfl⟩
  · rw [neg_neg]
    exact Or.inl hψ

private theorem blk2_neg_mem_symPhi {ψ : ZMod N → ℝ} (hψ : ψ ∈ blk2_symPhi r N) : -ψ ∈ blk2_symPhi r N := by
  rw [blk2_symPhi, mem_convexHull_iff_exists_fintype] at hψ ⊢
  rcases hψ with ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩
  refine ⟨ι, inferInstance, w, fun i => -z i, hw₀, hw₁, ?_, ?_⟩
  · intro i
    exact blk2_neg_mem_symBasicFinset (hz i)
  · simp [smul_neg, Finset.sum_neg_distrib]

private theorem blk2_zero_mem_symPhi (hr : 1 ≤ r) : (0 : ZMod N → ℝ) ∈ blk2_symPhi r N := by
  have h1 : (fun _ : ZMod N => (1 : ℝ)) ∈ blk2_symPhi r N := blk2_one_mem_symPhi hr
  have hm1 : -(fun _ : ZMod N => (1 : ℝ)) ∈ blk2_symPhi r N := blk2_neg_mem_symPhi h1
  have hcomb : ((1 / 2 : ℝ) • (fun _ : ZMod N => (1 : ℝ)) +
      (1 / 2 : ℝ) • (-(fun _ : ZMod N => (1 : ℝ)))) ∈ blk2_symPhi r N :=
    (convex_convexHull ℝ _ ) h1 hm1 (by norm_num) (by norm_num) (by norm_num)
  have hzero : ((1 / 2 : ℝ) • (fun _ : ZMod N => (1 : ℝ)) +
      (1 / 2 : ℝ) • (-(fun _ : ZMod N => (1 : ℝ)))) = 0 := by
    ext x
    simp
  rw [← hzero]
  exact hcomb

private theorem blk2_isCompact_symPhi : IsCompact (blk2_symPhi r N) :=
  (Finset.finite_toSet (blk2_symBasicFinset r N)).isCompact_convexHull ℝ

private theorem blk2_isClosed_symPhi : IsClosed (blk2_symPhi r N) :=
  (Finset.finite_toSet (blk2_symBasicFinset r N)).isClosed_convexHull ℝ

private theorem blk2_convex_symPhi : Convex ℝ (blk2_symPhi r N) :=
  convex_convexHull ℝ _

private theorem blk2_abs_le_one_of_mem_symBasicFinset (hr : 1 ≤ r) {φ : ZMod N → ℝ}
    (hφ : φ ∈ blk2_symBasicFinset r N) (x : ZMod N) : |φ x| ≤ 1 := by
  classical
  simp only [blk2_symBasicFinset, Finset.mem_union, Finset.mem_image, blk2_basicFinset,
    Finset.mem_univ, true_and] at hφ
  rcases hφ with ⟨A, rfl⟩ | ⟨ψ, ⟨A, rfl⟩, rfl⟩
  · have hb := blk2_basicConv_bounds hr A x
    rw [abs_of_nonneg hb.1]
    exact hb.2
  · have hb := blk2_basicConv_bounds hr A x
    simp only [Pi.neg_apply, abs_neg, abs_of_nonneg hb.1]
    exact hb.2

private theorem blk2_abs_le_one_of_mem_symPhi (hr : 1 ≤ r) {θ : ZMod N → ℝ}
    (hθ : θ ∈ blk2_symPhi r N) (x : ZMod N) : |θ x| ≤ 1 := by
  rw [blk2_symPhi, mem_convexHull_iff_exists_fintype] at hθ
  rcases hθ with ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩
  have heval : (∑ i : ι, w i • z i) x = ∑ i : ι, w i * z i x := by
    simp [Finset.sum_apply, smul_eq_mul]
  rw [heval]
  calc |∑ i : ι, w i * z i x|
      ≤ ∑ i : ι, |w i * z i x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w i * |z i x| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw₀ i)]
    _ ≤ ∑ i : ι, w i * 1 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (blk2_abs_le_one_of_mem_symBasicFinset hr (hz i) x) (hw₀ i))
    _ = 1 := by simp [hw₁]

/-- Key combinatorial lemma (CFZ Lemma 5.2 / Zhao Lemma 3.3):
the pointwise product of two basic generalized convolutions lies in `blk2_Phi`. -/
private theorem blk2_basicConv_mul_mem_Phi (hr : 1 ≤ r)
    (A B : Fin r → Finset (Fin r → ZMod N)) :
    blk2_basicConv r N A * blk2_basicConv r N B ∈ blk2_Phi r N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (r - 1) := pow_pos hNpos _
  let C : (Fin r → ZMod N) → Fin r → Finset (Fin r → ZMod N) :=
    fun z i => (A i).filter (fun w => w + Function.update z i 0 ∈ B i)
  have hupd_add : ∀ (y z : Fin r → ZMod N) (i : Fin r),
      Function.update (y + z) i 0 = Function.update y i 0 + Function.update z i 0 := by
    intro y z i
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hind_mul : ∀ (y z : Fin r → ZMod N) (i : Fin r),
      blk2_indFn (A i) (Function.update y i 0) * blk2_indFn (B i) (Function.update (y + z) i 0) =
        blk2_indFn (C z i) (Function.update y i 0) := by
    intro y z i
    rw [hupd_add]
    simp only [blk2_indFn, C, Finset.mem_filter]
    split_ifs <;> simp_all
  have hprod_eq :
      blk2_basicConv r N A * blk2_basicConv r N B =
        ∑ z ∈ blk2_sumFiber r N (0 : ZMod N),
          (((N : ℝ) ^ (r - 1))⁻¹) • blk2_basicConv r N (C z) := by
    ext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      blk2_basicConv, blk2_genConv]
    have hbij : ∀ y ∈ blk2_sumFiber r N x,
        (∑ y' ∈ blk2_sumFiber r N x, ∏ i : Fin r, blk2_indFn (B i) (Function.update y' i 0)) =
          ∑ z ∈ blk2_sumFiber r N (0 : ZMod N),
            ∏ i : Fin r, blk2_indFn (B i) (Function.update (y + z) i 0) := by
      intro y hy
      have hyx : ∑ i : Fin r, y i = x := (Finset.mem_filter.mp hy).2
      refine Finset.sum_bij (fun y' _ => y' - y) ?_ ?_ ?_ ?_
      · intro y' hy'
        have hy'x : ∑ i : Fin r, y' i = x := (Finset.mem_filter.mp hy').2
        rw [blk2_sumFiber, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hy'x, hyx, sub_self]
      · intro y₁ _ y₂ _ h
        exact sub_left_inj.mp h
      · intro z hz
        have hz0 : ∑ i : Fin r, z i = 0 := (Finset.mem_filter.mp hz).2
        refine ⟨y + z, ?_, by ext i; simp⟩
        rw [blk2_sumFiber, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib, hyx, hz0, add_zero]
      · intro y' _
        have hadd : y + (y' - y) = y' := by ext i; simp
        rw [hadd]
    rw [div_mul_div_comm, Finset.sum_mul]
    have hlhs :
        ∑ y ∈ blk2_sumFiber r N x,
          (∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0)) *
            ∑ y' ∈ blk2_sumFiber r N x, ∏ i : Fin r, blk2_indFn (B i) (Function.update y' i 0) =
          ∑ z ∈ blk2_sumFiber r N (0 : ZMod N), ∑ y ∈ blk2_sumFiber r N x,
            ∏ i : Fin r, blk2_indFn (C z i) (Function.update y i 0) := by
      trans (∑ y ∈ blk2_sumFiber r N x, ∑ z ∈ blk2_sumFiber r N (0 : ZMod N),
        ∏ i : Fin r, blk2_indFn (C z i) (Function.update y i 0))
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [hbij y hy, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => hind_mul y z i)
      · exact Finset.sum_comm
    rw [hlhs]
    have hrhs :
        ∑ z ∈ blk2_sumFiber r N (0 : ZMod N),
          ((N : ℝ) ^ (r - 1))⁻¹ *
            ((∑ y ∈ blk2_sumFiber r N x, ∏ i : Fin r, blk2_indFn (C z i) (Function.update y i 0)) /
              (N : ℝ) ^ (r - 1)) =
          (∑ z ∈ blk2_sumFiber r N (0 : ZMod N), ∑ y ∈ blk2_sumFiber r N x,
            ∏ i : Fin r, blk2_indFn (C z i) (Function.update y i 0)) /
            ((N : ℝ) ^ (r - 1) * (N : ℝ) ^ (r - 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [inv_mul_eq_div, div_div]
    exact hrhs.symm
  rw [hprod_eq]
  let S := blk2_sumFiber r N (0 : ZMod N)
  have hcard : (S.card : ℝ) = (N : ℝ) ^ (r - 1) := by
    rw [blk2_card_sumFiber hr 0]
    norm_cast
  have hsum_w : ∑ _z : S, ((N : ℝ) ^ (r - 1))⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ (ne_of_gt hpow_pos)
  have hcomb : (∑ z ∈ S, (((N : ℝ) ^ (r - 1))⁻¹) • blk2_basicConv r N (C z)) =
      ∑ z : S, (((N : ℝ) ^ (r - 1))⁻¹) • blk2_basicConv r N (C z.1) := by
    exact (Finset.sum_coe_sort S (fun z => (((N : ℝ) ^ (r - 1))⁻¹) • blk2_basicConv r N (C z))).symm
  rw [hcomb]
  exact mem_convexHull_of_exists_fintype
    (fun _ : S => ((N : ℝ) ^ (r - 1))⁻¹)
    (fun z : S => blk2_basicConv r N (C z.1))
    (fun _ => inv_nonneg.mpr (le_of_lt hpow_pos))
    hsum_w
    (fun z => blk2_basicConv_mem_basicFinset (C z.1))
    rfl

/-- `blk2_Phi` is closed under pointwise multiplication. -/
private theorem blk2_Phi_mul_mem (hr : 1 ≤ r) {f g : ZMod N → ℝ}
    (hf : f ∈ blk2_Phi r N) (hg : g ∈ blk2_Phi r N) : f * g ∈ blk2_Phi r N := by
  classical
  rw [blk2_Phi, mem_convexHull_iff_exists_fintype] at hf hg
  rcases hf with ⟨ι₁, _, w₁, z₁, hw₁0, hw₁1, hz₁, rfl⟩
  rcases hg with ⟨ι₂, _, w₂, z₂, hw₂0, hw₂1, hz₂, rfl⟩
  have hprod : (∑ i : ι₁, w₁ i • z₁ i) * (∑ j : ι₂, w₂ j • z₂ j) =
      ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • (z₁ p.1 * z₂ p.2) := by
    ext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hprod]
  have hsum1 : ∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw₂1, mul_one, hw₁1]
  have hmem : ∀ p : ι₁ × ι₂, z₁ p.1 * z₂ p.2 ∈ blk2_Phi r N := by
    intro p
    have h1 := hz₁ p.1
    have h2 := hz₂ p.2
    simp only [Finset.mem_coe, blk2_basicFinset, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨A, hA⟩
    rcases h2 with ⟨B, hB⟩
    rw [← hA, ← hB]
    exact blk2_basicConv_mul_mem_Phi hr A B
  have hcm : (Finset.univ : Finset (ι₁ × ι₂)).centerMass (fun p => w₁ p.1 * w₂ p.2)
      (fun p => z₁ p.1 * z₂ p.2) ∈ blk2_Phi r N :=
    (convex_convexHull ℝ _).centerMass_mem (fun p _ => mul_nonneg (hw₁0 p.1) (hw₂0 p.2))
      (by rw [hsum1]; norm_num) (fun p _ => hmem p)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1] at hcm
  exact hcm

/-- `blk2_symPhi` is closed under pointwise multiplication. -/
private theorem blk2_symPhi_mul_mem (hr : 1 ≤ r) {f g : ZMod N → ℝ}
    (hf : f ∈ blk2_symPhi r N) (hg : g ∈ blk2_symPhi r N) : f * g ∈ blk2_symPhi r N := by
  classical
  rw [blk2_symPhi, mem_convexHull_iff_exists_fintype] at hf hg
  rcases hf with ⟨ι₁, _, w₁, z₁, hw₁0, hw₁1, hz₁, rfl⟩
  rcases hg with ⟨ι₂, _, w₂, z₂, hw₂0, hw₂1, hz₂, rfl⟩
  have hprod : (∑ i : ι₁, w₁ i • z₁ i) * (∑ j : ι₂, w₂ j • z₂ j) =
      ∑ p : ι₁ × ι₂, (w₁ p.1 * w₂ p.2) • (z₁ p.1 * z₂ p.2) := by
    ext x
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hprod]
  have hsum1 : ∑ p : ι₁ × ι₂, w₁ p.1 * w₂ p.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw₂1, mul_one, hw₁1]
  have hmem : ∀ p : ι₁ × ι₂, z₁ p.1 * z₂ p.2 ∈ blk2_symPhi r N := by
    intro p
    have h1 := hz₁ p.1
    have h2 := hz₂ p.2
    simp only [Finset.mem_coe, blk2_symBasicFinset, Finset.mem_union, Finset.mem_image,
      blk2_basicFinset, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨A, hA⟩ | ⟨v1, ⟨A, hA⟩, hv1⟩
    · rcases h2 with ⟨B, hB⟩ | ⟨v2, ⟨B, hB⟩, hv2⟩
      · rw [← hA, ← hB]
        exact blk2_Phi_subset_symPhi (blk2_basicConv_mul_mem_Phi hr A B)
      · rw [← hA, ← hv2, ← hB, mul_neg]
        exact blk2_neg_mem_symPhi (blk2_Phi_subset_symPhi (blk2_basicConv_mul_mem_Phi hr A B))
    · rcases h2 with ⟨B, hB⟩ | ⟨v2, ⟨B, hB⟩, hv2⟩
      · rw [← hv1, ← hA, ← hB, neg_mul]
        exact blk2_neg_mem_symPhi (blk2_Phi_subset_symPhi (blk2_basicConv_mul_mem_Phi hr A B))
      · rw [← hv1, ← hA, ← hv2, ← hB, neg_mul_neg]
        exact blk2_Phi_subset_symPhi (blk2_basicConv_mul_mem_Phi hr A B)
  have hcm : (Finset.univ : Finset (ι₁ × ι₂)).centerMass (fun p => w₁ p.1 * w₂ p.2)
      (fun p => z₁ p.1 * z₂ p.2) ∈ blk2_symPhi r N :=
    blk2_convex_symPhi.centerMass_mem (fun p _ => mul_nonneg (hw₁0 p.1) (hw₂0 p.2))
      (by rw [hsum1]; norm_num) (fun p _ => hmem p)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1] at hcm
  exact hcm

/-- Cut norm associated with generalized convolutions of order `r` on `ZMod N`. -/
private def blk2_cutNorm (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin r → Finset (Fin r → ZMod N))).sup'
    ⟨fun _ => ∅, Finset.mem_univ _⟩
    (fun A => |blk2_innerG f (blk2_basicConv r N A)|)

private theorem blk2_abs_innerG_basicConv_le_cutNorm (f : ZMod N → ℝ)
    (A : Fin r → Finset (Fin r → ZMod N)) :
    |blk2_innerG f (blk2_basicConv r N A)| ≤ blk2_cutNorm r N f :=
  Finset.le_sup' (fun A => |blk2_innerG f (blk2_basicConv r N A)|) (Finset.mem_univ A)

private theorem blk2_cutNorm_nonneg (f : ZMod N → ℝ) : 0 ≤ blk2_cutNorm r N f :=
  le_trans (abs_nonneg _) (blk2_abs_innerG_basicConv_le_cutNorm f (fun _ => ∅))

private theorem blk2_cutNorm_le_iff {f : ZMod N → ℝ} {C : ℝ} :
    blk2_cutNorm r N f ≤ C ↔ ∀ A : Fin r → Finset (Fin r → ZMod N),
      |blk2_innerG f (blk2_basicConv r N A)| ≤ C := by
  constructor
  · intro h A
    exact le_trans (blk2_abs_innerG_basicConv_le_cutNorm f A) h
  · intro h
    exact Finset.sup'_le _ _ (fun A _ => h A)

private theorem blk2_cutNorm_add_le (f g : ZMod N → ℝ) :
    blk2_cutNorm r N (f + g) ≤ blk2_cutNorm r N f + blk2_cutNorm r N g := by
  rw [blk2_cutNorm_le_iff]
  intro A
  rw [blk2_innerG_add_left]
  exact le_trans (abs_add_le _ _)
    (add_le_add (blk2_abs_innerG_basicConv_le_cutNorm f A) (blk2_abs_innerG_basicConv_le_cutNorm g A))

private theorem blk2_cutNorm_smul (c : ℝ) (f : ZMod N → ℝ) :
    blk2_cutNorm r N (c • f) = |c| * blk2_cutNorm r N f := by
  apply le_antisymm
  · rw [blk2_cutNorm_le_iff]
    intro A
    rw [blk2_innerG_smul_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (blk2_abs_innerG_basicConv_le_cutNorm f A) (abs_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, blk2_cutNorm_nonneg]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos, blk2_cutNorm_le_iff]
      intro A
      rw [le_div_iff₀' hpos]
      have h := blk2_abs_innerG_basicConv_le_cutNorm (c • f) A
      rw [blk2_innerG_smul_left, abs_mul] at h
      exact h

private theorem blk2_cutNorm_zero : blk2_cutNorm r N (0 : ZMod N → ℝ) = 0 := by
  apply le_antisymm
  · rw [blk2_cutNorm_le_iff]
    intro A
    simp [blk2_innerG_zero_left]
  · exact blk2_cutNorm_nonneg 0

private theorem blk2_abs_innerG_le_cutNorm_of_mem_symPhi {f θ : ZMod N → ℝ}
    (hθ : θ ∈ blk2_symPhi r N) : |blk2_innerG f θ| ≤ blk2_cutNorm r N f := by
  classical
  rw [blk2_symPhi, mem_convexHull_iff_exists_fintype] at hθ
  rcases hθ with ⟨ι, _, w, z, hw₀, hw₁, hz, rfl⟩
  rw [blk2_innerG_sum_right]
  calc |∑ i : ι, blk2_innerG f (w i • z i)|
      ≤ ∑ i : ι, |blk2_innerG f (w i • z i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, w i * |blk2_innerG f (z i)| := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [blk2_innerG_smul_right, abs_mul, abs_of_nonneg (hw₀ i)]
    _ ≤ ∑ i : ι, w i * blk2_cutNorm r N f := by
        refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hw₀ i))
        have hzi := hz i
        simp only [Finset.mem_coe, blk2_symBasicFinset, Finset.mem_union, Finset.mem_image,
          blk2_basicFinset, Finset.mem_univ, true_and] at hzi
        rcases hzi with ⟨A, hA⟩ | ⟨v, ⟨A, hA⟩, hv⟩
        · rw [← hA]
          exact blk2_abs_innerG_basicConv_le_cutNorm f A
        · rw [← hv, ← hA, blk2_innerG_neg_right, abs_neg]
          exact blk2_abs_innerG_basicConv_le_cutNorm f A
    _ = blk2_cutNorm r N f := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- Every `[0, 1]`-valued function on a finite type is a convex combination of indicator functions. -/
private theorem blk2_mem_convexHull_indFn {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1) :
    v ∈ convexHull ℝ (Set.range (fun S : Finset α => fun a => if a ∈ S then (1 : ℝ) else 0)) := by
  let nonBool : (α → ℝ) → Finset α := fun u => Finset.univ.filter (fun a => u a ≠ 0 ∧ u a ≠ 1)
  have hmain : ∀ n : ℕ, ∀ u : α → ℝ, (∀ a, 0 ≤ u a ∧ u a ≤ 1) → (nonBool u).card ≤ n →
      u ∈ convexHull ℝ (Set.range (fun S : Finset α => fun a => if a ∈ S then (1 : ℝ) else 0)) := by
    intro n
    induction n with
    | zero =>
      intro u hu hcard
      have hemp : nonBool u = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      let S : Finset α := Finset.univ.filter (fun a => u a = 1)
      have huS : u = fun a => if a ∈ S then (1 : ℝ) else 0 := by
        ext a
        have hnot : a ∉ nonBool u := by rw [hemp]; simp
        simp only [nonBool, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not] at hnot
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hnot with h0 | h1
        · split_ifs with h
          · linarith
          · exact h0
        · simp [h1]
      rw [huS]
      exact subset_convexHull ℝ _ ⟨S, rfl⟩
    | succ m ih =>
      intro u hu hcard
      by_cases hemp : (nonBool u).Nonempty
      · rcases hemp with ⟨a₀, ha₀⟩
        have ha₀' := (Finset.mem_filter.mp ha₀).2
        have ht0 : 0 ≤ u a₀ := (hu a₀).1
        have ht1 : u a₀ ≤ 1 := (hu a₀).2
        let u₁ := Function.update u a₀ 1
        let u₀ := Function.update u a₀ 0
        have hu₁_b : ∀ a, 0 ≤ u₁ a ∧ u₁ a ≤ 1 := by
          intro a
          by_cases h : a = a₀
          · subst h; simp [u₁]
          · simp [u₁, h, hu a]
        have hu₀_b : ∀ a, 0 ≤ u₀ a ∧ u₀ a ≤ 1 := by
          intro a
          by_cases h : a = a₀
          · subst h; simp [u₀]
          · simp [u₀, h, hu a]
        have hsub₁ : nonBool u₁ ⊆ (nonBool u).erase a₀ := by
          intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          have hne : a ≠ a₀ := by
            intro h; subst h; simp [u₁] at ha'
          rw [Finset.mem_erase]
          refine ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa [u₁, hne] using ha'
        have hsub₀ : nonBool u₀ ⊆ (nonBool u).erase a₀ := by
          intro a ha
          have ha' := (Finset.mem_filter.mp ha).2
          have hne : a ≠ a₀ := by
            intro h; subst h; simp [u₀] at ha'
          rw [Finset.mem_erase]
          refine ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa [u₀, hne] using ha'
        have herase : ((nonBool u).erase a₀).card ≤ m := by
          have h1 := Finset.card_erase_of_mem ha₀
          omega
        have hmem₁ := ih u₁ hu₁_b (le_trans (Finset.card_le_card hsub₁) herase)
        have hmem₀ := ih u₀ hu₀_b (le_trans (Finset.card_le_card hsub₀) herase)
        have hcomb : u = u a₀ • u₁ + (1 - u a₀) • u₀ := by
          ext a
          by_cases h : a = a₀
          · subst h; simp [u₁, u₀]
          · simp [u₁, u₀, h]; ring
        rw [hcomb]
        exact (convex_convexHull ℝ _) hmem₁ hmem₀ ht0 (by linarith) (by ring)
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact ih u hu (by rw [hemp]; simp)
  exact hmain (nonBool v).card v hv le_rfl

/-- Generalized convolution of any `[0, 1]`-valued functions lies in `blk2_Phi` and is bounded by `blk2_cutNorm`. -/
private theorem blk2_genConv_mem_Phi (u : Fin r → ((Fin r → ZMod N) → ℝ))
    (hu : ∀ i w, 0 ≤ u i w ∧ u i w ≤ 1) :
    blk2_genConv r N u ∈ blk2_Phi r N := by
  classical
  have hrep : ∀ i : Fin r,
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (S : ι → Finset (Fin r → ZMod N)),
        (∀ a, 0 ≤ w a) ∧ ∑ a : ι, w a = 1 ∧
          ∑ a : ι, w a • blk2_indFn (S a) = u i := by
    intro i
    have hm := blk2_mem_convexHull_indFn (u i) (hu i)
    rw [mem_convexHull_iff_exists_fintype] at hm
    rcases hm with ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩
    have hS : ∀ a : ι, ∃ S : Finset (Fin r → ZMod N), blk2_indFn S = z a := fun a => hz a
    choose S hSeq using hS
    refine ⟨ι, inferInstance, w, S, hw₀, hw₁, ?_⟩
    simpa [hSeq] using hsum
  choose ι instFin w S hw₀ hw₁ hsum using hrep
  let : ∀ i : Fin r, Fintype (ι i) := instFin
  have hgen : blk2_genConv r N u =
      ∑ p : ∀ i : Fin r, ι i, (∏ i : Fin r, w i (p i)) • blk2_basicConv r N (fun i => S i (p i)) := by
    ext x
    simp only [blk2_genConv, blk2_basicConv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    have hprod_expand : ∀ y ∈ blk2_sumFiber r N x,
        ∏ i : Fin r, u i (Function.update y i 0) =
          ∑ p : ∀ i : Fin r, ι i,
            (∏ i : Fin r, w i (p i)) * ∏ i : Fin r, blk2_indFn (S i (p i)) (Function.update y i 0) := by
      intro y _
      have hfactor : ∀ i : Fin r,
          u i (Function.update y i 0) =
            ∑ a : ι i, w i a * blk2_indFn (S i a) (Function.update y i 0) := by
        intro i
        have := congrFun (hsum i) (Function.update y i 0)
        simpa [Finset.sum_apply, smul_eq_mul] using this.symm
      simp_rw [hfactor]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl hprod_expand, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
  rw [hgen]
  have hsum_w : ∑ p : ∀ i : Fin r, ι i, ∏ i : Fin r, w i (p i) = 1 := by
    have huniv : (Finset.univ : Finset (∀ i : Fin r, ι i)) =
        Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset _)) := by
      ext p; simp
    rw [huniv, ← Finset.prod_univ_sum]
    simp [hw₁]
  exact mem_convexHull_of_exists_fintype
    (fun p : ∀ i : Fin r, ι i => ∏ i : Fin r, w i (p i))
    (fun p => blk2_basicConv r N (fun i => S i (p i)))
    (fun p => Finset.prod_nonneg (fun i _ => hw₀ i (p i)))
    hsum_w
    (fun p => blk2_basicConv_mem_basicFinset _)
    rfl

private theorem blk2_abs_innerG_genConv_le_cutNorm (f : ZMod N → ℝ)
    (u : Fin r → ((Fin r → ZMod N) → ℝ))
    (hu : ∀ i w, 0 ≤ u i w ∧ u i w ≤ 1) :
    |blk2_innerG f (blk2_genConv r N u)| ≤ blk2_cutNorm r N f :=
  blk2_abs_innerG_le_cutNorm_of_mem_symPhi (blk2_Phi_subset_symPhi (blk2_genConv_mem_Phi u hu))

end blk2_GenConvAndCutNorm

section blk2_DualNormAndBipolar

variable {r N : ℕ} [NeZero N]

/-- For `r ≥ 2`, every point mass `(N^(r-1))⁻¹ • Pi.single a 1` is a basic convolution. -/
private theorem blk2_single_scaled_mem_basicFinset (hr : 2 ≤ r) (a : ZMod N) :
    (((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ)) ∈ blk2_basicFinset r N := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  let A : Fin r → Finset (Fin r → ZMod N) := fun i =>
    if i = i0 then {0}
    else if i = i1 then {Pi.single i0 a}
    else Finset.univ
  have hconv : blk2_basicConv r N A = ((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ) := by
    ext x
    simp only [blk2_basicConv, blk2_genConv, Pi.smul_apply, smul_eq_mul, Pi.single_apply, div_eq_inv_mul]
    congr 1
    have hterm : ∀ y : Fin r → ZMod N,
        (∏ i : Fin r, blk2_indFn (A i) (Function.update y i 0)) =
          if y = Pi.single i0 a then (1 : ℝ) else 0 := by
      intro y
      by_cases hy : y = Pi.single i0 a
      · subst hy
        simp only [ite_true]
        refine Finset.prod_eq_one (fun i _ => ?_)
        have hmem : Function.update (Pi.single i0 a) i 0 ∈ A i := by
          by_cases hi0 : i = i0
          · subst hi0
            dsimp only [A]
            simp only [ite_true, Finset.mem_singleton]
            ext j
            by_cases hj : j = i0
            · subst hj; simp
            · simp [hj, Pi.single_eq_of_ne]
          · by_cases hi1 : i = i1
            · subst hi1
              dsimp only [A]
              simp only [hi0, ite_false, ite_true, Finset.mem_singleton]
              ext j
              by_cases hj : j = i1
              · subst hj; simp [Pi.single_eq_of_ne h01.symm]
              · simp [hj]
            · simp [A, hi0, hi1]
        simp [blk2_indFn, hmem]
      · simp only [hy, ite_false]
        have hex : ∃ i : Fin r, Function.update y i 0 ∉ A i := by
          by_cases h0 : Function.update y i0 0 = 0
          · refine ⟨i1, ?_⟩
            dsimp only [A]
            simp only [h01.symm, ite_false, ite_true, Finset.mem_singleton]
            intro h1
            apply hy
            ext j
            by_cases hj : j = i0
            · subst hj
              have := congrFun h1 i0
              simpa [Function.update_of_ne h01, Pi.single_eq_same] using this
            · have := congrFun h0 j
              simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using this
          · refine ⟨i0, ?_⟩
            simpa [A] using h0
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [blk2_indFn, hi])
    simp_rw [hterm]
    have hsum_single : ∑ i : Fin r, (Pi.single i0 a : Fin r → ZMod N) i = a := by
      simp [Pi.single_apply]
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have hmem : (Pi.single i0 x : Fin r → ZMod N) ∈ blk2_sumFiber r N x := by
        rw [blk2_sumFiber, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hsum_single⟩
      rw [Finset.sum_ite_eq']
      simp [hmem]
    · simp only [hxa, ite_false]
      have hnot : (Pi.single i0 a : Fin r → ZMod N) ∉ blk2_sumFiber r N x := by
        rw [blk2_sumFiber, Finset.mem_filter]
        rintro ⟨_, heq⟩
        exact hxa (heq.symm.trans hsum_single)
      rw [Finset.sum_ite_eq']
      simp [hnot]
  rw [← hconv]
  exact blk2_basicConv_mem_basicFinset A

/-- For `r ≥ 2`, `blk2_symPhi` is absorbing in `ZMod N → ℝ`. -/
private theorem blk2_exists_mem_smul_symPhi (hr : 2 ≤ r) (ψ : ZMod N → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ψ ∈ M • blk2_symPhi r N := by
  have hr1 : 1 ≤ r := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpow_pos : (0 : ℝ) < (N : ℝ) ^ (r - 1) := pow_pos hNpos _
  let M : ℝ := (N : ℝ) ^ (r - 1) * ∑ a : ZMod N, |ψ a|
  have hMnn : 0 ≤ M := mul_nonneg (le_of_lt hpow_pos) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨M, hMnn, ?_⟩
  by_cases hM0 : M = 0
  · have hsum0 : ∑ a : ZMod N, |ψ a| = 0 := by
      have := mul_eq_zero.mp hM0
      exact this.resolve_left (ne_of_gt hpow_pos)
    have hψ0 : ψ = 0 := by
      ext a
      have ha : |ψ a| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 a (Finset.mem_univ a)
      exact abs_eq_zero.mp ha
    rw [hψ0, hM0]
    exact ⟨0, blk2_zero_mem_symPhi hr1, by simp⟩
  · have hMpos : 0 < M := lt_of_le_of_ne hMnn (Ne.symm hM0)
    let w : ZMod N → ℝ := fun a => ((N : ℝ) ^ (r - 1) * |ψ a|) / M
    let z : ZMod N → (ZMod N → ℝ) := fun a =>
      if 0 ≤ ψ a then (((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ))
      else -(((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ))
    have hw0 : ∀ a, 0 ≤ w a := fun a =>
      div_nonneg (mul_nonneg (le_of_lt hpow_pos) (abs_nonneg _)) (le_of_lt hMpos)
    have hw1 : ∑ a : ZMod N, w a = 1 := by
      simp only [w, ← Finset.sum_div, ← Finset.mul_sum]
      exact div_self (ne_of_gt hMpos)
    have hz : ∀ a, z a ∈ (blk2_symBasicFinset r N : Set (ZMod N → ℝ)) := by
      intro a
      have hm := blk2_basicFinset_subset_symBasicFinset (blk2_single_scaled_mem_basicFinset hr a)
      dsimp [z]
      split_ifs
      · exact hm
      · exact blk2_neg_mem_symBasicFinset hm
    have hθ_mem : (∑ a : ZMod N, w a • z a) ∈ blk2_symPhi r N :=
      mem_convexHull_of_exists_fintype w z hw0 hw1 hz rfl
    refine ⟨∑ a : ZMod N, w a • z a, hθ_mem, ?_⟩
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, w, z]
    rw [Finset.mul_sum]
    have hterm : ∀ a : ZMod N,
        M * ((N : ℝ) ^ (r - 1) * |ψ a| / M *
          (if 0 ≤ ψ a then (((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ))
           else -(((N : ℝ) ^ (r - 1))⁻¹ • Pi.single a (1 : ℝ))) x) =
          if x = a then ψ a else 0 := by
      intro a
      have hMne : M ≠ 0 := ne_of_gt hMpos
      have hpow_ne : ((N : ℝ) ^ (r - 1)) ≠ 0 := ne_of_gt hpow_pos
      by_cases hsign : 0 ≤ ψ a
      · by_cases hxa : x = a
        · subst hxa
          simp only [hsign, ite_true, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
            abs_of_nonneg hsign]
          field_simp [hMne, hpow_ne]
        · simp [hsign, hxa]
      · by_cases hxa : x = a
        · subst hxa
          simp only [hsign, ite_false, ite_true, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, mul_one, abs_of_neg (lt_of_not_ge hsign)]
          field_simp [hMne, hpow_ne]
        · simp [hsign, hxa]
    simp_rw [hterm]
    simp

/-- Gauge dual norm `‖ψ‖* = inf { M ≥ 0 : ψ ∈ M • blk2_symPhi }`. -/
private def blk2_dualNorm (r N : ℕ) [NeZero N] (ψ : ZMod N → ℝ) : ℝ :=
  sInf { M : ℝ | 0 ≤ M ∧ ψ ∈ M • blk2_symPhi r N }

/-- The admissible radius set `{ M ≥ 0 : ψ ∈ M • blk2_symPhi }` is closed in `ℝ`. -/
private theorem blk2_isClosed_dualNorm_set (ψ : ZMod N → ℝ) :
    IsClosed { M : ℝ | 0 ≤ M ∧ ψ ∈ M • blk2_symPhi r N } := by
  rw [← isSeqClosed_iff_isClosed]
  intro u M hu hlim
  have hM0 : 0 ≤ M := ge_of_tendsto' hlim (fun n => (hu n).1)
  have hθ_ex : ∀ n, ∃ θ ∈ blk2_symPhi r N, u n • θ = ψ := fun n => (hu n).2
  choose θ hθ_mem hθ_eq using hθ_ex
  obtain ⟨θ₀, hθ₀_mem, φ, hφ_mono, hφ_lim⟩ := (blk2_isCompact_symPhi (r := r) (N := N)).tendsto_subseq hθ_mem
  have hu_sub : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds M) :=
    hlim.comp hφ_mono.tendsto_atTop
  have hprod_lim : Filter.Tendsto (fun n => (u (φ n)) • (θ (φ n))) Filter.atTop (nhds (M • θ₀)) :=
    hu_sub.smul hφ_lim
  have hconst : (fun n => (u (φ n)) • (θ (φ n))) = fun _ => ψ := by
    ext n x
    exact congrFun (hθ_eq (φ n)) x
  rw [hconst] at hprod_lim
  have hEq : M • θ₀ = ψ := tendsto_nhds_unique hprod_lim tendsto_const_nhds
  exact ⟨hM0, ⟨θ₀, hθ₀_mem, hEq⟩⟩

private theorem blk2_dualNorm_mem (hr : 2 ≤ r) (ψ : ZMod N → ℝ) :
    0 ≤ blk2_dualNorm r N ψ ∧ ψ ∈ (blk2_dualNorm r N ψ) • blk2_symPhi r N :=
  (blk2_isClosed_dualNorm_set ψ).csInf_mem (blk2_exists_mem_smul_symPhi hr ψ) ⟨0, fun _ h => h.1⟩

private theorem blk2_dualNorm_nonneg (hr : 2 ≤ r) (ψ : ZMod N → ℝ) : 0 ≤ blk2_dualNorm r N ψ :=
  (blk2_dualNorm_mem hr ψ).1

private theorem blk2_dualNorm_le_of_mem {M : ℝ} (hM : 0 ≤ M) {ψ : ZMod N → ℝ}
    (hψ : ψ ∈ M • blk2_symPhi r N) : blk2_dualNorm r N ψ ≤ M :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hM, hψ⟩

private theorem blk2_dualNorm_one_le (hr : 1 ≤ r) : blk2_dualNorm r N (fun _ => (1 : ℝ)) ≤ 1 :=
  blk2_dualNorm_le_of_mem zero_le_one ⟨fun _ => 1, blk2_one_mem_symPhi hr, by simp⟩

private theorem blk2_dualNorm_zero (hr : 2 ≤ r) : blk2_dualNorm r N (0 : ZMod N → ℝ) = 0 := by
  have hr1 : 1 ≤ r := by omega
  apply le_antisymm
  · exact blk2_dualNorm_le_of_mem le_rfl ⟨0, blk2_zero_mem_symPhi hr1, by simp⟩
  · exact blk2_dualNorm_nonneg hr 0

private theorem blk2_dualNorm_mul_le (hr : 2 ≤ r) (ψ₁ ψ₂ : ZMod N → ℝ) :
    blk2_dualNorm r N (ψ₁ * ψ₂) ≤ blk2_dualNorm r N ψ₁ * blk2_dualNorm r N ψ₂ := by
  have hr1 : 1 ≤ r := by omega
  rcases blk2_dualNorm_mem hr ψ₁ with ⟨h1, θ₁, hθ₁, heq₁⟩
  rcases blk2_dualNorm_mem hr ψ₂ with ⟨h2, θ₂, hθ₂, heq₂⟩
  change blk2_dualNorm r N ψ₁ • θ₁ = ψ₁ at heq₁
  change blk2_dualNorm r N ψ₂ • θ₂ = ψ₂ at heq₂
  refine blk2_dualNorm_le_of_mem (mul_nonneg h1 h2) ⟨θ₁ * θ₂, blk2_symPhi_mul_mem hr1 hθ₁ hθ₂, ?_⟩
  change (blk2_dualNorm r N ψ₁ * blk2_dualNorm r N ψ₂) • (θ₁ * θ₂) = ψ₁ * ψ₂
  ext x
  have e1 := congrFun heq₁ x
  have e2 := congrFun heq₂ x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at e1 e2 ⊢
  rw [← e1, ← e2]
  ring

private theorem blk2_dualNorm_pow_le (hr : 2 ≤ r) (ψ : ZMod N → ℝ) (n : ℕ) :
    blk2_dualNorm r N (fun x => (ψ x) ^ n) ≤ (blk2_dualNorm r N ψ) ^ n := by
  have hr1 : 1 ≤ r := by omega
  induction n with
  | zero =>
    simpa [pow_zero] using blk2_dualNorm_one_le (r := r) (N := N) hr1
  | succ m ih =>
    have heq : (fun x => (ψ x) ^ (m + 1)) = (fun x => (ψ x) ^ m) * ψ := by
      ext x; simp [pow_succ]
    rw [heq, pow_succ]
    exact le_trans (blk2_dualNorm_mul_le hr _ ψ)
      (mul_le_mul_of_nonneg_right ih (blk2_dualNorm_nonneg hr ψ))

private theorem blk2_dualNorm_smul_le (hr : 2 ≤ r) (c : ℝ) (ψ : ZMod N → ℝ) :
    blk2_dualNorm r N (c • ψ) ≤ |c| * blk2_dualNorm r N ψ := by
  rcases blk2_dualNorm_mem hr ψ with ⟨hM, θ, hθ, heq⟩
  change blk2_dualNorm r N ψ • θ = ψ at heq
  refine blk2_dualNorm_le_of_mem (mul_nonneg (abs_nonneg c) hM) ?_
  by_cases hc : 0 ≤ c
  · refine ⟨θ, hθ, ?_⟩
    change (|c| * blk2_dualNorm r N ψ) • θ = c • ψ
    rw [abs_of_nonneg hc, mul_smul, heq]
  · refine ⟨-θ, blk2_neg_mem_symPhi hθ, ?_⟩
    change (|c| * blk2_dualNorm r N ψ) • (-θ) = c • ψ
    rw [abs_of_neg (lt_of_not_ge hc), smul_neg, neg_mul, neg_smul, neg_neg, mul_smul, heq]

private theorem blk2_dualNorm_add_le (hr : 2 ≤ r) (ψ₁ ψ₂ : ZMod N → ℝ) :
    blk2_dualNorm r N (ψ₁ + ψ₂) ≤ blk2_dualNorm r N ψ₁ + blk2_dualNorm r N ψ₂ := by
  rcases blk2_dualNorm_mem hr ψ₁ with ⟨h1, θ₁, hθ₁, heq₁⟩
  rcases blk2_dualNorm_mem hr ψ₂ with ⟨h2, θ₂, hθ₂, heq₂⟩
  set M₁ := blk2_dualNorm r N ψ₁
  set M₂ := blk2_dualNorm r N ψ₂
  change M₁ • θ₁ = ψ₁ at heq₁
  change M₂ • θ₂ = ψ₂ at heq₂
  by_cases hsum0 : M₁ + M₂ = 0
  · have hM1 : M₁ = 0 := by linarith
    have hM2 : M₂ = 0 := by linarith
    have hψ1 : ψ₁ = 0 := by rw [← heq₁, hM1, zero_smul]
    have hψ2 : ψ₂ = 0 := by rw [← heq₂, hM2, zero_smul]
    rw [hψ1, hψ2, add_zero, hsum0, blk2_dualNorm_zero hr]
  · have hpos : 0 < M₁ + M₂ := lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm hsum0)
    have hθ_mem : ((M₁ / (M₁ + M₂)) • θ₁ + (M₂ / (M₁ + M₂)) • θ₂) ∈ blk2_symPhi r N :=
      blk2_convex_symPhi hθ₁ hθ₂ (div_nonneg h1 (le_of_lt hpos)) (div_nonneg h2 (le_of_lt hpos))
        (by rw [← add_div, div_self (ne_of_gt hpos)])
    refine blk2_dualNorm_le_of_mem (le_of_lt hpos) ⟨_, hθ_mem, ?_⟩
    change (M₁ + M₂) • ((M₁ / (M₁ + M₂)) • θ₁ + (M₂ / (M₁ + M₂)) • θ₂) = ψ₁ + ψ₂
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hpos),
      mul_div_cancel₀ _ (ne_of_gt hpos), heq₁, heq₂]

private theorem blk2_dualNorm_sum_le (hr : 2 ≤ r) {ι : Type*} (s : Finset ι) (f : ι → ZMod N → ℝ) :
    blk2_dualNorm r N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, blk2_dualNorm r N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blk2_dualNorm_zero hr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (blk2_dualNorm_add_le hr _ _) (add_le_add le_rfl ih)

private theorem blk2_abs_le_dualNorm (hr : 2 ≤ r) (ψ : ZMod N → ℝ) (x : ZMod N) :
    |ψ x| ≤ blk2_dualNorm r N ψ := by
  have hr1 : 1 ≤ r := by omega
  rcases blk2_dualNorm_mem hr ψ with ⟨hM, θ, hθ, heq⟩
  change blk2_dualNorm r N ψ • θ = ψ at heq
  have hx : ψ x = blk2_dualNorm r N ψ * θ x := by
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun heq x).symm
  rw [hx, abs_mul, abs_of_nonneg hM]
  calc blk2_dualNorm r N ψ * |θ x|
      ≤ blk2_dualNorm r N ψ * 1 := mul_le_mul_of_nonneg_left (blk2_abs_le_one_of_mem_symPhi hr1 hθ x) hM
    _ = blk2_dualNorm r N ψ := mul_one _

private theorem blk2_abs_innerG_le_dualNorm_mul_cutNorm (hr : 2 ≤ r) (f ψ : ZMod N → ℝ) :
    |blk2_innerG f ψ| ≤ blk2_dualNorm r N ψ * blk2_cutNorm r N f := by
  rcases blk2_dualNorm_mem hr ψ with ⟨hM, θ, hθ, heq⟩
  change blk2_dualNorm r N ψ • θ = ψ at heq
  have hinner : blk2_innerG f ψ = blk2_dualNorm r N ψ * blk2_innerG f θ := by
    conv_lhs => rw [← heq]
    exact blk2_innerG_smul_right _ _ _
  rw [hinner, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (blk2_abs_innerG_le_cutNorm_of_mem_symPhi hθ) hM

/-- Polynomial composition bound under the gauge dual norm. -/
private theorem blk2_dualNorm_poly_comp_le (hr : 2 ≤ r) (P : ℝ[X]) (ψ : ZMod N → ℝ) :
    blk2_dualNorm r N (fun x => P.eval (ψ x)) ≤
      ∑ i ∈ P.support, |P.coeff i| * (blk2_dualNorm r N ψ) ^ i := by
  have hfn : (fun x => P.eval (ψ x)) =
      ∑ i ∈ P.support, (P.coeff i) • (fun x => (ψ x) ^ i) := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [smul_eq_mul]
  rw [hfn]
  refine le_trans (blk2_dualNorm_sum_le hr P.support _) (Finset.sum_le_sum (fun i _ => ?_))
  exact le_trans (blk2_dualNorm_smul_le hr (P.coeff i) _)
    (mul_le_mul_of_nonneg_left (blk2_dualNorm_pow_le hr ψ i) (abs_nonneg _))

/-- Bipolar inequality via `geometric_hahn_banach_closed_point`:
if `blk2_innerG h ψ ≤ M` for all `h` with `blk2_cutNorm h ≤ 1`, then `blk2_dualNorm ψ ≤ M`. -/
private theorem blk2_dualNorm_le_of_forall_cutNorm (hr : 2 ≤ r) {ψ : ZMod N → ℝ} {M : ℝ}
    (hMpos : 0 < M)
    (hbound : ∀ h : ZMod N → ℝ, blk2_cutNorm r N h ≤ 1 → blk2_innerG h ψ ≤ M) :
    blk2_dualNorm r N ψ ≤ M := by
  have hr1 : 1 ≤ r := by omega
  apply blk2_dualNorm_le_of_mem (le_of_lt hMpos)
  by_contra hnot
  have hconv : Convex ℝ (M • blk2_symPhi r N) := (blk2_convex_symPhi (r := r) (N := N)).smul M
  have hcomp : IsCompact (M • blk2_symPhi r N) := (blk2_isCompact_symPhi (r := r) (N := N)).smul M
  have hclosed : IsClosed (M • blk2_symPhi r N) := hcomp.isClosed
  obtain ⟨L, u, hLu, huψ⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  obtain ⟨h, hL⟩ := blk2_strongDual_eq_innerG L
  have h0mem : (0 : ZMod N → ℝ) ∈ M • blk2_symPhi r N := ⟨0, blk2_zero_mem_symPhi hr1, by simp⟩
  have hu_pos : 0 < u := by
    have h0 := hLu 0 h0mem
    simpa [map_zero] using h0
  have hcut : blk2_cutNorm r N h ≤ u / M := by
    rw [blk2_cutNorm_le_iff]
    intro A
    have hpos_mem : M • blk2_basicConv r N A ∈ M • blk2_symPhi r N :=
      ⟨blk2_basicConv r N A, blk2_Phi_subset_symPhi (subset_convexHull ℝ _ (blk2_basicConv_mem_basicFinset A)), rfl⟩
    have hneg_mem : M • (-blk2_basicConv r N A) ∈ M • blk2_symPhi r N :=
      ⟨-blk2_basicConv r N A, blk2_neg_mem_symPhi
        (blk2_Phi_subset_symPhi (subset_convexHull ℝ _ (blk2_basicConv_mem_basicFinset A))), rfl⟩
    have h1 : M * blk2_innerG h (blk2_basicConv r N A) < u := by
      have := hLu _ hpos_mem
      rw [hL, blk2_innerG_smul_left, blk2_innerG_comm] at this
      exact this
    have h2 : -(M * blk2_innerG h (blk2_basicConv r N A)) < u := by
      have := hLu _ hneg_mem
      rw [hL, blk2_innerG_smul_left, blk2_innerG_neg_left, blk2_innerG_comm] at this
      linarith
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀' hMpos]
      linarith
    · rw [le_div_iff₀' hMpos]
      linarith
  let h' : ZMod N → ℝ := (M / u) • h
  have hcut' : blk2_cutNorm r N h' ≤ 1 := by
    rw [blk2_cutNorm_smul, abs_of_pos (div_pos hMpos hu_pos)]
    calc (M / u) * blk2_cutNorm r N h
        ≤ (M / u) * (u / M) := mul_le_mul_of_nonneg_left hcut (le_of_lt (div_pos hMpos hu_pos))
      _ = 1 := by field_simp [ne_of_gt hMpos, ne_of_gt hu_pos]
  have hleM : blk2_innerG h' ψ ≤ M := hbound h' hcut'
  rw [blk2_innerG_smul_left] at hleM
  have hLψ : u < blk2_innerG h ψ := by
    rw [blk2_innerG_comm, ← hL]
    exact huψ
  have hmul : (M / u) * u < (M / u) * blk2_innerG h ψ :=
    mul_lt_mul_of_pos_left hLψ (div_pos hMpos hu_pos)
  have hMu : (M / u) * u = M := div_mul_cancel₀ M (ne_of_gt hu_pos)
  linarith

end blk2_DualNormAndBipolar

section blk2_DenseModel

/-- Core Dense Model Theorem for `0 < ε ≤ 1/10`, with `η > 0` depending only on `ε`. -/
private theorem blk2_dense_model_small {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 10) :
    ∃ η : ℝ, 0 < η ∧ ∀ (r N : ℕ) [NeZero N], 2 ≤ r →
      ∀ ν f : ZMod N → ℝ,
        (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        blk2_cutNorm r N (ν - fun _ => 1) ≤ η →
        ∃ ftilde : ZMod N → ℝ,
          (∀ x, 0 ≤ ftilde x ∧ ftilde x ≤ 1) ∧ blk2_cutNorm r N (f - ftilde) ≤ ε := by
  have hMpos : 0 < 2 / ε := div_pos (by norm_num) hε
  -- Weierstrass approximation of `t ↦ max t 0` on `[-2/ε, 2/ε]` to accuracy `ε / 8`
  have hcont : ContinuousOn (fun t : ℝ => max t 0) (Set.Icc (-(2 / ε)) (2 / ε)) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn
    (-(2 / ε)) (2 / ε) (fun t : ℝ => max t 0) hcont (ε / 8) (by linarith)
  let R : ℝ := 1 + ∑ i ∈ P.support, |P.coeff i| * (2 / ε) ^ i
  have hRpos : 0 < R := by
    have hsum_nn : 0 ≤ ∑ i ∈ P.support, |P.coeff i| * (2 / ε) ^ i :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hMpos) _))
    linarith
  let η : ℝ := min (ε / (8 * R)) (1 / 2)
  have hηpos : 0 < η := lt_min (div_pos hε (by positivity)) (by norm_num)
  refine ⟨η, hηpos, ?_⟩
  intro r N _ hr ν f hf hν_cut
  have hr1 : 1 ≤ r := by omega
  have hν_nn : ∀ x, 0 ≤ ν x := fun x => le_trans (hf x).1 (hf x).2
  -- Step 1: `blk2_expG ν ≤ 3 / 2` from `blk2_cutNorm (ν - 1) ≤ η ≤ 1 / 2`
  have hexpν : blk2_expG ν ≤ 3 / 2 := by
    have h1 : |blk2_innerG (ν - fun _ => 1) (fun _ => 1)| ≤ blk2_cutNorm r N (ν - fun _ => 1) :=
      blk2_abs_innerG_le_cutNorm_of_mem_symPhi (blk2_one_mem_symPhi hr1)
    have h2 : blk2_innerG (ν - fun _ => 1) (fun _ => 1) = blk2_expG ν - 1 := by
      rw [blk2_innerG_sub_left, blk2_innerG_one_right, blk2_innerG_one_right, blk2_expG_const]
    rw [h2] at h1
    have hη_half : η ≤ 1 / 2 := min_le_right _ _
    have hle : blk2_expG ν - 1 ≤ η := le_trans (le_abs_self _) (le_trans h1 hν_cut)
    linarith
  -- Step 2: Define compact convex `K₁` and closed convex `K₂`
  let K₁ : Set (ZMod N → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (1 + ε / 2))
  let K₂ : Set (ZMod N → ℝ) := { h : ZMod N → ℝ | blk2_cutNorm r N h ≤ ε / 2 }
  have hK₁_conv : Convex ℝ K₁ := convex_pi (fun _ _ => convex_Icc _ _)
  have hK₁_comp : IsCompact K₁ := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hK₂_conv : Convex ℝ K₂ := by
    intro h₁ hh₁ h₂ hh₂ a b ha hb hab
    change blk2_cutNorm r N (a • h₁ + b • h₂) ≤ ε / 2
    calc blk2_cutNorm r N (a • h₁ + b • h₂)
        ≤ blk2_cutNorm r N (a • h₁) + blk2_cutNorm r N (b • h₂) := blk2_cutNorm_add_le _ _
      _ = |a| * blk2_cutNorm r N h₁ + |b| * blk2_cutNorm r N h₂ := by rw [blk2_cutNorm_smul, blk2_cutNorm_smul]
      _ = a * blk2_cutNorm r N h₁ + b * blk2_cutNorm r N h₂ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (ε / 2) + b * (ε / 2) := add_le_add
          (mul_le_mul_of_nonneg_left hh₁ ha) (mul_le_mul_of_nonneg_left hh₂ hb)
      _ = ε / 2 := by rw [← add_mul, hab, one_mul]
  have hK₂_closed : IsClosed K₂ := by
    have hEq : K₂ = ⋂ A : Fin r → Finset (Fin r → ZMod N),
        { h : ZMod N → ℝ | |blk2_innerG h (blk2_basicConv r N A)| ≤ ε / 2 } := by
      ext h
      simp only [K₂, Set.mem_ofPred_eq, Set.mem_iInter, blk2_cutNorm_le_iff]
    rw [hEq]
    refine isClosed_iInter (fun A => ?_)
    exact isClosed_Iic.preimage (blk2_innerG_continuous_left (blk2_basicConv r N A)).abs
  have hK_conv : Convex ℝ (K₁ + K₂) := hK₁_conv.add hK₂_conv
  have hK_closed : IsClosed (K₁ + K₂) := hK₂_closed.add_left_of_isCompact hK₁_comp
  -- Step 3: Show `f ∈ K₁ + K₂` by Hahn-Banach separation + Weierstrass
  have hf_mem : f ∈ K₁ + K₂ := by
    by_contra hf_not
    obtain ⟨L, u, hLu, huf⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hf_not
    obtain ⟨ψ₀, hL⟩ := blk2_strongDual_eq_innerG L
    have h0K₁ : (0 : ZMod N → ℝ) ∈ K₁ := fun x _ => by
      simp only [Pi.zero_apply, Set.mem_Icc]
      exact ⟨le_rfl, by linarith⟩
    have h0K₂ : (0 : ZMod N → ℝ) ∈ K₂ := by
      change blk2_cutNorm r N 0 ≤ ε / 2
      rw [blk2_cutNorm_zero]
      linarith
    have h0K : (0 : ZMod N → ℝ) ∈ K₁ + K₂ := ⟨0, h0K₁, 0, h0K₂, by simp⟩
    have hu_pos : 0 < u := by
      have h0 := hLu 0 h0K
      simpa [map_zero] using h0
    let ψ : ZMod N → ℝ := u⁻¹ • ψ₀
    have hinner_K : ∀ z ∈ K₁ + K₂, blk2_innerG z ψ ≤ 1 := by
      intro z hz
      have hLz : blk2_innerG z ψ₀ < u := by simpa [hL z] using hLu z hz
      rw [blk2_innerG_smul_right, inv_mul_eq_div]
      exact le_of_lt ((div_lt_one hu_pos).mpr hLz)
    have hinner_f : 1 < blk2_innerG f ψ := by
      have hLf : u < blk2_innerG f ψ₀ := by simpa [hL f] using huf
      rw [blk2_innerG_smul_right, inv_mul_eq_div]
      exact (one_lt_div hu_pos).mpr hLf
    -- Step 3a: `blk2_expG (max ψ 0) ≤ (1 + ε / 2)⁻¹` from `g₀ = (1 + ε/2) * 1_{ψ ≥ 0} ∈ K₁`
    let g₀ : ZMod N → ℝ := fun x => if 0 ≤ ψ x then 1 + ε / 2 else 0
    have hg₀_K₁ : g₀ ∈ K₁ := by
      intro x _
      dsimp [g₀]
      split_ifs
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨le_rfl, by linarith⟩
    have hg₀_K : g₀ ∈ K₁ + K₂ := ⟨g₀, hg₀_K₁, 0, h0K₂, by simp⟩
    have hg₀_le : blk2_innerG g₀ ψ ≤ 1 := hinner_K g₀ hg₀_K
    have hg₀_eq : blk2_innerG g₀ ψ = (1 + ε / 2) * blk2_expG (fun x => max (ψ x) 0) := by
      unfold blk2_innerG blk2_expG
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [g₀]
      split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero]
    have hexp_pos : blk2_expG (fun x => max (ψ x) 0) ≤ 1 / (1 + ε / 2) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 2)]
      linarith [hg₀_le, hg₀_eq]
    -- Step 3b: `blk2_dualNorm ψ ≤ 2 / ε` via Bipolar Lemma from `K₂`
    have hdual_le : blk2_dualNorm r N ψ ≤ 2 / ε := by
      refine blk2_dualNorm_le_of_forall_cutNorm hr hMpos (fun h hh => ?_)
      have hscaled_K₂ : (ε / 2) • h ∈ K₂ := by
        change blk2_cutNorm r N ((ε / 2) • h) ≤ ε / 2
        rw [blk2_cutNorm_smul, abs_of_pos (by linarith)]
        calc (ε / 2) * blk2_cutNorm r N h ≤ (ε / 2) * 1 :=
              mul_le_mul_of_nonneg_left hh (by linarith)
          _ = ε / 2 := mul_one _
      have hscaled_K : (ε / 2) • h ∈ K₁ + K₂ := ⟨0, h0K₁, (ε / 2) • h, hscaled_K₂, by simp⟩
      have hle1 : blk2_innerG ((ε / 2) • h) ψ ≤ 1 := hinner_K _ hscaled_K
      rw [blk2_innerG_smul_left] at hle1
      rw [le_div_iff₀ hε]
      linarith
    -- Step 3c: `|ψ x| ≤ 2 / ε` and polynomial error `|P(ψ x) - max(ψ x, 0)| < ε / 8`
    have hP_near : ∀ x : ZMod N, |P.eval (ψ x) - max (ψ x) 0| < ε / 8 := by
      intro x
      have hx_abs : |ψ x| ≤ 2 / ε := le_trans (blk2_abs_le_dualNorm hr ψ x) hdual_le
      exact hP (ψ x) (abs_le.mp hx_abs)
    -- Step 3d: `|blk2_innerG (ν - 1) (P ∘ ψ)| ≤ ε / 8`
    have hP_dual : blk2_dualNorm r N (fun x => P.eval (ψ x)) ≤ R := by
      calc blk2_dualNorm r N (fun x => P.eval (ψ x))
          ≤ ∑ i ∈ P.support, |P.coeff i| * (blk2_dualNorm r N ψ) ^ i :=
            blk2_dualNorm_poly_comp_le hr P ψ
        _ ≤ ∑ i ∈ P.support, |P.coeff i| * (2 / ε) ^ i :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (blk2_dualNorm_nonneg hr ψ) hdual_le i) (abs_nonneg _))
        _ ≤ R := by dsimp [R]; linarith
    have hP_corr : |blk2_innerG (ν - fun _ => 1) (fun x => P.eval (ψ x))| ≤ ε / 8 := by
      have hη_R : η ≤ ε / (8 * R) := min_le_left _ _
      calc |blk2_innerG (ν - fun _ => 1) (fun x => P.eval (ψ x))|
          ≤ blk2_dualNorm r N (fun x => P.eval (ψ x)) * blk2_cutNorm r N (ν - fun _ => 1) :=
            blk2_abs_innerG_le_dualNorm_mul_cutNorm hr _ _
        _ ≤ R * η := mul_le_mul hP_dual hν_cut (blk2_cutNorm_nonneg _) (le_of_lt hRpos)
        _ ≤ R * (ε / (8 * R)) := mul_le_mul_of_nonneg_left hη_R (le_of_lt hRpos)
        _ = ε / 8 := by field_simp [ne_of_gt hRpos]
    -- Step 3e: Derive `blk2_innerG f ψ ≤ 1`, contradicting `1 < blk2_innerG f ψ`
    have hstep1 : blk2_innerG f ψ ≤ blk2_innerG ν (fun x => max (ψ x) 0) :=
      le_trans (blk2_innerG_le_innerG (fun x => (hf x).1) (fun x => le_max_left (ψ x) 0))
        (blk2_innerG_le_innerG_left (fun x => (hf x).2) (fun x => le_max_right (ψ x) 0))
    have hstep2 : blk2_innerG ν (fun x => max (ψ x) 0) ≤
        blk2_innerG ν (fun x => P.eval (ψ x)) + (ε / 8) * blk2_expG ν := by
      have hpt : ∀ x, max (ψ x) 0 ≤ P.eval (ψ x) + ε / 8 := by
        intro x
        have := (abs_lt.mp (hP_near x)).1
        linarith
      have h1 := blk2_innerG_le_innerG hν_nn hpt
      have h2 : blk2_innerG ν (fun x => P.eval (ψ x) + ε / 8) =
          blk2_innerG ν (fun x => P.eval (ψ x)) + (ε / 8) * blk2_expG ν := by
        have hsum : (fun x => P.eval (ψ x) + ε / 8) =
            (fun x => P.eval (ψ x)) + (ε / 8) • (fun _ => (1 : ℝ)) := by
          ext x; simp
        rw [hsum, blk2_innerG_add_right, blk2_innerG_smul_right, blk2_innerG_one_right]
      linarith
    have hstep3 : blk2_innerG ν (fun x => P.eval (ψ x)) =
        blk2_expG (fun x => P.eval (ψ x)) + blk2_innerG (ν - fun _ => 1) (fun x => P.eval (ψ x)) := by
      rw [blk2_innerG_sub_left, blk2_innerG_one_left]
      ring
    have hstep4 : blk2_expG (fun x => P.eval (ψ x)) ≤ blk2_expG (fun x => max (ψ x) 0) + ε / 8 := by
      have hpt : ∀ x, P.eval (ψ x) ≤ max (ψ x) 0 + ε / 8 := by
        intro x
        have := (abs_lt.mp (hP_near x)).2
        linarith
      have h1 := blk2_expG_le_expG hpt
      have h2 : blk2_expG (fun x => max (ψ x) 0 + ε / 8) =
          blk2_expG (fun x => max (ψ x) 0) + ε / 8 := by
        have hsum : (fun x => max (ψ x) 0 + ε / 8) =
            (fun x => max (ψ x) 0) + (fun _ => ε / 8) := rfl
        rw [hsum, blk2_expG_add, blk2_expG_const]
      linarith
    have hcorr_le : blk2_innerG (ν - fun _ => 1) (fun x => P.eval (ψ x)) ≤ ε / 8 :=
      le_trans (le_abs_self _) hP_corr
    have hinner_ub : blk2_innerG f ψ ≤ 1 / (1 + ε / 2) + (7 / 16) * ε := by
      have hmul : (ε / 8) * blk2_expG ν ≤ (ε / 8) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hexpν (by linarith)
      linarith
    have hle1 : 1 / (1 + ε / 2) + (7 / 16) * ε ≤ 1 := by
      have hden : (0 : ℝ) < 1 + ε / 2 := by linarith
      rw [div_add' _ _ _ (ne_of_gt hden), div_le_one hden]
      nlinarith
    linarith
  -- Step 4: Rescale `g ∈ K₁` to `ftilde = (1 + ε / 2)⁻¹ • g ∈ [0, 1]`
  rcases hf_mem with ⟨g, hg, h, hh, hf_eq⟩
  let ftilde : ZMod N → ℝ := (1 + ε / 2)⁻¹ • g
  refine ⟨ftilde, ?_, ?_⟩
  · intro x
    have hgx := hg x (Set.mem_univ x)
    have hden : (0 : ℝ) < 1 + ε / 2 := by linarith
    constructor
    · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hden)) hgx.1
    · dsimp only [ftilde]
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hden, mul_one]
      exact hgx.2
  · have hdiff : f - ftilde = h + (g - ftilde) := by
      ext x
      have hx := congrFun hf_eq x
      simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
      linarith
    have hgf_cut : blk2_cutNorm r N (g - ftilde) ≤ ε / 2 := by
      rw [blk2_cutNorm_le_iff]
      intro A
      have hpt : ∀ x, 0 ≤ (g - ftilde) x ∧ (g - ftilde) x ≤ ε / 2 := by
        intro x
        have hgx := hg x (Set.mem_univ x)
        have hden : (0 : ℝ) < 1 + ε / 2 := by linarith
        have heq : (g - ftilde) x = ((ε / 2) / (1 + ε / 2)) * g x := by
          simp only [Pi.sub_apply, ftilde, Pi.smul_apply, smul_eq_mul]
          field_simp [ne_of_gt hden]
          ring
        rw [heq]
        constructor
        · exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hden)) hgx.1
        · calc ((ε / 2) / (1 + ε / 2)) * g x
              ≤ ((ε / 2) / (1 + ε / 2)) * (1 + ε / 2) :=
                mul_le_mul_of_nonneg_left hgx.2 (div_nonneg (by linarith) (le_of_lt hden))
            _ = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hden)
      have h0 : 0 ≤ blk2_innerG (g - ftilde) (blk2_basicConv r N A) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        exact div_nonneg (Finset.sum_nonneg (fun x _ =>
          mul_nonneg (hpt x).1 (blk2_basicConv_bounds hr1 A x).1)) (le_of_lt hNpos)
      rw [abs_of_nonneg h0]
      calc blk2_innerG (g - ftilde) (blk2_basicConv r N A)
          ≤ blk2_innerG (g - ftilde) (fun _ => 1) :=
            blk2_innerG_le_innerG (fun x => (hpt x).1) (fun x => (blk2_basicConv_bounds hr1 A x).2)
        _ = blk2_expG (g - ftilde) := blk2_innerG_one_right _
        _ ≤ blk2_expG (fun _ => ε / 2) := blk2_expG_le_expG (fun x => (hpt x).2)
        _ = ε / 2 := blk2_expG_const _
    rw [hdiff]
    calc blk2_cutNorm r N (h + (g - ftilde))
        ≤ blk2_cutNorm r N h + blk2_cutNorm r N (g - ftilde) := blk2_cutNorm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hh hgf_cut
      _ = ε := by ring

/-- Conlon-Fox-Zhao / Gowers Dense Model Theorem for any `ε > 0`, `r ≥ 2`, and `ZMod N` (`N ≥ 1`). -/
private theorem blk2_dense_model_theorem {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (r N : ℕ) [NeZero N], 2 ≤ r →
      ∀ ν f : ZMod N → ℝ,
        (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        blk2_cutNorm r N (ν - fun _ => 1) ≤ η →
        ∃ ftilde : ZMod N → ℝ,
          (∀ x, 0 ≤ ftilde x ∧ ftilde x ≤ 1) ∧ blk2_cutNorm r N (f - ftilde) ≤ ε := by
  let ε₀ : ℝ := min ε (1 / 10)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ 1 / 10 := min_le_right _ _
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨η, hη, hmain⟩ := blk2_dense_model_small hε₀_pos hε₀_le
  refine ⟨η, hη, ?_⟩
  intro r N _ hr ν f hf hν
  obtain ⟨ftilde, hft_b, hft_cut⟩ := hmain r N hr ν f hf hν
  exact ⟨ftilde, hft_b, le_trans hft_cut hε₀_le_ε⟩

end blk2_DenseModel

section blk2_Adapter

private theorem blk2_cutCorr_eq_innerG_genConv {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    (f : ZMod N → ℝ) (u : Fin r → (Fin r → ZMod N) → ℝ) (hu : ∀ i, IndepOf i (u i)) :
    cutCorr r N f u = blk2_innerG f (blk2_genConv r N u) := by
  rw [blk2_innerG_genConv hr]
  unfold cutCorr
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact hu i y (Function.update y i 0) (fun j hj => by simp [hj])

private theorem blk2_cutNorm_le_of_cutSmall {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    {f : ZMod N → ℝ} {ε : ℝ} (h : CutSmall r N f ε) :
    blk2_cutNorm r N f ≤ ε := by
  rw [blk2_cutNorm_le_iff]
  intro A
  let u : Fin r → (Fin r → ZMod N) → ℝ := fun i y => blk2_indFn (A i) (Function.update y i 0)
  have hu : CutTest r u := by
    refine ⟨fun i y => ?_, fun i x y hxy => ?_⟩
    · dsimp only [u, blk2_indFn]
      split_ifs <;> norm_num
    · have hupd : Function.update x i 0 = Function.update y i 0 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, hxy j hj]
      simp only [u, hupd]
  have heq : blk2_innerG f (blk2_basicConv r N A) = cutCorr r N f u := by
    rw [blk2_basicConv, blk2_innerG_genConv hr]
    rfl
  rw [heq]
  exact h u hu

private theorem blk2_cutSmall_of_cutNorm_le {r N : ℕ} [NeZero N] (hr : 1 ≤ r)
    {f : ZMod N → ℝ} {ε : ℝ} (h : blk2_cutNorm r N f ≤ ε) :
    CutSmall r N f ε := by
  intro u hu
  rw [blk2_cutCorr_eq_innerG_genConv hr f u hu.2]
  exact le_trans (blk2_abs_innerG_genConv_le_cutNorm f u hu.1) h

end blk2_Adapter

end blk2_Internal

/-- Dense model theorem for the arithmetic cut norm (Zhao; Conlon, Fox and Zhao Theorem 5.1). -/
theorem dense_model (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ (N : ℕ) [NeZero N] (ν f : ZMod N → ℝ),
      CutSmall r N (fun x => ν x - 1) ε' → (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
        ∃ f' : ZMod N → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) ∧
          CutSmall r N (fun x => f x - f' x) ε := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨η, hη, hmain⟩ := blk2_dense_model_theorem hε
  refine ⟨η, hη, fun N _ ν f hν hf => ?_⟩
  have hν_cut : blk2_cutNorm r N (ν - fun _ => 1) ≤ η :=
    blk2_cutNorm_le_of_cutSmall hr1 hν
  obtain ⟨f', hf'_b, hf'_cut⟩ := hmain r N hr ν f hf hν_cut
  exact ⟨f', hf'_b, blk2_cutSmall_of_cutNorm_le hr1 hf'_cut⟩

end
end ShortGT
