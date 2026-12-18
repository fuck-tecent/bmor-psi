import Mathlib
import Conjectures.Cuts.Refute3704bd73b4eb10f6f041c1ac.Part4

/-!
Adapted from the Apache-2.0 formalization by Ruonan Li and Chuandong Xu,
Counterexamples to the KNRS Conjecture from Subdivisions of K_4
(arXiv:2612.01621v1, github.com/Yazum/knrs-counterexamples).
-/

-- Module 101: Projects.HG.KNRS.DrawLaw
section KNRSMod101
/-! # Uniform finite draws on a character group -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {M X Y : Type} [AddCommGroup M] [Fintype M]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def drawLaw (f : X → Spatial M) : Law M where
  weight z := (Fintype.card X : ℝ)⁻¹ * ∑ x, if f x = z then (1:ℝ) else 0
  nonneg _ := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => by split <;> simp)
  total := by
    rw [← mul_sum,sum_comm]
    simp [Fintype.card_ne_zero]

theorem drawLaw_coef (f : X → Spatial M) (m : M) :
    coef (drawLaw f) m = (Fintype.card X : ℂ)⁻¹ * ∑ x, f x m := by
  simp only [coef,drawLaw,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum,apply_ite ((↑) : ℝ → ℂ),Complex.ofReal_zero,Complex.ofReal_one,
    mul_assoc,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

theorem drawLaw_add (f : X → Spatial M) (g : Y → Spatial M) (m : M) :
    coef (drawLaw (fun p : X × Y => f p.1 + g p.2)) m =
      coef (drawLaw f) m * coef (drawLaw g) m := by
  simp only [drawLaw_coef,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,
    Fintype.sum_prod_type,AddChar.add_apply,← mul_sum,← sum_mul]
  ring

theorem drawLaw_replicate (f : X → Spatial M) (m : M) (n : ℕ) :
    coef (drawLaw (fun xs : Fin n → X => ∑ i, f (xs i))) m =
      coef (drawLaw f) m ^ n := by
  simp only [drawLaw_coef,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,
    AddChar.sum_apply, mul_pow]
  congr 1
  rw [← Fintype.prod_sum (fun _ : Fin n => fun x => f x m),prod_const,card_univ,
    Fintype.card_fin]

end
end HG.KNRS.Tetra
end KNRSMod101

-- Module 102: Projects.HG.KNRS.QuadraticPair
section KNRSMod102
/-! # Signed quadratic increments on the dual of the symmetric frequency space

Use two independent uniform vectors for each pair. The first pair can be
twisted by a nonsquare. This gives the required sign in every rank, without
a congruence restriction modulo four on the odd characteristic.
-/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

structure Phase (K : Type) [Field K] [Fintype K] where
  odd : (2 : K) ≠ 0
  ψ : AddChar K ℂ
  nontrivial : ψ ≠ 0
  u : K
  twist : quadraticChar K u = -1

omit [Fintype K] in
theorem phase_sum {ι : Type} (s : Finset ι) (f : ι → K) (ψ : AddChar K ℂ) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

namespace Phase

theorem exists_of_odd (h2 : (2 : K) ≠ 0) : Nonempty (Phase K) := by
  have hK : ringChar K ≠ 2 := by
    intro h
    have hz := CharP.cast_eq_zero K (ringChar K)
    rw [h, Nat.cast_ofNat] at hz
    exact h2 hz
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one hK
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero (α := K))
  exact ⟨h2,ψ,fun h => hψ (by rw [h]; rfl),u,hu⟩

variable (φ : Phase K)

def scale (σ : Bool) : K := if σ then -φ.u else -1

theorem scalar (σ : Bool) (a : K) :
    quadSum φ.ψ a * quadSum φ.ψ (a * φ.scale σ) =
      (Fintype.card K : ℂ)^2 *
        (if a ≠ 0 then (sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹ else 1) := by
  have hq : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases ha : a = 0
  · simp [ha,quadSum,pow_two]
  rw [if_pos ha]
  cases σ
  · simp only [scale,Bool.false_eq_true,if_false,mul_neg_one,sign,Complex.ofReal_one,
      opposite_product φ.odd φ.ψ φ.nontrivial ha]
    field_simp
  · have hK : ringChar K ≠ 2 := fun h => φ.odd
      (by simpa only [h,Nat.cast_ofNat] using CharP.cast_eq_zero K (ringChar K))
    rw [show a * φ.scale true = -a * φ.u by simp [scale],
      twisted_product φ.odd hK φ.ψ φ.nontrivial φ.twist ha]
    simp only [sign,if_true,Complex.ofReal_neg,Complex.ofReal_one]
    field_simp

theorem factor {ι : Type} [Fintype ι] (B : Sym K V) {b : Basis ι K V}
    (hb : B.val.IsOrthoᵢ b) (c : K) :
    (∑ x : V, φ.ψ (B.val x x * c)) = ∏ i, quadSum φ.ψ (B.val (b i) (b i) * c) := by
  unfold quadSum
  rw [Fintype.prod_sum (fun i x => φ.ψ (B.val (b i) (b i) * c * x^2))]
  refine Fintype.sum_equiv b.equivFun.toEquiv _ _ ?_
  intro x
  rw [diagonal_form hb, sum_mul, phase_sum]
  apply prod_congr rfl
  intro i _
  rw [mul_right_comm,LinearEquiv.coe_toEquiv]

def pair (σ : Bool) (z : V × V) : Spatial (Sym K V) where
  toFun B := φ.ψ (B.val z.1 z.1 + B.val z.2 z.2 * φ.scale σ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro A B
    rw [← AddChar.map_add_eq_mul]
    apply congrArg φ.ψ
    simp only [AddSubgroup.coe_add,LinearMap.add_apply]
    ring

theorem pair_coef (σ : Bool) (B : Sym K V) :
    coef (drawLaw (φ.pair σ)) B =
      ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
  letI : Invertible (2:K) := invertibleOfNonzero φ.odd
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (symmetric B)
  have h1 := φ.factor B hb 1
  simp only [mul_one] at h1
  have he : (∑ z : V × V, φ.pair σ z B) =
      (Fintype.card V : ℂ)^2 * ((sign σ : ℂ) * (Fintype.card K : ℂ)⁻¹) ^ rk B := by
    rw [Fintype.sum_prod_type]
    simp only [pair,AddChar.coe_mk,AddChar.map_add_eq_mul,← mul_sum,← sum_mul]
    rw [h1, φ.factor B hb,← prod_mul_distrib]
    simp_rw [φ.scalar]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← prod_filter,
      prod_const,diagonal_rank hb,Module.card_eq_pow_finrank (K := K) (V := V),
      Nat.cast_pow,← pow_mul,← pow_mul,mul_comm 2]
  rw [drawLaw_coef,he,Fintype.card_prod,Nat.cast_mul,← pow_two,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)),one_mul]

end Phase
end
end HG.KNRS.Tetra
end KNRSMod102

-- Module 103: Projects.HG.KNRS.DensityExpansion
section KNRSMod103
/-! # Exact finite density expansion before passing to the field-size limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] (L : Half X)

def sampleProduct (w : Step → PairState) (x : Node → X) :=
  ∏ s : Step, L.joint (w s) (x (src s)) (x (dst s))

def Half.test (w : Step → PairState) :=
  ∑ x : Node → X, L.μ.assignmentMass x * sampleProduct L w x

theorem coordinate_test (w : Link → Step → PairState) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x *
      ∏ γ, sampleProduct L (w γ) (fun v => x v γ)) = ∏ γ, L.test (w γ) := by
  unfold Half.test
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piComm (fun (_ : Node) (_ : Link) => X))
  intro x
  rw [prod_mul_distrib]
  change _ = (∏ γ, L.μ.assignmentMass (fun v => x v γ)) *
    ∏ γ, sampleProduct L (w γ) (fun v => x v γ)
  have he : L.coords.assignmentMass x = ∏ γ, L.μ.assignmentMass (fun v => x v γ) := by
    simp only [FiniteProbability.assignmentMass,Half.coords_weight]
    exact prod_comm
  rw [he]

variable {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ)

def pathProduct (f : Node → Atom F) (x : Node → Link → X) :=
  ∏ s : Step, assembled L P ρ F (f (src s), x (src s)) (f (dst s), x (dst s))

theorem path_expansion (f : Node → Atom F) (x : Node → Link → X) :
    pathProduct L P ρ f x =
      ∑ u, assignmentWeight P ρ f u *
        ∏ γ, sampleProduct L (observed u γ) (fun v => x v γ) := by
  unfold pathProduct
  simp_rw [assembled_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib]
  apply congrArg (assignmentWeight P ρ f u * ·)
  rw [prod_comm]
  rfl

theorem integrated_path (f : Node → Atom F) :
    (∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x) =
    ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  simp_rw [path_expansion,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← coordinate_test L (observed u),mul_sum]
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem density_types :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ x : Node → Link → X, L.coords.assignmentMass x * pathProduct L P ρ f x := by
  unfold finiteDensity
  let Y := (Node → Atom F) × (Node → Link → X)
  let A (y : Y) := (typeLaw P ρ).assignmentMass y.1 *
      (L.coords.assignmentMass y.2 * pathProduct L P ρ y.1 y.2)
  trans ∑ y : Y, A y
  · apply Finset.sum_equiv (Equiv.arrowProdEquivProdArrow Node
      (fun _ => Atom F) (fun _ => Link → X))
    · intro x
      simp only [mem_univ]
    intro x _
    rw [edge_prod]
    simp only [A,mainLaw,FiniteProbability.assignmentMass_prod,Equiv.arrowProdEquivProdArrow,
      Equiv.coe_fn_mk, mul_assoc, pathProduct,edge,SymmetricKernel.edgeValue_mk]
  · rw [Fintype.sum_prod_type]
    simp only [A,mul_sum]

theorem density_expansion :
    finiteDensity graph (mainLaw (F := F) L P ρ) (assembled L P ρ F) =
    ∑ f : Node → Atom F, (typeLaw P ρ).assignmentMass f *
      ∑ u, assignmentWeight P ρ f u * ∏ γ, L.test (observed u γ) := by
  rw [density_types]
  simp_rw [integrated_path]

end
end HG.KNRS.Tetra
end KNRSMod103

-- Module 104: Projects.HG.KNRS.CharacterBalance
section KNRSMod104
/-! # Averaging a frequency assignment tests conservation at every vertex -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

omit [Fintype M] in
theorem char_sum {I : Type} (χ : Spatial M) (f : I → M) (s : Finset I) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [sum_insert h,prod_insert h,AddChar.map_add_eq_mul,ih]

omit [Fintype M] in
theorem char_div (a : Step → M) (v : Node) (χ : Spatial M) :
    χ (divergence a v) =
      (∏ s, if src s = v then χ (a s) else 1) *
      (∏ s, if dst s = v then χ (-(a s)) else 1) := by
  rw [divergence,sub_eq_add_neg,← sum_neg_distrib,AddChar.map_add_eq_mul,char_sum,char_sum]
  simp only [exits,enters,prod_filter]

omit [Fintype M] in
theorem collect_nodes (a : Step → M) (x : Node → Spatial M) :
    (∏ s, x (src s) (a s) * x (dst s) (-(a s))) =
      ∏ v, x v (divergence a v) := by
  simp only [char_div,prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ ?_
  · conv_rhs => rw [prod_comm]
    simp
  · conv_rhs => rw [prod_comm]
    simp

theorem character_mean (m : M) :
    ∑ χ : Spatial M, (uniform.weight χ : ℂ) * χ m = if m = 0 then 1 else 0 :=
  coef_uniform _

theorem average_nodes (a : Step → M) :
    (∑ x : Node → Spatial M, (uniform.assignmentMass x : ℂ) *
      ∏ s, x (src s) (a s) * x (dst s) (-(a s))) = if Conserved a then 1 else 0 := by
  simp only [collect_nodes,assignmentMass,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (χ : Spatial M) => (uniform.weight χ : ℂ) * χ (divergence a v))]
  simp only [character_mean]
  by_cases h : Conserved a
  · rw [if_pos h]
    exact prod_eq_one fun v _ => if_pos (h v)
  · rw [if_neg h]
    unfold Conserved at h
    obtain ⟨v,hv⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ v) (if_neg hv)

end
end HG.KNRS.Tetra
end KNRSMod104

-- Module 105: Projects.HG.KNRS.FourierTest
section KNRSMod105
/-! # The exact pinned frequency sum for all choices of the two half laws -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open FiniteProbability
variable {M : Type} [AddCommGroup M] [Fintype M]

variable (μ : Bool → Law M) (w : Step → PairState)

def spectrum (d : PairState) (m : M) : ℂ :=
  coef (walkLaw μ d.1) m * coef (walkLaw μ d.2) (-m)

theorem walk_product (x : Node → Spatial M) :
    (sampleProduct (walkHalf μ) w x : ℂ) =
      ∑ a : Step → M, (∏ s, spectrum μ (w s) (a s)) *
        ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
  simp only [sampleProduct,Complex.ofReal_prod,Half.joint,walkHalf,overlap_fourier]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  rfl

theorem test_frequency_sum :
    ((walkHalf μ).test w : ℂ) = ∑ a : Step → M,
      if Conserved a then ∏ s, spectrum μ (w s) (a s) else 0 := by
  rw [Half.test,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,walk_product,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∏ s, spectrum μ (w s) (a s)) * ∑ x : Node → Spatial M,
        (uniform.assignmentMass x : ℂ) * ∏ s, x (src s) (a s) * x (dst s) (-(a s)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      exact mul_left_comm _ _ _
    _ = _ := by rw [average_nodes]; split <;> simp

theorem test_pinned :
    ((walkHalf μ).test w : ℂ) =
      ∑ p : Potentials M, ∏ s : Step, spectrum μ (w s) (oriented p s.1) := by
  rw [test_frequency_sum,flow_sum (fun a => ∏ s, spectrum μ (w s) (a s))]
  rfl

end
end HG.KNRS.Tetra
end KNRSMod105

-- Module 106: Projects.HG.KNRS.HalfSpectrum
section KNRSMod106
/-! # Fourier coefficients of the two half layers, including inactive steps -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable [Fintype K] [Fintype V]

namespace Phase
variable (φ : Phase K)

def law (n : ℕ) (σ : Bool) : Law (Sym K V) :=
  drawLaw fun z : (V × V) × (Fin n → V × V) =>
    φ.pair σ z.1 + ∑ i, φ.pair false (z.2 i)

theorem law_coef (n : ℕ) (σ : Bool) (B : Sym K V) :
    coef (φ.law n σ) B =
      (sign σ : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  rw [law, drawLaw_add (φ.pair σ) (fun xs : Fin n → V × V => ∑ i, φ.pair false (xs i)),
    drawLaw_replicate, pair_coef, pair_coef, show sign false = 1 from rfl,
    Complex.ofReal_one, one_mul, mul_pow, pow_mul, pow_right_comm _ (rk B) n, pow_succ,
    mul_pow]
  ring

theorem walk_coef (n : ℕ) (d : Setting) (B : Sym K V) :
    coef (walkLaw (φ.law n) d) B =
      (signal d : ℂ) ^ rk B * ((Fintype.card K : ℂ)⁻¹) ^ ((n+1)*rk B) := by
  cases d with
  | none =>
    by_cases h : B = 0
    · rw [(rk_zero_iff B).mpr h]; simp [walkLaw,coef_uniform,h]
    · simp [walkLaw,coef_uniform,h,signal,zero_pow (show rk B ≠ 0 from mt (rk_zero_iff B).mp h)]
  | some σ => exact φ.law_coef n σ B

theorem spectrum_rank (n : ℕ) (d : PairState) (B : Sym K V) :
    spectrum (φ.law n) d B =
      ((pairSignal d ^ rk B * ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk B) : ℝ) : ℂ) := by
  simp only [spectrum,walk_coef,rk_neg,pairSignal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast,mul_pow, mul_assoc 2, pow_mul _ 2, pow_right_comm _ 2]
  ring

theorem test_rank (n : ℕ) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w =
      ∑ p : Potentials (Sym K V), ∏ s : Step,
        pairSignal (w s) ^ rk (oriented p s.1) *
          ((Fintype.card K : ℝ)⁻¹) ^ (2*(n+1)*rk (oriented p s.1)) := by
  apply Complex.ofReal_injective
  rw [test_pinned,Complex.ofReal_sum]
  simp only [spectrum_rank,Complex.ofReal_prod]

end Phase
end
end HG.KNRS.Tetra
end KNRSMod106

-- Module 107: Projects.HG.KNRS.PathPrice
section KNRSMod107
/-! # Grouping the 24 steps by the six paths of lengths 3, 4 and 5 -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Module LinearMap
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open Four

def proportions : Weights :=
  ⟨3/12,4/12,5/12,by norm_num,by norm_num,by norm_num,by norm_num⟩

def pathMarker (w : Step → PairState) (e : Link) : ℝ :=
  ∏ j : Fin (length e), pairSignal (w ⟨e,j⟩)

theorem path_boundary (w : Step → PairState) (v : Corner) :
    ∏ e ∈ boundary v, pathMarker w e = facial w v := by
  rw [facial,Fintype.prod_sigma,← show univ.filter (· ∈ boundary v) = boundary v by ext; simp,prod_filter]
  apply prod_congr rfl
  intro e _
  by_cases he : e ∈ boundary v <;> simp [he,pathMarker]

theorem path_rank (w : Step → PairState) (k : Distances) :
    ∏ s : Step, pairSignal (w s) ^ k s.1 = monomial (pathMarker w) k := by
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun e _ => prod_pow univ (k e) (fun j => pairSignal (w ⟨e,j⟩))

theorem path_price (n : ℕ) (k : Distances) :
    proportions.exponent (24*(n+1)) k = ((∑ s : Step, 2*(n+1)*k s.1 : ℕ) : ℝ) := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [Weights.exponent]
  simp only [Link,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty]
  change (↑(24*(n+1) : ℕ) : ℝ) *
    (3/12*((k 0:ℝ)+k 1) + 4/12*((k 2:ℝ)+k 3) + 5/12*((k 4:ℝ)+k 5)) =
      ((3*(2*(n+1)*k 0)+(3*(2*(n+1)*k 1)+(4*(2*(n+1)*k 2)+
        (4*(2*(n+1)*k 3)+(5*(2*(n+1)*k 4)+(5*(2*(n+1)*k 5)+0))))) : ℕ) : ℝ)
  push_cast
  ring

theorem Phase.test_four [Fintype K] [Fintype V] (φ : Phase K) (n : ℕ)
    (hd : finrank K V = 24*(n+1)) (w : Step → PairState) :
    (walkHalf (φ.law (V := V) n)).test w = rankSum K V proportions (pathMarker w) := by
  rw [φ.test_rank,rankSum,hd]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,path_price,Real.rpow_natCast,inv_pow,
    div_eq_mul_inv,← path_rank]
  rfl

end
end HG.KNRS.Tetra
end KNRSMod107

-- Module 108: Projects.HG.KNRS.Discrepancy
section KNRSMod108
/-! # A deterministic fourth moment bound for all cuts at once -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section
variable {U : Type} [Fintype U]

def adj (G : SimpleGraph U) (x y : U) : ℝ := if G.Adj x y then 1 else 0

theorem adj_row (G : SimpleGraph U) (x : U) :
    ∑ y, adj G x y = ((G.neighborSet x).ncard : ℝ) := by
  have he : univ.filter (fun y => G.Adj x y) = (G.neighborSet x).toFinset := by
    ext y
    simp
  simp only [adj, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']

theorem adj_square (G : SimpleGraph U) (S : Set U) :
    ∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, adj G x y =
      2 * ((G.induce S).edgeSet.ncard : ℝ) := by
  rw [← sum_set_coe, Set.ncard_eq_toFinset_card']
  change _ = 2 * ((G.induce S).edgeFinset.card : ℝ)
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges, Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_set_coe, ← SimpleGraph.card_neighborSet_eq_degree]
  have he : ∑ y : S, adj G x y = ∑ y : S, adj (G.induce S) x y := by
    apply sum_congr rfl
    intro y _
    simp [adj]
  rw [he, adj_row, Set.ncard_eq_toFinset_card', Set.toFinset_card]

def fourth (R : U → U → ℝ) : ℝ := ∑ x, ∑ y, (∑ z, R x z * R y z)^2

theorem fourth_nonneg (R : U → U → ℝ) : 0 ≤ fourth R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem square_partial (s : Finset U) (f : U → ℝ) :
    (∑ x ∈ s, f x)^2 ≤ (Fintype.card U : ℝ) * ∑ x, (f x)^2 := by
  have h : (∑ x ∈ s, f x)^2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  exact h.trans (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

private theorem square_rectangle (s : Finset U) (F : U → U → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, F x y)^2 ≤
      (Fintype.card U : ℝ)^2 * ∑ x, ∑ y, (F x y)^2 := by
  refine (square_partial s (fun x => ∑ y ∈ s, F x y)).trans ?_
  rw [sq (Fintype.card U : ℝ), mul_assoc, mul_sum (f := fun x => ∑ y, (F x y)^2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => square_partial s (F x)) (by positivity)

theorem fourth_controls (R : U → U → ℝ) (A B : Finset U) :
    (∑ x ∈ A, ∑ z ∈ B, R x z)^4 ≤ (Fintype.card U : ℝ)^4 * fourth R := by
  have he : (∑ z, (∑ x ∈ A, R x z)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z, R x z * R y z := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_comm]
  rw [sum_comm, show 4 = 2*2 from rfl, pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _)
    (square_partial B (fun z => ∑ x ∈ A, R x z)) 2).trans ?_
  rw [mul_pow,he,sq ((Fintype.card U : ℝ)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (square_rectangle A (fun x y => ∑ z, R x z * R y z))
    (sq_nonneg _)

def CutBound (R : U → U → ℝ) (τ : ℝ) : Prop :=
  ∀ A B : Finset U, |∑ x ∈ A, ∑ y ∈ B, R x y| ≤ τ * (Fintype.card U : ℝ)^2

theorem cutBound_of_fourth {R : U → U → ℝ} {τ : ℝ} (ht : 0 ≤ τ)
    (h : fourth R ≤ τ^4 * (Fintype.card U : ℝ)^4) : CutBound R τ := by
  intro A B
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [Even.pow_abs (by decide : Even 4)]
  refine (fourth_controls R A B).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card U : ℝ)^4)).trans ?_
  exact le_of_eq (by ring)

end
end HG.KNRS
end KNRSMod108

-- Module 109: Projects.HG.KNRS.SamplingCriteria
section KNRSMod109
/-! # Simultaneous local density and regularity from a single discrepancy bound -/

namespace HG.KNRS
open Finset
open scoped Classical
noncomputable section

variable {U : Type} [Fintype U] {G : SimpleGraph U} {W : U → U → ℝ} {p q δ τ : ℝ}

def residual (G : SimpleGraph U) (W : U → U → ℝ) (x y : U) := adj G x y - W x y

def DenseBlocks (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ A : Finset U, q * (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, W x y

def ExactRows (W : U → U → ℝ) (q : ℝ) : Prop :=
  ∀ x, ∑ y, W x y = q * Fintype.card U

theorem CutBound.local_of_dense (h : CutBound (residual G W) τ) (hd : DenseBlocks W q)
    (hp : p < q) (hδ : 0 < δ) (ht : τ ≤ (q-p)*δ^2) : Local G p δ := by
  intro S hS
  have hcut := (abs_le.mp (h S.toFinset S.toFinset)).1
  simp only [residual, sum_sub_distrib, adj_square] at hcut
  have hb := hd S.toFinset
  rw [← Set.ncard_eq_toFinset_card'] at hb
  have hx : τ * (Fintype.card U : ℝ)^2 ≤ (q-p)*(S.ncard : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS 2) (sub_nonneg.mpr hp.le)
  linarith

private theorem size_bound [Nonempty U] (A : Set U) (hδ : 0 < δ) (ht : τ ≤ δ^2/4)
    (h : (A.ncard : ℝ) * (δ/2 * Fintype.card U) ≤ τ * (Fintype.card U : ℝ)^2) :
    (A.ncard : ℝ) ≤ δ/2 * Fintype.card U := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ/2 * (Fintype.card U : ℝ))
  exact h.trans ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_of_eq (by ring)))

theorem CutBound.regular_of_rows [Nonempty U] (h : CutBound (residual G W) τ)
    (hr : ExactRows W q) (hp : p < q) (hq : q ≤ p + δ/2) (hδ : 0 < δ)
    (ht : τ ≤ δ^2/4) : NearlyRegular G p δ := by
  unfold ExactRows at hr
  let n : ℝ := Fintype.card U
  let d (x : U) : ℝ := (G.neighborSet x).ncard
  let A : Set U := {x | d x < (p-δ)*n}
  let B : Set U := {x | (p+δ)*n < d x}
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hc (S : Set U) : |∑ x ∈ S.toFinset, (d x - q*n)| ≤ τ*n^2 := by
    simpa only [residual, sum_sub_distrib, adj_row, hr, d, n] using h S.toFinset univ
  have ha : (A.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound A hδ ht
    calc
      _ = ∑ _x ∈ A.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ A.toFinset, -(d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have ha' : d x < (p-δ)*n := (show x ∈ A from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show p-δ ≤ q-δ/2 by linarith) hn]
      _ ≤ τ*n^2 := by rw [sum_neg_distrib]; exact neg_le.mp (abs_le.mp (hc A)).1
  have hb : (B.ncard : ℝ) ≤ δ/2*n := by
    apply size_bound B hδ ht
    calc
      _ = ∑ _x ∈ B.toFinset, δ/2*n := by rw [sum_const,nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ x ∈ B.toFinset, (d x - q*n) := by
        apply sum_le_sum
        intro x hx
        have hb' : (p+δ)*n < d x := (show x ∈ B from Set.mem_toFinset.mp hx)
        linarith [mul_le_mul_of_nonneg_right (show q+δ/2 ≤ p+δ by linarith) hn]
      _ ≤ τ*n^2 := (abs_le.mp (hc B)).2
  have hs : Exceptional G p δ ⊆ A ∪ B := by
    intro x hx
    change d x < (p-δ)*n ∨ (p+δ)*n < d x
    by_cases hl : (p-δ)*n ≤ d x
    · exact Or.inr (lt_of_not_ge fun hh => hx ⟨hl,hh⟩)
    · exact Or.inl (lt_of_not_ge hl)
  have hc' : ((Exceptional G p δ).ncard : ℝ) ≤ ((A.ncard + B.ncard : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((Set.ncard_le_ncard hs).trans (Set.ncard_union_le A B))
  rw [Nat.cast_add] at hc'
  change ((Exceptional G p δ).ncard : ℝ) ≤ δ*n
  linarith

end
end HG.KNRS
end KNRSMod109

-- Module 110: Projects.HG.KNRS.Clones
section KNRSMod110
/-! # Equal blow-ups of uniform finite kernels -/

namespace HG.KNRS
open Finset KNRSKernels KNRSKernels.FiniteProbability
open scoped Classical
noncomputable section

variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p q : ℝ}

def clone (K : SymmetricKernel Ω) (T : Type) : SymmetricKernel (Ω × T) :=
  K.pullback Prod.fst

omit [Fintype Ω] [Nonempty Ω] in
@[simp] theorem clone_apply (K : SymmetricKernel Ω) (T : Type) (x y : Ω × T) :
    clone K T x y = K x.1 y.1 := rfl

theorem Deficit.clone_rows (h : Deficit H uniform K) (q : ℝ) (T : Type) [Fintype T] :
    ExactRows (clone (K.scale q) T).val q := by
  intro x
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm := h.markov x.1 (by rw [uniform_weight]; positivity)
  simp only [uniform_weight] at hm
  rw [← mul_sum, inv_mul_eq_div, div_eq_iff hn.ne', one_mul] at hm
  simp only [Fintype.sum_prod_type, clone_apply, SymmetricKernel.scale_apply, sum_const,
    card_univ,nsmul_eq_mul, ← mul_sum, hm, Fintype.card_prod, Nat.cast_mul]
  ring

theorem Deficit.clone_dense (h : Deficit H uniform K) (hq : 0 ≤ q) (T : Type) [Fintype T] :
    DenseBlocks (clone (K.scale q) T).val q := by
  intro A
  have hm := (uniform.isPSD_iff_posSemidef_of_positive K.centered
    (fun _ => by rw [uniform_weight]; positivity)).mp
      (uniform.isPSD_centered K h.psd h.markov)
  have hc := (hm.submatrix (fun x : A => x.val.1)).dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, star_trivial,
    one_mul, mul_one, SymmetricKernel.centered_apply] at hc
  have hi : (A.card : ℝ)^2 ≤ ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
    have he : (∑ x : A, ∑ y : A, K x.val.1 y.val.1) = ∑ x ∈ A, ∑ y ∈ A, K x.1 y.1 := by
      conv_rhs => rw [← sum_coe_sort A]
      apply sum_congr rfl
      intro x _
      exact sum_coe_sort A (fun y => K x.val.1 y.1)
    change 0 ≤ ∑ x : A, ∑ y : A, (K x.val.1 y.val.1 - 1) at hc
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,mul_one,card_univ,Fintype.card_coe,he] at hc
    rw [sq]
    exact sub_nonneg.mp hc
  simpa only [clone_apply, SymmetricKernel.scale_apply, mul_sum] using
    mul_le_mul_of_nonneg_left hi hq

theorem Deficit.clone_range (h : Deficit H uniform K) (hp : Spare K p)
    (hq : 0 ≤ q) (hu : q ≤ 2*p) (T : Type) (x y : Ω × T) :
    clone (K.scale q) T x y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hq (h.nonneg _ _),
    (mul_le_mul_of_nonneg_right hu (h.nonneg _ _)).trans (hp.2 _ _)⟩

private theorem prob_ext {U : Type} [Fintype U] {μ ν : FiniteProbability U}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

theorem clone_density (H : SimpleGraph V) (K : SymmetricKernel Ω)
    (T : Type) [Fintype T] [Nonempty T] :
    finiteDensity H uniform (clone K T) = finiteDensity H uniform K := by
  have hp : (uniform : FiniteProbability (Ω × T)) = uniform.prod uniform := by
    apply prob_ext
    intro x
    simp [Fintype.card_prod, mul_comm]
  have hk : clone K T = K.tensor (.const 1) := by
    unfold clone SymmetricKernel.pullback SymmetricKernel.tensor
    congr 1
    funext x y
    simp
  rw [hp,hk,finiteDensity_tensor,finiteDensity_const,one_pow,mul_one]

end
end HG.KNRS
end KNRSMod110

-- Module 111: Support.Sampling.CommonMomentBounds
section KNRSMod111
/-! # Finite weighted expectations -/

open scoped BigOperators Classical

namespace KNRSCounts

variable {Ω I : Type*} [Fintype Ω]

/-- Expectation with respect to finite real weights. Probability assumptions are
stated on the lemmas, rather than included in a new probability structure. -/
def finiteExpectation (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

theorem finiteExpectation_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hfg : ∀ x, f x ≤ g x) : finiteExpectation w f ≤ finiteExpectation w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)

@[simp] theorem finiteExpectation_const (w : Ω → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    finiteExpectation w (fun _ => c) = c := by
  simp only [finiteExpectation, ← Finset.sum_mul, hw, one_mul]

theorem finiteExpectation_add (w f g : Ω → ℝ) :
    finiteExpectation w (fun x => f x + g x) =
      finiteExpectation w f + finiteExpectation w g := by
  simp only [finiteExpectation, mul_add, Finset.sum_add_distrib]

theorem finiteExpectation_const_mul (w f : Ω → ℝ) (c : ℝ) :
    finiteExpectation w (fun x => c * f x) = c * finiteExpectation w f := by
  simp only [finiteExpectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteExpectation_sum [Fintype I] (w : Ω → ℝ) (f : I → Ω → ℝ) :
    finiteExpectation w (fun x => ∑ i, f i x) = ∑ i, finiteExpectation w (f i) := by
  simp only [finiteExpectation, Finset.mul_sum]
  exact Finset.sum_comm

end KNRSCounts
end KNRSMod111

-- Module 112: Support.Sampling.GraphonSamplingWeights
section KNRSMod112
/-! # Exact finite independent Bernoulli weights for graphon sampling -/

open scoped BigOperators Classical

namespace KNRSCounts

noncomputable section

/-- Both endpoints are allowed: the Bernoulli law can have zero atom weights. -/
def bernoulliWeight (p : ℝ) (b : Bool) : ℝ := if b = true then p else 1 - p

@[simp] theorem sum_bernoulliWeight (p : ℝ) : ∑ b, bernoulliWeight p b = 1 := by
  simp [bernoulliWeight]

theorem bernoulliWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliWeight p b := by
  cases b <;> simp [bernoulliWeight] <;> linarith

theorem bernoulliWeight_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliWeight p b ≤ 1 := by
  cases b <;> simp [bernoulliWeight] <;> linarith

variable {E : Type*} [Fintype E]

def bernoulliProductWeight (p : E → ℝ) (b : E → Bool) : ℝ :=
  ∏ e, bernoulliWeight (p e) (b e)

@[simp] theorem sum_bernoulliProductWeight (p : E → ℝ) :
    ∑ b, bernoulliProductWeight p b = 1 := by
  unfold bernoulliProductWeight
  rw [← Fintype.prod_sum]
  simp only [sum_bernoulliWeight, Finset.prod_const_one]

theorem bernoulliProductWeight_nonneg {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    0 ≤ bernoulliProductWeight p b :=
  Finset.prod_nonneg (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))

theorem bernoulliProductWeight_le_one {p : E → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (b : E → Bool) :
    bernoulliProductWeight p b ≤ 1 :=
  Finset.prod_le_one₀ (fun e _ => bernoulliWeight_nonneg (hp0 e) (hp1 e) (b e))
    (fun e _ => bernoulliWeight_le_one (hp0 e) (hp1 e) (b e))

/-- Exact factorization for arbitrary tests in the finite product law. -/
theorem bernoulliProduct_expect_product (p : E → ℝ) (f : E → Bool → ℝ) :
    finiteExpectation (bernoulliProductWeight p) (fun b => ∏ e, f e (b e)) =
      ∏ e, ∑ b, bernoulliWeight (p e) b * f e b := by
  unfold finiteExpectation bernoulliProductWeight
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun e b => bernoulliWeight (p e) b * f e b)).symm

/-- The probability that all edges in a prescribed finite set are present. -/
theorem bernoulliProduct_all_true (p : E → ℝ) (s : Finset E) :
    finiteExpectation (bernoulliProductWeight p)
      (fun b => if ∀ e ∈ s, b e = true then 1 else 0) = ∏ e ∈ s, p e := by
  have hh := bernoulliProduct_expect_product p
    (fun e b => if e ∈ s then (if b = true then 1 else 0) else 1)
  have hl (b : E → Bool) :
      (∏ e, if e ∈ s then (if b e = true then (1 : ℝ) else 0) else 1) =
        if ∀ e ∈ s, b e = true then 1 else 0 := by
    rw [Finset.prod_ite_mem_eq, Finset.prod_boole]
    split_ifs <;> rfl
  have hr (e : E) :
      (∑ b, bernoulliWeight (p e) b *
        (if e ∈ s then (if b = true then (1 : ℝ) else 0) else 1)) =
        if e ∈ s then p e else 1 := by
    by_cases he : e ∈ s <;> simp [bernoulliWeight, he]
  simp_rw [hl, hr] at hh
  simpa only [Finset.prod_ite_mem_eq] using hh


end

end KNRSCounts
end KNRSMod112

-- Module 113: Support.Sampling.RandomGraphCounting
section KNRSMod113
/-!
# Uniform finite random graphs and fixed edge prescriptions

A graph is encoded by the subset of its nondiagonal unordered pairs. Uniform
counting on these codes is the independent fair-edge model. All sample points
remain ordinary unweighted loop-free graphs.
-/

open scoped Classical BigOperators

namespace KNRSCounts
namespace UniformRandomGraph

variable {V E : Type*}

abbrev EdgeCoordinate (V : Type*) := ↥((Sym2.diagSet : Set (Sym2 V))ᶜ)

/-- The complete set of independent binary edge coordinates of a simple graph. -/
noncomputable def graphCodesEquiv (V : Type*) : SimpleGraph V ≃ Set (EdgeCoordinate V) where
  toFun G := {e | e.val ∈ G.edgeSet}
  invFun s := SimpleGraph.fromEdgeSet (Subtype.val '' s)
  left_inv G := by
    have h : Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet} = G.edgeSet := by
      ext e
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro he
        exact ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he, rfl⟩
    change SimpleGraph.fromEdgeSet
      (Subtype.val '' {e : EdgeCoordinate V | e.val ∈ G.edgeSet}) = G
    rw [h, SimpleGraph.fromEdgeSet_edgeSet]
  right_inv s := by
    ext e
    change e.val ∈ (SimpleGraph.fromEdgeSet (Subtype.val '' s)).edgeSet ↔ e ∈ s
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    constructor
    · rintro ⟨⟨a, ha, he⟩, _⟩
      exact (Subtype.ext he) ▸ ha
    · intro he
      exact ⟨⟨e, he, rfl⟩, e.property⟩

end UniformRandomGraph
end KNRSCounts
end KNRSMod113

-- Module 114: Support.Sampling.GraphonSampling
section KNRSMod114
/-! # Finite edge sampling and injective assignments -/

open scoped BigOperators Classical

namespace KNRSCounts
namespace GraphonSampling

noncomputable section

local instance (priority := high) graphonSamplingEdgeDecEq (V : Type*) :
    DecidableEq (UniformRandomGraph.EdgeCoordinate V) := fun a b => Classical.propDecidable (a = b)

variable {U V : Type*}

abbrev Bits (V : Type*) := UniformRandomGraph.EdgeCoordinate V → Bool

/-- Every sample is an ordinary unweighted simple graph. -/
def graph (b : Bits V) : SimpleGraph V :=
  (UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}

@[simp] theorem graph_edge (b : Bits V) (e : UniformRandomGraph.EdgeCoordinate V) :
    e.1 ∈ (graph b).edgeSet ↔ b e = true := by
  change e ∈ UniformRandomGraph.graphCodesEquiv V
    ((UniformRandomGraph.graphCodesEquiv V).symm {e | b e = true}) ↔ b e = true
  rw [Equiv.apply_symm_apply]
  rfl

variable [Fintype V]

variable [Fintype U]

/-- An injective vertex assignment sends different source edges to different
potential edges, including when the source has isolates or no edges. -/
def homEdgeEmbedding (H : SimpleGraph U) (f : U ↪ V) : H.edgeSet ↪ UniformRandomGraph.EdgeCoordinate V where
  toFun e := ⟨Sym2.map f e.1,
    (Sym2.isDiag_map f.injective).not.mpr (H.not_isDiag_of_mem_edgeSet e.2)⟩
  inj' _ _ h := Subtype.ext (f.sym2Map.injective (congrArg Subtype.val h))

def requiredEdges (H : SimpleGraph U) (f : U ↪ V) : Finset (UniformRandomGraph.EdgeCoordinate V) :=
  Finset.univ.map (homEdgeEmbedding H f)

omit [Fintype V] in
theorem hom_iff_all_required (H : SimpleGraph U) (f : U ↪ V) (b : Bits V) :
    (∀ u v, H.Adj u v → (graph b).Adj (f u) (f v)) ↔
      ∀ e ∈ requiredEdges H f, b e = true := by
  constructor
  · intro h e he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp he
    rcases a with ⟨a, ha⟩
    induction a using Sym2.inductionOn with
    | hf u v =>
      have ht := h u v ha
      exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), ha⟩)).mp ht
  · intro h u v huv
    have he := h (homEdgeEmbedding H f ⟨s(u, v), huv⟩)
      (Finset.mem_map.mpr ⟨⟨s(u, v), huv⟩, Finset.mem_univ _, rfl⟩)
    exact (graph_edge b (homEdgeEmbedding H f ⟨s(u, v), huv⟩)).mpr he

end
end GraphonSampling
end KNRSCounts
end KNRSMod114

-- Module 115: Support.Sampling.InjectiveHomDensity
section KNRSMod115
/-! # Injective densities and the vanishing repeated-vertex error -/

open Filter
open scoped BigOperators Classical Topology

namespace KNRSCounts

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]

def embeddingsEquivInjective : (U ↪ V) ≃ {f : U → V // Function.Injective f} where
  toFun f := ⟨f, f.injective⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All repeated-vertex assignments account for exactly the missing injections. -/
theorem sum_assignment_sub_embedding_bounds (a : (U → V) → ℝ)
    (ha0 : ∀ f, 0 ≤ a f) (ha1 : ∀ f, a f ≤ 1) :
    0 ≤ (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ∧
      (∑ f : U → V, a f) - ∑ f : U ↪ V, a f ≤
        (Fintype.card (U → V) : ℝ) - Fintype.card (U ↪ V) := by
  have he := (embeddingsEquivInjective (U := U) (V := V)).sum_comp
    (fun f => a f.1)
  have hs := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f) a
  rw [← he] at hs
  change (∑ f : U ↪ V, a f) + (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) = ∑ f : U → V, a f at hs
  have h0 : 0 ≤ ∑ f : {f : U → V // ¬Function.Injective f}, a f.1 :=
    Finset.sum_nonneg (fun f _ => ha0 f.1)
  have h1 : (∑ f : {f : U → V // ¬Function.Injective f}, a f.1) ≤
      Fintype.card {f : U → V // ¬Function.Injective f} := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (f : {f : U → V // ¬Function.Injective f}) _ => ha1 f.1)
  have hc := Fintype.sum_subtype_add_sum_subtype (fun f : U → V => Function.Injective f)
    (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
  rw [← Fintype.card_congr (embeddingsEquivInjective (U := U) (V := V))] at hc
  constructor <;> linarith

def embeddingFraction (U V : Type*) [Fintype U] [Fintype V] : ℝ :=
  (Fintype.card (U ↪ V) : ℝ) / (Fintype.card V : ℝ) ^ Fintype.card U

def injectiveHomDensity (H : SimpleGraph U) (G : SimpleGraph V) : ℝ :=
  (∑ f : U ↪ V, if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then 1 else 0) /
    (Fintype.card V : ℝ) ^ Fintype.card U

theorem embeddingFraction_nonneg : 0 ≤ embeddingFraction U V := by
  unfold embeddingFraction
  positivity

theorem embeddingFraction_le_one [Nonempty V] : embeddingFraction U V ≤ 1 := by
  have hc : Fintype.card (U ↪ V) ≤ Fintype.card (U → V) :=
    Fintype.card_le_of_injective (fun f : U ↪ V => (f : U → V)) DFunLike.coe_injective
  rw [embeddingFraction, div_le_one (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  simpa only [Fintype.card_fun, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hc

/-- Uniformly for every finite simple host, noninjective maps have vanishing weight. -/
theorem homDensity_sub_injective_bounds (H : SimpleGraph U) (G : SimpleGraph V) [Nonempty V] :
    0 ≤ homDensity H G - injectiveHomDensity H G ∧
      homDensity H G - injectiveHomDensity H G ≤ 1 - embeddingFraction U V := by
  have hb := sum_assignment_sub_embedding_bounds
    (fun f : U → V => if ∀ u v, H.Adj u v → G.Adj (f u) (f v) then (1 : ℝ) else 0)
    (fun f => by split_ifs <;> norm_num) (fun f => by split_ifs <;> norm_num)
  have hd : 0 < (Fintype.card V : ℝ) ^ Fintype.card U :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  simp only [homDensity, Nat.card_eq_fintype_card, homCount_eq_sum, injectiveHomDensity,
    embeddingFraction, ← sub_div]
  constructor
  · exact div_nonneg hb.1 hd.le
  · conv_rhs => rw [← div_self hd.ne', ← sub_div]
    apply div_le_div_of_nonneg_right _ hd.le
    simpa only [Fintype.card_fun, Nat.cast_pow] using hb.2

/-- The exact injection fraction tends to one, including the empty source. -/
theorem tendsto_embeddingFraction (U : Type*) [Fintype U] :
    Tendsto (fun n : ℕ => embeddingFraction U (Fin (n + 1))) atTop (𝓝 1) := by
  have hn : ∀ᶠ n : ℕ in atTop, ((n : ℝ) ^ Fintype.card U) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp
    (isEquivalent_descFactorial (Fintype.card U))
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  simpa only [embeddingFraction, Fintype.card_embedding_eq, Fintype.card_fin, Function.comp_def, Pi.div_apply] using hs


end

end KNRSCounts
end KNRSMod115

-- Module 116: Projects.HG.KNRS.EdgeSampling
section KNRSMod116
/-! # Independent edge sampling with specified, possibly unequal probabilities -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) edgeDecEq (U : Type) :
    DecidableEq (EdgeCoordinate U) := fun a b => Classical.propDecidable (a = b)

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

def prob (W : SymmetricKernel U) (e : EdgeCoordinate U) := W.edgeValue id e.val

def law (W : SymmetricKernel U) (b : Bits U) : ℝ := bernoulliProductWeight (prob W) b

@[simp] theorem total (W : SymmetricKernel U) : ∑ b, law W b = 1 :=
  sum_bernoulliProductWeight _

def Bounded (W : SymmetricKernel U) := ∀ x y, W x y ∈ Set.Icc (0:ℝ) 1

omit [Fintype U] [Fintype V] in
theorem Bounded.edge {W : SymmetricKernel U} (h : Bounded W) (f : V → U) (e : Sym2 V) :
    W.edgeValue f e ∈ Set.Icc (0:ℝ) 1 := by
  induction e using Sym2.inductionOn with
  | hf x y => exact h _ _

theorem Bounded.nonneg (h : Bounded W) (b : Bits U) : 0 ≤ law W b :=
  bernoulliProductWeight_nonneg (p := prob W) (fun e => (h.edge id e.val).1)
    (fun e => (h.edge id e.val).2) b

theorem assignment (W : SymmetricKernel U) (H : SimpleGraph V) (f : V ↪ U) :
    finiteExpectation (law W)
      (fun b => if ∀ x y, H.Adj x y → (graph b).Adj (f x) (f y) then 1 else 0) =
    ∏ e ∈ H.edgeFinset, W.edgeValue f e := by
  have he (e : Sym2 V) : W.edgeValue id (Sym2.map f e) = W.edgeValue f e := by
    induction e using Sym2.inductionOn with
    | hf x y => rfl
  simp_rw [hom_iff_all_required H f]
  unfold law
  rw [bernoulliProduct_all_true, requiredEdges, Finset.prod_map]
  trans (∏ e : H.edgeSet, W.edgeValue f e.1)
  · refine Finset.prod_congr rfl fun e _ => ?_
    exact he e.1
  · exact Finset.prod_set_coe H.edgeSet (f := W.edgeValue f)

theorem mean_injective [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W := by
  let a (f : V → U) := ∏ e ∈ H.edgeFinset, W.edgeValue f e
  have h0 (f : V → U) : 0 ≤ a f := prod_nonneg fun e _ => (h.edge f e).1
  have h1 (f : V → U) : a f ≤ 1 :=
    prod_le_one₀ (fun e _ => (h.edge f e).1) (fun e _ => (h.edge f e).2)
  have hb := (sum_assignment_sub_embedding_bounds a h0 h1).1
  have he : finiteExpectation (law W) (fun b => injectiveHomDensity H (graph b)) =
      (∑ f : V ↪ U, a f) / (Fintype.card U : ℝ)^Fintype.card V := by
    unfold injectiveHomDensity
    simp_rw [div_eq_inv_mul]
    rw [finiteExpectation_const_mul,finiteExpectation_sum]
    simp only [assignment,a]
  rw [he]
  simp only [finiteDensity, FiniteProbability.assignmentMass,FiniteProbability.uniform_weight,
    prod_const,card_univ, ← mul_sum, ← inv_pow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hb) (by positivity)

theorem mean_hom [Nonempty U] (h : Bounded W) (H : SimpleGraph V) :
    finiteExpectation (law W) (fun b => homDensity H (graph b)) ≤
    finiteDensity H FiniteProbability.uniform W + (1 - embeddingFraction V U) := by
  calc
    _ ≤ finiteExpectation (law W) (fun b =>
        injectiveHomDensity H (graph b) + (1 - embeddingFraction V U)) := by
      apply finiteExpectation_mono h.nonneg
      intro b
      linarith [(homDensity_sub_injective_bounds H (graph b)).2]
    _ ≤ _ := by
      rw [finiteExpectation_add, finiteExpectation_const _ (total W)]
      exact add_le_add_left (mean_injective h H) _

end
end HG.KNRS.Sample
end KNRSMod116

-- Module 117: Projects.HG.KNRS.LargeClones
section KNRSMod117
/-! # Vanishing errors on equal blow-ups -/

namespace HG.KNRS
open Filter KNRSCounts
open scoped Topology Classical
noncomputable section

theorem large_clones (V Ω : Type) [Fintype V] [Fintype Ω] [Nonempty Ω]
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 - embeddingFraction V (Ω × Fin (n+1)) +
      C * (1 / (Fintype.card (Ω × Fin (n+1)) : ℝ)) < η := by
  have h : Tendsto (fun n : ℕ => 1 - embeddingFraction V (Fin (n+1)) +
      C * (1 / ((n:ℝ) + 1))) atTop (𝓝 (1 - 1 + C * 0)) :=
    (tendsto_const_nhds.sub (tendsto_embeddingFraction V)).add
      (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (h.eventually (gt_mem_nhds (show 1 - 1 + C * 0 < η by simpa)))
  let U := Ω × Fin (N+1)
  have hu : N+1 ≤ Fintype.card U := by
    rw [show Fintype.card U = Fintype.card Ω * (N+1) by
      rw [Fintype.card_prod,Fintype.card_fin]]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Fintype.card U ≠ 0 by omega)
  have ht := hN k (by omega)
  refine ⟨N,?_⟩
  change 1 - embeddingFraction V U + C * (1 / (Fintype.card U : ℝ)) < η
  simpa only [embeddingFraction,Fintype.card_embedding_eq,Fintype.card_fin,hk,
    Nat.cast_add, Nat.cast_one,Nat.succ_eq_add_one] using ht

end
end HG.KNRS
end KNRSMod117

-- Module 118: Projects.HG.KNRS.CycleSampling
section KNRSMod118
/-! # Fourth moment of the centered adjacency matrix

Only tuples with repeated vertices can contribute. Loops have deterministic
error and are included among the exceptional tuples.
-/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) (U : Type) : DecidableEq (EdgeCoordinate U) := edgeDecEq U

variable {U : Type} [Fintype U] {W : SymmetricKernel U}

def bitErr (p : ℝ) (b : Bool) := (if b then (1:ℝ) else 0) - p

theorem centered_product (W : SymmetricKernel U) (s : Finset (EdgeCoordinate U))
    (hs : s.Nonempty) :
    finiteExpectation (law W) (fun b => ∏ e ∈ s, bitErr (prob W e) (b e)) = 0 := by
  have he := bernoulliProduct_expect_product (prob W)
    (fun e b => if e ∈ s then bitErr (prob W e) b else 1)
  simp only [prod_ite_mem_eq] at he
  unfold law
  rw [he]
  obtain ⟨e,he'⟩ := hs
  apply prod_eq_zero (mem_univ e)
  simp [he',bernoulliWeight,bitErr]
  ring

omit [Fintype U] in
theorem centered_edge (W : SymmetricKernel U) (b : Bits U) {x y : U} (hn : x ≠ y) :
    bitErr (prob W ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩)
      (b ⟨s(x,y), mt Sym2.mk_isDiag_iff.mp hn⟩) = residual (graph b) W.val x y := by
  let e : EdgeCoordinate U := ⟨s(x,y),mt Sym2.mk_isDiag_iff.mp hn⟩
  have he : (graph b).Adj x y ↔ b e = true := graph_edge b e
  simp only [residual,adj,he,bitErr,prob,e,SymmetricKernel.edgeValue_mk,id_eq]

def cycle (W : SymmetricKernel U) (x y z w : U) (b : Bits U) : ℝ :=
  let R := residual (graph b) W.val
  R x z * R y z * (R x w * R y w)

theorem mean_zero (W : SymmetricKernel U) {x y z w : U}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    finiteExpectation (law W) (cycle W x y z w) = 0 := by
  let a : EdgeCoordinate U := ⟨s(x,z),mt Sym2.mk_isDiag_iff.mp hxz⟩
  let b : EdgeCoordinate U := ⟨s(y,z),mt Sym2.mk_isDiag_iff.mp hyz⟩
  let c : EdgeCoordinate U := ⟨s(x,w),mt Sym2.mk_isDiag_iff.mp hxw⟩
  let d : EdgeCoordinate U := ⟨s(y,w),mt Sym2.mk_isDiag_iff.mp hyw⟩
  have ha : a ∉ ({b,c,d} : Finset _) := by
    simp [a,b,c,d,hxy,hxz,hxw,hzw,hxz.symm,hyz.symm]
  have hb : b ∉ ({c,d} : Finset _) := by
    simp [b,c,d,hxy.symm,hyw,hzw]
  have hc : c ∉ ({d} : Finset _) := by
    simp [c,d,hxy,hxw]
  have he : cycle W x y z w = fun t : Bits U =>
      ∏ e ∈ ({a,b,c,d} : Finset _), bitErr (prob W e) (t e) := by
    funext t
    rw [prod_insert ha,prod_insert hb,prod_insert hc,prod_singleton]
    simp only [a,b,c,d,centered_edge W t hxz, centered_edge W t hyz, centered_edge W t hxw,
      centered_edge W t hyw,cycle,mul_assoc]
  rw [he]
  exact centered_product W _ (insert_nonempty _ _)

omit [Fintype U] in
theorem abs_err (h : Bounded W) (x y : U) (b : Bits U) :
    |residual (graph b) W.val x y| ≤ 1 := by
  rw [abs_le]
  unfold residual adj
  split <;> constructor <;> linarith [(h x y).1, (h x y).2]

theorem mean_le_one (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤ 1 := by
  refine (finiteExpectation_mono (g := fun _ => 1) h.nonneg ?_).trans_eq
    (finiteExpectation_const _ (total W) 1)
  intro b
  apply (le_abs_self _).trans
  simp only [cycle, abs_mul]
  exact mul_le_one₀
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))
    (by positivity)
    (mul_le_one₀ (abs_err h _ _ b) (abs_nonneg _) (abs_err h _ _ b))

def collision (x y : U) : ℝ := if x = y then 1 else 0

theorem mean_le_collisions (h : Bounded W) (x y z w : U) :
    finiteExpectation (law W) (cycle W x y z w) ≤
      collision x y + collision x z + collision x w + collision y z +
        collision y w + collision z w := by
  have h0 (a b : U) : 0 ≤ collision a b := by unfold collision; split <;> norm_num
  have h1 (a b : U) (he : a = b) : collision a b = 1 := by simp [collision,he]
  have hl := mean_le_one h x y z w
  have a := h0 x y
  have b := h0 x z
  have c := h0 x w
  have d := h0 y z
  have e := h0 y w
  have f := h0 z w
  by_cases xy : x = y
  · linarith [h1 _ _ xy]
  by_cases xz : x = z
  · linarith [h1 _ _ xz]
  by_cases xw : x = w
  · linarith [h1 _ _ xw]
  by_cases yz : y = z
  · linarith [h1 _ _ yz]
  by_cases yw : y = w
  · linarith [h1 _ _ yw]
  by_cases zw : z = w
  · linarith [h1 _ _ zw]
  rw [mean_zero W xy xz xw yz yw zw]
  linarith

theorem fourth_mean (h : Bounded W) :
    finiteExpectation (law W) (fun b => fourth (residual (graph b) W.val)) ≤
      6 * (Fintype.card U : ℝ)^3 := by
  have he (b : Bits U) : fourth (residual (graph b) W.val) =
      ∑ x, ∑ y, ∑ z, ∑ w, cycle W x y z w b := by
    unfold fourth
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [sq, Fintype.sum_mul_sum]
    rfl
  simp_rw [he, finiteExpectation_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ =>
    sum_le_sum fun w _ => mean_le_collisions h x y z w).trans ?_
  have hs (x : U) : ∑ y, collision x y = 1 := by simp [collision]
  simp only [sum_add_distrib,hs,sum_const,card_univ,nsmul_eq_mul, ← mul_sum]
  ring_nf
  exact le_rfl

end
end HG.KNRS.Sample
end KNRSMod118

-- Module 119: Projects.HG.KNRS.SampleSelection
section KNRSMod119
/-! # Simultaneous selection by adding a nonnegative penalty to the density -/

namespace HG.KNRS.Sample
open Finset KNRSKernels KNRSCounts
  KNRSCounts.GraphonSampling UniformRandomGraph
open scoped Classical
noncomputable section

local instance (priority := high) (U : Type) : DecidableEq (EdgeCoordinate U) := edgeDecEq U

variable {V U : Type} [Fintype V] [Fintype U] {W : SymmetricKernel U}

theorem selection [Nonempty U] (h : Bounded W) (H : SimpleGraph V) {τ c : ℝ}
    (ht : 0 < τ) (hc : c ≤ 1)
    (hslack : 1 - embeddingFraction V U + 6 / τ^4 * (1 / (Fintype.card U : ℝ)) <
      c - finiteDensity H FiniteProbability.uniform W) :
    ∃ G : SimpleGraph U, CutBound (residual G W.val) τ ∧ homDensity H G < c := by
  let n : ℝ := Fintype.card U
  let r := τ^4 * n^4
  have hn : 0 < n := by unfold n; positivity
  have hr : 0 < r := by unfold r; positivity
  let Z (b : Bits U) := fourth (residual (graph b) W.val)
  let X (b : Bits U) := homDensity H (graph b)
  have he : finiteExpectation (law W) (fun b => X b + r⁻¹ * Z b) < c := by
    rw [finiteExpectation_add,finiteExpectation_const_mul]
    have hm : finiteExpectation (law W) Z ≤ 6 * n^3 := fourth_mean h
    have heq : r⁻¹ * (6*n^3) = 6 / τ^4 * (1/n) := by
      dsimp [r]
      field_simp
    refine (add_le_add (mean_hom h H) (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hr.le))).trans_lt ?_
    rw [heq]
    change 1 - embeddingFraction V U + 6 / τ^4 * (1 / n) < _ at hslack
    linarith
  have hex : ∃ b : Bits U, X b + r⁻¹ * Z b < c := by
    by_contra! hf
    have hle := finiteExpectation_mono (f := fun _ => c)
      (g := fun b => X b + r⁻¹ * Z b) h.nonneg hf
    rw [finiteExpectation_const _ (total W)] at hle
    exact he.not_ge hle
  obtain ⟨b,hb⟩ := hex
  have hz : 0 ≤ Z b := fourth_nonneg _
  have hx : 0 ≤ X b := homDensity_nonneg _ _
  refine ⟨graph b,cutBound_of_fourth ht.le ?_,?_⟩
  · have hu : r⁻¹ * Z b ≤ 1 := by linarith
    rw [inv_mul_eq_div, div_le_iff₀ hr,one_mul] at hu
    exact hu
  · change X b < c
    linarith [mul_nonneg (inv_nonneg.mpr hr.le) hz]

end
end HG.KNRS.Sample
end KNRSMod119

-- Module 120: Projects.HG.KNRS.Transfer
section KNRSMod120
/-! # From strict deficit to one pair of finite parameters for both conjectures -/

namespace HG.KNRS
open KNRSKernels KNRSKernels.FiniteProbability
  KNRSCounts
open scoped Classical
noncomputable section
variable {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] {H : SimpleGraph V}
  {K : SymmetricKernel Ω} {p : ℝ}

theorem Deficit.finite (h : Deficit H uniform K) (hp : Spare K p) :
    ∃ ε ∈ Set.Ioo (0:ℝ) 1, Witnesses H p ε := by
  obtain ⟨ε,hε,he⟩ := h.slack hp
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  obtain ⟨q,hpq,hq,hu,hc⟩ := he δ hδ
  let c := p^H.edgeSet.ncard - ε
  have hc1 : c ≤ 1 := (sub_le_self _ hε.1.le).trans (pow_le_one₀ hp.1.1.le hp.1.2.le)
  let τ := min ((q-p)*δ^2) (δ^2/4)
  have ht : 0 < τ := lt_min (mul_pos (sub_pos.mpr hpq) (sq_pos_of_pos hδ))
    (by positivity)
  obtain ⟨n,hn⟩ := large_clones V Ω (6 / τ^4) (sub_pos.mpr hc)
  let T := Fin (n+1)
  let W := clone (K.scale q) T
  have hq0 := (hp.1.1.trans hpq).le
  have hb : Sample.Bounded W := h.clone_range hp hq0 hu T
  have hslack : 1 - embeddingFraction V (Ω × T) +
      6 / τ^4 * (1 / (Fintype.card (Ω × T) : ℝ)) < c - finiteDensity H uniform W := by
    rw [show W = clone (K.scale q) T from rfl, clone_density]
    exact hn
  obtain ⟨G,hcut,hstrict⟩ := Sample.selection hb H ht hc1 hslack
  exact ⟨Ω × T,inferInstance,inferInstance,G,
    hcut.local_of_dense (h.clone_dense hq0 T) hpq hδ (min_le_left _ _),
    hcut.regular_of_rows (h.clone_rows q T) hpq hq hδ (min_le_right _ _),hstrict⟩

theorem StrictKernel.transfer (h : StrictKernel H) :
    ∃ p ε : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ ε ∈ Set.Ioo (0:ℝ) 1 ∧
      GraphonDeficit H p ∧ Witnesses H p ε := by
  obtain ⟨Ω,fi,ne,K,hK⟩ := h.uniform
  obtain ⟨p,hp⟩ := hK.spare
  obtain ⟨ε,hε,hf⟩ := hK.finite hp
  exact ⟨p,ε,hp.1,hε,hK.graphon hp,hf⟩

theorem StrictKernel.counterexample (h : StrictKernel H) : Counterexample H := by
  obtain ⟨p,ε,hp,hε,_,hG⟩ := h.transfer
  exact ⟨p,ε,hp,hε,hG⟩

theorem StrictKernel.refutes_both (h : StrictKernel H) :
    ¬OrdinaryConjecture ∧ ¬RegularConjecture := h.counterexample.both

end
end HG.KNRS
end KNRSMod120

-- Module 121: Projects.HG.KNRS.HalfLimit
section KNRSMod121
/-! # Reduction to the one-coordinate face limit -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section
open Filter
open scoped Topology

variable {A : Type} {l : Filter A} {X : A → Type} [∀ a, Fintype (X a)]
  (L : ∀ a, Half (X a))
  (ht : ∀ w, Tendsto (fun a => (L a).test w) l (𝓝 (faceProduct w)))

include ht in
theorem assembled_limit {F : Type} [Field F] [Fintype F] (P : Score) (ρ : ℝ) :
    Tendsto (fun a => finiteDensity graph (mainLaw (F := F) (L a) P ρ)
      (assembled (L a) P ρ F)) l (𝓝 (limitValue P ρ F)) := by
  simp_rw [density_expansion]
  unfold limitValue
  apply tendsto_finsetSum
  intro f _
  rw [← integrated_expansion]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro u _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ (fun γ _ => ht (observed u γ))

include ht in
theorem kernel_of_half_limit [l.NeBot] : StrictKernel graph := by
  obtain ⟨p,hp,P,ρ,hρ,hn⟩ := exists_negative_limit
  have hh := assembled_limit (F := ZMod p) L ht P ρ
  obtain ⟨a,ha⟩ := (hh.eventually (gt_mem_nhds hn)).exists
  exact (assembled_normalized (F := ZMod p) (L a) P ρ hρ.le).strict ha

end
end HG.KNRS.Tetra
end KNRSMod121

-- Module 122: Projects.HG.KNRS.OddFields
section KNRSMod122
/-! # Realizing all one-coordinate limits along odd primes -/

namespace HG.KNRS.Tetra
open Finset
open KNRSKernels
open scoped Classical
noncomputable section

open Module Filter Topology

namespace OddFields

def prime (i : ℕ) := (Nat.exists_infinite_primes (i+3)).choose
theorem large (i : ℕ) : i+3 ≤ prime i := (Nat.exists_infinite_primes (i+3)).choose_spec.1
instance primeFact (i : ℕ) : Fact (prime i).Prime :=
  ⟨(Nat.exists_infinite_primes (i+3)).choose_spec.2⟩

abbrev FieldAt (i : ℕ) := ZMod (prime i)
abbrev SpaceAt (D i : ℕ) := Fin D → FieldAt i

theorem odd (i : ℕ) : (2 : FieldAt i) ≠ 0 := by
  intro h
  have h2 : prime i ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (prime i)).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) h2
  have := large i
  omega

def phase (i : ℕ) : Phase (FieldAt i) := (Phase.exists_of_odd (odd i)).some

theorem grows : Tendsto (fun i => (Fintype.card (FieldAt i) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  unfold FieldAt
  rw [ZMod.card]
  exact Nat.cast_le.mpr ((Nat.le_add_right i 3).trans (large i))

theorem dim (D i : ℕ) : finrank (FieldAt i) (SpaceAt D i) = D := by
  unfold SpaceAt
  rw [Module.finrank_pi,Fintype.card_fin]

abbrev Points (D i : ℕ) := Spatial (Sym (FieldAt i) (SpaceAt D i))

def layer (n i : ℕ) : Half (Points (24*(n+1)) i) :=
  walkHalf ((phase i).law (V := SpaceAt (24*(n+1)) i) n)

theorem layer_limit {n : ℕ} (hn : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ))
    (w : Step → PairState) :
    Tendsto (fun i => (layer n i).test w) atTop (𝓝 (faceProduct w)) := by
  have ht := Four.four_point FieldAt (SpaceAt (24*(n+1))) (dim _) (by omega) hn grows
    (pathMarker w)
  simp_rw [path_boundary] at ht
  simp_rw [layer,Phase.test_four _ n (dim _ _) w]
  exact ht

end OddFields

theorem strict_kernel : StrictKernel graph := by
  obtain ⟨n,hn⟩ := exists_nat_gt proportions.threshold
  have h : proportions.threshold < (↑(24*(n+1) : ℕ) : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr (by omega))
  exact kernel_of_half_limit (OddFields.layer n) (OddFields.layer_limit h)

end
end HG.KNRS.Tetra
end KNRSMod122
