import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- RationalBranches.lean -/
section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Jets
open scoped Classical
noncomputable section

structure QuadraticBase (K : Type) [Field K] [NumberField K] where
  root : 𝓞 K
  square : (root : K)^2 = 3
  flip : Gal(K/ℚ)
  neg : flip (root : K) = -(root : K)

namespace QuadraticBase
variable {K : Type} [Field K] [NumberField K] (B : QuadraticBase K)

def subgroup : Subgroup Gal(K/ℚ) where
  carrier := {g | g (B.root:K) = B.root}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a (b (B.root:K)) = B.root
    rw [show b (B.root:K) = B.root from hb]; exact ha
  inv_mem' {a} ha := by
    change a.symm (B.root:K) = B.root
    exact a.symm_apply_eq.mpr (Eq.symm ha)

abbrev H := ↥B.subgroup

lemma fixed (g : B.H) : g.val (B.root:K) = B.root := g.property
lemma fixed_inv (g : B.H) : (g.val)⁻¹ (B.root:K) = B.root :=
  B.fixed g⁻¹

lemma root_ne : (B.root:K) ≠ 0 := by
  intro h
  have he := B.square
  rw [h] at he
  norm_num at he

lemma polar (τ : Gal(K/ℚ)) : τ (B.root:K) = B.root ∨ τ (B.root:K) = -(B.root:K) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,B.square,map_ofNat]

lemma neg_inv : B.flip⁻¹ (B.root:K) = -(B.root:K) := by
  change B.flip.symm (B.root:K) = _
  rw [AlgEquiv.symm_apply_eq,map_neg,B.neg,neg_neg]

def both : B.H ⊕ B.H ≃ Gal(K/ℚ) where
  toFun := Sum.elim (fun g => g.val) (fun g => B.flip * g.val)
  invFun g := if h : g (B.root:K) = B.root then .inl ⟨g,h⟩ else
    .inr ⟨B.flip⁻¹*g,by
      change B.flip⁻¹ (g (B.root:K)) = B.root
      rw [(B.polar g).resolve_left h,map_neg,B.neg_inv,neg_neg]⟩
  left_inv g := by
    cases g with
    | inl a =>
      dsimp only [Sum.elim_inl]
      rw [dite_eq_left (B.fixed a)]
    | inr a =>
      have hn : (B.flip * a.val) (B.root:K) ≠ B.root := by
        change B.flip (a.val (B.root:K)) ≠ B.root
        rw [B.fixed,B.neg]
        exact neg_ne_self.mpr B.root_ne
      simp only [Sum.elim_inr,dite_eq_right hn,inv_mul_cancel_left]
  right_inv g := by
    dsimp only
    split <;> simp

lemma full_size [IsGalois ℚ K] : Module.finrank ℚ K = 2 * Fintype.card B.H := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Fintype.card_congr B.both,
    Fintype.card_sum,two_mul]

variable [IsGalois ℚ K] (v : FinPlace K)

def allEmb (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

def index : B.H ⊕ B.H ≃ (K →+* ℂ_[v.resPrime]) := B.both.trans (allEmb v)

lemma index_inl (τ : B.H) : B.index v (.inl τ) = emb v τ.val := rfl
lemma index_inr (τ : B.H) :
    B.index v (.inr τ) = (emb v τ.val).comp B.flip.symm.toRingHom := by
  ext x
  change emb v (B.flip * τ.val) x = _
  rw [emb_apply,mul_inv_rev]
  rfl

def selected := Finset.univ.image (fun τ : B.H => emb v τ.val)

lemma slot_injective : Function.Injective (fun τ : B.H => emb v τ.val) :=
  fun _ _ h => Subtype.ext ((allEmb v).injective h)

lemma card_selected : (B.selected v).card = Fintype.card B.H := by
  rw [selected,Finset.card_image_of_injective _ (B.slot_injective v),Finset.card_univ]

omit [IsGalois ℚ K] in
lemma selected_mem (τ : B.H) : emb v τ.val ∈ B.selected v :=
  Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩

omit [IsGalois ℚ K] in
lemma root_image (τ : B.H) :
    emb v τ.val (B.root:K) = emb v 1 (B.root:K) := by
  rw [emb_apply,emb_apply,B.fixed_inv,inv_one]
  rfl

omit [IsGalois ℚ K] in
lemma root_mem {σ : K →+* ℂ_[v.resPrime]} (hs : σ ∈ B.selected v) :
    σ B.root = emb v 1 (B.root:K) := by
  obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hs
  exact B.root_image v τ

lemma root_other (τ : B.H) :
    B.index v (.inr τ) (B.root:K) = -emb v 1 (B.root:K) := by
  rw [B.index_inr]
  change emb v τ.val (B.flip⁻¹ (B.root:K)) = _
  rw [B.neg_inv,map_neg,B.root_image]

end QuadraticBase
end
end OAI.NumberTheory.Beal
end

/- QuadraticInput.lean -/
section
namespace OAI.NumberTheory.Beal
open Real NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical Matrix BigOperators
noncomputable section

structure QFlag (K : Type) [Field K] where
  mat : Matrix (Fin 2) (Fin 2) (𝓞 K)
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c

variable {K : Type} [Field K] [NumberField K]

namespace QFlag
variable (F : QFlag K)

abbrev α := F.mat 0
abbrev β := F.mat 1

def cross (z : Fin 2 → 𝓞 K) := F.α 0 * z 1 - F.α 1 * z 0
def pivot (z : Fin 2 → 𝓞 K) := z 0 * F.β 1 - z 1 * F.β 0
def wedge (z : Fin 2 → K) := (F.α 0:K) * z 1 - (F.α 1:K) * z 0

theorem det_eq : F.α 0 * F.β 1 - F.α 1 * F.β 0 = 1 := by
  simpa only [Matrix.det_fin_two] using F.det

theorem coords (z : Fin 2 → 𝓞 K) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot,cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · linear_combination -z 0 * F.det_eq
  linear_combination -z 1 * F.det_eq

def Fits (B : QuadraticBase K) (v : FinPlace K) (z : Fin 2 → 𝓞 K) : Prop :=
  F.pivot z ≠ 0 ∧ v.abv (F.pivot z) = max (v.abv (z 0)) (v.abv (z 1)) ∧
  ∃ x : PadicAlgCl v.resPrime.val,
    v.embedding (F.cross z) = v.embedding (F.pivot z) * x ∧
    ‖x‖ ≤ exp (-F.c) ∧
    ∀ J : Jet v.resPrime.val, ‖J.D (v.embedding B.root)‖ ≤ 1 → ‖J.D x‖ ≤ exp (-F.d)

def numbers : Spectral.Flag where
  mat := 1
  det := Matrix.det_one
  w := F.w
  c := F.c
  d := F.d
  w_nonneg := F.w_nonneg
  c_nonneg := F.c_nonneg
  d_le := F.d_le

def psi (D : Band) := F.numbers.psi D

def fee (σ : K →+* ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i => σ (F.α i)
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ star a‖ / 2

def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0

theorem Null.psi_eq_zero {F : QFlag K} (h : F.Null) (D : Band) : F.psi D = 0 := by
  simp [psi,numbers,Spectral.Flag.psi,h.1,h.2.1,h.2.2]

end QFlag

def QStable (D : Band) (flag : FinPlace K → QFlag K) : Prop :=
  ∃ ρ > D.width / 2, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
      (if (flag v).wedge z = 0 then -(flag v).w/2 else (flag v).w/2)

structure QInput (K : Type) [Field K] [NumberField K] where
  B : QuadraticBase K
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → QFlag K
  fixed : ∀ v (τ : B.H) i j, τ.val ((flag v).mat i j:K) = (flag v).mat i j
  fits : ∀ v, (flag v).Fits B v x
  stable : QStable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : B.H → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ.val (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0

namespace QInput
variable (s : QInput K)

abbrev Rows := Fin s.m ⊕ Fin 2
abbrev k := Fintype.card s.B.H
abbrev Δ := s.band.width / 2

theorem two_k [IsGalois ℚ K] : 2 * (s.k : ℝ) = Module.finrank ℚ K := by
  exact_mod_cast s.B.full_size.symm

theorem k_pos : 0 < (s.k : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := s.B.H)

theorem delta_pos : 0 < s.Δ := half_pos s.band.width_pos

def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x => σ x
  1 + Tᴴ * T

def j : ℝ := 𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2
def S (v : FinPlace K) : ℝ := 𝔼 σ : K →+* ℂ, (s.flag v).fee σ (s.Xi σ)
def δ (v : FinPlace K) : ℝ := Spectral.delta v (fun i => s.x i)


 
def rel (v : FinPlace K) := log (v.abv (discr K)) - s.k * log (v.abv 12)

def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - 2 * (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + s.band.len + log 12 + 4 * Spectral.theta s.band)

end QInput

def QuadraticInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : QInput K), s.Bound
end
end OAI.NumberTheory.Beal
end
