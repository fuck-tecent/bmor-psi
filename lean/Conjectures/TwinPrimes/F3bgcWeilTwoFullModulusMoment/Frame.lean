import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SameRadius
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Relative

namespace FullMoment.Affine.HVar
open Filter Topology Finset FullMoment.Forms FullMoment.Forms.Koszul Dwork
open scoped Classical
noncomputable section

variable {I U J : Type} {a : I → ℝ} {b : U → ℝ} {ρ σ τ : ℝ} {π : K}

def domSpace (a : I → ℝ) (ha : ∀ i, 0 < a i) : Submodule K (I → K) where
  carrier := {x | Dom a x}; add_mem' := fun hx hy => Dom.add hx hy ha
  zero_mem' := Dom.zero _
  smul_mem' := fun c _ hx => Dom.smul hx c

def Op.toDom {F : (I → K) → U → K} (hf : Op a b σ F)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    ↥(domSpace a ha) →ₗ[K] ↥(domSpace b hb) where
  toFun x := ⟨F x.val,hf.dom x.property⟩
  map_add' x y := Subtype.ext (hf.add x.property y.property)
  map_smul' c x := Subtype.ext (hf.smul c x.property)

abbrev RV (ha : ∀ i, 0 < a i) (hr : 1 < ρ) := ↥(domSpace (radial a ρ) (radial_pos ha hr))
abbrev Row (I : Type) := I × ℤ → K
abbrev ROp (I : Type) := Row I → Row I

def radialEuler (x : Row I) (u : I × ℤ) : K := u.2 * x u

lemma radialEuler_op (ha : ∀ i, 0 < a i) (hr : 1 < ρ) :
    Op (radial a ρ) (radial a ρ) 1 radialEuler where
  nonneg := zero_le_one
  add _ _ := by funext u; simp [radialEuler,mul_add]
  smul c _ _ := by funext u; simp [radialEuler];ring
  bound _ hx := by
    rw [one_mul]
    intro u
    rw [radialEuler,norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _))
      (radial_pos ha hr _).le).trans (hx u)

inductive Plan (h : J) (ρ σ : ℝ) :
    (A : Finset J) → {I : Type} → (I → ℝ) → (J → ROp I) → Prop where
  | done {I : Type} [Fintype I] (a : I → ℝ) (L : J → ROp I) :
      Plan h ρ σ {h} a L
  | step {I U : Type} {A : Finset J} {a : I → ℝ} {b : U → ℝ}
      {L : J → ROp I} {M : J → ROp U} (i : J) (hi : i ∈ A.erase h)
      (hb : ∀ u, 0 < b u)
      (κ : ROp I) (η : Row U → Row I) (P : Row I → Row U)
      (hs : Split (radial a ρ) (radial b ρ) (L i) σ κ η P)
      (hS : ∀ x, Dom (radial b ρ) x → η (slideH 1 x) = slideH 1 (η x))
      (hE : ∀ x, Dom (radial b ρ) x → η (radialEuler x) = radialEuler (η x))
      (hM : ∀ j ∈ (A.erase i).erase h, Op (radial b ρ) (radial b ρ) σ (M j))
      (hL : ∀ j ∈ (A.erase i).erase h, ∀ x, Dom (radial b ρ) x → L j (η x) = η (M j x))
      (next : Plan h ρ σ (A.erase i) b M) : Plan h ρ σ A a L

variable [Fintype J]

structure Frame (h : J) (A : Finset J) (e : Order J) (ha : ∀ i, 0 < a i) (hr : 1 < ρ)
    (π : K) (σ : ℝ) (L F : J → ROp I) (Q : ROp I)
    (D : K → J → Module.End K (RV ha hr)) : Prop where
  flat : ∀ c, Flat e A (D c)
  correct : ∀ j ∈ A.erase h, ∃ τ, τ < σ ∧
    Op (radial a ρ) (radial a ρ) τ (fun x => F j x - L j x)
  shift : ∀ j ∈ A.erase h, ∀ x, Dom (radial a ρ) x → F j (slideH 1 x) = slideH 1 (F j x)
  coeff : ∃ τ, Op (radial a ρ) (radial a ρ) τ Q
  hshift : ∀ x, Dom (radial a ρ) x → Q (slideH 1 x) = slideH 1 (Q x)
  tdir : ∀ c, ∀ j ∈ A.erase h, ∀ x : RV ha hr, (D c j x).val = π • slideH 1 (F j x.val)
  hdir : ∀ c, ∀ x : RV ha hr,
    (D c h x).val = radialEuler x.val + Q x.val + (π*c) • slideH 1 x.val


end
end FullMoment.Affine.HVar
