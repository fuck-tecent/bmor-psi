import Conjectures.Erdos.P20.Spectrum
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.LinearAlgebraSpectralBooks
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat

/-
SPDX-License-Identifier: Apache-2.0
See https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: selected the indicated source lemmas and grouped them, narrowed
dependencies, and ported to 4.36. The planar spectrum is constructed here
from the arithmetic tensor geometry theorem, not from the circuit route.
-/

/-
Bridge from arithmetic tensor geometry to the finite-site sunflower
argument. The layout at an embedded set of sites reads just its local
coordinate. The block lemma for tight profiles supplies exact additivity,
rather than a comparison valid only up to a dimension factor.
-/
noncomputable section
namespace OAI.Combinatorics.Sunflower.PlanarProfile
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped Classical NNReal

variable {I : Type} [Fintype I] [Nontrivial I]
variable (v : Profile) (x : I ↪ Plane)

abbrev Arr (X : Raw.{0} I ℂ) := ∀ i, X.Leg i
abbrev place (X : Raw.{0} I ℂ) : Layout Plane (Arr X) :=
  Layout.pi fun i => Layout.atom (x i) (X.Leg i)
abbrev sites : Finset Plane := Finset.univ.map x

theorem supported (X : Raw.{0} I ℂ) : (place x X).supp ⊆ sites x := by
  rintro a ⟨y,z,h⟩
  by_contra n
  apply h
  intro i e
  exact False.elim (n (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e.symm⟩))

theorem diameter (hv : v.Tight) : 0 < v.overhead (sites x) := by
  apply hv.pos
  rw [sites,Finset.card_map,Finset.card_univ]
  exact Nat.succ_le_of_lt (Fintype.one_lt_card (α := I))

theorem rel_price {X Y : Raw.{0} I ℂ} [Nonempty (Arr X)] [Nonempty (Arr Y)]
    (h : X.Restricts Y) : v.ρ (place x X) X.coeff ≤ v.ρ (place x Y) Y.coeff := by
  rcases h with ⟨M,hM⟩
  apply v.mono
  rw [Layout.res_iff]
  refine ⟨fun p => ∏ i, M i (p.2 i) (p.1 i), ?_, hM⟩
  apply Layout.pure_prod (T := fun i (p : Arr Y × Arr X) => M i (p.2 i) (p.1 i))
  intro i _
  apply Layout.At.pure (s := x i)
  intro p q hp
  exact congrArg₂ (M i) (hp.2 i rfl) (hp.1 i rfl)

def fee (X : Raw.{0} I ℂ) : ℝ≥0 :=
  ⟨if Nonempty (Arr X) then
     v.ρ (place x X) X.coeff ^ (v.overhead (sites x))⁻¹
   else 0, by
     by_cases h : Nonempty (Arr X)
     · rw [ite_eq_left h]
       exact Real.rpow_nonneg (v.nonneg _ _) _
     · rw [ite_eq_right h] <;> exact le_rfl⟩

theorem fee_real (X : Raw.{0} I ℂ) [Nonempty (Arr X)] :
    (fee v x X : ℝ) = v.ρ (place x X) X.coeff ^ (v.overhead (sites x))⁻¹ := by
  exact ite_eq_left (show Nonempty (Arr X) from inferInstance)

theorem fee_zero (hv : v.Tight) {X : Raw.{0} I ℂ} (h : X.coeff = 0) : fee v x X = 0 := by
  by_cases hx : Nonempty (Arr X)
  · apply NNReal.eq
    rw [fee_real,h,v.zero,Real.zero_rpow (inv_ne_zero (diameter v x hv).ne')]
    rfl
  · apply NNReal.eq
    exact ite_eq_right hx

theorem hasArr {X : Raw.{0} I ℂ} (h : X.coeff ≠ 0) : Nonempty (Arr X) :=
  Classical.byContradiction fun n => h (funext fun z => False.elim (n ⟨z⟩))

theorem fee_mono (hv : v.Tight) {X Y : Raw.{0} I ℂ}
    (h : X.Restricts Y) : fee v x X ≤ fee v x Y := by
  by_cases hx : X.coeff = 0
  · rw [fee_zero v x hv hx]; exact bot_le
  have hy : Y.coeff ≠ 0 := by
    intro hy
    rcases h with ⟨M,hM⟩
    exact hx (funext fun z => by simpa [hy] using hM z)
  have nx := hasArr hx
  have ny := hasArr hy
  change (fee v x X : ℝ) ≤ (fee v x Y : ℝ)
  rw [fee_real,fee_real]
  exact Real.rpow_le_rpow (v.nonneg ..) (rel_price v x h) (inv_nonneg.mpr (diameter v x hv).le)

def evaluate (hv : v.Tight) : TensorClass.{0} I ℂ → ℝ≥0 :=
  Quotient.lift (fee v x) fun _ _ h =>
    le_antisymm (fee_mono v x hv h.1) (fee_mono v x hv h.2)

theorem eval_real (hv : v.Tight) (X : Raw.{0} I ℂ) [Nonempty (Arr X)] :
    (evaluate v x hv (ofRaw X) : ℝ) =
    v.ρ (place x X) X.coeff ^ (v.overhead (sites x))⁻¹ := fee_real v x X

theorem eval_zero (hv : v.Tight) : evaluate v x hv 0 = 0 :=
  fee_zero v x hv (X := Raw.zero I ℂ) rfl

theorem eval_one (hv : v.Tight) : evaluate v x hv 1 = 1 := by
  let U := Raw.one.{0} I ℂ
  have : Nonempty (Arr U) := ⟨fun _ => PUnit.unit⟩
  have q : v.ρ (place x U) U.coeff = 1 :=
    le_antisymm (v.le_one ((place x U).pure_const 1)) (v.one_le _ (by
      intro h; exact one_ne_zero (congrFun h (fun _ => PUnit.unit))))
  apply NNReal.eq
  change (evaluate v x hv (ofRaw U) : ℝ) = 1
  rw [eval_real, q, Real.one_rpow]

theorem eval_mul (hv : v.Tight) (a b : TensorClass.{0} I ℂ) :
    evaluate v x hv (a * b) = evaluate v x hv a * evaluate v x hv b := by
  induction a using Quotient.inductionOn with | h X =>
  induction b using Quotient.inductionOn with | h Y =>
  change evaluate v x hv (ofRaw X * ofRaw Y) = evaluate v x hv (ofRaw X) * evaluate v x hv (ofRaw Y)
  by_cases hx : X.coeff = 0
  · rw [(ofRaw_eq_zero_iff X).mpr hx,zero_mul,eval_zero,zero_mul]
  by_cases hy : Y.coeff = 0
  · rw [(ofRaw_eq_zero_iff Y).mpr hy,mul_zero,eval_zero,mul_zero]
  have nx := hasArr hx
  have ny := hasArr hy
  let e : Arr (X.mul Y) ≃ Arr X × Arr Y :=
    ⟨fun z => (fun i => (z i).1, fun i => (z i).2),
     fun p i => (p.1 i,p.2 i), fun _ => rfl, fun _ => rfl⟩
  have : Nonempty (Arr (X.mul Y)) := Nonempty.map e.symm inferInstance
  have he : v.ρ (place x (X.mul Y)) (X.mul Y).coeff =
      v.ρ ((place x X).prod (place x Y)) (tmul X.coeff Y.coeff) := by
    refine v.equiv e ?_ ?_
    · intro s a b h
      exact ⟨fun i hi => congrArg Prod.fst (h i hi), fun i hi => congrArg Prod.snd (h i hi)⟩
    · intro z; rfl
  apply NNReal.eq
  rw [← ofRaw_mul,NNReal.coe_mul,eval_real,eval_real,eval_real,he,v.mul,
      Real.mul_rpow (v.nonneg ..) (v.nonneg ..)]

private theorem has_term {A B : Type} [Fintype A] (f : A → B) (t : A → ℂ) (y : B)
    (h : pushCoeff f t y ≠ 0) : ∃ a, f a = y := by
  by_contra! n
  exact h (by simp [pushCoeff, n])

set_option maxHeartbeats 800000 in
theorem eval_add (hv : v.Tight) (a b : TensorClass.{0} I ℂ) :
    evaluate v x hv (a + b) = evaluate v x hv a + evaluate v x hv b := by
  induction a using Quotient.inductionOn with | h X =>
  induction b using Quotient.inductionOn with | h Y =>
  change evaluate v x hv (ofRaw X + ofRaw Y) = evaluate v x hv (ofRaw X) + evaluate v x hv (ofRaw Y)
  by_cases hx : X.coeff = 0
  · rw [(ofRaw_eq_zero_iff X).mpr hx,zero_add,eval_zero,zero_add]
  by_cases hy : Y.coeff = 0
  · rw [(ofRaw_eq_zero_iff Y).mpr hy,add_zero,eval_zero,add_zero]
  obtain ⟨z⟩ := hasArr hx
  let Z := X.add Y
  let A := X.add ({Y with coeff := 0} : Raw I ℂ)
  let C := ({X with coeff := 0} : Raw I ℂ).add Y
  let t : Bool → Arr Z → ℂ := fun i => if i then A.coeff else C.coeff
  have zn : Nonempty (Arr Z) := ⟨fun i => Sum.inl (z i)⟩
  have an : Nonempty (Arr A) := zn
  have cn : Nonempty (Arr C) := zn
  have aeq : ofRaw A = ofRaw X := by
    rw [show ofRaw A = ofRaw X + ofRaw ({Y with coeff := 0} : Raw I ℂ) from rfl,
      (ofRaw_eq_zero_iff ({Y with coeff := 0} : Raw I ℂ)).mpr rfl,add_zero]
  have ceq : ofRaw C = ofRaw Y := by
    rw [show ofRaw C = ofRaw ({X with coeff := 0} : Raw I ℂ) + ofRaw Y from rfl,
      (ofRaw_eq_zero_iff ({X with coeff := 0} : Raw I ℂ)).mpr rfl,zero_add]
  have ta (y : Arr Z) : t true y ≠ 0 → ∃ w : Arr X, (fun i => Sum.inl (w i)) = y := by
    intro h
    apply has_term _ X.coeff y
    simpa [t,A,Raw.add,sumCoeff,pushCoeff] using! h
  have tc (y : Arr Z) : t false y ≠ 0 → ∃ w : Arr Y, (fun i => Sum.inr (w i)) = y := by
    intro h
    apply has_term _ Y.coeff y
    simpa [t,C,Raw.add,sumCoeff,pushCoeff] using! h
  have hb : Profile.Block (sites x) (place x Z) t := by
    intro p hp i j y w r u d
    obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hp
    have h := r l rfl
    cases i <;> cases j
    · rfl
    · obtain ⟨a,rfl⟩ := tc y u
      obtain ⟨b,rfl⟩ := ta w d
      cases h
    · obtain ⟨a,rfl⟩ := ta y u
      obtain ⟨b,rfl⟩ := tc w d
      cases h
    · rfl
  have he : (∑ i, t i) = Z.coeff := by
    rw [Fintype.sum_bool]
    funext y
    rw [Pi.add_apply]
    simp [t,A,C,Z,Raw.add,sumCoeff,pushCoeff]
  have q := v.direct hb Finset.univ_nonempty.map (supported x Z) (diameter v x hv)
  rw [he,Fintype.sum_bool] at q
  apply NNReal.eq
  rw [NNReal.coe_add,← ofRaw_add,← aeq,← ceq,eval_real,eval_real,eval_real]
  exact q


def point (hv : v.Tight) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop) :=
  ⟨evaluate v x hv, eval_zero v x hv, eval_one v x hv,
    eval_add v x hv,eval_mul v x hv, by
      intro a b
      induction a using Quotient.inductionOn with | h X =>
      induction b using Quotient.inductionOn with | h Y =>
      exact fun h => fee_mono v x hv (X := X) (Y := Y) h⟩

theorem width_eq (hv : v.Tight) (S : Finset Plane) (h : S.Nonempty) :
    v.overhead S = meanWidth S h := by
  rw [hv.overhead, width, dif_pos h]
  rfl

theorem mask_value (S : Finset I) (hS : S.Nonempty) :
    v.ρ (place x (Raw.maskDiagonal ℂ S Bool)) (Raw.maskDiagonal ℂ S Bool).coeff =
    v.ρ (sh (S.map x) Bool) (shared (S.map x) Bool ℂ) := by
  let E := Finset.equivMap x S
  let e : ((S.map x) → Bool) ≃ Arr (Raw.maskDiagonal ℂ S Bool) :=
    { toFun := fun y i hi => y (E ⟨i,hi⟩)
      invFun := fun z j => z (E.symm j).1 (E.symm j).2
      left_inv := by
        intro y; funext j
        change y (E (E.symm j)) = y j
        rw [E.apply_symm_apply]
      right_inv := by
        intro z; funext i hi
        let w : S → Bool := fun j => z j.1 j.2
        exact congrArg w (E.symm_apply_apply ⟨i,hi⟩) }
  have hmask : Nonempty (Arr (Raw.maskDiagonal ℂ S Bool)) := ⟨fun _ _ => true⟩
  symm
  refine v.equiv e ?_ ?_
  · intro a y z h i r
    funext hi
    exact h (E ⟨i,hi⟩) r
  · intro y
    obtain ⟨i,hi⟩ := hS
    erw [Raw.maskDiagonal_coeff_at (K := ℂ) (α := Bool) S hi (e y), shared]
    have he : (∀ a b : S.map x, y a = y b) ↔
        ∀ j : I, ∀ hj : j ∈ S, e y j hj = e y i hi := by
      refine ⟨fun h j hj => h (E ⟨j,hj⟩) (E ⟨i,hi⟩),?_⟩
      intro h a b
      obtain ⟨⟨j,hj⟩,rfl⟩ := E.surjective a
      obtain ⟨⟨k,hk⟩,rfl⟩ := E.surjective b
      exact (h j hj).trans (h k hk).symm
    split <;> split <;> first | rfl | tauto

theorem log_value (hv : v.Tight) (S : Finset I) (hS : S.Nonempty) :
    Real.logb 2 ((point v x hv).val (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))) : ℝ) =
        meanWidth (S.map x) hS.map /
          meanWidth (Finset.univ.map x) Finset.univ_nonempty.map := by
  rw [ofRaw_maskDiagonal_equiv S hS (Fintype.equivOfCardEq (by decide : Fintype.card (Fin 2) = Fintype.card Bool))]
  have ne := hasArr (Raw.maskDiagonal_ne_zero (K := ℂ) S hS Bool)
  change Real.logb 2 (evaluate v x hv (ofRaw (Raw.maskDiagonal ℂ S Bool)) : ℝ) = _
  rw [eval_real, mask_value v x S hS, ← width_eq v hv (S.map x) hS.map,
    ← width_eq v hv (Finset.univ.map x) Finset.univ_nonempty.map, div_eq_mul_inv]
  have hpos := zero_lt_one.trans_le (v.one_le (sh (S.map x) Bool)
    (Profile.shared_ne (S.map x) Bool))
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos, mul_comm]
  rfl

theorem planar_of_tight (hv : v.Tight) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop),
      0 < meanWidth (Finset.univ.map x) Finset.univ_nonempty.map ∧
      ∀ (S : Finset I) (hS : S.Nonempty),
        Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))) : ℝ) =
          meanWidth (S.map x) hS.map /
            meanWidth (Finset.univ.map x) Finset.univ_nonempty.map := by
  refine ⟨point v x hv, ?_, log_value v x hv⟩
  rw [← width_eq v hv]
  exact diameter v x hv

end OAI.Combinatorics.Sunflower.PlanarProfile
end
