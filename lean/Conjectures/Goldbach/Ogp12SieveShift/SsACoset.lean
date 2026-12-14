import Conjectures.Goldbach.Ogp12SieveShift.SsATwist
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRayCharacterOrthogonality

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped Classical
open GaussianChen Finset Filter OAI.SevenEighths.RayOrthogonality
noncomputable section

lemma ss_coset {R : Type} [CommRing R] (E : R → Prop) (hu : ∀ x, E x → IsUnit x)
    (hc : ∀ x y z t, E x → E y → E z → x*y = z*t → E t)
    {w : Rˣ} (hw : E w.val) :
    ∃ H : Subgroup Rˣ,
      Nat.card {u : Rˣ // E u.val} = Nat.card H ∧
      ∀ z : R, E z ↔ inUnitSubgroup H ((w⁻¹).val*z) := by
  let H : Subgroup Rˣ :=
    { carrier := {u : Rˣ | E (u.val * w.val)}
      one_mem' := by simp [hw]
      mul_mem' := by
        intro u v h₁ h₂
        exact hc _ _ _ _ h₁ h₂ hw (by rw [Units.val_mul]; ring)
      inv_mem' := by
        intro u h
        change E ((u⁻¹ : Rˣ).val * w.val)
        refine hc _ _ _ _ hw hw h ?_
        rw [mul_mul_mul_comm, u.mul_inv, one_mul] }
  have h : Nat.card {u : Rˣ // E u.val} = Nat.card H := by
    apply Nat.card_congr
    exact {
      toFun := fun x => ⟨x.val * w⁻¹, show E ((x.val * w⁻¹).val * w.val) by
        rw [← Units.val_mul, inv_mul_cancel_right]; exact x.property⟩
      invFun := fun u => ⟨u.val * w, u.property⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_right ..)
      right_inv := fun u => Subtype.ext (mul_inv_cancel_right ..) }
  refine ⟨H, h, fun z => ?_⟩
  constructor
  · intro he
    obtain ⟨u,rfl⟩ := hu z he
    refine ⟨u * w⁻¹, by rw [Units.val_mul,mul_comm], ?_⟩
    change E ((u * w⁻¹).val * w.val)
    rwa [← Units.val_mul, inv_mul_cancel_right]
  · rintro ⟨u,hu',hu⟩
    change E (u.val * w.val) at hu
    rwa [hu',mul_comm _ z, mul_assoc, w.inv_mul, mul_one] at hu

theorem ss_char_expansion {X : ℕ} {d : GaussianInt} [Finite (GMod d)]
    {E : GMod d → Prop} (H : Subgroup (GMod d)ˣ) (w : (GMod d)ˣ)
    (h : ∀ z : GMod d, E z ↔ inUnitSubgroup H ((w⁻¹).val*z)) :
    (Nat.card ((GMod d)ˣ ⧸ H) : ℂ) *
      ((∑ p ∈ (gPrimeBall X).filter (fun p => E (gModMk d p)), Real.log (gnorm p : ℝ) : ℝ) : ℂ) =
    ∑ χ : characters H, (χ : GaussianChar d) (w⁻¹).val * ssTwist X χ.val := by
  simp only [ssTwist, Finset.mul_sum]
  rw [sum_comm, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hu := sum_characters H ((w⁻¹).val * gModMk d p)
  rw [← h] at hu
  simp only [map_mul] at hu
  calc
    _ = (Real.log (gnorm p : ℝ) : ℂ) *
        (∑ χ : characters H, (χ : GaussianChar d) (w⁻¹).val * gCharEval χ.val p) := by
      unfold gCharEval
      rw [hu]
      split <;> ring
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring

theorem ss_char_bound {X : ℕ} {d : GaussianInt} (hd : d ≠ 0) [Finite (GMod d)]
    {E : GMod d → Prop} (H : Subgroup (GMod d)ˣ) (w : (GMod d)ˣ)
    (h : ∀ z : GMod d, E z ↔ inUnitSubgroup H ((w⁻¹).val*z))
    {V : ℝ} (hV : ∀ χ : GaussianChar d,
      ‖ssTwist X χ - (if χ = 1 then 4 * (gTheta X : ℂ) else 0)‖ ≤ V) :
    let S := ∑ p ∈ (gPrimeBall X).filter (fun p => E (gModMk d p)), Real.log (gnorm p : ℝ)
    |(Nat.card ((GMod d)ˣ ⧸ H) : ℝ) * S - 4 * gTheta X| ≤
      (Nat.card ((GMod d)ˣ ⧸ H) : ℝ) * V := by
  intro S
  let m := Nat.card ((GMod d)ˣ ⧸ H)
  let M := fun χ : characters H =>
    (if χ.val = 1 then 4 * (gTheta X : ℂ) else 0)
  have hM : ∑ χ : characters H, χ.val (w⁻¹).val * M χ = 4 * (gTheta X : ℂ) := by
    rw [sum_eq_single 1]
    · simp only [M, Subgroup.coe_one, ite_true, MulChar.one_apply (w⁻¹).isUnit, one_mul]
    · intro χ _ hχ
      simp [M,hχ]
    · simp
  have he : ((m * S - 4 * gTheta X : ℝ) : ℂ) =
      ∑ χ : characters H, χ.val (w⁻¹).val * (ssTwist X χ.val - M χ) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hM, ← ss_char_expansion H w h]
  change |(m:ℝ) * S - 4 * gTheta X| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ : characters H, V := by
      refine sum_le_sum fun χ _ => ?_
      rw [norm_mul, norm_gChar_apply hd, ite_eq_left (w⁻¹).isUnit, one_mul]
      exact hV χ.val
    _ = _ := by rw [sum_const, card_univ, card_characters, nsmul_eq_mul]

theorem ss_ray_of_zeroFree (hz : SsZeroFree) : SsRay := by
  intro ε hε
  filter_upwards [ss_twist hz hε] with X hX
  intro d hd hdX E hu hc
  let := finite_gMod hd
  by_cases h : ∃ x, E x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨w,rfl⟩ := hu x hx
    obtain ⟨H,he,hE⟩ := ss_coset E hu hc (w:=w) hx
    have hb := ss_char_bound hd H w hE (hX d hd hdX)
    let m := Nat.card ((GMod d)ˣ ⧸ H)
    have hm : 0 < (m:ℝ) := by exact_mod_cast (ray_card_pos H)
    have hs : 0 < (Nat.card H : ℝ) := by exact_mod_cast (Nat.card_pos (α:=H))
    have hmain : 4 * gTheta X * (Nat.card {u : (GMod d)ˣ // E u.val} : ℝ) /
        (Nat.card (GMod d)ˣ : ℝ) = 4 * gTheta X / (m:ℝ) := by
      rw [he, H.card_eq_card_quotient_mul_card_subgroup, Nat.cast_mul]
      change _ / ((m : ℝ) * _) = _
      field_simp
    rw [hmain, ← mul_le_mul_iff_right₀ hm, ← abs_of_pos hm, ← abs_mul, mul_sub,
      abs_of_pos hm, mul_div_cancel₀ _ hm.ne']
    exact hb
  · push Not at h
    have hi : IsEmpty {u : (GMod d)ˣ // E u.val} := ⟨fun u => h _ u.property⟩
    simp [h]
    positivity

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
