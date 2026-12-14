import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SingularBasic

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SingularUnit (Apache-2.0). -/

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

namespace Ramanujan

open Finset

variable {R S : Type} [CommRing R] [CommRing S]

/-- A surjection of finite commutative rings is surjective on units. -/
lemma units_surjective [Finite R] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro y
  obtain ⟨a,ha⟩ := hf (y:S)
  obtain ⟨b,hb⟩ := hf ((y⁻¹:Sˣ):S)
  let c := a*b
  have hc : f c = 1 := by rw [show c = a*b from rfl, map_mul, ha, hb, y.mul_inv]
  obtain ⟨m,n,hmn⟩ : ∃ m n : ℕ, c^(m+n+1) = c^m := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => c^k)
    rcases lt_or_gt_of_ne hij with h|h
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt h
      exact ⟨i,n,he.symm⟩
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt h
      exact ⟨j,n,he⟩
  let u := 1 + c * (a - c^n)
  have hcop : IsCoprime u c := by
    refine ⟨1, -(a - c^n), ?_⟩
    unfold u
    ring
  have hdiv : u ∣ c^(m+2) := by
    refine ⟨c^m*b, ?_⟩
    rw [pow_add, sq]
    unfold u
    rw [pow_succ, pow_add] at hmn
    have e : c = a*b := rfl
    linear_combination b * hmn + c^m * c * e
  have hu := hcop.pow_right.isUnit_of_dvd hdiv
  refine ⟨hu.unit, Units.ext ?_⟩
  change f (hu.unit:R) = (y:S)
  rw [hu.unit_spec]
  simp [u, hc, ha]

lemma sum_transport {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (φ : G →* H) (hs : Function.Surjective φ) (w : H → ℂ) :
    (∑ x : G, w (φ x)) / (Fintype.card G:ℂ) = (∑ y : H, w y) / (Fintype.card H:ℂ) := by
  have h₁ (y : H) : ∑ x : G, w (φ x * y) = ∑ x : G, w (φ x) := by
    obtain ⟨u,rfl⟩ := hs y
    exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun x => congrArg w (map_mul φ x u).symm
  have h₂ (x : G) : ∑ y : H, w (φ x * y) = ∑ y : H, w y :=
    Fintype.sum_equiv (Equiv.mulLeft (φ x)) _ _ fun _ => rfl
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  calc
    _ = ∑ y : H, ∑ x : G, w (φ x * y) := by rw [mul_comm]; simp_rw [h₁]; simp
    _ = _ := by rw [sum_comm]; simp_rw [h₂]; simp [mul_comm]

lemma unitMean_map [Finite R] [Finite S] (f : R →+* S) (hf : Function.Surjective f)
    (w : S → ℂ) : unitMean (fun x => w (f x)) = unitMean w := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite S
  rw [unitMean_eq, unitMean_eq]
  exact sum_transport (Units.map f.toMonoidHom) (units_surjective f hf) (fun u => w u)

/-- Third absolute moment of the finite Fourier transform of the uniform measure on units. -/
def moment (A : Type) [CommRing A] : ℝ :=
  ∑ᶠ χ : AddChar A ℂ, ‖unitMean χ‖ ^ 3

lemma moment_eq (A : Type) [CommRing A] [Finite A] :
    moment A = ∑ χ : AddChar A ℂ, ‖unitMean χ‖ ^ 3 :=
  finsum_eq_sum_of_fintype _

lemma moment_nonneg (A : Type) [CommRing A] [Finite A] : 0 ≤ moment A := by
  rw [moment_eq]
  exact sum_nonneg fun _ _ => by positivity

lemma sum_injected {α β : Type} [Fintype β] (T : Finset α)
    (f : α → ℝ) (g : β → ℝ) (hg : ∀ y, 0 ≤ g y)
    (ι : α → β) (hi : Set.InjOn ι ↑T) (h : ∀ x ∈ T, f x = g (ι x)) :
    ∑ x ∈ T, f x ≤ ∑ y : β, g y := by
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s:=T.image ι) hg)
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl h)

lemma moment_surj [Finite R] [Finite S] (f : R →+* S) (hf : Function.Surjective f) :
    moment S ≤ moment R := by
  rw [moment_eq, moment_eq]
  refine sum_injected _ _ _ (fun _ => by positivity)
    (fun χ => χ.compAddMonoidHom f.toAddMonoidHom)
    (AddChar.compAddMonoidHom_injective_left f.toAddMonoidHom hf).injOn ?_
  intro χ _
  change ‖unitMean χ‖^3 = ‖unitMean (fun x => χ (f x))‖^3
  rw [unitMean_map f hf]

lemma unitMean_prod [Finite R] [Finite S] (g : R → ℂ) (h : S → ℂ) :
    unitMean (fun z : R × S => g z.1 * h z.2) = unitMean g * unitMean h := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite S
  have hsum : ∑ u : (R × S)ˣ, g (u:R × S).1 * h (u:R × S).2 =
      ∑ u : Rˣ × Sˣ, g u.1 * h u.2 :=
    Fintype.sum_equiv MulEquiv.prodUnits.toEquiv _ _ (fun _ => rfl)
  rw [unitMean_eq, unitMean_eq, unitMean_eq, hsum, Fintype.sum_prod_type,
    ← Fintype.sum_mul_sum (fun x : Rˣ => g x) (fun y : Sˣ => h y),
    Fintype.card_congr (MulEquiv.prodUnits (M:=R) (N:=S)).toEquiv,
    Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

def splitChar (χ : AddChar (R × S) ℂ) : AddChar R ℂ × AddChar S ℂ :=
  (χ.compAddMonoidHom (AddMonoidHom.inl R S), χ.compAddMonoidHom (AddMonoidHom.inr R S))

lemma splitChar_eq (χ : AddChar (R × S) ℂ) (x : R × S) :
    χ x = (splitChar χ).1 x.1 * (splitChar χ).2 x.2 := by
  change χ x = χ (x.1,0) * χ (0,x.2)
  rw [← AddChar.map_add_eq_mul]
  simp

lemma splitChar_injective : Function.Injective (splitChar (R:=R) (S:=S)) := by
  intro χ ψ h
  exact AddChar.ext _ _ fun x => by rw [splitChar_eq χ, splitChar_eq ψ, h]

lemma moment_prod (A B : Type) [CommRing A] [CommRing B] [Finite A] [Finite B] :
    moment (A × B) ≤ moment A * moment B := by
  rw [moment_eq, moment_eq, moment_eq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_injected _ _ _ (fun _ => by positivity) splitChar splitChar_injective.injOn ?_
  intro χ _
  have h : unitMean χ = unitMean (splitChar χ).1 * unitMean (splitChar χ).2 := by
    rw [← unitMean_prod]
    exact congrArg unitMean (funext (splitChar_eq χ))
  rw [h, norm_mul, mul_pow]

lemma units_parseval (A : Type) [CommRing A] [Fintype A] :
    ∑ χ : AddChar A ℂ, ‖∑ u : Aˣ, χ u‖^2 =
      (Fintype.card Aˣ:ℝ) * Fintype.card A := by
  have hrow (u : Aˣ) :
      ∑ χ : AddChar A ℂ, ∑ v : Aˣ, χ ((u:A) - v) = (Fintype.card A:ℂ) := by
    rw [sum_comm]
    simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, Units.val_inj]
    simp
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, Fintype.sum_mul_sum, ← AddChar.inv_apply_eq_conj,
    ← div_eq_mul_inv, ← AddChar.map_sub_eq_div]
  rw [sum_comm]
  simp_rw [hrow]
  simp

lemma unitMean_parseval (A : Type) [CommRing A] [Fintype A] :
    ∑ χ : AddChar A ℂ, ‖unitMean χ‖^2 =
      (Fintype.card A:ℝ) / Fintype.card Aˣ := by
  simp_rw [unitMean_eq, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, units_parseval]
  have hu : (Fintype.card Aˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma unitMean_trivial (A : Type) [CommRing A] [Finite A] :
    unitMean (0 : AddChar A ℂ) = 1 := by
  let _ := Fintype.ofFinite A
  simp [unitMean_eq, Fintype.card_ne_zero]

lemma unit_nontrivial_bound [Fintype R] {χ : AddChar R ℂ} (hχ : χ ≠ 0) :
    ‖unitMean χ‖ ≤ (Fintype.card R:ℝ) / Fintype.card Rˣ - 1 := by
  let U := (univ : Finset Rˣ).image (fun u : Rˣ => (u:R))
  have hU : U.card = Fintype.card Rˣ := by
    unfold U
    rw [card_image_of_injective _ Units.val_injective, card_univ]
  have hu : (0:ℝ) < Fintype.card Rˣ := Nat.cast_pos.mpr Fintype.card_pos
  have htotal : ∑ x ∈ U, χ x + ∑ x ∈ univ \ U, χ x = 0 := by
    rw [add_comm, sum_sdiff (subset_univ U), AddChar.sum_eq_zero_iff_ne_zero.mpr hχ]
  have hunits : ∑ x ∈ U, χ x = ∑ u : Rˣ, χ u := sum_image Units.val_injective.injOn
  rw [hunits] at htotal
  have hcard : (univ \ U).card = Fintype.card R - Fintype.card Rˣ := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, hU]
  have hle : Fintype.card Rˣ ≤ Fintype.card R :=
    Fintype.card_le_of_injective _ Units.val_injective
  rw [unitMean_eq, norm_div, Complex.norm_natCast, eq_neg_of_add_eq_zero_left htotal, norm_neg]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) hu.le).trans
  simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub hle]
  rw [sub_div, div_self hu.ne']

/-- The nonconstant coefficients are bounded by the nonunit-to-unit ratio.
The same ratio is the sum of their squared absolute values. -/
lemma moment_le (A : Type) [CommRing A] [Fintype A] :
    moment A ≤ 1 + ((Fintype.card A:ℝ) / Fintype.card Aˣ - 1)^2 := by
  let D := (Fintype.card A:ℝ) / Fintype.card Aˣ - 1
  let T := (univ : Finset (AddChar A ℂ)).erase 0
  have h₁ : ‖unitMean (0 : AddChar A ℂ)‖ = 1 := by rw [unitMean_trivial, norm_one]
  have h₂ : ∑ χ ∈ T, ‖unitMean χ‖^2 = D := by
    have hp := unitMean_parseval A
    rw [← add_sum_erase _ _ (mem_univ (0 : AddChar A ℂ)), h₁, one_pow] at hp
    exact eq_sub_of_add_eq' hp
  have h₃ : ∑ χ ∈ T, ‖unitMean χ‖^3 ≤ D^2 := by
    calc
      _ ≤ ∑ χ ∈ T, ‖unitMean χ‖^2 * D := by
        refine sum_le_sum fun χ hχ => ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (unit_nontrivial_bound (mem_erase.mp hχ).1) (sq_nonneg _)
      _ = _ := by rw [← sum_mul, h₂, sq]
  rw [moment_eq, ← add_sum_erase _ _ (mem_univ (0 : AddChar A ℂ)), h₁, one_pow]
  exact add_le_add le_rfl h₃

lemma moment_local [Finite R] [Finite S] (f : R →+* S) (hf : Function.Surjective f)
    (hu : ∀ x : R, IsUnit x ↔ f x ≠ 0) :
    moment R ≤ 1 + (1 / ((Nat.card S:ℝ) - 1))^2 := by
  let _ := Fintype.ofFinite R
  let H := f.toAddMonoidHom.ker
  have hcard : Nat.card H * Nat.card S = Nat.card R :=
    AddSubgroup.card_ker_mul_card_of_surjective (f:=f.toAddMonoidHom) hf
  have hsub : Fintype.card H ≤ Fintype.card R :=
    Fintype.card_le_of_injective (fun u : H => (u:R)) Subtype.val_injective
  have he : Fintype.card Rˣ = Fintype.card R - Fintype.card H := by
    let e : Rˣ ≃ {x : R // x ∉ H} := {
      toFun := fun u => ⟨u,(hu _).mp u.isUnit⟩
      invFun := fun v => ((hu v.val).mpr v.property).unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl (fun x => x ∈ H)]
  have hdecomp : (Fintype.card Rˣ:ℝ) + Nat.card H = Fintype.card R := by
    rw [he, Nat.cast_sub hsub, Nat.card_eq_fintype_card, sub_add_cancel]
  have hh : (Nat.card H:ℝ) * Nat.card S = Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  have hR : (Fintype.card Rˣ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (Nat.card S:ℝ) - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, mul_one] at hh
    exact hR (by linarith)
  have hratio : (Fintype.card R:ℝ) / Fintype.card Rˣ - 1 = 1 / ((Nat.card S:ℝ) - 1) := by
    rw [div_sub_one hR, div_eq_div_iff hR hs]
    rw [sub_eq_of_eq_add' hdecomp.symm]
    linarith
  apply (moment_le R).trans_eq
  rw [hratio]

end Ramanujan

end CMGold
end
