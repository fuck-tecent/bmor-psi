import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainClose
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYIdealDesmooth

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField CMGold Filter Finset MaynardClassOrbit
open scoped Classical nonZeroDivisors
noncomputable section
namespace N23Main

variable {K : Type} [Field K] [NumberField K]

def atom (κ : ℝ) {d : 𝓞 K} (a : (QMod d)ˣ) (F : Arch K → ℂ) (I : Ideal (𝓞 K)) (z : 𝓞 K) : ℂ :=
  (vm I:ℂ) * (∑ᶠ u : (𝓞 K)ˣ, if qModMk d (z * (u:𝓞 K)) = a.val then
    F (emb (u:𝓞 K) * direction z) else 0) -
   (κ:ℂ) / (Nat.card (QMod d)ˣ:ℂ) * (∑ᶠ u : (𝓞 K)ˣ, F (emb (u:𝓞 K) * direction z))

def ResidueEstimate (K : Type) [Field K] [NumberField K] (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y →
    ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d:ℝ) ≤ Real.log (X:ℝ)^B →
    ∀ (a : (QMod d)ˣ) {g : Ideal (𝓞 K) → 𝓞 K}, MainGen g → ∀ F : Arch K → ℂ,
      (∀ z, Real.log (X:ℝ)^B < ‖z‖ → F z = 0) →
      (∀ z, ‖F z‖ ≤ Real.log (X:ℝ)^B) →
      (∀ z w, ‖F z - F w‖ ≤ Real.log (X:ℝ)^B * ‖z-w‖) →
      ‖∑ I ∈ classBall (1 : (Ideal (𝓞 K))⁰) Y, atom κ a F I (g I)‖ ≤
        (Y:ℝ) / Real.log (X:ℝ)^A

theorem principal_ball (K : Type) [Field K] [NumberField K] (Y : ℕ) :
    (idealBall K Y).filter (fun I => I.IsPrincipal) = classBall (1 : (Ideal (𝓞 K))⁰) Y := by
  ext I
  rw [classBall, mem_filter, mem_filter, map_one, inv_one]
  apply and_congr_right
  intro hi
  rw [idealClass_eq (mem_idealBall.mp hi).1, ClassGroup.mk0_eq_one_iff]

theorem main_gen_exists (K : Type) [Field K] [NumberField K] :
    ∃ g : Ideal (𝓞 K) → 𝓞 K, MainGen g := by
  have hex (I : Ideal (𝓞 K)) : ∃ z : 𝓞 K, I ≠ 0 → I.IsPrincipal → I = spanI z := by
    by_cases h : I.IsPrincipal
    · obtain ⟨⟨z,hz⟩⟩ := h
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨0,fun _ h' => (h h').elim⟩
  choose g hg using hex
  exact ⟨g,hg⟩

omit [NumberField K] in
private theorem unit_average {d : 𝓞 K} [Fintype (QMod d)ˣ] (χ : QChar d) (κ : ℝ) :
    (∑ a : (QMod d)ˣ, χ a.val) * ((κ:ℂ)/(Nat.card (QMod d)ˣ:ℂ)) =
      if χ = 1 then (κ:ℂ) else 0 := by
  by_cases h : χ = 1
  · subst χ
    have hn : (Fintype.card (QMod d)ˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [MulChar.one_apply_coe,sum_const,card_univ,nsmul_eq_mul,mul_one,
      Nat.card_eq_fintype_card,↓reduceIte]
    field_simp
  rw [ite_eq_right h]
  have hz : (∑ a : (QMod d)ˣ, χ a.val) = 0 := by
    obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp h
    apply eq_zero_of_mul_eq_self_left hb
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun a => (map_mul χ b.val a.val).symm)
  rw [hz,zero_mul]

omit [NumberField K] in
private theorem unit_selected {d : 𝓞 K} [Fintype (QMod d)ˣ] (χ : QChar d) (r : QMod d)
    (w : ℂ) :
    (∑ a : (QMod d)ˣ, χ a.val * (if r=a.val then w else 0)) = χ r * w := by
  by_cases hu : IsUnit r
  · obtain ⟨u, rfl⟩ := hu
    simp [Units.val_inj]
  · have he (a : (QMod d)ˣ) : r ≠ a.val := fun he => hu ⟨a,he.symm⟩
    simp [he, MulChar.map_nonunit χ hu]

variable [Finite (𝓞 K)ˣ]

private theorem atom_sum {d : 𝓞 K} [Fintype (QMod d)ˣ] (χ : QChar d) (κ : ℝ)
    (g : Ideal (𝓞 K) → 𝓞 K) (F : Arch K → ℂ) (I : Ideal (𝓞 K)) :
    (∑ a : (QMod d)ˣ, χ a.val * atom κ a F I (g I)) = mainSum κ χ g F I := by
  let : Fintype (𝓞 K)ˣ := Fintype.ofFinite _
  simp only [atom,mainSum,finsum_eq_sum_of_fintype,mul_sum,←sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [mul_sub,sum_sub_distrib]
  rw [sub_mul]
  congr 1
  · simp_rw [mul_left_comm (χ _) (vm I:ℂ) _]
    rw [←mul_sum,unit_selected,qCharEval,mul_assoc]
  · simp_rw [←mul_assoc]
    rw [←sum_mul,←sum_mul,unit_average]

theorem single_of_residue {κ : ℝ} (hr : ResidueEstimate K κ) : Single K κ := by
  intro A B
  filter_upwards [hr (B+A) B, Minor.log_ge 1] with X he hL
  intro Y hY d hd hn χ g hg F hs hb hl
  let := fintypeQMod hd
  let : Fintype (QMod d)ˣ := Fintype.ofFinite _
  rw [principal_ball]
  simp_rw [←atom_sum χ κ g F]
  rw [sum_comm]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b:= ∑ _a : (QMod d)ˣ, (Y:ℝ) / Real.log (X:ℝ) ^ (B+A))
  · refine sum_le_sum fun a _ => ?_
    rw [←mul_sum,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_qChar_le_one hd χ _)).trans
      (he Y hY hd hn a hg F hs hb hl)
  rw [sum_const, card_univ, card_qMod_units_eq_qTotient hd, nsmul_eq_mul]
  have hl' := zero_lt_one.trans_le hL
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (qTotient_le_nrm hd)).trans hn)
    (by positivity)).trans_eq ?_
  rw [pow_add]; field_simp

end N23Main
end
