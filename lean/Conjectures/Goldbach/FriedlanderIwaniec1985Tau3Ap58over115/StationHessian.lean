import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationPrinciple
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationRoots

/-!
# Mixed differences at the stationary points

The first four equations of the five-variable kernel force the first
four coordinates to be equal and determine the last one. A nonzero vector
in this kernel then forces the two frequencies to coincide in the residue
field. This argument separates the possible rank loss from the counting of
critical points at the deeper level.
-/

noncomputable section
namespace Dwork.Tau.Station
open Finset

variable {q s l : ℕ}

theorem red_kGrad (hs : s ∣ q) (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ) :
    red hs (kGrad t x) = kGrad (ZMod.castHom hs (ZMod s) t) (ured hs x) := by
  funext i
  fin_cases i <;> simp [red, kGrad, ured_val, ured_inv, -ZMod.castHom_apply, -mul_inv_rev]

theorem red_sGrad (hs : s ∣ q) (k t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ) :
    red hs (sGrad k t₁ t₂ x) =
      sGrad (ZMod.castHom hs (ZMod s) k) (ZMod.castHom hs (ZMod s) t₁)
        (ZMod.castHom hs (ZMod s) t₂) (ured hs x) := by
  funext i
  fin_cases i <;> simp [red, sGrad, ured_val, ured_inv, -ZMod.castHom_apply, -mul_inv_rev]

theorem red_kHess (hs : s ∣ q) (t : ZMod q) (x : Fin 2 → (ZMod q)ˣ) (z : Fin 2 → ZMod q) :
    red hs (kHess t x z) =
      kHess (ZMod.castHom hs (ZMod s) t) (ured hs x) (red hs z) := by
  funext i
  fin_cases i <;> simp [red, kHess, ured_inv, map_ofNat, -ZMod.castHom_apply, -mul_inv_rev]

theorem red_sHess (hs : s ∣ q) (t₁ t₂ : ZMod q) (x : Fin 5 → (ZMod q)ˣ)
    (z : Fin 5 → ZMod q) :
    red hs (sHess t₁ t₂ x z) =
      sHess (ZMod.castHom hs (ZMod s) t₁) (ZMod.castHom hs (ZMod s) t₂)
        (ured hs x) (red hs z) := by
  funext i
  fin_cases i <;> simp [red, sHess, ured_val, ured_inv, map_ofNat, -ZMod.castHom_apply, -mul_inv_rev]

theorem gcd_cast_le [NeZero q] [NeZero s] (hs : s ∣ q) (z : ZMod q) :
    (ZMod.castHom hs (ZMod s) z).val.gcd s ≤ z.val.gcd q := by
  have he : (ZMod.castHom hs (ZMod s) z).val = z.val % s := by
    exact (congrArg (fun t => (ZMod.castHom hs (ZMod s) t).val)
      (ZMod.natCast_zmod_val z).symm).trans (by rw [map_natCast, ZMod.val_natCast])
  rw [he, ← Nat.gcd_rec, Nat.gcd_comm s]
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hs))

private theorem two_ne (hl : 3 < l) : (2 : ZMod l) ≠ 0 := by
  have h := (ZMod.natCast_eq_zero_iff 2 l).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simpa using h

private theorem three_ne (hl : 3 < l) : (3 : ZMod l) ≠ 0 := by
  have h := (ZMod.natCast_eq_zero_iff 3 l).not.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hl)
  simpa using h

private theorem kHess_eq_zero [Fact l.Prime] (hl : 3 < l) {t : ZMod l} (ht : IsUnit t)
    {x : Fin 2 → (ZMod l)ˣ} {z : Fin 2 → ZMod l} (hz : kHess t x z = 0) : z = 0 := by
  have ha := ht.mul ((x 0 * x 1)⁻¹).isUnit
  have h₀ : 2 * z 0 + z 1 = 0 := ha.mul_right_eq_zero.mp (congrFun hz 0)
  have h₁ : z 0 + 2 * z 1 = 0 := ha.mul_right_eq_zero.mp (congrFun hz 1)
  funext i
  apply mul_left_cancel₀ (three_ne hl)
  rw [Pi.zero_apply, mul_zero]
  fin_cases i
  · change 3 * z 0 = 0
    linear_combination 2 * h₀ - h₁
  · change 3 * z 1 = 0
    linear_combination 2 * h₁ - h₀

theorem kHess_card [NeZero l] (hl : l = 1 ∨ l.Prime) {t : ZMod l} (ht : IsUnit t)
    (x : Fin 2 → (ZMod l)ˣ) : (univ.filter fun z => kHess t x z = 0).card ≤ 9 := by
  by_cases hs : l ≤ 3
  · refine (card_filter_le _ _).trans ?_
    simpa [ZMod.card] using Nat.pow_le_pow_left hs 2
  have : Fact l.Prime := ⟨hl.resolve_left (by omega)⟩
  refine le_trans (card_le_one.mpr ?_) (by decide)
  intro z hz w hw
  exact (kHess_eq_zero (by omega) ht (mem_filter.mp hz).2).trans
    (kHess_eq_zero (by omega) ht (mem_filter.mp hw).2).symm

private theorem sHess_eqs [Fact l.Prime] (hl : 3 < l)
    {k t₁ t₂ : ZMod l} (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂)
    {x : Fin 5 → (ZMod l)ˣ} (hx : sGrad k t₁ t₂ x = 0)
    {z : Fin 5 → ZMod l} (hz : sHess t₁ t₂ x z = 0) :
    z 1 = z 0 ∧ z 2 = z 0 ∧ z 3 = z 0 ∧ z 4 = 3 * z 0 ∧ (z 0 = 0 ∨ t₁ = t₂) := by
  let a := t₁ * (x 4).val * ((x 0 * x 1)⁻¹).val
  let b := t₂ * (x 4).val * ((x 2 * x 3)⁻¹).val
  have ha : IsUnit a := (ht₁.mul (x 4).isUnit).mul ((x 0 * x 1)⁻¹).isUnit
  have hb : IsUnit b := (ht₂.mul (x 4).isUnit).mul ((x 2 * x 3)⁻¹).isUnit
  have h₀ : 2 * z 0 + z 1 - z 4 = 0 := ha.mul_right_eq_zero.mp (congrFun hz 0)
  have h₁ : z 0 + 2 * z 1 - z 4 = 0 := ha.mul_right_eq_zero.mp (congrFun hz 1)
  have h₂ : 2 * z 2 + z 3 - z 4 = 0 := hb.neg.mul_right_eq_zero.mp (congrFun hz 2)
  have h₃ : z 2 + 2 * z 3 - z 4 = 0 := hb.neg.mul_right_eq_zero.mp (congrFun hz 3)
  have h₄ : -a * (z 0 + z 1) + b * (z 2 + z 3) = 0 := congrFun hz 4
  have e1 : z 1 = z 0 := by linear_combination h₁ - h₀
  have e4 : z 4 = 3 * z 0 := by linear_combination h₁ - 2 * h₀
  have e2 : z 2 = z 0 := by
    apply mul_left_cancel₀ (three_ne hl)
    linear_combination 2 * h₂ - h₃ + e4
  have e3 : z 3 = z 0 := by linear_combination h₃ - h₂ + e2
  refine ⟨e1, e2, e3, e4, ?_⟩
  rw [e1, e2, e3] at h₄
  have he : 2 * ((b - a) * z 0) = 0 := by linear_combination h₄
  have he' := (mul_eq_zero.mp he).resolve_left (two_ne hl)
  rcases mul_eq_zero.mp he' with heq | h0
  · right
    have hA : (x 0).val - a = 0 := congrFun hx 0
    have hB : b - (x 2).val = 0 := congrFun hx 2
    have heq' : (x 0).val = (x 2).val :=
      (sub_eq_zero.mp hA).trans ((sub_eq_zero.mp heq).symm.trans (sub_eq_zero.mp hB))
    obtain ⟨_, _, hx0, hx2, _⟩ := sGrad_eqs hx
    apply (x 4).isUnit.mul_right_cancel
    rw [← hx0, ← hx2, heq']
  · exact Or.inl h0

private theorem sHess_rank [Fact l.Prime] (hl : 3 < l)
    {k t₁ t₂ : ZMod l} (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂)
    {x : Fin 5 → (ZMod l)ˣ} (hx : sGrad k t₁ t₂ x = 0) :
    (univ.filter fun z => sHess t₁ t₂ x z = 0).card ≤ (t₁ - t₂).val.gcd l := by
  let S := univ.filter fun u : ZMod l => u = 0 ∨ t₁ = t₂
  have hs : S.card ≤ (t₁ - t₂).val.gcd l := by
    by_cases he : t₁ = t₂
    · simp [S, he, ZMod.card]
    · refine (card_le_one.mpr ?_).trans (Nat.gcd_pos_of_pos_right _ (NeZero.pos l))
      intro z hz w hw
      exact ((mem_filter.mp hz).2.resolve_right he).trans
        ((mem_filter.mp hw).2.resolve_right he).symm
  refine le_trans (card_le_card_of_injOn (fun z => z 0) ?_ ?_) hs
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,
      (sHess_eqs hl ht₁ ht₂ hx (mem_filter.mp hz).2).2.2.2.2⟩
  intro z hz w hw he
  obtain ⟨hz1, hz2, hz3, hz4, _⟩ := sHess_eqs hl ht₁ ht₂ hx (mem_filter.mp hz).2
  obtain ⟨hw1, hw2, hw3, hw4, _⟩ := sHess_eqs hl ht₁ ht₂ hx (mem_filter.mp hw).2
  funext i
  fin_cases i
  · exact he
  · exact hz1.trans (he.trans hw1.symm)
  · exact hz2.trans (he.trans hw2.symm)
  · exact hz3.trans (he.trans hw3.symm)
  · exact hz4.trans ((congrArg (3 * ·) he).trans hw4.symm)

theorem sHess_card [NeZero l] (hl : l = 1 ∨ l.Prime)
    {k t₁ t₂ : ZMod l} (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂)
    {x : Fin 5 → (ZMod l)ˣ} (hx : sGrad k t₁ t₂ x = 0) :
    (univ.filter fun z => sHess t₁ t₂ x z = 0).card ≤ 243 * ((t₁ - t₂).val.gcd l)^2 := by
  have hg := Nat.gcd_pos_of_pos_right (t₁ - t₂).val (NeZero.pos l)
  by_cases hs : l ≤ 3
  · refine (card_filter_le _ _).trans (le_trans ?_
      (Nat.le_mul_of_pos_right 243 (pow_pos hg 2)))
    simpa [ZMod.card] using Nat.pow_le_pow_left hs 5
  have : Fact l.Prime := ⟨hl.resolve_left (by omega)⟩
  refine (sHess_rank (by omega) ht₁ ht₂ hx).trans ?_
  rw [pow_two]
  exact (Nat.le_mul_of_pos_left _ hg).trans (Nat.le_mul_of_pos_left _ (by decide))

end Dwork.Tau.Station
