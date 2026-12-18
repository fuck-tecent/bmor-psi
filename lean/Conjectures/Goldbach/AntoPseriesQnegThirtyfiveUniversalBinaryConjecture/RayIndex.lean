import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.LocalClasses
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Projection

/-! Euler factors, the image of global units and sign selection.
The residue at the fixed prime of norm three separates the two signs. -/
open NumberField Finset CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35

variable {d H I : Idl} {z : R}

def phi (d : Idl) : ℝ := Nat.card (O ⧸ d)ˣ

theorem phi_pos (hd : d ≠ 0) : 0 < phi d := by
  let := red_finite hd
  exact Nat.cast_pos.mpr Nat.card_pos

theorem phi_mul (hc : IsCoprime H d) : phi (H*d) = phi H * phi d := by
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  let e := Ideal.quotientInfEquivQuotientProd H d hc
  let u := (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  unfold phi
  rw [Nat.card_congr u.toEquiv,Nat.card_prod,Nat.cast_mul]

@[simp] theorem phi_one : phi 1 = 1 := by
  have h := phi_mul (isCoprime_one_right (x:=(1:Idl)))
  rw [one_mul] at h
  exact mul_left_cancel₀ (phi_pos (one_ne_zero : (1:Idl) ≠ 0)).ne' (h.symm.trans (mul_one _).symm)

theorem phi_prime (hp : Prime d) : phi d = (d.absNorm:ℝ) - 1 := by
  let := max_prime hp
  let := Ideal.Quotient.field d
  rw [phi,Nat.card_units,red_card,Nat.cast_sub (prime_norm hp).le,Nat.cast_one]

theorem phi_modulus {s : Finset Idl} (hs : ∀ p ∈ s, Prime p) :
    phi (modulus s) = ∏ p ∈ s, ((p.absNorm:ℝ) - 1) := by
  induction s using Finset.induction_on with
  | empty => rw [modulus,prod_empty,prod_empty,phi_one]
  | @insert p s hn ih =>
    have hp := hs _ (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Prime q := fun q h => hs q (mem_insert_of_mem h)
    rw [show modulus (insert p s) = p * modulus s from prod_insert hn,
      phi_mul (modulus_coprime hs' hp hn),phi_prime hp,ih hs',prod_insert hn]

theorem neg_ne_one (hr : ram ∣ d) : (-1:O ⧸ d) ≠ 1 := by
  intro he
  have hz : red d (2:R) = 0 := by
    rw [show (2:R) = 1+1 by norm_num,map_add,map_one]
    exact (neg_eq_iff_add_eq_zero.mp he)
  have h : ram ∣ prin 2 := hr.trans ((red_iff_dvd ..).mp hz)
  have hn : ram.absNorm ∣ (prin 2).absNorm := Ideal.absNorm.map_dvd h
  rw [ram_norm,prin,map_ofNat,show (2:O) = (↑(2:ℕ):O) by norm_num,norm_int] at hn
  norm_num at hn

theorem image_units_card (hr : ram ∣ d) : Nat.card (unitImage d) = 2 := by
  let u : unitImage d :=
    ⟨Units.map (Ideal.Quotient.mk d).toMonoidHom (-1),-1,rfl⟩
  have hm : ((u.val : (O ⧸ d)ˣ) : O ⧸ d) = -1 := by
    change Ideal.Quotient.mk d (-1) = _
    rw [map_neg,map_one]
  apply (Nat.card_eq_two_iff' (1 : unitImage d)).mpr
  refine ⟨u,?_,?_⟩
  · intro he
    rw [he] at hm
    exact neg_ne_one hr hm.symm
  intro v hv
  have he : ∃ x : Oˣ, Units.map (Ideal.Quotient.mk d).toMonoidHom x = v.val := v.property
  obtain ⟨x,hx⟩ := he
  have h : (x:O) = 1 ∨ (x:O) = -1 := by
    have hh := units (x.isUnit.map iso.symm.toMonoidHom)
    change iso.symm (x:O) = 1 ∨ iso.symm (x:O) = -1 at hh
    simpa using hh.imp (congrArg iso) (congrArg iso)
  rcases h with h|h
  · exfalso; apply hv
    apply Subtype.ext
    rw [← hx,show x = 1 from Units.ext h,map_one]
    rfl
  apply Subtype.ext
  rw [← hx,show x = -1 from Units.ext h]

theorem ray_index (hr : ram ∣ d) : rayIndex d = phi d / 2 := by
  have h := (unitImage d).card_mul_index
  rw [image_units_card hr,Subgroup.index_eq_card] at h
  rw [rayIndex,phi,eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
  exact_mod_cast h

theorem ray_index_product (hr : ram ∣ H) (hc : IsCoprime H d) :
    rayIndex (H*d) = phi H * phi d / 2 := by
  rw [ray_index (hr.trans (dvd_mul_right _ _)),phi_mul hc]

theorem generator_unique (hr : ram ∣ d) {a b : R} (he : prin a = prin b)
    (hu : IsUnit (red d a)) (hc : red d a = red d b) : a = b := by
  rcases pair_sign he with h|h
  · exact h.symm
  rw [h,map_neg] at hc
  exact False.elim (neg_ne_one hr (hu.mul_left_inj.mp (by rw [neg_one_mul,one_mul,← hc])))

theorem generator_iff (r : (O ⧸ d)ˣ) (I : Idl) :
    generatorResidue (1:Idl⁰) r I ↔ ∃ a : R, prin a = I ∧ red d a = ↑r := by
  constructor
  · rintro ⟨x,hx,he⟩
    refine ⟨iso.symm x,?_,?_⟩
    · rw [prin,iso.apply_symm_apply]
      simpa [spanI] using hx.symm
    change Ideal.Quotient.mk d (iso (iso.symm x)) = _
    rw [iso.apply_symm_apply,he]
  rintro ⟨x,rfl,hx⟩
  exact ⟨iso x,by simp [prin,spanI],hx⟩

theorem one_generator (hr : ram ∣ d) (r : (O ⧸ d)ˣ) (I : Idl) :
    generatorResidue (1:Idl⁰) r I ↔ ∃! a : R, prin a = I ∧ red d a = ↑r := by
  rw [generator_iff]
  refine ⟨?_,ExistsUnique.exists⟩
  rintro ⟨x,hx,he⟩
  refine ⟨x,⟨hx,he⟩,fun y hy => ?_⟩
  exact (generator_unique hr (hx.trans hy.1.symm) (by rw [he]; exact r.isUnit)
    (he.trans hy.2.symm)).symm

theorem Admissible.coprime_target {B : ℕ} {r s : (O ⧸ H)ˣ} (h : Admissible z B H r s)
    (hd : d ≠ 0) (hc : IsCoprime H d) : IsCoprime (prin z) d := by
  let l := (UniqueFactorizationMonoid.normalizedFactors d).toList
  have he : l.prod = d := by
    change (l : Multiset Idl).prod = _
    rw [show (l : Multiset Idl) = _ from Multiset.coe_toList _]
    exact Ideal.prod_normalizedFactors_eq_self hd
  have hp (p : Idl) (hp : p ∈ l) : IsCoprime (prin z) p := by
    obtain ⟨hp',hdp⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hd).mp
      (Multiset.mem_toList.mp hp)
    rw [← unit_red,prime_red hp']
    exact fun hd' => hp'.not_isUnit ((hc.symm.of_isCoprime_of_dvd_left hdp).isUnit_of_dvd
      ((h.primes p hp').mpr (Or.inr hd')))
  rw [← he]
  clear he
  generalize l = m at hp ⊢
  induction m with
  | nil => rw [List.prod_nil]; exact isCoprime_one_right
  | cons p l ih =>
    rw [List.prod_cons]
    exact (hp _ List.mem_cons_self).mul_right (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

/-- Joint residue for the source variable, with divisibility imposed on its complement. -/
theorem Admissible.orientation {B : ℕ} {r s : (O ⧸ H)ˣ} (h : Admissible z B H r s)
    (hd : d ≠ 0) (hc : IsCoprime H d) :
    ∃ u : (O ⧸ (H*d))ˣ, ∀ a : R, red (H*d) a = ↑u ↔ red H a = ↑r ∧ d ∣ prin (z-a) := by
  have hu := (unit_red d z).mpr (h.coprime_target hd hc)
  obtain ⟨u,he⟩ := merge_units hc r hu.unit
  refine ⟨u,fun a => ?_⟩
  rw [he,← red_sub_iff]
  exact and_congr_right fun _ => eq_comm

end Disc35
end
