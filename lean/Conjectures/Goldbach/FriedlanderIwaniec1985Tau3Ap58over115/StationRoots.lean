import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.StationDefs

/-!
# Critical points at a prime-power modulus

We use the stationary equations in D. R. Heath-Brown, *The divisor
function d₃(n) in arithmetic progressions*, Acta Arith. 47 (1986), §§3–4.
The cube map on the units has fibres of size at most three. For squares
one also has to allow the extra sign at powers of two. We take the
quotient by the sign subgroup in that case.
-/

noncomputable section

namespace Dwork.Tau.Station
open Finset

variable {p g m : ℕ}

private theorem cube_roots [Fact p.Prime] (hg : 1 ≤ g) :
    (univ.filter fun x : (ZMod (p^g))ˣ => x^3 = 1).card ≤ 3 := by
  by_cases hp : p = 2
  · subst p
    have hone : ∀ x : (ZMod (2^g))ˣ, x ^ 3 = 1 → x = 1 := by
      intro x hx
      have hcard : orderOf x ∣ Fintype.card (ZMod (2^g))ˣ := orderOf_dvd_card
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hg] at hcard
      have hc : Nat.Coprime 3 (2^(g-1)*(2-1)) := by
        rw [show 2-1=1 from rfl, mul_one]
        exact (by decide : Nat.Coprime 3 2).pow_right _
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) hcard
      rw [hc] at hd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
    refine le_trans (card_le_one.mpr ?_) (by decide : 1 ≤ 3)
    exact fun x hx y hy => (hone x (mem_filter.mp hx).2).trans (hone y (mem_filter.mp hy).2).symm
  · let := ZMod.isCyclic_units_of_prime_pow p (Fact.out : p.Prime) hp g
    exact IsCyclic.card_pow_eq_one_le (by decide)

private theorem square_roots_two (g : ℕ) :
    (univ.filter fun x : (ZMod (2^g))ˣ => x^2 = 1).card ≤ 4 := by
  classical
  let H := Subgroup.zpowers (-1 : (ZMod (2^g))ˣ)
  let π := QuotientGroup.mk' H
  let R := univ.filter fun y : (ZMod (2^g))ˣ ⧸ H => y^2 = 1
  have hR : R.card ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide)
  have hH : Fintype.card H ≤ 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    exact orderOf_le_of_pow_eq_one (by decide) (by simp)
  refine le_trans (b := 2 * R.card) ?_ (by omega)
  refine card_le_mul_card_image_of_maps_to (f := π) ?_ 2 ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, by rw [← map_pow, (mem_filter.mp hx).2, map_one]⟩
  · intro y _
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective H y
    let T := univ.filter fun w : (ZMod (2^g))ˣ => w ∈ H
    have hT : T.card ≤ 2 := by
      rw [show T.card = Fintype.card H by simpa [T] using
        (Fintype.card_subtype (fun x => x ∈ H)).symm]
      exact hH
    refine le_trans (card_le_card_of_injOn (fun x => z⁻¹ * x) ?_ ?_) hT
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, QuotientGroup.eq.mp (mem_filter.mp hx).2.symm⟩
    · exact fun x _ y _ h => mul_left_cancel h

private theorem square_roots [Fact p.Prime] :
    (univ.filter fun x : (ZMod (p^g))ˣ => x^2 = 1).card ≤ 4 := by
  by_cases hp : p = 2
  · subst p
    exact square_roots_two _
  · let := ZMod.isCyclic_units_of_prime_pow p (Fact.out : p.Prime) hp g
    exact le_trans (IsCyclic.card_pow_eq_one_le (by decide)) (by decide : 2 ≤ 4)

private theorem power_fibre [NeZero m] {n : ℕ} {T : Finset (ZMod m)ˣ}
    (hT : ∀ x ∈ T, ∀ y ∈ T, x.val ^ n = y.val ^ n) :
    T.card ≤ (univ.filter fun x : (ZMod m)ˣ => x ^ n = 1).card := by
  obtain h | ⟨y, hy⟩ := T.eq_empty_or_nonempty
  · simp [h]
  refine card_le_card_of_injOn (fun x => x / y) ?_ ?_
  · intro x hx
    have he : x ^ n = y ^ n := Units.ext (by simpa using hT x hx y hy)
    exact mem_filter.mpr ⟨mem_univ _, by rw [div_pow, he, div_self']⟩
  · exact fun x _ z _ h => (div_left_inj).mp h

private theorem mul_fibre [NeZero m] (k t : ZMod m) :
    (univ.filter fun x : ZMod m => k*x = t).card ≤ k.val.gcd m := by
  let T := univ.filter fun x : ZMod m => k*x = t
  obtain h | ⟨y, hy⟩ := T.eq_empty_or_nonempty
  · exact (show T.card = 0 by rw [h, card_empty]).le.trans (Nat.zero_le _)
  have hd : 0 < k.val.gcd m := Nat.gcd_pos_of_pos_right _ (NeZero.pos m)
  refine le_trans ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) hd)
  refine card_le_card_of_injOn (fun x => x - y) ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd ?_ ?_)⟩
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_sub, (mem_filter.mp hx).2,
        (mem_filter.mp hy).2, sub_self]
    · apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · exact fun x _ z _ h => sub_left_inj.mp h

private theorem square_mul_fibre [Fact p.Prime] (k t : ZMod (p^g)) :
    (univ.filter fun x : (ZMod (p^g))ˣ => k*x.val^2 = t).card ≤ 4 * k.val.gcd (p^g) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (mul_fibre k t))
  refine card_le_mul_card_image_of_maps_to (f := fun x => x.val^2) ?_ 4 ?_
  · exact fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro r _
    exact (power_fibre (n := 2) fun x hx y hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm).trans square_roots

private theorem cube_of_eq {x y : (ZMod m)ˣ} {a : ZMod m}
    (hx : x.val = a * ((x * y)⁻¹).val) (hy : y.val = a * ((x * y)⁻¹).val) :
    x = y ∧ x.val ^ 3 = a := by
  have hxy : x = y := Units.ext (hx.trans hy.symm)
  refine ⟨hxy, ?_⟩
  calc
    x.val ^ 3 = x.val * (x*y).val := by rw [← hxy, Units.val_mul]; ring
    _ = (a * ((x * y)⁻¹).val) * (x*y).val := congrArg (· * (x*y).val) hx
    _ = a := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

lemma kGrad_eqs {t : ZMod m} {z : Fin 2 → (ZMod m)ˣ} (h : kGrad t z = 0) :
    z 0 = z 1 ∧ (z 0).val ^ 3 = t := by
  have h₀ : (z 0).val - t * ((z 0 * z 1)⁻¹).val = 0 := congrFun h 0
  have h₁ : (z 1).val - t * ((z 0 * z 1)⁻¹).val = 0 := congrFun h 1
  exact cube_of_eq (sub_eq_zero.mp h₀) (sub_eq_zero.mp h₁)

theorem kGrad_card {p g : ℕ} [Fact p.Prime] (hg : 1 ≤ g)
    (t : ZMod (p^g)) (ht : IsUnit t) :
    (univ.filter fun z => kGrad t z = 0).card ≤ 3 := by
  obtain ⟨t, rfl⟩ := ht
  let T := univ.filter fun x : (ZMod (p^g))ˣ => x.val ^ 3 = t.val
  have hT : T.card ≤ 3 :=
    (power_fibre (n := 3) fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm).trans (cube_roots hg)
  refine le_trans (card_le_card_of_injOn (fun z => z 0) ?_ ?_) hT
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _, (kGrad_eqs (mem_filter.mp hz).2).2⟩
  · intro x hx y hy h
    have hx' := (kGrad_eqs (mem_filter.mp hx).2).1
    have hy' := (kGrad_eqs (mem_filter.mp hy).2).1
    funext i
    fin_cases i
    · exact h
    · exact hx'.symm.trans (h.trans hy')

lemma sGrad_eqs {k t₁ t₂ : ZMod m} {z : Fin 5 → (ZMod m)ˣ}
    (h : sGrad k t₁ t₂ z = 0) :
    z 0 = z 1 ∧ z 2 = z 3 ∧ (z 0).val^3 = t₁ * (z 4).val ∧
      (z 2).val^3 = t₂ * (z 4).val ∧ k * (z 4).val + (z 0).val = (z 2).val := by
  let a := t₁ * (z 4).val * ((z 0 * z 1)⁻¹).val
  let b := t₂ * (z 4).val * ((z 2 * z 3)⁻¹).val
  have h₀ : (z 0).val - a = 0 := congrFun h 0
  have h₁ : (z 1).val - a = 0 := congrFun h 1
  have h₂ : b - (z 2).val = 0 := congrFun h 2
  have h₃ : b - (z 3).val = 0 := congrFun h 3
  have h₄ : k * (z 4).val + a - b = 0 := congrFun h 4
  obtain ⟨h01, hx⟩ := cube_of_eq (x := z 0) (y := z 1) (a := t₁ * (z 4).val)
    (sub_eq_zero.mp h₀) (sub_eq_zero.mp h₁)
  obtain ⟨h23, hy⟩ := cube_of_eq (x := z 2) (y := z 3) (a := t₂ * (z 4).val)
    (sub_eq_zero.mp h₂).symm (sub_eq_zero.mp h₃).symm
  refine ⟨h01, h23, hx, hy, ?_⟩
  rw [sub_eq_zero.mp h₀, ← sub_eq_zero.mp h₂]
  exact sub_eq_zero.mp h₄

private def ratio (z : Fin 5 → (ZMod m)ˣ) : (ZMod m)ˣ := z 2 / z 0

private theorem ratio_mul (z : Fin 5 → (ZMod m)ˣ) :
    (ratio z).val * (z 0).val = (z 2).val := by
  rw [← Units.val_mul, ratio, div_mul_cancel]

private theorem ratio_eqs {k t₁ t₂ : ZMod m} {z : Fin 5 → (ZMod m)ˣ}
    (h : sGrad k t₁ t₂ z = 0) :
    t₁ * (ratio z).val ^ 3 = t₂ ∧ k * (z 0).val ^ 2 = t₁ * ((ratio z).val - 1) := by
  obtain ⟨_, _, hx, hy, hk⟩ := sGrad_eqs h
  constructor
  · apply (z 4).isUnit.mul_right_cancel
    rw [mul_right_comm, ← hx, ← mul_pow, mul_comm (z 0).val, ratio_mul, hy]
  · apply (z 0).isUnit.mul_right_cancel
    rw [mul_assoc k, ← pow_succ, hx, mul_assoc t₁, sub_mul, ratio_mul, one_mul, ← hk]
    ring

private theorem inj_of_ratio {k t₁ t₂ : ZMod m} (ht₁ : IsUnit t₁) {x y : Fin 5 → (ZMod m)ˣ}
    (hx : sGrad k t₁ t₂ x = 0) (hy : sGrad k t₁ t₂ y = 0)
    (hr : ratio x = ratio y) (h : x 0 = y 0) : x = y := by
  obtain ⟨hx01, hx23, hx3, _⟩ := sGrad_eqs hx
  obtain ⟨hy01, hy23, hy3, _⟩ := sGrad_eqs hy
  have h₂ : x 2 = y 2 := by
    apply Units.ext
    rw [← ratio_mul, ← ratio_mul y, hr, h]
  have h₄ : x 4 = y 4 := by
    apply Units.ext
    apply ht₁.mul_left_cancel
    rw [← hx3, ← hy3, h]
  funext i
  fin_cases i
  · exact h
  · exact hx01.symm.trans (h.trans hy01)
  · exact h₂
  · exact hx23.symm.trans (h₂.trans hy23)
  · exact h₄

theorem sGrad_card {p g : ℕ} [Fact p.Prime] (hg : 1 ≤ g)
    (k t₁ t₂ : ZMod (p^g)) (ht₁ : IsUnit t₁) (ht₂ : IsUnit t₂) :
    (univ.filter fun z => sGrad k t₁ t₂ z = 0).card ≤ 12 * k.val.gcd (p^g) := by
  obtain ⟨t₂, rfl⟩ := ht₂
  let T := univ.filter fun r : (ZMod (p^g))ˣ => t₁ * r.val^3 = t₂.val
  have hT : T.card ≤ 3 :=
    (power_fibre (n := 3) fun _ hx _ hy =>
      ht₁.mul_left_cancel ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)).trans
        (cube_roots hg)
  have hb : 4 * k.val.gcd (p^g) * T.card ≤ 12 * k.val.gcd (p^g) := by
    exact (Nat.mul_le_mul_left _ hT).trans_eq (by ring)
  refine le_trans (card_le_mul_card_image_of_maps_to (f := ratio) ?_ _ ?_) hb
  · exact fun z hz => mem_filter.mpr ⟨mem_univ _, (ratio_eqs (mem_filter.mp hz).2).1⟩
  · intro r _
    refine le_trans (card_le_card_of_injOn (fun z => z 0) ?_ ?_)
      (square_mul_fibre k (t₁ * (r.val - 1)))
    · intro x hx
      obtain ⟨hx, hr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, hr ▸ (ratio_eqs (mem_filter.mp hx).2).2⟩
    · intro x hx y hy h
      obtain ⟨hx, hrx⟩ := mem_filter.mp hx
      obtain ⟨hy, hry⟩ := mem_filter.mp hy
      exact inj_of_ratio ht₁ (mem_filter.mp hx).2 (mem_filter.mp hy).2 (hrx.trans hry.symm) h

end Dwork.Tau.Station
