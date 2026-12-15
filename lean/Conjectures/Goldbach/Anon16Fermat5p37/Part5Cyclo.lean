import Conjectures.Goldbach.Anon16Fermat5p37.Part4Real

noncomputable section
namespace F537Real
open Polynomial NumberField
open scoped NumberField
local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

namespace Cyclo

abbrev E := CyclotomicField 37 ℚ
local instance : IsCyclotomicExtension {37} ℚ E := by
  have h := CyclotomicField.isCyclotomicExtension 37 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 37 ℚ) (DivisionRing.toRatAlgebra (R:=E))] at h
  exact h
def w := IsCyclotomicExtension.zeta 37 ℚ E
theorem hw : IsPrimitiveRoot w 37 := IsCyclotomicExtension.zeta_spec 37 ℚ E

def T {A : Type*} [Field A] (z : A) := 2-z-z⁻¹

set_option maxHeartbeats 1500000 in
theorem homogeneous (b t : E) : H b (-b*t) = b^18 * aeval t f := by
  rw [f_rat]
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,aeval_X]
  unfold H
  ring

theorem root {z : E} (hz : IsPrimitiveRoot z 37) : aeval (T z) f = 0 := by
  have hn : z ≠ 0 := hz.ne_zero (by decide)
  have h := H_diff z 1
  rw [hz.pow_eq_one,one_pow,sub_self,mul_one] at h
  have hp := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  rw [show (z-1)^2 = -z*T z by unfold T; field_simp; ring,homogeneous] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hn)

def emb : K →+* E := AdjoinRoot.lift (f:=f) (algebraMap ℚ E) (T w) (by rw [← aeval_def]; exact root hw)
theorem emb_L : emb L = T w := AdjoinRoot.lift_root _
def inc : R →+* E := emb.comp (algebraMap R K)
theorem inc_inj : Function.Injective inc :=
  emb.injective.comp (IsFractionRing.injective R K)
theorem inc_lam : inc lam = T w := emb_L

theorem place (x : ZMod 149) (hx : x^37 = 1) (hx1 : x ≠ 1) :
    ∃ ρ : R →+* ZMod 149, ρ lam = T x := by
  have hprim : IsPrimitiveRoot x 37 := by
    have horder := ((by decide : Nat.Prime 37).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)).resolve_left
      (mt orderOf_eq_one_iff.mp hx1)
    exact horder ▸ IsPrimitiveRoot.orderOf x
  have hy : aeval x (minpoly ℤ hw.integralPowerBasis.gen) = 0 := by
    rw [hw.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change aeval x (minpoly ℤ w) = 0
    have he : minpoly ℤ w = cyclotomic 37 ℤ := by
      convert (cyclotomic_eq_minpoly hw (by decide)).symm using 1
      congr 1
    rw [he,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hprim.isRoot_cyclotomic (by decide)
  let ρ := hw.integralPowerBasis.lift x hy
  have hρ : ρ hw.toInteger = x := by
    rw [← hw.integralPowerBasis_gen]
    exact PowerBasis.lift_gen _ _ _
  have ht : RingOfIntegers.mapRingHom emb lam = 2-hw.toInteger-hw.toInteger^36 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingHom_apply]
    change emb L = _
    rw [emb_L]
    change T w = 2-w-w^36
    unfold T
    rw [show w^36=w⁻¹ by apply mul_right_cancel₀ (hw.ne_zero (by decide)); rw [←pow_succ,hw.pow_eq_one,inv_mul_cancel₀ (hw.ne_zero (by decide))]]
  refine ⟨ρ.toRingHom.comp (RingOfIntegers.mapRingHom emb),?_⟩
  change ρ (RingOfIntegers.mapRingHom emb lam) = _
  rw [ht,map_sub,map_sub,map_ofNat,map_pow,hρ]
  unfold T
  rw [show x^36=x⁻¹ by apply mul_right_cancel₀ (hprim.ne_zero (by decide)); rw [←pow_succ,hx,inv_mul_cancel₀ (hprim.ne_zero (by decide))]]

end Cyclo

theorem places_exist : Nonempty Places := by
  obtain ⟨r,hr⟩ := Cyclo.place 16 (by decide +kernel) (by decide)
  obtain ⟨s,hs⟩ := Cyclo.place (16^2) (by decide +kernel) (by decide)
  exact ⟨r,s,hr,hs⟩


namespace Cyclo

def U {A : Type*} [CommRing A] (t : A) : ℕ → A
  | 0 => 0
  | 1 => 1
  | n+2 => (2-t)*U t (n+1)-U t n+2

theorem map_U {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (t : A)
    (n : ℕ) : g (U t n) = U (g t) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more n ih jh => rw [U,map_add,map_sub,map_mul,map_sub,map_ofNat,ih,jh, U.eq_3]

theorem TU {A : Type*} [Field A] {z : A} (hz : z ≠ 0) (n : ℕ) :
    T z * U (T z) n = T (z^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U,T]; ring
  | one => simp [U]
  | more n ih jh =>
    rw [U,mul_add,mul_sub,mul_left_comm _ (2-T z),ih,jh,pow_succ,pow_succ]
    unfold T
    field_simp
    ring

def u (n : ℕ) := U lam n
theorem image (n : ℕ) : inc (lam*u n) = T (w^n) := by
  rw [map_mul,u,map_U,inc_lam,TU (hw.ne_zero (by decide))]

theorem u_unit (n : ℕ) (h₁ : 0 < n) (h₂ : n < 37) : IsUnit (u n) := by
  have tab : ∀ i : Fin 37, i.val ≠ 0 → ∃ j : Fin 37, (i.val*j.val) % 37 = 1 := by
    decide +kernel
  obtain ⟨j,hj⟩ := tab ⟨n,h₂⟩ h₁.ne'
  change (n*j.val) % 37 = 1 at hj
  have hpow : (w^n)^j.val=w := by
    rw [←pow_mul,← Nat.mod_add_div (n*j.val) 37,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one,hj,pow_one]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨U (lam*u n) j.val,?_⟩
  apply mul_left_cancel₀ lam_prime.ne_zero
  apply inc_inj
  rw [← mul_assoc,map_mul,map_U,image,TU (pow_ne_zero _ (hw.ne_zero (by decide))),hpow,mul_one,inc_lam]

theorem diff_sq (i j : ℕ) (h : j ≤ i) :
    (u i-u j)^2 = u (i+j)*u (i-j) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 lam_prime.ne_zero)
  rw [← mul_pow,mul_sub, sq lam,mul_mul_mul_comm lam lam]
  apply inc_inj
  rw [map_pow,map_sub,image,image,map_mul,image,image,pow_add,
    pow_sub₀ _ (hw.ne_zero (by decide)) h]
  unfold T
  have hwi := pow_ne_zero i (hw.ne_zero (by decide))
  have hwj := pow_ne_zero j (hw.ne_zero (by decide))
  field_simp
  ring

def A (i : Fin 18) := u (i.val+1)
theorem unitA (i : Fin 18) : IsUnit (A i) := u_unit _ (by omega) (by omega)
theorem diff_unit (i j : Fin 18) (h : i ≠ j) : IsUnit (A i - A j) := by
  suffices ∀ a b : ℕ, b < a → a ≤ 18 → IsUnit (u a - u b) by
    rcases lt_or_gt_of_ne h with ht|ht
    · rw [← neg_sub (A j) (A i)]
      apply IsUnit.neg
      exact this _ _ (by omega) (by omega)
    · exact this _ _ (by omega) (by omega)
  intro a b hb ha
  apply isUnit_of_dvd_one
  suffices h : IsUnit ((u a-u b)^2) from
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h.dvd
  rw [diff_sq a b hb.le]
  exact (u_unit _ (by omega) (by omega)).mul (u_unit _ (by omega) (by omega))

def rts (i : Fin 18) := inc (lam * A i)
theorem split_f :
    f.map (algebraMap ℚ E) = ∏ i, (X - C (rts i)) := by
  classical
  let g := f.map (algebraMap ℚ E)
  let p := ∏ i, (X - C (rts i))
  have gm : g.Monic := f_mon.map _
  have pm : p.Monic := monic_prod_X_sub_C _ _
  have gd : g.degree = ↑(18:ℕ) := by
    rw [degree_eq_natDegree gm.ne_zero,show g.natDegree = 18 from (f_mon.natDegree_map _).trans f_deg]
  have pd : p.degree = ↑(18:ℕ) := by
    rw [degree_eq_natDegree pm.ne_zero]
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hinj : Function.Injective rts := by
    intro i j he
    by_contra hn
    have eq := mul_left_cancel₀ lam_prime.ne_zero (inc_inj he : lam*A i=lam*A j)
    exact (diff_unit _ _ hn).ne_zero (sub_eq_zero.mpr eq)
  apply eq_of_degree_sub_lt_of_eval_finset_eq (Finset.univ.image rts)
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,← gd]
    exact degree_sub_lt_left (gd.trans pd.symm) gm.ne_zero
      (gm.leadingCoeff.trans pm.leadingCoeff.symm)
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  rw [eval_prod,Finset.prod_eq_zero (Finset.mem_univ i) (by simp),eval_map,← aeval_def]
  unfold rts A
  rw [image]
  exact root (hw.pow_of_coprime _ ((by decide :
    ∀ j : Fin 18, (j.val+1).Coprime 37) i))

theorem H_prod (b t : R) : H b t = ∏ i, (lam*A i*b+t) := by
  apply inc_inj
  have hm : inc (H b t) = H (inc b) (inc t) := by
    simp only [H,map_mul,map_add,map_pow,map_ofNat]
  rw [hm,map_prod]
  by_cases hb : inc b = 0
  · simp [map_add,map_mul,hb,H]
  have h := homogeneous (inc b) (-inc t / inc b)
  rw [show -inc b * (-inc t / inc b) = inc t by field_simp,aeval_def,eval₂_eq_eval_map,
    split_f,eval_prod] at h
  rw [h,show inc b ^18 = ∏ _i : Fin 18, -inc b by simp; ring,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_sub,eval_X,eval_C,map_add,map_mul]
  unfold rts
  field_simp
  ring

theorem prod_A : ∏ i, lam*A i = 37 := by simpa [H] using (H_prod 1 0).symm

end Cyclo
end F537Real
