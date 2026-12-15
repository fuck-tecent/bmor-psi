import Conjectures.Goldbach.Anon16Fermat5p59.Part1Reduction
import Conjectures.Goldbach.Anon16Fermat5p43.Bounds

/- The real cyclotomic field of conductor 59.
   The field and extraction arguments adapt quietsmile's exponent 37 proof
   (027365ac8). The class group argument adapts quietsmile's exponent 43
   proof (77218fb19). The norm certificates below cover all 78 possible
   unramified prime ideal norms through 23000.
   Inertness of 5 lets us omit just one factor during extraction. -/

/- Adapted from Anon16Fermat5p37.Part5Cyclo and Part5Field. -/

noncomputable section
namespace F559Real
open Polynomial NumberField
open scoped NumberField
local instance : Fact (Nat.Prime 709) := ⟨by decide +kernel⟩

namespace Cyclo

abbrev E := CyclotomicField 59 ℚ
local instance : IsCyclotomicExtension {59} ℚ E := by
  have h := CyclotomicField.isCyclotomicExtension 59 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 59 ℚ) (DivisionRing.toRatAlgebra (R:=E))] at h
  exact h
def w := IsCyclotomicExtension.zeta 59 ℚ E
theorem hw : IsPrimitiveRoot w 59 := IsCyclotomicExtension.zeta_spec 59 ℚ E

def T {A : Type*} [Field A] (z : A) := 2-z-z⁻¹

set_option maxHeartbeats 4500000 in
theorem homogeneous (b t : E) : H b (-b*t) = (-b)^29 * aeval t f := by
  rw [f_rat]
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,aeval_X]
  unfold H
  ring

theorem root {z : E} (hz : IsPrimitiveRoot z 59) : aeval (T z) f = 0 := by
  have hn : z ≠ 0 := hz.ne_zero (by decide)
  have h := H_diff z 1
  rw [hz.pow_eq_one,one_pow,sub_self,mul_one] at h
  have hp := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))
  rw [show (z-1)^2 = -z*T z by unfold T; field_simp; ring,homogeneous] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hn))

def emb : K →+* E := AdjoinRoot.lift (f:=f) (algebraMap ℚ E) (T w) (by rw [← aeval_def]; exact root hw)
theorem emb_L : emb L = T w := AdjoinRoot.lift_root _
def inc : R →+* E := emb.comp (algebraMap R K)
theorem inc_inj : Function.Injective inc :=
  emb.injective.comp (IsFractionRing.injective R K)
theorem inc_lam : inc lam = T w := emb_L

theorem place (x : ZMod 709) (hx : x^59 = 1) (hx1 : x ≠ 1) :
    ∃ ρ : R →+* ZMod 709, ρ lam = T x := by
  have hprim : IsPrimitiveRoot x 59 := by
    have horder := ((by decide : Nat.Prime 59).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)).resolve_left
      (mt orderOf_eq_one_iff.mp hx1)
    exact horder ▸ IsPrimitiveRoot.orderOf x
  have hy : aeval x (minpoly ℤ hw.integralPowerBasis.gen) = 0 := by
    rw [hw.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change aeval x (minpoly ℤ w) = 0
    have he : minpoly ℤ w = cyclotomic 59 ℤ := by
      convert (cyclotomic_eq_minpoly hw (by decide)).symm using 1
      congr 1
    rw [he,aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hprim.isRoot_cyclotomic (by decide)
  let ρ := hw.integralPowerBasis.lift x hy
  have hρ : ρ hw.toInteger = x := by
    rw [← hw.integralPowerBasis_gen]
    exact PowerBasis.lift_gen _ _ _
  have ht : RingOfIntegers.mapRingHom emb lam = 2-hw.toInteger-hw.toInteger^58 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingHom_apply]
    change emb L = _
    rw [emb_L]
    change T w = 2-w-w^58
    unfold T
    rw [show w^58=w⁻¹ by apply mul_right_cancel₀ (hw.ne_zero (by decide)); rw [←pow_succ,hw.pow_eq_one,inv_mul_cancel₀ (hw.ne_zero (by decide))]]
  refine ⟨ρ.toRingHom.comp (RingOfIntegers.mapRingHom emb),?_⟩
  change ρ (RingOfIntegers.mapRingHom emb lam) = _
  rw [ht,map_sub,map_sub,map_ofNat,map_pow,hρ]
  unfold T
  rw [show x^58=x⁻¹ by apply mul_right_cancel₀ (hprim.ne_zero (by decide)); rw [←pow_succ,hx,inv_mul_cancel₀ (hprim.ne_zero (by decide))]]

end Cyclo

theorem places_exist : Nonempty Places := by
  obtain ⟨r,hr⟩ := Cyclo.place 20 (by decide +kernel) (by decide)
  obtain ⟨s,hs⟩ := Cyclo.place (20^2) (by decide +kernel) (by decide)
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

theorem u_unit (n : ℕ) (h₁ : 0 < n) (h₂ : n < 59) : IsUnit (u n) := by
  have tab : ∀ i : Fin 59, i.val ≠ 0 → ∃ j : Fin 59, (i.val*j.val) % 59 = 1 := by
    decide +kernel
  obtain ⟨j,hj⟩ := tab ⟨n,h₂⟩ h₁.ne'
  change (n*j.val) % 59 = 1 at hj
  have hpow : (w^n)^j.val=w := by
    rw [←pow_mul,← Nat.mod_add_div (n*j.val) 59,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one,hj,pow_one]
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

def A (i : Fin 29) := u (i.val+1)
theorem unitA (i : Fin 29) : IsUnit (A i) := u_unit _ (by omega) (by omega)
theorem diff_unit (i j : Fin 29) (h : i ≠ j) : IsUnit (A i - A j) := by
  suffices ∀ a b : ℕ, b < a → a ≤ 29 → IsUnit (u a - u b) by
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

def rts (i : Fin 29) := inc (lam * A i)
theorem split_f :
    f.map (algebraMap ℚ E) = ∏ i, (X - C (rts i)) := by
  classical
  let g := f.map (algebraMap ℚ E)
  let p := ∏ i, (X - C (rts i))
  have gm : g.Monic := f_mon.map _
  have pm : p.Monic := monic_prod_X_sub_C _ _
  have gd : g.degree = ↑(29:ℕ) := by
    rw [degree_eq_natDegree gm.ne_zero,show g.natDegree = 29 from (f_mon.natDegree_map _).trans f_deg]
  have pd : p.degree = ↑(29:ℕ) := by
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
    ∀ j : Fin 29, (j.val+1).Coprime 59) i))

set_option maxHeartbeats 3000000 in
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
  rw [h,show (-inc b) ^29 = ∏ _i : Fin 29, -inc b by simp,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_sub,eval_X,eval_C,map_add,map_mul]
  unfold rts
  field_simp
  ring

theorem prod_A : ∏ i, lam*A i = 59 := by simpa [H] using (H_prod 1 0).symm

end Cyclo
end F559Real
end

/- Discriminant argument adapted from kkkkkkyle's Anon16Fermat5p13.BClass. -/
noncomputable section
namespace F559Real.PlaceField
open Polynomial NumberField Module Cyclo
open scoped NumberField ComplexConjugate Real

set_option maxHeartbeats 4000000 in
theorem primitive {B : Type*} [Field B] [IsAlgClosed B] (ρ : R →+* B) (hn : ρ lam ≠ 0) :
    ∃ z : B, IsPrimitiveRoot z 59 ∧ ρ lam = T z := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2+C (ρ lam-2)*X+1 : B[X])
    (by rw [show (X^2+C (ρ lam-2)*X+1 : B[X]).degree = 2 by compute_degree!];decide)
  simp only [IsRoot.def,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C] at hz
  have hz0 : z ≠ 0 := by intro e; rw [e] at hz; simp at hz
  have ht : ρ lam = T z := by unfold T; field_simp; linear_combination hz
  have hh : H 1 (-lam) = 0 := by
    rw [H_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0:Fin 29)) (by
      change lam*1*1 + -lam = 0
      ring)
  have hm : H 1 (-ρ lam) = 0 := by
    simpa only [H,map_pow,map_mul,map_add,map_neg,map_one,map_ofNat,map_zero] using congrArg ρ hh
  have he : H z ((z-1)^2) = z^29 * H 1 (-ρ lam) := by
    rw [show (z-1)^2 = -z*ρ lam by rw [ht]; unfold T;field_simp;ring]
    unfold H
    ring
  have hp : z^59=1 := by
    have h := H_diff z 1
    rw [mul_one,he,hm,mul_zero,mul_zero,one_pow] at h
    exact sub_eq_zero.mp h.symm
  have h1 : z ≠ 1 := by
    intro e
    apply hn
    rw [ht,e]
    unfold T
    rw [inv_one];ring
  have ho := ((by decide : Nat.Prime 59).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp)).resolve_left
    (mt orderOf_eq_one_iff.mp h1)
  exact ⟨z,ho ▸ IsPrimitiveRoot.orderOf z,ht⟩

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  change conj (φ L) = φ L
  obtain ⟨z,hz,ht⟩ := primitive (φ.comp (algebraMap R K))
    (fun he => lam_prime.ne_zero (((φ.injective.comp (IsFractionRing.injective R K))) (he.trans (map_zero (φ.comp (algebraMap R K))).symm)))
  change φ L = T z at ht
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have hc : conj z=z⁻¹ := by
    apply mul_left_cancel₀ (hz.ne_zero (by decide))
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ (hz.ne_zero (by decide))]
    norm_num
  rw [ht,T,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

local instance : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

theorem residue {F : Type*} [Field F] [Fintype F] (ρ : R →+* F) (hn : ρ lam ≠ 0) :
    Fintype.card F % 59 = 1 ∨ Fintype.card F % 59 = 58 := by
  let B := AlgebraicClosure F
  let l := algebraMap F B
  obtain ⟨z,hz,ht⟩ := primitive (l.comp ρ) ((map_ne_zero l).mpr hn)
  obtain ⟨p,hp,n,hpp,he⟩ := FiniteField.card' F
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : CharP B p := charP_of_injective_ringHom l.injective p
  let g := iterateFrobenius B p n.val
  have h1 : g (T z) = T z := by
    rw [←ht,RingHom.comp_apply]
    change l (ρ lam) ^ p ^ n.val = l (ρ lam)
    rw [←he,←map_pow,FiniteField.pow_card]
  have h0 := hz.ne_zero (by decide)
  have hg : g z ≠ 0 := (map_ne_zero g).mpr h0
  have h2 : (g z - z)*(g z*z-1) = 0 := by
    rw [T,map_sub,map_sub,map_ofNat,map_inv₀] at h1
    field_simp at h1
    linear_combination -h1
  have hq : g z = z^Fintype.card F := by rw [he];rfl
  rw [hq] at h2
  rcases mul_eq_zero.mp h2 with h|h
  · have hcard := Fintype.one_lt_card (α:=F)
    have hd := hz.dvd_of_pow_eq_one (Fintype.card F-1) (by
      apply mul_right_cancel₀ h0
      rw [←pow_succ,Nat.sub_add_cancel (by omega),one_mul,sub_eq_zero.mp h])
    omega
  · have hd := hz.dvd_of_pow_eq_one (Fintype.card F+1) (by rw [pow_succ,sub_eq_zero.mp h])
    omega
end F559Real.PlaceField
end

/- Adapted from Anon16Fermat5p17.BClass. -/
noncomputable section
namespace F559Real.RealDisc
open NumberField Polynomial
set_option maxHeartbeats 4000000 in
private theorem f_deriv :
    aeval lam (derivative fZ) = 29*lam^28-1652*lam^27+44604*lam^26-759330*lam^25+9146475*lam^24-82928040*lam^23+587798120*lam^22-3339468440*lam^21+15469596450*lam^20-59128235320*lam^19+188003654344*lam^18-499918808142*lam^17+1115067128799*lam^16-2088420040560*lam^15+3281802920880*lam^14-4316068083824*lam^13+4730109498842*lam^12-4292872486344*lam^11+3199295213400*lam^10-1936415523900*lam^9+938416753890*lam^8-357492096720*lam^7+104524716240*lam^6-22722764400*lam^5+3516618300*lam^4-364073424*lam^3+22913712*lam^2-742574*lam+8555 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

set_option maxHeartbeats 18000000 in
theorem different : lam^28 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^28 = (64660788171056*lam^28-3568467247190153*lam^27+93216241356256725*lam^26-1533103656849770936*lam^25+17813532858780972579*lam^24-155537472522316734927*lam^23+1059802151489997145321*lam^22-5776954869140148178380*lam^21+25622149801816156051596*lam^20-93552208017037060032322*lam^19+283439896358179024102002*lam^18-716198412976285480832976*lam^17+1513387596015259141260545*lam^16-2676137521481913754894587*lam^15+3955420319720534755732929*lam^14-4871835494206197294399748*lam^13+4975939190880375902041704*lam^12-4185117447263576122428150*lam^11+2871620555073635011031310*lam^10-1587938510167940916561264*lam^9+696597365287725275490894*lam^8-237525520644427350871422*lam^7+61293374931337072332930*lam^6-11549475789833399430584*lam^5+1512434193142469740136*lam^4-128096566535984228756*lam^3+6268936349934172628*lam^2-145061373462698000*lam+1002242216651368) * (29*lam^28-1652*lam^27+44604*lam^26-759330*lam^25+9146475*lam^24-82928040*lam^23+587798120*lam^22-3339468440*lam^21+15469596450*lam^20-59128235320*lam^19+188003654344*lam^18-499918808142*lam^17+1115067128799*lam^16-2088420040560*lam^15+3281802920880*lam^14-4316068083824*lam^13+4730109498842*lam^12-4292872486344*lam^11+3199295213400*lam^10-1936415523900*lam^9+938416753890*lam^8-357492096720*lam^7+104524716240*lam^6-22722764400*lam^5+3516618300*lam^4-364073424*lam^3+22913712*lam^2-742574*lam+8555) := by
    linear_combination (-1875162856960624*lam^27+99670563666422133*lam^26-2504176391253502910*lam^25+39553716646355944410*lam^24-440666740722300200262*lam^23+3682838225907509954285*lam^22-23973741749505122332030*lam^21+124587124793462437145550*lam^20-525611883614379205260120*lam^19+1820917848266112539035106*lam^18-5220088615846913520303564*lam^17+12441912537438625880802548*lam^16-24713514725757150238145970*lam^15+40918789433667982338363645*lam^14-56376998775275886777301022*lam^13+64398405039001965403168774*lam^12-60639167040243655014608688*lam^11+46693363065237797803997550*lam^10-29089759431003733496778900*lam^9+14459327673045989778994716*lam^8-5631231118047121751380380*lam^7+1678033001244821126297130*lam^6-370696795593833668340700*lam^5+58136599567409542143580*lam^4-6083013348490645518672*lam^3+385929355840611277044*lam^2-12575977085770315448*lam+145325121414448360)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 59^28 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

end F559Real.RealDisc
end

/- Adapted from Anon16Fermat5p43.SPack and SSound. -/

/- Cyclic group-ring products evaluated by a radix certificate, adapted
from Anon16Fermat5p29.Part7CProof.  The relation here is b^59=1. -/
namespace F559Real.Cert
open Finset
def base : ℕ := 2^148
def modulus : ℕ := base^59-1
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 59) :
     Enc b ((c:R)*b^i) ((c:Z)*(base:Z)^i) c.natAbs
 | add {x y : R} {u v : Z} {n m : ℕ} :
     Enc b x u n → Enc b y v m → Enc b (x+y) (u+v) (n+m)
 | weaken {x : R} {u : Z} {n m : ℕ} : Enc b x u n → n ≤ m → Enc b x u m

theorem Enc.num (b : R) (p : ℕ) : Enc b (p:R) (p:Z) p := by
  simpa using Enc.atom (b:=b) (p:ℤ) 0 (by decide)

theorem Enc.neg (h : Enc b x u n) : Enc b (-x) (-u) n := by
  induction h with
  | atom c i hi => simpa using Enc.atom (b:=b) (-c) i hi
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb
  | weaken _ h ih => exact ih.weaken h

theorem Enc.sub (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x-y) (u-v) (n+m) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem base_pow : (base:Z)^59 = 1 := by
  rw [← Nat.cast_pow,show base^59 = modulus+1 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^59 = 1) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (2*n*m) := by
  induction h with
  | add _ _ ha hc =>
    rw [add_mul,add_mul,mul_add,add_mul]
    exact ha.add hc
  | weaken _ hl ih => exact ih.weaken (by gcongr)
  | atom c i hi =>
    induction k with
    | add _ _ ha hc =>
      rw [mul_add,mul_add,mul_add]
      exact ha.add hc
    | weaken _ hl ih => exact ih.weaken (by gcongr)
    | atom d j hj =>
      rw [mul_mul_mul_comm,←pow_add,mul_mul_mul_comm (c:Z),←pow_add,
        ← Int.cast_mul,← Int.cast_mul]
      by_cases ht : i+j < 59
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=59+(i+j-59) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        rw [mul_one,mul_one]
        apply (Enc.atom (c*d) _ (by omega)).weaken
        rw [Int.natAbs_mul,mul_assoc];omega

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 59, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 59, (f i:Z)*(base:Z)^i) = u := by
  induction h with
  | atom c j hj =>
    refine ⟨fun i => if j=i then c else 0, fun i => ?_,?_,?_⟩
    · dsimp only; split <;> simp
    · simp [ite_mul, hj]
    · simp [ite_mul, hj]
  | add _ _ ha hk =>
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,rfl⟩ := hk
    refine ⟨fun i => f i + g i,fun i =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)),?_,?_⟩ <;>
      simp [add_mul,Finset.sum_add_distrib]
  | weaken _ hl ih =>
    obtain ⟨f,hf,hx,hu⟩ := ih
    exact ⟨f,fun i => (hf i).trans hl,hx,hu⟩

def atBase (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * (base:ℤ)^i

theorem expand (f : ℕ → ℤ) (n : ℕ) :
    atBase f (n+1) = atBase (fun i => f (i+1)) n * base + f 0 := by
  simp [atBase,sum_range_succ',sum_mul,pow_succ,mul_assoc]

theorem tinyEnc (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^145) (n : ℕ) :
    2*(atBase f n).natAbs + 1 ≤ base^n := by
  induction n generalizing f with
  | zero => simp [atBase]
  | succ n ih =>
    rw [expand,pow_succ]
    have hl := Nat.mul_le_mul_right base (ih (fun i => f (i+1)) (fun i => hf _))
    apply le_trans _ hl
    have h := Int.natAbs_add_le (atBase (fun i => f (i+1)) n * base) (f 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have := hf 0
    unfold base at *
    omega

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^145) (n : ℕ)
    (he : atBase f n = 0) : (∑ i ∈ range n, (f i:R)*b^i) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [expand,add_eq_zero_iff_eq_neg'] at he
    have hd : (base:ℤ) ∣ f 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (lt_of_le_of_lt (hf 0) (by decide))
    rw [hz,eq_neg_iff_add_eq_zero,zero_add] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf _)
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rw [sum_range_succ',hz,Int.cast_zero,zero_mul,add_zero]
    simpa only [sum_mul,pow_succ,mul_assoc,zero_mul] using congrArg (· * b) hh

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^145) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 59 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tinyEnc f hl 59
  rw [show base^59 = modulus+1 by decide] at ht
  have hm : 2 < modulus := by decide
  omega


abbrev Terms := List (ℕ × ℤ)

def pack : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => modulus - ((n+1) % modulus)

def code (s : ℕ) (a : ℤ) : Terms → ℕ
  | [] => pack a
  | (i,c)::xs =>
    let m := (s*i) % 59
    pack c * (base^m + base^(59-m)) + code s a xs

def mass (a : ℤ) : Terms → ℕ
  | [] => a.natAbs
  | (_i,c)::xs => 2*c.natAbs + mass a xs

def orbitProd (a : ℤ) (xs : Terms) : ℕ → ℕ
  | 0 => 1
  | n+1 => (orbitProd a xs n * code (3^n) a xs) % modulus

def cert (q : ℕ) (a : ℤ) (xs : Terms) (d c : ℤ) : Bool :=
  d.natAbs == q &&
  2^(29:ℕ) * (mass a xs)^29 + d.natAbs + 59*c.natAbs ≤ 2^145 &&
  orbitProd a xs 29 == (pack d + pack c * (modulus/(base-1))) % modulus

end F559Real.Cert

namespace F559Real.Cert
open Finset
variable {E : Type*} [Field E] {u : E}

theorem pack_eq (d : ℤ) : (pack d : Z) = (d : Z) := by
  cases d with
  | ofNat n => simp [pack]
  | negSucc n =>
    have hm : 0 < modulus := by decide
    rw [pack,Nat.cast_sub (Nat.mod_lt _ hm).le,ZMod.natCast_mod,ZMod.natCast_self,
      zero_sub,Int.cast_negSucc]

def coord (u : E) (a : ℤ) : Terms → E
  | [] => a
  | (i,c)::xs => c * (u^i + (u^i)⁻¹) + coord u a xs

theorem enc_coord (ho : orderOf u = 59) (s : ℕ) (a : ℤ) (xs : Terms) :
    Enc u (coord (u^s) a xs) (code s a xs : Z) (mass a xs) := by
  have hu : u^59 = 1 := by rw [←ho,pow_orderOf_eq_one]
  have hn : u ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 59 ≠ 0)] at hu; exact zero_ne_one hu
  induction xs with
  | nil =>
    rw [coord,code,mass,pack_eq]
    simpa using (Enc.atom (b:=u) a 0 (by decide))
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    let m := (s*i) % 59
    have hm : m < 59 := by unfold m; omega
    have he : (u^s)^i = u^m := by
      unfold m
      rw [←ho,pow_mod_orderOf,pow_mul]
    have he' : (u^m)⁻¹ = u^(59-m) := by
      apply mul_right_cancel₀ (pow_ne_zero m hn)
      rw [inv_mul_cancel₀ (pow_ne_zero m hn),←pow_add,Nat.sub_add_cancel hm.le,hu]
    have hc : Enc u ((c:E)*u^(59-m)) ((c:Z)*(base:Z)^(59-m)) c.natAbs := by
      by_cases hj : m = 0
      · rw [hj,Nat.sub_zero,hu,base_pow]
        simpa using (Enc.atom (b:=u) c 0 (by decide))
      · exact Enc.atom c _ (by omega)
    rw [coord,he,he',code,Nat.cast_add,Nat.cast_mul,pack_eq,Nat.cast_add,Nat.cast_pow,
      Nat.cast_pow,mass,mul_add,mul_add,two_mul]
    exact ((Enc.atom c m hm).add hc).add ih

theorem orbit_eval (ho : orderOf u = 59) (a : ℤ) (xs : Terms) (n : ℕ) :
    Enc u (∏ i ∈ range n, coord (u^(3^i)) a xs) (orbitProd a xs n : Z)
      (2^n * mass a xs ^ n) := by
  induction n with
  | zero => simpa [orbitProd] using Enc.num u 1
  | succ n ih =>
    rw [orbitProd,ZMod.natCast_mod,Nat.cast_mul,prod_range_succ,pow_succ,pow_succ]
    rw [show (2^n*2)*(mass a xs^n*mass a xs) = 2*(2^n*mass a xs^n)*mass a xs by ring]
    exact ih.mul (by rw [←ho,pow_orderOf_eq_one]) (enc_coord ho _ _ _)

theorem geometric (u : E) (c : ℤ) (n : ℕ) (hn : n ≤ 59) :
    Enc u ((c:E)*∑ i ∈ range n, u^i) ((c:Z)*∑ i ∈ range n, (base:Z)^i)
      (n*c.natAbs) := by
  induction n with
  | zero => simpa using Enc.num u 0
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,mul_add,Nat.succ_mul]
    exact (ih (by omega)).add (Enc.atom c _ hn)

theorem cert_eval {q : ℕ} {a : ℤ} {xs : Terms} {d c : ℤ} (h : cert q a xs d c = true)
    (ho : orderOf u = 59) :
    d.natAbs = q ∧ (∏ i ∈ range 29, coord (u^(3^i)) a xs) = (d:E) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hpr : IsPrimitiveRoot u 59 := by
    rw [←ho,IsPrimitiveRoot.iff_def]
    exact ⟨pow_orderOf_eq_one _,fun _ => orderOf_dvd_of_pow_eq_one⟩
  have hg := geometric u c 59 le_rfl
  have hh : (modulus/(base-1) : ℕ) = ∑ i ∈ range 59, base^i := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    apply Nat.cast_injective (R := ℤ)
    rw [modulus,Nat.cast_sub (by decide : 1 ≤ base^59),Nat.cast_mul,Nat.cast_sub (by decide : 1 ≤ base),
      Nat.cast_sum,Nat.cast_pow,Nat.cast_one]
    simp only [Nat.cast_pow,geom_sum_mul]
  have he := congrArg (fun x : ℕ => (x:Z)) h.2
  rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,pack_eq,pack_eq,hh,Nat.cast_sum] at he
  simp only [Nat.cast_pow] at he
  have ed : Enc u (d:E) (d:Z) d.natAbs := by
    simpa using Enc.atom (b:=u) d 0 (by decide)
  have H := ((orbit_eval ho a xs 29).sub ed).sub hg
  rw [he,add_sub_cancel_left,sub_self,hpr.geom_sum_eq_zero (by decide),mul_zero,sub_zero] at H
  exact ⟨h.1.1,sub_eq_zero.mp (H.sound h.1.2)⟩

end F559Real.Cert

/- Small prime norms for conductor 59, using the certificate format of
   Anon16Fermat5p43.SData. -/
namespace F559Real.Cert
def Covered (q : ℕ) : Prop := ∃ a xs d c, cert q a xs d c = true

theorem t353 : Covered 353 :=
  ⟨(1), [(23, 1), (26, -1)], (-353), (6), by decide +kernel⟩
theorem t709 : Covered 709 :=
  ⟨(-1), [(1, 1), (25, -1)], (-709), (12), by decide +kernel⟩
theorem t827 : Covered 827 :=
  ⟨(1), [(1, 1), (24, 1)], (827), (3157025676662639022), by decide +kernel⟩
theorem t1061 : Covered 1061 :=
  ⟨(-1), [(1, 1), (24, -1)], (1061), (-18), by decide +kernel⟩
theorem t1063 : Covered 1063 :=
  ⟨(1), [(1, 1), (3, -1)], (1063), (-18), by decide +kernel⟩
theorem t1181 : Covered 1181 :=
  ⟨(-1), [(7, -1), (23, 1)], (-1181), (20), by decide +kernel⟩
theorem t1297 : Covered 1297 :=
  ⟨(1), [(1, 1), (6, -1)], (-1297), (22), by decide +kernel⟩
theorem t1889 : Covered 1889 :=
  ⟨(1), [(1, 1), (8, 1)], (1889), (3157025676662639004), by decide +kernel⟩
theorem t2243 : Covered 2243 :=
  ⟨(0), [(1, 1), (2, -1), (6, -1)], (2243), (-9099545), by decide +kernel⟩
theorem t2477 : Covered 2477 :=
  ⟨(0), [(1, 1), (2, -1), (8, 1)], (2477), (9099465), by decide +kernel⟩
theorem t2713 : Covered 2713 :=
  ⟨(1), [(1, 1), (7, -1)], (-2713), (46), by decide +kernel⟩
theorem t2833 : Covered 2833 :=
  ⟨(1), [(1, 1), (4, 1)], (2833), (3157025676662638988), by decide +kernel⟩
theorem t3067 : Covered 3067 :=
  ⟨(0), [(1, 1), (2, -1), (12, -1)], (-3067), (-9099455), by decide +kernel⟩
theorem t3187 : Covered 3187 :=
  ⟨(0), [(1, 1), (4, -1), (10, 1)], (-3187), (9099561), by decide +kernel⟩
theorem t3539 : Covered 3539 :=
  ⟨(0), [(1, 1), (2, -1), (13, 1)], (3539), (9099447), by decide +kernel⟩
theorem t3541 : Covered 3541 :=
  ⟨(0), [(1, 1), (2, 1), (6, 1)], (-3541), (624502598081167677743), by decide +kernel⟩
theorem t3659 : Covered 3659 :=
  ⟨(0), [(1, 1), (15, 1), (24, 1)], (-3659), (624502598081167677745), by decide +kernel⟩
theorem t4013 : Covered 4013 :=
  ⟨(0), [(1, 1), (4, 1), (10, 1)], (-4013), (624502598081167677751), by decide +kernel⟩
theorem t4129 : Covered 4129 :=
  ⟨(-1), [(1, 1), (5, 1)], (-4129), (1163226735068), by decide +kernel⟩
theorem t4483 : Covered 4483 :=
  ⟨(1), [(1, 1), (6, 1)], (-4483), (3157025676662639112), by decide +kernel⟩
theorem t4603 : Covered 4603 :=
  ⟨(0), [(1, 1), (20, 1), (22, 1), (27, -1)], (4603), (4885260612740799), by decide +kernel⟩
theorem t4721 : Covered 4721 :=
  ⟨(0), [(1, 1), (3, -1), (17, 1)], (-4721), (9099587), by decide +kernel⟩
theorem t4957 : Covered 4957 :=
  ⟨(-1), [(1, 1), (7, 1)], (4957), (1163226734914), by decide +kernel⟩
theorem t5309 : Covered 5309 :=
  ⟨(-1), [(1, 1), (2, 1), (6, 1)], (-5309), (3157025676662639126), by decide +kernel⟩
theorem t5783 : Covered 5783 :=
  ⟨(-1), [(1, 1), (4, 1)], (5783), (1163226734900), by decide +kernel⟩
theorem t6373 : Covered 6373 :=
  ⟨(0), [(1, 1), (4, -1), (13, -1)], (6373), (-9099615), by decide +kernel⟩
theorem t6491 : Covered 6491 :=
  ⟨(0), [(14, -1), (25, -1), (29, -1)], (6491), (-624502598081167677793), by decide +kernel⟩
theorem t6607 : Covered 6607 :=
  ⟨(-1), [(1, 1), (5, -1), (13, 1)], (-6607), (112), by decide +kernel⟩
theorem t6961 : Covered 6961 :=
  ⟨(1), [(1, 1), (2, 1), (27, -1)], (-6961), (1163226735116), by decide +kernel⟩
theorem t7079 : Covered 7079 :=
  ⟨(0), [(11, -1), (18, -1), (24, -1)], (-7079), (-624502598081167677563), by decide +kernel⟩
theorem t7433 : Covered 7433 :=
  ⟨(-1), [(1, 1), (8, 1)], (-7433), (1163226735124), by decide +kernel⟩
theorem t7669 : Covered 7669 :=
  ⟨(0), [(1, 1), (2, 1), (8, -1)], (7669), (9099377), by decide +kernel⟩
theorem t7789 : Covered 7789 :=
  ⟨(0), [(1, 1), (3, 1), (15, 1)], (-7789), (624502598081167677815), by decide +kernel⟩
theorem t7907 : Covered 7907 :=
  ⟨(-1), [(1, 1), (11, -1)], (-7907), (134), by decide +kernel⟩
theorem t8377 : Covered 8377 :=
  ⟨(0), [(1, 1), (6, -1), (17, -1)], (-8377), (-9099365), by decide +kernel⟩
theorem t8731 : Covered 8731 :=
  ⟨(1), [(1, 1), (8, -1)], (-8731), (148), by decide +kernel⟩
theorem t8849 : Covered 8849 :=
  ⟨(0), [(1, 1), (7, -1), (18, -1)], (-8849), (-9099357), by decide +kernel⟩
theorem t8969 : Covered 8969 :=
  ⟨(-1), [(1, 1), (3, -1), (23, 1)], (8969), (-152), by decide +kernel⟩
theorem t9203 : Covered 9203 :=
  ⟨(0), [(1, 1), (4, 1), (19, 1)], (9203), (624502598081167677527), by decide +kernel⟩
theorem t9323 : Covered 9323 :=
  ⟨(-1), [(1, 1), (3, -1), (16, 1)], (9323), (-158), by decide +kernel⟩
theorem t9439 : Covered 9439 :=
  ⟨(0), [(1, 1), (2, -1), (11, -1)], (-9439), (-9099347), by decide +kernel⟩
theorem t9677 : Covered 9677 :=
  ⟨(1), [(7, 1), (9, -1)], (9677), (-164), by decide +kernel⟩
theorem t10267 : Covered 10267 :=
  ⟨(-1), [(12, -1), (15, -1)], (-10267), (-3157025676662638862), by decide +kernel⟩
theorem t10501 : Covered 10501 :=
  ⟨(0), [(1, 1), (3, 1), (24, -1)], (10501), (9099329), by decide +kernel⟩
theorem t10739 : Covered 10739 :=
  ⟨(1), [(1, 1), (3, -1), (9, -1)], (-10739), (182), by decide +kernel⟩
theorem t10973 : Covered 10973 :=
  ⟨(1), [(11, 1), (14, 1)], (-10973), (3157025676662639222), by decide +kernel⟩
theorem t11093 : Covered 11093 :=
  ⟨(-1), [(1, 1), (6, -1)], (-11093), (188), by decide +kernel⟩
theorem t11329 : Covered 11329 :=
  ⟨(0), [(1, 1), (6, 1), (7, 1)], (-11329), (624502598081167677875), by decide +kernel⟩
theorem t11447 : Covered 11447 :=
  ⟨(0), [(1, 1), (5, -1), (23, 1)], (-11447), (9099701), by decide +kernel⟩
theorem t11681 : Covered 11681 :=
  ⟨(1), [(1, 1), (2, 1), (9, 1)], (-11681), (54574673827342029268632), by decide +kernel⟩
theorem t11801 : Covered 11801 :=
  ⟨(0), [(1, 1), (2, 1), (4, 1), (23, -1)], (11801), (4885260612740677), by decide +kernel⟩
theorem t12037 : Covered 12037 :=
  ⟨(1), [(1, 1), (2, 1), (6, -1)], (12037), (1163226734794), by decide +kernel⟩
theorem t12391 : Covered 12391 :=
  ⟨(0), [(1, 1), (2, 1), (16, 1), (26, 1)], (-12391), (2622754320519873463769541), by decide +kernel⟩
theorem t12743 : Covered 12743 :=
  ⟨(1), [(1, 1), (2, 1), (7, 1)], (-12743), (54574673827342029268650), by decide +kernel⟩
theorem t12979 : Covered 12979 :=
  ⟨(-1), [(1, 1), (2, 1), (21, 1)], (-12979), (3157025676662639256), by decide +kernel⟩
theorem t13099 : Covered 13099 :=
  ⟨(0), [(1, 1), (2, 1), (27, 1)], (-13099), (624502598081167677905), by decide +kernel⟩
theorem t13217 : Covered 13217 :=
  ⟨(1), [(1, 1), (6, 1), (19, 1)], (13217), (54574673827342029268210), by decide +kernel⟩
theorem t13451 : Covered 13451 :=
  ⟨(1), [(1, 1), (2, 1), (14, -1)], (-13451), (1163226735226), by decide +kernel⟩
theorem t13687 : Covered 13687 :=
  ⟨(1), [(1, 1), (3, 1), (15, 1)], (-13687), (54574673827342029268666), by decide +kernel⟩
theorem t13807 : Covered 13807 :=
  ⟨(0), [(1, 1), (2, 1), (3, 1), (17, -1)], (13807), (4885260612740643), by decide +kernel⟩
theorem t14159 : Covered 14159 :=
  ⟨(-1), [(8, -1), (28, -1)], (14159), (-3157025676662639276), by decide +kernel⟩
theorem t14633 : Covered 14633 :=
  ⟨(0), [(1, 1), (3, 1), (13, 1)], (-14633), (624502598081167677931), by decide +kernel⟩
theorem t14867 : Covered 14867 :=
  ⟨(0), [(1, 1), (8, 1), (28, 1)], (14867), (624502598081167677431), by decide +kernel⟩
theorem t14869 : Covered 14869 :=
  ⟨(1), [(1, 1), (3, 1), (14, 1)], (14869), (54574673827342029268182), by decide +kernel⟩
theorem t16519 : Covered 16519 :=
  ⟨(1), [(1, 1), (5, -1), (13, 1)], (-16519), (1163226735278), by decide +kernel⟩
theorem t16993 : Covered 16993 :=
  ⟨(1), [(1, 1), (18, 1)], (16993), (3157025676662638748), by decide +kernel⟩
theorem t17581 : Covered 17581 :=
  ⟨(-1), [(25, 1), (29, -1)], (17581), (-298), by decide +kernel⟩
theorem t18289 : Covered 18289 :=
  ⟨(-1), [(1, 1), (7, -1)], (18289), (-310), by decide +kernel⟩
theorem t19469 : Covered 19469 :=
  ⟨(1), [(1, 1), (4, -1), (17, 1)], (-19469), (1163226735328), by decide +kernel⟩
theorem t19471 : Covered 19471 :=
  ⟨(-1), [(1, 1), (4, -1)], (-19471), (330), by decide +kernel⟩
theorem t20177 : Covered 20177 :=
  ⟨(1), [(1, 1), (2, 1), (4, 1), (7, 1)], (-20177), (79832689783834658219010574), by decide +kernel⟩
theorem t20297 : Covered 20297 :=
  ⟨(1), [(1, 1), (3, 1), (4, 1)], (20297), (54574673827342029268090), by decide +kernel⟩
theorem t20533 : Covered 20533 :=
  ⟨(0), [(1, 1), (3, -1), (4, 1), (21, 1)], (20533), (4885260612740529), by decide +kernel⟩
theorem t20887 : Covered 20887 :=
  ⟨(-1), [(1, 1), (3, 1), (13, 1)], (20887), (3157025676662638682), by decide +kernel⟩
theorem t21121 : Covered 21121 :=
  ⟨(0), [(1, 1), (5, -1), (19, 1)], (21121), (9099149), by decide +kernel⟩
theorem t21713 : Covered 21713 :=
  ⟨(0), [(1, 1), (2, 1), (24, -1)], (-21713), (9099875), by decide +kernel⟩
theorem t22067 : Covered 22067 :=
  ⟨(0), [(1, 1), (2, 1), (8, 1), (18, 1)], (-22067), (2622754320519873463769705), by decide +kernel⟩
theorem t22303 : Covered 22303 :=
  ⟨(0), [(1, 1), (2, 1), (24, 1)], (-22303), (624502598081167678061), by decide +kernel⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
theorem coverage (q : ℕ) (hq : q ≤ 23000) (hp : IsPrimePow q)
    (h : q % 59 = 1 ∨ q % 59 = 58) : Covered q := by
  have aux : ∀ n : Fin 390, ∀ j : Fin 2,
      let m := n.val * 59 + (if j.val = 0 then 1 else 58)
      m ≤ 23000 → IsPrimePow m → m ∈ [353, 709, 827, 1061, 1063, 1181, 1297, 1889, 2243, 2477, 2713, 2833, 3067, 3187, 3539, 3541, 3659, 4013, 4129, 4483, 4603, 4721, 4957, 5309, 5783, 6373, 6491, 6607, 6961, 7079, 7433, 7669, 7789, 7907, 8377, 8731, 8849, 8969, 9203, 9323, 9439, 9677, 10267, 10501, 10739, 10973, 11093, 11329, 11447, 11681, 11801, 12037, 12391, 12743, 12979, 13099, 13217, 13451, 13687, 13807, 14159, 14633, 14867, 14869, 16519, 16993, 17581, 18289, 19469, 19471, 20177, 20297, 20533, 20887, 21121, 21713, 22067, 22303] := by decide +kernel
  have he : q ∈ [353, 709, 827, 1061, 1063, 1181, 1297, 1889, 2243, 2477, 2713, 2833, 3067, 3187, 3539, 3541, 3659, 4013, 4129, 4483, 4603, 4721, 4957, 5309, 5783, 6373, 6491, 6607, 6961, 7079, 7433, 7669, 7789, 7907, 8377, 8731, 8849, 8969, 9203, 9323, 9439, 9677, 10267, 10501, 10739, 10973, 11093, 11329, 11447, 11681, 11801, 12037, 12391, 12743, 12979, 13099, 13217, 13451, 13687, 13807, 14159, 14633, 14867, 14869, 16519, 16993, 17581, 18289, 19469, 19471, 20177, 20297, 20533, 20887, 21121, 21713, 22067, 22303] := by
    rcases h with h|h
    · have hs := aux ⟨q/59,by omega⟩ 0
      simp only [Fin.val_zero,ite_true] at hs
      rw [show q/59*59+1=q by omega] at hs
      exact hs hq hp
    · have hs := aux ⟨q/59,by omega⟩ 1
      simp only [Fin.val_one,ite_false,one_ne_zero] at hs
      rw [show q/59*59+58=q by omega] at hs
      exact hs hq hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t353
  · exact t709
  · exact t827
  · exact t1061
  · exact t1063
  · exact t1181
  · exact t1297
  · exact t1889
  · exact t2243
  · exact t2477
  · exact t2713
  · exact t2833
  · exact t3067
  · exact t3187
  · exact t3539
  · exact t3541
  · exact t3659
  · exact t4013
  · exact t4129
  · exact t4483
  · exact t4603
  · exact t4721
  · exact t4957
  · exact t5309
  · exact t5783
  · exact t6373
  · exact t6491
  · exact t6607
  · exact t6961
  · exact t7079
  · exact t7433
  · exact t7669
  · exact t7789
  · exact t7907
  · exact t8377
  · exact t8731
  · exact t8849
  · exact t8969
  · exact t9203
  · exact t9323
  · exact t9439
  · exact t9677
  · exact t10267
  · exact t10501
  · exact t10739
  · exact t10973
  · exact t11093
  · exact t11329
  · exact t11447
  · exact t11681
  · exact t11801
  · exact t12037
  · exact t12391
  · exact t12743
  · exact t12979
  · exact t13099
  · exact t13217
  · exact t13451
  · exact t13687
  · exact t13807
  · exact t14159
  · exact t14633
  · exact t14867
  · exact t14869
  · exact t16519
  · exact t16993
  · exact t17581
  · exact t18289
  · exact t19469
  · exact t19471
  · exact t20177
  · exact t20297
  · exact t20533
  · exact t20887
  · exact t21121
  · exact t21713
  · exact t22067
  · exact t22303

end F559Real.Cert

/- Adapted from Anon16Fermat5p43.SSmall, with the substitution induced
   by cubing a primitive root of unity. -/
noncomputable section
namespace F559Real.Cert
open Finset NumberField Polynomial Cyclo

theorem sigma_exists : ∃ σ : R ≃ₐ[ℤ] R, σ lam = lam^3-6*lam^2+9*lam := by
  have h : eval₂ (algebraMap ℚ K) (L^3-6*L^2+9*L) f=0 := by
    apply emb.injective
    rw [← aeval_def, map_zero]
    change emb.toRatAlgHom (aeval (L^3-6*L^2+9*L) f) = 0
    rw [← aeval_algHom_apply]
    change aeval (emb (L^3-6*L^2+9*L)) f = 0
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, emb_L]
    have hn := hw.ne_zero (by decide)
    rw [show T w^3-6*T w^2+9*T w = T (w^3) by unfold T; field_simp; ring]
    exact root (hw.pow_of_coprime _ (by decide))
  let g := (AdjoinRoot.lift _ _ h).toRatAlgHom
  let σ := AlgEquiv.ofBijective g g.bijective
  refine ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv,?_⟩
  apply Subtype.ext
  exact AdjoinRoot.lift_root h


def tr : ℕ → R
  | 0 => 2
  | 1 => 2-lam
  | n+2 => (2-lam)*tr (n+1)-tr n

def elem (a : ℤ) : Terms → R
  | [] => a
  | (i,c)::xs => c * tr i + elem a xs

variable {E : Type*} [Field E] {u : E} {j : R →+* E}

theorem tr_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (i : ℕ) :
    j (tr i) = u^i + (u^i)⁻¹ := by
  induction i using Nat.twoStepInduction with
  | zero => rw [tr,map_ofNat,pow_zero,inv_one]; norm_num
  | one => rw [tr,map_sub,map_ofNat,hu,pow_one]; ring
  | more n h h' =>
    rw [tr,map_sub,map_mul,map_sub,map_ofNat,h,h',hu,pow_succ u (n+1),pow_succ]
    have hn := pow_ne_zero n h0
    field_simp
    ring

theorem elem_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (a : ℤ) (xs : Terms) :
    j (elem a xs) = coord u a xs := by
  induction xs with
  | nil => rw [elem,coord,map_intCast]
  | cons x xs ih =>
    rw [elem,coord,map_add,map_mul,map_intCast,tr_map h0 hu,ih]

theorem iter_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) {σ : R ≃ₐ[ℤ] R}
    (hs : σ lam = lam^3-6*lam^2+9*lam) (n : ℕ) :
    j ((σ^n) lam) = 2-u^(3^n)-(u^(3^n))⁻¹ := by
  induction n with
  | zero => rw [pow_zero,AlgEquiv.one_apply,hu,pow_zero,pow_one]
  | succ n ih =>
    rw [pow_succ,AlgEquiv.mul_apply,hs]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,ih]
    rw [pow_succ (3:ℕ) n, pow_mul]
    have hn := pow_ne_zero (3^n) h0
    field_simp
    ring

theorem certified_product {q : ℕ} (h : Covered q) :
    ∃ (σ : R ≃ₐ[ℤ] R) (g : R) (d : ℤ), d.natAbs = q ∧ (∏ i ∈ range 29, (σ^i) g) = (d:R) := by
  let j := inc
  have hj : Function.Injective j := inc_inj
  have h0 := hw.ne_zero (by decide)
  have hu : j lam = 2-w-w⁻¹ := inc_lam
  have ho : orderOf w = 59 := hw.eq_orderOf.symm
  obtain ⟨σ,hs⟩ := sigma_exists
  obtain ⟨a,xs,d,c,hc⟩ := h
  obtain ⟨hd,he⟩ := cert_eval hc ho
  refine ⟨σ,elem a xs,d,hd,hj ?_⟩
  rw [map_prod,map_intCast,←he]
  apply prod_congr rfl
  intro i _
  exact elem_map (j:=j.comp (σ^i).toRingHom) (pow_ne_zero _ h0) (iter_map h0 hu hs i) _ _

theorem certified_principal {P : Ideal R} (hp : P.IsPrime)
    (hn : Ideal.absNorm P ≠ 0) (h : Covered (Ideal.absNorm P)) : P.IsPrincipal := by
  obtain ⟨σ,g,d,hd,he⟩ := certified_product h
  have hm : ∏ i ∈ range 29, (σ^i) g ∈ P := by
    rw [he]
    have ht := Ideal.absNorm_mem P
    rw [←hd,Nat.cast_natAbs] at ht
    rcases le_total 0 d with h|h
    · rwa [abs_of_nonneg h] at ht
    · rw [abs_of_nonpos h,Int.cast_neg] at ht
      exact P.neg_mem_iff.mp ht
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  have hnorm : (Algebra.norm ℤ g)^29 = d^29 := by
    have h := congrArg (Algebra.norm ℤ) he
    have hm : Algebra.norm ℤ (d:R) = d^29 := by
      change Algebra.norm ℤ (algebraMap ℤ R d) = d^29
      rw [Algebra.norm_algebraMap,RingOfIntegers.rank,degree]
    simpa only [map_prod,Algebra.norm_eq_of_algEquiv,prod_const,card_range,hm] using h
  have hg : Ideal.absNorm (Ideal.span {(σ^i) g}) = Ideal.absNorm P := by
    rw [Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv,←hd]
    apply Nat.pow_left_injective (by decide : (29:ℕ) ≠ 0)
    simpa only [Int.natAbs_pow] using congrArg Int.natAbs hnorm
  refine ⟨(σ^i) g,?_⟩
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  rw [hA,map_mul] at hg
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hn (hg.trans (mul_one _).symm)
  change P = Ideal.span {(σ^i) g}
  rw [hA,he,Ideal.mul_top]

end F559Real.Cert

namespace F559Real
open NumberField Cert
open scoped nonZeroDivisors

theorem small_ideal {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime)
    (hb : Ideal.absNorm (I:Ideal R) ≤ 23000) : (I:Ideal R).IsPrincipal := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  have hn : Ideal.absNorm P ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact hn)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  let j := Ideal.Quotient.mk P
  by_cases h0 : j lam = 0
  · have hmem : lam ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hm := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le hm
    rw [lam_norm] at hd
    have he : Ideal.absNorm P = 59 := (Nat.dvd_prime (by decide : Nat.Prime 59)).mp hd
      |>.resolve_left (by rw [hcard];exact (FiniteField.isPrimePow_card _).ne_one)
    change P.IsPrincipal
    refine ⟨lam,?_⟩
    obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hm
    have hl := lam_norm
    rw [hA,map_mul,←he] at hl
    have he' : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
      mul_left_cancel₀ hn (hl.trans (mul_one _).symm)
    change P = Ideal.span {lam}
    rw [hA,he',Ideal.mul_top]
  apply certified_principal (P:=P) h hn
  apply coverage _ hb
  · rw [hcard]; exact FiniteField.isPrimePow_card _
  · rw [hcard]
    exact PlaceField.residue j h0

end F559Real
end

/- Paired character estimates from Anon16Fermat5p43.RChar, RFE, RPair and RKernel. -/
/- Unramified class characters and the logarithmic derivative on the real ray.
The idele conventions and derivative calculation follow ArithAdele, ArithCFT
and PeriodRelationsFrobenius (Apache-2.0)
of the OpenAI number theory library. -/
noncomputable section
namespace F559Class.Analytic
open Fermat529.HalfPlane
open Filter NumberField IsDedekindDomain OAI.NumberTheory.Transcendence
  OAI.NumberTheory.Transcendence.Arith
open scoped Topology nonZeroDivisors Classical

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma char_square {m : ℕ} (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ x, χ (x^m) = 1)
    (g : ClassGroup (𝓞 K)) : (χ g : ℂ)^m = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow,hq,Units.val_one]

def primeClass (v : FinPlace K) : ClassGroup (𝓞 K) :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩

theorem lift_character {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ x, χ (x^m) = 1) :
    ∃ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) ∧ (∀ w, ψ.parityBit w = 0) ∧
      (ψ = 1 ↔ χ = 1) ∧ ∀ v, (ψ.euler v : ℂ) = χ (primeClass v) := by
  let f : ClassGroup (𝓞 K) →* ℂ := (Units.coeHom ℂ).comp χ
  have halg (g : ClassGroup (𝓞 K)) : f g ∈ qbar := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (hm : 0 < m)
    change IsAlgebraic ℚ ((χ g : ℂ)^m)
    rw [char_square χ hq]
    exact isAlgebraic_one
  let φ := f.codRestrict qbar halg
  let θ := φ.comp Idele.classMap
  have hopen : IsOpen (θ.ker : Set (Idele K)) :=
    Idele.isLocallyConstant_classMap (φ.ker : Set (ClassGroup (𝓞 K)))
  have hdiag (a : Kˣ) : θ (Idele.diag a) = 1 := by
    rw [MonoidHom.comp_apply,Idele.classMap_diag,map_one]
  let ψ : CFT.Hecke K := {toChar := ⟨θ,hopen⟩, principal := hdiag}
  have he (x : Idele K) : (ψ x : ℂ) = χ (Idele.classMap x) := rfl
  have hu (v : FinPlace K) : ψ.Unramified v := by
    apply CFT.Hecke.unramified_iff.mpr
    intro x hx
    change φ (Idele.classMap (Idele.single (.fin v) x)) = 1
    rw [Idele.classMap_single,hx,zpow_zero,map_one]
  refine ⟨ψ,hu,?_,?_,?_⟩
  · intro w
    have hp : ψ.parity w = 1 := by
      change φ (ClassGroup.mk K (Idele.ideal (Idele.single (.inf w) (-1)))) = 1
      rw [Idele.ideal_single_inf,map_one,map_one]
    rw [CFT.Hecke.parityBit,ite_eq_left hp]
  · constructor
    · intro h
      apply MonoidHom.ext
      intro g
      obtain ⟨x,rfl⟩ := Idele.classMap_surjective g
      apply Units.ext
      rw [← he,h]
      rfl
    · intro h
      apply CFT.Hecke.ext
      intro x
      apply Subtype.ext
      rw [he,h]
      rfl
  · intro v
    rw [(hu v).euler_eq,CFT.Hecke.component_apply,he,Idele.classMap_single,v.ord_uniformizer,zpow_one]
    rfl

open PeriodRelations.Frobenius.CharacterSums
open Arith.Prime.PIT.Analytic (normReal)


def twist (χ : ClassGroup (𝓞 K) →* ℂˣ) (i : Powers K) : ℂ :=
  χ (ClassGroup.mk0 (powerIdeal i))

omit [NumberField K] in
theorem norm_value {m : ℕ} (hm : 0 < m)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ c, χ (c^m) = 1)
    (g : ClassGroup (𝓞 K)) : ‖(χ g:ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (char_square χ hq g) hm.ne'

private theorem twist_power (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (v : FinPlace K) (n : ℕ) :
    twist χ (v,n) = (χ (primeClass v) : ℂ)^(n+1) := by
  unfold twist powerIdeal primeClass
  rw [map_pow,map_pow,Units.val_pow_eq_pow_val]

private theorem term_power (v : FinPlace K) (n : ℕ) (s : ℝ) :
    (term (v,n) s : ℂ) = Real.log (normReal v) *
      Complex.exp (-(s:ℂ) * Real.log (normReal v)) ^ (n+1) := by
  have ht : logNorm (v,n) = ((n+1:ℕ):ℝ) * Real.log (normReal v) := by
    change Real.log (Ideal.absNorm (v.asIdeal ^ (n+1)) : ℝ) = _
    rw [map_pow,Nat.cast_pow,Real.log_pow]
    rfl
  unfold Fermat529.HalfPlane.term
  rw [ht,Complex.ofReal_mul,Complex.ofReal_exp,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring_nf

private theorem local_sum (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (ψ : CFT.Hecke K) (hψ : ∀ v, (ψ.euler v : ℂ) = χ (primeClass v))
    (v : FinPlace K) (s : ℝ) (hs : 11/10 ≤ s) :
    HasSum (fun n : ℕ => twist χ (v,n) * (term (v,n) s : ℂ)) (logDeriv (d ψ v) s) := by
  have hnorm : ‖x ψ v s‖ < 1 := by
    apply lt_of_le_of_lt (x_bound ψ v (s:=s) le_rfl)
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · unfold normReal
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    · rw [Complex.ofReal_re]; linarith
  have hd : HasDerivAt (d ψ v) (x ψ v s * Real.log (normReal v)) (s : ℂ) := by
    unfold d x
    simpa [mul_assoc] using
      ((((((hasDerivAt_id' (s:ℂ)).neg.mul_const (Real.log (normReal v) : ℂ)).cexp).const_mul
        (ψ.euler v : ℂ)).neg).const_add 1)
  rw [logDeriv_apply,hd.deriv,div_eq_mul_inv,show d ψ v s = 1 - x ψ v s from rfl]
  refine ((hasSum_geometric_of_norm_lt_one hnorm).mul_left
    (x ψ v s * Real.log (normReal v))).congr_fun ?_
  intro n
  rw [twist_power χ,term_power]
  unfold x
  rw [hψ,mul_pow,pow_succ,pow_succ]
  ring

theorem log_sum {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (hq : ∀ c, χ (c^m) = 1) (ψ : CFT.Hecke K)
    (he : ∀ v, (ψ.euler v : ℂ) = χ (primeClass v))
    {s : ℝ} (hs : 11/10 ≤ s) :
    HasSum (fun i : Powers K => twist χ i * (term i s : ℂ)) (-logDeriv (ψ.L ∅) (s:ℂ)) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hs' : 1 < (s:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hn := ψ.L_ne_zero ∅ hs'
  have hd := (ψ.L_analyticAt ∅ (s:=s) (fun _ h => by rw [h] at hs'; simp at hs')).differentiableAt
  have hn' : (L ψ)⁻¹ = fun z => 1 / ψ.L ∅ z := by ext; simp [L]
  have hsumm : Summable (fun i : Powers K => twist χ i * (term i s : ℂ)) := by
    apply Summable.of_norm
    simpa only [norm_mul,twist,norm_value hm χ hq,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (term_nonneg _ _)] using (summable_term (K:=K) hs)
  have hb := hsumm.hasSum.prod_fiberwise (g:=fun v => logDeriv (d ψ v) s)
    (fun v => local_sum χ ψ he v s hs)
  have hh := (logDerivative ψ hs').unique hb
  rw [hn',logDeriv_fun_div (f:=fun _ => (1:ℂ)) _ (fun h => one_ne_zero h) hn
    (differentiableAt_const _) hd,logDeriv_const,Pi.zero_apply,zero_sub] at hh
  exact hh.symm ▸ hsumm.hasSum

end F559Class.Analytic
end
/- Extend Anon16Fermat5p29.Part2CompletedFE to inverse pairs of class characters. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Classical BigOperators ENNReal NNReal Pointwise
open Fermat529.HalfPlane Fermat529.HalfPlane.Completed
namespace F559Class.Analytic
namespace Completed
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
set_option maxHeartbeats 300000 in
lemma reflect_pair (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0)
    (z : ℂ) :
    ‖disc K (1-z) * reg ψ (1-z)‖ = ‖disc K z * reg ψ⁻¹ z‖ := by
  obtain ⟨c,hc,he⟩ := global_ratio ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v) (fun w => by rw [Hecke.parityBit_inv,hp])
  have eq : (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) =
      fun z : ℂ => c * (disc K z * reg ψ⁻¹ z) := by
    have hd : Differentiable ℂ (disc K) := disc_entire
    have hr := reg_entire ψ
    have hr2 := reg_entire ψ⁻¹
    have ha : Differentiable ℂ (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) := (hd.mul hr).comp ((differentiable_const (1:ℂ)).sub differentiable_id)
    have hb : Differentiable ℂ (fun z : ℂ => c * (disc K z * reg ψ⁻¹ z)) := (differentiable_const c).mul (hd.mul hr2)
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (fun s _ => ha.analyticAt s) (fun s _ => hb.analyticAt s) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with s hs
    have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hpoly : poly ψ (1-s) = poly ψ⁻¹ s := by unfold poly; by_cases h : ψ = 1 <;> simp only [inv_eq_one, h, ite_true, ite_false]; ring
    have hd0 : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
    rw [reg_eq ψ⁻¹ s (fun _ => ⟨h0,h1⟩),reg_eq ψ (1-s)
      (fun _ => ⟨sub_ne_zero.mpr (Ne.symm h1),by simpa using h0⟩),hpoly,
      ψ.test_standard.Z_fe,sub_sub_cancel]
    have hstd : ψ.standard = (ψ⁻¹).standard := by
      rw [standard_eq ψ hu hp,standard_eq ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v) (fun w => by rw [Hecke.parityBit_inv,hp])]
    rw [hstd, he s hs]
    have hd' : disc K (1-s) * ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s - 1/2) =
        disc K s := by
      unfold disc
      rw [← Complex.cpow_add _ _ hd0]
      congr 1
      ring
    rw [←hd']
    ring
  have h := congrArg norm (congrFun eq z)

  rwa [norm_mul c,hc,one_mul] at h


def H (z : ℂ) := disc K z * reg ψ z

lemma entire : Differentiable ℂ (H ψ) := disc_entire.mul (reg_entire ψ)

lemma value (z : ℂ) (hz : ψ = 1 → z ≠ 0 ∧ z ≠ 1) :
    H ψ z = (if ψ = 1 then z * (z-1) else 1) *
        (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (z/2)) * Thesis.Z ψ.standard ψ z := by
  rw [H,reg_eq ψ z hz,←mul_assoc,mul_comm (disc K z)]
  rfl

lemma bound (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ‖H ψ z‖ ≤ Real.exp (C * size z) := by
  obtain ⟨C,hC,h⟩ := on_side ψ (edge K ψ hu hp)
  obtain ⟨D,hD,g⟩ := on_side ψ⁻¹ (edge K ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v)
    (fun w => by rw [Hecke.parityBit_inv,hp]))
  refine ⟨C+5*D,by positivity,fun z => ?_⟩
  rcases le_total (-1/2) z.re with hz | hz
  · exact (h z hz).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (zero_le_one.trans (size_one z))))
  · rw [H,← sub_sub_cancel (1:ℂ) z,reflect_pair ψ hu hp,sub_sub_cancel]
    apply (g (1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith)).trans
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (size_flip z) hD.le
    nlinarith [size_one z]

end Completed
end F559Class.Analytic
end

noncomputable section
namespace F559Class.Analytic
open NumberField OAI.NumberTheory.Transcendence.Arith CFT Fermat529.HalfPlane
open Complex Completed
open scoped Classical ComplexConjugate
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

set_option maxHeartbeats 600000 in
lemma good (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    Right (fun z => (adjust ψ (H ψ) z + adjust ψ⁻¹ (H ψ⁻¹) z)/2) := by
  have hu' : ∀ w, ψ⁻¹.Unramified w := fun v => by rw [Hecke.unramified_inv]; exact hu v
  have hp' : ∀ w, ψ⁻¹.parityBit w = 0 := fun w => by rw [Hecke.parityBit_inv,hp]
  have hn := completed_ne ψ (entire ψ) (value ψ)
  have hn' := completed_ne ψ⁻¹ (entire ψ⁻¹) (value ψ⁻¹)
  let G := H ψ * H ψ⁻¹
  have hd : Differentiable ℂ G := (entire ψ).mul (entire ψ⁻¹)
  have he : ∀ z, ‖G (1-z)‖ = ‖G z‖ := by
    intro z
    simp only [G,Pi.mul_apply,norm_mul,H,reflect_pair ψ hu hp,reflect_pair ψ⁻¹ hu' hp',inv_inv,mul_comm]
  have hg : ∀ z : ℂ, 1/2 < z.re → G z ≠ 0 :=
    fun z hz => mul_ne_zero (hn z hz) (hn' z hz)
  have hb : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ))) := by
    obtain ⟨C,_,hc⟩ := bound ψ hu hp
    obtain ⟨D,_,hd⟩ := bound ψ⁻¹ hu' hp'
    refine ⟨C+D,0,fun z _ => ?_⟩
    unfold G
    rw [Pi.mul_apply,norm_mul,add_mul,Real.exp_add]
    exact mul_le_mul (hc z) (hd z) (norm_nonneg _) (Real.exp_pos _).le
  intro z hz
  have h0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hpos := logDeriv_nonneg hd he hb hg hz
  rw [show G = H ψ * H ψ⁻¹ from rfl,logDeriv_mul _ (hn z hz) (hn' z hz)
    (entire ψ _) (entire ψ⁻¹ _),add_re] at hpos
  have hinv : 0 < (1/z).re := by
    rw [one_div,inv_re]
    exact div_pos (by linarith) (normSq_pos.mpr h0)
  have hdiff (a : Hecke K) (h : H a z ≠ 0) : DifferentiableAt ℂ (logDeriv (H a)) z :=
    ((entire a).deriv z).div (entire a z) h
  have h := hdiff ψ (hn z hz)
  have h' := hdiff ψ⁻¹ (hn' z hz)
  simp only [adjust,inv_eq_one]
  constructor
  · have hdif : DifferentiableAt ℂ (fun t : ℂ => if ψ = 1 then (0:ℂ) else 1/t) z := by
      split
      · exact differentiableAt_const _
      · exact (differentiableAt_const _).div differentiableAt_id h0
    exact (((h.add hdif).add_const _).add ((h'.add hdif).add_const _)).div_const _
  · split <;> simp only [div_ofNat_re,add_re,zero_re,one_re] <;> linarith

def weight (χ : ClassGroup (𝓞 K) →* ℂˣ) (i : Powers K) : ℝ := (twist χ i).re

set_option maxHeartbeats 600000 in
theorem compare {m : ℕ} (hm : 0 < m) (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (hχ : χ ≠ 1) (hq : ∀ c, χ (c^m) = 1) :
    ∃ G : ℂ → ℂ, Right G ∧ ∀ x : ℝ, 11/10 ≤ x →
      ∃ v : ℝ, G x = ↑(commonArch K x - v) ∧
      HasSum (fun i : Powers K => weight χ i * term i x) v := by
  obtain ⟨ψ,hu,hp,ht,he⟩ := lift_character hm χ hq
  have hn : ψ ≠ 1 := mt ht.mp hχ
  have hu' : ∀ w, ψ⁻¹.Unramified w := fun v => by rw [Hecke.unramified_inv]; exact hu v
  have hp' : ∀ w, ψ⁻¹.parityBit w = 0 := fun w => by rw [Hecke.parityBit_inv,hp]
  have he' : ∀ v, (ψ⁻¹.euler v : ℂ) = χ⁻¹ (primeClass v) := by
    intro v
    rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val,←he,(hu v).euler_eq,(hu' v).euler_eq]
    simp [Hecke.component_apply]
  refine ⟨_,good ψ hu hp,fun x hx => ?_⟩
  have h := log_sum hm χ hq ψ he hx
  have h' := log_sum hm χ⁻¹ (fun g => by rw [MonoidHom.inv_apply,hq,inv_one]) ψ⁻¹ he' hx
  have hs := (h.add h').div_const (2:ℂ)
  have hw : HasSum (fun i : Powers K => ((weight χ i * term i x : ℝ) : ℂ))
      ((-logDeriv (ψ.L ∅) x + -logDeriv (ψ⁻¹.L ∅) x)/2) := by
    refine hs.congr_fun ?_
    intro i
    have ht' : twist χ⁻¹ i = conj (twist χ i) := by
      unfold twist
      rw [MonoidHom.inv_apply,Units.val_inv_eq_inv_val]
      symm
      apply mul_left_cancel₀ (Units.ne_zero _)
      rw [Complex.mul_conj',norm_value hm χ hq,mul_inv_cancel₀ (Units.ne_zero _)]
      norm_num
    simp only [ht',weight,Complex.ofReal_mul]
    rw [←add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  have hv := (Complex.summable_ofReal.mp hw.summable).hasSum
  have hve := (Complex.hasSum_ofReal.mpr hv).unique hw
  refine ⟨_,?_,hv⟩
  have hx' : 1 < x := by linarith
  rw [adjust_value ψ hp (value ψ) hx',adjust_value ψ⁻¹ hp' (value ψ⁻¹) hx',
    ite_eq_right hn, ite_eq_right (mt inv_eq_one.mp hn),Complex.ofReal_sub]
  linear_combination hve

end F559Class.Analytic
end
/- Scale 24 for the half-plane bound, adapted from Anon16Fermat5p29.Part2HalfPlane. -/
noncomputable section
namespace F559Class.Bounds
open Fermat543.Bounds
open Fermat529.HalfPlane Complex Metric

def kernelR (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((z - 1) / z) * (F z - G z) - 1 / z) / ((F z + 24) * (G z + 24))

lemma shiftR {u : ℂ} (hu : 0 < u.re) : 24 ≤ ‖u + 24‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num
  linarith

lemma shift_neR {u : ℂ} (hu : 0 < u.re) : u + 24 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 24).trans_le (shiftR hu))

lemma separationR {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    24 * ‖u - v‖ ≤ ‖u + 24‖ * ‖v + 24‖ := by
  have ha : ‖u - 24‖ ≤ ‖u + 24‖ := by
    simpa using cayley hu (show (0 : ℝ) < 24 by norm_num)
  have hb : ‖v - 24‖ ≤ ‖v + 24‖ := by
    simpa using cayley hv (show (0 : ℝ) < 24 by norm_num)
  have he := norm_sub_le ((u-24)*(v+24)) ((v-24)*(u+24))
  rw [show (u-24)*(v+24)-(v-24)*(u+24) = 48*(u-v) by ring,
    norm_mul,norm_mul,norm_mul] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v+24)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (u+24))]

lemma kernel_boundR {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : ‖kernelR F G z‖ ≤ 26 / 576 := by
  have hu := (hf z hz).2
  have hv := (hg z hz).2
  have hp := mul_le_mul (shiftR hu) (shiftR hv) (by norm_num) (norm_nonneg _)
  have h1 : ‖1 / z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have h := hz.trans_le (re_le_norm z)
    rw [div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  unfold kernelR
  rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h2 := mul_le_of_le_one_left (norm_nonneg (F z - G z)) (blaschke hz)
  linarith [separationR hu hv]

lemma kernel_diffR {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ (kernelR F G) z := by
  obtain ⟨hf',hu⟩ := hf z hz
  obtain ⟨hg',hv⟩ := hg z hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have he := mul_ne_zero (shift_neR hu) (shift_neR hv)
  unfold kernelR
  fun_prop (disch := assumption)


set_option maxHeartbeats 800000 in
theorem poleNR {n : ℕ} (hn : 0 < n) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : 26 / 576 * (24 + 3/5*(u+v))^2 < Real.sqrt n)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖kernelR F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernelR
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shiftR (hf x hz).2) (shiftR (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke hz))
  have hh := transfer (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)))
    (kernel_diffR hf hg) (kernel_boundR hf hg) ht
  rw [Real.exp_half,Real.exp_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ))] at hh
  have hv' : ‖kernelR F G 1‖ = 1 / (‖F 1 + 24‖ * ‖G 1 + 24‖) := by
    simp [kernelR]
  have hp := mul_le_mul (shiftR (hf 1 (by norm_num)).2)
    (shiftR (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh

  have hsum : ‖F 1 + 24‖ + ‖G 1 + 24‖ ≤ 2 * (24 + 3/5*(u+v)) := by
    have ha := norm_add_le (F 1) 24
    have hb := norm_add_le (G 1) 24
    norm_num at ha hb
    linarith [harnack6 hf hu, harnack6 hg hv]
  have hprod : ‖F 1 + 24‖ * ‖G 1 + 24‖ ≤ (24 + 3/5*(u+v))^2 := by
    nlinarith [sq_nonneg (‖F 1 + 24‖ - ‖G 1 + 24‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith


end F559Class.Bounds
end

/- Adapted from Anon16Fermat5p43.RBound and RPId. -/

/- Pair inverse Hecke characters, retaining the real part of each Euler coefficient.
   Adapted from Anon16Fermat5p29.Part2Characters and Part2Detect. -/
noncomputable section
namespace F559Real
open NumberField Ideal IsDedekindDomain InfinitePlace
open Fermat529.HalfPlane Fermat543.Bounds F559Class.Analytic
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

open RealDisc F559Class.Bounds
local instance : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (PlaceField.real_embed _)

theorem logBound : Real.log |(discr K : ℝ)| ≤ 115 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 59^28 := by
    have h' : |discr K| ≤ 59^28 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discr_bound
    exact_mod_cast h'
  rw [show (115:ℝ) = (↑(115:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 115)
  norm_num

theorem arch29 : commonArch K (11/10) ≤ 23 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -1.23 := by
    rw [archTerm,ite_eq_left (IsTotallyReal.isReal w)]
    have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.35 :=
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
    linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
      log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_const,Finset.card_univ,card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,← IsTotallyReal.finrank,degree,nsmul_eq_mul] at hs
  unfold commonArch
  norm_num at hs
  linarith [logBound]

abbrev Small : Prop := ∀ {I : (Ideal R)⁰}, (I:Ideal R).IsPrime →
  Ideal.absNorm (I:Ideal R) ≤ 23000 → (I:Ideal R).IsPrincipal

variable {χ : ClassGroup R →* ℂˣ}

lemma weight_le (i : Powers K) : |weight χ i| ≤ 1 := by
  have hh := norm_value (Nat.card_pos (α:=ClassGroup R)) χ
    (fun c => by rw [pow_card_eq_one',map_one]) (ClassGroup.mk0 (powerIdeal i))
  exact (Complex.abs_re_le_norm _).trans hh.le

lemma initR {u v : ℝ}
    (hu : HasSum (fun i : Powers K => term i (11/10)) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i (11/10)) v) : 0 ≤ u + v := by
  apply (hu.add hv).nonneg
  intro i
  have h := (abs_le.mp (weight_le (χ:=χ) i)).1
  nlinarith [mul_le_mul_of_nonneg_right h (term_nonneg i (11/10))]

lemma diffR {F G : ℂ → ℂ} {x a u v : ℝ}
    (he : F x = ↑(a + 1 / (x-1) - u)) (he' : G x = ↑(a - v))
    (hu : HasSum (fun i : Powers K => term i x) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i x) v) :
    HasSum (fun i : Powers K => (1 - weight χ i) * term i x)
      ‖F x - G x - 1 / ((x:ℂ)-1)‖ := by
  have ht : HasSum (fun i : Powers K => (1 - weight χ i) * term i x) (u - v) := by
    simp only [sub_mul,one_mul]
    exact hu.sub hv
  have hp : 0 ≤ u - v := by
    apply ht.nonneg
    intro i
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (weight_le i)).2) (term_nonneg _ _)
  rw [he,he',show ((↑(a + 1 / (x-1) - u) : ℂ) - ↑(a - v) - 1 / ((x:ℂ)-1)) =
    -↑(u-v) by push_cast; ring,norm_neg,Complex.norm_of_nonneg hp]
  exact ht

lemma termR (hs : Small) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log 23000 * x) * ((1 - weight χ i) * term i x) ≤
    Real.exp (Real.log 23000 * 2) * ((1 - weight χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal R) ≤ 23000
  · let J : (Ideal R)⁰ := ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
    have hp : 0 < absNorm (J:Ideal R) := absNorm_pos_of_nonZeroDivisors J
    change absNorm ((J : Ideal R)^(i.2+1)) ≤ 23000 at h
    rw [map_pow] at h
    have hl := (Nat.le_self_pow (by omega : i.2+1 ≠ 0) (absNorm (J:Ideal R))).trans h
    have he : ClassGroup.mk0 J = 1 := (ClassGroup.mk0_eq_one_iff J.2).mpr (hs i.1.isPrime hl)
    have hh : weight χ i = 1 := by
      unfold weight twist
      change (χ (ClassGroup.mk0 (J^(i.2+1))) : ℂ).re = 1
      rw [map_pow,he,one_pow,map_one,Units.val_one,Complex.one_re]
    simp [hh]
  have hl : Real.log 23000 ≤ logNorm i := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - weight χ i := sub_nonneg.mpr (abs_le.mp (weight_le i)).2
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log 23000 * y) * ((1 - weight χ i) * term i y) =
      ((1 - weight χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log 23000 - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log 23000), sub_eq_add_neg (Real.log 23000 * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

set_option maxHeartbeats 1200000 in
theorem pid_of_small (small : Small) : IsPrincipalIdealRing R := by
  let := Fintype.ofFinite (ClassGroup R)
  apply card_classGroup_eq_one_iff.mp
  refine Fintype.card_eq_one_iff.mpr ⟨1,fun g => ?_⟩
  by_contra hne
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ClassGroup R) ℂ hne
  have hχ₀ : χ ≠ 1 := by rintro rfl; exact hχ rfl
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := F559Class.Analytic.compare (Nat.card_pos (α:=ClassGroup R)) χ hχ₀
    (fun c => by rw [pow_card_eq_one',map_one])
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => weight χ i * term i x) v := by
    obtain ⟨v,hv,hv'⟩ := he' x hx
    refine ⟨_,v,?_,hv,(summable_term hx).hasSum,hv'⟩
    simpa [sign] using he x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleNR (n:=23000) (by decide) hf hg hu hv
  · have hp := (hf (11/10) (by norm_num)).2
    have hp' := (hg (11/10) (by norm_num)).2
    rw [hu,Complex.ofReal_re] at hp
    rw [hv,Complex.ofReal_re] at hp'
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 26/576)) (show 26/576*(24+3/5*56)^2 < Real.sqrt (23000:ℕ) by
        rw [Real.lt_sqrt (by norm_num)]; norm_num)
    · linarith
    · linarith [arch29,initR hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log 23000 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  norm_num only [Nat.cast_ofNat]
  exact hasSum_le (fun i => termR small i hx)
    ((diffR huₓ hvₓ huₓ' hvₓ').mul_left _) ((diffR hu₂ hv₂ hu₂' hv₂').mul_left _)
theorem pid : IsPrincipalIdealRing R := pid_of_small (fun h hb => small_ideal h hb)

theorem class59 : ¬59 ∣ NumberField.classNumber K := by
  rw [NumberField.classNumber_eq_one_iff.mpr pid]
  decide

end F559Real
end

noncomputable section
namespace F559Real.Extract
open NumberField

/-- Every prime over five has residue degree 29, so the ideal generated by five
    is already maximal. -/
theorem five_prime : Prime (5:R) := by
  have hn : Ideal.absNorm (Ideal.span {(5:R)}) = 5^29 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Ideal.absNorm_span_natCast (S:=R) 5
  obtain ⟨P,hP,hsub⟩ := Ideal.exists_le_maximal (Ideal.span {(5:R)})
    (by rw [Ne,←Ideal.absNorm_eq_one_iff,hn]; decide)
  have hd := Ideal.absNorm_dvd_absNorm_of_le hsub
  rw [hn] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (he.trans (pow_zero _)))
  let _ := Ideal.Quotient.field P
  have hcard := (Ideal.absNorm_eq_natCard P).symm.trans he
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ := Fintype.ofFinite (R ⧸ P)
  have h0 : Ideal.Quotient.mk P lam ≠ 0 := by
    intro h
    have hdiv := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem P).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
    rw [lam_norm,he] at hdiv
    exact (by decide : ¬5 ∣ (59:ℕ)) ((dvd_pow_self _ hk0).trans hdiv)
  have hr := PlaceField.residue (Ideal.Quotient.mk P) h0
  rw [← Nat.card_eq_fintype_card,hcard] at hr
  have tab : ∀ i : Fin 30, i.val ≠ 0 →
      (5^i.val % 59 = 1 ∨ 5^i.val % 59 = 58) → i.val = 29 := by decide +kernel
  have hk' : k = 29 := tab ⟨k,by omega⟩ hk0 hr
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hsub
  rw [hA,map_mul,he,hk'] at hn
  have htop : A = ⊤ := Ideal.absNorm_eq_one_iff.mp
    (mul_left_cancel₀ (by decide : (5:ℕ)^29 ≠ 0) (hn.trans (mul_one _).symm))
  apply (Ideal.span_singleton_prime (by norm_num : (5:R) ≠ 0)).mp
  rw [hA,htop,Ideal.mul_top]
  exact hP.isPrime

/-- Put the part of the support lying over primes dividing q on its side
    of the coprime decomposition. -/
theorem split_support {q m t : R} (hm : Supported m) (hl : lam ∣ q)
    (ht : IsCoprime q t) :
    ∃ u v : R, m = u*v ∧ Supported u ∧ IsCoprime (q*u) (v*t) := by
  let := pid
  by_cases h : (5:R) ∣ q
  · refine ⟨m,1,by rw [mul_one],hm,?_⟩
    rw [one_mul]
    obtain ⟨n,hn⟩ := hm
    exact ht.mul_left (((ht.of_isCoprime_of_dvd_left h).mul_left
      (ht.of_isCoprime_of_dvd_left hl)).pow_left.of_isCoprime_of_dvd_left hn)
  obtain ⟨n,hn⟩ := hm
  rw [mul_pow] at hn
  obtain ⟨v,u,hv,hu,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hn
  have hqv : IsCoprime q v :=
    (five_prime.coprime_iff_not_dvd.mpr h).symm.pow_right.of_isCoprime_of_dvd_right hv
  have hqt := hqv.mul_right ht
  refine ⟨u,v,huv.trans (mul_comm _ _),⟨n,hu.trans
    (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩,?_⟩
  exact hqt.mul_left ((hqt.of_isCoprime_of_dvd_left hl).pow_left.of_isCoprime_of_dvd_left hu)

end F559Real.Extract
end

/- Adapted from quietsmile's Anon16Fermat5p37.Part5Extract and kkkkkkyle's Anon16Fermat5p13 BRam, BPair, BStep (01d27d29b).
We separate the possible exceptional index above 5 before extracting powers. -/
noncomputable section
namespace F559Real
open NumberField
open scoped NumberField
namespace Extract
local instance : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance : Fact (Nat.Prime 709) := ⟨by decide +kernel⟩
theorem lam_dvd_iff (n : ℤ) : lam ∣ (n:R) ↔ (59:ℤ) ∣ n := by
  have h := lam_norm
  rw [Ideal.absNorm_span_singleton] at h
  have hp : Prime (Algebra.norm ℤ lam) := Int.prime_iff_natAbs_prime.mpr (h ▸ by decide)
  rw [← Ideal.norm_dvd_iff hp, ← Int.natAbs_dvd, h]
  norm_num

theorem lam_residue (x:R) : ∃ n:ℤ, lam ∣ x-n := by
  let I := Ideal.span {lam}
  have h : Nat.card (R ⧸ I) = 59 := (Ideal.absNorm_eq_natCard I).symm.trans lam_norm
  let : Finite (R ⧸ I) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  let := Fintype.ofFinite (R ⧸ I)
  let e := ZMod.ringEquivOfPrime (R ⧸ I) (by decide : Nat.Prime 59)
    (by rw [← Nat.card_eq_fintype_card,h])
  obtain ⟨y,hy⟩ := e.surjective (Ideal.Quotient.mk I x)
  obtain ⟨m,rfl⟩ := ZMod.natCast_zmod_surjective y
  refine ⟨m,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)⟩
  rw [map_natCast] at hy
  rw [map_sub, Int.cast_natCast, map_natCast, ←hy,sub_self]

theorem rational_pow (x : R) : ∃ n : ℤ, lam^29 ∣ x^59-n := by
  obtain ⟨n,hn⟩ := lam_residue x
  refine ⟨n^59,lam_ramified.dvd.trans ?_⟩
  have h : (59:R) ∣ (x-n)^59 :=
    lam_ramified.symm.dvd.trans ((pow_dvd_pow lam (by decide : 29 ≤ 59)).trans
      (pow_dvd_pow_of_dvd hn _))
  let I : Ideal R := Ideal.span {59}
  let : CharP (R ⧸ I) 59 := by
    have hnu : (↑(59:ℕ):R) ∈ nonunits R := by
      rw [Nat.cast_ofNat]
      exact fun hu => lam_prime.not_isUnit (isUnit_of_dvd_unit
        ((dvd_pow_self lam (by decide : 29 ≠ 0)).trans lam_ramified.dvd) hu)
    simpa only [Nat.cast_ofNat] using CharP.quotient R 59 hnu
  have he : Ideal.Quotient.mk I ((x-n)^59) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [map_pow,map_sub,sub_pow_char] at he
  rw [Int.cast_pow,map_sub,map_pow,map_pow,he]

theorem ratio {x y u : R} (hu : IsUnit u) (hx : ¬lam ∣ x^59)
    (he : (59:R) ∣ x^59*u-y^59) : Primary u := by
  obtain ⟨m,hm⟩ := rational_pow x
  obtain ⟨n,hn⟩ := rational_pow y
  have hcm : IsCoprime (59:ℤ) m := by
    apply p59.coprime_iff_not_dvd.mpr
    intro h
    exact hx ((dvd_sub_left ((lam_dvd_iff m).mpr h)).mp
      ((dvd_pow_self lam (by decide : 29 ≠ 0)).trans hm))
  obtain ⟨a,b,hb⟩ := hcm
  have hbi : (a:R)*59+(b:R)*m=1 := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := lam_ramified.symm.dvd.trans hm
  obtain ⟨s,hs⟩ := lam_ramified.symm.dvd.trans hn
  obtain ⟨t,ht⟩ := he
  refine ⟨hu,b*n, a*u+b*(t-r*u+s), ?_⟩
  rw [Int.cast_mul]
  linear_combination -u*hbi + b*(ht-u*hr+hs)

theorem extract (hc : ¬59 ∣ NumberField.classNumber K)
    {x y z : R} (hxy : IsCoprime x y) (he : Associated (z^59) (x*y)) :
    ∃ w : R, Associated (w^59) x := by
  have eq : Ideal.span {x} * Ideal.span {y} = Ideal.span {z} ^ 59 := by
    rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr he.symm
  obtain ⟨I,hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime
    ((Ideal.isCoprime_span_singleton_iff x y).mpr hxy) eq
  have hIp : (I^59).IsPrincipal := by rw [←hI]; infer_instance
  have hp := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime
    ((by decide : Nat.Prime 59).coprime_iff_not_dvd.mpr hc) hIp
  obtain ⟨w,hw⟩ := (Submodule.isPrincipal_iff I).mp hp
  refine ⟨w,Ideal.span_singleton_eq_span_singleton.mp ?_⟩
  rw [hI,hw,Ideal.span_singleton_pow]

open Cyclo
def c (i : Fin 29) : R := ↑((unitA i).unit⁻¹)
theorem c_mul (i : Fin 29) : c i * A i = 1 := (unitA i).unit.inv_mul

theorem diff_c (i j : Fin 29) (h : i ≠ j) : IsUnit (c i - c j) := by
  have e : (c i-c j)*(A i*A j) = A j-A i := by
    linear_combination A j * c_mul i - A i * c_mul j
  exact isUnit_of_dvd_unit ⟨_,e.symm⟩ (diff_unit j i h.symm)

theorem cf_prod (b d : R) : H b (lam*d) = 59 * ∏ i, (b+c i*d) := by
  rw [H_prod,← prod_A,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  linear_combination -lam*d*c_mul i

theorem row {q b a d : R} (he : lam*d=a*q^2) (ρ : R →+* ZMod 709)
    (s : ℕ) (hs : s=1 ∨ s=2) (hr : ρ lam = T (20^s)) (i : Fin 29) :
    ρ (b+c i*d) = ρ b + ρ (a*q^2)*v s i := by
  have hm : ρ (lam*A i) * v s i = 1 := by
    rw [map_mul,A,u,map_U,hr,TU (by rcases hs with rfl|rfl <;> decide),←pow_mul]
    unfold T v
    apply mul_inv_cancel₀
    exact (show ∀ j : Fin 29, 2-(20:ZMod 709)^(s*(j.val+1))-
      ((20:ZMod 709)^(s*(j.val+1)))⁻¹ ≠ 0 by
      rcases hs with rfl|rfl <;> decide +kernel) i
  rw [map_add,←he]
  congr 1
  calc
    ρ (c i*d) = ρ (c i*d) * (ρ (lam*A i)*v s i) := by rw [hm,mul_one]
    _ = _ := by
      rw [←mul_assoc,←map_mul,show c i*d*(lam*A i)=lam*d by linear_combination lam*d*c_mul i]

theorem cp {b d : R} (h : IsCoprime b d) {i j : Fin 29} (hij : i ≠ j) :
    IsCoprime (b+c i*d) (b+c j*d) := by
  have hcp : IsCoprime (b+c i*d) ((c i-c j)*d) :=
    (isCoprime_mul_unit_left_right (diff_c i j hij) _ _).mpr (h.add_mul_right_left _)
  rw [show b+c j*d=(b+c i*d)-(c i-c j)*d by ring]
  simpa [sub_eq_add_neg] using hcp.neg_right.mul_add_left_right 1

theorem all_extract (hc : ¬59 ∣ NumberField.classNumber K)
    {q b d : R} (hl : lam ∣ q)
    (hb : IsCoprime q b) (hd : q ∣ d) (hbd : IsCoprime b d)
    (hp : Almost (q*H b (lam*d))) :
    Almost q ∧ ∃ bad : Fin 29, ∀ i, ∃ x : R, ∃ e : Rˣ, i ≠ bad → b+c i*d=x^59*↑e := by
  let F := fun i => b+c i*d
  obtain ⟨m,z,hm,hz⟩ := hp
  have hs : Supported (59*m) :=
    Supported.mul (m:=59)
      ⟨29,lam_ramified.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd_mul_left lam 5) _)⟩ hm
  have hq : IsCoprime q (∏ i, F i) := by
    apply IsCoprime.prod_right
    intro i _
    obtain ⟨t,ht⟩ := hd
    unfold F
    rw [ht,←mul_assoc,mul_comm (c i) q,mul_assoc]
    exact hb.add_mul_left_right _
  rw [cf_prod,show q*(59*∏ i, F i)*m=q*(59*m)*(∏ i,F i) by ring] at hz
  constructor
  · obtain ⟨u,v,he,hu,hcop⟩ := split_support hs hl hq
    rw [he,show q*(u*v)*(∏ i,F i)=q*u*(v*∏ i,F i) by ring] at hz
    obtain ⟨w,hw⟩ := extract hc hcop hz
    exact ⟨u,w,hu,hw⟩
  have hbad : ∃ bad, ∀ i, i ≠ bad → ¬(5:R) ∣ F i := by
    by_cases h : ∃ i, (5:R) ∣ F i
    · obtain ⟨bad,hb'⟩ := h
      exact ⟨bad,fun i hi h5 =>
        five_prime.not_isUnit ((cp hbd hi).isUnit_of_dvd' h5 hb')⟩
    exact ⟨0,fun i _ e => h ⟨i,e⟩⟩
  obtain ⟨bad,hbad⟩ := hbad
  refine ⟨bad,fun i => ?_⟩
  by_cases hi : i = bad
  · exact ⟨0,1,fun h => (h hi).elim⟩
  have hqi : IsCoprime (F i) q :=
    hq.symm.of_isCoprime_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hsi : IsCoprime (F i) (59*m) := by
    let := pid
    obtain ⟨n,hn⟩ := hs
    exact (((five_prime.coprime_iff_not_dvd.mpr (hbad i hi)).symm.mul_right
      (hqi.of_isCoprime_of_dvd_right hl)).pow_right).of_isCoprime_of_dvd_right hn
  have hcp : IsCoprime (F i) (∏ j ∈ Finset.univ.erase i, F j) :=
    IsCoprime.prod_right (fun _ hj => cp hbd (Finset.mem_erase.mp hj).1.symm)
  rw [← Finset.mul_prod_erase _ F (Finset.mem_univ i),mul_left_comm] at hz
  obtain ⟨x,e,he⟩ := extract hc ((hqi.mul_right hsi).mul_right hcp) hz
  exact ⟨x,e,fun _ => he.symm⟩

theorem primary_ratio {b d : R} (hd : (59:R) ∣ d) (hbd : IsCoprime b d)
    {X : Fin 29 → R} {E : Fin 29 → Rˣ}
    {bad : Fin 29} (he : ∀ i, i ≠ bad → b+c i*d=X i^59*↑(E i))
    (i j : Fin 29) (hi : i ≠ bad) (hj : j ≠ bad) :
    Primary (↑(E i / E j) : R) := by
  apply ratio (x:=X i) (y:=X j) (E i/E j).isUnit
  · intro hh
    apply lam_prime.not_isUnit
    have hld := (dvd_pow_self lam (by decide : 29 ≠ 0)).trans (lam_ramified.dvd.trans hd)
    exact (hbd.add_mul_right_left (c i)).isUnit_of_dvd'
      (by rw [he i hi];exact dvd_mul_of_dvd_left hh _) hld
  · have eq : X i^59*↑(E i/E j)-X j^59 =
        d*((c i-c j)*(↑(E j)⁻¹:R)) := by
      rw [div_eq_mul_inv,Units.val_mul,←mul_assoc,←he i hi]
      have h : (b+c j*d)*(↑(E j)⁻¹:R)=X j^59 := by rw [he j hj,mul_assoc,(E j).mul_inv,mul_one]
      linear_combination h
    rw [eq]
    exact dvd_mul_of_dvd_left hd _

end Extract

open Extract in
theorem factorize (hc : ¬59 ∣ NumberField.classNumber K)
    {P : Places} {q b a : R} (h : Datum P q b a) : Nonempty (Factors P q b a) := by
  obtain ⟨t,ht⟩ := h.ram
  let d := a*lam^59*t^2
  have he : lam*d=a*q^2 := by unfold d; rw [ht];ring
  have hd : q ∣ d := ⟨a*lam^29*t,by unfold d; rw [ht];ring⟩
  have hld : lam ∣ q := (dvd_pow_self lam (by decide : 30 ≠ 0)).trans h.ram
  have hd59 : (59:R) ∣ d := lam_ramified.symm.dvd.trans
    (((pow_dvd_pow lam (by decide : 29 ≤ 30)).trans h.ram).trans hd)
  have ha : a ∣ q := h.five
  have htb : IsCoprime b t := h.cp.symm.of_isCoprime_of_dvd_right
    (show t ∣ q by rw [ht]; exact dvd_mul_left _ _)
  have hdb : IsCoprime b d :=
    ((h.cp.symm.of_isCoprime_of_dvd_right ha).mul_right
      (h.cp.symm.of_isCoprime_of_dvd_right hld).pow_right).mul_right htb.pow_right
  obtain ⟨hq,bad,hx⟩ := all_extract hc hld h.cp hd hdb (by rw [he]; exact h.prod)
  choose X E hE using hx
  refine ⟨d,he,hq,fun i => b+c i*d,bad,X,E,hE,primary_ratio hd59 hdb hE,?_,
    fun _ _ hij => cp hdb hij,row he P.r 1 (.inl rfl) (by simpa [Cyclo.T] using P.rL),
    row he P.s 2 (.inr rfl) P.sL,?_⟩
  · intro i j hij
    exact ⟨(diff_c i j hij).unit,by
      rw [IsUnit.unit_spec]; ring⟩
  · rw [←he,cf_prod]

end F559Real
end
