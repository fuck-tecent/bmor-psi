import Conjectures.Goldbach.Ogp05Divisor.DvPBasic

open Finset GaussDisk GaussianChen
open scoped Classical
noncomputable section
namespace Dv05

theorem tau_gTau {z : G} (hz : z ≠ 0) : tau z = 4 * gTau z := by
  let f (a : G × G) := a.1 * a.2
  have hs : {a : G | a ∣ z} = ↑((gUnits ×ˢ gDivisors z).image f) := by
    ext a
    rw [Set.mem_ofPred,mem_coe,mem_image]
    constructor
    · intro hd
      have ha := ne_zero_of_dvd_ne_zero hz hd
      obtain ⟨u,hu⟩ := primary_associated a
      exact ⟨(u, primary a),mem_product.mpr ⟨(mem_gUnits_iff _).mpr u.isUnit,
        mem_gDivisors.mpr ⟨hz,isPrimary_primary ha,(primary_associated _).dvd.trans hd⟩⟩,
        (mul_comm (u:G) (primary a)).trans hu⟩
    · rintro ⟨⟨u,d⟩,hm,rfl⟩
      obtain ⟨hu,hd⟩ := mem_product.mp hm
      exact (associated_unit_mul_left d u ((mem_gUnits_iff u).mp hu)).dvd.trans
        (mem_gDivisors.mp hd).2.2
  have hi : Set.InjOn f (↑(gUnits ×ˢ gDivisors z) : Set (G × G)) := by
    rintro ⟨u,d⟩ hu ⟨v,e⟩ hv he
    simp only [mem_coe,mem_product,mem_gUnits_iff,mem_gDivisors] at hu hv
    obtain ⟨h₁,h₂⟩ := unit_mul_primary_inj hu.1 hv.1 hu.2.2.1 hv.2.2.1 he
    exact Prod.ext h₁ h₂
  rw [tau,hs,Set.ncard_coe_finset,card_image_of_injOn hi,card_product,card_gUnits,gTau]

theorem tau_eq {z : G} (hz : z ≠ 0) : tau z = 4 * 2^(B2 z) * oddPart z := by
  rw [tau_gTau hz,gTau_eq_prod_gPrimeFactors hz,B2,oddPart,
    mul_assoc,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact congrArg (4 * ·) (prod_congr rfl (fun p _ => (b_mul_o _).symm))

theorem oddPart_pos (z : G) : 0 < oddPart z := prod_pos (fun _ _ => o_pos _)

theorem oddPart_odd (z : G) : ¬ 2 ∣ oddPart z := by
  unfold oddPart
  induction gPrimeFactors z using Finset.induction_on with
  | empty => rw [prod_empty]; decide
  | @insert p S hp ih =>
    rw [prod_insert hp]
    exact fun h => (Nat.prime_two.dvd_mul.mp h).elim (o_odd _) ih

theorem p_extract (z : G) :
    (2^(B2 z) * oddPart z).factorization 2 = B2 z := by
  rw [Nat.factorization_mul (by positivity) (oddPart_pos z).ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (oddPart_odd z)]
  simp

theorem tau_iff {z w : G} (hz : z ≠ 0) (hw : w ≠ 0) :
    tau z = tau w ↔ B2 z = B2 w ∧ oddPart z = oddPart w := by
  rw [tau_eq hz,tau_eq hw,mul_assoc,mul_assoc,mul_right_inj' (by decide : (4:ℕ) ≠ 0)]
  constructor
  · intro he
    have hb := congrArg (fun n : ℕ => n.factorization 2) he
    change (_:ℕ).factorization 2 = (_:ℕ).factorization 2 at hb
    rw [p_extract z,p_extract w] at hb
    rw [hb] at he
    exact ⟨hb,mul_left_cancel₀ (by positivity : 2^B2 w ≠ 0) he⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

theorem p_trunc (k : ℕ) {p z w : G} (hp : Prime p) (h : p^k ∣ z-w) :
    (if p^k ∣ z then k else gVal z p) = (if p^k ∣ w then k else gVal w p) := by
  have iff_dvd (j : ℕ) (hj : j ≤ k) : p^j ∣ z ↔ p^j ∣ w := by
    have hd := (pow_dvd_pow p hj).trans h
    exact ⟨fun h' => by simpa using dvd_sub h' hd,fun h' => by simpa using dvd_add hd h'⟩
  by_cases hz : p^k ∣ z
  · rw [ite_eq_left hz,ite_eq_left ((iff_dvd k le_rfl).mp hz)]
  have hw := mt (iff_dvd k le_rfl).mpr hz
  have hz' : z ≠ 0 := fun he => hz (by rw [he]; exact dvd_zero _)
  have hw' : w ≠ 0 := fun he => hw (by rw [he]; exact dvd_zero _)
  rw [ite_eq_right hz,ite_eq_right hw]
  rw [pow_dvd_iff_le_gVal hz' hp,not_le] at hz
  rw [pow_dvd_iff_le_gVal hw' hp,not_le] at hw
  exact le_antisymm
    ((pow_dvd_iff_le_gVal hw' hp _).mp ((iff_dvd _ hz.le).mp (pow_gVal_dvd hz' hp)))
    ((pow_dvd_iff_le_gVal hz' hp _).mp ((iff_dvd _ hw.le).mpr (pow_gVal_dvd hw' hp)))

theorem approxOdd_period (k : ℕ) {z w : G} (h : modulus k ∣ z - w) :
    approxOdd k z = approxOdd k w := by
  refine prod_congr rfl fun p hp => ?_
  have hd : p^k ∣ modulus k := dvd_prod_of_mem (fun x => x^k) hp
  exact congrArg o (p_trunc k (mem_gPrimaryPrimes.mp hp).1.2 (hd.trans h))

theorem mask_period (k : ℕ) {z w : G} (h : modulus k ∣ z - w) :
    mask k z = mask k w := by
  have h' : modulus k ∣ (z+1) - (w+1) := by simpa using h
  rw [mask,mask,approxOdd_period k h,approxOdd_period k h']

end Dv05
