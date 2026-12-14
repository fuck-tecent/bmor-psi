import Conjectures.Goldbach.Anon16Fermat5p11.Part024
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Fermat511.C11
open Polynomial
noncomputable section
variable {R D S K : Type*} [CommRing R] [CommRing D] [CommRing S]
  [Field K] [Algebra D K] [IsIntegrallyClosedIn D K]
variable {b : D} {n : ℕ} {t : K}
variable {ι : R →+* D} {φ : R →+* S} {A B E q : R[X]}

theorem class_to_local {z c : D}
    (hl : Function.Injective (algebraMap D K))
    (hu : ¬b ∣ z) (hc : IsUnit c)
    (hx : ∃ x : K, algebraMap D K z = algebraMap D K c*x^2) :
    ∃ x : D, z=c*x^2 ∧ ¬b ∣ x := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  have hi : IsIntegral D (x^2) := by
    apply IsIntegrallyClosedIn.isIntegral_iff.mpr
    refine ⟨z*d,?_⟩
    rw [map_mul,hx,mul_right_comm,← map_mul,hd,map_one,one_mul]
  obtain ⟨a,ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0<2) hi
  have he : z=c*a^2 := hl (by rw [map_mul,map_pow,ha,hx])
  refine ⟨a,he,fun h => hu ?_⟩
  rw [he,sq]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _

theorem Dyadic.power_profile [IsDomain D] (h : Dyadic ι φ b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    {p : ℕ} (hp : Odd p) (hq : q.natDegree ≤ n)
    (hfull : q.map φ ≠ 0 ∧ (q.map φ).natDegree=n)
    (hE : E.natDegree ≤ n*p)
    (hA : A=0 ∨ 2*A.natDegree+0 ≤ n*p) (hB : B=0 ∨ 2*B.natDegree+11 ≤ n*p)
    (hn : q^p=A^2-5^5*A*B-(X^11+5^10)*B^2+2*E)
    (hc : ∃ c : D, (c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧
        ∃ x : K, q.eval₂ ((algebraMap D K).comp ι) t = algebraMap D K c*x^2) :
    E.map φ ≠ 0 ∧ ((E.map φ).natDegree+2=n*p ∨ (E.map φ).natDegree+3=n*p) := by
  obtain ⟨c,hc,x,hx⟩ := hc
  obtain ⟨u,hw,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hw
  have hu' : ¬ b ∣ weighted ι b n q := by rwa [hw]
  have hy : ∃ y : K, algebraMap D K (weighted ι b n q) = algebraMap D K c*y^2 := by
    refine ⟨(algebraMap D K b)^n*x,?_⟩
    rw [weighted_eval _ _ _ ht hq,hx,mul_comm 2 n,pow_mul];ring
  have hbc : ¬ b ∣ c := by
    have hu5 : ¬b ∣ (5:D) := fun hd => h.odd (dvd_neg.mpr hd)
    have tail (r : D) : ¬ b ∣ 1+b*r := by
      intro ht'
      have hd : b ∣ 1 := by
        simpa only [add_sub_cancel_right] using dvd_sub ht' (dvd_mul_right b r)
      exact h.prime.not_isUnit (isUnit_of_dvd_one hd)
    have d : ¬b ∣ delta b := by
      rw [delta,sq]
      exact fun hd => (h.prime.dvd_or_dvd hd).elim hu5 (tail b)
    have e : ¬b ∣ epsilon b := by
      rw [epsilon,show piFive b=1+b*(4-b-2*b^2+b^3+2*b^5+2*b^6-b^7) by unfold piFive;ring]
      exact fun hd => (h.prime.dvd_or_dvd hd).elim hu5 (tail _)
    rcases hc with rfl|rfl|rfl
    · exact d
    · exact e
    · exact fun hd => (h.prime.dvd_or_dvd hd).elim d e
  obtain ⟨a,ha,hba⟩ := class_to_local hl hu' (hu c hbc) hy
  have hqp : (q^p).natDegree ≤ n*p := by
    exact natDegree_pow_le.trans (by rw [mul_comm];exact Nat.mul_le_mul_right _ hq)
  apply h.norm_profile hl ht hqp hE hA hB hn
  have hpow : weighted ι b (n*p) (q^p) = (weighted ι b n q)^p := by
    apply hl
    rw [map_pow,weighted_eval _ _ _ ht hqp,weighted_eval _ _ _ ht hq,eval₂_pow,
      mul_pow,← pow_mul,mul_assoc]
  obtain ⟨k,rfl⟩ := hp
  rw [hpow,show (weighted ι b n q)^(2*k+1)=c*((weighted ι b n q)^k*a)^2 by
    rw [pow_succ,mul_comm 2 k,pow_mul,ha];ring]
  have hnz : ¬ b ∣ (weighted ι b n q)^k*a := fun hs =>
    (h.prime.dvd_or_dvd hs).elim (fun hd => hu' (h.prime.dvd_of_dvd_pow hd)) hba
  rcases hc with rfl|rfl|rfl
  · exact Or.inr ((gap_delta h.prime h.two).mul_square h.prime hnz)
  · exact Or.inl ((gap_epsilon h.prime h.two).mul_square h.prime hnz)
  · exact Or.inl ((gap_product h.prime h.two).mul_square h.prime hnz)

end
end Fermat511.C11
