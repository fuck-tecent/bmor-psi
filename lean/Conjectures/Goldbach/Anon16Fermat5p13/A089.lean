import Conjectures.Goldbach.Anon16Fermat5p13.QProduct

/- Adapted from Conjectures.Goldbach.Anon16Fermat5p11.Part089.
   At degree thirteen we keep one more block of the local expansion when r = 7. -/

namespace Fermat513.C13

open NumberField Fermat513.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem global_bad (hd : Module.finrank ℚ K = 13) (hb : b^13=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      SupportedClass b c ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 6 ∨ r=7 ∨ r=8 ∨ r=10) ∧
      (r=7 → Word b c) ∧ ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  obtain ⟨u,x,c,hc,hz⟩ := hc
  rcases split_unit hd hb u with ⟨v,rfl⟩ | ⟨v,hv⟩ | ⟨r,hr,hr4,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases support_gap hp hb hc with rfl|⟨hu,r,hr,hg,hword⟩
    · exfalso
      apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    exact ⟨c,r,hg,hu,by omega,fun h => (hword h).1,_,hw⟩
  · obtain ⟨he,he'⟩ := eta_unit hp hb
    have he0 : ¬ b ∣ eta b := fun h => hp.not_isUnit (isUnit_of_dvd_unit h he)
    have hw : z = ((eta b*c : 𝓞 K):K)*((v.val:K)*x)^2 := by
      rw [hz,hv]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_pow,map_mul]
      ring
    rcases support_gap hp hb hc with rfl|⟨hu,r,hr,hg,hword⟩
    · rw [mul_one] at hw
      exact ⟨eta b,8,he',he0,by decide,by omega,_,hw⟩
    have hn' : ¬ b ∣ eta b*c := fun h => (hp.dvd_or_dvd h).elim he0 hu
    by_cases h : r < 8
    · have hg' : Gap b r (eta b*c) := by
        rw [mul_comm]
        exact hg.mul_of_lt he' hp he0 h
      exact ⟨eta b*c,r,hg',hn',by omega,fun heq => (hword heq).2,_,hw⟩
    exact ⟨eta b*c,8,he'.mul_of_lt hg hp hu (by omega),hn',by decide,by omega,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases support_gap hp hb hc with rfl|⟨ht,s,hs,hG,_⟩
    · exact ⟨u.val,r,hg,hu,Or.inl hr,by omega,x,
        by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    have hn' : ¬ b ∣ u.val*c := fun h => (hp.dvd_or_dvd h).elim hu ht
    have hw : z = ((u.val*c : 𝓞 K):K)*x^2 := by
      rw [hz]
      simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]
    by_cases h : r < s
    · exact ⟨u.val*c,r,hg.mul_of_lt hG hp ht h,hn',Or.inl hr,by omega,x,hw⟩
    have hG' : Gap b s (u.val*c) := by
      rw [mul_comm]
      exact hG.mul_of_lt hg hp hu (by omega)
    exact ⟨u.val*c,s,hG',hn',Or.inl (by omega),by omega,x,hw⟩

end Fermat513.C13
