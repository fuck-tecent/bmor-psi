import Conjectures.Goldbach.Anon16Fermat5p11.Part084

namespace Fermat511.C11
open NumberField Fermat511.UnitCert
variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

omit [NumberField K] in
private theorem support_gap (hp : Prime b) (hb : b^11=2)
    {c : 𝓞 K} (hc : c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) :
    ¬b ∣ c ∧ ∃ r, (r=7 ∨ r=8) ∧ Gap b r c := by
  have hu : ¬b ∣ (5 : 𝓞 K) := by
    intro hd
    have htwo : b ∣ (2:𝓞 K) := hb ▸ dvd_pow_self _ (by decide : 11 ≠ 0)
    apply hp.not_isUnit
    apply isUnit_of_dvd_one
    rw [show (1 : 𝓞 K) = 5-2*2 by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left htwo _)
  have tail (r : 𝓞 K) : ¬ b ∣ 1+b*r := by
    intro ht
    have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b r)
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  have d : ¬b ∣ delta b := by
    rw [delta,sq]
    exact fun hd => (hp.dvd_or_dvd hd).elim hu (tail b)
  have e : ¬b ∣ epsilon b := by
    rw [epsilon,show piFive b=1+b*(4-b-2*b^2+b^3+2*b^5+2*b^6-b^7) by unfold piFive;ring]
    exact fun hd => (hp.dvd_or_dvd hd).elim hu (tail _)
  rcases hc with rfl|rfl|rfl
  · exact ⟨d,8,Or.inr rfl,gap_delta hp hb⟩
  · exact ⟨e,7,Or.inl rfl,gap_epsilon hp hb⟩
  · exact ⟨fun hd => (hp.dvd_or_dvd hd).elim d e,7,Or.inl rfl,gap_product hp hb⟩

theorem global_bad (hd : Module.finrank ℚ K = 11) (hb : b^11=2) {z : K}
    (hn : ¬ IsSquare z)
    (hc : ∃ (u : (𝓞 K)ˣ) (x : K) (c : 𝓞 K),
      (c=1 ∨ c=delta b ∨ c=epsilon b ∨ c=delta b*epsilon b) ∧ z=(u.val:K)*(c:K)*x^2) :
    ∃ (c : 𝓞 K) (r : ℕ), Gap b r c ∧ ¬ b ∣ c ∧ (r ≤ 5 ∨ r=7 ∨ r=8) ∧
      ∃ x : K, z=(c:K)*x^2 := by
  have hp := prime_root hd hb
  obtain ⟨u,x,c,hc,hz⟩ := hc
  rcases unit_square_or_gap hd hb u with ⟨v,rfl⟩ | ⟨r,hr,hg⟩
  · have hw : z = (c:K)*((v.val:K)*x)^2 := by
      rw [hz,Units.val_pow_eq_pow_val]; simp only [RingOfIntegers.coe_eq_algebraMap,map_pow];ring
    rcases hc with rfl|hc
    · exfalso;apply hn
      exact ⟨(v.val:K)*x,by rw [hw];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,one_mul,sq]⟩
    obtain ⟨hu,r,hr,hg⟩ := support_gap hp hb hc
    exact ⟨c,r,hg,hu,Or.inr hr,_,hw⟩
  · have hu := unit_not_dvd hp u
    rcases hc with rfl|hc
    · exact ⟨u.val,r,hg,hu,Or.inl hr,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_one,mul_one]⟩
    obtain ⟨ht,s,hs,hG⟩ := support_gap hp hb hc
    exact ⟨u.val*c,r,hg.mul_of_lt hG hp ht (by omega),
      fun h => (hp.dvd_or_dvd h).elim hu ht,Or.inl hr,x,by rw [hz];simp only [RingOfIntegers.coe_eq_algebraMap,map_mul]⟩

end Fermat511.C11
