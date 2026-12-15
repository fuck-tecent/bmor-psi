import Conjectures.Goldbach.Anon16Fermat5p53.DyadicRows01

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
namespace Fermat553.UnitCert
open Fermat553.C53
variable {R : Type*} [CommRing R] {b : R}

theorem delta_gap (hb : Prime b) (he : b^53=2) : Gap b 40 (delta b) := by
  refine ⟨1+b+b^27+b^40,1+b*(b^24+b^26-b^25-b^51-b^11-b^12-b^38-b^52),?_,tail_not_dvd hb _⟩
  unfold delta
  linear_combination (b^81+b^80+b^67-b^55+b^54-b^53+b^41+b^40+b^28+b^27-2*b^2+b-2)*he


def mask {A : Type*} [CommSemiring A] (b : A) (m : Bool) : A :=
  if m then b^2+b^6+b^8+b^10 else b^2+b^4+b^6+b^8+b^10

def probe {A : Type*} [CommSemiring A] (b : A) (m : Bool) := 1+2*mask b m

theorem probe_map {S : Type*} [CommRing S] (φ : R →+* S) (m : Bool) :
    φ (probe b m) = probe (φ b) m := by
  cases m <;> simp [probe,mask,map_ofNat]

theorem probe_odd (hb : Prime b) (he : b^53=2) (m : Bool) : ¬ b ∣ probe b m := by
  unfold probe
  rw [←he,pow_succ',mul_assoc]
  exact tail_not_dvd hb _

open Fermat553.CPack Fermat553.UnitCert.Dyadic

theorem probe_enc (b : R) (he : b^53=2) (m : Bool) :
    Enc b (probe b m) ((probe base m : ℕ) : Z) 21 := by
  have ha := encPower b 2 (by decide)
  have hc := encPower b 4 (by decide)
  have hd := encPower b 6 (by decide)
  have hf := encPower b 8 (by decide)
  have hg := encPower b 10 (by decide)
  cases m
  · have h := (Enc.num b 1).add ((Enc.num b 2).mul he ((((ha.add hc).add hd).add hf).add hg))
    simpa only [probe,mask,Bool.false_eq_true,ite_false,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat] using h
  · have h := (Enc.num b 1).add ((Enc.num b 2).mul he (((ha.add hd).add hf).add hg))
    simpa only [probe,mask,ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
      using h.weaken (show 1+2*2*(1+1+1+1) ≤ 21 by decide)

set_option maxHeartbeats 1200000 in
theorem adjusted (m : Bool) (hb : Prime b) (he : b^53 = 2) (i a d u v x t : ℕ)
    (h : i+1 < 53 ∧ 0 < a ∧ a ≤ 2^106 ∧ 0 < d ∧ d ≤ 2^106 ∧
      (value a u * value d v) % modulus = 1 % modulus ∧
      value a u * probe base m % modulus =
        (value 2 x * value 2 x + base^i * base^(i+1) * (1 + base * value a t)) % modulus) :
    ∃ z : Rˣ, Gap b i ((z:R)*probe b m) := by
  obtain ⟨hi,ha,ha',hd,hd',hunit,hgap⟩ := h
  have bound {r : ℕ} (hr : r ≤ 2^106) : offset r ≤ modulus :=
    (Nat.mul_le_mul_right _ hr).trans (by decide : offset (2^106) ≤ modulus)
  have hu := encValue b ha (bound ha') u
  have hv := encValue b hd (bound hd') v
  have hx := encValue b (by decide : 0 < 2) (by decide) x
  have ht := encValue b ha (bound ha') t
  have hz : IsUnit (digits b a 53 u) := by
    refine isUnit_iff_exists_inv.mpr ⟨digits b d 53 v,?_⟩
    have hprod := hu.mul he hv
    rw [← Nat.cast_mul] at hprod
    have hsize : 2*(53*a)*(53*d)+1 ≤ 2^229 := by
      apply le_trans (b:=2*(53*2^106)*(53*2^106)+1)
      · gcongr
      · decide
    simpa only [Nat.cast_one] using hprod.eq (Enc.num b 1) hunit hsize
  refine ⟨hz.unit,digits b 2 53 x,1+b*digits b a 53 t,?_,tail_not_dvd hb _⟩
  rw [IsUnit.unit_spec,pow_two]
  have htail := (Enc.num b 1).add ((encPower b 1 (by decide)).mul he ht)
  rw [pow_one,pow_one,← Nat.cast_mul,← Nat.cast_add] at htail
  have hp := (encPower b i (by omega)).mul he (encPower b _ hi)
  rw [← pow_add,show i+(i+1)=2*i+1 by omega,← Nat.cast_mul] at hp
  have heq := (hx.mul he hx).add (hp.mul he htail)
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at heq
  rw [← Nat.cast_one (R:=R)]
  have hh := hu.mul he (probe_enc b he m)
  rw [← Nat.cast_mul] at hh
  apply hh.eq heq hgap
  apply le_trans (b:=2*(53*2^106)*21 + (2*(53*2)*(53*2) + 2*(2*1*1)*(1+2*1*(53*2^106))))
  · gcongr
  · decide


/- The unhalved and halved finite-point directions leave different
   first nonzero terms after reduction by the unit generators. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem adjust (hb : Prime b) (he : b^53=2) (m : Bool) :
    ∃ i, 30 ≤ i ∧ i ≤ 31 ∧ ∃ u : Rˣ, Gap b i ((u:R)*probe b m) := by
  cases m
  · refine ⟨30,by decide,by decide,?_⟩
    exact adjusted false hb he 30 2241 95466
      0x55a6e44b1bcb6c7aa524dc2e8c2db19f4c368623cc188af0dfbc06ff3400f25283089e05ea505ee057c78175b43a7cb6c2481b212ab8025e484896a7d0a52167497803359141246ded364041f70eee25c
      0x26c7a6268c96d2edf63e61518e129ba216b4260a368f29848a3cb63f8453db1b95848ba0dec20798610ad395ee6e82874ff0325b6e36e3c0bc088bd68fc590b9340659c5f42d97d59f631df72f20337aeb28cfa9f9a3f129568d1df954241cf456044341cee04475d16d22cc0a75c965f6e8df29f
      0x2aaaaaaaaaabfaeafaaebaabbfb
      0x3c4ffbc6c74e50f3bf76e03370cc8e4d0a27f2e575a77356d22390e2701c464979dd9e85a0a0340b9ffbb730161b9148dcfc1d3331600672341f6fccbf79d8d5d5e3e8792e668f0b41fdd0cca48c42f45 (by decide +kernel)
  · refine ⟨31,by decide,by decide,?_⟩
    exact adjusted true hb he 31 108298413 1329711
      0x425f5fe151315bfa373046ff687665c3760c2ed0f623d5ae01bdfe5f04c84f39495ec76911cc5ab3d38322445097eb99527e6fd7e4359bdd1f16542a61df9843d6a8818f5e2e8cfac6da98916a09f7f63b925aca1e16337c8844d4d33dd6b043c6f9b78c049cbac4efe3dc587c86bbaf1da4d652494579eabbd565a17461ac643d42ee81377661212b643868f92ef3ca3b363c957b5cfd435da130e20fa1979cf128393ad8dea8b374c894b9d9909b2c245f8cb74b1c054
      0x44bd23855a05d6de5a1c14aeaf46bbc99bb29015230ba18f632567b655e7d1e2b5c1de8e8d8bc51741afffe8869e6a91300c3fbd34d3b8884ea818e976ea6f691e3b8867313706f6826ff391a4ca9b00d9a23032fb932ccaf0c79690443f8c76c40ae2aca86770024d22b1d12c9c40d8640f1f70ba9adb3774dc8aa82183d39ee59d25390bc43e0173ef3abad36
      0x2aaaaaaaaaabafeaaaaababbeab
      0x894ce540e961edbc0e7019ba46bb946405a2bf38bb7132e608915345c08fdfa0c9e2baf27f4309bbffe3310a8dc37207d848217067781aacc3f472ee1d7467946b76319b52faf52be5ad80eb948f57d7bc291cb05f9285988067ce26751416ff91d31044ad090d332021616eeaad0b9d4bc68a1784134ddf28948983d3f49c17802febad43d2cb286bdd626382a99a372ccad13967d5fa94abdd8e6c644122cfa9ee4cc7df3af86cf4c408b43c41681f9a1acb74fd52f59 (by decide +kernel)

end Fermat553.UnitCert
