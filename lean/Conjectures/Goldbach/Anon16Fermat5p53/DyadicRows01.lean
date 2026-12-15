import Conjectures.Goldbach.Anon16Fermat5p53.Candidates

/- Adapted from quietsmile, Anon16Fermat5p43, and the binary family
   argument of bangbangcow in Anon16Fermat5p11 Part025.
   PARI/GP supplied candidate units for X^53 - 2. Elimination modulo
   squares gives the pivots 0 through 22 and 26 through 29. -/
namespace Fermat553.UnitCert.Dyadic
open Fermat553.C53 Fermat553.CPack
variable {R : Type*} [CommRing R] {b : R}

/- Each row contains centered coefficients of a unit, its inverse, a square
   root approximation and the tail after removing the leading odd power.
   Use the bounded evaluation in CPack to check both identities. -/
def value (a u : ℕ) := spread (2*a) 53 u + modulus - offset a

theorem encValue (b : R) {a : ℕ} (ha : 0 < a) (hm : offset a ≤ modulus) (u : ℕ) :
    Enc b (digits b a 53 u) (value a u : Z) (53*a) := by
  rw [value,Nat.cast_sub (hm.trans (Nat.le_add_left _ _)),Nat.cast_add,ZMod.natCast_self,add_zero]
  exact encVec b ha u

theorem encPower (b : R) (i : ℕ) (hi : i < 53) :
    Enc b (b^i) ((base^i : ℕ) : Z) 1 := by
  simpa using Enc.atom (b:=b) 1 i hi

set_option maxHeartbeats 1200000 in
theorem certified (hb : Prime b) (he : b^53 = 2) (i a d u v x t : ℕ)
    (h : i+1 < 53 ∧ 0 < a ∧ a ≤ 2^106 ∧ 0 < d ∧ d ≤ 2^106 ∧
      (value a u * value d v) % modulus = 1 % modulus ∧
      value a u % modulus =
        (value 2 x * value 2 x + base^i * base^(i+1) * (1 + base * value a t)) % modulus) :
    ∃ z : Rˣ, Gap b i (z:R) := by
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
  apply hu.eq heq hgap
  apply le_trans (b:=53*2^106 + (2*(53*2)*(53*2) + 2*(2*1*1)*(1+2*1*(53*2^106))))
  · gcongr
  · decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator1 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 1 (u:R) :=
  certified hb he 1 2 3
    0x2aaaaaaaaaaae6aaaaaaaaaaae9
    0x133ec6bc7fd5744bfab4275d9af87212c22
    0x2aaaaaaaaaaaaaaaaaaaaaaaaab
    0x2a6aaaaaaaaaaae6aaaaaaaaaaa (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator2 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 2 (u:R) :=
  certified hb he 2 4 6
    0x4ce4ad6b14ce4ad6b14afb3372ec8fb3372ec8f1
    0x18bb9614023c1a1a2aba2d8780d2b486a73841b09cc4e009
    0x2aaaaaaaaaaaaaaaaaaaaaaaaaf
    0x491c53392b5ac53392b5ac52beccdcbb23eccdcb (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator3 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 3 (u:R) :=
  certified hb he 3 13 31
    0x1383e02ebea6879f1751c67204d26d51ff047e5a633bc6551da7160e626fad2
    0x739b6d534e5f6faa84119b37b7e63c9295fb8265a0f866625c259a7e0d70e6dbd057b8205bb5e96
    0x2aaaaaaaaaaaaaaaaaaaaaaaabb
    0x10d4f7c1268bb7f5d4d04481c5c55f3935ae5517973bd7fb5eba60bef6bff46 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator4 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 4 (u:R) :=
  certified hb he 4 17 23
    0x1fcdf58a7836e4dd0a65a05804cad6c42575b0e386e195431d2c97af9a9eb762b3d6
    0xef268f8364ee47a30c700fe089c4ff84da1ed1e0db7ad7a3c9539fef7c42e0ecbcdf9be0c
    0x2aaaaaaaaaaaaaaaaaaaaaaaaff
    0x1e1fea92d913886a9edee32cda397151c27f91aeb95e7f97edbb13e7eb8186cbd803 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator5 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 5 (u:R) :=
  certified hb he 5 13 120
    0x1615a19f8e1b92d65f4bff22eabd5b7444048f1001a2116a4896df50b3c63dc
    0x1c14cd9cc227ffc622e3dc917dcee0d73edea4f1916c6d0aec5c0e0a06c1c74f4723db09b3b7d0b613b21388434cde4b34412c031
    0x2aaaaaaaaaaaaaaaaaaaaaaabab
    0xf7fb579626b424378738044c7af3918c12e219fd7c2d94f7ae627bf7d4a15e (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator6 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 6 (u:R) :=
  certified hb he 6 25 118
    0x4a0812816af0a334614a06391ff3dc1eae9ee783ac937e4a7647cda345caa297ea06016fcec
    0x1e6d88aed7894eeb855e1c9703dd9ca2c94ee13e1c607fb35424e86fc500b97d1d4665a272091a6bb68486e22dc9b1dbecd61b59b
    0x2aaaaaaaaaaaaaaaaaaaaaaafbb
    0x22f89b4dce12f66dc465efb8d6d369487408fbdda8cf55a907ba9fef6e5c07ed68c69cc0d80 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator7 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 7 (u:R) :=
  certified hb he 7 23 53
    0xb6e502bf7788cb3df1d252e7c0b77add9433f79c31cf0d22b61467bf6178a21fc4ab6f66a
    0xa497d9fe65ae5f6779b59369ae86d09d662ad7e1037baa2c55a61517e1b038e54a94cbf439d6bc5f45a8edb62
    0x2aaaaaaaaaaaaaaaaaaaaaababf
    0xa506cb4a6c533ce5150c04ce90fdbb99afc1a32d9f347c2d54879c61ae303a9e655f273af (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator8 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 8 (u:R) :=
  certified hb he 8 53 340
    0xc49a66d22fcc59ee0d083950dba704ce2c77cc0960feed5e1c7d7acd028b9d77e2e6d46c4fdc920ad57d69036
    0x4bcb67f0bd9adf9ee30e991321d09e9561f1697ce9e18f2002b036827c3413e4784eff869863c8b71747af9e03b65c305f787b0065ce84c004b330d0669bf
    0x2aaaaaaaaaaaaaaaaaaaaababab
    0xddf018181021bfb339ca1b5fa2965580296f46a7bf175e1f4a591e066023e9ab37ac7d08bda401f1a70c3a778 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator9 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 9 (u:R) :=
  certified hb he 9 81 142
    0xe7215fd2d33e0df252cd86683b41c8cc0f33ca0dc8ee4e518ded8d2c29b0bb535b2fd87b7736a5d3ff67134221a41a18e
    0x30c7ec6a7ac5f91ae0172d7ebc125f689192763e6211b2ee02aa00cd633c43d505605427434eef0f0a56a9171a82d950972b8f5e6d47
    0x2aaaaaaaaaaaaaaaaaaaaaafebb
    0xb757fb4f7755cb2e5ff885072f1b4829fbe845c852bfbfa17efa72bb73156737b620a63a6d9d3b7eb013dbba2957480e0 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator10 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 10 (u:R) :=
  certified hb he 10 48 136
    0xf82613bd36f881eb00b5ed887723c1d925f6e07eed6acd9812600cde0041dc16f80f360bdf7f7b25943a599
    0xec8f4d3caeec04212bdc1acdba874827e1e6f42b4c1010723ec89ede48fd2f2cb06786361dc39107ef5ab38d4d3af0598bb20613a9b
    0x2aaaaaaaaaaaaaaaaaaaaaaeaff
    0x128c1f6f0fad153b229de242f542076009ac4857b056c1dc903e42b3816aa71795494e5a932b133935578da4 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator11 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 11 (u:R) :=
  certified hb he 11 41 261
    0xcade625cec97653a7a1b0d0cb7dded04b2b7741bf38bbd973b78a9cd213507292431e5ed17400d0349f8
    0x13c2f096c989a3fee56ed4184983336a639ff296856da571825dc457b375a5a6e983f415b731c9f5bded216d9a3b080b72434db00ac46423d124cfb0
    0x2aaaaaaaaaaaaaaaaaaaaafabfb
    0xdccf72f0ce666272e85af7a5134626b969f06301c43badd2664a97af5cb42bad54216b6c50b710caa46c (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator12 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 12 (u:R) :=
  certified hb he 12 72 342
    0x818c29178452c1301f68ae031e21f765564bbaba6cefe9e97341daf5f2f161203cd759f0bd9a848d262a4f2cb21de29
    0x521f8a707f5d142d69044979969905c427255ea0cf1afebc9dd145d2049f5705ddfdc6af0f74482cb0ff259919f6f3efe3b068c8648af1370584eed273619
    0x2aaaaaaaaaaaaaaaaaaaaeeeaef
    0x7a2eec298d8bef1773c166009ca92f5ba01cced3d8d8946e278fbd0e48aa5be327e96a560ff7cf15d6bfb69bd342db2 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator13 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 13 (u:R) :=
  certified hb he 13 2 2
    0x2aaaaaaaaaaab6aaaaaaaaaaab9
    0x2fafafafafafaf9b9b9b9b9b9b9
    0x2aaaaaaaaaaaaaaaaaaaaaaaaaf
    0x1aaaaaaaaaaaa96aaaaaaaaaaab (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator14 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 14 (u:R) :=
  certified hb he 14 60 158
    0x1f7ddf9803ac690dc94971068fc661c40b611bd0d8a4307b90f824865035f6ec16c15dea9929a18ab7529180bc57
    0x54be62d983a21006fce90ed9603ceba79191c7dd8fb0c1db4e2622a6dd05431051ab0d790b08286b51ac68629030585ba81ec41accf591
    0x2aaaaaaaaaaaaaaaaaaaffbeaaf
    0x26c498d1ffd567a134d5ce0527ae06e9cbe34a542647a231c4f1d88b30d37fdab23c4d9b9b4985929ff4264081e6 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator15 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 15 (u:R) :=
  certified hb he 15 5 2
    0x947be4ecc44969888468409b64452b1760a5686aec52
    0x2dadadadadadab3b3b3b3b3b3a9
    0x2aaaaaaaaaaaaaaaaaaebefbefb
    0x947be6457fbf596faef42393ed90423e52dce3942988 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator16 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 16 (u:R) :=
  certified hb he 16 218 244
    0xd5a6be6860d2f591ac6039f351529db27783350f97a7545d26368b9b20a0db1f3a54a51de3011f40eee30609138be3eeeb736f4114fb4ca03841
    0x1a3710cdfae5ad319439d1ca300ac5b82fd796445ff0835ddfcb113774f7f154ef6939971ed37a8e0a8dde70b0b30c2da02fc84295c1c12785a16b1
    0x2aaaaaaaaaaaaaaaaabeefaaabb
    0xe1c7ea07fac47d24b5366953f0c59f8520dc42f3a797b9b0bbbc07c97522915f1793c13631347e956fe69e727faf3fae04f0cb2b3274332c8f89 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator17 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 17 (u:R) :=
  certified hb he 17 79 38061
    0x40b20541f0c522150492570274036751a8e599cda159a729767a4cbcbac5444a41e35df4ff7e0ca7a5c9b1a4a7e009148
    0x59bf52c769330ca17551d00d93f9c5f59c53a2fb52489dfb871e072bdac2d4c3c6a7efa768b9d943bc4b2f20d485d6003a5ea19edcb733b54ec61f2277e3aa42928c5ec4c8ae823526d1f742afb5b042109cdbfcd3094d5810bba782e67d6e0ad75c3a35e104f1007513814
    0x2aaaaaaaaaaaaaaaaaafbabffeb
    0x3e2d78aae0428a8506fe3569beddabda943a755d0d154658c5087a23cb10b89538170df653661ea6fbbdda687a800b87a (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator18 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 18 (u:R) :=
  certified hb he 18 14 9157
    0x455ce31b336e5064d5d2fa0ea925c6014d7fcce78c071b372f96ceff6c06430f
    0x2a9f2403c897661bb1a0227ae8f502a7d49b4cce6c24819d1b8a2838cab977c1bfcac32cade8f7bc399c641a4ecbfa603c79e6d0d8dd590bacc4c21488adc0d23e6b58d8646935b4152a3cb5e931b7e3aec6994722bec3bd883f2927a7f8
    0x2aaaaaaaaaaaaaaaaaffebfeaeb
    0x3d0e66add05360ff306744fc29c35f9214c5bb3642be538dd20e978a62eb90a4 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator19 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 19 (u:R) :=
  certified hb he 19 104 4539
    0x7282665cd2ec0ef0c76ea13d631b43abe5eabec097fdbefc5cd52d41ec4dd45f0a2b899bae95d06904887daaf3159c50b4266b
    0xdedf804b2181d32816dc64267c5cdc30eda48a150ac92156e4fcadef35063cde002e3e4434586197be7fe15f187f884ac5a6aa1054878241cef56b83f999a92eb959880555ce20c1c024cc36e75a68ec3bc32e2e61d7ca
    0x2aaaaaaaaaaaaaaaaabfeaabffb
    0x729c320d53731faf2a26a3c1f587f03278fbc0075ee909ed5f9c658d5f3ce380ffdc4d6d13e423e1c60c744f34504a7321a5df (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator20 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 20 (u:R) :=
  certified hb he 20 1340 4206
    0x8a99a015dfac5b174dfaeeb98d424c23504e58fd7522740929d87223fd5a5cedaff71f65a6ee1a355663200eb7c7af3fc2b042fa0f920f4f1d28815f6f85dd90d83d33b5e162fa1465790ff
    0x2ea372e8b0ec0bc13b857cd94c0aa6a93b421e9761e2a1393a18d43b1d62337d473aebb495e2056b0a8fcbc22a859bdc367b133041fd076f731b863f4494c2e4a240540e1cace007cd24e0236f20e7037bb86753b9e1b
    0x2aaaaaaaaaaaaaaabbbefababaf
    0x68ae5034bbf5e0d173ac0e46b7c9365547b464f05fb89ddc7ba6be7d3217ddd32ea0f4ffbe7620997acc34b261d27b084e7b687608249903aa7429b5e6e0acd1f677bf125c347b66825a4d0 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator21 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 21 (u:R) :=
  certified hb he 21 389 685
    0xb99c31c6965bb6a04fb211d09b9b9a3bfb4f32d5cedc4d046fe6bfceb2892695a480168b94dbdec0e60d93c78a196af66ef24fa24396305bb90c6b2b9737068
    0x631679937c1c7abb9ff3c9bc189a5fb3c037ee455862ad427dcb3006a2470826fc5424f902d7b4b3e98c492948fb6a754a119758527fcf67470caeedc950b0a31b79db88d8
    0x2aaaaaaaaaaaaaaafbafeeafbaf
    0x10c05805a4265e8ec85cec36a06b8d0bfce1a656fecdc1ae0a0eaa8dc5f842bf7b192092e0ff0a30dbea0ca8dfee32e6255b138cff64812e76037372f7e1f851 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator22 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 22 (u:R) :=
  certified hb he 22 986 2814
    0x59324d291e3242336f7260c9328b2b1c9343a54f60e0a0a35d81bb0565e1d194c916f872c2901237de10771bc62bb1fc2cd7e7afaf78b4e3d4bee7a29d2a36f8a5f91c296a9e0b3bd
    0x58b0f0fcb374ef807868a9702fcd154788fd096cf50ce6e5cd7e6f4577cfb39ec59be308d8899ea24a7e51fec1d7770336dfc398c3ea227b0309d20a2e94c8e9a53f1fc9f8da8a663f6477754e67d83e7e2fb
    0x2aaaaaaaaaaaaaabbaabefabeaf
    0x54b7bcb98e367207d0f177987727ffd5d09e756968a685e6709be4a2e1474ba5adbb04a271592720def4dab62fb98c33d24e23bf3d384f39f7960eedf0707c93fd01111c60d015e96 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator27 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 27 (u:R) :=
  certified hb he 27 2241 95465
    0x55a6e44b1bcb6c7aa524dc2e8c2db19f4c368623cc188af0dfbc06ff3400f25283089e05ea505ee057c78175b43a7cb6c2481b212ab8025e484896a7d0a52167497803359141246ded364041f70eee25c
    0x26c22b8e3e36de00f53ed93b1b5b6d8e8dfdce208364b992eec1872ad938de0cde0cbb4ae622c6fcb2cb10332ba84a4a0cdf1b526ea1607a5cdd7217ac3274ecf51d29774a77a636af4b7869114e30ce8dc0296cf35c5376b46a56810755d3c9b81a7f521d0d560bab70cc18f5d4b65f1e5ac81f8
    0x2aaaaaaaaaaaaaeafaaebaabbfb
    0x3480b62550895a4f8d30004eee9394194a0837f31aa874cb473d0e29fa81b005660c332f7610e0d2718a1676dbde1467fa1ef988462c06682432c88cac814ef040879041e347346a036b9ad5ca404088c (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator28 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 28 (u:R) :=
  certified hb he 28 83143 240977
    0x31c1f035487cb55780c286ac9d83db71ca43e3891badd054f9fc19f7a8a0716f5f648ab3858490ef65852a2b20206fa6c6181c0cfc07dc4683793b57c3adcbbda31c295df6449cdb810c4f1e5af4bd73a611548dadf1fc916f693eacfe34b69389e3f5ae9ef8246a3a057d37946bc1dbf57a9e
    0x12ab8f965456bebf2b5166020c829d67e2b1e97d60bc5c8e01f7bf7d09156670234cd5de9167c999b1b7a0d365a0bf0eee5a8efcf1bfedb0277e5fd637c3c3a02f0e4db00e0340e6f78fc63e1ba9ba5dad11db0ca77bb0750fd62166eafe79b52701d0c87c3a170f5bdcc6f35658c586b28e597ebf3c4464ef6a2ad5708
    0x2aaaaaaaaaaababfeaffebbaefb
    0x37e03f97203e29f2f1e8a0e5e9cf9c2ea51bf2448e810d244d15b2e36ef0e1ffe61a7a0f718b790d65dd1ed3dd813851beda979e05319eb9b79045aab593e494fac1c9424b3e45606378deb36c089699df293ccf5292ce2df34f15b3cb70bd862c86865b3b7174d72a65dbd10e244f32dc93f4 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem generator29 (hb : Prime b) (he : b^53=2) :
    ∃ u : Rˣ, Gap b 29 (u:R) :=
  certified hb he 29 1430 48584
    0x10decada90dfb30146d294acf0052f30d92c690d93667465c08a6788e6b2efa4ff0821eb0a9b4e8d0c4365659c97e6efd42ec4588424df01e6853170276bd8448bbd81b53e577e902960efadf
    0x2c9ef898ece7da771e25cdd6a71ce4aad3b8a3c02e3a131b9bd31672f4913baa402318fac280a045cc182d38f2197a936a4d4fd87bd1b79dae6b2d9c873a8b88f9bc8eb3b48ae5abe65cff75938e073e71a3037b6b24d9d4a149941f1249f265522e3d293845f3430a271c8a20c9
    0x2aaaaaaaaaaafeeeffbafffafeb
    0x8ee26fccc7405844c211af161205a97678d67e14bc4ec053c7a4edab26e66f0e6ba65583741539f6eee88e747f7b12facc2e2aacfac39570fee05217c81269097890ec501b177ea5a5437f98 (by decide +kernel)


def Pivot (i : ℕ) : Prop := i ≤ 22 ∨ 26 ≤ i ∧ i ≤ 29

instance (i : ℕ) : Decidable (Pivot i) := by unfold Pivot; infer_instance

theorem generators (hb : Prime b) (he : b^53=2) (i : ℕ) (hi : Pivot i) :
    ∃ u : Rˣ, Gap b i (u:R) := by
  by_cases h0 : i = 0
  · subst i
    have hu : IsUnit (b-1) := by
      refine isUnit_iff_exists_inv.mpr ⟨1+b^1+b^2+b^3+b^4+b^5+b^6+b^7+b^8+b^9+b^10+b^11+b^12+b^13+b^14+b^15+b^16+b^17+b^18+b^19+b^20+b^21+b^22+b^23+b^24+b^25+b^26+b^27+b^28+b^29+b^30+b^31+b^32+b^33+b^34+b^35+b^36+b^37+b^38+b^39+b^40+b^41+b^42+b^43+b^44+b^45+b^46+b^47+b^48+b^49+b^50+b^51+b^52,?_⟩
      linear_combination he
    refine ⟨hu.unit,1,1+b*(-b^51),?_,tail_not_dvd hb _⟩
    rw [IsUnit.unit_spec]
    norm_num
    linear_combination he
  by_cases ht : i = 26
  · subst i
    refine ⟨-1,1,-1,?_,?_⟩
    · norm_num
      linear_combination he
    · simpa using hb.not_dvd_one
  unfold Pivot at hi
  rcases hi with h|h
  · have hl : 1 ≤ i := by omega
    interval_cases i
    · exact generator1 hb he
    · exact generator2 hb he
    · exact generator3 hb he
    · exact generator4 hb he
    · exact generator5 hb he
    · exact generator6 hb he
    · exact generator7 hb he
    · exact generator8 hb he
    · exact generator9 hb he
    · exact generator10 hb he
    · exact generator11 hb he
    · exact generator12 hb he
    · exact generator13 hb he
    · exact generator14 hb he
    · exact generator15 hb he
    · exact generator16 hb he
    · exact generator17 hb he
    · exact generator18 hb he
    · exact generator19 hb he
    · exact generator20 hb he
    · exact generator21 hb he
    · exact generator22 hb he
  · have hl : 27 ≤ i := by omega
    obtain ⟨_,hu⟩ := h
    interval_cases i
    · exact generator27 hb he
    · exact generator28 hb he
    · exact generator29 hb he

variable {r : ℕ} {I : Type*} [Fintype I]

def Family (b : R) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (Pivot n) ∧ Gap b n ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 30 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hb : Prime b) (hr : Pivot r) (hlt : r < s)
    (h : ∃ u : Rˣ, Gap b r (u:R)) (hf : Family b s m I) : Family b r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Gap b r ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,_,g⟩ := hs i j he
    exact hu.mul_of_lt g hb (unit_not_dvd hb (f i*f j)) (by omega)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b n ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

abbrev Code := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Unit

theorem family_full (hb : Prime b) (he : b^53=2) : Family b 0 27 Code := by
  apply family_add (r:=0) (s:=1) hb (by decide) (by decide) (generators hb he 0 (by decide))
  apply family_add (r:=1) (s:=2) hb (by decide) (by decide) (generators hb he 1 (by decide))
  apply family_add (r:=2) (s:=3) hb (by decide) (by decide) (generators hb he 2 (by decide))
  apply family_add (r:=3) (s:=4) hb (by decide) (by decide) (generators hb he 3 (by decide))
  apply family_add (r:=4) (s:=5) hb (by decide) (by decide) (generators hb he 4 (by decide))
  apply family_add (r:=5) (s:=6) hb (by decide) (by decide) (generators hb he 5 (by decide))
  apply family_add (r:=6) (s:=7) hb (by decide) (by decide) (generators hb he 6 (by decide))
  apply family_add (r:=7) (s:=8) hb (by decide) (by decide) (generators hb he 7 (by decide))
  apply family_add (r:=8) (s:=9) hb (by decide) (by decide) (generators hb he 8 (by decide))
  apply family_add (r:=9) (s:=10) hb (by decide) (by decide) (generators hb he 9 (by decide))
  apply family_add (r:=10) (s:=11) hb (by decide) (by decide) (generators hb he 10 (by decide))
  apply family_add (r:=11) (s:=12) hb (by decide) (by decide) (generators hb he 11 (by decide))
  apply family_add (r:=12) (s:=13) hb (by decide) (by decide) (generators hb he 12 (by decide))
  apply family_add (r:=13) (s:=14) hb (by decide) (by decide) (generators hb he 13 (by decide))
  apply family_add (r:=14) (s:=15) hb (by decide) (by decide) (generators hb he 14 (by decide))
  apply family_add (r:=15) (s:=16) hb (by decide) (by decide) (generators hb he 15 (by decide))
  apply family_add (r:=16) (s:=17) hb (by decide) (by decide) (generators hb he 16 (by decide))
  apply family_add (r:=17) (s:=18) hb (by decide) (by decide) (generators hb he 17 (by decide))
  apply family_add (r:=18) (s:=19) hb (by decide) (by decide) (generators hb he 18 (by decide))
  apply family_add (r:=19) (s:=20) hb (by decide) (by decide) (generators hb he 19 (by decide))
  apply family_add (r:=20) (s:=21) hb (by decide) (by decide) (generators hb he 20 (by decide))
  apply family_add (r:=21) (s:=22) hb (by decide) (by decide) (generators hb he 21 (by decide))
  apply family_add (r:=22) (s:=26) hb (by decide) (by decide) (generators hb he 22 (by decide))
  apply family_add (r:=26) (s:=27) hb (by decide) (by decide) (generators hb he 26 (by decide))
  apply family_add (r:=27) (s:=28) hb (by decide) (by decide) (generators hb he 27 (by decide))
  apply family_add (r:=28) (s:=29) hb (by decide) (by decide) (generators hb he 28 (by decide))
  apply family_add (r:=29) (s:=30) hb (by decide) (by decide) (generators hb he 29 (by decide))
  exact family_empty b

end Fermat553.UnitCert.Dyadic

/- The unit rank and square class count adapt the argument in SquareClasses. -/
namespace Fermat553.UnitCert.Dyadic
open NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 53)
    {b : 𝓞 K} (he : b^53=2) : NumberField.Units.rank K = 26 := by
  classical
  let x : K := b
  have hx : x^53=2 := by
    unfold x
    rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,he,map_ofNat]
  obtain ⟨pb,_,hgen⟩ := Fermat553.Certificate.pureBasis hd (v:=0) (x:=b)
    (by simpa [Fermat553.Certificate.radicand] using he)
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (53:ℕ))).injective
      change f.2.embedding x ^ 53 = g.2.embedding x ^ 53
      rw [← map_pow f.2.embedding,← map_pow g.2.embedding,hx,map_ofNat,map_ofNat]
    have hc : f.val.toRatAlgHom = g.val.toRatAlgHom := by
      apply pb.algHom_ext
      change f.val pb.gen = g.val pb.gen
      rw [hgen,←f.2.coe_embedding_apply,←g.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

variable (K) in
abbrev Bucket := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool)

noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem bucket_card (hd : Module.finrank ℚ K = 53)
    (hr : NumberField.Units.rank K = 26) : Fintype.card (Bucket K) = 134217728 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

noncomputable def bucketRep (c : Bucket K) : (𝓞 K)ˣ :=
  c.1.val * ∏ i, if c.2 i then NumberField.Units.fundSystem K i else 1

theorem zpow_parity {G : Type*} [CommGroup G] (a : G) (n : ℤ) :
    a^n = (if decide (n % 2 = 1) then a else 1) * (a^(n / 2))^2 := by
  have h : a^n = a^(n % 2) * (a^(n / 2))^2 := by
    rw [←zpow_natCast,←zpow_mul,←zpow_add]
    congr 1
    norm_num
    omega
  rw [h]
  split
  · rename_i hh
    rw [of_decide_eq_true hh,zpow_one]
  · rename_i hh
    have hh' : n % 2 ≠ 1 := by simpa using hh
    rw [show n % 2 = 0 by omega,zpow_zero]

theorem bucket_exists (u : (𝓞 K)ˣ) : ∃ c : Bucket K, ∃ v : (𝓞 K)ˣ, u = bucketRep c * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨(ζ,fun i => decide (e i % 2 = 1)),∏ i, NumberField.Units.fundSystem K i ^ (e i / 2),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,bucketRep,mul_assoc,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact congrArg (ζ.val * ·) (Finset.prod_congr rfl (fun i _ => zpow_parity _ _))

theorem cover (hd : Module.finrank ℚ K = 53) (hr : NumberField.Units.rank K = 26)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 134217728) (f : I → (𝓞 K)ˣ)
    (hinj : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2)
    (u : (𝓞 K)ˣ) : ∃ i, ∃ v : (𝓞 K)ˣ, u = f i * v^2 := by
  classical
  choose t v hv using fun i => bucket_exists (f i)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hh
    apply hinj i j hh (bucketRep (t j)*v i*v j)
    rw [hv i,hv j,he]
    simp only [sq]
    ac_rfl
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,hc.trans (bucket_card hd hr).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat553.UnitCert.Dyadic
namespace Fermat553.UnitCert.Dyadic
open Fermat553.C53 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem prime_root (hd : Module.finrank ℚ K = 53) (he : b^53=2) : Prime b := by
  have hn : Algebra.norm ℤ b = 2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd (53:ℕ))).injective
    change (Algebra.norm ℤ b)^53 = (2:ℤ)^53
    rw [←map_pow,he]
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 2)
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,hn]
  exact Nat.prime_two.prime.irreducible


end Fermat553.UnitCert.Dyadic
namespace Fermat553.UnitCert.Dyadic
open Fermat553.C53 NumberField

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}

theorem covered (hd : Module.finrank ℚ K = 53) (he : b^53=2)
    {P : ℕ → Prop} (hP : ∀ n, P n → n < 53)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 2^27)
    (f : I → (𝓞 K)ˣ) (i0 : I) (h0 : f i0 = 1)
    (hs : ∀ i j, i ≠ j → ∃ n, 0 ≤ n ∧ P n ∧ Gap b n ((f i : 𝓞 K)*(f j : 𝓞 K)))
    (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, P r ∧ Gap b r (u : 𝓞 K) := by
  have hb := prime_root hd he
  have hi : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2 := by
    intro i j hij v hv
    obtain ⟨n,_,hn,g⟩ := hs i j hij
    apply g.no_square hb he (hP n hn) (v:𝓞 K)
    exact congrArg (fun t : (𝓞 K)ˣ => t.val) hv
  obtain ⟨i,v,h⟩ := cover hd (unit_rank hd he) hc f hi u
  by_cases heq : i = i0
  · exact Or.inl ⟨v,by rw [h,heq,h0,one_mul]⟩
  obtain ⟨n,_,hn,g⟩ := hs i i0 heq
  rw [h0,Units.val_one,mul_one] at g
  refine Or.inr ⟨n,hn,?_⟩
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val]
  exact g.mul_square hb (unit_not_dvd hb v)

theorem unit_square_or_gap (hd : Module.finrank ℚ K = 53) (he : b^53=2) (u : (𝓞 K)ˣ) :
    (∃ v : (𝓞 K)ˣ, u = v^2) ∨ ∃ r, Pivot r ∧ Gap b r (u : 𝓞 K) := by
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := family_full (prime_root hd he) he
  exact covered hd he (P:=Pivot) (by unfold Pivot; omega) hc f i0 h0 hs u

theorem gap_iff (hd : Module.finrank ℚ K = 53) (he : b^53=2) (i : ℕ) (hi : i < 53) :
    (∃ u : (𝓞 K)ˣ, Gap b i (u : 𝓞 K)) ↔ Pivot i := by
  have hb := prime_root hd he
  refine ⟨?_,generators hb he i⟩
  rintro ⟨u,hu⟩
  rcases unit_square_or_gap hd he u with ⟨v,rfl⟩|⟨r,hr,hg⟩
  · exact (hu.no_square hb he hi v.val (Units.val_pow_eq_pow_val _ _)).elim
  · rwa [hu.unique hg hb he hi (by unfold Pivot at hr; omega)]

theorem no_low_family (hd : Module.finrank ℚ K = 53) (he : b^53=2) :
    ¬ Fermat553.UnitCert.Family b 0 27 Code := by
  rintro ⟨hc,f,⟨i0,h0⟩,hs⟩
  have hb := prime_root hd he
  obtain ⟨u,hu⟩ := generator27 hb he
  rcases covered hd he (P:=fun n => n ≤ 26) (by omega) hc f i0 h0 hs u with
    ⟨v,rfl⟩|⟨r,hr,hg⟩
  · exact hu.no_square hb he (by decide) v.val (Units.val_pow_eq_pow_val _ _)
  · have := hu.unique hg hb he (by decide) (by omega)
    omega

/-- The element lambda in the curve field witnesses the failure at each missing index. -/
theorem counterexample (i : ℕ) (hl : 23 ≤ i) (hu : i ≤ 25) :
    Prime lambda ∧ lambda^53 = 2 ∧
    ¬ ∃ u : (𝓞 Fermat553.C53.K)ˣ, Gap lambda i (u : 𝓞 Fermat553.C53.K) := by
  have he : lambda^53 = 2 := by simpa using lambda_pow
  refine ⟨prime_root field_degree he, he, ?_⟩
  rw [gap_iff field_degree he i (by omega)]
  unfold Pivot
  omega

end Fermat553.UnitCert.Dyadic

namespace Fermat553.UnitCert.Dyadic
open Fermat553.C53 NumberField

/-- Specialization of the proposed universal statement to the curve field. -/
theorem not_generators :
    ¬ (∀ {b : 𝓞 K}, Prime b → b^53=2 → ∀ i : ℕ, i ≤ 26 →
        ∃ u : (𝓞 K)ˣ, Gap b i (u : 𝓞 K)) := by
  intro h
  obtain ⟨hp,he,hno⟩ := counterexample 23 (by decide) (by decide)
  exact hno (h hp he 23 (by decide))

theorem not_family_full :
    ¬ (∀ {b : 𝓞 K}, Prime b → b^53=2 → Fermat553.UnitCert.Family b 0 27 Code) := by
  intro h
  obtain ⟨hp,he,_⟩ := counterexample 23 (by decide) (by decide)
  exact no_low_family field_degree he (h hp he)

end Fermat553.UnitCert.Dyadic
