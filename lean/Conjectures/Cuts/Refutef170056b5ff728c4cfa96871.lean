import Mathlib

namespace Band

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

private def strike (b p : ℕ) : ℕ :=
  (((1 <<< (p * ((b - p * p) / p + 1))) - 1) / ((1 <<< p) - 1)) <<< (p * p)

private theorem strike_spec (b p i : ℕ) (hp : 0 < p) (hi : i < b) :
    (strike b p).testBit i = true ↔ p ≤ i.sqrt ∧ p ∣ i := by
  unfold strike
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,Nat.le_sqrt]
  refine and_congr_right fun hi' => ?_
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (lt_of_le_of_lt (Nat.sub_le_sub_right hi.le _) (Nat.lt_mul_div_succ _ hp)),
      Nat.dvd_sub_iff_left hi' (dvd_mul_right p p)]

private def composites (b : ℕ) : ℕ → ℕ
  | 0 => 3
  | n+1 =>
    let c := composites b n
    if c.testBit (n+2) then c else c ||| strike b (n+2)

private theorem composites_spec (b i n : ℕ) (hi : i < b) :
    (composites b n).testBit i = true ↔
      i < 2 ∨ ∃ p, p ≤ n+1 ∧ p ≤ i.sqrt ∧ p ∣ i ∧ 2 ≤ p := by
  induction n generalizing i with
  | zero =>
    have hthree : (3:ℕ) = 2^2-1 := by decide
    rw [composites,hthree,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact ⟨Or.inl, fun h => h.elim id (by rintro ⟨p,hp,_,_,h⟩;omega)⟩
  | succ n ih =>
    rw [composites]
    split
    · rename_i h
      rw [ih i hi]
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · rintro ⟨p,hp,hw⟩
        exact ⟨p,by omega,hw⟩
      · rintro ⟨p,hp,hle,hd,hp2⟩
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact ⟨p,by omega,hle,hd,hp2⟩
        have hlt := lt_of_le_of_lt (hle.trans (Nat.sqrt_le_self _)) hi
        obtain hbad|⟨q,hq,hqle,hqd,hq2⟩ := (ih _ hlt).mp h
        · omega
        · exact ⟨q,hq,(hqle.trans (Nat.sqrt_le_self _)).trans hle,dvd_trans hqd hd,hq2⟩
    · rw [Nat.testBit_or, Bool.or_eq_true,ih i hi, strike_spec b _ i (by omega) hi]
      constructor
      · rintro ((h|⟨p,hp,h⟩)|⟨hs,hd⟩)
        · exact Or.inl h
        · exact Or.inr ⟨p,by omega,h⟩
        · exact Or.inr ⟨n+2,le_rfl,hs,hd,by omega⟩
      · rintro (h|⟨p,hp,hs,hd,hp2⟩)
        · exact Or.inl (Or.inl h)
        rcases lt_or_eq_of_le hp with hp|rfl
        · exact Or.inl (Or.inr ⟨p,by omega,hs,hd,hp2⟩)
        · exact Or.inr ⟨hs,hd⟩

def primeMask (b : ℕ) : ℕ :=
  ((1 <<< b) - 1) ^^^ (composites b b.sqrt % (1 <<< b))

theorem is_prime (b i : ℕ) (hi : i < b) :
    (primeMask b).testBit i = true ↔ Nat.Prime i := by
  simp only [primeMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and, Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,composites_spec b i b.sqrt hi,Nat.prime_def_le_sqrt]
  constructor
  · intro h
    refine ⟨le_of_not_gt fun hlt => h (Or.inl hlt),?_⟩
    intro m hm hmi hd
    exact h (Or.inr ⟨m,by have := Nat.sqrt_le_sqrt hi.le;omega,hmi,hd,hm⟩)
  · rintro ⟨hi',h⟩ (hl|⟨p,_,hle,hd,hp⟩)
    · omega
    · exact h p hp hle hd

theorem primeMask_lt (b : ℕ) : primeMask b < 2^b := by
  by_contra! h
  obtain ⟨i,hi,he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [primeMask,Nat.shiftLeft_eq,Nat.testBit_xor,not_lt_of_ge hi] at he

end Band


namespace Band

private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * (488792/p + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 488792 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 131072) :
    (revProgression p).testBit i = true ↔ p ∣ 488792-i := by
  have he : i+(p-488792 % p)+(488792-i) = p*(488792/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 488792 p
    have := Nat.mod_lt 488792 hp
    omega
  have hd : p ∣ i+(p-488792 % p)+(488792-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad k ||| revProgression (k+2)

private theorem revBad_spec (k i : ℕ) (hi : i < 131072) :
    (revBad k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p ∣ 488792-i := by
  induction k with
  | zero =>
    simp only [revBad,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h1,h2,_⟩
    omega
  | succ k ih =>
    rw [revBad,Nat.testBit_or,Bool.or_eq_true,ih,revProgression_spec _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h1,h2,hd⟩|hd)
      · exact ⟨p,h1,by omega,hd⟩
      · exact ⟨k+2,by omega,le_rfl,hd⟩
    · rintro ⟨p,h1,h2,hd⟩
      rcases lt_or_eq_of_le h2 with h|rfl
      · exact Or.inl ⟨p,h1,by omega,hd⟩
      · exact Or.inr hd

def rev : ℕ := ((1 <<< 131072) - 1) ^^^ revBad 698

theorem rev_spec (i : ℕ) (hi : i < 131072) :
    rev.testBit i = true ↔ Nat.Prime (488792-i) := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      hi,decide_true,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,revBad_spec _ _ hi]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega,?_⟩
    intro p hp hq hd
    have hs := Nat.sqrt_le_sqrt (Nat.sub_le 488792 i)
    exact h ⟨p,hp,hq.trans (hs.trans (by exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))),hd⟩
  · rintro hp ⟨p,h1,h2,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

end Band

namespace Peel
def ok : ℕ → List ℕ → Bool
  | x, [] => x == 0
  | x, i :: l =>
    decide ((1 <<< i) ≤ x) && decide (x < (1 <<< (i+1))) &&
      ok (x % (1 <<< i)) l

theorem bits (x : ℕ) (l : List ℕ) (h : ok x l = true) :
    l.Pairwise (· > ·) ∧ ∀ i, i ∈ l ↔ x.testBit i = true := by
  induction l generalizing x with
  | nil => simp only [ok,beq_iff_eq] at h; simp [h,Nat.zero_testBit]
  | cons j l ih =>
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
    obtain ⟨⟨h1,h2⟩,h⟩ := h
    obtain ⟨hs,hm⟩ := ih _ h
    simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hm
    refine ⟨List.pairwise_cons.mpr ⟨fun i hi => ((hm i).mp hi).1,hs⟩,?_⟩
    intro i
    rw [List.mem_cons,hm]
    have top : x.testBit j = true := by
      obtain ⟨u,hu,ht⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h1
      rcases hu.eq_or_lt with rfl|hu
      · exact ht
      · have hh : x < 2 ^ u := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hu)
        simp [Nat.testBit_lt_two_pow hh] at ht
    constructor
    · rintro (rfl|⟨_,ht⟩)
      · exact top
      · exact ht
    · intro ht
      rcases lt_trichotomy i j with hl|he|hg
      · exact Or.inr ⟨hl,ht⟩
      · exact Or.inl he
      · have hh : x < 2 ^ i := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hg)
        simp [Nat.testBit_lt_two_pow hh] at ht
end Peel

namespace Peel
def pairs := Band.primeMask 131072 &&& Band.rev

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, x => (x % 16777216) :: unpack d (x >>> 24)

def pool : List ℕ := unpack 1194 0xd00002b0000670000970000b50001750001b70001cf0002770002830002a100035b0003970003f100041b0004cf0005170005290005950005d10005fb00062b00064900069d0006a30006cd0007090007db00084100089b0008e9000907000a63000a81000aab000abd000b11000b23000bf5000c31000cf1000dc9000dff000e2f000e6b000e95000e9b000ed10010390010a50011470011c50011ef00120d00121f0012370012c100132d0013c300157f0015bb0015cd0016150016bd0016db0017b90017f50018070018370018eb001915001945001981001a23001a6b001aad001ae3001b25001b4f001b7f001bf7001c4b001d41001d89001dc5001dd7001df5001e13001e3d001e6d001ec10020110020650020890020e30020fb0021af00221b00224b00227500228700230b0023530023830023ef0024430024670024cd0025810025bd0026290026650026cb0026dd00279d00285d0028d50029a70029e30029e9002a01002b3f002ba5002be7002c59002c77002db5002dc7002e03002e57002e93002ea5002f11002f29002f4d00305500306700319f0031db0032590032cb0032e900330700332b0033730033fd00346300348100354100358f00370300375d00378d0037ab0037d50038410038710038a70038d70039250039e5003a15003ab7003ae1003b9b003bb9003bd1003bf5003c0d003c4f003cf1003d03003f67003f79003ffd0040870040db0040f90041590041650041cb0042190042730043330043570043bd0043ed0043f900445300446500448300448f0044bf0045bb0045f700460900465d00467b00468d00471700474d0047cb00480100483d00486d0048970048e50049e1004a7d004b1f004b31004bb5004bdf004be5004bf1004c0f004c21004d6b004e2b004e79004e85004ecd004f75004f810050290050470050710050a10051070051250051a30051df00521b0052810052ab0053410053470053fb0054a90055510055e700562f0056ad0057610057b500580300581500585d00586f0058ff00594d0059d10059e3005a0d005a1f005a67005ad3005ae5005bb1005c1d005c47005c4d005cdd005d3d005dd3005deb005f35005f3b005f65005fa10060cd0060df00615700616f00629b0062ad0062dd0062fb00636d00637f0063d90063eb00640300649f00655f0065c500660700665b00668b0066970066b500670300673f00683b0068590068c50069df006a4b006a87006c19006c2b006c55006c5b006caf006cfd006db1006e17006fbb006fcd0070270070390070510070cf0070ed0071ad0071f50072550073810073ab0074410074890074a700758b00759d0075e500760f0076330076b70077050077590079690079930079cf007a65007aa1007b19007c1b007c93007ced007d1d007d8f007de9007e55007e61007ebb007f3900800b00802300804700808f0080d700814300821500823300824500826f0082f90083cb00844f0084f10085870085a500875b0087a90087c700881b00890b00891100894d008995008aa3008b09008bdb008be1008bff008c1d008c53008cdd008eab008ecf008f6500900700903100903700909d0090af00910300913300919900926b0092710092d70093010093430093f700943f00944b00946900950500959b0095e300961f0096310096a90096c10097870097930097a50097b10097c300982f00983b00986b0098bf0098e30098fb00993d0099cd009a0f009ac3009acf009b1d009b77009d27009ded009e17009e23009e5f009efb009f61009f91009fe500a10500a17d00a2bb00a35100a3b700a3e100a42300a44d00a4ef00a55b00a59700a5a300a60300a64b00a6ff00a79500a7fb00a82b00a85500a89700aa5900aa8300aaef00ab7300ab9d00abaf00ac1500acab00ace700aced00ad5300ad6500ada100ae6100ae8b00af0900af2700af3300af5d00b00500b0cb00b13100b15b00b17f00b21500b23f00b2b700b37d00b40d00b46700b48b00b4b500b5d500b5ff00b68300b79100b7c100b83900b8a500b8bd00b91d00b94700b9cb00b9ef00ba0700ba6100bac100bb0900bbed00bd1900bd4f00bd6100bd8b00bdbb00bdcd00be1500beb700bef900bf8900bfad00c0b500c0d300c10300c20500c22f00c27700c2a700c31300c34f00c36700c3d300c4cf00c56b00c57700c59500c69100c69700c7cf00c85300c9df00ca0900ca7500cb0500cb1700cb5300cbe900cd1500cd5100cde700ce8f00cea700cf7900cfb500cff100cff700d06900d14100d16b00d19500d32100d37500d3a500d43b00d45900d48300d48900d4c500d4e300d53700d54900d59700d62d00d6c300d7cb00d7fb00d82b00d86700d89100d8cd00da0500db4300db7300dc2700dc5100dc7b00dd3500dd5f00dde900de4f00de5b00de6100de9d00dfab00dfb700e10100e16d00e1c100e22d00e27500e31100e34d00e54b00e55700e6e900e6ef00e70d00e77f00e79100e83300e87500e8bd00e8db00ea1900eb3f00eb8100ec4d00ecd700ece900edf100ee0f00efb300f00100f02b00f06700f11b00f17b00f1a500f1b700f1ed00f26500f2b300f37300f40900f44b00f46300f47500f4ed00f50b00f66700f7e700f83500f84700f8cb00f8dd00f96d00f99d00f9cd00fa3f00fa9900fbc500fc9700fdc900fdf300fe0500ff2b00ff4901001b0100a50100c301015901016b0102370103390103f90104bf0104cb01065101070b01072901075301077d0107a10108730108af0108c701095d0109630109990109b7010ad7010b13010b5b010b79010ba9010bbb010cb7010cff010d23010d89010e49010f5701106b0110e301112b0111790112b10113590113ad01140701147f0115450115570115930115e70115f90116290116410116ad0116f501190501192301195f0119890119e9011abb011bc3011c77011ce3011d0d011d31011d67011db5011de5011e57011f59011fb3011fd101210f0121570121750121a501230d0123370123eb01240901241b0124750124ab0124b101250501254701256501271501279f0127b70127c901284d0129610129c7012ae7012aff012b23012b3b012bd1012c01012c49012cf1012dcf012e0b012e47012e77012eef012faf012fc101300f0130270130450131290131530131a10131dd0132670132af0132d90133330133390134350134830134bf0134d70135310135cd01363f0136ab01374d0137c501391501396f013b3d013bc1013c69013d83013e01013e97013f69013f87013fff01405301412b0141370141550141670142330142b101430b0143cb0144130144910145f90146f501470701474f014779014899014a2b014a97014ac1014b4b014b7b014be1014c11014cd1014cfb014db5014dcd014e1b014e2d014f53014fad01500d0150910150a30150c10150f701517501518d0151bd01520b0152d701540901543f0154510154d501557d0155b901561f01563d01564f01567f01568b0156bb01578701580501590101595b015997015aa5015aed015c0d015c79015cb5015ccd015d45015db1015e0b015f670161470161650161710162370162d901639901641701646b0164710164a70165f70166e10167050167110167b301680d01685b01686d0168fd0169030169b1016a59016a77016a95016b0d016c63016da1016e07016e73016ed9016f1b016f51016f6f0170530170bf01714f0171e50172990172d501735f01736b0173a70174bb0174e50175e101767d0176890176f50177b50177c70177df0178210178ed0179290179830179950179e3017aa3017aeb017b0f017b39017bbd017ca1017cdd017d19017dc1017deb017edb017ef9017ffb01807301815101823501828901830701833d0183970183bb01843f0184c301853b01857d0185f501861301863d0186a30187ed0188a7018901018955018985018af9018b29018bef018d09018ead018ebf018ed7018f2501900901909f0190f301911101930301937b0193e701942f0194e301952b0195df01960f01967b0196b70196ed01977701978301982b0198d30199270199930199a50199f90199ff019a0b019b9d019c8d019cb1019cdb019d17019d29019e91019ee5019f03019f21019f7b019fc901a07d01a13101a22d01a26f01a2f301a30501a3b901a3d101a4fd01a50f01a59301a62f01a70101a7af01a7fd01a8cf01a8f901a8ff01a95301a98f01aa3701aa6701aadf01ab6f01abcf01ad1301ad3101ad4301adeb01ae8d01ae9901aebd01af5f01afa701afe301afe901b02501b03101b12101b1b701b1c301b26b01b27d01b2a701b2c501b34f01b46901b47501b4a501b4d501b4ff01b56501b61901b68501b6a301b77501b7ed01b88301b93701b9bb01b9c101b9fd01ba0901ba5101babd01bb8301bbd701bc5501bceb01bd6f01bd9901bf3d01bf7901bfd301c0c301c0c901c19b01c1b301c26701c2c701c2e501c36901c48901c4b301c4dd01c4fb01c54901c5a301c62d01c67501c7fb01c8bb01cb0701cb2501cbcd01cbd901cc0301ccdb01cce701cd1101cdad01ce6101cf6901d01101d02f01d12b01d13101d15b01d33b01d36b01d44901d4f101d52701d58701d61d01d78501d7bb01d86f01d8bd01d8f901d95301d96501d9cb01dabb01daf701dc5f01dc6b01de5101dea501dee701def301df1d01df8901e04901e07901e1ed01e1f301e26b01e2e301e4db01e50b01e55901e62b01e63701e64901e81701e8ad01e95501e97f01e99101e9a901eac901eb2301ebe901ebf501ed0301ed0f01ed3f01ed8d01edd501ee2301ee8901eea701ef0d01ef1301efe501f11d01f25b01f27901f2c101f34b01f36301f4cb01f60901f63301f65701f67501f79b01f7ad01f82501f8a901f8cd01f92101f97b01f99f01f9bd01f9f901fb0101fb3101fc1501fc9901fcd501fd3b01fdd101fe1301fe4901fe4f01ff9901ffc301fff3

set_option maxRecDepth 12000 in
private theorem short : ok pairs pool = true := by decide +kernel

theorem beyond {i m : ℕ} (h : ¬i < m) : (Band.primeMask m).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (Band.primeMask_lt m)
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

theorem paired :
    pool.Nodup ∧ pool.toFinset =
      (Finset.range 131072).filter (fun p => p.Prime ∧ (488792-p).Prime) := by
  obtain ⟨hn,hm⟩ := bits pairs pool short
  refine ⟨hn.imp (fun h => ne_of_gt h),?_⟩
  ext i
  rw [List.mem_toFinset,hm,pairs,Nat.testBit_and,Bool.and_eq_true,
    Finset.mem_filter,Finset.mem_range]
  by_cases hi : i < 131072
  · rw [Band.is_prime _ _ hi,Band.rev_spec _ hi,and_iff_right hi]
  · simp [beyond hi,hi]
end Peel

namespace Conflict
def A : ℕ → Finset ℕ
  | 0 => {0,4,8,12}
  | 1 => {3,7}
  | 2 => {11,15}
  | _ => {6,10}

def hit (x j : ℕ) : ℕ := (∑ i ∈ A j, x / 2^i % 2) % 2

def fails (p : ℕ) : Bool := (List.range 4).any (fun j => hit (p/2) j != 1)

set_option maxRecDepth 12000 in
theorem checked : Peel.pool.all fails = true := by decide +kernel

theorem inside : ∀ i : Fin 4, A i.val ⊆ Finset.range 16 := by decide +kernel
theorem witness : ∀ i : Fin 4, hit 2121 i.val = 1 := by decide +kernel
end Conflict
open Conflict


theorem Conjectures.Cuts.Refutef170056b5ff728c4cfa96871 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let b := k-2
        let ok := fun x : ℕ => Nat.Prime (2*x+1) ∧ Nat.Prime (n-(2*x+1))
        let I := Finset.range b
        let bit := fun x i : ℕ => x / 2^i % 2
        ∀ A : ℕ → Finset ℕ, ∀ c : ℕ → ℕ,
          (∀ j : ℕ, j < b/4 → A j ⊆ I) →
          let sat := fun x : ℕ => ∀ j : ℕ, j < b/4 →
            (∑ i ∈ A j, bit x i) % 2 = c j
          (∃ y : ℕ, y < 2^b ∧ sat y) →
          ∃ x : ℕ, x < 2^b ∧ sat x ∧ ok x) := by
  intro h
  have hi : ∀ j : ℕ, j < 4 → A j ⊆ Finset.range 16 := fun j hj => inside ⟨j,hj⟩
  have hw : ∀ j : ℕ, j < 4 → hit 2121 j = 1 := fun j hj => witness ⟨j,hj⟩
  obtain ⟨x,hx,hs,hp,hq⟩ := h 18 (by decide) 488792 (by decide) (by decide)
    ⟨244396,rfl⟩ A (fun _ => 1) hi ⟨2121,by decide,hw⟩
  change x < 65536 at hx
  have hm : 2*x+1 ∈ Peel.pool := by
    rw [← List.mem_toFinset, Peel.paired.2, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega,hp,hq⟩
  have bad := List.all_eq_true.mp checked _ hm
  obtain ⟨j,hj,hn⟩ := List.any_eq_true.mp bad
  rw [show (2*x+1)/2 = x by omega] at hn
  exact (bne_iff_ne.mp hn) (hs j (List.mem_range.mp hj))
