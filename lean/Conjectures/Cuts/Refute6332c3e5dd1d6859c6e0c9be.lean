import Mathlib

-- Sieve, pair enumeration and block counts adapted from nuittk's
-- Conjectures.Cuts.Refute24e60690b147826127e2c34f (GN16).
namespace Crossing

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
open Finset

private theorem low_bits (x g : ℕ) :
    x % (2 ^ g) = ∑ i ∈ range g, if x.testBit i then 2 ^ i else 0 := by
  induction g with
  | zero => simp [Nat.mod_one]
  | succ g ih =>
    rw [pow_succ, Nat.mod_mul, sum_range_succ, ih]
    by_cases h : x.testBit g = true
    · have hh : x / 2^g % 2 = 1 := by
        rw [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [hh,h]
    · have hh : x / 2^g % 2 ≠ 1 := by
        rw [ne_eq,Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two_pow, zero_add]
        exact h
      simp [show x / 2^g % 2 = 0 by omega,h]

private def lane (g r : ℕ) : ℕ :=
  (((1 <<< (11 * (g/11+1))) - 1) / 2047) <<< r

private theorem lane_spec {g i r : ℕ} (hi : i < g) (hr : r < 11) :
    (lane g r).testBit i = true ↔ i % 11 = r := by
  have hb : i-r < 11 * (g/11+1) := by omega
  unfold lane
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul]
  change r ≤ i ∧ ((2 ^ (11 * (g/11+1)) - 1) / (2^11-1)).testBit (i-r) = true ↔ _
  rw [maskBits _ _ _ (by decide) hb, Nat.dvd_iff_mod_eq_zero]
  omega

private def laneSum (x g r : ℕ) : ℕ :=
  (((x &&& lane g r) % (1 <<< g)) <<< (11-r)) % 2047

private theorem laneSum_spec (x g r : ℕ) (hg : g < 2047) (hr : r < 11) :
    laneSum x g r =
      ∑ i ∈ range g, if x.testBit i = true ∧ i % 11 = r then 1 else 0 := by
  have hu : (∑ i ∈ range g, if x.testBit i = true ∧ i % 11 = r then 1 else 0 : ℕ) < 2047 := by
    rw [sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt ((card_filter_le _ _).trans_eq (card_range g)) hg
  unfold laneSum
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,one_mul, low_bits,Finset.sum_mul]
  refine Eq.trans ?_ (Nat.mod_eq_of_lt hu)
  apply Nat.ModEq.sum
  intro i hi
  simp only [Nat.testBit_and,Bool.and_eq_true,lane_spec (mem_range.mp hi) hr]
  split
  · rename_i h
    rw [← pow_add]
    obtain ⟨q,hq⟩ : 11 ∣ i+(11-r) := by omega
    rw [hq, pow_mul]
    simpa only [one_pow] using (show 2^11 ≡ 1 [MOD 2047] by decide).pow q
  · rw [zero_mul]

def numBitsAux (x g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => numBitsAux x g r + laneSum x g r

theorem numBits_spec (x g : ℕ) (hg : g < 2047) :
    numBitsAux x g 11 =
      ∑ i ∈ range g, if x.testBit i then 1 else 0 := by
  have ha (r : ℕ) : numBitsAux x g r = ∑ j ∈ range r, laneSum x g j := by
    induction r with
    | zero => simp [numBitsAux]
    | succ r ih => rw [numBitsAux,ih,sum_range_succ]
  rw [ha]
  calc
    _ = ∑ r ∈ range 11, ∑ i ∈ range g,
          if x.testBit i = true ∧ i % 11 = r then 1 else 0 :=
      sum_congr rfl (fun r hr => laneSum_spec _ _ _ hg (mem_range.mp hr))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : x.testBit i = true
      · simp [hi, Nat.mod_lt i (by decide : 0 < 11)]
      · simp [hi]

end Band


namespace Band

private def revProgression (p : ℕ) : ℕ :=
  (((1 <<< (p * (519052/p + 1))) - 1) / ((1 <<< p) - 1)) >>> (p - 519052 % p)

private theorem revProgression_spec (p i : ℕ) (hp : 0 < p) (hi : i < 259526) :
    (revProgression p).testBit i = true ↔ p ∣ 519052-i := by
  have he : i+(p-519052 % p)+(519052-i) = p*(519052/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div 519052 p
    have := Nat.mod_lt 519052 hp
    omega
  have hd : p ∣ i+(p-519052 % p)+(519052-i) := he.symm ▸ dvd_mul_right p _
  simp only [revProgression,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  rw [maskBits _ _ _ hp (by omega),Nat.add_comm _ i]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def revBad : ℕ → ℕ
  | 0 => 0
  | k+1 => revBad k ||| revProgression (k+2)

private theorem revBad_spec (k i : ℕ) (hi : i < 259526) :
    (revBad k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p ≤ k+1 ∧ p ∣ 519052-i := by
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

def rev : ℕ := ((1 <<< 259526) - 1) ^^^ revBad 720

theorem rev_spec (i : ℕ) (hi : i < 259526) :
    rev.testBit i = true ↔ Nat.Prime (519052-i) := by
  simp only [rev,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      hi,decide_true,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,revBad_spec _ _ hi]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega,?_⟩
    intro p hp hq hd
    have hs := Nat.sqrt_le_sqrt (Nat.sub_le 519052 i)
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
def pairs := Band.primeMask 259526 &&& Band.rev

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, x => (x % 16777216) :: unpack d (x >>> 24)

def pool : List ℕ := unpack 2323 0x0000290000470000ef0000fb0001250001370001610001af0001fd0002810002f90003710003a10003b900042500044f00047f0004cd00052700059900059f0005c90005db00061100062300062f0006ad00071300071f00076d0007b50007bb00085d0008a500092300092f00095f0009890009e3000a3d000a85000aa9000af1000b03000b1b000bb7000c0b000c77000c89000d1f000d2b000d3d000d55000dcd000e27000e57000e75000eed0010730010850010a30010bb0011390011810011ab00124100125300136d00138b0013af0013bb0014210014330014b70014d500158f0015c500164f00166d0016970016b50016d90016f700177b0017a50017f300183b0018a70018f5001949001979001a3f001a93001b2f001b83001c19001cb5001d69001da5001ddb001e0b001e95001ea1001ecb001edd001f67001faf0020b10021350021dd0022250022310022730022910022f70023030023d50023f900245f00249b0024cb0024f50025070025430025970025d90026c900275f00276b00279500279b0027a70027e300280d0028670028970028c1002969002975002a1d002ac5002ae3002bcd002beb002c09002c93002d1d002d65002da1002e7f002e9d002ea3002ecd002f75002fed0030230030bf00317300317f0031a900332f0033ad0033b900348b0035b700365900374f0038210038990038ff00396b0039950039a10039bf0039ef0039fb003aeb003b45003b81003bc3003c53003cbf003cd1003d0d003d37003d43003d85003dbb003edb003f5f003fdd0040250040a90040f70041e70042230042cb00432500434f0043a90043b50043c70043f10044510045050046010046c70046d30046df00470f0047870047990047b10048a100491f00492b0049730049d3004a81004a87004bad004bb3004bbf004bcb004c67004c73004ccd004d81004dc9004dcf004e5f004ea1004efb004f19004f25004faf004fd90051e30052430052610052bb0052e500534b00535d0053ab0053f30054c50054d100550d00557900559700567500574d0057c500580d00582b0058550058b50058d30058f100594b0059bd005a3b005a77005aa1005aef005b2b005c09005c33005c6f005d17005dad005e31005e73005e8b005f09005f27005f5d005f7b005fd500602300605f00606b00615b0061f10062210062ff00634100637d0063f50064f100653900653f00654b00655700659300661d0066d10067190067370067790067850067c10068870068b1006971006a2b006b9f006c7d006c83006c8f006ccb006cf5006e7b006e9f006ef9006f11006f4d006f8f006f9b006fd70070e500711500715d0071690071870072110072b30072d700733d0073850073df00741b00743900745d0074b100756b0075770076550076730076850076f100774b0077810077cf0077f90078530078a10079070079670079f7007a1b007a57007b5f007c19007ce5007d03007db7007dd5007e71007e7d007e9b007f31007f5b007f6100800300803f0080a50080e70081050082fd00835d00836900843b0084ef0085eb0085fd00860f00863900868700873500877700883700889100890900891b0089cf0089db008a35008a5f008b91008bbb008bd9008bf7008d5f008da7008dc5008dcb008df5008e25008ec7008f15008f2d008fc9008fd500904100909500909b0092030092570092f300930b0093dd0093ef00959f0095b100968f0096cb00970d0097370097430098510098c90098f9009917009947009a55009a8b009ac7009b8d009bb7009c23009cd7009d31009d5b009d61009e51009e6f009f05009f95009fb300a05b00a0e500a0fd00a10f00a11b00a1a500a22900a2c500a31f00a37300a3af00a45700a49300a4ed00a53500a53b00a5dd00a5e900a62500a6bb00a6c100a6cd00a71500a80500a94300a98b00aa1500aa8100aac900ab0500aba700abb900ac4f00ac6100acf100ad5d00adc300ade700ae0500aec500aef500af6d00affd00b08700b0cf00b11100b1bf00b1dd00b21f00b24900b30900b34500b4dd00b5af00b66f00b69f00b72900b73500b74700b7f500b81300b81900b8c700b91500b96300b99900b9b700ba5300bae300bb4f00bb5b00bbf700bc5d00bcd500bcff00bd5900bd9b00bdb300bdef00bea900bf8700c03b00c13700c17300c1cd00c29300c29f00c36500c39500c3e900c3ef00c43700c47300c49d00c4eb00c51b00c56f00c73100c82700c8b700c8db00c90500c92f00c94100c97d00ca0700ca7f00ca9d00cad900cb0300cc4d00cc9b00ccd100cdf100ce2100ceed00cfef00d03d00d0c100d18100d1ff00d28300d2fb00d32b00d35500d3eb00d42700d4b100d4e700d5f500d64300d66100d6c700d70900d72700d73f00d77b00d7bd00d84d00d88f00d8e900d8f500d94300d9b500da3f00da8d00db2300db6b00dc0d00dc4900dd3900dded00de5900df1f00df2b00df6700dfa300e04500e12900e17700e21900e2bb00e2cd00e2d900e36300e40b00e47100e4e900e53700e58b00e66300e6f300e83100e91500e93300ea7d00eab900eb0100ebdf00ebfd00ec5d00ec6900ed1100ed2f00ee7300ef2700ef4500efc300efe100f03500f08f00f0bf00f15500f20900f23300f25700f2b100f2db00f45500f47f00f50300f56300f5b700f63500f65300f69b00f7f100f82100f8ab00f8b700f8e700f8ff00f91100f9b900fa1300fa6d00fb7500fc5900fd5500fd8500fe6900ff6500ff710101330101ed0102830102ad0102bf0102f50103e50105230105e301070f0107ab0107b701087d0108a7010967010a4b010a75010b89010c1f010c3d010ccd010d1b010efb010f0d010f37010fd90110150110b101110b01114701117101122501123701124f0114c501150101154301157f01159d01165d0116f301173b01181301183d01186d0118c70118fd01193f0119a50119e1011b37011bf1011c0f011ccf011cdb011d53011da1011ddd011e91011ecd011ed9011f51011f7501205f01209b0120e90121250121430121730121af0121cd0121eb01228d0122ab01237101240701241301245b01247901276d0127a30127a901282d0128d501292f01293b0129fb012a01012ac1012bbd012bed012c47012c71012c8f012cbf012d19012d9d012e1b012eb1012f05012f17012fe901307f0130af0130d901317b0132050132410132ad01333d0133790133c701342d0134c30134ff01351d01357d01358901365b0136850136c70136e501370f0138110138ef013919013a2d013b0b013bb3013bd1013c0d013c7f013d33013d51013d81013d93013dcf013ddb013df9013e65013e7d013e8f013f19013f25013f6d013feb0140990140db0140f301414101426101428b0142b501436f0145490145c70146030147a10147b30147d101482b0148790148a30148af0148d30148fd01490f014a47014b49014c75014c81014cc9014ebb014ee5014f15014f21014fe70150350150a701522101522d0152a50152c90152f30153d101544f01546d0154b50154d30154fd01551b01553f0155f301564701564d0156770156830157190157670157c10158690158930158b10158ed01598f0159b3015ad9015c23015c41015cad015d31015d9d015e03015f230160f701616901621101627d0162b30162c501638b0164030164390165290165890165ef0166190166a30167690167930167cf01681d0169490169fd016a1b016af9016bb9016c37016c43016cbb016d3f016d7b016d8d016dbd016e17016e41016f6101708701715f0171f501723d0172a90172e50172f101735701741d01742901746b0174ef01753d01758501763901764b0176810178070178250178af0178df0179db017a35017a8f017ab9017add017d2f017e4f017e7f017e8b017eb5017f4b01801101804101809501809b01810d01816d0181970181a90182cf0182ed01832f01833b0183b30184490185270185b10186290187490187d90187f701888d0188cf01895f0189f5018a4f018a91018a9d018af7018b3f018b9f018bd5018c35018cb9018cc5018d31018d6d018df7018e03018e33018e4b018f3b018fd701908b0190970190c10190d30190fd0191690193df0193f10193fd01946901949f0194db0195ef01962b0196370196550196bb0197330197b10197cf0198410198650198bf01991301997f019991019a27019a6f019ad5019b35019b7d019df3019dff019e23019e77019e7d019fc101a16b01a1e301a20d01a21901a2eb01a30901a32d01a3b101a45301a45901a4dd01a5af01a5cd01a5eb01a60901a6c901a6e701a70501a77101a7f501a91501a95101a99f01aa9b01aaad01ac1501ac3301ac5d01ac6901ace101ae3101ae6701af0301afed01b07701b10101b11f01b14901b25701b29f01b2a501b34701b3dd01b47301b4a301b4d901b67101b71301b7bb01b83301b89f01b95301b98f01b9a701b9c501ba0701ba2501bad301bb2d01bc7701bcf501bd2b01bd7901bda301be1b01be5d01bfef01c03701c04901c13901c1cf01c1db01c21701c28301c32b01c36101c39d01c42701c43301c46301c52901c5dd01c5e901c6f701c74501c7c901c83501c8f501c91f01c94f01c9c701c9f701ca2101cb9b01cba701cbe301cc0d01cc3101cc5b01ce6501ce8901cedd01cf0101cf2b01cf8501cfd301d07501d11d01d13b01d1fb01d21901d24301d39301d3db01d40501d41701d47101d4ad01d4b901d5a901d5e501d63301d63f01d66f01d6b701d78901d7ad01d7cb01d80101d8b501d8bb01da2301dad701dba301dcb701dcd501dce101dcf301dd6b01de6701de7901def101df7501df8101dfe101e10701e14301e1af01e2c901e35301e38f01e3ad01e3d701e40701e42501e44f01e4d901e61101e67101e6e301e76d01e77901e83301e84b01e88701e97701e99b01e9ef01ea0101ea1f01eac701ead301eae501eb3901ecdd01ed6701eef901eeff01ef7701ef8301f0bb01f14501f18d01f27101f2a101f2bf01f3eb01f41501f42101f46301f49f01f4c901f58f01f62501f65b01f69701f6b501f75d01f7ab01f7b701f7c901f97901f9b501f9d301fa0301fa8701fad501fba101fc4901fcd301fd4b01fddb01fdf901fe5901ff1902008d0200e70201ad0201d702027f0202bb0202c70203090203330203810203db0204e902060f02065102068d0206e102071d0207950207f502087902090f0209690209750209b70209c3020a11020a29020add020b97020cbd020d47020e0d020e61020efd020fb1020fbd0210a102113702116d0211a90211c70212330212db0213c50214970214d30214e502150f02153f02155d02156f02166b0216b90216f502171302171f02185702187b0218b102190b02192f0219a10219a7021a67021b39021b75021b9f021be1021c53021ca1021cdd021d49021d67021d85021e45021e6f021eab021f71021fbf021fe90220250220f702216302218d0221bd02234f02235b02237f02243302245d02248702250502253b02260d0226f102277b0227990227a50227cf02283b0228c50228e30229c1022a09022acf022b83022c55022c85022cfd022ddb022fbb02307b02308102309f0230f902315f0232c702332d02334b0233ab0233b70233c30233ff02341d0234b90234e302353d02354f02355b02362d0236570236930236d50237290237ef0238b502392702392d02399f023a71023b25023b49023bf7023c51023cb1023ccf023cf9023de9023e55023eeb023f09023f15023f99023fdb02402f0241310243d702457502457b0245c30245d50245e10245ff02464d0246a70247910248390248ff024965024995024b33024b81024bc9024cfb024d61024e7b024e81024f5302513f0251c302522f02527702538b0253d30254930254cf02552f0257090257b10257db02580b0258290258770258950259d9025ac9025b29025bfb025e53025e9b025ec5025f6d025fe502602d02604b0260870260f30262a902630302634b0263b10263cf0263f30263ff02642f02644d02652b0265790265b50265cd0265fd02664502664b0267830267ef02682b0268910269ed0269f9026a17026a5f026b7f026c27026d05026e9d026ec7026f03026f0f026f5102701d02709b02713102714902714f02723f0272e10273290273e30273ef02743d0276530276b30277070277eb0278510278810278b10279050279470279ad027a37027a55027aa9027b33027be7027c41027d7f027d8b027e51027e99027f5902800102801302808b0281570281d502820b0282770282a10283790284e10285290285350285710286490286af02875702885f02888f028919028a8d028aab028ae7028af3028b2f028b7d028ba7028bd7028c07028c43028c61028ca9028d51028f1f028f4f028fc102905d02908702909902914702914d0291590291830291a102922b0292970292b50293630293bd02943b0294590294dd02952b02957f0296330296510296b10296ed0297bf0297d702984f02989d0298e5029a71029a89029b3d029b5b029c99029cab029cc3029cf3029d1d029d89029dd1029de3029e13029e79029f4b029f5d029f93029fe102a01102a0e302a11902a12b02a22702a24b02a2b102a31d02a35302a3ad02a3ef02a42b02a47f02a4c102a5bd02a60502a6ad02a75502a83f02a8db02a94d02a95f02a9e902aa0702aaa902aae502aba502ac7d02ad1f02ad2b02ad6702ad8502ada302ae3902aeed02aef302af6b02af7702afbf02afd102affb02b01902b08502b14b02b19302b24702b27102b2b302b2d102b31902b33702b3cd02b41502b45702b4ab02b70902b85302b8e302b92502b98b02b9a902b9d302baf302bb1d02bb4d02bc0d02bcb502bcc102be6502bf0d02bf5502c0f902c19502c1fb02c22502c31b02c3c902c3cf02c43502c47102c51302c5eb02c5f702c6ab02c76b02c77d02c80702c8b502c8d902c8f702c91502c92102ca0502ca1d02caef02cc5702cc5d02cca502ccb102cd2902ce4902cea302cedf02ceeb02cfc302d05902d0bf02d0ef02d13702d14902d17f02d19102d19d02d2bd02d2e702d32302d45502d4af02d56f02d59902d5db02d65f02d6a702d70702d72502d86f02d8d502d91d02d97702d9f502daa302db1b02db2d02db4b02dbe102dc4702dd0d02dd6702dd9102de7502df6502df8f02dfad02dfd102e04302e0cd02e11502e24702e25302e34302e3cd02e52f02e59b02e5e902e6a902e73f02e77b02e89502e8f502e93102ea7b02ebdd02ec4902ec5b02ed3902ee1d02ee3502ee7102ee9502f06302f0e702f14102f28b02f30302f31502f36302f4a702f4d702f54f02f61502f70502f8a302f8fd02f94b02f97502f99302fb0d02fb1902fb4902fbfd02fce102fd5902fdcb02fe5502fe6102feaf02ff570300230302990303410303e903044f03046d0304c703051503073d03075b0308690308b10308b70308f303093b0309ef030a79030acd030ad3030b9f030c3b030d43030deb030e9f030ebd030f23030f83030fa103104303108b03109d0310bb03124103128f0312ad0312b903137f0313b50313e50314030314990314a503152f03154103154d0316790316a30316f10317750317a50317b70317ff03186b0319f1031a2d031a57031a75031ac3031b0b031b47031b8f031bfb031c61031cc1031d8d031e29031e47031ead031edd031f37031ff703207b0320e703212f0321a703224f0322790322970323990323c30324c503250103252b0325490325c10325c703260f0326990326a50326cf03272f03273b03276b0327bf0327e30328670328b50329ed032a0b032a53032a83032bfd032c45032c51032cf9032d5f032dbf032e19032e6d032e73032ecd032f21032f630330410330a70330e30331310331e503328d0333890334850334b50334c103366503371f0337490337730337970337df0337eb0338690338f903391d033977033a0d033a73033abb033aeb033bb1033bdb033bed033c83033d13033e51033e5d033e63033e99033f6b033fa7033fe903401f03402503407f0340d30341210341c903426b0342890342d103433d03434903440f03444b0345e303460d0347630348d10349a30349af034a81034ac9034b65034bd7034c55034c73034d09034d33034df9034e41034e4d034ecb034ed70351410351d703522b03525b03528503537b03555b0356c30357530357b30357cb0357ef0358070358910358d90358eb035a29035abf035ae9035b31035cc9035cd5035d05035d35035e25035ea9035f5d035fe7035ff30360230360d10360e303611f03616d0362c303634d0364670364730364b50364fd03654503663503663b0366770366e903677f0367af0368330368f9036a25036b81036c23036ca7036cf5036d4f036d9d036dbb036dc7036df7036e99036ee1036eff036fc503705b0370970370e503712103714b03722f03744b0374930374cf0375d10376370377090377510377930378230378a10378cb0378e903791903796d037a6f037bf5037c1f037ca9037ce5037d03037e05037e2f037f3d037f4f0380210380cf0380d50380ed0381470381890381a703823d0382730382af0382eb0383450383e10384650385070385250385c10385cd0385d90386570386db03876503884f03887f0389270389d5038a71038a8f038bf1038bf7038c33038d2f038d95038e6d038f3f038fcf0391850391d303922d0392630392ff0393350393530393dd0394850394bb03952703953903956303958d0395cf03965303971903981503995f03997103998f039abb039b33039b5d039ce3039d0d039d6d039db5039dc1039e93039f5903a07903a19303a1c303a21703a26503a36703a37f03a4ed03a50503a56503a58f03a6a903a85303a8a703a8d703a8e903a90103a90703a93d03aa2d03aa4b03aa5103ab6b03ab7703ab7d03aba703ac1303ae1103ae6b03aed103af9703b00f03b08103b0db03b13b03b26103b31503b39f03b3ab03b3f903b42903b47d03b54303b62703b66f03b6c903b70503b71103b71703b74103b88b03b97b03b98d03b99903b9e703ba4d03ba5903bbd303bbdf03bc2d03bc9903bd2903bdb303be1f03bea303befd03bfed03c00b03c01703c16703c19d03c34703c37103c39b03c41303c5b703c5c903c68903c70103c73103c7f703c80303c85103c88703c92303c9a703c9e303ca1f03cadf03cb2103cb9303cbb103cbcf03cbed03cc1d03cc4d03cc9503cddf03cdf103cebd03cec303cf3b03cfe903d00703d03703d08503d09d03d0d903d13903d22903d35503d3af03d3d903d3e503d42703d47b03d51703d55303d57d03d65b03d66d03d6e503d6f703d70f03d8ef03d98503d9b503da0303da2103dae103db5903dbc503dbdd03dbe303dc2b03dc7903dd9f03dda503ddf903ddff03de2903dea103df7303dfcd03e10503e2eb03e30903e33f03e36f03e39903e41103e42f03e4e903e56103e5d303e69903e6a503e75f03e76b03e77d03e7b303e7f503e8a903e8c703e93903e9d503e9f303ea1d03ea9503ead103eb1f03eb8503eba303ebeb03ec2d03ec4503ec9303ed3b03edb303edd103efbd03efc903f03503f05303f07d03f0fb03f11903f18b03f20303f20903f23303f39b03f48b03f49d03f4c703f55d

set_option maxRecDepth 12000 in
private theorem short : ok pairs pool = true := by decide +kernel

theorem beyond {i m : ℕ} (h : ¬i < m) : (Band.primeMask m).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (Band.primeMask_lt m)
    (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))

theorem paired :
    pool.Nodup ∧ pool.toFinset =
      (Finset.range 259526).filter (fun p => p.Prime ∧ (519052-p).Prime) := by
  obtain ⟨hn,hm⟩ := bits pairs pool short
  refine ⟨hn.imp (fun h => ne_of_gt h),?_⟩
  ext i
  rw [List.mem_toFinset,hm,pairs,Nat.testBit_and,Bool.and_eq_true,
    Finset.mem_filter,Finset.mem_range]
  by_cases hi : i < 259526
  · rw [Band.is_prime _ _ hi,Band.rev_spec _ hi,and_iff_right hi]
  · simp [beyond hi,hi]
end Peel


namespace Addr

def cnt (m l d : ℕ) : ℕ := Band.numBitsAux ((m >>> l) % (1 <<< d)) d 11
def read (t i : ℕ) := (t >>> (20*i)) % 1048576
def fast (m t x : ℕ) :=
  read t ((x+1)/1024) + cnt m (1024*((x+1)/1024)) ((x+1) % 1024)

theorem spec (n t : ℕ) (_hh : n ≤ 2100000) (h0 : read t 0 = 0)
    (ht : ∀ i : Fin (n/1024),
      read t (i.val+1) = read t i.val + cnt (Band.primeMask n) (1024*i.val) 1024)
    (x : ℕ) (hx : x < n) :
    fast (Band.primeMask n) t x = ((Finset.range (x+1)).filter Nat.Prime).card := by
  let bit := fun i : ℕ => if (Band.primeMask n).testBit i then (1:ℕ) else 0
  let tot := fun r : ℕ => ∑ i ∈ Finset.range r, bit i
  have step (l d : ℕ) (hdn : d ≤ 1024) (hd : l + d ≤ n) :
      tot (l+d) = tot l + cnt (Band.primeMask n) l d := by
    unfold tot cnt
    rw [Finset.sum_range_add, Band.numBits_spec _ _ (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [bit,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]
  have block (i : ℕ) (hi : i ≤ n/1024) : read t i = tot (1024*i) := by
    induction i with
    | zero => simp [h0,tot]
    | succ i ih =>
      have he := ht ⟨i,by omega⟩
      change read t (i+1) = read t i + cnt (Band.primeMask n) (1024*i) 1024 at he
      rw [he,ih (by omega),Nat.mul_succ,step _ _ (by omega) (by omega)]
  rw [fast, block _ (by omega), ← step _ _ (by omega) (by omega),
      show 1024*((x+1)/1024)+(x+1) % 1024 = x+1 by omega]
  unfold tot bit
  rw [Finset.sum_boole,Nat.cast_id]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  by_cases hi : i < x + 1
  · rw [Band.is_prime _ _ (by omega)]
  · simp [hi]

end Addr

namespace Addr
def tab : ℕ := 0x0a7a70a7510a6f90a6b20a6640a6160a5cd0a57a0a5300a4e00a4940a44a0a3ff0a3a60a3590a3110a2ca0a27c0a22f0a1d80a18d0a13f0a0f20a09b0a04b09ffb09fb309f6309f1409ec709e6e09e1f09dd609d9709d4809cf609cac09c5a09c0d09bb909b7009b2809acb09a7c09a28099e10998f09937098ef0989909844097fd097ab097580970a096c1096740962e095e00959b0954b094fb094a90945c0941a093cd0937d09324092d7092910924a091ff091b10915e09106090b7090640901308fc908f8308f3708ee508e8d08e3f08de908d9708d4808cec08ca508c5508c0b08bc008b6d08b1b08acb08a8208a35089e00898d0893f088f4088a00884b0880a087b50876608713086c30866e08624085d60858f0853f084f4084a9084620840f083be0836f08321082da0828808237081db0818b08136080e3080910804c07ffd07fab07f5b07f0807ebd07e6e07e2307dce07d8607d3707ce907c8c07c3e07bed07b9f07b5907b0907ac707a7807a25079d6079830792e078e40788e0784507801077a80775707710076c10766d0761a075c80757707526074d50748407434073e00739307340072ee0729f07251071fd071b70716807114070c1070710702506fd006f8206f3206ee006e8e06e3f06de906d9906d4206cf306ca506c5206c0306bae06b5806b0106aab06a5706a0e069b70696306913068c40687506825067dc0678706738066de0668806637065e6065900653f064f4064a80645406407063b40636e0631d062cd0627806220061d50618d06141060ec060990604b05ff405f9d05f4d05efe05eb005e6205e0b05db805d6e05d2105ccb05c7805c2505bd505b7505b2405acf05a8005a27059d80598d0593d058ed0589605847057fd057a30575605704056b40565a0560f055be0556305510054bf0546d05417053c60536f05318052c7052750521e051d20518605133050e5050980504804ffc04f9b04f4004eee04e9e04e4b04df804da404d5504cfd04cac04c5504bfd04baa04b5a04b0d04aba04a6504a1e049c90496e04916048c00486704812047bf0476d0471d046c60467604625045d50457d04528044d70448004431043d90438204330042df042880423a041e50418704132040d9040870403103fe503f8803f2d03ee103e8303e3503de303d8e03d3603ce103c8703c3003be603b8f03b3f03aee03a9703a43039f30399e03946038f1038a103847037f7037a20374f036f80369e03646035ef035900353f034ea0348c0343c033e90339c03345032e80328d0323d031e9031880312d030db030890302d02fdb02f8302f2f02ed302e7c02e2802dd102d7902d2202cc602c6b02c1202bbc02b6602b0d02ab202a5e02a09029b20295902903028b002854027fc027a70274e026f30269e0264d025ec025920253d024df0248d02437023dc0237f02328022c30226c02217021b60216402105020ab0205501ffb01fa701f4901eeb01e9001e3501de101d7e01d2901ccb01c7101c1601bb701b5701afa01aa401a4e019ec0198e01935018db0187e01823017ce0177301714016b60164f015f00159001538014db0147701420013bb0135c012fa0129f01246011e70118f01127010c0010650100200fa600f4400ee000e8400e2300db800d5600cf200c9500c3400bc800b6600b0200aa500a3a009d50096d009080089d0083e007d20076c00702006910062c005bd00552004e600476004040039400321002ad00234001b700135000ac00000
def mask := Band.primeMask 519053
def rank (p : ℕ) := fast mask tab p % 40
def points := Peel.pool.filter (fun p => 5 ≤ p)

set_option maxRecDepth 12000 in
theorem counts : ∀ i : Fin (519053/1024), read tab (i.val+1) =
    read tab i.val + cnt mask (1024*i.val) 1024 := by decide +kernel


def safe (x y : ℕ) : Bool := ((0x4000000000400000000020000000002000000000400000000080000000004000000000400000000020000000001000000000200000000010000000002000000002400000000d400000000080000000200000000010000000002000000000000000000c800000003300000000400000000020000000004000000001400000000280000000840000000178000000010000000002000000000200000000040000000008000000000800000000040000000002000000000100000000008000000000400000000 : ℕ) >>> (40*x+y)) % 2 == 0
def X (i : ℕ) := ((0x279a59238a181f79d71b6996196996585d65544d24934d249140f38d38d30b2cb2cc2ca2481c61440c2040 : ℕ) >>> (6*i)) % 64
def Y (i : ℕ) := ((0xa28924a2ca28920920928a2cc34e3d04504524d45565d865a65a69b71d79f8218a39249659a79e69648e2 : ℕ) >>> (6*i)) % 64

set_option maxRecDepth 20000 in
theorem missing : points.all (fun p => safe (rank p) (rank (519052-p))) = true := by
  decide +kernel

def splits := (Finset.range 259526).filter (fun p => 5 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (519052-p))
def coord (p : ℕ) := ((Finset.range (p+1)).filter Nat.Prime).card % 40
def grid := splits.image (fun p => (coord p,coord (519052-p)))

theorem small (p : ℕ) (hp : p < 519053) : rank p = coord p := by
  unfold rank mask coord
  rw [spec 519053 tab (by decide) (by decide +kernel) counts _ hp]

theorem safeGrid (x y : ℕ) (h : (x,y) ∈ grid) : safe x y = true := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
  obtain ⟨hlt,h5,ha,hb⟩ := Finset.mem_filter.mp hp
  have hm : p ∈ points := by
    rw [points,List.mem_filter,decide_eq_true_eq,← List.mem_toFinset,Peel.paired.2]
    exact ⟨Finset.mem_filter.mpr ⟨hlt,ha,hb⟩,h5⟩
  have hlt' := Finset.mem_range.mp hlt
  have h' : safe (rank p) (rank (519052-p)) = true := List.all_eq_true.mp missing p hm
  rw [small _ (by omega), small _ (by omega)] at h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact h'

theorem bounds : ∀ i : Fin 57, X i.val < 40 ∧ Y i.val < 40 := by decide +kernel
theorem steps : ∀ i : Fin 56, Nat.dist (X i.val) (X (i.val+1)) ≤ 1 ∧
    Nat.dist (Y i.val) (Y (i.val+1)) ≤ 1 := by decide +kernel
theorem visits : ∀ i : Fin 57, safe (X i.val) (Y i.val) = true → i.val = 32 ∨ i.val = 36 := by
  decide +kernel

theorem toll : ((Finset.range 57).filter (fun i => (X i,Y i) ∈ grid)).card ≤ 2 := by
  have sub : (Finset.range 57).filter (fun i => (X i,Y i) ∈ grid) ⊆ ({32,36} : Finset ℕ) := by
    intro i hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_insert,Finset.mem_singleton]
    exact visits ⟨i,Finset.mem_range.mp hi⟩ (safeGrid _ _ hg)
  exact (Finset.card_le_card sub).trans (by decide)

end Addr
end Crossing

open Crossing.Addr

theorem Conjectures.Cuts.Refute6332c3e5dd1d6859c6e0c9be : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let m := 2*(Nat.sqrt n/(2*k))
      let r := fun p : ℕ => ((Finset.range (p+1)).filter Nat.Prime).card % m
      let P := (Finset.range (n/2)).filter (fun p => 5 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (n-p))
      let G := P.image (fun p => (r p,r (n-p)))
      ∀ L : ℕ, ∀ x y : ℕ → ℕ, x 0 = 0 → x L+1 = m →
        (∀ i : ℕ, i ≤ L → x i < m ∧ y i < m) →
        (∀ i : ℕ, i < L → Nat.dist (x i) (x (i+1)) ≤ 1 ∧ Nat.dist (y i) (y (i+1)) ≤ 1) →
        m ≤ k*((Finset.range (L+1)).filter (fun i => (x i,y i) ∈ G)).card) := by
  intro h
  have hh := h 519052 (by decide) ⟨259526,rfl⟩
  dsimp only at hh
  rw [show Nat.log 2 519052 = 18 by decide +kernel,
      show 2*(Nat.sqrt 519052/(2*18)) = 40 by decide +kernel] at hh
  have hc := hh 56 X Y (by decide +kernel) (by decide +kernel)
    (fun i hi => bounds ⟨i,Nat.lt_succ_of_le hi⟩) (fun i hi => steps ⟨i,hi⟩)
  exact (by decide : ¬ 40 ≤ 18 * 2) (hc.trans (Nat.mul_le_mul_left 18 toll))
