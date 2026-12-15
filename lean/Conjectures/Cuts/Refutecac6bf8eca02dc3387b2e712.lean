import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
namespace FastBitmaskSieve

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

def compRow (B d : ℕ) : ℕ :=
  (repMask d ((B / d).log2 + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

open Finset
def rows : ℕ → ℕ → ℕ
  | 0, a => compRow 68294 a
  | k+1, a => rows k a ||| rows k (a+2^k)
def mask := ((rows 9 2 ||| 7) ^^^ ((1 <<< 68294) - 1 : ℕ)) % (1 <<< 68294)
def cnt : ℕ → ℕ → ℕ
  | 0, _ => 100000
  | k+1, x => if x = 0 then 0 else cnt k (x % 2 ^ x.log2) + 1

def part (m a w : ℕ) := cnt 18 ((m >>> a) % 2 ^ w)

def scan (m z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 100000
  | k+1, i, a, b, r =>
    if r = 1 then
      let x := part m a (b-a)
      if x + part m (68295-b) (b-a) ≤ 17 then x else 100000
    else
      let c := (z >>> (17*i)) % 131072
      if a ≤ c ∧ c ≤ b then
        scan m z k (2*i) a c (r/2) + scan m z k (2*i+1) c b (r-r/2)
      else 100000
def cuts : ℕ := 0x854dc288e13320000846d800021012000083a7c1ab60c460000829b8000208e2000081bbc0b6e044e000080a08000200ba00007fc580001fd2600007ed280001f95200007ddcbec45f4a600007cab80001f0f600007bc380001ed2e00007aca80001e942000079d7bcbbde4920000789e80001e0b6000077b880001dc92000076a480001d8b20000759cbaa75d3be0000747080001cff60000737e80001cc360000728a80001c8320000718fb89e5c3860000706a80001bf6600006f5e80001bb9e00006e5e80001b79600006d66b688db33200006c4e80001af2e00006b4280001aac200006a4580001a6ea00006930b468da22e000067fb800019e1600006705800019a3e000066008000195da000064f1b24f5913a000063cf800018d22000062b98000188de000061bd8000184fe000060b8b02a57fd600005f72800017bd600005e798000177f200005d758000173ae00005c68ae09d6ed200005b37800016aee00005a358000166ce0000592980001627a00005823abe2d5d8a000056ed8000159b2000055ee80001557e000054c98000150e6000053afa9b054c06000052928000148420000519580001445e0000508d80001404600004f82a79253b3e00004e408000136de00004d3f8000132d200004c38800012eba00004b1ea562529b6000049d5800012536000048cd80001213a000047cc800011d2a000046bca331518560000458680001141200004488800010fee0000437a800010bfe00004272a1095071e000041498000103120000404280000fec600003f3480000face00003e249ee84f5fa00003cff80000f1ca00003bf980000edae00003ad380000e92e000039c19cb3ce42e0000388c80000e01e0000379280000dc160000367580000d7fe0000356d9a824d2e20000342e80000ceb60000333980000cae20000323e80000c6f200003141986d4c1da00002fe280000bd5e00002ee780000b98600002de880000b54200002cd696384b08a00002b8f80000ac4600002a8d80000a84e0000298280000a412000028869414c9f4a0000274a800009b220000263f8000097660000254a8000092e60000242a91ecc8e2e00002310800008a22000021fc8000085c6000020f58000081ee00001ff58fcb47d0200001eba8000078d600001dbd8000074f200001cbc8000070fa00001bb88da7c6c0a00001a8b8000067fe000019798000063ba00001877800006006000017848b95c5b6e0000165b80000577a0000156280000534e00001460800004f6a00001359898544ade000012338000046fe0000114480000435e0000103e800003f2200000f38877443a7e00000e1380000362600000d1080000322e00000c1a800002e4600000b168560c29ce000009ec8000025e6000009078000022460000080d800001e1e0000070f835e419b6000005f08000015da0000051180000127a00000426800000ea20000032d8173c0a6e0000022c8000006fe000001608000003da000000998000000ce00008532c257e113307cb837ac176e09f304198195c077601db00277f9cbf90dfaa2fc657db5be84df206f82d7ba7bd8e5ea8ef45179a0bc835e1e2f0177783bb7c5da02ebfd7572ba5ddd136e79d735bb972dc96ee3c97161b85c5c0c2df5d6f36b75e5b90adb796d38b654db06ed7436b16b5495a876d2fd68ffb42cd9f52cec566ddb32d59772ca9b64c9b210d8e62c637628bb1055864ac22b6081afe557d56bd9b5e4daee5d750eb9915c42adc356c52b5155a15acc0d63feb0e957ebab9ed5b02ac9355c4aa965526aa8195380a9705498ea3d5515da875d41c29fb34f4aa74c5384e9b234d10a645d302697154af1a51b52686924d489ea410d1e8a8e33468ca2f6d157689c14450a1e750d6a85a94245a0d050482812b40109fc2cfc4e7d1b3df89ea54f346788b3bd69d9a4eace742539909c744e18e6fc737719b6dcd92e6b89353a9a43cd05a6717330c9948cc842631d310e98214beca5e632eb3971b4b6ce5a492ca695f4cad7255cf2a6394f8ca56251b9285b93d8c9c7a4d3b261992cfc9482491f240491b3c8b9e44a521d590a34834e40911fc58f88c7a3e3c171d958e88c725e383b1b818d6dc696e33a3194e8c60461622faf17518b58458d22b6f15398a59450b6276f13388941c48322333111988564405a1f290f0587384378a1ab10ced862f42fb216cb0aec8523c26f6129f08e2842e41f6e0eb906e58321417260aab04f1823bc0fda06fb030c813b408360347013b806bc01d6003584f0c216e0ce304af813ec0295fdd2fcfd7d5bbe2e5ede2f4ef7949bc2a5dd46ecbf7526ba105cccee45d710cb802dbc32dc2f6cf7b5fd5ab82d3dd68aeb3d7d9ab6cb596473b1b75897ac2cf601faf97d7882ba2b5bedad73d678ab1ab5793ab4755622a8c75334a91ad44faa0794f05a6ee5339697c94a96a4b9521da8ee7463fa29851096866141f3a074cff9e7dc53da19e52cee5e7509393f9c1bcdcf26c5934e099f14cb8e63e730a597c2cba0a5b0f2c4c959aca8da525f2801937c497da49df23ae91584868e413d1f6b8f33c75c238d71b268d15c64a6306717088b05c541a280b12df88f5443d21fe70ec286d64331e178d0a9b84d0c22ee0f67069382cfc1312079d02c980f5c046200ad848dc165e0322fdf37cd4bd78de362ed8b7492b95b5c252dd156c7db537da0c6cc5963fdb0f057e9abb415b5aacac55c56a9f952b9a85fd39c698c94a07a3f85171a8761417d9fabcf482760f38c19b574d17a64dd301b9707caf0e5383277592bbc8ce242371eda8e70c6ae2314316808a41c496220ed0e40861fc28661075061b8228c094e016983c4bff7defceefc173a9b7c75adb6ce7362e6af53d697eac3b51c3a6b5523e68957406b9e0fcdefa66c72f0b9557c99e644451de88cd1c564e22db0d3b8493c14ea030181e6bd00dc6bed2a360e1ac29d3eda8dc53e629acd4b3ea48b91bee89c642cf606b97e07b6c85724a96c139e49458c5eae0e6575d5a9efcc5b21ecb6525900fd0a9e0000
theorem checked : scan mask cuts 11 1 0 68294 801 = 6795 := Nat.eq_of_beq_eq_true rfl
theorem row_spec (k a t : ℕ) :
    (rows k a).testBit t = true ↔
    ∃ d, a ≤ d ∧ d < a+2^k ∧ (compRow 68294 d).testBit t = true := by
  induction k generalizing a with
  | zero =>
    simp only [rows, pow_zero]
    constructor
    · exact fun h => ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨d, h, l, v⟩
      rwa [show d = a by omega] at v
  | succ k ih =>
    rw [rows, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d,h,l,v⟩|⟨d,h,l,v⟩) <;> exact ⟨d, by omega, by omega, v⟩
    · rintro ⟨d,h,l,v⟩
      by_cases e : d < a+2^k
      · exact Or.inl ⟨d,h,e,v⟩
      · exact Or.inr ⟨d,by omega,by omega,v⟩

theorem covers (t : ℕ) (ht : 3 ≤ t) (hl : t < 68294) (hn : ¬ Nat.Prime t) :
    (rows 9 2).testBit t = true := by
  let d := t.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
  have hs : d^2 ≤ t := Nat.minFac_sq_le_self (by omega) hn
  have hu : d < 2+2^9 := by
    by_contra! e
    have := Nat.pow_le_pow_left e 2
    omega
  have hd2 : 2*d ≤ t := by
    rw [sq] at hs
    exact le_trans (Nat.mul_le_mul_right d hd) hs
  refine (row_spec _ _ _).2 ⟨d,hd,hu,?_⟩
  rw [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask d (by omega), decide_eq_true_eq]
  refine ⟨hd2, Nat.dvd_sub (Nat.minFac_dvd _) (dvd_mul_left d 2), ?_⟩
  have e : 68294 < d * 2 ^ ((68294 / d).log2 + 1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
    exact Nat.lt_log2_self
  omega

def primes := (Ico 3 68294).filter Nat.Prime
def val (t : ℕ) : ℕ := if t ∈ primes then 1 else 0

theorem mask_spec (t : ℕ) : mask.testBit t = true ↔ t ∈ primes := by
  unfold mask primes
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    show (7 : ℕ) = 2^3-1 by rfl, Nat.testBit_two_pow_sub_one, mem_filter, mem_Ico]
  by_cases h : t < 68294
  · by_cases l : t < 3
    · simp [h,l, Nat.not_le.mpr l]
    · have e : 3 ≤ t := by omega
      by_cases p : Nat.Prime t
      · have r : (rows 9 2).testBit t = false := by
          apply Bool.eq_false_iff.mpr
          intro u
          obtain ⟨d,hd,_,v⟩ := (row_spec _ _ _).1 u
          exact not_prime_of_testBit_compRow hd v p
        simp [r,p,h,l,e]
      · simp [covers t e h p,h,l,p]
  · simp [h]

def digit (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

theorem count_ok (k x w : ℕ) (hx : x < 2^w) (hc : cnt k x < 100000) :
    cnt k x = ∑ i ∈ range w, digit x i := by
  induction k generalizing x w with
  | zero => simp [cnt] at hc
  | succ k ih =>
    by_cases e : x = 0
    · subst x
      simp [cnt,digit]
    rw [cnt, ite_eq_right e] at hc ⊢
    have hw : x.log2 < w := by
      by_contra! h
      exact (Nat.not_le.mpr hx) ((Nat.pow_le_pow_right (by omega) h).trans (Nat.log2_self_le e))
    rw [ih _ x.log2 (Nat.mod_lt _ (by exact Nat.two_pow_pos _)) (by omega),
      ← sum_range_add_sum_Ico (digit x) hw, sum_range_succ]
    have hz : ∑ i ∈ Ico (x.log2+1) w, digit x i = 0 := by
      apply sum_eq_zero
      intro i hi
      have u : x < 2^i := Nat.lt_log2_self.trans_le
        (Nat.pow_le_pow_right (by omega) (mem_Ico.mp hi).1)
      simp [digit,Nat.testBit_eq_false_of_lt u]
    rw [hz, add_zero, show digit x x.log2 = 1 by simp [digit,Nat.testBit_log2 e]]
    congr 1
    apply sum_congr rfl
    intro i hi
    simp [digit,Nat.testBit_mod_two_pow, mem_range.mp hi]

theorem part_ok (a b : ℕ) (hc : part mask a (b-a) ≤ 17) :
    part mask a (b-a) = ∑ i ∈ Ico a b, val i := by
  unfold part at *
  rw [count_ok _ _ (b-a) (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega),
    sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  simp [digit, val, Nat.testBit_mod_two_pow, mem_range.mp hi,
    Nat.testBit_shiftRight, mask_spec]

def loadAt (i : ℕ) := val i + val (68294-i)
def Pack (a b o r : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, a ≤ i → i < b → o ≤ f i ∧ f i < o+r) ∧
    (∀ i j, a ≤ i → i ≤ j → j < b → f i ≤ f j) ∧
    ∀ j, (∑ i ∈ Ico a b, if f i = j then loadAt i else 0) ≤ 17

theorem joinPack {a c b o r s : ℕ} (ha : a ≤ c) (hb : c ≤ b)
    (u : Pack a c o r) (v : Pack c b (o+r) s) : Pack a b o (r+s) := by
  obtain ⟨f,hf,mf,cf⟩ := u
  obtain ⟨g,hg,mg,cg⟩ := v
  refine ⟨fun i => if i < c then f i else g i, ?_, ?_, ?_⟩
  · intro i hi li
    dsimp
    split
    · have := hf i hi (by omega)
      omega
    · have := hg i (by omega) li
      omega
  · intro i j hi hij hj
    dsimp
    split <;> split
    · exact mf i j hi hij (by omega)
    · have := hf i hi (by omega)
      have := hg j (by omega) hj
      omega
    · omega
    · exact mg i j (by omega) hij hj
  · intro j
    dsimp only
    rw [← sum_Ico_consecutive _ ha hb]
    have left : ∀ i ∈ Ico a c, (if i < c then f i else g i) = f i :=
      fun i h => ite_eq_left (mem_Ico.mp h).2
    have right : ∀ i ∈ Ico c b, (if i < c then f i else g i) = g i :=
      fun i h => ite_eq_right (Nat.not_lt.mpr (mem_Ico.mp h).1)
    by_cases hj : j < o+r
    · refine le_trans (add_le_add ?_ ?_) (show 17+0 ≤ 17 by omega)
      · refine le_trans (le_of_eq (sum_congr rfl ?_)) (cf j)
        intro i hi
        simp only [left i hi]
      · apply le_of_eq
        apply sum_eq_zero
        intro i hi
        simp only [right i hi]
        have := hg i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
        exact ite_eq_right (by omega)
    · refine le_trans (add_le_add ?_ ?_) (show 0+17 ≤ 17 by omega)
      · apply le_of_eq
        apply sum_eq_zero
        intro i hi
        simp only [left i hi]
        have := hf i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
        exact ite_eq_right (by omega)
      · refine le_trans (le_of_eq (sum_congr rfl ?_)) (cg j)
        intro i hi
        simp only [right i hi]

theorem scan_ok (z k i a b r o : ℕ) (ha : a ≤ b) (hb : b ≤ 68294)
    (hc : scan mask z k i a b r < 100000) :
    scan mask z k i a b r = ∑ t ∈ Ico a b, val t ∧ Pack a b o r := by
  induction k generalizing i a b r o with
  | zero => simp [scan] at hc
  | succ k ih =>
    rw [scan] at hc ⊢
    split at hc <;> rename_i hr
    · subst r
      simp only [↓reduceIte]
      dsimp only at hc
      split at hc <;> rename_i hp
      · rw [ite_eq_left hp]
        have e := part_ok a b (by omega)
        refine ⟨e, ?funPack⟩
        case funPack =>
          refine ⟨fun _ => o, fun _ _ _ => ⟨le_rfl, Nat.lt_succ_self o⟩, fun _ _ _ _ _ => le_rfl, ?_⟩
          intro j
          by_cases hj : o = j
          · simp only [hj, ↓reduceIte, loadAt, sum_add_distrib]
            rw [sum_Ico_reflect val a (show b ≤ 68294 + 1 by omega), ← e]
            have w : 68295-a-(68295-b) = b-a := by omega
            have u := part_ok (68295-b) (68295-a) (by rw [w]; omega)
            rw [w] at u
            exact u ▸ hp
          · simp [hj]
      · omega
    · rw [ite_eq_right hr]
      dsimp only at hc ⊢
      split at hc <;> rename_i h
      · rw [ite_eq_left h]
        obtain ⟨u,p⟩ := ih (2*i) a _ (r/2) o h.1 (h.2.trans hb) (by omega)
        obtain ⟨v,q⟩ := ih (2*i+1) _ b (r-r/2) (o+r/2) h.2 hb (by omega)
        rw [u,v,sum_Ico_consecutive val h.1 h.2]
        have x := joinPack h.1 h.2 p q
        rw [show r/2+(r-r/2) = r by omega] at x
        exact ⟨rfl,x⟩
      · omega

theorem card_gen (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
    (∑ i ∈ Ico 0 n, if i ∈ s then 1 else 0 : ℕ) = s.card := by
  have he : (Ico 0 n).filter (fun i => i ∈ s) = s := by
    ext i
    simp only [mem_filter, mem_Ico]
    exact ⟨fun x => x.2, fun x => ⟨⟨Nat.zero_le i,hs i x⟩,x⟩⟩
  rw [← sum_filter, he]
  simp
theorem card_count : (∑ i ∈ Ico 0 68294, val i) = primes.card :=
  card_gen 68294 primes (fun _ h => (mem_Ico.mp (mem_filter.mp h).1).2)
end FastBitmaskSieve
open FastBitmaskSieve
theorem Conjectures.Cuts.Refutecac6bf8eca02dc3387b2e712 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℕ) +
        (if n-i ∈ P then 1 else 0 : ℕ)
      ∀ b : ℕ, ∀ f : ℕ → ℕ, (∀ i < n, f i < b) →
        (∀ i j : ℕ, i ≤ j → j < n → f i ≤ f j) →
        (∀ j < b, (∑ i ∈ (Finset.range n).filter (fun i => f i = j), h i) ≤ k) →
        k^3 * (2*P.card+k) + n ≤ k^3 * (b*k)) := by
  intro h
  have hc := scan_ok cuts 11 1 0 68294 801 0 (by omega) (by omega) (by rw [checked]; omega)
  rw [checked, card_count] at hc
  obtain ⟨he, f, hf, hm, hs⟩ := hc
  have hk : Nat.log 2 68294 + 1 = 17 := by rfl
  have e := h 68294 (by omega) ⟨34147, rfl⟩ 801 f
    (fun i hi => by simpa using (hf i (Nat.zero_le _) hi).2)
    (fun i j hij hj => hm i j (Nat.zero_le _) hij hj)
  have cap : ∀ j < 801, (∑ i ∈ (Finset.range 68294).filter (fun i => f i = j), loadAt i) ≤ Nat.log 2 68294 + 1 := by
    intro j _
    rw [hk, Finset.sum_filter, ← Nat.Ico_zero_eq_range]
    exact hs j
  unfold loadAt val primes at cap
  have bad := e cap
  unfold primes at he
  rw [hk, ← he] at bad
  omega
