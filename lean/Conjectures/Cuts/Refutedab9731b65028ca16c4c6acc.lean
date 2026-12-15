import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate

namespace OpposedInterval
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

def row (d : ℕ) : ℕ :=
  repMask d ((5508 / d).log2 + 2) >>> (10783741 % d)

theorem row_spec {d x : ℕ} (hd : 0 < d) (hx : 10783741 ≤ x) (hy : x ≤ 10789249) :
    (row d).testBit (x-10783741) = true ↔ d ∣ x := by
  rw [row, Nat.testBit_shiftRight, testBit_repMask d hd, decide_eq_true_eq]
  have h : 5508 < d * 2 ^ ((5508 / d).log2 + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hd, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by omega) _
  have hd' : d ≤ d * 2 ^ ((5508 / d).log2 + 1) :=
    Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
  have hr := Nat.mod_lt 10783741 hd
  have he : 10783741 % d + (x - 10783741) = x - d * (10783741 / d) := by
    have := Nat.div_add_mod 10783741 d
    omega
  rw [and_iff_left (by rw [Nat.pow_succ, ← Nat.mul_assoc]; omega), he]
  exact Nat.dvd_sub_iff_left (Nat.le_trans (Nat.mul_div_le 10783741 d) hx)
    (dvd_mul_right _ _)

def block : ℕ → ℕ → ℕ
  | 0, d => row d
  | k+1, d => block k d ||| block k (d + 2 ^ k)

theorem block_spec {x : ℕ} (hx : 10783741 ≤ x) (hy : x ≤ 10789249)
    (k d : ℕ) (hd : 0 < d) :
    (block k d).testBit (x-10783741) = true ↔ ∃ i, d ≤ i ∧ i < d + 2^k ∧ i ∣ x := by
  induction k generalizing d with
  | zero =>
    rw [block, row_spec hd hx hy, Nat.pow_zero]
    constructor
    · exact fun h => ⟨d, le_rfl, by omega, h⟩
    · rintro ⟨i, hi, hi', h⟩
      rwa [show d = i by omega]
  | succ k ih =>
    rw [block, Nat.testBit_or, Bool.or_eq_true, ih d hd, ih (d + 2^k) (Nat.add_pos_left hd _), Nat.pow_succ]
    constructor
    · rintro (⟨i,h₁,h₂,h₃⟩ | ⟨i,h₁,h₂,h₃⟩) <;> exact ⟨i, by omega, by omega, h₃⟩
    · rintro ⟨i,h₁,h₂,h₃⟩
      by_cases ht : i < d + 2^k
      · exact Or.inl ⟨i,h₁,ht,h₃⟩
      · exact Or.inr ⟨i,by omega,by omega,h₃⟩


def bits : ℕ := 0xfafffffefffebffbfffffffffffffffffffffffffeffffffffffbfffffefffeffffffbffbffffefffbbffffffffeffbffafbffffffeffffffffbfbffffffeffefbfefffffffeffeffffffeffffffbbfbfefeffffffffbffffbffffffffffffbfffebfeffffbfbfffffffefafbfefffbffffffaffeffbffefffffffbbffbefeffffffffbffffffffbeffffffbffffffffffffeffffbffffffffbeffffbffffffffbffbfffffbbfffffffffffeeffffeffefffffffbfffffffefbffefbfffbfbefffffffffffffbfefffffefffffffbffbffffffffeffffbffbfefffffffbffffffffbfffffffffffffffefefbffbbeffffaefbfbefbfffffffffbffffffefffffffbfffefbffffffffbfbfffffbfefaffffffefbffffffffeffffffefefffefeffffffefeffbfffffafbfefffbfefffffffffffffefffffafbfffffffffefbffffefeffbffffffffbfffffbffffbfffffffefeeffffbeffffffbffffffffffffffffefbfffeffffffbffffffafbfffffffffbfbfffbffefbfffefffefbefffbbffeffbfbfefeffeefffffffffbffbbffafbeffffbfffeefeffffffffefffffffffffffbffffffeffeffbfbffffffafffeffffefffefbffffffffeffbffffffffffffffeffaffefffffffbeffafbefffffffffefffbffbffffefeefffbfebfeffeffffffffebfffffbbffffbbfbfeffeffeffffffffffffffffffffefffffffaffffbfefffbffffeffffafffffffffffbfffffbfffffefffffefffefefffffefbffffffffbfefeffffbffffffbffffffffffbffbfefefffffffbfeffffbffffbffbfffbffbffefffefffbafffffeffffbffbfffefbfffbffefffffffffffffbeffbffffffffffbfeffffffbbffffffffffffffeefffffffffffffeffbfffffefffffeeffefffbbffffffffbfffefeefffbffbfffefffeffffffbfefffbfefbffbeffffffbffffffbefbffeffbffbffffffe

theorem computed : block 12 2 % (1 <<< 5509) = bits := by rfl

def primes : Finset ℕ := (Finset.Ico 3 21572990).filter Nat.Prime

def nextP (x : ℕ) : ℕ :=
  if x ∈ primes then
    let V := insert 21572990 (primes.filter (fun p => x < p))
    let y := V.min' (by exact Finset.insert_nonempty _ _)
    if y = 21572990 then 3 else y
  else x

def turn (x : ℕ) : ℕ := nextP (21572990 - nextP (21572990 - x))

theorem member {x : ℕ} (hx : 10783741 ≤ x) (hy : x ≤ 10789249) :
    x ∈ primes ↔ bits.testBit (x-10783741) = false := by
  rw [primes, Finset.mem_filter, Finset.mem_Ico, and_iff_right (by omega),
      ← computed, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
      if_pos_bit, Bool.true_and, ← Bool.not_eq_true, block_spec hx hy 12 2 (by omega)]
  constructor
  · rintro hp ⟨i,h₁,h₂,h₃⟩
    exact Nat.not_prime_of_dvd_of_lt h₃ h₁ (by omega) hp
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    apply h
    refine ⟨x.minFac, (Nat.minFac_prime (by omega : x ≠ 1)).two_le, ?_, Nat.minFac_dvd _⟩
    by_contra! hl
    have := Nat.pow_le_pow_left hl 2
    omega
  where
    if_pos_bit : decide (x - 10783741 < 5509) = true := decide_eq_true (by omega)

def valid (x y : ℕ) : Bool :=
  decide (10783741 ≤ x) && decide (x ≤ 10789249) &&
  (if bits.testBit (x-10783741) then x == y
   else decide (x < y) && decide (y ≤ 10789249) &&
     (!bits.testBit (y-10783741)) &&
     (((bits >>> (x + 1 - 10783741)) % (1 <<< (y-x-1))) == (1 <<< (y-x-1)) - 1))

theorem next_ok {x y : ℕ} (h : valid x y = true) : nextP x = y := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx,hx'⟩,h⟩ := h
  split at h
  · rename_i he
    have hn : x ∉ primes := by rw [member hx hx', he]; simp
    rw [nextP, ite_eq_right hn]
    exact eq_of_beq h
  · rename_i he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      beq_iff_eq, Nat.one_shiftLeft] at h
    obtain ⟨⟨⟨hlt,hy⟩,hb⟩,hm⟩ := h
    have hpx : x ∈ primes := (member hx hx').2 (Bool.not_eq_true _ |>.mp he)
    have hpy : y ∈ primes := (member (by omega) hy).2 hb
    let V := insert 21572990 (primes.filter (fun p => x < p))
    have hv : y ∈ V := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpy,hlt⟩)
    have hmin : V.min' (Finset.insert_nonempty _ _) = y := by
      apply Nat.le_antisymm (Finset.min'_le _ _ hv)
      apply Finset.le_min'
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      obtain ⟨hzp,hxz⟩ := Finset.mem_filter.mp hz
      by_contra! hzy
      have ht := congrArg (fun t : ℕ => t.testBit (z-x-1)) hm
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
        decide_eq_true (by omega : z-x-1 < y-x-1), Bool.true_and,
        show x+1-10783741+(z-x-1) = z-10783741 by omega] at ht
      have hf := (member (x := z) (by omega) (by omega)).mp hzp
      simp [hf] at ht
    rw [nextP, ite_eq_left hpx]
    change (if V.min' _ = 21572990 then 3 else V.min' _) = y
    rw [hmin, ite_eq_right (by omega)]

def path (k x z : ℕ) : Prop :=
  turn^[k] x = z ∧ ∀ j : ℕ, 0 < j → j ≤ k → turn^[j] x ≠ 10783771

theorem joinPath {k m x y z : ℕ} (h : path k x y) (g : path m y z) : path (k+m) x z := by
  constructor
  · rw [Nat.add_comm, Function.iterate_add_apply, h.1, g.1]
  · intro j hj hj'
    by_cases he : j ≤ k
    · exact h.2 j hj he
    · rw [show j = j-k+k by omega, Function.iterate_add_apply, h.1]
      exact g.2 (j-k) (by omega) (by omega)

def verify (z : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => x == z
  | k+1, x, c =>
    let u := 10783741 + c % 8192
    let y := 10783741 + (c / 8192) % 8192
    valid (21572990 - x) u && valid (21572990 - u) y &&
      (!(y == 10783771)) && verify z k y (c / 67108864)

theorem certified {k x z : ℕ} (c : ℕ) (h : verify z k x c = true) : path k x z := by
  induction k generalizing x c with
  | zero =>
    rw [verify] at h
    exact ⟨eq_of_beq h, fun j hj hj' => by omega⟩
  | succ k ih =>
    simp only [verify, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
    have hs : turn x = 10783741 + (c / 8192) % 8192 := by
      rw [turn, next_ok h₁, next_ok h₂]
    have hi := ih _ h₄
    constructor
    · rw [Function.iterate_succ_apply, hs, hi.1]
    · rintro (_ | j) hj hj'
      · omega
      rw [Function.iterate_succ_apply, hs]
      cases j with
      | zero => exact h₃
      | succ j => exact hi.2 _ (by omega) (by omega)

theorem leg0 : path 25 10783771 10784113 := certified 0x2e941c0b450a82b542e0ab514826546409051b023147008a51f820d48a07d52701d14ac06c531817d4d005a537814d4e804e53b812d4fa045540010951a03554d809d53c024550808555001a5568055566 (by rfl)

theorem leg1 : path 25 10784113 10784597 := certified 0x6b123c1a4492867524e19b494066926818e49e861528617f4a605d929e1734ab85ad2bc1644bc85252f81464c0850532e12b4ce04993521194d5845d3940f84e603d93d00da4f683553f40c850302f1410 (by rfl)

theorem leg2 : path 25 10784597 10785077 := certified 0xa7107a28542489e50ac26c43109810d425843709510f424843e891511e23344a08b913022a450888515e21346287f51961f746807c91a81ee471877d1d01da47887451f61c748087052121b948786cd22c (by rfl)

theorem leg3 : path 25 10785077 10785461 := certified 0xd70ed035a3b78d4cee834e3ba8d34ef43483c00d08f243303c98cbcf3e3233d08c84f563173d68c54f623113db0c30f783063e10c00fd82d63fd8b1cff82c64028af50142b84088ac50382a64128a7504c (by rfl)

theorem leg4 : path 25 10785461 10785857 := certified 0x1088d4a41d3549064d6e40b35c1028d804023650fe0da43f036a8fb4dd03da3768f54e183b63888ec4e243b038c0ea8e4e39b3950e60e5e3933980e48e6638f39b0e30e943783a88dc4eae36b3b10d80ecc (by rfl)

theorem leg5 : path 25 10785857 10786207 := certified 0x1344be84ce2fd931cbfa4c530212f8c124b930692d4c244b030b12b0c384a630f1290c6249131b922cc7248931f920cc8048232191fcc8c47c32791cccb046a32d11a0cbc4643381148d1643734d10a0d40 (by rfl)

theorem leg6 : path 25 10786207 10786673 := certified 0x16e8a1a5b528f968ca5659729a9634a8c57c2a515e0a985762aa95b4ab056a2b29574b1053a2c594dcb2852e2d09484b5e5132d81448b6650f2e393ecb964f72e993bcbb44e82ee9394bcc4dc2f71350be2 (by rfl)

theorem leg7 : path 25 10786673 10787083 := certified 0x1a1c87868622519e089a67523019888dc65423919408f464823f191091863624818c892a62d25098849446202529874954618258984496c60c26917c09ba5e526f17909c25e127b17309f25c928216f8a10 (by rfl)

theorem leg8 : path 25 10787083 10787509 := certified 0x1d706ea74d1c39cec75071a1d61c5875e7131da9c3476e70b1dd1c207866ff1e21bf878c6fc1e49be479a6f51e81bc87a66ef1f39b6c7ec6cc2029af481c6b42089ac484669f2139a6c86668f21c1a28876 (by rfl)

theorem leg9 : path 25 10787509 10787999 := certified 0x214450683f144a0e452a82d14ba0ac560812159204057880616120005a27f11711f805ca7dd1761f585de7d317b9f2c5f67c717f1f106327a918f1e9065479819c9e2467e7831a91dc06b67671b09d846cc (by rfl)

theorem leg10 : path 25 10787999 10788431 := certified 0x24a43549180d6a45435c9140d8a44436c90c0dea4143968f70e623d83a48f00eba3ac3bc8e40f6a3543de8d30faa3343f08ca0fe231841a8b510fa28c4448a0117a24c494878129a1bc4ca85d13421684e2 (by rfl)

theorem leg11 : path 25 10788431 10788859 := certified 0x27fc1889fe063a7ec1ac9ec073a76c1d69d707d27202009c2081a6fc2109ba08c26a823c9a4096265827298909da61c27e9830a225f829097a0aca5a42c695f0bea51430c93c0c3a4ec3189360caa4b4332 (by rfl)

theorem leg12 : path 25 10788859 10789143 := certified 0x2a3406aa9b013aa78048aa1010aaa0034aad00aaacc01eac2001aafc008abe0082ac8030aaa00caaa403eaa302a29b80d2a5903b29300fca44045a8dc122a3104e2898146a1f052a874170a0a05ea814186 (by rfl)

theorem leg13 : path 25 10789143 10788753 := certified 0x27281f09cc07b27a01b49ed06aa7e8190a0605e2820174a0e05a285415aa17055a8a4132a3204828d8118a3804528fc106a4503ea9380e8a56036298c0bea6802d29bc0a6a7402729dc096a7d022aa00084 (by rfl)

theorem leg14 : path 25 10788753 10788301 := certified 0x23a03b48f10e8a3ec38e9010e0a42437290f0d9a45835891e0d2249433a9270cda4a03349340c724f430a9430bfa5302ec94f0b9a55c2d695e0b225e429297c0a32604282997095a67024c9a908ca6ac22e (by rfl)

theorem leg15 : path 25 10788301 10787829 := certified 0x1ff058c80515ea028570811158a07054c82514ea09853883d142a1244f285613621884c086a12c21b84a887a12421f448a88f119a25045c89811522844428af109a3143fa8cb0fba3403e48d40f7238c3be (by rfl)

theorem leg16 : path 25 10787829 10787427 := certified 0x1ccc71e7361c61d286f07511b89d5c6d67621b01d986b87681ad1dbc6a67741a71dd469a77a1a41e006847921981e4c65e79f1919e846427ab18b9eb462a7b11889ed86187bc1831f086007ec16b1fec58e (by rfl)

theorem leg17 : path 25 10787427 10786989 := certified 0x19608d465a23419788c86702291a2c86e69a2141a808446a520e9aa48326b72059ae08146c02011b287f06d21f81b547da6e81ed1bb47aa70c1db1c447627121d81c607547271cd9ca873072f1c99cc0724 (by rfl)

theorem leg18 : path 25 10786989 10786707 := certified 0x172c9ee5d327797689d05dd27297989b85ee26a17c49a25f426717ec98e5fd262981097c60925c983496a612258185895861c253187894863124898dc91663924498fc906640241190c8fe64623e193c8e6 (by rfl)

theorem leg19 : path 25 10786707 10786231 := certified 0x1374bca4de2f21384bc24f62e613e4b925042df1420b7450d2da947cb4652b2cb94d4b1a5462be1528af054c2bb1554ada5582b51594aba58829d162ca6e5942971684a425af28996c0a245b3287971c9f6 (by rfl)

theorem leg20 : path 25 10786231 10785817 := certified 0x1038d68411358908cd3e42734d90ccd1e43834510ecd0e43c3431128cf044d33a9180cc446e32a11c8ca047a32411f8c8848c31b1240c644953169284c424a23101294c3a4aa30c12c4c224b63061348be0 (by rfl)

theorem leg21 : path 25 10785817 10785361 := certified 0xca8f303393c48cfcf063523b80d6cece3613b08d98eb83753a68e1ce763a838d0eb0e2c3af3898ed4e1a3b73858ee8e103c337f8f10dfc3c637e0f24df23cd37a8f40de43d33778f9cdb63f63661014d7a (by rfl)

theorem leg22 : path 25 10785361 10784833 := certified 0x88914022f44989290f025343789950ba26842d09c50a228341f8a250722954168a5d0562b04090ac90202bc4030b090002d13f88b88fc02e53ee8bb0fac2ef3e98bdcf962fb3e38bf8f883193d48c78f48 (by rfl)

theorem leg23 : path 25 10784833 10784451 := certified 0x58d2be17d4a2861927818749d863126c19549686652521aa48c06b522a1ae48a06c52221b648606f520a1cb47b87311ec1d2478075d1d61de47207b51aa1ef46987d519a1f846507f118c20d45a887d146 (by rfl)

theorem leg24 : path 25 10784451 10784031 := certified 0x24546209c513028d43e0a550e82e14140bd502830d3fe0c44ff031d3f60d64f6039d3b60eb4eb83e93901004e1040d37e1084dd046135411e4d204b132c1394c484ed30e13f4c185112fc1484bd05652d2 (by rfl)

theorem route : path 625 10783771 10784031 := by
  have h := (joinPath (joinPath (joinPath (joinPath (joinPath leg0 leg1) (joinPath leg2 leg3)) (joinPath (joinPath leg4 leg5) (joinPath leg6 leg7))) (joinPath (joinPath (joinPath leg8 leg9) (joinPath leg10 leg11)) (joinPath (joinPath leg12 leg13) (joinPath leg14 leg15)))) (joinPath (joinPath (joinPath (joinPath leg16 leg17) (joinPath leg18 leg19)) (joinPath (joinPath leg20 leg21) (joinPath leg22 leg23))) leg24))
  exact h

end OpposedInterval

open OpposedInterval

theorem Conjectures.Cuts.Refutedab9731b65028ca16c4c6acc : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let F := fun x : ℕ =>
        if x ∈ P then
          let V := insert n (P.filter (fun p => x < p))
          let y := V.min' (by exact Finset.insert_nonempty _ _)
          if y = n then 3 else y
        else x
      let T := fun x : ℕ => F (n-F (n-x))
      ∀ x ∈ P, ∃ j : ℕ, 0 < j ∧ j < P.card ∧ j ≤ k^2 ∧ (T^[j]) x = x) := by

  intro h
  have hx : 10783771 ∈ primes := (member (by omega) (by omega)).2 (by rfl)
  obtain ⟨j,hj,_,hb,hr⟩ := h 21572990 (by omega) ⟨10786495, rfl⟩ 10783771 hx
  have hl : Nat.log 2 21572990 = 24 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  change j ≤ (Nat.log 2 21572990 + 1)^2 at hb
  rw [hl] at hb
  exact route.2 j hj hb hr
