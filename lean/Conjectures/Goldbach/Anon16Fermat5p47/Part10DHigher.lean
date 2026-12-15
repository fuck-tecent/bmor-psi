import Conjectures.Goldbach.Anon16Fermat5p47.Part10DLSound

import Conjectures.Goldbach.Anon16Fermat5p47.Part10Tools

namespace Fermat547.DLinearCert
open Fermat511.NormCert Fermat547.Certificate

/- For residue degrees greater than one, multiply the scaled witnesses
   for all factors over p. Reduction by the defining polynomial gives
   a zero polynomial modulo p, so some witness vanishes at every root.
   The constant case adds the linear factor X−1 at 281. Adapted from
   quietsmile’s verified exponent-29 Part7DHigh. -/
def fold47 (v : List ℤ) :=
  plus (v.take 47) ((v.drop 47).map (radicand 26 * ·))

def prod47 : List ℕ → List ℤ
  | [] => [-1,1]
  | t :: ts => fold47 (times (vector t) (prod47 ts))

def High (p q : ℕ) : Prop :=
  ∃ ts : List ℕ, (ts.all (valid q) &&
    (prod47 ts).all fun c => c % (p:ℤ) == 0) = true

variable {F : Type*} [Field F]

theorem fold_eval {x : F} (hx : x^47 = (radicand 26:F)) (v : List ℤ) :
    valAt x (fold47 v) = valAt x v := by
  rw [fold47,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 47) (v.drop 47)
  rw [List.take_append_drop] at h
  by_cases hc : 47 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    exact h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem high_hit {p q : ℕ} [CharP F p] [Fintype F] {x : F}
    (hx : x^47 = 2 * 5^26) (hne : x ≠ 1) (h : High p q) : Hit x q := by
  obtain ⟨ts,ht⟩ := h
  rw [Bool.and_eq_true] at ht
  have hz := vanishing_coeffs x ht.2
  have hv := ht.1
  clear ht
  have hx' : x^47 = (radicand 26:F) := by
    simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hx
  induction ts with
  | nil =>
    simp [prod47,valAt] at hz
    exact False.elim (hne (by linear_combination hz))
  | cons t ts ih =>
    rw [prod47,fold_eval hx',valAt_times] at hz
    rw [List.all_cons,Bool.and_eq_true] at hv
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨t,hv.1,h⟩
    · exact ih h hv.2


/- The vectors are ordered by decreasing trace of the quadratic
   X² − tX + 1 over the field of 281 elements. Each has absolute norm
   281² before clearing denominators. The two checks below bound the
   norms and verify the product with X − 1 coefficientwise. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 140000000 in
theorem high281 : High 281 (281^2) := by
  refine ⟨[
    0x5058823fda0eaf3d6d314a851961ba3d7f0ba971c337a0715152ae80dd8ce794ca9ca99806e524a3ba2cb3b5f2c7041541d38c2ee324ce58cbc6ce2db9007feccb02375c48604450651bb2bfaba3473553999fa331fdbca4728f1f84cd4b25c6dda0436c9d499609263d048690c21a134c8492784cb613f3770e02515,
    0x5557335e37e454708997cd7e9c756679e18b5d0dbe136a78454d31bdd5935cb20fcf04ada294cbca114b4a9f34cdff6e9f38c709da6236339057a8181d277c01a031e77a4726290a6ca1a752e24dd91ea154f517a6d5a7ebfa767a31c5a0ea685fb1687b37a903f184156ed5042b25ceb3f740c2038374fbe03079a1e8af6313e0ecce25ea1b8a02d7d82a58b316e5ea1b94a719,
    0x409d6d9f947ab216b2786a0f2c92eace1a8d91095ec286b52a40b4809ffd39af5b5dd7cf7a1c2163a1f61acafda3af9127074604e6a42a161034b4281e9a6c0cad2de0760cd89a896bebf4ac4fd5dbaf6ba92ed476d5ccd3d360d24a084b0a647c99e6b14c8e816fb522b3cbe5ab32cd04b5d8d215471cfdbf6f7837d02a00e2d9ef748ad76475ff14e1ac1519ade45aebebd719,
    0xc404e660b0eabcfe8961488f6a7e5ebef4cb18b465ced0fde88a09098b83ecab213f2cf8ab6fa0b9bf075d866d7d30738cda3bc48b67077cbfeca13f638e281e574498f536e65c9a137446d89f2594b932c486d60c30c016ac881202bfff7687c2cb763017e5fd1604ad9ab0236b19be65d2b760fb75f3b76a46c8f8a5ab066ffa5e2740e92ed917,
    0x129dd3a26293b6783a6fe2f0f762adda4f5b8ca289c767574d6ee643f54e5eaab16e59079eddf8e9035762b33aed2dd847a1d696cfb2e994b8df5e1fa67bf155a519b86852d2e44ddbb193866a5c7025250956762b372cec17ad063831782cab51cc5094a49393aafd3595fde8db38591757d511742ce3a7b153459091d9f98d723acf96cef5d0117,
    0x114311e10c0cc94be28053a11d6f2a13af33c841e882ca6f669ddfcf41c0bc2a72d7b5011a61c45c8ba998e7bef62df53dda47c13b7b887634a8f1dba5d156a34b7767adf1aab0a4de6af7b60cb1702c9b015b79c4e16bfe033820cc0f0857a4cc5c3ff6f982802525cede060dccbe0c489195519e6324f5af466aab8e729d6f283a1e132e21c6d17,
    0xdc1a389cb7587509096475432e72de32865d05e73d51d3989da15280b6aba1498f9bb85beb56444b328cb935fccf4f47d5d50924a1cb0788ad6839e80247ce1080a26a2f2cb739ce1fe551a8f0b83e0e459d662fde0bb5cb28a6fd9541f5acbe695dd19850bd1af4090e80b5287dd35a4f03758a47346f3a64ec0b6372010fb8a8980478495846a724cba5514deed72cbd6b7b49fa724009c9d3042ad91c11b,
    0x7b229a689122b49a6d881815f04a63dc75c71c5a9882f66f393d1757ace91f77d37617736c5c2643e07f817021aa39f02c8ea16bd76ef5a46a2e9df59501c689952268ea9107985a3b279ddfa953177ac71576bb91413a298c02a8a3313af72127257112afa6f553e68b88f48b29da4d8adc0b45c3ecee60d154a5d85494935b203909f5c78e9665372c19b950f0f317b858aeb321a4a9f5314f8d27e285f2e6be1d5e04f1c,
    0x22b4037045d5d3d1090fb564bf3c6de4c5ecddc9604ee0a4495f6f51fd10ca5c4320e48a5c00e603e59ad6381ec1213e31ae0a5b691441206bc070f8521b564955889a3d87626fc64208ca96485f0e5a5d604e1f758b2dcedb6b10411d0a47f6dda73bda1a12722e528399092bc290b3c16b47b305d4b9ef3c4c93e16e25a7869ed16,
    0x8779971721662585fadee796fe84a26551473e00e3813aefb68b8c7ba1abbb77a18c0c8888e425c1769a810f81e63dc0d792b79886bea0f0836a36a3ee7d8987499bb7ded0329875ae473d56ef76d7b3d70746819e2bb9c80750f686cf4b066e44587af3b2980e941588079b07dc594773c724661097e57e60e32a05e4cb7e8c2347be26055a9bc30839cd707ea8f2a8f4f4b451aef3278b23324a3b34a9b11ece6ed8b5f1c,
    0xdd3751c5a8e30d1897a3a132c1d1a6a102d88d9d8205e6a7719d84a02b9fe7b7655ed1b3ec6e154749120e7a5588ceb2acf5120330ceb7e95a54c034a652bad2acc679343c9163118a00224c2fa8473d7235e52e0720c660d165f57cce8760eddba35d30a965321561c9e62acf4932577306628d23dd8d02830225a8e1327daef02c480e4828d317,
    0x24cec2e88041d79e06e9dda74260ec659d877d8593729db93a5017b0f57622bf80c89703ae9dc2b644387b339f618a9d428f31c3159f53718961712b251660054a4d43c1db3562489663d9e4b2ef3c66778a2e7eaa4628fc410c9651aa44734e404302607608853366d9e89230a50072062b56be35bd9e411b9637adcf2563e200df5bb1758a7327b3539f8b42fcd5b51954a68e4e38b4088fc67e4c9cad2383cf881bdc48ef40c1ca7ce918705ee6bfb1e,
    0x3c3d435ee87d9216c407ac530d713065f8e6d57ca88c872f3c5e7e07a4778b30be2269e6e03bd162128018f0dc1f8591dd88b1de5c1c30e0cc7999c729e583751405a73e01069ca165d6574e4229dba1d8b58d926849adac4fc8c69635ed0c7e09c8152f40ab8ab55f582f8586cc64e1bbc4db6a049202f8a0286d847b3e59c2567fb6cfc2af84c01fc3b504f94fb148c0eb9919,
    0x72af448cc89c8bc5fd7093807ad1d893281488d1bc6e5e817378bf8f95de81e07967a5ec7c4e8ba2ef6782be294f95f0841c4bc8aa0a78ba416fd4a18b11168f61146fa7e96e161387aed49231437b02ea6b0d4e84ebe5a4058c77c8ec5217f68ef38bb0206f65a5a045a9809c77728b5745660064760c4d9d8eaf8ed87361fcc36d2eb3addbf493ec4223b86918,
    0x4cca0e23877cb485a4a89e3d9c668d91fc56dcc4cd456abfb2217c4357b217ce30fc16b696fbd862c61653a71fc8edad6096cdd6643459df7327897899bebc610bddddb83ec664e26a90951af87d98e85e0845e6b69a5a13fd75ba3a71691cf65fb7c63bcefca0702aad5365cb8a97a6ebe7dd11e4079ebae8ec640d51a249e1d8bb15a7bd6a077b140c032b5a419eabd6ae8319,
    0x38039ea05cc031d538f7fcc26ba9d849fab991076a6282f612c3d9b59ec6abef5fb7b85b888c4f0f6de87684de9801834ac6ccd556e081e44b6d9c57d7d5a59115c21807387d8e7374e8e46992bc24880e635c5f464c5014c00eda9a1e88c8d0674b5adf4f73c530f6e3ebc47642a871ed1daa7252626cb6aa28679c38522d9e66f80cabb28b96175a4cf77c6e8195ead0c81d19,
    0x2355986850682e71d7147d85639f14b7e879704176539f68338698274ae76208460ad906949404a2821308b0a3762378e1a9e6379f92c7f50e0ee1c9bd65709673da2de148be5c45dc0a1e7d7058af595198cdd18291b16d9992c55d216145b0f4e5ee8d966511209ce93507723f09fb48e19f56d8e8aa99a934a4261af77577779b210b30570bb2053c665c7bdd2bcc3d1a16cbe03fb997311a,
    0x1c0e1986ec40a95dff0c8c1e46b2be5948ec17611b328a612a6415e19bb93d411e604dbca1e8285a02fb736c5d79ebd5d0ba704c2850048ad35b55717f256277ab9d653db9f1aaa2f2b99b8108e510eb94f548951590ca46b93473a70910170686ad860bd9472a7c9fb8188d2cae4ed40f346a8ffc4e1de8e6aa676e760f7d9d03fb314ec337a52e1c15c7b24fa83ab46a599c5ba13b35da6d1a,
    0x26d168590638299fa7e096d4fbac237e56fdca3af38b268f27c4ce74f6f9de38d9ffb4c343186a62a30f7686148566309ba18811dadfaa413d6a4a790ed9781440160e44d9c394b9cbccf9759b267d0874b802c485ef92efc620681ee5a237f9715297c6745865031d80858c8e284952e4f5535fb7a6d145d5c760bd7dc8fe8c6101066bfda79c3b52c08a704a9147e8f4437b0a6768677e751a,
    0x9087e585a0a88761ae7f40678ee3e190f60e9ec87b84636a8de11e921d15880a3f84f5d08607cc97bee67c0bff70cb1f8d430695a6ee7edd468459866b3d81658e22848f33954c596155026967127065145dc461736f1a946fff7570ed3af6a281bc768538af5f57f570f19a8c05d06f9e90636adb8892897aa471826fadbae25379fd502ac3b588d29fed821918,
    0x469e399b1575b64131077f2642dc889a823e7c8fce097bcb7965a027568f2c9083db49fd1e234a52f667f1831ab9b836e0bbcd906122a0b9caed8ae9668bd3599901cd53bf78e7ef6944b0c349bd64774268f26898f1dd0c0d37b5be51410c5bc18019373d544962e201cff944e733962c51c945e9f5b7108ee7836dc92f33d365ca99ab6644976cc576efc5691af33996457f19,
    0x26f67d8488e2f636270b10977dd972184cf5426b9c0b219bcf9c87d15ca82a11174a983159e63918f7c8caafc6dfbca7085c3d2a59b5b5b32501a22d1ec0cecf90650e6a77b44688deeaf2a7841a32804061dda92e833684664fd379872e6f24b5462f59081968185fe46da34ca250072a1fb97356ef8d3d9adde16840deccc9a53c5cb73cd09e24790272918fefd2ae492ed8e57dbe5f0067ad6f1ab5e0e0d3f93632bc71d5b467c98cd2f7b72a825831e,
    0xa05c40d8f985199a2549d8fdaea1a942b2d93ebfb7c0b0aca938d005bc6d67a9fedd8e8ea9748af0c5638fc7e69a612036973d3a1b489776a15b8d1c8b92cd99876ee92ee22ca4456a79811523b5b2ef3928951abe55b309d9acb7d1c5397ae031c68ea7994abb013d97127feb3c3437a2f931eb4dbcd09f1274ed5be796a8c23379940b94b18357793478ddc23a2669a9e500d867b66a76e40cc44120db25372ce8563d51c], ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Fermat547.DLinearCert

noncomputable section
namespace Fermat547.D47
open NumberField Ideal Fermat547.Certificate Fermat547.DLinearCert
open scoped nonZeroDivisors

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem higher_relations (rows : High 281 (281^2))
    (P : (Ideal (𝓞 K))⁰) (hc : Candidate 26 P)
    (hn : highNorm (absNorm (P : Ideal (𝓞 K)))) : Relation P := by
  let I := (P:Ideal (𝓞 K))
  have hP := Ideal.isPrime_of_prime hc.1
  have h5 : (5:𝓞 K) ∉ I := by
    intro h
    apply hc.2.2.1
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    exact I.mul_mem_left _ (Ideal.pow_mem_of_mem I h 26 (by decide))
  have h1 := high_not_linear field_degree (b:=lambda)
    (by simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using lambda_pow) hc hn 1
  unfold highNorm at hn
  have hm := Ideal.absNorm_mem (P:Ideal (𝓞 K))
  rw [hn,Nat.cast_pow] at hm
  have : I.IsMaximal := hP.isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) 281 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 281)).mpr (by
      rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
      exact hP.mem_of_pow_mem 2 hm)
  let j := Ideal.Quotient.mk I
  have hx : (j lambda)^47 = 2 * 5^26 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
  have hne : j lambda ≠ 1 := by
    intro h
    apply h1
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,map_natCast,Nat.cast_one]
    exact sub_eq_zero.mpr h
  obtain ⟨t,hv,hz⟩ := high_hit hx hne rows
  apply of_vector hP h5 hn hv
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [Fermat511.NormCert.valAt_map]
  exact hz

end Fermat547.D47
end
