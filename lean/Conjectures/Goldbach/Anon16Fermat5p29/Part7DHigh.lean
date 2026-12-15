import Conjectures.Goldbach.Anon16Fermat5p29.Part7DSound

namespace Fermat529.DCert
open Fermat511.NormCert Fermat529.Certificate

/- For residue degrees greater than one, multiply the scaled witnesses
   for all factors over p. Reduction by the defining polynomial gives
   a zero polynomial modulo p, so some witness vanishes at every root.
   The product test follows the exponent 19 draft Part10Check. -/
def fold29 (v : List ℤ) :=
  plus (v.take 29) ((v.drop 29).map (radicand 17 * ·))

def prod29 : List ℕ → List ℤ
  | [] => [1]
  | t :: ts => fold29 (times (vector t) (prod29 ts))

def High (p q : ℕ) : Prop :=
  ∃ ts : List ℕ, (ts.all (valid q) &&
    (prod29 ts).all fun c => c % (p:ℤ) == 0) = true

variable {F : Type*} [Field F]

theorem fold_eval {x : F} (hx : x^29 = (radicand 17:F)) (v : List ℤ) :
    valAt x (fold29 v) = valAt x v := by
  rw [fold29,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 29) (v.drop 29)
  rw [List.take_append_drop] at h
  by_cases hc : 29 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    exact h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

theorem high_hit {p q : ℕ} [CharP F p] [Fintype F] {x : F}
    (hx : x^29 = 2 * 5^17) (h : High p q) : Hit x q := by
  obtain ⟨ts,ht⟩ := h
  rw [Bool.and_eq_true] at ht
  have hz := vanishing_coeffs x ht.2
  have hv := ht.1
  clear ht
  have hx' : x^29 = (radicand 17:F) := by
    simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hx
  induction ts with
  | nil => simp [prod29,valAt] at hz
  | cons t ts ih =>
    rw [prod29,fold_eval hx',valAt_times] at hz
    rw [List.all_cons,Bool.and_eq_true] at hv
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨t,hv.1,h⟩
    · exact ih h hv.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem high17 : High 17 (17^4) := by
  refine ⟨[
    0x11f6dff5e8de51ed0bce1d4aad2b584f46f553fcc7f630d8909f2deda3738baf440face457d8c05804d14c02c,
    0x204e0875066d3ba1cf5ef5272331c6f93fc5f7efc88e61da9e9439cb6fe569c5529,
    0x12af12ef52cf708f70312e718ab347b30bce32065522554e71110ad3a668,
    0x1fed36245e04b57349e048f6441e18dd45bde68ce67b463ecc4b3a28af90db26fe9,
    0x188f590c0d92e67dc1202cf72c3275077e44ead2881b3dff869abdda6fe91c250e9,
    0x1f9007c39a010d7eca610d0843f5cf107d3ae30ec7d51206f68ab9da10d774731a9,
    0x3eaf550f0eb64f338f0d47d0dc58eab411442320bc6bcc3112483522d8ec358fe676fcb4ea,
    0x240de9e3b6010984b5de55179405a71e5cc5274b880d31fe55b037df12d5e312fe9], ?_⟩
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem high173 : High 173 (173^2) := by
  refine ⟨[
    0x6abed9e15ef354936bccdf1cd42cc0791ce2e9e15430e9051147aecf4cffc8fb704a5555b35a39d66c65fb46a87e26fc99daeafee34aef,
    0xdf01312136ececc6f93b2f10fae4a2f1313d2102e282dd055f272ede4a8,
    0x16b11bd2e0c35d85251d4fda03e87725de239173d7ecc9746ed03d0591ba83f58e9,
    0x42f350512c503f34afa8e491a8b43a4cb3b258f18cc66,
    0x2a10778c46a10d7fb5a50f271b9a56ed60b31f304761fa4d187abb233228d3c67e9,
    0x1e0fd8337a8cf385c45b910674160ef69738654e77bbcdbd3173c45e2e78cb1f029,
    0x4810349efe4c309c57204591640cfbb2cfd2e3033510b3fae5be4c23c6eeca1025c123e6aa,
    0x3610ea9720ae52e3b51fb873b3a70e39d01bb10ccf4f5bfcd3c5ee3520e74c8c957ad3faea,
    0xe30139186d050542eef4e312fd2a471cdf78caf4f390dd168926b9743e8,
    0x3a8ffbd30b47cfc4090545cf23e113c7d10c57255610a422e0c12c62b8e52fee1164d7bfea,
    0x258f66ec9a1ae888b9e2b5b6a42296f291cad0f2b913321b0c7848df2cbc84093e9,
    0x2bedfa8ae14810c4392abaaff39cf9539166a134444ddafe1e2be32c4b366738fe8b37336a,
    0x2850f7fc35ccbc7335dc89e88452391bc6cc1ef107ead160a66935dbd26af477f69,
    0x6e5025c3439b2ab39f6d4782c89a313ff94cfc8d053992ac81e151d80d139acb98e42d60ab507bceb,
    0x112ecf34575190d332903474d7b417102ae88c86a9cb6b8c8eee4829e668], ?_⟩
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem high347 : High 347 (347^2) := by
  refine ⟨[
    0x1c5701c7e5c4c24510667d033c1e46d0887f3ef2398e3a78031e641ce5a91e3c424589c28b53b42ad90a6c903f8664ed,
    0x750a0b55d3232d70d9cb772e5bc2e901d3da2d5c45cf2714d827,
    0x8a4d217cc474489da0e56f7972faf04a06911cb13b921111b200138671bb6473c9cc176e01b7bfbab,
    0x1811f83b6304f473d89d6b5a43a5b5324abc73ca681d9973369e32a9123225229e9,
    0x48ae04331f9ed0c472bdc19533a0f043f0125d13e0eb0c3d6a2f5094e0de3b327468e55f2a,
    0x25d1164c4a88c87c4d9cad99fc01a923843065b1d6cc7674b37c49d86d1b33cca69,
    0x1a4fe87c4a6cdb7e4c9badeab3e98b1a6db924b148e3e1b1487f346b7362cc0a7a9,
    0x126f2a8f34f2f04d8e4eb2112f2e6e70b211306e0e3052f12f4e6bf09ae8,
    0xd4f886eb26bd1b8107e54d0d630c88f8d870f8e6c998eb0b96f73510b68,
    0x1c70699c09e4b26cbb9db0a80bb5a8bf4a44231267dae9ea7b7dca68f245cafdee9,
    0x8501bb987162ba8725f3d59124407b3233a68e63b981131c2527,
    0x68fd6c03f15c4d7175c48671d14120ddc2e84ae93abae2a338e7,
    0x286ee4c7075bb45c07103ac4bb84ff39f2360f2754ad7b4ac6334afd0321d9d35b10e42a6a,
    0x6cedabb64e9ebc811e3c59d227498f2e0507d45bc04ee0a30167,
    0x8f0e4bf4cd22426c31b3f7ccd6b86ee24d28aaa5d0d10a450e67], ?_⟩
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem high463 : High 463 (463^2) := by
  refine ⟨[
    0x39901c30e7530c1c78b1c9ab944afeb8d1826d381895638941bc6f0488dfd7cc1e92b8e8ea,
    0x210f4a1356f4be8f2ee26f97ac4d772f40cf0bf3778c022c9eaab42f6bec4336569,
    0x20ae49742604c38747a129a8ac4a32db7ac7226c379d7e34d468c6e02e73dd22c69,
    0x494ffab8e93fb0d44d39c2697b50ff42114d4d21a64a63c9064857bcb6e89e6f0c711ee06a,
    0x46713376e53910044d593c24ebb515cbb0ec34ceabd1d43d314248bb0725d3cde2d504c52a,
    0x45314da91d3f8d6b80bd3cd1ebd6f7260bc28ad3ce72c41ae4b7edb4573764945dacea466a,
    0x50f2b416d2b76e7b48c745b3852d40466c21f4bf9a522ca12e4d1b6442eba268b93340ffea,
    0x150e985c8a86d56ed0e80ed78ba27744812e5ef408e46d30d2acc414cc150d1f8a9,
    0x115236d18d0dafd31318d431900d88cf7755116eeeef900f6ef050af8ee8,
    0xf4fec8f8b720e904cf40cd12970e89325716cf3ccf2caf04cb0898e2ca8,
    0x1aadd54bcea957964edcc5f5238e2932cb4da20c86f2e1dd0d854124918b1ca5ea9,
    0x27b0cbb44abcec8543a08ec60bd54aed22b20cee279279f6c0a1bde7108dcdc79e9,
    0xbd3542f58895c1ab219c180d61d9b4c9da74eff853a15352a367,
    0x3c70dc35042acd03a6ff46350c8af7352da379015170b3c2a7318dbc2d26d03112b2c11faa,
    0x1bb0650c4a6cdb8328a4d227ac2d893989c4606cb9bb621e98674c1770d333eb969], ?_⟩
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 40000000 in
theorem high521 : High 521 (521^2) := by
  refine ⟨[
    0x9ff19a1538a37ab8ddb4459137ce7fc4d792d5cdd3096591de536199ed371b233137acc9f3cccf52b,
    0x152faf6ed0156f704e72d48f100dd492e94f2d5651296e4d986febadc8e8,
    0x1210ec2b68d11194f2d20daeae6fadedee949334910c482baed419f1d228,
    0x2711faeccee12885405f0e0783d596d63d2f0d8c274b51d4cf7ac2ea33cdad7bbe9,
    0x278ff813dd76fd7d482492984bd55ee648362110091c89f0ec65bbdd6f3b4d3b769,
    0x92ea634c2de53a82c17ba5cfeacff75a1c850e89444542355867,
    0x452fabd318b1d223eb08428c3466f2430fb38b192d9233df16c56bb4baeb464fbad52e1d6a,
    0x3f702b8acb28cfdbfd0d436f0c231e4c2fcc2ef821ccd3b0d0c93d55011ce5b50f197566ea,
    0x244f058c5352fc66b7677565c36a99426a2c1f74d842a5d3538d3de290b5637ade9,
    0x9650e9d8363638e362cc4094ac1e0ab5a8f0f0f68bfbc188f9f81d7978efec83ce8bcbedb93a9deeb,
    0x75b08a7c3b9b1b1d9e750683ce925f431719319febc6c92f660cda181af869f3af921369a1cccc72b,
    0x784dadb4c124c2e12243c37895ba303f6aa725dea4bcda4fce165907a0d3a5c3b847304d98a5453eb,
    0x40bce8f88ad1151d1abe1acb30d0b0f8fd510832403b34c2a52add56ee8,
    0x26eee5a4125b0b8834e36e962c3a151e7935a170a6d565efb66eb89f9185a4f90e9,
    0x2110f9d4ce472778c2dd5017ec065eff9fb45a69375af5f9277bc5db31c4dc08fe9], ?_⟩
  decide +kernel


set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem high_enum : ∀ i : Fin 708, let p := i.val
    p.Prime → (p-1) % 29 ≠ 0 →
    ((p^2-1) % 29 = 0 → p=173 ∨ p=347 ∨ p=463 ∨ p=521) ∧
    (p^4 ≤ 500000 → (p^4-1) % 29 = 0 → p=17) ∧
    (p^7 ≤ 500000 → (p^7-1) % 29 ≠ 0) ∧
    (p^14 ≤ 500000 → (p^14-1) % 29 ≠ 0) := by
  decide +kernel

theorem high_classify {p f : ℕ} (hp : p.Prime)
    (hf : f=2 ∨ f=4 ∨ f=7 ∨ f=14)
    (hd : ∀ d : ℕ, 29 ∣ p^d-1 → f ∣ d*29)
    (hc : (p^f-1).Coprime 29 → f ∣ 1) (hb : p^f ≤ 500000) : High p (p^f) := by
  have hl : 2 ≤ f := by omega
  have hn : ¬ f ∣ 29 := by rcases hf with rfl|rfl|rfl|rfl <;> decide
  have h1 : (p-1) % 29 ≠ 0 := by
    intro h
    apply hn
    simpa using hd 1 (by rw [pow_one];exact Nat.dvd_of_mod_eq_zero h)
  have h2 : (p^f-1) % 29 = 0 := by
    by_contra hn'
    have hco : (p^f-1).Coprime 29 := by
      rw [Nat.coprime_comm,(show Nat.Prime 29 by decide).coprime_iff_not_dvd]
      exact fun h => hn' (Nat.mod_eq_zero_of_dvd h)
    have := Nat.eq_one_of_dvd_one (hc hco)
    omega
  have hsmall : p < 708 := by
    by_contra! h
    exact (show 500000 < 708^2 by decide).not_ge
      ((Nat.pow_le_pow_left h 2).trans ((Nat.pow_le_pow_right hp.pos hl).trans hb))
  obtain ⟨e2,e4,e7,e14⟩ := high_enum ⟨p,hsmall⟩ hp h1
  rcases hf with rfl|rfl|rfl|rfl
  · rcases e2 h2 with h|h|h|h
    · exact (show p=173 from h).symm ▸ high173
    · exact (show p=347 from h).symm ▸ high347
    · exact (show p=463 from h).symm ▸ high463
    · exact (show p=521 from h).symm ▸ high521
  · exact (show p=17 from e4 hb h2).symm ▸ high17
  · exact (e7 hb h2).elim
  · exact (e14 hb h2).elim

end Fermat529.DCert
