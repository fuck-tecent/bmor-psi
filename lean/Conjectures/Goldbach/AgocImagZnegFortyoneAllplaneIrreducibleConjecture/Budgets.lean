import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.ProbabilityTable

open Finset
noncomputable section
namespace SieveCertificate

open Mine41
open scoped Classical

def kNat (n : ℕ) : ℕ := 1000000000000000000000 / (pTab (n+1)-1000000000000) + 1
def fee (n : ℕ) : ℝ := (kNat n:ℝ) / 100000

def digitCheck (j : ℕ) : Bool :=
  Nat.blt 1000000000000 (pTab (j+1161+1)) && Nat.ble (pTab (j+1161+1)) 10000000000000000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
theorem digit_correct : everyBelow digitCheck 2840 = true := by decide +kernel

theorem digit_bounds {n : ℕ} (h : 1161 ≤ n) (h' : n ≤ 4000) :
    1000000000000 < pTab (n+1) ∧ pTab (n+1) ≤ 10000000000000000 := by
  have he := everyBelow_spec digit_correct (n-1161) (by omega)
  rw [digitCheck,Nat.sub_add_cancel h,Bool.and_eq_true] at he
  simpa only [Nat.blt_eq,Nat.ble_eq] using he

theorem fee_bounds {n : ℕ} (h : 1161 ≤ n) (h' : n ≤ 4000) :
    0 < F n ∧ (F n)⁻¹ ≤ fee n ∧ 1 ≤ fee n := by
  obtain ⟨hl,hu⟩ := digit_bounds h h'
  have hl' : (1000000000000:ℝ) < pTab (n+1) := by exact_mod_cast hl
  have hu' : (pTab (n+1):ℝ) ≤ 10000000000000000 := by exact_mod_cast hu
  have hp : 0 < F n := by unfold F; linarith only [hl']
  have hq : F n ≤ 1 := by unfold F; linarith only [hu']
  have hx : (F n)⁻¹ ≤ fee n := by
    have hmul : 1000000000000000000000 ≤ (pTab (n+1)-1000000000000) * kNat n :=
      (Nat.lt_mul_div_succ _ (Nat.sub_pos_of_lt hl)).le
    have he : (1000000000000000000000:ℝ) ≤
        (↑(pTab (n+1)-1000000000000:ℕ):ℝ) * kNat n := by exact_mod_cast hmul
    rw [Nat.cast_sub hl.le] at he
    push_cast at he
    rw [← one_div,div_le_iff₀ hp,fee,F]
    linarith only [he]
  refine ⟨hp,hx,le_trans ?_ hx⟩
  rw [← one_div,le_div_iff₀ hp,one_mul]
  exact hq

theorem F_tail : 1 - 1/1500 ≤ F 3930 := by
  have h : 9994333333333334 ≤ pTab (3930+1) := by decide +kernel
  have he : (9994333333333334:ℝ) ≤ pTab (3930+1) := by exact_mod_cast h
  unfold F
  linarith only [he]

end SieveCertificate
end

open Finset
noncomputable section
namespace SieveCertificate

open Mine41
open scoped Classical

def gTabBlock (n : ℕ) : ℕ :=
  bif Nat.blt n 384 then
    bif Nat.blt n 128 then
      0xe8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a5100000000000000
    else
      bif Nat.blt n 256 then
        0x121858d91801209ae3987d11faf4c2d2b11ec2c56d1a11dd54d701811ce6e2481811bf782011611b072aa10511a15da27b1119238e8ea61183045c9181173bfdc3c811646b464e611550678bf9114591511bf11360bac814112675679d11116ce5eab01107166d72d10f74d6f46510e7733eff810d787b6fe610c78ab127010b77c06df410a75b910ca109729281231086e4a3cdf10768ddb96e106624a63a61055a8d9f9c10451a4c87f103478d306c1023c4420471012fc6d78e10022128c300ff13246a5e0fe02f994600fcf18f22640fbdee222510facaef97930f9b5b47aec0f89f2dba3f0f78758385e0f66e30ccd10f553b443a40f437df5d2a0f31aaecdc60f1fc1f3db20f0dc2d48bf0efbad57e1a0ee9814600d0ed73e663bc0ec4e47f0e50eb2735619b0e9feab02000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a510000e8d4a51000
      else
        0x180621f389a17fc616bf4217f29a56e9517e8ccab95117def86111517d51d6e65f17cb3bca88917c1536c5c417b7644ab1917ad6e5c46117a37197c4517996df3c39178f6366c7b178551e740c177b396b8af177119e9ee61766f3589ed175cc5adbb7175290df4eb174854e34df173e11af9961733c739fba1729757829b171f1c5fc291714bbe64f0170a540141616ffe4a5f5516f56dc9af816eaef619d716e06962d5116d5dbc254b16cb467502816c0a96fac616b604a707c16ab580fb1316a0a39e2c01695e746e23168b22fe240168056b827b16758269092166aa604c9a165fc17f4f91654d4cc6611649dfdfbca163ee2ace6e1633dd275c41628cf42779161db8f176c16129a277a9160772d786015fc42f47e415f10a712a315e5c94031e15da7f541e715cf2c9f59915c3d1142d115b86ca4c2915acff4323215a188e136d15960970c43158a80e3702157eef2abd3157354380b51567affc975155c02697a615504b6fa9d15448afff681538c10b0c5152ced8171e1521105387e1515297188b150938cb87d14fd3e5171914f139f30a514e52b9fee214d9134790314ccf0d93a414c0c4440c314b48d76fb614a84c60d21149c00f02ef148fab1384814834ab91871476dfcf031146a6a432eb145dea0357114515efd0891444c91d9fe14382852491142b7c87ff0141ec5ab8ac141203a982d1405366e4a813f85de611113eb79fcd1413de8a9e50513d18fb61d713c4892f90e13b776f5cb413aa58f3b4b139d2f13fc2138ff9411671382b7653d91375696a6fd13680f3a6ee135aa8bebef134d35e0a5f133fb6892a913322aa113413249210e571316ecc0e4713093a9910a12fb7b8126512edaf609cd12dfd61ea5612d1efa22a212c3fbd1cd112b5fa93e7012a7ebce8661299cf676e2128ba544149127d6d49a23126f275cf0a1260d3628931252713ea3d124400d525c12358209a041226f4bf4f4
  else
    bif Nat.blt n 640 then
      bif Nat.blt n 512 then
        0x1d0bf5fccb41d016cd47a31cf6e46ae241cec5cc5c811ce1d5eb0151cd74fe07501ccccaac1bc1cc24653ffd1cb7c2de3d71cad40510331ca2beb291f1c983e093d61c8dbe5b6c01c833faf9791c78c20c4d31c6e45782da1c63c9f9edb1c594f985631c4ed65a4481c445e46aab1c39e7648fd1c2f71bb1021c24fd515d91c1a8a2ebfc1c10185a9471c05a7dc4fe1bfb38bb7cf1bf0caffbd91be65eb0caf1bdbf3d675f1bd18a78a761bc7229f6051bbcbc52ba61bb2579ae831ba7f4803591b9d930b0801b933343def1b88d5335411b7e78e21bd1b741e5905a1b69c5a0fc51b5f6ec30691b5519c84721b4ac6b9fd71b4075a185d1b36268859f1b2bd9781151b218e7a6191b1745991ef1b0cfede3cd1b02ba53cdf1af878040511aee37f93541ae3fa3dd281ad9bedc7211acf85dfcaf1ac54f52b681abb1b4030c1ab0e9b35921aa6bab772b1a9c8e57e4e1a9264a03be1a883d9c2951a7e195784b1a73f7de4bf1a69d93ca401a5fbd7ed981a55a4b16131a4b8ee0d8a1a417c1a06c1a376c69dc81a2d5fdd7571a2356821861a1950653821a0f4d947411a054e1d98c19fb520ea0d19f15975b5719e764612f319dd72df96c19d384ffa5a19c99ad046e19bfb46097f19b5d1bfe9619abf2fdbfa19a21829d3e1998415414f198e6e8ca7f19849fe3e94197ad56a6d719710f3102219674d48aec195d8fc2b5a1953d6b094f194a222407a1940722f0641936c6e3c84192d2054c4b19237e94b381919e1b68e8191049cd9251906b6ed3fc18fd29295ca18f3a095f5218ea1d475cf18e09f5230718d726cb55c18cdb3c7fe418c4465da7b18badea21d718b17cab79f18a8209027f189eca66e3e18956e3c3bf188c0c087171882a3c3b69187935662e7186fc0e7ecd18664640f5e185cc5693e518533e58aaf1849b10710a18401d6c3421836837fc9e182ce33975d18233c90cb518198f7d4cf180fdbf66c4
      else
        0x2252ba2669922483d3977f223dc01cc69223342cedb42228c54e348221e47994932213c9ae88c22094b8c5ae21fecd311f621f44e9b2e221e9cfc8d6e21df50b861321d4d1680c421ca51d60ec21bfd20096c21b551e5c9921aad183c3821a050d897e2195cfe250c218b4e9eeee2180cd0c69621764b28add216bc8f19fe216146651932156c380e94214c4042d552141bca8980213738afe15212cb45656621222f999142117aa7720e210d24ec88b21029ef740920f81894b4920ed91c244c20e30a7d45020d882c2fcd20cdfa90a7020c371e371b20b8e8b87dd20ae5f0cdf320a3d4dd9c020994a2cd6a208ebefcb782084334f6d32079a7272c7206f1a8630520648d6eba42059ffe3121204f71e58602044e3786b0203a549e1c8202fc558fcc202535ab74a201aa597f4020101520f1a20058448eb41ffaf31265b1ff0617fecf1fe5cf941441fdb3d517621fd0aabab481fc617d278d1fbb849b7421fb0f1185f01fa65d4bf9e1f9bc9390cf1f9134e26851f86a04ae421f7c0b7560a1f717664c631f66e11c0571f5c4b9e1781f51b5edfde1f47200ec2a1f3c8a037871f31f3cf3ae1f275d752e41f1cc6f87ff1f12305c6641f0799a420b1efd02d2f821ef26bec3ec1ee7d4f35041edd3deb91e1ed2a6d872a1ec80fbd6b41ebd789dfe91eb2e17db951ea84a603271e9db3490b41e931c3bef51e88853c94e1e7dee4ebcc1e7357763291e68c0b6ccd1e5e2a146d11e5393930001e48fd367db1e3e6702e991e33d0fc52a1e293b26d391e1ea5869301e14101fc371e097af6a3a1dfee60f7e71df4516eab51de9bd188e31ddf291197c1dd4955e4581dca02032211dbf6f04c541db4dc67d431daa4a310191d9fb8650da1d952708c6a1d8a962108d1d8005b2be81d7575c2e081d6ae6567621d6057729561d55c91c6331d4b3b5913a1d40ae2de9f1d3621a038f1d2b95b56301d210a72da81d167fde21b
    else
      bif Nat.blt n 768 then
        0x278fb0414612785352b581277aba1e51027703f1a46b2765c41f4de275b492d7a72750ce44df4274653658e3273bd88f98227315dc30ce2726e2fffb4271c68467102711ed967ab270772f023e26fcf85377026f27dc07d526e803373ee26dd88b7c2b26d30e420e726c893d626b26be19740eb26b39f1bc8726a924cd54b269eaa88b2e2694304de112689b61cdc1267f3bf59f42674c1d8249266a47c464a265fcdba56a265553b9f03264ad9c325826405fd5e952635e5f22cc262b6c17df62620f246ef32616787f48a260bfec0d672601850b81b25f70b5f31d25ec91bbcc725e2182135925d79e8f4f525cd2505fa125c2ab8514525b8320c7ac25adb89c08225a33f339552598c5d2f93258e4c7a08a2583d328969257959de73d256ee09b6f32564675f5542559ee29f09254f74fb0962544fbd265d253a82afc9c25300992f6b2525907babe251b1769a6225109e5c9ff2506255451524fbac506fd24f13350ae724e6ba54bda24dc415c4b524d1c86702b24c74f748c424bcd6848de24b25d96aaa24a7e4aa82c249d6bbfb3a2492f2d5d7c248879ec86b247e010355024738819d4324690f2f92a245e96441bb24541d56f772449a467aac243f2b75b732434b2809b0242a3987d11241fc08ad0c241547890e0240ace81f9224005574fee23f5dc6188523eb6346fad23e0ea24b7e23d670fa1d423cbf7c684c23c17e8944323b70541ad623ac8bef0e123a21290afd23979925d7e238d1fadc762382a627bb023782c92eaf236db2ee8b023633939ca62358bf73d39234e459bcc72343cbb0d60233951b20c8232ed79e87223245d755812319e3358c8230f68de2c52304ee6e3a222fa73e4b3522eff9408fc22e57e80c1d22db03a436422d088a9d4222c60d907cb22bb92570b622b116fc55922a69b7f2a9229c1fde53a2291a41893a2287282ca72227cac1944322722fdd1a62267b376d27225d36e50e7
      else
        0x28df22b399a28d4a6c0bca28ca2ad272328bfaee8e6f28b5330446f28aab724bdc28a03b4a7652895bf759b1288b43a655e2880c7dcd0028764c19322286bd05ba45286154a44e12856d8f3563284c5d48e2e2841e1a519b283766081f9282cea7218b28226ee32892817f35b721280d77db1752802fc6239b27f880f0f9d27ee058777a27e38a25d2527d90ecc28227ce937a96b27c418313ad27b99cf030627af21b792727a4a6877b5279a2b60046

def gTab (n : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (gTabBlock n) (44 * Nat.mod n 128)) 17592186044416

-- Cumulative bounds for class-conditioned sums over rough ideals.
def gNat (j : ℕ) : ℕ := gTab (j+1) - gTab j
def highTest (j : ℕ) : Bool :=
  Nat.ble (gTab j) (gTab (j+1)) && Nat.ble (gTab (j+1-200)) (j * gNat j)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem high_correct : everyBelow highTest 799 = true := by decide +kernel

theorem high_begin : gTab 0 = 0 ∧ gTab 1 = 1000000000000 := by decide +kernel

def G (j : ℕ) : ℝ := (gNat j:ℝ) / 1000000000000
theorem G_nonneg (j : ℕ) : 0 ≤ G j := by unfold G; positivity

theorem G_one : G 0 = 1 := by
  rw [G,gNat,high_begin.1,high_begin.2]
  norm_num

theorem high_spec {j : ℕ} (hj : j < 799) :
    gTab j ≤ gTab (j+1) ∧ gTab (j+1-200) ≤ j * gNat j := by
  simpa only [highTest,Bool.and_eq_true,Nat.ble_eq] using everyBelow_spec high_correct j hj

theorem G_sum (j : ℕ) (h : j ≤ 799) :
    (∑ r ∈ range j, G r) = (gTab j:ℝ) / 1000000000000 := by
  calc
    _ = ∑ r ∈ range j, stepMass gTab 1000000000000 r := by
      apply sum_congr rfl
      intro r hr
      have hx := mem_range.mp hr
      rw [G,gNat,Nat.cast_sub (high_spec (hx.trans_le h)).1,stepMass]
      push_cast
      rfl
    _ = _ := by rw [sum_step,high_begin.1]; norm_num

theorem G_recur {j : ℕ} (hj : j ≤ 798) :
    (∑ r ∈ range (j+1-200), G r) ≤ (j:ℝ)*G j := by
  rw [G_sum _ (by omega),G,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (high_spec (by omega : j < 799)).2)
    (by norm_num)

end SieveCertificate
end

open Finset
noncomputable section
namespace SieveCertificate

open Mine41
open scoped Classical

def subtotal (f : ℕ → ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j b => b+f j) n

theorem subtotal_eq (f : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, (f j:ℝ)) = (subtotal f n:ℝ) := by
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [sum_range_succ,ih,show subtotal f (n+1) = subtotal f n + f n by rfl,
      Nat.cast_add]

def slot (j : ℕ) : ℕ := 615 * (1579 - j) / 400 - 39
def stage (j : ℕ) : ℕ := 615 * (691 + 50*j) / 200 - 39
def debit (j : ℕ) := gNat j * (kNat (slot j) + 10)
def charge (j : ℕ) := (132 + 8*j) * (kNat (stage j) - 100000)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem debit_ok :
    subtotal debit 799 ≤ subtotal debit 200 + 250000000000000000 := by decide +kernel

theorem charge_ok : subtotal charge 12 ≤ 4500000 := by decide +kernel

def price (j : ℕ) : ℝ := fee (slot j) + 1/10000
def jump (j : ℕ) : ℝ := (132 + 8*(j:ℝ)) / 1000
def loss (j : ℕ) : ℝ := fee (stage j) - 1

theorem price_pos (j : ℕ) : 0 < price j := by
  unfold price fee
  positivity

theorem stage_bounds {j : ℕ} (h : j < 12) : 1161 ≤ stage j ∧ stage j ≤ 4000 := by
  unfold stage
  omega

theorem slot_bounds {j : ℕ} (h : j ∈ Ico 200 799) : 1161 ≤ slot j ∧ slot j ≤ 4000 := by
  rw [mem_Ico] at h
  unfold slot
  omega

theorem loss_nonneg {j : ℕ} (h : j < 12) : 0 ≤ loss j :=
  sub_nonneg.mpr (fee_bounds (stage_bounds h).1 (stage_bounds h).2).2.2

theorem rough_budget : (∑ j ∈ Ico 200 799, G j * price j) ≤ 5/2 := by
  have he (j : ℕ) : G j * price j = (debit j:ℝ) / 100000000000000000 := by
    unfold G price fee debit
    push_cast
    ring
  have hu : (subtotal debit 799:ℝ) ≤ subtotal debit 200 + 250000000000000000 := by
    exact_mod_cast debit_ok
  simp_rw [he]
  rw [← sum_div,sum_Ico_eq_sub _ (by decide),subtotal_eq,subtotal_eq]
  linarith only [hu]

theorem main_budget : (∑ j ∈ range 12, jump j * loss j) ≤ 45/1000 := by
  have he (j : ℕ) (hj : j ∈ range 12) : jump j * loss j = (charge j:ℝ) / 100000000 := by
    have hx := loss_nonneg (mem_range.mp hj)
    unfold loss fee at hx
    have hl : 100000 ≤ kNat (stage j) := by
      have hh : (100000:ℝ) ≤ (kNat (stage j):ℝ) := by linarith
      exact_mod_cast hh
    unfold jump loss fee charge
    rw [Nat.cast_mul,Nat.cast_sub hl]
    push_cast
    ring
  have hu : (subtotal charge 12:ℝ) ≤ 4500000 := by exact_mod_cast charge_ok
  rw [sum_congr rfl he,← sum_div,subtotal_eq]
  linarith only [hu]

end SieveCertificate
end
