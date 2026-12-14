import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

/- Register checks adapted from wanyank be18a54a4 and 1t1b5i7 97e63d23f, Apache-2.0. -/
namespace QuadAP.Regs
open PrimePowerAP PrimePowerAP.Registers PrimePowerAP.BinTransfer PrimePowerAP.Long
open PrimePowerAP.Edges PrimePowerAP.TileEdges

private abbrev fine : ℕ+ := 16777216
private abbrev unitFine : ℕ := 1461501724443191446112412327589735625960447244242

private theorem unitFine_ok : Covers fine 1 (unit unitFine) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 16777216 by norm_num) 9
  have hi := Real.exp_bound' (n:=9) (show (0 : ℝ) ≤ 1 / 16777216 by norm_num)
    (show (1 : ℝ) / 16777216 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (unitFine : ℝ) ≤ scale * Real.exp (1 / 16777216) ∧
    scale * Real.exp (1 / 16777216) ≤ ((unitFine + 1 : ℕ) : ℝ)
  norm_num only [unitFine, scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

private theorem descend_index (s k j : ℕ) (hj : j < 2 ^ k) : descend s k j = atIndex s j := by
  induction k generalizing j with
  | zero =>
    have z : j = 0 := by simpa using hj
    subst j
    rw [descend, atIndex]
    simp
  | succ k ih =>
    have lo : j / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2 (by simpa only [pow_succ] using hj)
    rw [descend, atIndex, ih _ lo]

private def checkLog (n j : ℕ) : Bool :=
  let l := descend unitFine 29 j
  let u := descend unitFine 29 (j + 1)
  Nat.blt (j + 1) 536870912 && exactEdge l && exactEdge u && Nat.ble (up l.1) n && Nat.blt n (up u.1)

private theorem checkLog_ok {n j : ℕ} (hn : 0 < n) (h : checkLog n j = true) :
    logBin fine n = j := by
  simp only [checkLog, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq] at h
  have bound : j + 1 < 2 ^ 29 := h.1.1.1.1
  rw [descend_index _ _ _ bound, descend_index _ _ _ ((Nat.lt_succ_self j).trans bound)] at h
  apply Mesh.pins_sound unitFine_ok hn
  simp only [Mesh.pins, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨⟨⟨h.1.1.1.2, h.1.1.2⟩, h.1.2⟩, h.2⟩

private def indexRate (q : ℕ) : ℕ :=
  if q = 12 then 0 else if Even4AP.refMod q = 9 then 1 else if Even4AP.refMod q = 25 then 2 else 3

private theorem rate_facts {q : ℕ} (hm : Even4AP.Good q) :
    indexRate q ≤ 3 ∧ ((16 * Even4AP.rate q : ℕ+) : ℕ) * 2 ^ indexRate q = (fine : ℕ) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem log_reduce {q : ℕ} (hm : Even4AP.Good q) (n : ℕ) :
    logBin (16 * Even4AP.rate q) n = logBin fine n / (2 ^ indexRate q) := by
  unfold logBin
  rw [← Nat.floor_div_natCast, ← (rate_facts hm).2, Nat.cast_mul]
  congr 1
  have hp : (0 : ℝ) < ((2 ^ indexRate q : ℕ) : ℝ) := by positivity
  rw [eq_div_iff hp.ne']
  ring

def binB (q : ℕ) : ℕ := 347678707 / 2 ^ indexRate q

theorem binB_eq {q : ℕ} (hm : Even4AP.Good q) :
    binB q = logBin (16 * Even4AP.rate q) 1000000000 := by
  have h : logBin fine 1000000000 = 347678707 := checkLog_ok (by decide) (by decide +kernel)
  rw [log_reduce hm, h]
  rfl

/- The low byte is the rank at zero. Each following byte indexes the row
after processing one more divisor. A row contains the inverse sum lower
bound in 49 bits, then four 34-bit negated logarithmic sums, and finally
the newest 27-bit logarithmic bin at full resolution. -/
private def rankAt (n : ℕ) : ℕ :=
  (0x9c9c9c9c9b9b9b9b9b9b9a9a9a9a9a9a9a9a9999999999999898989898989797979796969696969696969696969696969595959595959494949494949393939392929292929292929191919191919191919190909090909090908f8f8f8f8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8d8d8d8d8c8c8b8b8b8b8a8a8a8a8a8a8a8a8a8a8a8a8a8a8989898988888787878786868686868686868686868686868585858585858585858584848383838382828181818181818181818180807f7f7f7f7f7f7f7f7f7f7f7f7e7e7e7e7e7e7e7e7e7e7d7d7d7d7d7d7d7d7d7d7d7d7d7d7c7c7c7c7b7b7b7b7b7b7b7b7a7a7a7a79797979797978787878787878787777777776767676767675757575757574747474747474747373737373737373737372727272727272727171717171717171717170707070707070706f6f6f6f6f6f6e6e6e6e6d6d6d6d6d6d6d6d6d6d6d6d6c6c6b6b6b6b6b6b6a6a6a6a6a6a6969696968686767676767676767676766666666666666666666666665656464646463636363636362626262626261616060606060605f5f5f5f5f5f5e5e5e5e5e5e5e5e5e5e5d5d5d5d5d5d5c5c5b5b5b5b5b5b5a5a5a5a5a5a5959595959595959595958585858585857575757575757575757575757575757575756565555555555555555555555555454545454545353535352525252525252525151515150505050505050504f4f4f4f4f4f4f4f4f4f4f4f4e4e4e4e4d4d4c4c4c4c4b4b4b4b4b4b4b4b4a4a4a4a4a4a4949494948484848484847474646464646464646464645454444444444444444444443434343434343434242424241414141414141414040404040403f3f3f3f3e3e3e3e3e3e3d3d3d3d3d3d3c3c3c3c3c3c3c3c3b3b3b3b3b3b3a3a3a3a39393838383838383838383837373737373736363636363636363636363636363535353534343333333332323232323232323232323232323131313131313131313130302f2f2f2f2e2e2e2e2e2e2d2d2c2c2c2c2c2c2b2b2b2b2b2b2a2a2a2a2a2a292929292929292929292828272727272727262626262525242424242323232323232323232323232222222222222222222222222121202020201f1f1e1e1e1e1e1e1e1e1e1e1d1d1c1c1c1c1c1c1b1b1b1b1b1b1a1a1a1a19191919191918181818181817171616161616161616161615151414141414141313131312121212121212121212121212121111111110100f0f0f0f0e0e0d0d0d0d0c0c0c0c0c0c0c0c0b0b0b0b0b0b0a0a0a0a09090909090908080707070706060606060605050404040404040303030303030202020201010101010101010101010101010101010101010101010101010101010101010101010101010101010100 >>> (8 * n)) &&& 255

private def rowAt (i : ℕ) : ℕ :=
  0xdcf3b7e39ae57c81cd72bda2e6b95eaaf35caf4ac6b45cf989fa8dcc244e393fddec1c9feeec2e4ff773af27fbb92c6b878b4b97b3dc7fdea38d17cc99c68be5aee345f2b0f1a2f94dc6bc9ace0a564dc4db6e38633cda1c319e632e18cf2f370c6796f06c0c583d1906dc1b40037f515fe9bfa8af56dfd457856fea2bb806c4f6c6a2a95dbf96f03787085e1bc384254de1c2104ef0e1077e6c92eab375b9db81f7037190ba61b8c85c96dc642e266e321708c6cd6b07582f6db4e39e36ab4aaa1b55a54b8daad2a37ed569511a6d1b7517c2e5db1a286363da38d1b1ed1bd0d8f68dc3ec7b46d7a6d60a9441852daf742e35d016789ae80b32ed7405972eba02caf26da64e66a53fdab104c35629ad71ab14d622d58a6aeceac5356c26dec3fa5c1efda585c234f542549a7aa120ed3d508e2e9ea846746e32cb155c87da10bc4348816261a440b09cd220582a69102c0b06e7a1b07fd8ad9ecafc341b0dc79a0d86daad06c36b168361b4ea6ec20b4b6ecad93606a33ae176f99d70baeaceb85d51675c2e9ec6f0a4cc6c692d91100033417c6c19a0be2cecd05f143e682f89806f542f56814ed8fe6c832d4f3eb996a79ecccb53cf4365a9e797e6f9e679520c3d8d9252326874b519343a518c9a1d269e4d0e92b46fe8caf5e408d85551231fc082218fe04082c7f0201f63f8100607033853205e5d82f424318fdd7918c7eeb3cc63f757ce31fbab4c707f75c52803d81c29c3123c5d79891e2e32c48f16f7e2478b72670cbc0df1589d7f5d6830b7b7c2985bdbd8ac2dedea3e16f6f4887118398d88d7d76e452304bbcd71825de62ec12ef2f660977971e71650e092eced70c0b22fe005b417f002d18bf80166bdfc00b2ca71b32ab7b6e4d6f84182f747fae17ba3fceabdd1fe555ee8ff2167202389d2839d6d08982f09038d178481be2bc240dd1de1206dfc72517773fc94d6bc9ae2e9d9b48174ecd9baba766cbe5d3b3656272a118e4473cd6583622e323cfa97191e74eb8c8f3885c6479bb272f0ebfd8907d643fc02dc710df16e388674b71c431bdb8e2184e7341bb1028c1d5c98fc2d5beee096adf7682b56fbb235ab7dd88c7392bd473843d5622022cf10a18967885042b3c4280359e213f8e73e4f7bcc7d8d4cf1602c86590816432c7c0b21963c2d90cb1d8a74383dac8430d4a495c2c1bf17c960df8b66b06fc5965837e2c28748d05b476f1d44eea82bb19f3195d8cf90eaec67c6a57633e2ca74e23ea17d45d423be62b4777bc15a3bbd62ad1dde94d68eef42075385ce8221bd3e28e02add65dc956eb2e68ab759717d5bacb838758eefacf3c7d38ad262a7374951539ba42ea9cdd1fb54e6e8f5675e63382aeecd35e99a2a09af2b9504d78e4a826bc5654135e22e763e67e1c763d31bd14299fffde94cfffe7ca67fff22d33fff89276971679821bd2d87c4293671f5949b38f36a4d9c77fd26ce3b7c76f07ee67960d27dd7028cd05b7146682d44a3341686d19a0b3b6774aa439edefd20b1aa2863c6cb1431e35e6a18f1ad850c78d64477a5ca52da5ad1ae25027fac13d93fd6097a9feb04a2cff58249878023988a715d1387102791ea2a93c8f50e49e47a8584f23d4246785fb6cb7ba0d0d90ba27294df19394a6f1e9ca53775ce529bb3478be8e69ad45d090c3426c0e16b936070aee9b03855e4d81c2a78791e826b2d16d06037a26589909932c4c7e0996263d74cb131e42797f50204dfccfccd4c25f068ed92f83470097c1a367cbe0d1ac679e0b11fec9ccfb401c2588828312c4413ac962209bdcb1104d787a43d6b128a4cf691462520a8821290543a49482a1b9ca4150d5a7aa7494a3704cf1d75e24b8f3f7925c79f5292e3cf90c971e7c127b0ba5cf81e6ceeaa842451653c9228b297a914594a4c8a2ca4b27b70f097b7b6ced123223e9efe811f4f7ed88fa7bf53c7d3dfa2c7bd6dcaf9b0cce505462382875611c143a4a8e0a1d0d47050e7f87c3d1a309aa6cdb309c231b5f2b918daf8f88c6d7c644636be2b07ca4f67ce06fcd9886e22b485a6915a42cd08ad2165045690b2127d0ed63ab499cd633ec224db9631126dcab48936e542449b729a27d790dd3cebdcd12aae21e707c390f383db8879c1ec443ce0f5b47de3f6dbbe09ccc14a221807e6e10c03f30c8601f96e4300fcb047e4fee6c66bccca5fba211a1dc8908d0ede2846876d9c2343b6607ebcf9ec9d42cc5383220b3caca9059e55f282cf2ae24167956a47f2a62a1d2afcc00340204da1089026d07e4813683dbc09b41e707f98e6bbb9a6cb737181fe7a0ee0ff3d07127f9e83733fcf41b2e80088c056dc4cb1dcfe1f81e7350fc0f394a7e079c8fbf03ce414807a20a6ed1acb011181f1c584d0f8e2c20a7c7160efbe38b071480ece6d111decaaa3a01eb6d7c40f5b6bdc27adb5ecc3d6daf5fa81601441ff6cca527441e5182a68f28c14d879460a57bca30525881d47bee54e9c9be0b61dec596c0ef62cb0677b1656ebbd8b2b12824a249b24a7c963b0c1d877a660ec3bd2d8761de957bb0ef4a5a82c1f3eeea9fc84e7dc1d22c88d8e9164414748b21f5ba4590f4c833b176c505cc82f1aa1cbea14e8e5f50a1c72fa84f9b97d4276e83b8663ae045c77036c1c5a89c10e2d44db0716a26c438b5135c28436302e19c3c70f1301bf6d1a58dfb68cd46fdb465637eda325484b6f14fcc4fc6cdab41b934a1b8dc9a50866e4d282fb7269412285393b9e2d03c6494521b2fe3458d97f19d86cbf8cd8b65fc666c85bc914b10ccc6064261accbea28d665f4c26b32fa4e35997d21886420ac6a244c57e9241a69bb810d34ddbb869a6edc934d376df086c89ce953f1c4aebaa1a06fc378d037e16e681bf0a4340df84ca87516e6a212cc46842819a4a4da0cd2526826692932eb3494991e87ddc3ee3daec444cbe194270b88ca1385766509c2a93284e14f4886b4fd17d44c3fd68018e04e528c70272466381391131c09c83488f978e95e2cc36cbb4187e4f9e0c3f27ca461f93e40b0fc9f1b28988e08b422ac2fe860181c99400c0e4c9b6607264c9b039325fc8a1ad647fae6c2b438017bb19fc8bdd8cf9c5eec67bd2f7633d9a8aaec619bff5c2437bc1759bfe00bacdfeba5d66ff4caeb37fa188b440efe5794c21d8ea16f89e220b7c4f0ca5be27854adf13c25a8bdb6973678bc15d3f816978f5a8b4bc7a8e5a5e3d372d2f1e96e8c7377b4bdacc1363d01636e0ba8b1b7058e58db82b7ac6dc15748d0f22934bf7c0705ac15d6459b8aeb22c985759163d2bac8b1a28dab8ba9e728bfce88215760d6e0abb06b2c55d835872aec1abf48e4bc7c06f9cbf7c67e151626298a8b1310a54589876aa2c4c3708eef36321268bed5a4414b667f58a5b33f6a52d99fa6a96ccfcf08f944a2f7e19be564d61456fd230a2b7e8d8515bf45da8adfa2aa903cc34686a8be004be13f7d1fc09fbe8fa24fdf47c2a7efa3dd290e7e0045a8bbd7d9201398d1d609cc68e724e63472aa731a39129194cb13e3aabcf8b96133a130c899d098284ce84c06267425ff092447e3584f4bc442d412db96af896dcb5424b6e5a9325b72d45892f710b1aecfbbba1b2127d7498893eba48c49f5d23824fae918293ad9de2e2debb5cbfc121f978a890fcbc1e487e5e01a43f2efce946745690ceebb2dab211c1e92a88e0f491e4707a481a383d23d095230da999c5ba3e1e81164525488b2292704591492b22c8a491c95dfeafcf777b9aaf42110733450883999f4441ccceda20e6673296a263030b38b848ec410aa5dca88552ee2242a977052154bb7ee976861770e50b7e0e58104e395408271ca704138e52c209c7292898371e6fc9acb7ac6220ff248e107f9246d83fc923609fe491ace99087fc407d5b7425620f9672af87cb3954e3e59ca9c1f2ce54aa99db39cc431ab5c3f940f3ad184079d68bf43ceb45ef9e75a2f469ab0b2b5bf5ab4a78040edfef87076ff7c0e3b7fbdfc9dbfdefb09b905ed5338fb46d66c0e859bc68742cde0c3a166efb9d0b377aa9c77f24815b5b3f7f380e2b65130715b287038ad942d9c56ca13c9d612bad3598b3448ea0dd1691906e8b48a03745a4461ba2d22029e4dc33e4e8cb307e020d77c6d186bbe366435df1b289aef8d9169f3f97ca1d6db24f15e0d1e42e1068f216e234790b681a3c85b12a033389f4a28b1920800cc51b5606628da8a33146d3c198a369b2a12c68516b41b0d082a0c6c525186362926831b1492b98d8a4930a22b69506c41af8374c0c13ea100609f505c304fa8261827d4104a33082cfe9b5af3f3060bbc285585de142882ef0a13c1778509b6a44071d0f9a5ae6ee820b6488bd05b2445c62d9222db16c9116aea552a75f6f79ade10ce0b0d51488586a8a242c35450a961aa282aa66bec977844ad9930c0ab660c2055b305f02ad982f0956cc175aa78a1b8b2c40ad078d00a5f9429852fca12c297e508e94bf2844ca8aacffbf2bdab426be0a0910628504882f628244174141220b7aa9d0b222fac7a962c0c09b36f2c84d9b794626cdbc9c1366de4baab074b0238a8a910014095ebdcc04af5ee42257af71a12bd7b8acac509ea073d6a867f54090a35cb04851ae3c2428d71712146b896ad9d4a28e631a8129fa08b601d0045b00e6622d8072c116c03940aef0dabd7572a65a1660861f8800430fc3e62187e1ec90c3f0f44b047f9913a79a5ff108080ecb74840765b8c203b2dbf901d96ddcb1b20d5e4fb1a4e7c3c07bbcbec03dde5f481eef2f9e0f7797cd2b3202cd503e5a3c69ae0769580a03b4ac0381da560160ed2b0094b49afef591f4a300006071774bc838bba5cc1c5dd2e00e2ee96e4b6236d549cb0a1ccc4006c5f4bc0362fa5ca1b17d2df0d8be96dcb7b57d0939bfa08d8e606750e59833a872b819d439568cea1ca9ab956ea48d164a0205400624c792031263c7e18931e398c498f1b2bb08edacd82d9de735e05d4b76782ea5bb2c1752dd910ba96ec70bcc0c470b5d19d707bc0585c3cc82c2e1e5416170f250b0b87910be983fd601549c019dc05370b8e829b85c6414dc2e2d0a6e17152c0769d4440dd9b0394a04e90abf8274855ec13a42af109d215774c26ae39e25829746c2c049b88f5024dc4798126e23c7893711e28c46eebae45c3961f858044fe5938227f2c8c113f9641889fcb1fac6b2e29e6a039587d040404d5d082026ae74101357360809ab9a0c90c22081a29944fb3203ba11e801dd08f320ee84795077423c9acb709e715f8c93af112036fea0e01b7f50640dbfa82e86dfd4166cdece408fc2292640840326128501930941e0c984a0c064c25052d075c315a87e8fa2e8a02dce080816e703fc0b7381fb05b9c0fccd319641304de8d6724602950f0c014a878580a543c29852a1e140d5f9c01e864f8bd2844024e5b7981272dbc609396de0849cb6ef8d90f574073ce894b718020872370104391b40821c8d78410e46b2dc4ce91315d58867dfa01c3cc7e00e1e63ec070f31f4038798f98dfcea9f3860e868cd78017f988e00bfcc46c05fe623482ff3119ce369b4c4a682838c474013c5222009e2910c04f148850278a4422e73bdafa2499827b2fc00fa8bfe007d45fee03ea2ff601f517faceb6e374e13d07f0ca1a00b94e66005ca732e02e5399601729ccaeefc4fee5f11a7b3468a0079c815003ce40a601e7205280f390292f4998624bbf9785bc04003c2de0801e16f0200f0b78100785bc06fa0be82fa0be0000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000 >>> (212 * i)

private def rowReg (k i : ℕ) : Reg :=
  if i = 0 then Registers.empty else
  let r := rowAt i
  let il : ℤ := (r &&& 562949953421311 : ℕ)
  let ll : ℤ := -(((r >>> (49+34*k)) &&& 17179869183 : ℕ) : ℤ)
  ⟨il, il + i - 1, 2 - (i : ℤ), ll, ll + i, i⟩

def data (q n : ℕ) : Reg := rowReg (indexRate q) (rankAt n)

private def logAt (n : ℕ) := (rowAt (rankAt n) >>> 185) &&& 134217727

private def stepAt (k n : ℕ) : Bool :=
  decide (rowReg k (rankAt (n+1)) =
    update (rowReg k (rankAt n)) (moeb (n+1)) (logAt (n+1) / 2 ^ k) (n+1))

/- Validate every transition against the imported integer interval update.
An inactive divisor reuses the same row. An active one needs a single
exponential enclosure, then all four resolutions are checked. -/
private def validAt (n : ℕ) : Bool :=
  if moeb (n+1) = 0 then rankAt (n+1) == rankAt n
  else checkLog (n+1) (logAt (n+1)) && (List.range 4).all (fun k => stepAt k n)

private def run (s m : ℕ) : Bool := (List.range m).all (fun i => validAt (s+i))

private theorem valid_slice {s m n : ℕ} (ok : run s m = true) (hl : s ≤ n) (hu : n < s + m) :
    validAt n = true := by
  have h := List.all_eq_true.mp ok (n-s) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hl] using h

private theorem step_eq {q n : ℕ} (hm : Even4AP.Good q) (ok : validAt n = true)
    (ih : data q n = record (16 * Even4AP.rate q) n) :
    data q (n+1) = record (16 * Even4AP.rate q) (n+1) := by
  rw [record, ← ih]
  by_cases hz : moeb (n+1) = 0
  · simp only [validAt, hz, ite_true, beq_iff_eq] at ok
    rw [hz, no_change, data, ok]
    rfl
  · simp only [validAt, hz, ite_false, Bool.and_eq_true_iff] at ok
    have hk := List.all_eq_true.mp ok.2 (indexRate q) (List.mem_range.mpr (Nat.lt_succ_of_le (rate_facts hm).1))
    rw [log_reduce hm, checkLog_ok (Nat.succ_pos _) ok.1]
    exact of_decide_eq_true hk

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem test0 : run 0 250 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem test1 : run 250 250 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem test2 : run 500 250 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem test3 : run 750 250 = true := by decide +kernel

private theorem validated {n : ℕ} (hn : n < 1000) : validAt n = true := by
  by_cases h : n < 250
  · exact valid_slice test0 (by omega) (by omega)
  by_cases h' : n < 500
  · exact valid_slice test1 (by omega) (by omega)
  by_cases h'' : n < 750
  · exact valid_slice test2 (by omega) (by omega)
  exact valid_slice test3 (by omega) (by omega)

theorem data_eq {q n : ℕ} (hm : Even4AP.Good q) (hn : n ≤ 1000) :
    data q n = record (16 * Even4AP.rate q) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact step_eq hm (validated hn) (ih (by omega))

private theorem eq_or_nz_lt (R : ℕ+) {a b : ℕ} (h : a ≤ b) :
    record R b = record R a ∨ (record R a).nz < (record R b).nz := by
  induction b, h using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ b _ ih =>
    rw [record]
    by_cases hz : moeb (b+1) = 0
    · rw [hz, no_change]
      exact ih
    · right
      simp only [update, hz, ite_false]
      rcases ih with e | lt
      · rw [e]
        exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt lt

/- Equality of the two nonzero counts allows a single register record
to serve all nodes between both endpoints of a page. -/
theorem quiet {q d n d' : ℕ} (hm : Even4AP.Good q) (hd' : d' ≤ 1000)
    (h : d ≤ n) (h' : n ≤ d') (hquiet : (data q d).nz = (data q d').nz) :
    data q n = data q d := by
  rw [data_eq hm (h.trans (h'.trans hd')), data_eq hm hd'] at hquiet
  rw [data_eq hm (h'.trans hd'), data_eq hm (h.trans (h'.trans hd'))]
  rcases eq_or_nz_lt (16 * Even4AP.rate q) h with e | lt
  · exact e
  rcases eq_or_nz_lt (16 * Even4AP.rate q) h' with e | lt'
  · rw [e] at hquiet
    exact (lt.ne hquiet).elim
  · exact ((lt.trans lt').ne hquiet).elim

def Cd (q J x d : ℕ) : Boxes.Box :=
  centerUse (16 * Even4AP.rate q) 1000000000 x (16*J-1) (binB q) (data q d)

def C (q J x : ℕ) : Boxes.Box := Cd q J x (x / 1000000000)

def z (q x : ℕ) : ℕ := (data q (x / 1000000000)).nz

theorem Cd_eq {q J x d : ℕ} (hm : Even4AP.Good q) (hx : x ≤ 1000999999999)
    (hj : logBin (16 * Even4AP.rate q) x = 16*J-1)
    (hd : data q (x / 1000000000) = data q d) :
    Cd q J x d = Center.center (16 * Even4AP.rate q) 1000000000 x := by
  rw [Cd, ← hj, binB_eq hm, ← hd, data_eq hm (by omega), center_use]

theorem zd_eq {q x d : ℕ} (hm : Even4AP.Good q) (hx : x ≤ 1000999999999)
    (hd : data q (x / 1000000000) = data q d) :
    (data q d).nz = (nonzeroDivs 1000000000 x).card := by
  rw [← hd, data_eq hm (by omega), nz_use]

theorem C_eq {q J x : ℕ} (hm : Even4AP.Good q) (hx : x ≤ 1000999999999)
    (hj : logBin (16 * Even4AP.rate q) x = 16*J-1) :
    C q J x = Center.center (16 * Even4AP.rate q) 1000000000 x := Cd_eq hm hx hj rfl

theorem z_eq {q x : ℕ} (hm : Even4AP.Good q) (hx : x ≤ 1000999999999) :
    z q x = (nonzeroDivs 1000000000 x).card := zd_eq hm hx rfl


theorem Cd_lo (q J x d : ℕ) (h : 0 ≤ (data q d).il) :
    (Cd q J x d).lo = (x : ℤ) * ((data q d).il *
      (((16*J-1 : ℕ) : ℤ) - ((16 * Even4AP.rate q : ℕ+) : ℕ))) + (Cd q J 0 d).lo := by
  simp only [Cd, centerUse, Boxes.sub, Boxes.add, Boxes.neg, Boxes.posProd, Boxes.times,
    Boxes.point, h, Int.natCast_nonneg, ite_true, Nat.cast_zero, zero_mul, ite_self, zero_add, sub_eq_add_neg]

theorem Cd_hi (q J x d : ℕ) (h : 0 ≤ (data q d).iu) :
    (Cd q J x d).hi = (x : ℤ) * ((data q d).iu *
      (((16*J-1 : ℕ) : ℤ) + 1 - ((16 * Even4AP.rate q : ℕ+) : ℕ))) + (Cd q J 0 d).hi := by
  simp only [Cd, centerUse, Boxes.sub, Boxes.add, Boxes.neg, Boxes.posProd, Boxes.times,
    Boxes.point, h, Int.natCast_nonneg, ite_true, Nat.cast_zero, zero_mul, ite_self, zero_add, sub_eq_add_neg]

theorem Cd_zero (q J J' d : ℕ) : Cd q J 0 d = Cd q J' 0 d := by
  simp only [Cd, centerUse, Boxes.times, Nat.cast_zero, zero_mul]

end QuadAP.Regs
