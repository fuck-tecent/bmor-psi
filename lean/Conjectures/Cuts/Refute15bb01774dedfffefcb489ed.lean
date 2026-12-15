import Mathlib
-- Sieve and bit counting adapted from the published FibMask proof at commit
-- 0c87a8d153c6a15539df48549991c3f48c6aa43a.
namespace Spec
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

def row (b : Bool) (d : ℕ) : ℕ :=
  let w := pat d (19 - Nat.log 2 d)
  if b then (w <<< (132371 % d)) &&& (2^(132371-d)-1) else w <<< (2*d)
def bad (b : Bool) : ℕ → ℕ
  | 0 => if b then 0 else 3
  | j+1 => bad b j ||| row b (j+2)
def bits (b : Bool) := (2^264742 - 1) ^^^ ((bad b 513) &&& (2^264742 - 1))
def count : ℕ → ℕ → ℕ
  | 0, x => x  %  2
  | k+1, x => if x = 0 then 0 else
    count k (x  %  (2^(2^k))) + count k (x >>> (2^k))
lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

lemma span (d : ℕ) (hd : 2 ≤ d) : 264742 ≤ d * 2^(19 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^19 := by decide
    _ ≤ 2^(Nat.log 2 d + (19 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma hit (b : Bool) (p d : ℕ) (hp : p < 264742) (hb : b = true → p < 132371) (hd : 2 ≤ d) :
    (row b d).testBit p = true ↔ (if b then d ∣ 132371-p ∧ d < 132371-p else 2*d ≤ p ∧ d ∣ p) := by
  have sp := span d hd
  cases b <;> simp only [row, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  · by_cases h : 2*d ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)];omega
    · omega
  · rw [Nat.testBit_land,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    apply and_congr _ (by omega)
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pattern _ _ _ (by omega : 0 < d)]
    rw [← Nat.modEq_iff_dvd' (by have := hb rfl;omega : p ≤ 132371)]
    constructor
    · rintro ⟨h, -, he⟩
      exact ((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)
    · intro h
      have e : p  %  d = 132371  %  d := h
      have he : 132371  %  d ≤ p := e ▸ Nat.mod_le p d
      exact ⟨he, by omega, (Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩
lemma sieve (b : Bool) (p j : ℕ) (hp : p < 264742) (hb : b = true → p < 132371) :
    (bad b j).testBit p = true ↔ (b = false ∧ p < 2) ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ (if b then d ∣ 132371-p ∧ d < 132371-p else 2*d ≤ p ∧ d ∣ p) := by
  induction j with
  | zero =>
    cases b <;> simp only [bad,Bool.false_eq_true,↓reduceIte,show (3:ℕ) = 2^2 - 1 by rfl,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.zero_testBit] <;> simp <;> omega
  | succ j ih =>
    rw [bad, Nat.testBit_lor, Bool.or_eq_true, ih, hit b p _ hp hb (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|h)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h⟩
    · rintro (h|⟨d,h,h',he⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d; exact .inr he
      · exact .inl (.inr ⟨d,h,by omega,he⟩)

lemma correct (b : Bool) (p : ℕ) (hp : p < 264742) (hb : b = true → p < 132370) :
    (bits b).testBit p = true ↔ (if b then 132371-p else p).Prime := by
  simp only [bits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one]
  simp [hp, ← Bool.not_eq_true,sieve b p 513 hp (fun h => by have := hb h; omega)]
  cases b <;> simp
  · constructor
    · rintro ⟨lo,he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 264742 ≤ 514 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
      exact he d hd (by omega) (by omega) hv
    · intro h
      refine ⟨h.two_le,fun d hd _ h2 hv => ?_⟩
      have := h.eq_one_or_self_of_dvd _ hv;omega
  · constructor
    · intro he
      have hh := hb rfl
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega,fun d hd hl hv => ?_⟩
      have h3 := Nat.sqrt_le_sqrt (Nat.sub_le 132371 p)
      have h4 : Nat.sqrt 132371 ≤ 514 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt]; decide
      have h2 := Nat.mul_le_mul_right d hd
      have hu := Nat.le_sqrt.mp hl
      have := he d hd (by omega) hv;omega
    · intro h d hd hu hv
      have := h.eq_one_or_self_of_dvd _ hv;omega
lemma pop (k x : ℕ) :
    count k x = ((range (2^k)).filter fun p => x.testBit p).card := by
  induction k generalizing x with
  | zero =>
    rw [count, pow_zero, range_one, filter_singleton]
    by_cases h : x % 2 = 1
    · simp [Nat.testBit_zero, h]
    · have e : x % 2 = 0 := by omega
      simp [Nat.testBit_zero, e]
  | succ k ih =>
    rw [count]
    split
    · subst x; simp
    rw [ih, ih]
    have aux (s : Finset ℕ) (f : ℕ → Bool) : (s.filter (fun i => f i)).card = ∑ i ∈ s, if f i then (1:ℕ) else 0 := by rw [sum_boole, Nat.cast_id]
    simp only [aux]
    rw [pow_succ, mul_two, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · simp [Nat.testBit_shiftRight]

def lo := bits true
def hi := bits false >>> 132371
def mask := 2^132370-1
def both := (lo &&& hi) &&& (mask ^^^ 1)
def anyB := (lo ||| hi) &&& mask
def pos (s : Finset ℕ) (x : ℕ) := (s.filter (· < x)).card
def tab : ℕ := 0x55825572556155505542553455255515550b550054ee54e254d454c554b454a8549c548f548254755468545a54525440543254265417540c540053f453ea53dd53d053c153b753a8539e539053825378536e536253545345533b53315325531a530e530252f352e952d952ce52c352b852ae52a252925285527b526e52645257524c524052335228521c5212520851f851f051e351d751cb51c551b851a9519f51905186517b516e51645157514b513d5134512a511d5111510450fc50f150e250d350c950bd50af50a45098508f50845077506b505f50555048503d502e5026501e501050074ffc4ff34fe24fd54fc94fbe4fb34fab4fa04f944f8c4f844f774f6b4f5d4f544f494f3d4f374f2c4f204f114f054ef94eec4ee14ed64eca4ebe4eb24ea44e9b4e914e844e784e6d4e5f4e544e464e364e2a4e1f4e154e0a4dfe4df64deb4ddf4dd74dcb4dc34db84dac4d9f4d944d874d7b4d704d644d574d4a4d404d344d284d1f4d154d0c4d054cfa4cf04ce24cd54cc84cbd4cb54caa4ca04c934c8a4c7d4c704c634c554c4d4c434c374c2b4c1f4c124c0a4bff4bf34be74bdb4bd24bc74bba4bae4ba34b954b894b7f4b724b664b5a4b4e4b484b424b3b4b2f4b264b1a4b144b0a4b004af14ae44adb4acd4ac34abb4ab04aa54a974a874a7a4a714a684a5b4a504a434a394a2f4a214a154a0a49ff49f149e649da49d249c849bc49b249a74999498c49814979496e49634955494b493e4933492c49214914490848fe48f548ea48e248d648ca48be48b148a54899488f48814878486f48634858484b48414839482e4825481b4813480847fc47f347e847db47d147c947b947af47a3479c47914788477f47724768475a474e47404736472d471c4710470446fa46ef46e846da46d246ca46bd46b446a6469c468d46844677466e46664658464b463c46344629461f4615460a460045f245e345dc45ce45c545bb45b345aa45a34596458a457e45734567455d454e45444538452c45214517450d450344f644e944dd44d344c944bb44b144a34498448a4480447744704466445d44524448443f44344428441e4413440643fd43f643e843dc43d643c643bd43b243ab439e4393438943804374436a435e43524347433d43334325431a430c430242f842ee42e142d342cb42be42b642ad42a042984291428642814277426b42624258425142464237422b42224215420841fb41f541ea41df41d541cc41c241b741a9419b41914186417b4173416a41604156414a413d4135412b4120411a410d410440fc40ef40e440db40cf40c440bc40b040a4409940914087407c40714064405940504048403a4032402a401f4016400a40003ff83fed3fe23fd83fcd3fc43fba3fb33faa3f9d3f973f8d3f7e3f743f6a3f603f533f453f3b3f333f263f1b3f113f083efa3ef03ee53edb3ed13ec53eba3eb03ea23e953e8a3e813e743e6a3e5f3e513e493e3e3e343e2a3e233e183e0f3e003df33de93ddb3dd33dc53db83daf3da83d9c3d913d843d783d6c3d643d573d4d3d433d393d293d1d3d173d113d093cfb3ced3ce33cd73ccd3cc33cb63cab3ca13c983c8b3c7d3c753c693c5f3c553c4c3c3f3c393c2e3c223c173c0e3c013bf43bed3bdf3bd03bc53bbc3bb83bad3ba43b983b903b843b7b3b703b643b593b513b483b433b373b2d3b213b133b0a3b013af63aec3ae23ad73ac83ac03ab73aab3aa23a983a8c3a833a7b3a713a603a5a3a523a493a3d3a343a2a3a223a193a0f3a0039f439eb39e139d739cc39c039b939af39a5399a398b39813977396d396039523949393d39333926391d3913390538fb38f138e638db38d438c938b838ad38a43898388d38813876386d38623857384b38423838382e3824381e3815380a37ff37f337ea37e137d737cd37be37b437a8379e3793378837803776376d37623757374e37453736372c371e3710370736f936f036e636da36ce36c536bd36b436aa369e36903687367e3675366a366136543649363e3630362936203617360a35fc35f235ea35dc35d535ce35c235b935ae35a6359c358f357f3578356d35613558354d35413537352d3523351b3510350534fc34f534ec34e334d734ce34c334bb34b034a4349734903486347c34723468345b34513446343d34323428341e3417340b340233f533e933e033d133c933be33b333a6339f3397338c33823378336c33623356334e3345333d33313326331c3313330a32fc32ee32e432d832ce32c632ba32ae32a632a03294328b32823276326d3267326032523246323e32343227321c3214320731fe31f031e331db31d031c831ba31b131a8319a31903188317e31723167315d3156314c3144313b312f31233119310a30fb30ef30e530d830d130c530bb30af30a5309c308f3086307b306d30643059304f3044303a302d30233016300f30052ffa2fef2fe12fd92fce2fc02fb22fab2f9f2f932f852f7a2f712f652f5c2f502f472f3a2f2c2f242f172f0e2f042efb2ef02ee42eda2ece2ec42ebc2eb42eaa2e9f2e922e892e7e2e722e662e582e522e462e392e2f2e2a2e1e2e152e092dfd2df22de42dd92dce2dc02db72dad2d9f2d942d8a2d822d7b2d722d672d5e2d502d482d3c2d322d272d202d1c2d0f2d032cf82ced2ce62cd82cd02cc92cbe2cb62cb12ca72c9a2c8f2c832c792c6f2c672c5a2c502c482c3e2c312c272c1c2c112c0c2bff2bf62bec2be32bdb2bcf2bc52bb82bae2ba22b932b8c2b812b782b6c2b632b582b4c2b422b392b292b1e2b102b062afa2af12ae92ae02ad92acf2ac72abc2ab02aa82a9f2a932a8a2a802a772a702a662a592a4e2a422a372a302a222a172a0b2a0329f829ed29e529d629cb29c229b329ac29a42998298d2988297e29712967295c29502947293d29322927291e2912290928fc28f128e428dc28d528c628b928ab28a1289728912885287b28712864285b284f2847283a2833282c28272818280e280427fa27ee27e427d927cf27c227b827b427aa279f27982790278727782771276a275d2754274c27412738272c27202715270b270226f926f126e626dd26d326c426bc26b226a8269a268e2685267d266f2666265b264b263e2634262a26222619260e260225f425e925de25d525c825bc25b125a8259c25942589257f25732567255d25552548253c2531252725202516250824ff24f724ed24e424d624cd24c324be24b124a6249b24922486247a246f2467245a2451244824402437242f24212416240923ff23f823ee23e623d923cc23c023b223ae23a22396238e23802377236d23622359234d2343233923322327231e2312230722fd22f422ed22e422d922cb22c622bf22b422ab22a12295228a227c227522682258224a223d2234222d2221221b220e220421f821f221e821de21d921cd21c021b421ab219e21922189217c2173216b216221552148213f213521292124211b210c20fe20f820ed20e220d820ce20c520bb20ae20a2209920922088207d20742068205b204e2042203a203120242018200f20051ffa1ff11fe41fda1fd11fca1fbe1fb41fac1fa01f941f8b1f7e1f751f691f5e1f521f491f411f351f291f1d1f151f081efd1ef31eeb1ede1ed41ecb1ec41eb81eae1ea61e991e911e851e7b1e721e691e631e5b1e511e4b1e421e381e2b1e221e181e0b1dfd1df21def1de31dd71dcb1dc11db61dac1da21d961d8b1d801d771d6c1d611d571d4d1d411d351d2f1d1f1d171d0c1d041cfc1ced1ce31cd51cc71cbc1cb31ca81c9f1c961c8d1c821c751c6d1c641c5c1c531c4b1c421c341c2d1c211c1b1c0c1c011bf71beb1be01bd61bcb1bbe1bb71bad1ba51b991b8d1b841b791b6e1b651b5c1b511b471b371b2b1b241b161b0b1b011af81aee1ae51adc1ad01ac91abf1ab21aae1aa41a991a8f1a831a761a691a611a561a4b1a431a371a2c1a241a1a1a0c1a0419fa19f119e519da19ce19c119b819ad19a6199b19901988197c1975196d19621959194e19431939192d19211914190e190018f118e818de18d218c618ba18af18a31898188d18831877186c18621855184e1846183a18301829181f18191810180317f617ea17e117d617ce17c417b817ad17a01793178917801775176a175d17531748174017301728171d1711170a16fb16f116e716dc16d416c816bd16b216ac169e1695168d16831678166c1666165d1651164916421638162c16211618160e160315fc15ee15e715e015d615ca15c015b415a9159d15921588157c15701568155e1554154b1543153a152e15221517150d150414fe14f514ed14df14d314cc14c114b514ac14a11499148a1483147914711466145a14501447143c1436142c14231418140f140613fa13f013e613d813d013c813bc13b413aa13a01396138f13821376136d13641358134e1344133a132f1328131c1311130612fc12ed12e312d812ca12bf12b512ae12a3129812901287127f1273126a12601256124d12411236122d1227121e1212120a120111f711ea11e311db11d011c711b911ae11a01195118e1182117811731169115d11541147113d11331129111a110f110810ff10f510eb10de10d210cc10bf10b510ab10a4109d1094108c1080107a106f1064105a104c10411035102c1026101c101010050ffc0ff20fe40fdc0fd20fc90fc00fb50fad0fa60f980f8c0f830f7b0f6e0f640f5a0f510f480f3b0f2f0f240f1a0f0e0f080efe0ef40ee90ee10ed70ece0ec80ebd0eaf0ea40e980e8e0e800e780e6c0e600e550e4b0e3f0e370e300e280e1c0e0e0e060dfd0df20dea0de40dd80dcf0dc80dbb0db00da10d940d8d0d820d770d6c0d620d580d510d480d3c0d300d250d1a0d0e0d090cfe0cf30ceb0cde0cd30cc60cbd0cb70ca90c9f0c970c850c7d0c770c6e0c630c5a0c500c470c3d0c350c270c1c0c0e0bfc0bee0be70bdb0bd30bcc0bc10bb80bb20ba70b9a0b8e0b860b7a0b720b6a0b5e0b520b4a0b400b390b310b240b1a0b0c0b030af80aef0ae70ada0ad30ac80abf0ab40aa90aa00a960a8e0a800a750a6a0a5d0a500a430a390a2e0a230a1b0a100a0709fc09f609ea09e009d709ce09c609be09b509ab099f09940989097f0976096c09610956094c0942093a092e09220917090d090408fa08ee08e608da08d208ca08bf08b308ac08a30899088c08810878086c0863085b084f08450838082b0823081b08140809080107f607ec07df07d407cb07bf07b407ae079f0798078b0782077b07720767076007540749074007350728071d0714070a070006f406e706df06d306c906be06b506af06a5069c06940688067b06740666065b06510648063f06350629061f0615060b05ff05f505eb05e105d205c705c105b705ad05a40597058a057f0574056b05630559054f0544053d05310526051b050f050004f704ed04e204d904d004c504b804ae04a6049c04920486047c04710467045b044f044804400435042b04220418040e040303fa03f003e503da03cf03c203bb03b003a4039a03910387037d0373036b0362035803500347033c03300326031e0314030b02fe02f202e402db02cf02c802bf02b802ac02a102940289027b026d02610259024f0243023c02330229021f0212020701f901f001e601db01d101c501b701ae01a5019a01910188017d0175016b0163015a01500148013c0130012401190110010100fa00f000e800e100d800cd00c400bd00b500ab00a20094008b00810077006a005d0056004e00430037002b00210015000b0000
def cert : ℕ := 0x2051281442050881302039480e3a037080cd2030a80b82029280a020268807aa013c8047a0118803420094801da004c80119ffec7fed9ff747fbf1fef07fb19fe4e7f6c9fd407f381fc327f039fbe47eee9fba87ec79faf47eb89fad67eb29faac7ea39f9e67e5e9f7d67def9f78e7ddc1f6bc7d899f5fc7d7a9f57e7d581f5187d3b9f4767d1c1f4527ca59f2847c969f2547c771f1827c561f1287bed1ef787bd39ef3c7ba99ee7c7b781ed207b3d9ecd87b319ec787b169ec427b079eb6a7ad79eb4c7ab51eaaa7a911e9e47a551e9247a2f9e8a079ec1e73879cc9e71a799c9e66679609e4e079309e42678ed1e39678dc9e33c78c79e2e278a81e1ec78739e0fc782a1e07878139e00077f59dfc477ce9df1c77bf9ddb477491dd06770d1dbf276ea9db2076a29da36768c1d91676429d89276231d7a275b71d646758a1d5ce753c1d4a274fe9d3b274da9d2b074a91d27a74791d1d274599d15a74521d11274221d04073e91cf9873e19cf5073b19ceba73909cdc4735c1cc7a73111cbea72f19cba872dc9cb6072c91caf4728a1c9e672451c8ea72379c7d071e09c70a71af1c62c71599c4e271341c46a70f81c35670c69c2f070b91c24e707b9c188705a9c15e70531c0c870291c00e6fc91bf1e6fc01be886f901be346f769bdb66f541bd266f2a1bbe86ec11bada6eaf1ba626e899b9486e4d9b90c6e2b1b8a06e059b7926de19b71a6db79b6c06d9e1b5fa6d7b9b53a6d351b4026cf79b3846cdb1b22e6c7f9b1b66c451af6a6bc59aeb66b881adcc6b719ad726b539ad426b419ace86b2f9ac226afe1abc86ad89ab386abf1aad86a891a9fa6a6b1a8a46a099a7d269cf1a70069991a65869781a53e693c1a4a8690a9a37668d31a2c8689b9a23e68749a19668539a0ca68149a04c67fc99fda679f99d82675499d34674299cbc672c19c74671599c0866fa99bcc66e899b6066ba1999e6660199566643998ea662b9984865e81962065869953c6513193fe64e31930264a7192066475991b8643699062641718fc663ea18f8a63dc98f1863b598e22637218d92634698cde633018c72630318bac62e098b6462ce98afe62af189fc6277989b462689892a6207187b061b9186de61669855e611b9841460de1836c60bd181266040980d8602b980905fac17e8c5f9b97d9c5f5817d485f4d97c825efb17bda5ef397bc25eef17b085e8f17a005e5a979645e47178925e1a177f05df49776c5dd2176f45dbb975fe5d619755c5d1f9745a5d00173d65ceb1738e5cc41728c5c8f972025c5b171245bf996fbc5bd596ed85bab96e845b9096e245b7296d1c5b4296cfe5b3096c4a5b0696bd25af316b545ad216b005aac96a765a93169ec5a73969a45a619691a5a3c168e45a31968b45a0f1683059f89672259839659c59449641658db9635058ba9628a5890961ca585f161645848960b0580c95fea57f015f2a579615e46578d15e1c575895d0e574215c0c56f415b3a56bf95a925692959c65647958b2561d9582255f5157b655bc1565a558c1561e5545953c654d8152f454ae152405479951ce54631512654421507e537314d48534014c64531314bfe52e194b7a52d714a96528c149d05271149b852699497c52171483e5208147f651ed1476051d09472451a69465e516d945985140944d85109143fa50f7143ca50df14190505f94154504a940be502c940a04ffe13f384fb493eae4f8d93e0c4f5613d104f1713c3e4f0393bfc4ef013b8a4ec493b0c4ea513a764e9613a2e4e541393e4e34936804d76135604d35933e64cef133624cd5932de4cb6132cc4c98132184c74131284c20130684beb92eb24b9d92df24b7512d984b0a92c1e4af412b6a4a941295a4a419286a4a13126ea49b1926ba499b126124975925be496e125ac49639257049339247448e89235448d21234248b412258486f120fc4833120c047fb91fa647ac11e86478811de4474f11be046f211b0246b911a4e464d11916463e118b645f9117ae45df9174e45cc116fa458d115f8456c11550454e114fc45379149c4503112ec44a49126244839106a43ec10f8643d290ec043a290e78436690ce642ed10b00429f1086c42139080641fa107be41ca106ec41a790674412c9041640f81035640c6902f040951015840429001a40038fff03fcc0fee23fac8fe3a3f5e8fd683f3c0fcb43f258fc7e3f1b0fbac3ec40fa983e358f8b83e1c0f8463e010f7803dbf0f6f63db00f6843d8d8f60c3d818f5fa3d770f5703d3f8f4923d200f4623cfa8f3903cd98f2dc3ca50f01e3bfb8efd03bf10ef943bb08ee503b400ecf43b0b8ebda3af50eb323a770e9ac3a488e8443a050e7c039dc8e73639708e56839498e51a39078e3a638d90e328389a0e24a388b0e1d238430e0a638220dffe37fc8df8637c38deba37a58de6c37890dd40374d0dc6e370f8dc1436e40db3036c60da5236918d8cc36270d87e36150d7fa35cd0d6da35898d590354f0d48235190d43a34ed8d3a434848d1f434530d11c34398d0c234218d05c34140cf7833d38cf0033b28ceb833930ce2e33720cd3e334c8cc7e331b0cc2432eb0cb7c32af0c9f632610c8ee320a0c7fe31f08c7bc31e48c74a31d10c684317b8c5b231698c50a313c8c4a4310e0c42031008c3e430bd0c2d0309a8c25e30960c1a430660c0d830000bfe82fc40bd122f3a0bc402f010bb442ebf0baf62eba8ba242e7e8b8da2e2c0b89e2e128b82c2e020b7d22df00b7a22da20b6582d6d8b5922d1e0b46c2ce98b36a2cd78b2e62c7d8b16c2c538b0c42bf50af622bb18aeba2b548acaa2b200ab602ac18aabe2aa08aa3a2a780a9382a498a86629fb8a7e229da8a6c2299e8a65c29868a5f0294a8a4d629088a32c28c08a29628908a0da283509fea27eb89edc276489d1a273d89c42270909be826bf89a56265e099722656898d025fb097e025e60978625bf0961e257d095762521894682505093d224ab091f224678913e24480908a24138901823f288f2823a488e80233b88c70231188c3422dd08ac0224a088fe21f9086c421a50867c219a885c821708847e21018837c20da8832220ad88280209888244208c882022076081ae2067080ac200587e901f5907d3a1f3e07c861f1d07c441efa87bb41edc87ad01ea087a4c1e8e879fe1e5e8793e1e2a078781e168784e1df8877b81de2076f21db2076681d970763e1d838755a1d23873141cae8719a1c48870741c1406ffc1bca86edc1bb406eb21b9606de01b5886d441b2406c481b0786c0c1b0006b941aa906a3e1a7f069f01a778692a1a3b868d61a2e0684019fc8676819c80671419a58668a19698657c1939864201905063ae18d386306189c062641879860ba181985fd017c705e68176585bfe16f085bb616dd05b4a16c685ad216b185988164b858fe162d858aa1617057f015ed0579c15cc056e2152e8543614d185304143b8503a140704fbc13e004f5613cb04eb413a884e36138a84d64130e04c0e12e104b3c12bb84a401279849c2126d8493e12270481e11fa0477011ad8468c119e84620114c045121135844be1120843ce10ce0430810bf042ae10a70429010a104272106384164103b040ce1030840b0101a040080fb883e760f9603dce0f5703d4a0f0a83c1e0ef583bc40ed303b1c0ea183a5c0e94039d80e5e039300e38838b80e22037e60dae836ae0d8d836120d5c0355e0d4d034920d06834140cf6033180c94832160c70831800c51030780c120302a0bb082ea40b8e02e1a0b6d02d120b3d02cb20b1782bc20ae182b680a9f829f40a5c028c80a0f8277209d0826ac09738250809360242a08f7023d008af022560877821cc085e0215a0843020c4082c8202807fc81ec6078481d94073201be406e701b3c06c781b12069781a40064c818d806150183605e3816f805af01662058e015fc0525013da04e90138604da012de0480011a004560112e043c8104a03f480fc003e100f0c03bb80eb8037980dd4034800d14032d00c5a030900c12030180b5e02c580aaa025c80918023e8084601fb007c801ea8073801bd806ba015d80552013b004b001188042c00fc0037200d9802dc00960020a0078001ce
def total : ℕ := 1306
def readT (_b : Bool) (j : ℕ) := (tab >>> (16*j)) % 65536
def part (_b : Bool) (j r : ℕ) := count 6 ((anyB >>> (64*j)) % 2^r)
def rank (b : Bool) (p : ℕ) := readT b (p/64) + part b (p/64) (p % 64)
def eqT (b : Bool) (j : ℕ) : Bool :=
  readT b (j+1) == readT b j + part b j 64
def allb (f : ℕ → Bool) : ℕ → Bool
| 0 => true
| n+1 => allb f n && f n

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma t0 : allb (eqT false) 2068 = true := by decide +kernel
def S (_b : Bool) := (range 132370).filter (fun x => (anyB).testBit x)
lemma memS (b : Bool) (x : ℕ) : x ∈ S b ↔ (anyB).testBit x = true := by
  simp only [S,mem_filter,mem_range];simp only [anyB,Nat.testBit_land,mask,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq];tauto
lemma each {f : ℕ → Bool} {n : ℕ} (h : allb f n = true) {i : ℕ} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allb,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · exact h.2
    exact ih h.1 hl
def tot (_b : Bool) (p : ℕ) := ∑ i ∈ range p, if (anyB).testBit i then 1 else (0:ℕ)
lemma plus (b : Bool) (j r : ℕ) (hr : r ≤ 64) :
    tot b (64*j+r) = tot b (64*j) + part b j r := by
  rw [tot,sum_range_add,part,pop,show (2:ℕ)^6=64 by decide]
  unfold tot
  apply congrArg (fun t => tot b (64*j) + t)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_range,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq]
  grind
lemma tabok (j : ℕ) (hj : j ≤ 2068) : readT false j = tot false (64*j) := by
  induction j with
  | zero =>
    rw [mul_zero,tot,sum_range_zero]
    decide +kernel
  | succ j ih =>
    have t : allb (eqT false) 2068 = true := t0
    have ht := each t (show j < 2068 by omega)
    rw [eqT,beq_iff_eq] at ht
    rw [ht,ih (by omega),Nat.mul_succ,plus false j 64 (by decide)]
lemma rankok (p : ℕ) (hp : p ≤ 132370) : rank false p = pos (S false) p := by
  rw [rank,tabok _ (by omega),← plus false _ _ (by omega),Nat.div_add_mod]
  rw [tot,← sum_filter,sum_const,nsmul_eq_mul,mul_one,pos]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_range,memS,and_comm]
def atT (i : ℕ) := (cert >>> (18*i)) % 262144
def cov : ℕ → ℕ
| 0 => 0
| j+1 => cov j ||| (1 <<< atT j)
def chk (j : ℕ) : Bool :=
  let x := atT j
  let z := atT (j+1)
  if rank false x % 9 == 6 then
    decide (x < z) && both.testBit z && (rank false z % 9 != 6) &&
    ((both >>> (x+1)) % (2^(z-(x+1))) == 0)
  else true
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma ct : cov total = both := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma ch : allb chk total = true := by decide +kernel
def D := ((range 264742).filter Nat.Prime).image (fun p => Nat.dist 132371 p)
def T := D.filter (fun t => 0 < t ∧ Nat.Prime (132371-t) ∧ Nat.Prime (132371+t))
lemma dmem (x : ℕ) (hx : x < 132370) :
    x ∈ D ↔ (132371-x).Prime ∨ (132371+x).Prime := by
  simp only [D,mem_image,mem_filter,mem_range,Nat.dist]
  constructor
  · rintro ⟨p,⟨hp,hq⟩,he⟩
    rcases (show 132371-x=p ∨ 132371+x=p by omega) with h|h <;> simp [h,hq]
  rintro (h|h)
  · exact ⟨_,⟨by omega,h⟩,by omega⟩
  · exact ⟨_,⟨by omega,h⟩,by omega⟩
lemma lob (x : ℕ) (hx : x < 132370) : lo.testBit x = true ↔ (132371-x).Prime :=
  correct true x (by omega) (by omega)
lemma shiftAux (w x : ℕ) (h : w.testBit (132371+x) = true ↔ (132371+x).Prime) :
    (w >>> 132371).testBit x = true ↔ (132371+x).Prime := by
  simpa only [Nat.testBit_shiftRight,Nat.add_comm x] using h
lemma hib (x : ℕ) (hx : x < 132370) : hi.testBit x = true ↔ (132371+x).Prime :=
  shiftAux (bits false) x (correct false (132371+x) (by omega) (by simp))
lemma tm (x : ℕ) : x ∈ T ↔ both.testBit x = true := by
  simp only [T,mem_filter,both,mask,Nat.testBit_land,Bool.and_eq_true,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one]
  rw [show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
  by_cases h : x < 132370
  · rw [dmem _ h,lob _ h,hib _ h]
    by_cases he : x = 0
    · simp [he]
    · simp [h,Ne.symm he,Nat.pos_of_ne_zero he];tauto
  · have he : 0 ≠ x := by omega
    simp [h,he]
    intro _ _ hp
    have := hp.two_le
    omega
lemma rpos (x : ℕ) (hx : x ∈ T) : rank false x = pos D x := by
  have hh := (mem_filter.mp hx).2.2.1.two_le
  rw [rankok x (by omega),pos,pos]
  apply congrArg Finset.card
  ext y
  simp only [mem_filter,memS]
  by_cases h : y < x
  · have hl : y < 132370 := by omega
    simp only [dmem _ hl,anyB,Nat.testBit_land,Nat.testBit_lor,mask,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,Bool.or_eq_true,lob _ hl,hib _ hl,decide_eq_true_eq,hl,and_true]
  · simp [h]
lemma locate (x n : ℕ) (h : (cov n).testBit x = true) : ∃ j < n, atT j = x := by
  induction n with
  | zero => simp [cov] at h
  | succ n ih =>
    rw [cov,Nat.testBit_lor,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,e⟩ := ih h;exact ⟨j,by omega,e⟩
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
      exact ⟨n,by omega,h⟩
lemma gap (w x y z : ℕ) (h : (w >>> (x+1)) % (2^(z-(x+1))) = 0)
    (hy : w.testBit y = true) (hl : x < y) : z ≤ y := by
  by_contra! hn
  have e := congrArg (fun v : ℕ => v.testBit (y-(x+1))) h
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    show x+1+(y-(x+1))=y by omega,show y-(x+1)<z-(x+1) by omega,hy,decide_true,Bool.and_true,Nat.zero_testBit] at e
  contradiction
lemma finish (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T) (hl : x < y)
    (a : pos D x % 9 = 6) (b : pos D y % 9 = 6)
    (h : ∀ z ∈ T, x < z → y ≤ z) : False := by
  rw [← rpos x hx] at a
  rw [← rpos y hy] at b
  have hm := (tm x).mp hx
  rw [← ct] at hm
  obtain ⟨j,hj,e⟩ := locate _ _ hm
  have q := each ch hj
  simp only [chk,e,a,beq_self_eq_true,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at q
  have hz := h _ ((tm _).mpr q.1.1.2) q.1.1.1
  have he := gap _ _ _ _ q.2 ((tm _).mp hy) hl
  exact q.1.2 (by rw [le_antisymm he hz,b])
end Spec
open Spec





theorem Conjectures.Cuts.Refute15bb01774dedfffefcb489ed : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let c := n/2
      let k := Nat.log 2 n
      let D := ((Finset.range n).filter Nat.Prime).image (fun p => Nat.dist c p)
      let T := D.filter (fun t => 0 < t ∧ Nat.Prime (c-t) ∧ Nat.Prime (c+t))
      let r := fun t : ℕ => (D.filter (fun x => x < t)).card
      let m := k/2
      ∀ a b : ℕ, a < m → b < m → ∃ x ∈ T, ∃ y ∈ T,
        x < y ∧ r x % m = a ∧ r y % m = b ∧
        ∀ z ∈ T, x < z → y ≤ z) := by
  intro h
  obtain ⟨x,hx,y,hy,hl,a,b,u⟩ := h 264742 (by decide) (by decide) 6 6 (by decide +kernel) (by decide +kernel)
  exact finish x y hx hy hl a b u
