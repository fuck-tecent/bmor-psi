import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
namespace Gate325312

/-- Doubling bitmask: bit `t` is true iff `t = m * d` with `m < 2^k`. -/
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

/-- Multiples of `d` starting at `2 * d` up to `B` (all strictly composite multiples of `d`). -/
def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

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

/-- Shifted-prime composite row: bit `x` is true if `d ∣ (M - x)` and `2 * d ≤ M - x`.
    Useful for certifying `¬ Nat.Prime (M - x)` for all `x ≤ B` in one bitwise step! -/
def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

/-- Soundness for shifted composites: if `x ≤ M - 2 * d` and `shiftCompRow` marks `x`,
    then `¬ Nat.Prime (M - x)`. -/
theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

-- Each row strikes out a proper multiple on one side of the sum.
def rows : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x =>
    let d := x % 1024 + 2
    compRow 162656 d ||| shiftCompRow 162656 325312 d ||| rows k (x / 1024)

theorem rows_clear {p : ℕ} (hp : p.Prime) (hq : (325312 - p).Prime)
    (hlt : p < 162656) (k x : ℕ) : (rows k x).testBit p ≠ true := by
  induction k generalizing x with
  | zero => simp [rows]
  | succ k ih =>
    simp only [Ne, rows, Nat.testBit_or, Bool.or_eq_true]
    rintro ((h | h) | h)
    · exact not_prime_of_testBit_compRow (by omega) h hp
    · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h hq
    · exact ih _ h

def gate (p : ℕ) := (325312 - p - p)^2 % 325312 + 1
def nextGate (r : ℕ) := (r - 1)^2 % 325312 + 1

def dividesProperly (d m : ℕ) := Nat.ble 2 d && Nat.ble (d+1) m && (m % d == 0)

theorem clear_prime {d m : ℕ} (hm : m.Prime) (h : dividesProperly d m = true) : False := by
  simp only [dividesProperly, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h.2) h.1.1 h.1.2 hm

-- Each 28-bit entry encodes an index and a possible factor of either gate.
def checkEntry (x : ℕ) : ℕ :=
  let p := x / 1024 % 262144
  let d := x % 1024
  let r := gate p
  if Nat.ble r 162656 || dividesProperly d r || dividesProperly d (nextGate r)
  then 1 <<< p else 0

theorem entry_clear {p : ℕ} (hb : 162656 < gate p) (hr : (gate p).Prime)
    (hs : (nextGate (gate p)).Prime) (x : ℕ) : (checkEntry x).testBit p ≠ true := by
  unfold checkEntry
  dsimp only
  split
  next h =>
    rw [Ne, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    intro he
    rw [he] at h
    simp only [Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with (h | h) | h
    · exact Nat.not_le.mpr hb h
    · exact clear_prime hr h
    · exact clear_prime hs h
  next => simp

def batch : ℕ → ℕ → ℕ
  | 0, x => checkEntry x
  | k+1, x =>
    let w := 28 * 2^k
    batch k (x % (1 <<< w)) ||| batch k (x >>> w)

theorem batch_clear {p : ℕ} (hb : 162656 < gate p) (hr : (gate p).Prime)
    (hs : (nextGate (gate p)).Prime) (k x : ℕ) : (batch k x).testBit p ≠ true := by
  induction k generalizing x with
  | zero => exact entry_clear hb hr hs x
  | succ k ih =>
    rw [Ne, batch, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (ih _) (ih _)


def strike := rows 104 0x8de318ae2186e0981dfb7d5f17a5e5775d1735cb71dbf6e5b56bdad68da165d8f62d835f5795cd6d5955f56d5953d494ed374d53148d1945d134350b414ff3e4ef3b4e738ce1374d1314c32fcbd2ccb12aca52849b25493224872047d1bc6b1a46518c5f15c5113447114410ec390cc2d0a42708c1d06c150440f02c090140300400
def remaining := batch 11 0x9ed44119ed14659ec0c1d9eaa4619e7d4059e72cbf9e57c139e51c0d9e414039e15c1f9e09c059dd9c299dbec259dafc8b9dacc439dab4139da0c539d8ec0d9d8d4139d4240b9d1cc079d124039d0340b9ce24039cd1c499cc74139cb841f9c8e4039c7f4059c53c059c44c119c4041d9c1f5619c164039c08c0d9bf540d9bd2d619b6e4079b4bc2b9b444079b2f4039b0cdd39afac079aea4079adb4e99ac64c59aae4039aa6c059a97c039a8d53d9a85c0b9a4cc059a3acf19a304139a244439a1246199fbc0399f442599be411998b44f995e41f9956c959902c2598ec40598c0cb59878d399869c299803c0597f944397eec5397cf60b97c7c0397c1c8997a6c3d9797c2f97904059788c05977240d976f42f974fc0d973dcc7971b5999704d7596f2c0596d1c0b96914059677c139673525965240d964dc53960a42b95e942b95da46595d8d1b95b0429958644795804619565411955ac07954bc6795264059524c25950fc0794e2c8394de41194db40d94a9cc794a540d948ec139487405947fc119479c0d9470c479452c0d94364039416c0593e6c2f93d4c2593cbcdf93b240093a0561939ec03938cd1b93825159379411935840b935540d933ed759335c009320c079305c0392dbc0392ccc0d92c6c1192b04039290c35926849792654679233c1f9218ce99206c0591f4cc791e441391d9d8d91d54ef91c040d91afd5d91a9c0391a840d919dd37919ac1391934e5917fc59915d411914b40d9146c0d913c42590e241190d346190b9c0390aac0d909a407906a4119050c11904f5d3903a4139017c078ff6c298fdbc658fc540d8fc25858fa44038f90c678f66c078f3b4038f15c0d8f1441f8efdc898ef34078edcc058ec94118eacc078ea0c0d8e91c138e82c038e694058e4e40d8e4b4118e43c038e3f4ad8e19c0b8e0dd8d8df44298de24038ddad518dbb4038db0c718da1c958d8b40d8d80c038d71c0b8d62c598d614118d38c0b8d2cc298d26c538cedc3b8c804118c714658c3555b8bc1c3d8ba0ce38b9f4498b7e4498b6343d8b544038b424898b0dc6d8aefcc18ae3c118adc4bf8ab84058a86c058a824118a7ac058a68c118a65c298a4f4298a3bcad8a0a48989f540789dec0589d2c0089cb56189bc40d8975c6b89714b58962413895dc1f8929405891ec618912cad88f641388dfc0b88d6c0d88c940088ba40588a9cc7889ac618897c0d88635b18858c11885141188395d3882bc138824407881851b87fa41387efc1d87dc46587a346d877ac05876ed39876440d875241186ffc0386f0c0586dd40586b340b869e405864bc65861ec0585f040785c4c0585bbc9d858757f8581425857cd918566403855bc25854fc03854842b85394bf852ec2b852d4fb84f8c0384b9c3d8489c05846bc0d84494058441c0b8428483841c41f83f6c1183dd58d83d5c4f83c240583bf40583a1453838ac038356411833fc07832f51b8324c0383115198306c0b82f04e582b745382a54138299405828ec0b825a4058252c3d8228c25820040381f444981df41181dada581d040d81bcc4781974058132c05811341180d8c3d80d740d80c55d380c241d80aec05809fd61807a533806fc05806b405805c4078018c057fc640d7fc34ad7fb44037f91c037f874837f52c357f4b4357f34d157f304b57f2bc597eecc4f7ee9c057ee840b7eadc297e8b4137e6a4037e68c717e62c137e4f42b7e17d5d7df54d37dda43d7dcb40d7da74037d96c117d66c037d624037d57cc77d5041f7d2f4257d264037d084357cf943b7ceedb17cdcc137cbec0b7cb5c0d7cb2d517c9c4497c7e4117c6ac057c5bc437c28c357c274077c0dc357c034137be0c477bbfc117bbe4537baf5a57ba4c0d7b95c1f7b8257b7b7f42b7b65c117b614257b2cc057b11deb7afb46d7add4037ad74077ace40d7ac3c497ab1c1d7aa5c8b7a7bc137a5dc497a3541179dfd3379d0c0d79cc40b79c7c0579c0449799f5617963405794840d7913c11790c4a37904c057901c2578f5ce978eb42978d4c0778cd5a578af5d3789bc7f7898c0d7895c007886ce57882411786bc037850c1d784dcdf77f0c0b77c6c0d77b4d1b77b0407779e4117799c077795411777ec07776855d773cc29772c405771740d7712c0d7706c0576ff42976e8c0576de42976acc03769f4077697c07768ec6d767fc0b76784a37654453764fc95764cc0376394c7762d40d762a42f761b4617604c1175eb53975e240b75dc40375d7d6175bcc0b757940d7564465752e43b751c40d7514cb5750a40574f9c0074f3c0574eacdf74c9c0d74bf44974b040374a14037490dc97486413747ec117472c03745dce97456449743fc03743e4257420411741d4bf73ed41173e440d73e141173c056173b74437399411739640d7346c437325c2573124e972e6da372b0c0372a3403729ec25727dc9d7271c13724040b723146d7229c65721c4077214c0371f257571e7c1171b1c6b71a74ad719fc03718c459717743d7160c0d7142d077136d6f7123411711440b710e41f710cc25710540770d0cad70cad3d7099425708ec2f7082c117061c257051413700641f6ff44056fe9c496fe84076fca4056f7c4296f704536f68cc16f5e40b6f4ac076f3d4676f2cc0b6f26c0d6ef54436ed74616ecb4ef6eb94496eb4c056e8f4676e894536e84c1f6e4140d6e36ca36e00c596dc4c676db2c716da84bf6d8d4116d88c0b6d82c036d79c896d67c0b6d544956d3dc076d334496d28c076d274116d0940d6cfbc0b6ce84476ce0c056cd1d616cb6c0d6ca95916c8b4036c7341f6c6d4116c56ca76c524436c47c1f6c4041d6c374436c2cc076c284256c164976be940b6bdec656bad4ad6b8c4036b7bcfb6b78ca76b75c656b624256b57c0d6b564036b4440d6b4141f6b0ccdf6b054496af940b6ae740d6ad3c6d6ac4c1f6aa3c136a94c0d6a934036a7e47f6a5441f6a40c256a3645369fd40d69eb44969df42969dc43b69a7c03698e40569824136977ca7696bc11695fc056958483692b411691944768ef4c168cb41d68bac6568b040b6896c11688640d687142f685ac3b685956768474bf6838489682940d67db4b567d3c03678bc116788c296734c136716c0b6707d7566ee4c566e3d0766df41d66adc11666ed996658411664dc136644c0b662fc596605c0765f241165ef46565ccc65659240d657bc11657a50165685eb6527ce564ff40564de42b64a0c0564964116491c05643f44f6422c49642140563f5c4f63e540d63dac1363c440563b556163adc1d63aac6b639bd3d637c43b6356cef6326c03631c403631ac0762e7c0d62cfcbf62c9c0562c540b62bdc1362aec0762a746b62a44bf6272c0d626fc25625f40d6241407620cc0d6209c65620240361fdc0d61d849d61d24d361cdc2561b446161a0c076196519618a44f617e41d61784116149c0d613ad3d610ac2560adc0d6088407607c40b6065c07605b44f6059c1f604f453603bc07601ac116010405600440b5fd2c075fc840d5fb64fb5f9fcc55f90c055f8c40b5f5c4055f5349d5f4bc055f3cc035f2dc655eba4035eafc075eae4115e9f5fd5e94d7f5e76c495e5140d5e2ec115e2bc6b5e244035e184255e1243d5e10c1f5decc075dced1b5d914e35d89c435d7ac475d5242f5d4f55b5d4ac035d3bcef5cffc055cf54895ccb46b5cc85615cc6c3b5c9e44f5c96c7f5c6e57b5c5dc0b5c534c75c3fc655c39c1f5c354535c2ad155c21c075bb14115ba6c0d5b9c4055b904135b814df5b4fcd35b4cc1f5b3ac9d5b13cef5b0dc595adf4495abe4035aaf4655a9d4055a7f4115a524135a4ac035a14c1159fe40d59f3c0359e042959abc0d598dcf1598ac65594a40d593b4115924c0559174055906c1f5903c0758fc40d58e2c7158db47158d6c075888c2b5879c3b583c44f57f5d7f57e9c6557dac8357b6c6157a7c2957a640b57884055776489576bc07576740d574c49d56f6c4956ccc0b56b64e55683411566cc07563b40b5630c05562c4255627c03561a4ad5603c1155d9cc555bec1155934475591c615570c035555c25553f411553c413551b403550ac0d54f140354e9c0754e6cad54d340554c742554bfc6b5480ce3546d413545841f5438c115417c05540d44f53e040553c545953b943d539840d5377405536fc2553504655339c115333c61531d405531bd3d530e41152d242552c653d52ba46b52ab41f5276c035273c0d5252c115249d85522bc055216d7b521541f520050151f441351ecc0351e0c7151a94115162c0d514ac0d5144c3d510ec6150f853750da40d50c84035090d7f508f41d505f4715044411503cc2b50265b74febc0d4fdb4074fc64954fb2dc94f7e51b4f73c054f4cc134f094494f034034ef44074eefc114eecc074ee3c054ebb4054e95c074e7c4654e65c0d4e6441f4e4340d4e2cc6d4e254114e1940b4e074e54df84004df0c0d4dd2e0b4dc3c034dbc4054db94074db1cef4d7d4134d714034d564254d534054d48c494d3fc114d174004cfdc034cf4c054cde4614cc7ce54cb2c054cab4134ca3c074c8140b4c79c054c244a34c0647f4bf5c7f4be3cfb4be0c034bcd4254bc14134bb9c134bb24054b8e4134b7ac034b77d1b4b734594b704c54b674434b5cc0b4b4640d4b4341f4b32c134b284114b11c034b074074aef4674ae04034aa14054a9cc054a7741d4a4bc0b4a385854a33c4349ff40d49e140749de41349c350749b5c0549a9ca749a2405499f5b1498ec0b498143b4979c054940c0b4925cc5491b4a748fa40748dc40548d343d48d040748b9c0b48b24e5489ec1d4889c07487dc53485b4054850c0548495394826c654805c0347f241f47ccc1147b6413475dcb5474ece5473e4594733c11472f453472941346ff40046f7c2546d9c0346d540546bbc6546a540d4646c114631c074628c034607c134604c0d45f443d45df40545bcc0b45b0c074580cc74529d3d452247144edc9d44eac1344e040d44d440544c9c4f44a4413449840544954114484c03447ec0d447a4c7446b447444d46b444a4294442c07442c403442043b440541143d840543c340743b742f43a3c13439c4354391c07438740b4385da54364c034358c054334c0043334b54328c29430f551429ed39429d4034292c4f428b43d425e5eb4256d9942434354229c05420440541da43d41d443d41cfc2f41b640341a2c03419b40b419843b4190c134181c1f4163db1415acc5414bc11414157b4139c11412f40b412346d41174b5410240d40f940340f340540bd42940a3c6b409c40d4088c0d407e403403043d400ac653fc740b3f9d4053f98c073f95c033f92d753f614493f59c113f3ec053f2540b3ef0cf13eedc253eec4073ecb40b3eb7cb53e4ed0f3e39c033e2dc033e1bc113e084073dde40d3db2c4f3d94cef3d8140d3d724493d5449d3d22c133cfec593cd7cc53cbe4113caf4053cac4a33ca4c2f3c95c033c4dc033c41c653c23c1d3c1c4053c0d40b3c074053c05c003bf6c653bf0cdf3bd8c113bd14b53bc6c053ba8c0d3b9cc073b8647f3b7156f3b1a40b3aff4053af051b3ac047f3abd4053aa24053a97c353a5ecfb3a4cc073a4b4893a13c0d3a0c40739f5c0739d4c0d39cbc5339c5c4339aac0b39a34b33998c0b398fcc739854113962c4f394dc533941c11393a4113923c053908c613905c113902c0d38f240538ce42538bf4e938a75a53890c53388ac073886411386fc053860c05385dc11384a403383e40738115513809c2937ed40d37e140737d6c0537b8c2537b440b3793407378a42f3773c133743c653734c35372d41f372a483370340d36ee40336dac0536cec0336c742536c44c1368fc1f367dc71367c4e9366d425365b4fb3649405363a42936134053608c9535cfc0d35c850135b644f35b1c2935a7447359541d3590c0d357d51b3557c253548d25353e411352355134ff40334d540034cac0334994c73496407348d5a5347fc0d346f449345a41f340f43b33ecc4933e24e533a942933a6411339ec0533795a53374dd33352407334f575333440d3326c113316411330740332f540332f0c05329fc073278c033272c0332624133254ce53239c593235405322dc07322340d31c1c3531b74073176c053146c073142467313dc0d311840530fbc9730fa40530f441130efc0d30d1d8d30bfc0530af51b30a7c1d3092c033073495305e4533056c2f303bc0d302cc0d300bc032ffcc052ff84a32ff3c052fdec0d2fd749d2fce4032fb94ad2faa4132f96c612f6544f2f5ac292f57c9d2f5640d2f3fc112f1bc0d2edb4032ed0c2b2eb2c112e97c592e7e4072e3dc7f2e155392dfd4032df2d0f2dd1c672dc14052db6c592dac4252da7cc52d9bc032d77c432d6bce92d68c712d194132d0d4832d02c4f2ce1c0d2ccb4052cc24032c774292c3840b2c21deb2c06c0b2be2dc92bb8c3b2bae4352ba6c132b7fc052b754052b694112b3dce92b364112b1fc072b16c3b2afd4252af5c072af14352adc4032ac14712aaada52aa34072aa04032a5fcad2a4dc1d2a35c2f2a014b529ec41d29eac1129e4c2b29a4403297740b2972c352930c112924cc7291d4032909c0328de48b28d251928cac1128c7c3528c040528b442928935612891c07288bdeb288a497287b4672861c07285d413283c40d2837c53281e4832816c0527ecc3d27df40d27ddc0527cbc8927c8cad27a1c1d279453d278cc0d278b49d2765c832758403274c411274043d2735c132717c0d26e7c0526dbc1326d8d6126bdc0726a74ad26a2c47266fc11265f4052654c112651c03264a407263240d261bc2f25fac0725d0c0d25cac6525c942b25bbc1125b441125a8449258d40b2552d39254241f2519cc524ecc0724c2c3d24a640b24a1c3b2495deb2480c0d2459c0d2426c05241040d240ec032408c0b23e646523c5413239fc2f239e55d2387c0d23715072369c25235c40d23504112348d91232644f2320459231ec49231bc8b22f642522ea48922c1cad2297d7b2282cc72276c292273d5d2258c11224e46b2249c13223f41d22245012219c0b22184712210c0d220dcbf220640521f743d21d646b2183d3d21824052168c0b2138ce921254072119407210444920ffcd320fb40720f54bf20d5c1d20c840720bf41320bc50720b1c0d20a140b208c4132066c05204bc032041411203841120324052012cad2000c051fde4251fd84491fd6ce91f754291f6f4051f6dc111f58cbf1f4cc071f394031f1cc0d1f064fb1ed7c031ebe4051e86ca31e854651e735911e4ac051e3ec051e284051e20c1d1e14c051df3c6b1dd2c6b1dcb4051dc6c291dad4051d9cc1d1d6847f1d534031d2dc351d2c44f1d0fc031d0b5d31cb8c131cacc0d1ca6cbf1c7844f1c724351c61c031c5a40d1c454111c31c531c1e57b1c13c001bfd40d1bfa4111bf8c111bf2da51be6c031be3c031bdf4351bd34111bbcc111ba04001b914df1b7dcc11b4c5331b494431b2840b1b26c0d1b20c891b0a53d1b0140b1ad5c071ac9c591aa8c6b1aa442f1a81c031a45ca31a3b4111a1a4251a18c071a15c0d1a0e4291a0244f19e446519d6c1d19a24031987407197cc05194fc05193c4a31931c29190049718fd40318f142918df46d18d046518bfc2f1892cfb1888407187c411186d4251867459183d40d180449d17f9d0717f541117dec4717d8c0717c9c2517abc2f1781c03176e465176b453175940b1742c11171d4ad171bc03170e411170240516d9c5916d242916c951b16c642f16a85b116a54e3168ec71167fc95165d41116514051634c3515fbc0515f440d15f140715e24b515ddc1115d1c0d15c2d6115bcc0315ac405157f413155e4111553c07154f465154341d1517c3b150ec2914b943d14a745914a5c13149b40314984131490c111484c59147d4491478c111472c0d146e40d1463c0b1462403144d4111448c0b1445c1114444f11432403141140d13eec0713e440713db44f13bed9113ba4bf1381411137e42f137b4df136c53d1360411133f407131cca3131840713154051301c7112ecd1b12d953d12d640312b6d6112ac51512a04031265c0b124f4b51211cdf11fb48911f0cad11ce41311c3c9711b944f11b7d6111a2c05117bc3b115f40b115dd611150411114453d112ac95111440d10fc41110d3d0710c7c1110c1c0510b2c0d10b1461109f40d1094c35108146d107e425106dc03106ace9104cd39104848b104240d103dc0d0ffa4030feb4110fdf4030fd95750fc2c250faf4130fa04070f704e90f6bc490f6743b0f50c130f464670f374050f1940d0f0d4050f05c130ee94070ee7c030ec6c0b0ebacf10e99c9d0e87c8b0e7bc0b0e69c0d0e6844f0e6557f0e534110e3fc0b0e2642b0e15d750e12d070df7c590dd3c3b0db44050dae5750d88d8d0d6dc110d634050d04c050cee4650ceb40b0cd7c030ccd5390ccbc490cbcc0d0cb24c70ca7c030ca34490c9bc3b0c98c050c6440b0c50d390c4640b0c3eca70c2e41f0c1f4610c08c110bfe40d0beac0d0be04650bdd40b0bd14430bc9c9d0bbacd30bb34050bb040d0ba8c070b9fc030b6cc0b0b5c49d0b474050b36c0d0b27c0d0b15c8b0b0e4290ad540d0acf4110ab753d0aa244f0a9ac470a8bc0d0a754050a5a5750a574110a40c050a304050a0f4070a0346109e54f109d340309b0c0d099ec07098fc030983c11097dd61094f40d093d4050935c1f0932d99093140309104110905c0d08fcc0508f544f08d446d08ccc8908c2403089cc0308894fb0875c9d08684650857c0b0818c0b07eec0507c340b07b749707ab41307a540707a3c030785c110782c1307784030767c0d075d403075a4110758c0d074e447072d42b06fbc4706f444f06f141f06efc3b06e9c0306d940b06b54050680c0b0671c07066a40d0668c7f064c4000629c2b061dc6505ffc0705f541105f240505e956105bdc1f05b4c0305ad40705aa40b0593c0d0581deb055f425055ac0705444590541403052dc250526405051bd61050cc5904fac9504ebc3504e75c904e440d04db56704afc2504a3c1d049c4530497c070488c110458c0704454c10428c1f03fec0d03fa40d03e840b03e544703d641103c5ce503b6da503a1c49039d4ad03734bf0368c0b036144903404030338c830320c05030bc590302c0502f841102e4e0b02d746d02d5da502cfc5302b940502b046d02ad45902aa40b02a2c030299c3b027bd0f0278c11026241f025ac0302564610241405020fc4902054710203c0d01fdc2b01eec1301ed4e301e2c0501d3ce901b140d01ae56101934110190407018458d017cc6b0179c7f017541f01664610160411015440d014540b013ac070131d61012a40301274d3011fc2b0113cd3010944300fec2b00fd44300f5c0500f2c6100dc4b500d7ca700d1d8d00cd40300ca42500b3c0d008e407008240b007dc0d006ec2f0068c030059ca7004dc4300494050043449003a425002cc0500254050020c050014c11000a4050002c050001449
def lowBits : ℕ := (1 <<< 162656) - 1

theorem cover : ((31 ||| strike ||| remaining) &&& lowBits) = lowBits := by
  rfl

theorem exclude {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) (hq : (325312 - p).Prime)
    (hlt : p < 162656) (hb : 162656 < gate p) (hr : (gate p).Prime)
    (hs : (nextGate (gate p)).Prime) : False := by
  have one : lowBits.testBit p = true := by
    rw [lowBits, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact hlt
  have small : (31 : ℕ).testBit p = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 31 < 2^5 by omega)
      (Nat.pow_le_pow_right (by omega) h5))
  have h := congrArg (fun x : ℕ => x.testBit p) cover
  rw [Nat.testBit_and, one, Bool.and_true, Nat.testBit_or, Nat.testBit_or, small,
      Bool.false_or, Bool.or_eq_true] at h
  exact h.elim (rows_clear hp hq hlt _ _) (batch_clear hb hr hs _ _)

theorem sum_eq {p q r : ℕ} (hp : p < 325312) (hq : q < 325312)
    (hr : r < 325312) (hb : 325312 < 2*r)
    (op : p % 2 = 1) (oq : q % 2 = 1) (orr : r % 2 = 1)
    (he : (p+q) % r = 325312 % r) : p + q = 325312 := by
  rw [Nat.mod_eq_sub_mod (show 325312 ≥ r by omega),
      Nat.mod_eq_of_lt (show 325312 - r < r by omega)] at he
  have hd := Nat.div_add_mod (p+q) r
  rw [he] at hd
  have hlt : (p+q) / r < 4 := by
    by_contra h
    have := Nat.mul_le_mul_left r (show 4 ≤ (p+q) / r by omega)
    omega
  have hn : 0 ≤ (p+q) / r := Nat.zero_le _
  have cases : (p+q) / r = 0 ∨ (p+q) / r = 1 ∨ (p+q) / r = 2 ∨ (p+q) / r = 3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at hd <;> omega

end Gate325312

open Gate325312

theorem Conjectures.Cuts.Refute4aba85eecc297ef0115e6779 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let F := fun x : ℕ => x^2 % n + 1
      ∃ R : Finset ℕ, 3 ≤ R.card ∧ ∀ r ∈ R, r ∈ P ∧ n < 2*r ∧
        F (r-1) ∈ P ∧ F (r-1) ≠ r ∧
        ∃ p ∈ P, ∃ q ∈ P, p < q ∧ F (q-p) = r ∧ (p+q) % r = n % r) := by
  intro h
  obtain ⟨R, hc, hall⟩ := h 325312 (by omega) ⟨162656, rfl⟩
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  obtain ⟨hR, hb, hS, _, p, hP, q, hQ, hpq, he, hm⟩ := hall r hr
  obtain ⟨hrn, hr5, hpr⟩ := Finset.mem_filter.mp hR
  obtain ⟨hpn, hp5, hpp⟩ := Finset.mem_filter.mp hP
  obtain ⟨hqn, hq5, hpq'⟩ := Finset.mem_filter.mp hQ
  have hsum := sum_eq (Finset.mem_range.mp hpn) (Finset.mem_range.mp hqn)
    (Finset.mem_range.mp hrn) hb (hpp.mod_two_eq_one_iff_ne_two.mpr (by omega))
    (hpq'.mod_two_eq_one_iff_ne_two.mpr (by omega))
    (hpr.mod_two_eq_one_iff_ne_two.mpr (by omega)) hm
  have eq : q = 325312 - p := by omega
  subst q
  change gate p = r at he
  subst r
  exact exclude hp5 hpp hpq' (by omega) (by omega) hpr (Finset.mem_filter.mp hS).2.2
