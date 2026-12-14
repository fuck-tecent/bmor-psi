import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters

namespace Even4AP.Q12Mesh
open Finset Polynomial PrimePowerAP PrimePowerAP.Edges PrimePowerAP.Mesh PrimePowerAP.TileEdges
open PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.SieveLanes PrimePowerAP.BinWindows PrimePowerAP.SieveBank PrimePowerAP.WindowSum PrimePowerAP.GroupCounts
open PrimePowerAP.FineGeometry PrimePowerAP.SharedBand PrimePowerAP.HistTile
open PrimePowerAP.HistSieve PrimePowerAP.HistBank PrimePowerAP.Registers
open PrimePowerAP.MomentWords PrimePowerAP.NodeMoments PrimePowerAP.PackedPower
open PrimePowerAP.ScalarLayers PrimePowerAP.ClassProduct

def seed12 : ℕ := 1461503031128142440576798787045083955581731809442

theorem unit12 : Covers (Even4AP.rate 12) 1 (unit seed12) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 1048576 by norm_num) 12
  have hi := Real.exp_bound' (n := 12) (show (0 : ℝ) ≤ 1 / 1048576 by norm_num)
    (show (1 : ℝ) / 1048576 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed12 : ℝ) ≤ scale * Real.exp (1 / 1048576) ∧
    scale * Real.exp (1 / 1048576) ≤ ((seed12 + 1 : ℕ) : ℝ)
  norm_num only [seed12, scale, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]

noncomputable def e12 (j : ℕ) : ℕ := min HistTile.bound (ideal (Even4AP.rate 12) j - 1)

theorem e12_mono {j k : ℕ} (h : j ≤ k) : e12 j ≤ e12 k :=
  min_le_min le_rfl (Nat.sub_le_sub_right (ideal_mono _ h) 1)

theorem covers9_to_12 {j : ℕ} {p : ℕ × ℕ} (h : Covers (Mesh.rate 9) j p) :
    Covers (Even4AP.rate 12) (2 * j) p := by
  have hrate : ((2 : ℝ) * (j : ℝ)) / ((Even4AP.rate 12 : ℕ) : ℝ) = (j : ℝ) / ((Mesh.rate 9 : ℕ) : ℝ) := by
    have r9 : (Mesh.rate 9 : ℕ) = 524288 := by decide
    have r12 : (Even4AP.rate 12 : ℕ) = 1048576 := by decide
    rw [r9, r12]; push_cast; ring
  unfold Covers at h ⊢
  rw [Nat.cast_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num, hrate]
  exact h

theorem e9_eq_e12 (j : ℕ) : HistTile.e 9 j = e12 (2 * j) := by
  have hrate : ((2 : ℝ) * (j : ℝ)) / ((Even4AP.rate 12 : ℕ) : ℝ) = (j : ℝ) / ((Mesh.rate 9 : ℕ) : ℝ) := by
    have r9 : (Mesh.rate 9 : ℕ) = 524288 := by decide
    have r12 : (Even4AP.rate 12 : ℕ) = 1048576 := by decide
    rw [r9, r12]; push_cast; ring
  simp only [HistTile.e, e12, ideal, Nat.cast_mul, Nat.cast_ofNat, hrate]

def node12 (i : ℕ) : ℕ := up (atIndex seed12 (Even4AP.nodeBin 12 i)).1

theorem pin_constants12 :
    logBin (Even4AP.rate 12) 43 = Even4AP.baseBin 12 ∧
    logBin (Even4AP.rate 12) 1000000000 = Even4AP.capBin 12 ∧
    logBin (Even4AP.rate 12) 1000000000000 = Even4AP.startBin 12 ∧
    logBin (Even4AP.rate 12) (Even4AP.threshold 12) = Even4AP.topBin 12 := by
  have ok1 : pins seed12 43 (Even4AP.baseBin 12) = true := by
    simp only [pins, ← quick_eq]; decide +kernel
  have ok2 : pins seed12 1000000000 (Even4AP.capBin 12) = true := by
    simp only [pins, ← quick_eq]; decide +kernel
  have ok3 : pins seed12 1000000000000 (Even4AP.startBin 12) = true := by
    simp only [pins, ← quick_eq]; decide +kernel
  have ok4 : pins seed12 (Even4AP.threshold 12) (Even4AP.topBin 12) = true := by
    simp only [pins, ← quick_eq]; decide +kernel
  exact ⟨pins_sound unit12 (by decide) ok1, pins_sound unit12 (by decide) ok2,
    pins_sound unit12 (by decide) ok3, pins_sound unit12 (by decide) ok4⟩

theorem endpoints12 :
    node12 0 ≤ 1000000000000 ∧ Even4AP.threshold 12 ≤ node12 (Even4AP.cellCount 12) ∧
    (node12 (Even4AP.cellCount 12)) ^ 2 ≤ 1000000000 ^ 3 ∧
    node12 (Even4AP.cellCount 12) < 43 ^ 7 * 47 := by
  simp only [node12, ← quick_eq]
  decide +kernel

-- Fast node lookup and EdgeFacts12
private def b12p0 : ℕ := 0x101bc8029f83d4e6ee8c243236c22e7ff74147616101bc700e30bb8d28798b7d8bc3f64e28e82dead3101bc5ff26a3b8852188588fba2ef193595c0cc1e101bc4fd6a4bd3fdba9e9e56e31549d50ec44d48e101bc3fbae040b3b511f3149af760990cd83e7fa8101bc2f9f1cc5e3ce34dc99f5cd236fe37ac5ebf1101bc1f835a4cd016f6e2faaeca6865ba9d5d93b8101bc0f6798d5787f3c43bdb23699db68e208c0a8101bbff4bd85fdcf6e93d6ba878a58c3caf919e89101bbef3018ebfd6de20f8ef606e0cc84d9eed154101bbdf145a79d9d40afab3bb56ecc91b06b872ee101bbcef89d097219484067d4cd9ac7efcd9c5c99101bbbedce09ac62d7e233adaaed0699894c1a0a6101bbaec1252dd60090e6be210d6bebdf290b1869101bb9ea56ac2a18264cf84b7bb286d531228ead7101bb8e89b15928a2de23236a388231dca268effb
private def b12p1 : ℕ := 0x101bd81e6f945b1b5fe1403f99c7ee37c1023efd7101bd71cb21a820dfe726a1f12e7666ab481a2879101bd61af4b0c4d7b9b5afd84147b534b2b444e18101bd519375723778feda7adee8ea367fa59553f0101bd4177a0d9dec7f5cf7feba7cee8a3e56165bb101bd315bcd434358646574519ec8b7b045589bf4101bd213ffaae651a2ec8c1755cee92a1f3d34386101bd1124291b43fd3926d278a2b335e4575f9d08101bd01085889dff167ae143a51c958bc3080f7db101bcf0ec88fa38e69e8df5565d07dbb478900d3b101bce0d0ba6c4eccc1f6e625b84df80cfdac7f70101bcd0b4ece02193b61a58be4867702abbaf616d101bcc0992055b12b5f2ac0f2d2f0c109f20eaae2101bcb07d54ccfd83a15b9452ee3b54b1f6a17d17101bca0618a46068c60e14a2af131b5aac5351cb2101bc9045c0c0cc3581f15b83e33bc3744be28493
private def b12p2 : ℕ := 0x101be83a4fc0b96e42225ec03b5c14f45a5af9d1a101be7389145226628be45b5cc3a26bff9263c247101be636d2d9a74547eb73256bdb02ec716574594101be535147e480a9deb7b93f9485c1e3dcada832101be433563304b5290003a239c2b7d62f9ef7c3e101be33197f7dd43e76ac00cd7bfb0160f85d1571101be22fd9ccd1b5d76d75ac61e835155a2948b12101be12e1bb1e209f749f9754a16cf0618c7aef56101be02c5da70e3f45423077e455dfe9d5a58a038101bdf2a9fac5654bf980fe065dde576ac61895f1101bde28e1c1ba49648d9cf6e413bb0c7629a932f101bdd2723e73a1c3264ed1f5386dbba11d081b1d101bdc25661cd5cc276025d986efa452c7c1c1172101bdb23a8628d5841c17cc12e2d9593c9d4ce893101bda21eab860bf7fcb378dd5459659cefc941f2101bd9202d1e5000dfbfac12e36035e6cad36e4e3
private def b12p3 : ℕ := 0x101bf8564008fffb757bdf5ea5c373c8c1985e8e1101bf754808ba9f6e5a6ec4cba71b98be327044b0101bf652c11e6fe9aa52863c6ff75b9c55b948046101bf55101c151d2c1bf3ff3b9038af59983945de101bf44f42744fb12a2dbc547e9839b44df7b6c36101bf34d83376983e1deae5c9f085bb913adcbe05101bf24bc40a9f49e712d925ecf6275b8a427d189101bf14a04edf102380b0fe62e51562d6a298d44f101bf04845e15eabd30835ef1b5565cdba73b2f1b101bef4686e4e845b64b3eae5d87d8cc2286be61b101bee44c7f88dcee0152dad8eb6779c57c709960101bed43091c4f464ea7169237f59199a731309c6101bec414a502cab00421d1dd09e3e1a9ae31063c101beb3f8b9425fbf327752dbd4c9d94bb930a590101bea3dcce83b38259862bb4ede1ad06df48b0c9101be93c0e4c6c5e95d639dbc16fac2cec08d2235
private def b12p4 : ℕ := 0x101c0872406d3edeea3609ffb5b2e69544a808b9c101c07707fee28dc2472e6cc43bca6123a6256581101c066ebf7f2ee0cf2fb319593438748b3cb2e4f101c056cff2050ebe8abffecfaaedfd49a224e20a101c046b3ed18efc6f276e6933309dcca8358ec57101c03697e92e91160e1afcc132a7319f6db010f3101c0267be645f29bc1a856faf789f4e05c9b2408101c0165fe45f1447f11c0ca2060e08fed1ff7688101c00643e379f60a807436d8090b36dd37b9da5c101bff627e39697d353aff07ec1b92be801482281101bfe60be4b4f9924ecf5637f79379308d890318101bfd5efe6d51b3755d38665683d9389c882353a101bfc5d3e9f6fcb24cbea128b766d4a68d1cc2cc101bfb5b7ee1a9df31793c8635eae7d39c6c75e30101bfa59bf33ffee99a571fb69d87b81852eea9d3101bf957ff9671f85b90dcc83691d9e5ca23b53b8
private def b12p5 : ℕ := 0x101c188e50ed8634a0b51ede8a979d4407287fd9a101c178c8f6caf31e484b571518471711752f8510101c168acdfbf446b4e3ba0af6f6d6475d87cd904101c15890c9b55721010bbf08fa9b0020e8382b50101c14874b4ad2b2f44a5a8346e2b0db02a266d03101c13858a0a6c085fcf45405d7097aa170bc5302101c1283c8da217150de3bc128a96e94aaf29ea4d101c118207b9f2ecc5b60dbb1168c9cd38eaea0f0101c108046a9e079bc959aff930e06630c525a7a1101c0f7e85a9ea1733bbd37c3a7a892212cba8fdc101c0e7cc4ba0fc42967b73aa50ffd82c9cb60a8f101c0d7b03da517f9bd856607fae94aa48352ab19101c0c79430aaf48894cd12f85b3447a6408992b9101c0b77824b291df00458057ff606b1f41c6e83d101c0a75c19bbefece3e2b5c43c8181d2de75fff4101c097400fc70ea22399bc9b1f237d61f55517cc
private def b12p6 : ℕ := 0x101c28aa7189e618a97966a886fb5d5bcc896d0cf101c27a8af074d14355adfe94fd0203577172aa78101c26a6ec94d03769eb61cedad2f72fb22b22fce101c25a52a326f81456879dc4b22f7ed83934738b101c24a367e02af0c60fc5b0ea8624a970b0b8eef101c23a1a59e0284ea1ef3082867a9d31dc17aa2e101c229fe36bf63cafd3bfb998d61bbd094fc5790101c219e214a0617156bf9b8f381b45a63c602507101c209c5f38321319257f1612ba910d03266481b101c1f9a9d367a2fb93e3dfcf26ef08372e524819101c1e98db44de6bf3f434b5af2970a71fe458a54101c1d9719635ec6c78571a4850f4c9aa0906a449101c1c955791fb3f32301349cede9ac8191c257af101c1b9395d0b3d43232484204ec8affbbdb61c2f101c1a91d41f8884c5ca4f45bc23a4a665bb41aad101c1990127e794feb367729a50204f456d707e1c
private def b12p7 : ℕ := 0x101c38c6a2426ea7251f42996104cc0506a010e94101c37c4debe129f3690056e3cc2bf60536ce3186101c36c31b49d2cf0cdf87ad6707aaa646232e316101c35c157e5af35a64a55170f946264c3468842c101c34bf9491a7d2010d09879cecd67631880a15e101c33bdd14dbca31b6450f7ab564e9d562cbda24101c32bc0e19eda7f38ce77c0bd5a7314da9cddaf101c31ba4af63adf87c39945c32d8dd9a075760f1101c30b887e2a448d64542a208dcbe5a740baf1d5101c2fb6c4df29e2dd4ecffa461c3f70d82598b4d101c2eb501ebcbac9b1d3dd414dd9fbf30229cdf3101c2db33f0889a50ded98d13ec932c9b8a24c172101c2cb17c3563cb33fcfdafbc3c4e03294df01f1101c2bafb9725a1e0b889949b34785e972d0d3dc3101c2aadf6bf6c9c92cda89576aceb3298fe3e702101c29ac341c9b45c80978a584de4809a9241fceb
private def b12p8 : ℕ := 0x101c48e2e3172ffc445f3c974313d09d393046647101c47e11e910fef17daece2c83604f84e21bbe20101c46df5a1b0c29cc752f95ed182c21bd4ed11de101c45dd95b524ab60698eacec5965526436a13f9101c44dbd15f5972d1f3a440477829e0dbe3391d4101c43da0d19aa7f1f4f1a84c5d088db916b003a8101c42d848e417cf46b7abcb739a62b2fab7ff5bc101c41d684bea16246692281a0e7a4f3e79402ec5101c40d4c0a947371c9f5930e0a28611eef89770c101c3fd2fca4094cc7963a7f078bc141f8a1de421101c3ed138aee7a24589c12e2b38d264e2e338cdd101c3dcf74c9e23694b5f81ca112320244bcc897a101c3ccdb0f4f908b356fa44fd5191534c30c2362101c3bcbed302c179fa8f2be1200165db8d791894101c3aca297b7b6257e81cbaedf4981ef2b1cd65e101c39c865d6e6e7da50c38adbd1dac73d36f8f10
private def b12p9 : ℕ := 0x101c58ff34083a34480e174efc7a1ff4d30675b23101c57fd6e805520190e94ee837118440f913aae4101c56fba9088c63e77d943adc80e85da281a60c9101c55f9e3a0dffeb1959d6b4b62842187766d6d2101c54f81e494fef759148d36aca887af5d6028bc101c53f65901dc3531ab3ee32b6775f8b469325fc101c52f493ca84cee41e3826d2dfeb75894bbe217101c51f2cea349bb8b24fd46fad0e0d0c631ec6e0101c50f1098c2afa24fa67088fcbe1b6f10210c40101c4fef44852889afd95e4cd055487a88c107941101c4eed7f8e426929fcdc114be278fce6d0a5207101c4debbaa77897919fe96fe1d81ba73c7f15652101c4ce9f5d0cb13e4fd9f9ec0885873ace62b45e101c4be8310a39dd225127f06431120683199d3a8101c4ae66c53c4f247d5bbd395fa20d784a32db71101c49e4a7ad6c5253c6a4d36af38e6b604bbd88b
private def b12p10 : ℕ := 0x101c691b95159d6b811cde5042500053ad5b03f51101c6819ce8bf24e8a1a441a20fb91c987e837bfd101c671808126399ace6372e0188b96486e731450101c661641a8f14be7ba3dfd2f04c7e2f25415307101c65147b4f9b6438cfef155b951618252b39159101c6412b50661e19e60f1209f753e831b1b334d2101c6310eecd44c316a6fae577f556f51a9d01145101c620f28a444079fdbd346c6782a487b7141277101c610d628b5fae38395143cf717227898181119101c600b9c8297b5ddf95bf8396410e384249b6b3101c5f09d689ec1d8f55ea9c0be04b5bb9c52540e101c5e0810a15ce44a890483ae8202f4bfe8e8dd9101c5d064ac8ea090dccc11fe7eeef9fc7986c308101c5c048500938ad75b47fddcd4d9f20e25810a0101c5b02bf485968a56ed0c70ee7d54c6a4fdd690101c5a00f9a03ba17641a3415be07a12f5c6ba133
private def b12p11 : ℕ := 0x101c7938063f69be5098f62a0065566072540541d101c78363eb3f796cb0998ebc48cc32e530067025101c77347738a1e77bb8f0fcd42e69797f88308bf101c7632afcd68af60df83077fe57d4fc1d71187a101c7530e8724bed78b5e3d28f81a9fa352968bfe101c742f21274ba0c174b84141054a920cd3fe512101c732d59ec67c83954b55347a3a2a57781f08a0101c722b92c1a062de8ea024cabf16ec9ee7d1b33101c7129cba6f56faf5b4dee64e7660ec3eaf4f94101c7028049c66eda9f3a40522d7e177773be8afe101c6f263da1f4dbcc9097da8275a63bee631c277101c6e2476b79f39156b2efc71cdd610753eaf501101c6d22afdd660482bc7f154e13d04dfbf06a5f2101c6c20e913493d12bdadebe29f6b07c13adbb39101c6b1f225948e1c3a7f16367eb2c31194c9a312101c6a1d5baf64f193b48f7b829282d350f8aa4a7
private def b12p12 : ℕ := 0x101c89548785af4927ac2c86ba4f0b073b963f01c101c8852bef875154c049a03631757158ec34c511101c8750f67b5769c31c014cd7328cfd4fdf8cddb101c864f2e0e56458b29e5456b0248c605e625127101c854d65b171a7a265d8ebfa391cf53ea7df4a6101c844b9d64a98f07077f5be6d8ca218da6c8e75101c8349d527fdfab7468bcd18307695a7781e975101c82480cfb6ee9b15ac193f9dae60399ab85ff6101c814644defc5af37bf4217abcb1481f3693040101c80447cd2a64d7be207030c027e3e116396e6f101c7f42b4d66cc048c4ede2a01f37a1f542b7704101c7e40ecea4fb2585cac86a9ca4505a59c4c5ff101c7d3f250e4f22a8e156d21afdc2d419638158c101c7c3d5d426b10388b10c463f4ba6546a83a81b101c7b3b9586a37a05920e7972295a2222073a13a101c7a39cddaf85f0e2e9429af532db8ba97850d0
private def b12p13 : ℕ := 0x101c997118e87e28879cc848fc90da7bc9f2e20f8101c986f4f597ae68d4fc63732f1591784203c06f101c976d85da943d02521ef8073dc36ba088c97c2101c966bbc6bca2ae4da53a4cfd5a05ba21d5fdeb101c9569f30d1caf331ef5737a85fca84f7a69352101c946829be8bc8eb56a5b68b87a180e8d59ba9f101c9366608017770bb815dd1c7d4b247a821cda3101c92649751bfb8927a0772db71df934c0a0f159101c9162ce33848c7dd34c2009d6a5506bdc86c95101c9061052565f1cbfac5a97b817a33578ee64b6101c8f5f3c2763e77b2765f095ab0a49c0b09e3c8101c8e5d73397e6c89902ef34ded06c96e3050b94101c8d5baa5bb57ff56c32cc29405d123a51558f8101c8c59e18e0920bcf293b23afb6dc02d309db09101c8b5818d0794dde5a83f923d043cdb3d7f4166101c8a565023060657db461110cacbc5f3de9a530
private def b12p14 : ℕ := 0x101ca98dba67e67901cd99a7dde39c73c75bccd35101ca88befd719271f4c24b02c18b5ef92bd71304101ca78a2556687dc8ba88295a236f8cb12e32aed101ca6885ae5d47bfc4e4362be97bc23e278a96f6101ca58690855d20b83ce5c85793b3e6fe5677fe5101ca484c635026afabc0ee2c9bdc9f0606e53eff101ca382fbf4c459c2016e575f4301e270f896d81101ca28131c4a2ec0c42c3e806d525974a0955d29101ca17f67a49e20d7b5df7352a8fae0797efdd14101ca07d9d94b5f72290a0f477747956df9472e62101c9f7bd394ea6deb08f8834b6d003aaa15b0c05101c9e7a09a53b842f54e65445458c636c35ea8e9101c9d783fc5a938edaa7ab87b2cee40530628816101c9c7675f6338b243fd61da1cbffe8768b611ff101c9b74ac36da79d14b290e0b43db3b47730ca60101c9a72e2879e03f302b430a62c1011196530a35
private def b12p15 : ℕ := 0x101cb9aa6c03f85737be0a4b909815b594649f19c101cb8a8a0715ff3a2775506989443fcdfa8bae2e101cb7a6d4eee448b5d112794e40f6f804f985bdb101cb6a5097c85556fffc028069c0cc44213c298f101cb5a33e1a4318cf37ebb3ce4a38706870db571101cb4a172c81d91d1ae32da6895368a7e5370066101cb39fa78614bf759743764e6a01bd7c8a8b222101cb29ddc5428a0b927db7ead57077f28ea7911c101cb19c113259349a94c907668a5cce0d7a411a4101cb09a4620a67a1812ea410dcff2ff8c54bdf87101caf987b1f10702fd72d78e88fcc9e103c54550101cae96b02d9715e0169118eccc325759e0454da101cad94e54c3a6a270623a7c01fe7fae9d29b40a101cac931a7afa6c02db03c8b6bc6188872daf15a101cab914fb9d71a71ca603bd267f84ee2e844360101caa8f8508d074720977ddc17c201a57d7396a7
private def b12p16 : ℕ := 0x101cc9c72dbcc3dfdb0a2d6a0416631832b372595101cc8c561285f68c76b9f5eb4f164325768cab2a101cc7c394a417ba792e3b0a89f9990498e6531d9101cc6c1c82fecd3ee857c25d4cb4874f25d373d5101cc5bffbcbdeb425a4ee85aec64e10262fbc7bd101cc4be2f77ed5a1cc02e1bf80c4d95930a8c6a2101cc3bc633418c4d20ae6f7567ee69325c4c0e7d101cc2ba970060f343b8d54334bde8116805b0479101cc1b8cadcc5e46ffdc547c125844fabaf77a21101cc0b6fec94797550d9369eccc8490530d418c5101cbfb532c5e60af11c2c2b6a827cf535c447669101cbeb366d2a13e425d8c2aadce006c22868b72b101cbdb19aef79304705c022e9ead4ab7d8649ed1101cbcafcf1c6ddffd48e4ec10c8263efba91f560101cbbae03597f4c635b277ad206bca47a79e2227101cbaac37a6ad747770c4e099f72e78f4d82e088
private def b12p17 : ℕ := 0x101cd9e3ff92592fad6acfe3967a0e10ede0a2d42101cd8e231fc27a34ee0048560de4b92a3ecc6524101cd7e0647612efd28736a68b4eed434371f2dfe101cd6de97001b143692e032623a1e89c1364e088101cd5dcc99a400f79358b3109ee6f45d4691ff19101cd4dafc4481e098a1d1c77d990659fec70c6cc101cd3d92efee086930a5e378e43d445b1952aa2f101cd2d761c95c0066a1eadfe1d3c5cf8f71f988c101cd1d594a3f44d119b423bf206f6bfcafb2f4f9101cd0d3c78ea96b92293ee40b72e4aaa2476205e101ccfd1fa897b5ae67ecb8d4c82a1caf7328798c101cced02d946a1a0ccee309a47507ed047c4b6a8101ccdce60af75a8034c9047d25aeb692fb737b09101ccccc93da9e03c82aee5364154e2ef807b0cc4101ccbcac715e32c599d2854b55392e001b1c0d0d101ccac8fa614520b5d67990ee91affb3e74b16a9
private def b12p18 : ℕ := 0x101cea00e184c86380b5885fd64adaeb7461bf7f0101ce8ff12ecc8c009a84e0cdfe10554c6f4675ee101ce7fd4464e60591ae01da6796199fed418b615101ce6fb75ed203316f81be5b2dca1a00c96ab38e101ce5f9a785774797b82468ef246b8fdfc2d7d1c101ce4f7d92deb42121fb3bb30d8bb99f1440da3e101ce3f60ae67c2184607250725e7d70f25b8a7b3101ce2f43caf29e4ecac18b9931275f82f081ce7a101ce1f26e87f48b49346fa4564774fc1ee56b862101ce0f0a070dc13982b4fdb624486fb12ef32543101cdfeed269e07cd7c2a2463f4326fe002774415101cdeed047301c6062c5fe9566d7081671e9f2d6101cddeb368c3fee219a91e5f0dc516e585ca088a101cdce968b59af4283f517a3695bc2395a9e8c60101cdbe79aef12d7184cc8012d8ad98ed0375bd11101cdae5cd38a795eff52ef2b8963b5603a42cbbe
private def b12p19 : ℕ := 0x101cfa1dd394219836dcc76a545260c922387045d101cf91c03fa52dbd8b51e69aa2b3dce19a7acbd2101cf81a3470a118969171139b49d0466273619b8101cf71864f70c4d6ea235b66456788e826711e35101cf616958d94795f17f2bd3a13cb764fe586316101cf514c634399b66233eb0485cc2c75d1d79d5f101cf412f6eafbb281f4c034b122eddb80356051c101cf31127b1dabdb0bd2e0c8b6ca243786d416a2101cf20f5888d6bbf0ad4f16e2532c7db035aa022101cf10d896fefac3ff5fa4fb40100bd1c3aafebd101cf00bba67258d9cc816cff0afebc0376206de9101cef09eb6e785f05549bcd79a743b81bbb24cab101cee081c85e81f77cc909b203a193fb86073b1f101ced064dad74cdf2610ca8a4c5686324488f3c6101cec047ee51e6973433782b5ae49b70e068c390101ceb02b02ce4f0f8a448d2ee60238048784839f
private def b12p20 : ℕ := 0x101d0a3ad5c074eac1efe78f858e7b844f3aebe7b101d09390524d613ad14010f4d8ae63e8231e9e7c101d083734995445d13d40bce9f925678c6d72741101d0735641def802c9b1b168ce7e6337b637617e101d063393b2a7c1bd5d14b7709d0a72605115246101d0531c3577d0981b2c257d693d814eb74d016b101d042ff30c6f5677cbc8cd067b28c1244fed61a101d032e22d17ea79dd7dd094d3399773eee12cb4101d022c52a6aafbf206c41bfbcdba468e32108df101d012a828bf4527288533166883e129326dc6c5101d0028b2815aaa1d8c6f92e3ce2a682953bae87101cff26e286de01f1430ea6cb350762d01294cd1101cfe25129c7e58ebdc35f0747b0fa210e777398101cfd2342c23bae0b87fb103685604f02d83c60d101cfc2172f816004e7683c3665e2931eac35b2ac101cfb1fa33e0d4eb2d805e45632dcd7f8b4dbe76
private def b12p21 : ℕ := 0x101d1a57e809d278241b3d79b540a79482e870ba3101d1956166c628487ef7a8d5e77c19bc050d9222101d185444df0faa41da255b4e534cfbf4182bf4c101d17527361d9e85009b090aa77b83ecff168de2101d1650a1f4c13db0ac9ef7b0ddb6cfc4bddf6ba101d154ed097c5a961f18377b6d06f7ecccb12473101d144cff4ae72a6207011527ebab135327ece2c101d134b2e0e25bfaf1bcaf1851a02ef381049c44101d12495ce18168475ea44b63930fc1f26dc7a36101d11478bc4fa2328fe607e6bd9984bce6ceb85e101d1045bab88fef5229e30358b9c03149258e0a1101d0f43e9bc42cbc1101f6ff64736de8955920ee101d0e4218d012b773e0197720db667af52ce2e6e101d0d4047f3ffb168c8e4e8c413a2ece529b8468101d0c3e772809b89df9a5b1d9cf58ed74041e1b4101d0b3ca66c30cc11a18fdc692e3d2c6ba7be7d5
private def b12p22 : ℕ := 0x101d2a750a704a5d6fa8280e071a58107fd91da2f101d297337d1084b7a8f18ac793dea78c1e53edda101d28716541e362f8addbaafa5050a07c9105b2a101d276f92c2dba2e831e1e4a1ba2d1415f4ce53f101d266dc053f10a4748ac51af5587a48712ab317101d256bedf52398141fcc078a6bfae8541629859101d246a1ba6734b4ce4e238c0b4e1cca1bb8573d101d23684967e022efc5a0350553853667dd4be6a101d226677396a1dfaefc7692fd549b3c127685ce101d2164a51b113b6c91295f3b2fdd3d57ee9cd1b101d2062d30cd57a42d7a7be44bf6507f02b61ef0101d1f61010eb6d97bf1344a8b44ab660e972db5a101d1e5f2f20b558160bd0e56de34db9bceb1ecc3101d1d5d5d42d0f50f558f8d6b1fea766b3f0a9ff101d1c5b8b7509af65fc925e1fde4f32ee87ec86d101d1b59b9b75f86182f0b90465fa6cb9c34b411a
private def b12p23 : ℕ := 0x101d3a923cf3ecb7c6fd2089898656eb28f5825d6101d39906952d785a657828b5345622600afa58c3101d388e95c1df8d161b38bc6776cdaa567daf948101d378cc24104cd1474b224cd74e0e246c9c5249101d368aeed047449f906de9c52878fc7d148e1fe101d35891b6fa6f2b59afb4dc607356b593508fec101d3487481f23d654c0f9b07e11a47431cfeaf1c101d338574debdee7b2f188ed0d16fceb4058af3e101d3283a1ae753a27121782d6578954605555f78101d3181ce8e49b85696c643da3a57c024b5ca5c7101d307ffb7e3b6807ea04a65a93e37e13dff8da3101d2f7e287e4a483938c29c0700038b39cd890c2101d2e7c558e7657e8b00033bf9a8a658d683fcc2101d2d7a82aebf96147ccd9993fd730bff6a0588e101d2c78afdf2601bacc4b16c23f0e0ea66c6ac4f101d2b76dd1fa999d9cba911b5f02eaf0826a8ea9
private def b12p24 : ℕ := 0x101d4aaf7f94c9a45c9dca9e580f3f8852bf48f5b101d49adaaf1e0503cca88bbdc76b927fa80c227f101d48abd65f1445caa23a11773ecb8f3c4596332101d47aa01dc658404504bd31ddfd20ddca7ad9a1101d46a82d69d409e8003b520e7dfe556412d8253101d45a659075fd673dd95fccee783f67002db97f101d44a484b508e8a613f95f2b92c3ee21892c689101d43a2b072cf3f7ccf1322369c7843a9194ea41101d42a0dc40b2d9f63aa10c46c5dfb5ef9add2c8101d419f081eb3b710827100f672e9795cc0357ac101d409d340cd1d5c9d2610122a86105baa0c6121101d3f9b600b0d3520565f2aea0a19f43695fdce9101d3e998c1965d4123a69b9abd91bed7f59da3ce101d3d97b837dbb19daa8f0606f1cea8006613253101d3c95e4666eccc0d2ed85d8ca25f63a92e1770101d3b9410a51f2479dfb3cc3c6fcde539f45fc05
private def b12p25 : ℕ := 0x101d5accd252f140732b0490cde323c6a31174371101d59cafcae32c87f87356070bce120e5422b841101d58c9271991aa56e015baa391babf179494da1101d57c751950de4f76010fe48238d0a86ce564b2101d56c57c20a7775f31a2a798fd5b88c0ee38fcd101d55c3a6bc5e608c7f565028717b5711669ead0101d54c1d168329f7d73c7aedf97bdb61aafbe8ac101d53bffc2424333039a297fd4b9aa58d30a78ad101d52be26f0331aa2fba2fd152a5b8ffb7e06633101d51bc51cc5f54d3e494ed0e914606cbedad587101d50ba7cb8a8e0c11f5494239bc68e477ddc062101d4fb8a7b50fbd68d6ce3be0219b79c60f454fd101d4eb6d2c193e9c935fe4b20b4ffd7f7f0d1a26101d4db4fdde3564e067f14611a0d66f4cbc1bb2b101d4cb3290af42dac97c3ce2de6d4ca7781a5e44101d4bb15447d0432bf0a2a23e3dae551043c6821
private def b12p26 : ℕ := 0x101d6aea352e73a95d62f754c8746b9bb1dbd961e101d69e85e87df0bc049dc4919a4384ad05937860101d68e687f167d80b8f4a743f67ac0c40a6d537c101d67e4b16b0e0d3d5cab5f05f48fc1a3fb7b7a0101d66e2daf4d1aa53db78afa2673440b2f77a9fb101d65e1048eb2ae4d353c29b1c09bcce3d9b1204101d64df2e38b11827938fae37e4a3a12e1c771e6101d63dd57f2cce6e1201d3b9e982d89eb796cc7a101d62db81bd061978049eedb47f498ed65329ba3101d61d9ab975caeea6adefdac1b5fad2583cb98a101d60d7d581d0a6367cb7c21ac959a1c58f61f49101d5fd5ff7c61fe5a6413aef7bfccc3af3935bcf101d5ed4298710b6544aed559b0d23ee5b7aea563101d5dd253a1dccd225b4f64bc95c97c54dc7688b101d5cd07dccc641c2bf54a873125151e62bf36ea101d5bcea807cd1333a1280a330da2f7e6943f8b7
private def b12p27 : ℕ := 0x101d7b07a82760fc7e2126aafa37ff5fad7ab652f101d7a05d07ef53760ec2b10e016de9f75030aff6101d7903f8e6a6ec4987afc3c781d0bf97fb15639101d7802215e761a361c1c75654bf4a2c2c3fdc77101d770049e662c024d1e8f4e74c6214f83f614e6101d75fe727e6cdd13d19d2ef35c524360fd13933101d74fc9b2694700143d12da655484437e0e263c101d73fac3ded977eb512d18930f39aed43f59c86101d72f8eca73bf3d0226934c15eb743d170867c3101d71f7157fbbe2ade04de4ad1315a553d7b5013101d70f53e68594382b3b3a844f4961f6b5f2b79a101d6ff3676114154cc5831ce9c28f809366dc6a9101d6ef19069ec570a3eb4fd6d319702502510977101d6defb982e207b948522210e9a941e978061aa101d6cede2abf526580b738085845349432782e50101d6bec0be525b1e4b1422be98adba7d29558cef
private def b12p28 : ℕ := 0x101d8b252b3dc957485e813e4d80cce5d5688f7fb101d8a2352938568d365393b2e3664cb076632e89101d892179f95f0481be861543425375cb25d5e58101d881fa16f56295191cda6283d757b77897cdf0101d871dc8f56ad6410685e501e2216d720e88e6b101d861bf08b9d0a4e4434e67d0a4f4f25f25c902101d851a1831ecc4777270dccdadc01c18df206c7101d84183fe85a03bab8e017ade0255e1d1fa54e5101d831667aee4c7163f39045ccf48d3a159627ea101d82148f858d0d882d422d9dc134261dcb8e0a7101d8112b76c52d60eaad23bb71258b09f124d4e4101d8010df63361fa7dfcff47133b7566e6cfbeca101d7f0f076a36e951f4323b15a90869d78687517101d7e0d2f8155320b1000106e06e3a30bbedced5101d7d0b57a890f8d15b5092c2f0e82722f469512101d7c097fdfea3ca2fe4afddb17e49f39cca6505
private def b12p29 : ℕ := 0x101d9b42be71bcd73f3170c15778b77f2e25dc648101d9a40e4c59fbd99c998514152e5076a3377029101d993f0b29a03e354686d8b5a199e3259d49b16101d983d319dbe580fcea05834ead633e7e25a0ef101d973b5821fa0a278858edd8f3a54788596d80d101d96397eb653537a9a34d553be440c4c4ab8c38101d9537a55aca33072ac867ee88479522a1ccaab101d9435cc0f5ea7cb60b81c88c8c3adfd36be394101d9333f2d410b0c562b887972e718047ad88386101d923219a8e04cf3578e5b229dd6477beaa4748101d9130408dcd7b53660e66c72f6a15d41bdac3e101d902e6782d83ae3b51d97b32dbea91a5444048101d8f2c8e88008aa26bb0f8a613a64f95ba7f2fb101d8e2ab59d46698db0cdb1ef8a5add154816af6101d8d28dcc2a9d6a3ab89096e67a4b01819141c3101d8c2703f82ad0e28308628fac01c7134ac087f
private def b12p30 : ℕ := 0x101dab6061c34b99f5cdea0bdb370304e14f73b80101daa5e87155453464b63ffabff95fd36cd003d0101da95cac777ab6f54ff49f9e40ff9b5e734b5a5101da85ad1e9bec40100fe121594c78d7b678f02a101da758f76c20796783f29b1ef121fbdb2234955101da6571cfe9fd626fe549c6fa714fb397bb595d101da55542a13cd93d95b69564609e0f2261d7345101da4536853f781a96fbb23001ed7bc71343ecf6101da3518e16cfce68b214ffeb381f2bedc75d90b101da24fb3e9c5be79828704725639dd070cb14dc101da14dd9ccd950da06e42685747b68ab5f58d0f101da04bffc00a8488650f79b6ddeb543e73f9af4101d9f4a25c3595882c2fc2f3a2b6af4aceaf5d3e101d9e484bd6c5cbc746ad95e341db619d83eee44101d9d4671fa4fdd5416371a25504378bff195a43101d9c44982df78c2757bc4611cdf5f1394cc3808
private def b12p31 : ℕ := 0x101dbb7e153285bd0f857d385cf44a07ccfa23af1101dba7c3982b3477b3a5233e844e7c81c086714e101db97a5de2fe8c6328ab3a8a9b19fae410139ab101db8788253678ac574e89788c9520131f93cb87101db776a6d3ee41a0437ab3e11c5f21c0d742ca8101db674cb6492aff1b8e2164a5992f962e70a629101db572f00554d4b7f9af6332bce5fb8845ac1c1101db47114b634aef12a835cbef71c02e35e9b183101db36f3977323d9b700ee2c92be8f22b1040443101db26d5e484d7fb4ef12f2dff01564fa860890b101db16b832986743bcc60a84547a370cec6e43db101db069a81add1a2e2cd93beda3f37621f7355ee101daf67cd1c51708a356e047ee1e901a44d2bbf8101dae65f22de3764e0b20764f480fbd92b68c495101dad64174f932a77d302236484c0732b2ee2129101dac623c81608c05b234bb72ac461c3ec5173ac
private def b12p32 : ℕ := 0x101dcb9bd8bf7b5e3fc765c1c55c0f42d5876defa101dca99fc0dccb7eb03c339f9f03b3c25bdc8352101dc9981f6c3bdc303c2fd6b751954f371df65d6101dc89642dac8ca0d940a0721afd8db2fa85ed05101dc79466597380812ec05826d2e0ae20db318c4101dc69289e83bfe892fd1747d18ca7394a01a83c101dc590ad87224323bacc24a2741a3338028a3ec101dc48ed136264d4ef34f4edb69dddfa3ad92e12101dc38cf4f5481c08fd09f7320fd0f5423057bbf101dc28b18c487ae4ffbbb3f750a802954080d8ba101dc1893ca3e50322133267368b6d29116e89881101dc087609360197d674ecbcb4f3268e9ec5d68c101dbf858492f8f0601bffe8499ba703e1ad7e829101dbe83a8a2af86c8554555883e02ab0c977621c101dbd81ccc283dbb4372eca1d8901a527201944e101dbc7ff0f275ee21e5dc1a5e5308de4ce3c5dba
private def b12p33 : ℕ := 0x101ddbb9ac6a3c9b4a209aa114fbfa6d9d44f9ff2101ddab7ceb6b0c25832d1da210143898f739802e101dd9b5f11342c41e13c11bc198bb5bf5f404d64101dd8b4137ff29f99e5c4f7f872c5b11e91a7b7a101dd7b235fcc053c9cb4a1ea0f5b76b49804ef63101dd6b05889abdfabe6cd5d6f3bf8ef593780ca2101dd5ae7b26b5423e5adb9fef1228a1a026803fc101dd4ac9dd3dc7a7f4a11ef82f53d72cc4004591101dd3aac09121876cd71d736310a97cf05c9f879101dd2a8e35e84680524bb709c3c7cb0ab72d5a0a101dd1a7063c051b4655b94a0efb87926da3de71e101dd0a52929a3a02e8cf4806e797e07db1c1312a101dcfa34c275ff5bbed5ab23f891a354cc6041bc101dcea16f353a1aec99e99bd7a23f6b6ecf36e51101dcd9f9253320ebeb5af175be01d24fcfd87ea6101dcc9db58147d03063c91cbfff52149cd4307f2
private def b12p34 : ℕ := 0x101debd79032d992023bde6b27d0d08d5545fc3e8101dead5b17d6f84957063769c35225cd494981f3101de9d3d2d82361fe56674968c0b35a49eb1c94e101de8d1f442f5293b0f44976ac6ec511713328c1101de7d015bde4d949bc6632696f08e770df79eb3101de6ce3748f271287f470a14b2390930f29b509101de5cc58e41defd579722c0459c262c56f2bc50101de4ca7a8f67544ecc82c3b6fd21ec3e8f6084d101de3c89c4ace9d929a241a91002d847a2390ff0101de2c6be1653ca9f041197db91359c6cf6852e4101de1c4dff1f6da722c16c0c3a726f28a168e6c3101de0c301ddb7cc0a340f3858ffac5e480268e0d101ddfc123d9969e653de6bf8d1d50abc3b8e3b01101ddebf45e59350816b99353245a08781aa4e07d101dddbd6801ade15cdf3295fa7f4c7a4c8aa72ee101ddcbb8a2de64ff5bacefc76904af532038fb8d
private def b12p35 : ℕ := 0x101dfbf5841962604be1cf6e88f137e16b038b32b101dfaf3a462191c858338297baf4e98c0bb0c366101df9f1c4baedd3b2c904555fdc8b907826a4c7f101df8efe523e084d1d38cc6ec90b746cee46fdd8101df7ee059cf12ee0c33a70d2d55ef7a00fe3819101df6ec26261fd0ddb88663bca3f50556f2c4e33101df5ea46bf6c69c6d3f9ce4be3f171ffaf0c4ab101df4e86768d6f89a362dfd1968f26875e0b714c101df3e688225f7c55ffcc5ab3f0dcd5b13685d33101df2e4a8ec05f3f8518e6f9f21fd123000a4b47101df1e2c9c5ca5e7f4c3de25289279b7fb43c530101df0e0eaafacbae910b4773897d9dde362e90c2101defdf0ba9ad0833bfdc10ada25b0e182517008101deedd2cb3cb455d7aaeaefedddd13377640ddb101deddb4dce077164623670695e9d80b7820f938101decd96ef8618b46978d91191606a0896159138
private def b12p36 : ℕ := 0x101e0c13881de7241af8f7d156565789e66ea8566101e0b11a764bda81b4ffae283c055c852ba16438101e0a0fc6bbb2372d4e64092f871c9f677804b6d101e090de622c4d04f138a39e8a72d14dfb57b405101e080c0599f5727ebed487482cceecd86306b43101e070a2521441cba6fba21f0323010e2edaff5d101e060844b8b0ce0045c2588add840735e100a87101e050664603b854e608497c95f2379fb9113e51101e04048417e441a2dfa86a62efabcebecbb1160101e0302a3dfab01fbe2e57913ce1ecdf58f6f170101e0200c3b78fc5578a038a9c3e025aa9c7ddb8f101e00fee39f928ab3f4da83bf85803a400db3cb7101dfffd0397b3510f43526742eb85ec5c69ffc88101dfefb239ff21767956355ecb5e492e51b5944e101dfdf943b84edcbb0b158e832770ea235c11445101dfcf763e0c9a007c4816dcb7e235102285f902
private def b12p37 : ℕ := 0x101e1c319c4077fb7385ddaf34c263055c3c9d81f101e1b2fba856d4559d951851fca8866552bfd13d101e1a2dd8da80aa6fe74c2027c5d6a3fd21b8177101e192bf73fb229b3ce2293b1b4de400618e0437101e182a15b501c223ac3a113cc608995265fee5f101e1728343a6f72bda007e86153b65126362dc4a101e162652cffb3a7fc81186cfe25dc077275bff2101e15247175a5186842ec78501ea97d59f8bd090101e1422902b6d0b752f3e66bfdb96f08e525fd62101e1320aef15312a4abbd1a121094fb28a2ec5b5101e121ecdc7572cf4d72e784dd7a2ac5a12857e4101e111cecad795963d068858d6b6e075689cd993101e101b0ba3b996efb65163fd2572d958cc0baa4101e0f192aaa17e496a7df53da7c199fc4a36f51e101e0e1749c0944156c418b37300d67e671e71be9101e0d1568e72eac2e2a13ff235e4845d4dd51a2b
private def b12p38 : ℕ := 0x101e2c4fc081250469ab133753c521a468543b6ee101e2b4dddc43812543fed066544a1189f6a0aad8101e2a4bfb17694b8cb28c656209884a425ccfbed101e294a187ab8af112044858336cc4a4998be312101e284835ee263bdfa678b62c3b5d43c6874d9a6101e27465371b1f0f6629c64e9d043df32f2930a1101e264471055bcd5372331d70f6beb5de91e4943101e25428ea923cff4f2d0899df65fd57abec512f101e2440ac5d09f7d9021871735b2a53c451163ac101e233eca210e43fdbdbebb18f3aff24ba18f204101e223ce7f530b36143876adacf2ed25ab1754b9101e213b05d9714501b146a3283baf38f976967a3101e203923cdcff7dd24e0a492c42163104a8128f101e1f3741d24ccaf1bc49cdcd2e7b69a87bfa06d101e1e355fe6e7bd3d95869baa79d7364b01ac6df101e1d337e0ba0cdbeceaba91cdc90877d4d13ff7
private def b12p39 : ℕ := 0x101e3866664572fdd2e6b647aa8bcea6bf5e17603101e376482c71bb583eebb6d9a59b2cd8c7be2531101e36629f58e2a499798907199e9095bfa404bc0101e3560bbfac7ca11a3b0db175a752e6d9459e24101e345ed8accb24ea89d4ceb8f00d223d6311a12101e335cf56eecb42248a6e55922c0f94da3fd974101e325b12412c76b6fce9408714d1eb37c33f10b101e31592f238a6ba6c36e20054576a1319453cb7101e30574c160691efb917e1c88ef8084d147fb02101e2f556918a0e88ffad901f724ce33d65f919d3101e2e53862b596e85a5b41ae791bd4fcfd601619101e2d51a34e3022ced6bbe51fb5f2a38c7365035

private def bank12Page (p : ℕ) : ℕ :=
bif Nat.blt p 20 then
bif Nat.blt p 10 then
bif Nat.blt p 5 then
bif Nat.blt p 2 then
bif Nat.blt p 1 then
b12p0
else
b12p1
else
bif Nat.blt p 3 then
b12p2
else
bif Nat.blt p 4 then
b12p3
else
b12p4
else
bif Nat.blt p 7 then
bif Nat.blt p 6 then
b12p5
else
b12p6
else
bif Nat.blt p 8 then
b12p7
else
bif Nat.blt p 9 then
b12p8
else
b12p9
else
bif Nat.blt p 15 then
bif Nat.blt p 12 then
bif Nat.blt p 11 then
b12p10
else
b12p11
else
bif Nat.blt p 13 then
b12p12
else
bif Nat.blt p 14 then
b12p13
else
b12p14
else
bif Nat.blt p 17 then
bif Nat.blt p 16 then
b12p15
else
b12p16
else
bif Nat.blt p 18 then
b12p17
else
bif Nat.blt p 19 then
b12p18
else
b12p19
else
bif Nat.blt p 30 then
bif Nat.blt p 25 then
bif Nat.blt p 22 then
bif Nat.blt p 21 then
b12p20
else
b12p21
else
bif Nat.blt p 23 then
b12p22
else
bif Nat.blt p 24 then
b12p23
else
b12p24
else
bif Nat.blt p 27 then
bif Nat.blt p 26 then
b12p25
else
b12p26
else
bif Nat.blt p 28 then
b12p27
else
bif Nat.blt p 29 then
b12p28
else
b12p29
else
bif Nat.blt p 35 then
bif Nat.blt p 32 then
bif Nat.blt p 31 then
b12p30
else
b12p31
else
bif Nat.blt p 33 then
b12p32
else
bif Nat.blt p 34 then
b12p33
else
b12p34
else
bif Nat.blt p 37 then
bif Nat.blt p 36 then
b12p35
else
b12p36
else
bif Nat.blt p 38 then
b12p37
else
bif Nat.blt p 39 then
b12p38
else
b12p39

private def get12 (i : ℕ) := (bank12Page (i >>> 4) >>> (164 * (i &&& 15))) &&& 0xfffffffffffffffffffffffffffffffffffffffff

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem bank12_valid : (List.range 636).all (fun i => Nat.beq (get12 i) (descend seed12 13 (7073 + i)).1) = true := by decide +kernel

private theorem get12_eq (i : ℕ) (hi : i < 636) : get12 i = (descend seed12 13 (7073 + i)).1 :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp bank12_valid i (List.mem_range.mpr hi))

def extend12 (s a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => a
  | d + 1, j =>
    let p := extend12 s a d (j / 2)
    let sq := (p * p) >>> 160
    if Nat.mod j 2 = 0 then sq else (sq * s) >>> 160

private theorem descend12_zero (s k : ℕ) : descend s k 0 = Edges.one := by
  cases k <;> simp [descend]

theorem extend12_eq (s k d j : ℕ) :
    extend12 s (descend s k (j / 2 ^ d)).1 d j = (descend s (k + d) j).1 := by
  induction d generalizing j with
  | zero => simp [extend12]
  | succ d ih =>
    have hdiv : (j / 2) / 2 ^ d = j / 2 ^ (d + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    have step := ih (j / 2)
    rw [hdiv] at step
    simp only [extend12, step]
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.zero_div, descend12_zero, Edges.one, ite_true]
      decide
    · have hk1 : k + (d + 1) = k + d + 1 := by ring
      rw [hk1, descend, ite_eq_right hj]
      simp only [Edges.mul, Edges.unit, Nat.shiftRight_eq_div_pow, show (2 ^ 160 : ℕ) = scale by decide]
      split <;> rfl

def value12 (j : ℕ) : ℕ :=
  let x := j >>> 12
  if j < 33554432 ∧ 7073 ≤ x ∧ x < 7709 then
    (extend12 seed12 (get12 (x - 7073)) 12 j + scale - 1) >>> 160
  else up (atIndex seed12 j).1

theorem value12_eq (j : ℕ) : value12 j = up (atIndex seed12 j).1 := by
  dsimp only [value12]
  split_ifs with h
  · have hdiv : j >>> 12 = j / 4096 := Nat.shiftRight_eq_div_pow j 12
    have hz : j / 4096 - 7073 < 636 := by omega
    have add : 7073 + (j / 4096 - 7073) = j / 4096 := by omega
    rw [hdiv, get12_eq _ hz, add]
    have part := extend12_eq seed12 13 12 j
    rw [show (2 ^ 12 : ℕ) = 4096 by decide] at part
    have hq : quick seed12 j = descend seed12 25 j := if_pos h.1
    rw [part, show (13 + 12 : ℕ) = 25 by decide, ← hq, quick_eq, up, Nat.shiftRight_eq_div_pow]
  · rfl

def pin12 (n j : ℕ) : Bool :=
  let l := quick seed12 j
  let u := quick seed12 (j + 1)
  exactEdge l && exactEdge u && Nat.ble (up l.1) n && Nat.blt n (up u.1)

theorem pin12_sound {n j : ℕ} (hn : 0 < n) (ok : pin12 n j = true) :
    logBin (Even4AP.rate 12) n = j := by
  apply pins_sound unit12 hn
  simpa only [pin12, quick_eq, pins, Bool.and_eq_true_iff, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] using ok

structure EdgeFacts12 (j : ℕ) : Prop where
  edge : up (atIndex seed12 j).1 = ideal (Even4AP.rate 12) j
  bin : logBin (Even4AP.rate 12) (up (atIndex seed12 j).1) = j

abbrev Pair := ℕ × ℕ
def sq (p : Pair) := mul p p
def oddChild (s : ℕ) (p : Pair) := mul (sq p) (unit s)

private theorem branches12 (s a : ℕ) :
    atIndex s (2 * a) = sq (atIndex s a) ∧ atIndex s (2 * a + 1) = oddChild s (atIndex s a) := by
  have even := atIndex.eq_def s (2 * a)
  have odd := atIndex.eq_def s (2 * a + 1)
  constructor
  · by_cases z : a = 0
    · subst a
      have zero : atIndex s 0 = Edges.one := by rw [atIndex]; simp
      simp only [Nat.mul_zero, zero]
      decide
    · have rem : Nat.mod (2 * a) 2 = 0 := Nat.mul_mod_right 2 a
      simpa only [ite_eq_right (by omega : 2 * a ≠ 0), show 2 * a / 2 = a by omega, rem, ite_true, sq] using even
  · have rem : Nat.mod (2 * a + 1) 2 = 1 := Nat.mul_add_mod 2 a 1
    simpa only [ite_eq_right (by omega : 2 * a + 1 ≠ 0), show (2 * a + 1) / 2 = a by omega,
      rem, ite_eq_right (by decide : (1 : ℕ) ≠ 0), oddChild, sq] using odd

def pair12 (s : ℕ) (p : Pair) : Pair × Pair :=
  let even := sq p
  (oddChild s even, sq (mul even (unit s)))

private theorem pair12_eq (s a : ℕ) :
    pair12 s (atIndex s a) = (atIndex s (4 * a + 1), atIndex s (4 * a + 2)) := by
  have h := branches12 s a
  have e := branches12 s (2 * a)
  have o := branches12 s (2 * a + 1)
  have h1 : 2 * (2 * a) + 1 = 4 * a + 1 := by ring
  have h2 : 2 * (2 * a + 1) = 4 * a + 2 := by ring
  rw [h1] at e; rw [h2] at o
  dsimp only [pair12]
  rw [← h.1, ← e.2]
  have hr : mul (atIndex s (2 * a)) (unit s) = atIndex s (2 * a + 1) := by
    rw [h.1, h.2]; rfl
  rw [hr, ← o.1]

def gate12 (p : Pair) : Bool :=
  let z := pair12 seed12 p
  let x := up z.1.1
  exactEdge z.1 && exactEdge z.2 && Nat.blt 0 x && Nat.blt x (up z.2.1)

def pinsTree12 : ℕ → Pair → Bool
  | 0, p => gate12 p
  | k + 1, p =>
    let l := sq p
    pinsTree12 k l && pinsTree12 k (mul l (unit seed12))

theorem pinsTree12_ok (k a : ℕ) (ok : pinsTree12 k (atIndex seed12 a) = true) :
    ∀ v, a * 2 ^ k ≤ v → v < (a + 1) * 2 ^ k → EdgeFacts12 (4 * v + 1) := by
  induction k generalizing a with
  | zero =>
    intro v l u
    simp only [pow_zero, Nat.mul_one] at l u
    have eqn : v = a := by omega
    subst v
    simp only [pinsTree12, gate12, pair12_eq, Bool.and_eq_true_iff, Nat.blt_eq] at ok
    obtain ⟨⟨⟨p, n⟩, xp⟩, gap⟩ := ok
    have ck : pin12 (up (atIndex seed12 (4 * a + 1)).1) (4 * a + 1) = true := by
      simpa only [pin12, quick_eq, Bool.and_eq_true_iff, Nat.ble_eq, Nat.blt_eq, le_refl, and_true]
        using And.intro (And.intro p n) gap
    exact ⟨terminalAt (atIndex_covers unit12 _) p, pin12_sound xp ck⟩
  | succ k ih =>
    obtain ⟨ev, od⟩ := branches12 seed12 a
    change (pinsTree12 k (sq _) && pinsTree12 k (oddChild _ _)) = true at ok
    rw [← ev, ← od, Bool.and_eq_true_iff] at ok
    intro v l u
    have lhs : (2 * a) * 2 ^ k = a * 2 ^ (k + 1) := by ring
    have rhs : (2 * a + 1 + 1) * 2 ^ k = (a + 1) * 2 ^ (k + 1) := by ring
    by_cases cut : v < (2 * a + 1) * 2 ^ k
    · exact ih (2 * a) ok.1 v (lhs ▸ l) cut
    · exact ih (2 * a + 1) ok.2 v (by omega) (rhs ▸ u)

private def pinsChunk12 (a : ℕ) : Bool := pinsTree12 15 (quick seed12 a)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt221 : pinsTree12 15 (atIndex seed12 221) = true := by
  have h : pinsChunk12 221 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt222 : pinsTree12 15 (atIndex seed12 222) = true := by
  have h : pinsChunk12 222 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt223 : pinsTree12 15 (atIndex seed12 223) = true := by
  have h : pinsChunk12 223 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt224 : pinsTree12 15 (atIndex seed12 224) = true := by
  have h : pinsChunk12 224 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt225 : pinsTree12 15 (atIndex seed12 225) = true := by
  have h : pinsChunk12 225 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt226 : pinsTree12 15 (atIndex seed12 226) = true := by
  have h : pinsChunk12 226 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt227 : pinsTree12 15 (atIndex seed12 227) = true := by
  have h : pinsChunk12 227 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt228 : pinsTree12 15 (atIndex seed12 228) = true := by
  have h : pinsChunk12 228 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt229 : pinsTree12 15 (atIndex seed12 229) = true := by
  have h : pinsChunk12 229 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt230 : pinsTree12 15 (atIndex seed12 230) = true := by
  have h : pinsChunk12 230 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt231 : pinsTree12 15 (atIndex seed12 231) = true := by
  have h : pinsChunk12 231 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt232 : pinsTree12 15 (atIndex seed12 232) = true := by
  have h : pinsChunk12 232 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt233 : pinsTree12 15 (atIndex seed12 233) = true := by
  have h : pinsChunk12 233 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt234 : pinsTree12 15 (atIndex seed12 234) = true := by
  have h : pinsChunk12 234 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt235 : pinsTree12 15 (atIndex seed12 235) = true := by
  have h : pinsChunk12 235 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt236 : pinsTree12 15 (atIndex seed12 236) = true := by
  have h : pinsChunk12 236 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt237 : pinsTree12 15 (atIndex seed12 237) = true := by
  have h : pinsChunk12 237 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt238 : pinsTree12 15 (atIndex seed12 238) = true := by
  have h : pinsChunk12 238 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt239 : pinsTree12 15 (atIndex seed12 239) = true := by
  have h : pinsChunk12 239 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem pt240 : pinsTree12 15 (atIndex seed12 240) = true := by
  have h : pinsChunk12 240 = true := by decide +kernel
  simpa only [pinsChunk12, quick_eq] using h

theorem pins12_ok : ∀ i ≤ Even4AP.cellCount 12, EdgeFacts12 (Even4AP.nodeBin 12 i) := by
  intro i hi
  change EdgeFacts12 (Even4AP.startBin 12 + 4 * i)
  have hnb : Even4AP.startBin 12 + 4 * i = 4 * (7243306 + i) + 1 := by
    rw [show Even4AP.startBin 12 = 28973225 by decide]; omega
  rw [hnb]
  have hc : i ≤ 650529 := hi
  let v := 7243306 + i
  by_cases h221 : 7243306 + i < 7274496
  · exact pinsTree12_ok 15 221 pt221 _ (by omega) h221
  by_cases h222 : 7243306 + i < 7307264
  · exact pinsTree12_ok 15 222 pt222 _ (by omega) h222
  by_cases h223 : 7243306 + i < 7340032
  · exact pinsTree12_ok 15 223 pt223 _ (by omega) h223
  by_cases h224 : 7243306 + i < 7372800
  · exact pinsTree12_ok 15 224 pt224 _ (by omega) h224
  by_cases h225 : 7243306 + i < 7405568
  · exact pinsTree12_ok 15 225 pt225 _ (by omega) h225
  by_cases h226 : 7243306 + i < 7438336
  · exact pinsTree12_ok 15 226 pt226 _ (by omega) h226
  by_cases h227 : 7243306 + i < 7471104
  · exact pinsTree12_ok 15 227 pt227 _ (by omega) h227
  by_cases h228 : 7243306 + i < 7503872
  · exact pinsTree12_ok 15 228 pt228 _ (by omega) h228
  by_cases h229 : 7243306 + i < 7536640
  · exact pinsTree12_ok 15 229 pt229 _ (by omega) h229
  by_cases h230 : 7243306 + i < 7569408
  · exact pinsTree12_ok 15 230 pt230 _ (by omega) h230
  by_cases h231 : 7243306 + i < 7602176
  · exact pinsTree12_ok 15 231 pt231 _ (by omega) h231
  by_cases h232 : 7243306 + i < 7634944
  · exact pinsTree12_ok 15 232 pt232 _ (by omega) h232
  by_cases h233 : 7243306 + i < 7667712
  · exact pinsTree12_ok 15 233 pt233 _ (by omega) h233
  by_cases h234 : 7243306 + i < 7700480
  · exact pinsTree12_ok 15 234 pt234 _ (by omega) h234
  by_cases h235 : 7243306 + i < 7733248
  · exact pinsTree12_ok 15 235 pt235 _ (by omega) h235
  by_cases h236 : 7243306 + i < 7766016
  · exact pinsTree12_ok 15 236 pt236 _ (by omega) h236
  by_cases h237 : 7243306 + i < 7798784
  · exact pinsTree12_ok 15 237 pt237 _ (by omega) h237
  by_cases h238 : 7243306 + i < 7831552
  · exact pinsTree12_ok 15 238 pt238 _ (by omega) h238
  by_cases h239 : 7243306 + i < 7864320
  · exact pinsTree12_ok 15 239 pt239 _ (by omega) h239
  exact pinsTree12_ok 15 240 pt240 _ (by omega) (by omega)

-- Register step12 / Valid12 / TableExt12
def step12 (data : ℕ → Reg) (logs : ℕ → ℕ) (d : ℕ) : Bool :=
  let m := moeb d
  if m = 0 then decide (data d = data (d - 1))
  else pin12 d (logs d) && decide (data d = update (data (d - 1)) m (logs d) d)

theorem step12_ok {data : ℕ → Reg} {logs : ℕ → ℕ} {n : ℕ}
    (ok : step12 data logs (n + 1) = true) (prev : data n = record (Even4AP.rate 12) n) :
    data (n + 1) = record (Even4AP.rate 12) (n + 1) := by
  rw [record]
  by_cases hz : moeb (n + 1) = 0
  · rw [hz, no_change, ← prev]
    simpa only [step12, hz, ite_true, Nat.add_sub_cancel, decide_eq_true_eq] using ok
  · simp only [step12, hz, ite_false, Bool.and_eq_true_iff, decide_eq_true_eq, Nat.add_sub_cancel] at ok
    rw [pin12_sound (Nat.succ_pos _) ok.1, ← prev]
    exact ok.2

def batch12 (data : ℕ → Reg) (logs : ℕ → ℕ) (s n : ℕ) : Bool :=
  (List.range n).all fun i => step12 data logs (s + i + 1)

abbrev Valid12 (data : ℕ → Reg) (logs : ℕ → ℕ) (s n : ℕ) : Prop :=
  ∀ i : ℕ, s ≤ i → i < s + n → step12 data logs (i + 1) = true

theorem batch12_ok {s n : ℕ} {data : ℕ → Reg} {logs : ℕ → ℕ}
    (h : batch12 data logs s n = true) : Valid12 data logs s n := by
  intro i l u
  have H := List.all_eq_true.mp h (i - s) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le l] using H

theorem append12 {s l r : ℕ} {data : ℕ → Reg} {logs : ℕ → ℕ}
    (a : Valid12 data logs s l) (b : Valid12 data logs (s + l) r) : Valid12 data logs s (l + r) := by
  intro i lo hi
  by_cases h : i < s + l
  · exact a i lo h
  · exact b i (by omega) (by omega)

structure TableExt12 where
  data : ℕ → Reg
  correct : ∀ n ≤ 12000, data n = record (Even4AP.rate 12) n

def checkedTable12 (data : ℕ → Reg) (logs : ℕ → ℕ)
    (z : data 0 = Registers.empty) (all : Valid12 data logs 0 12000) : TableExt12 where
  data := data
  correct n hn := by
    induction n with
    | zero => exact z
    | succ n ih => exact step12_ok (all n (Nat.zero_le _) (by omega)) (ih (by omega))

-- Affine node bounds at R=2^20
def downStep12 (x : ℕ) := ((x - 1) * ((quick seed12 4).1 - scale)) / scale
def upStep12 (x : ℕ) := (x * ((quick seed12 4).2 - scale)) / scale + 1

private noncomputable def y12 (s i : ℕ) := Real.exp (((Even4AP.nodeBin 12 (s + i) : ℕ) : ℝ) / ((Even4AP.rate 12 : ℕ) : ℝ))

private theorem step_y12 (s k : ℕ) :
    y12 s (k + 1) = y12 s k * Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) := by
  have idx : Even4AP.nodeBin 12 (s + (k + 1)) = Even4AP.nodeBin 12 (s + k) + 4 := by unfold Even4AP.nodeBin; ring
  rw [y12, idx, Nat.cast_add, Nat.cast_ofNat, add_div, Real.exp_add]; rfl

private theorem near12 {s i : ℕ} (h : EdgeFacts12 (Even4AP.nodeBin 12 (s + i))) :
    y12 s i ≤ (node12 (s + i) : ℝ) ∧ (node12 (s + i) : ℝ) ≤ y12 s i + 1 := by
  have eqn : node12 (s + i) = ⌈y12 s i⌉₊ := by
    rw [node12, h.edge]; rfl
  rw [eqn]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le⟩

private theorem upper_cast12 (a d : ℕ) (hd : 0 < d) : (a : ℝ) / d ≤ ((a / d + 1 : ℕ) : ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a / d))).le

private theorem rate_steps12 (l u : ℕ) :
    (downStep12 l : ℝ) ≤ ((l - 1 : ℕ) : ℝ) * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1) ∧
    (u : ℝ) * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1) ≤ (upStep12 u : ℝ) := by
  let p := atIndex seed12 4
  have cv := atIndex_covers unit12 4
  have pl : scale ≤ p.1 := by decide +kernel
  have ph : scale ≤ p.2 := pl.trans (by exact_mod_cast (cv.1.trans cv.2))
  have sp : (0 : ℝ) < scale := by norm_num
  have lo : (((p.1 - scale : ℕ) : ℝ) / scale) ≤ Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1 := by
    rw [Nat.cast_sub pl, div_le_iff₀ sp]; linarith only [cv.1]
  have hi : Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1 ≤ (((p.2 - scale : ℕ) : ℝ) / scale) := by
    rw [Nat.cast_sub ph, le_div_iff₀ sp]; linarith only [cv.2]
  rw [downStep12, upStep12, quick_eq]
  constructor
  · calc _ ≤ ((((l - 1) * (p.1 - scale) : ℕ) : ℝ) / scale) := Nat.cast_div_le
      _ = ((l - 1 : ℕ) : ℝ) * (((p.1 - scale : ℕ) : ℝ) / scale) := by rw [Nat.cast_mul, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)
  · calc _ ≤ (u : ℝ) * (((p.2 - scale : ℕ) : ℝ) / scale) := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = (((u * (p.2 - scale) : ℕ) : ℝ) / scale) := by rw [Nat.cast_mul, mul_div_assoc]
      _ ≤ _ := upper_cast12 _ _ (by decide)

private theorem walk_affine12 {x z d e : ℕ} (y : ℕ → ℝ) (n : ℕ)
    (hy0l : ((x - 1 : ℕ) : ℝ) ≤ y 0) (hy0u : y 0 ≤ (x : ℝ)) (mono : Monotone y) (fin : y n ≤ (z : ℝ))
    (hstep : ∀ i, y (i + 1) = y i * Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)))
    (nonneg : 0 ≤ Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1)
    (hd : (d : ℝ) ≤ ((x - 1 : ℕ) : ℝ) * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1))
    (he : (z : ℝ) * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1) ≤ (e : ℝ)) :
    ∀ i ≤ n, ((x - 1 : ℕ) : ℝ) + (i : ℝ) * d ≤ y i ∧ y i ≤ (x : ℝ) + (i : ℝ) * e := by
  intro i hi
  induction i with
  | zero => simpa using And.intro hy0l hy0u
  | succ i ih =>
    obtain ⟨lo, up⟩ := ih (by omega)
    rw [hstep]
    have hy : y i ≤ z := (mono (by omega : i ≤ n)).trans fin
    have hx : ((x - 1 : ℕ) : ℝ) ≤ y i := hy0l.trans (mono (Nat.zero_le _))
    have d0 : (d : ℝ) ≤ y i * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1) :=
      hd.trans (mul_le_mul_of_nonneg_right hx nonneg)
    have e0 : y i * (Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1) ≤ (e : ℝ) :=
      (mul_le_mul_of_nonneg_right hy nonneg).trans he
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ⟨by linarith only [lo, d0], by linarith only [up, e0]⟩

private theorem node12_bounds_aux {s n x z d e : ℕ}
    (hx : x = node12 s) (hz : z = node12 (s + n))
    (hd : d = downStep12 x) (he : e = upStep12 z)
    (facts : ∀ k ≤ n, EdgeFacts12 (Even4AP.nodeBin 12 (s + k)))
    (k : ℕ) (hk : k ≤ n) :
    x - 1 + k * d ≤ node12 (s + k) ∧
    node12 (s + k) ≤ x + 1 + k * e := by
  have start := near12 (s := s) (i := 0) (facts 0 (Nat.zero_le _))
  simp only [Nat.add_zero, ← hx] at start
  have finish := near12 (s := s) (i := n) (facts n le_rfl)
  rw [← hz] at finish
  have xp : 0 < x := by
    by_contra! bad
    have zx : x = 0 := by omega
    have val := start.1
    rw [zx, Nat.cast_zero, y12] at val
    exact (Real.exp_pos _).not_ge val
  have beg : ((x - 1 : ℕ) : ℝ) ≤ y12 s 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
    exact sub_le_iff_le_add.mpr start.2
  have steps := rate_steps12 x z
  rw [← hd, ← he] at steps
  have nonneg : 0 ≤ Real.exp (4 / ((Even4AP.rate 12 : ℕ) : ℝ)) - 1 := by
    apply sub_nonneg.mpr; apply Real.one_le_exp; positivity
  have mono_y : Monotone (y12 s) := by
    intro a b hab; apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (show Even4AP.nodeBin 12 (s + a) ≤ Even4AP.nodeBin 12 (s + b) by unfold Even4AP.nodeBin; omega)
  have res := walk_affine12 (y12 s) n beg start.1 mono_y finish.1 (step_y12 s) nonneg steps.1 steps.2 k hk
  have rl : ((x - 1 + k * d : ℕ) : ℝ) ≤ (node12 (s + k) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul]; exact res.1.trans (near12 (facts k hk)).1
  have ru : (node12 (s + k) : ℝ) ≤ ((x + 1 + k * e : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_right_comm (x : ℝ) 1 _]
    exact (near12 (facts k hk)).2.trans (add_le_add res.2 (le_refl (1 : ℝ)))
  exact ⟨Nat.cast_le.mp rl, Nat.cast_le.mp ru⟩

theorem node12_bounds {s n : ℕ} (facts : ∀ k ≤ n, EdgeFacts12 (Even4AP.nodeBin 12 (s + k)))
    (k : ℕ) (hk : k ≤ n) :
    node12 s - 1 + k * downStep12 (node12 s) ≤ node12 (s + k) ∧
    node12 (s + k) ≤ node12 s + 1 + k * upStep12 (node12 (s + n)) :=
  node12_bounds_aux rfl rfl rfl rfl facts k hk

-- Midpoint tile extraction reusing FineGeometry.Nine.source + Mesh.lowMicro 9
private theorem round_bias12 : roundBias = ones 384 256 * (2 ^ 320 - 1) := by decide +kernel
private theorem round_mask12 : roundMask = mask 384 256 48 := by decide +kernel
private theorem micro_cap9 {i : ℕ} (hi : i < 256) : (atIndex (Mesh.seed 9) i).2 ≤ 2 ^ 161 := by
  have t : ∀ k : Fin 256, (atIndex (Mesh.seed 9) k).2 ≤ 2 ^ 161 := by decide +kernel
  exact t ⟨i, hi⟩

private theorem rounded_eq12 {f : ℕ → ℕ} {micro x : ℕ} (eqn : micro = packed 384 256 f)
    (hx : x ≤ 2 ^ 205) (hf : ∀ i < 256, f i ≤ 2 ^ 161) :
    rounded micro x = packed 384 256 (fun i => ceilProd x (f i)) := by
  have bound (i : ℕ) (hi : i < 256) : f i * x + (2 ^ 320 - 1) ≤ 2 ^ 161 * 2 ^ 205 + (2 ^ 320 - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul (hf i hi) hx) _
  have model : rounded micro x = slice 384 256 320 48 (micro * x + ones 384 256 * (2 ^ 320 - 1)) := by
    rw [rounded, round_bias12, round_mask12]; rfl
  rw [model, eqn, pack_scale, constant_eq _ _ _ (by decide), pack_add,
    slice_eq (by decide) _ _ _ (fun i hi => (bound i hi).trans_lt (by decide)) (by decide)]
  apply pack_congr; intro i hi
  rw [Nat.shiftRight_eq_div_pow, small_mod ((Nat.div_le_div_right (bound i hi)).trans_lt (by decide)),
    ceilProd, Nat.mul_comm x]

private theorem midTileAt12 {j : ℕ} {p : ℕ × ℕ} (cp : Covers (Even4AP.rate 12) j p)
    (ok : passesPair 9 p = true) :
    rounded (lowMicro 9) p.1 = packed 384 256 (fun i => ideal (Even4AP.rate 12) (j + 2 * i)) := by
  have ordp : p.1 ≤ p.2 := by exact_mod_cast cp.1.trans cp.2
  have ord {i : ℕ} : (atIndex (Mesh.seed 9) i).1 ≤ (atIndex (Mesh.seed 9) i).2 := by
    have c := atIndex_covers (seed_ok (q := 9) (by decide)) i
    exact_mod_cast c.1.trans c.2
  unfold passesPair at ok
  obtain ⟨cap, eqn⟩ := Bool.and_eq_true_iff.mp ok
  have upb := Nat.ble_eq.mp cap
  have a := rounded_eq12 (low_spec (q := 9) (by decide)) (ordp.trans upb) (fun i hi => ord.trans (micro_cap9 hi))
  have b := rounded_eq12 (high_spec (q := 9) (by decide)) upb (fun i hi => micro_cap9 hi)
  have same := (a.symm.trans (beq_iff_eq.mp eqn)).trans b
  change rounded (lowMicro 9) p.1 = _
  rw [a]
  apply pack_congr; intro i hi
  have eqi := congrArg (lane 384 i) same
  have size {v z : ℕ} (hv : v ≤ 2 ^ 205) (hz : z ≤ 2 ^ 161) : ceilProd v z < 2 ^ 384 := by
    unfold ceilProd
    exact (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hv hz) _)).trans_lt (by decide)
  rw [lane_word _ _ _ (fun t ht => size (ordp.trans upb) (ord.trans (micro_cap9 ht))) hi,
    lane_word _ _ _ (fun t ht => size upb (micro_cap9 ht)) hi] at eqi
  exact tight_product cp (covers9_to_12 (atIndex_covers (seed_ok (q := 9) (by decide)) i)) eqi

private def lastMidTile12 : ℕ := 0x3b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9aca0000000000000000003b9ac94200000000000000003b9ac1cf00000000000000003b9aba5c00000000000000003b9ab2e800000000000000003b9aab7500000000000000003b9aa40200000000000000003b9a9c8e00000000000000003b9a951b00000000000000003b9a8da800000000000000003b9a863400000000000000003b9a7ec100000000000000003b9a774e00000000000000003b9a6fdb00000000000000003b9a686700000000000000003b9a60f400000000000000003b9a598100000000000000003b9a520d00000000000000003b9a4a9a00000000000000003b9a432700000000000000003b9a3bb300000000000000003b9a344000000000000000003b9a2ccd00000000000000003b9a255a00000000000000003b9a1de600000000000000003b9a167300000000000000003b9a0f0000000000000000003b9a078d00000000000000003b9a001900000000000000003b99f8a600000000000000003b99f13300000000000000003b99e9c000000000000000003b99e24c00000000000000003b99dad900000000000000003b99d36600000000000000003b99cbf300000000000000003b99c47f00000000000000003b99bd0c00000000000000003b99b59900000000000000003b99ae2600000000000000003b99a6b300000000000000003b999f3f00000000000000003b9997cc00000000000000003b99905900000000000000003b9988e600000000000000003b99817300000000000000003b9979ff00000000000000003b99728c00000000000000003b996b1900000000000000003b9963a600000000000000003b995c3300000000000000003b9954c000000000000000003b994d4c00000000000000003b9945d900000000000000003b993e6600000000000000003b9936f300000000000000003b992f8000000000000000003b99280d00000000000000003b99209900000000000000003b99192600000000000000003b9911b300000000000000003b990a4000000000000000003b9902cd00000000000000003b98fb5a00000000000000003b98f3e700000000000000003b98ec7400000000000000003b98e50000000000000000003b98dd8d00000000000000003b98d61a00000000000000003b98cea700000000000000003b98c73400000000000000003b98bfc100000000000000003b98b84e00000000000000003b98b0db00000000000000003b98a96800000000000000003b98a1f500000000000000003b989a8200000000000000003b98930e00000000000000003b988b9b00000000000000003b98842800000000000000003b987cb5

private def lastMidChecks (k : ℕ) : Bool :=
  exactEdge (quick seed12 k) &&
    decide (up (quick seed12 k).1 = ((lastMidTile12 >>> (96 * ((k - 21729761) / 2))) &&& ((1 <<< 96) - 1)) + 1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lastMid_ok : (List.range 80).all (fun i => lastMidChecks (21729761 + 2 * i)) = true ∧
    exactEdge (quick seed12 21729921) = true ∧ up (quick seed12 21729921).1 > HistTile.bound := by decide +kernel

private theorem lastMidTile12_eq :
    lastMidTile12 = packed 96 256 (fun i => e12 (2 * (startBinAt 9 34738 + i) + 1)) := by
  have hsb : startBinAt 9 34738 = 10864880 := by decide
  have hconst : packed 96 256 (fun i => (lastMidTile12 >>> (96 * i)) &&& ((1 <<< 96) - 1)) = lastMidTile12 := by decide +kernel
  rw [← hconst]
  apply pack_congr; intro i hi
  have hlive : (lastMidTile12 >>> (96 * i)) &&& ((1 <<< 96) - 1) ≤ HistTile.bound := by
    have ht : ∀ r : Fin 256, ((lastMidTile12 >>> (96 * r.val)) &&& ((1 <<< 96) - 1)) ≤ HistTile.bound := by decide +kernel
    exact ht ⟨i, hi⟩
  rw [hsb, show 2 * (10864880 + i) + 1 = 21729761 + 2 * i by ring]
  by_cases hlt : i < 80
  · have ck := List.all_eq_true.mp lastMid_ok.1 i (List.mem_range.mpr hlt)
    simp only [lastMidChecks, quick_eq, Bool.and_eq_true_iff, decide_eq_true_eq] at ck
    have hdiv : (21729761 + 2 * i - 21729761) / 2 = i := by omega
    rw [hdiv] at ck
    have term := terminalAt (atIndex_covers unit12 (21729761 + 2 * i)) ck.1
    rw [term] at ck
    have hi_sub : ideal (Even4AP.rate 12) (21729761 + 2 * i) - 1 = (lastMidTile12 >>> (96 * i)) &&& ((1 <<< 96) - 1) := by omega
    rw [e12, hi_sub, min_eq_right hlive]
  · have hbound : (lastMidTile12 >>> (96 * i)) &&& ((1 <<< 96) - 1) = HistTile.bound := by
      have : ∀ r : Fin 256, 80 ≤ r.val → (lastMidTile12 >>> (96 * r.val)) &&& ((1 <<< 96) - 1) = HistTile.bound := by decide +kernel
      exact this ⟨i, hi⟩ (by dsimp; omega)
    have ge : 21729921 ≤ 21729761 + 2 * i := by omega
    have term := terminalAt (atIndex_covers unit12 21729921) (by simpa only [quick_eq] using lastMid_ok.2.1)
    have big : HistTile.bound < ideal (Even4AP.rate 12) 21729921 := by
      rw [← term]; exact (by simpa only [quick_eq] using lastMid_ok.2.2)
    have bigi := big.trans_le (ideal_mono _ ge)
    have eout : e12 (21729761 + 2 * i) = HistTile.bound := min_eq_left (by omega)
    rw [hbound, eout]

def midChecked12 (t : ℕ) : Bool :=
  if t < 34738 then passesPair 9 (mul (Nine.source.anchor t) (unit seed12)) else true

def midTile12 (t : ℕ) : ℕ :=
  if t < 34738 then
    compact 8 384 96 (rounded (lowMicro 9) (mul (Nine.source.anchor t) (unit seed12)).1 - roundOnes)
  else if t = 34738 then lastMidTile12 else ones 96 256 * HistTile.bound

theorem midTile12_eq (t : ℕ) (ok : midChecked12 t = true) :
    midTile12 t = packed 96 256 (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) := by
  by_cases ht : t < 34738
  · have ok' : passesPair 9 (mul (Nine.source.anchor t) (unit seed12)) = true := by simpa [midChecked12, ht] using ok
    have j9_le : startBinAt 9 t ≤ Mesh.capBin 9 := by unfold startBinAt; rw [show Mesh.baseBin 9 = 1971952 by decide, show Mesh.capBin 9 = 10864959 by decide]; omega
    have cov := mul_covers (covers9_to_12 (Nine.source.covers t j9_le)) unit12
    have raw := midTileAt12 cov ok'
    have one (i : ℕ) (_ : i < 256) : 1 ≤ ideal (Even4AP.rate 12) (2 * startBinAt 9 t + 1 + 2 * i) :=
      Nat.ceil_pos.mpr (Real.exp_pos _)
    have le_cap (i : ℕ) (hi : i < 256) : 2 * (startBinAt 9 t + i) + 1 ≤ Even4AP.capBin 12 := by
      unfold startBinAt; rw [show Mesh.baseBin 9 = 1971952 by decide, show Even4AP.capBin 12 = 21729919 by decide]; omega
    have live_eq (i : ℕ) (hi : i < 256) : e12 (2 * (startBinAt 9 t + i) + 1) = ideal (Even4AP.rate 12) (2 * startBinAt 9 t + 1 + 2 * i) - 1 := by
      have hpb : logBin (Even4AP.rate 12) HistTile.bound = Even4AP.capBin 12 := pin_constants12.2.1
      have hlc : logBin (Even4AP.rate 12) HistTile.bound ≥ 2 * startBinAt 9 t + 1 + 2 * i := by
        have := le_cap i hi; omega
      have covb : ideal (Even4AP.rate 12) (2 * startBinAt 9 t + 1 + 2 * i) ≤ HistTile.bound :=
        (ideal_log (by decide : 0 < HistTile.bound)).2 hlc
      have idx : 2 * (startBinAt 9 t + i) + 1 = 2 * startBinAt 9 t + 1 + 2 * i := by ring
      rw [idx]; exact min_eq_right (by omega)
    have sub : rounded (lowMicro 9) (mul (Nine.source.anchor t) (unit seed12)).1 - roundOnes =
        packed 384 256 (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) := by
      rw [raw, round_ones, ones_eq _ _ (by decide : 0 < 384), pack_sub _ _ _ _ one]
      exact pack_congr _ _ fun i hi => (live_eq i hi).symm
    have fit : ∀ i < 256, e12 (2 * (startBinAt 9 t + i) + 1) < 2 ^ 96 := fun i _ =>
      (min_le_left _ _ : e12 _ ≤ HistTile.bound).trans_lt (by decide)
    rw [midTile12, ite_eq_left ht, sub]
    exact compact_eq 8 384 96 (by decide) (by decide) _ fit
  · rw [midTile12, ite_eq_right ht]
    by_cases he : t = 34738
    · subst t; simp [lastMidTile12_eq]
    · rw [ite_eq_right he, constant_eq _ _ _ (by decide : 0 < 96)]
      apply pack_congr; intro i _
      have gt_cap : Even4AP.capBin 12 < 2 * (startBinAt 9 t + i) + 1 := by
        unfold startBinAt; rw [show Mesh.baseBin 9 = 1971952 by decide, show Even4AP.capBin 12 = 21729919 by decide]; omega
      have hpb : logBin (Even4AP.rate 12) HistTile.bound = Even4AP.capBin 12 := pin_constants12.2.1
      have beyond : ¬ ideal (Even4AP.rate 12) (2 * (startBinAt 9 t + i) + 1) ≤ HistTile.bound := by
        intro x; have v := (ideal_log (by decide : 0 < HistTile.bound)).1 x; omega
      exact (min_eq_left (by omega)).symm

def midCollect12 : ℕ → ℕ → Bool × ℕ
  | 0, t => (midChecked12 t, midTile12 t)
  | k + 1, t =>
    let n := 1 <<< k
    let l := midCollect12 k t
    let u := midCollect12 k (t + n)
    (l.1 && u.1, l.2 + (u.2 <<< (96 * (256 * n))))

theorem midCollect12_eq (k t : ℕ) (ok : (midCollect12 k t).1 = true) :
    (midCollect12 k t).2 = packed 96 (2 ^ (8 + k)) (fun i => e12 (2 * (startBinAt 9 t + i) + 1)) := by
  have sz (m : ℕ) : 2 ^ (8 + m) = 256 * 2 ^ m := by rw [pow_add]; rfl
  rw [sz]
  induction k generalizing t with
  | zero => simpa only [midCollect12, pow_zero, Nat.mul_one] using midTile12_eq t ok
  | succ k ih =>
    simp only [midCollect12, Nat.one_shiftLeft, Bool.and_eq_true_iff] at ok ⊢
    rw [ih t ok.1, ih (t + 2 ^ k) ok.2, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 96) ^ (256 * 2 ^ k))]
    have dim : 256 * 2 ^ (k + 1) = 256 * 2 ^ k + 256 * 2 ^ k := by ring
    have ix (i : ℕ) : startBinAt 9 (t + 2 ^ k) + i = startBinAt 9 t + (256 * 2 ^ k + i) := by unfold startBinAt; ring
    simp only [dim, ix]
    exact (Packing.split _ _ _ _).symm

-- Boundary-safe vectorized right-shift reachR (midpoint splitter for SharedBand.Block)
def reachR (p op addr : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    let s := 1 <<< k
    let bit := (addr >>> k) &&& op
    let moved := x &&& wideMask bit p
    let keep := moved &&& ((wideMask bit (p - s)) <<< s)
    reachR p op addr k (x - moved + (keep >>> s))

private theorem shift_clean {p n s : ℕ} (hp : 0 < p) (hsp : s ≤ p) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 2 ^ p) :
    packed p n (fun i => (g i &&& ((2 ^ (p - s) - 1) <<< s))) >>> s =
      packed p n (fun i => g i / 2 ^ s) := by
  let h := fun i => g i &&& ((2 ^ (p - s) - 1) <<< s)
  have hh : ∀ i < n, h i < 2 ^ p := fun i hi => lt_of_le_of_lt Nat.and_le_left (hg i hi)
  have hq : ∀ i < n, g i / 2 ^ s < 2 ^ p := fun i hi => (Nat.div_le_self _ _).trans_lt (hg i hi)
  have hmod (i : ℕ) (hi : i < n) (j : ℕ) :
      (h i).testBit j = (decide (s ≤ j) && (g i).testBit j) := by
    dsimp only [h]
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hjs : s ≤ j
    · by_cases hjp : j < p
      · simp [hjs, show j - s < p - s by omega]
      · have gz : (g i).testBit j = false := Nat.testBit_lt_two_pow ((hg i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hjs, gz]
    · simp [hjs]
  apply word_eq_of_testBit hp _ hq
  · intro i hi j hj
    rw [Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
    by_cases hjp : j + s < p
    · rw [show s + (p * i + j) = p * i + (j + s) by omega, word_testBit _ hh hi hjp, hmod i hi, decide_eq_true (by omega : s ≤ j + s), Bool.true_and]
    · have next_zero : (packed p n h).testBit (p * (i + 1) + (j + s - p)) = false := by
        by_cases hi1 : i + 1 < n
        · rw [word_testBit _ hh hi1 (by omega : j + s - p < p), hmod (i + 1) hi1, decide_eq_false (by omega : ¬ s ≤ j + s - p), Bool.false_and]
        · have hmul : p * n ≤ p * (i + 1) := Nat.mul_le_mul_left p (by omega)
          exact high_bit _ hh (by omega)
      have hpi : p * (i + 1) = p * i + p := Nat.mul_succ p i
      rw [show s + (p * i + j) = p * (i + 1) + (j + s - p) by omega, next_zero]
      symm
      exact Nat.testBit_lt_two_pow ((hg i hi).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p ≤ j + s)))
  · intro t ht
    rw [Nat.testBit_shiftRight]
    exact high_bit _ hh (by omega)

theorem reachR_eq {p n : ℕ} (hp : 0 < p) (a : ℕ → ℕ) (af : Fits p n a)
    (k : ℕ) (hkp : 2 ^ k ≤ 2 * p) (hk : k ≤ p) (f : ℕ → ℕ) (ff : Fits p n f) :
    reachR p (ones p n) (packed p n a) k (packed p n f) =
      packed p n (fun i => f i / 2 ^ (Nat.mod (a i) (2 ^ k))) := by
  induction k generalizing f with
  | zero => simp only [reachR, pow_zero]; apply pack_congr; intro i _; rw [show Nat.mod (a i) 1 = 0 from Nat.mod_one (a i), pow_zero, Nat.div_one]
  | succ k ih =>
    have hs : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    have hkp' : 2 ^ k ≤ p := by
      have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    let s := 2 ^ k
    let b := fun i => Nat.mod (a i >>> k) 2
    have sb (i : ℕ) : b i < 2 := Nat.mod_lt _ (by decide)
    have bit : (packed p n a >>> k) &&& ones p n = packed p n b := by
      have one : ones p n = mask p n 1 := by simp [mask]
      rw [one]; exact slice_eq hp k 1 a af (by omega)
    let g := fun i => if b i = 1 then f i else 0
    have maskFit : Fits p n (fun i => b i * (2 ^ p - 1)) := fun i _ => by
      have h := sb i; rcases (show b i = 0 ∨ b i = 1 by omega) with z | z <;> simp [z, Nat.two_pow_pos]
    have moving : packed p n f &&& wideMask (packed p n b) p = packed p n g := by
      rw [wideMask_eq, pack_scale, word_and hp _ _ ff maskFit]
      apply pack_congr; intro i hi
      have h := sb i; rcases (show b i = 0 ∨ b i = 1 by omega) with v | v
      · simp [g, v]
      · simp [g, v, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (ff i hi)]
    have maskKeepFit : Fits p n (fun i => b i * (2 ^ (p - s) - 1) * 2 ^ s) := fun i _ => by
      have h := sb i
      rcases (show b i = 0 ∨ b i = 1 by omega) with z | z
      · simp [z, Nat.two_pow_pos]
      · simp only [z, one_mul]
        have hlt : 2 ^ (p - s) - 1 < 2 ^ (p - s) := Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        exact (Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos s)).trans_le (by rw [← pow_add, Nat.sub_add_cancel hkp'])
    have keepEq : packed p n g &&& ((wideMask (packed p n b) (p - s)) <<< s) =
        packed p n (fun i => g i &&& ((2 ^ (p - s) - 1) <<< s)) := by
      rw [wideMask_eq, pack_scale, Nat.shiftLeft_eq, pack_scale]
      have gf : Fits p n g := fun i hi => by unfold g; split <;> [exact ff i hi; exact Nat.two_pow_pos _]
      rw [word_and hp _ _ gf maskKeepFit]
      apply pack_congr; intro i _
      have h := sb i; rcases (show b i = 0 ∨ b i = 1 by omega) with v | v <;> simp [g, v, Nat.shiftLeft_eq]
    have g_le (i : ℕ) (_ : i < n) : g i ≤ f i := by unfold g; split <;> omega
    have gf : Fits p n g := fun i hi => (g_le i hi).trans_lt (ff i hi)
    let moved := fun i => f i - g i + g i / 2 ^ s
    have mf : Fits p n moved := fun i hi => by
      unfold moved g; split
      · simp only [Nat.sub_self, Nat.zero_add]; exact (Nat.div_le_self _ _).trans_lt (ff i hi)
      · simpa using ff i hi
    have transform (i : ℕ) : moved i / 2 ^ (Nat.mod (a i) (2 ^ k)) = f i / 2 ^ (Nat.mod (a i) (2 ^ (k + 1))) := by
      have ds : Nat.mod (a i) (2 ^ (k + 1)) = Nat.mod (a i) (2 ^ k) + 2 ^ k * b i := by
        dsimp [b]; rw [Nat.shiftRight_eq_div_pow, pow_succ]; exact Nat.mod_mul
      rw [ds]
      have h := sb i; rcases (show b i = 0 ∨ b i = 1 by omega) with z | z
      · simp [moved, g, z]
      · simp [moved, g, z, s, pow_add, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [reachR, bit, moving, hs, keepEq, shift_clean hp hkp' g gf, pack_sub _ _ _ _ g_le, pack_add]
    change reachR p _ _ k (packed p n moved) = _
    rw [ih (hkp'.trans (by omega : p ≤ 2 * p)) (by omega) moved mf]
    exact pack_congr _ _ fun i _ => transform i

-- Q12 projection onto 4 coprime residues {1, 5, 7, 11} using BinWindows.project (no SwarG/Transpose needed!)
abbrev mu12 : ℕ := 91625968982
def res12 : ℕ → ℕ | 0 => 1 | 1 => 5 | 2 => 7 | 3 => 11 | _ => 1
def rwin12 : ℕ → ℕ | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 10 | _ => 0

theorem rwin12_spec (c : ℕ) (hc : c < 4) : residue 12 (res12 c) = rwin12 c := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide

def projectHalf12 (g width edges data : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let n := 1 <<< g
  let b := ncycles 12 width
  let w := 12 * b
  let op0 := ones 96 n
  let r := remainder 12 mu12 op0 edges
  let org := spread g 96 w r g
  let v := spread g width w data g
  let moved := reach w (ones w n) org 4 v
  let pat := ones 12 (n * b)
  let opw := ones w n
  let p0 := compact g w 8 (BinWindows.project 12 w b opw pat 0 moved)
  let p1 := compact g w 8 (BinWindows.project 12 w b opw pat 4 moved)
  let p2 := compact g w 8 (BinWindows.project 12 w b opw pat 6 moved)
  let p3 := compact g w 8 (BinWindows.project 12 w b opw pat 10 moved)
  (p0, p1, p2, p3)

theorem projectHalf12_eq (g : ℕ) (lo hi : ℕ → ℕ) (width : ℕ) (edges data : ℕ)
    (w96 : 96 ≤ width) (b256 : ncycles 12 width ≤ 256)
    (fb : ∀ i < 2 ^ g, lo i ≤ 1000000000) (fm : ∀ i < 2 ^ g, lo i ≤ hi i)
    (fg : ∀ i < 2 ^ g, hi i - lo i ≤ 3000) (fw : ∀ i < 2 ^ g, hi i - lo i + 49 ≤ width)
    (he : edges = packed 96 (2 ^ g) lo)
    (hd : data = packed width (2 ^ g) (fun i => payload width (lo i) 0 (hi i - lo i))) :
    let res := projectHalf12 g width edges data
    res.1 = packed 8 (2 ^ g) (fun i => countCell 12 (lo i) (hi i - lo i) 1) ∧
    res.2.1 = packed 8 (2 ^ g) (fun i => countCell 12 (lo i) (hi i - lo i) 5) ∧
    res.2.2.1 = packed 8 (2 ^ g) (fun i => countCell 12 (lo i) (hi i - lo i) 7) ∧
    res.2.2.2 = packed 8 (2 ^ g) (fun i => countCell 12 (lo i) (hi i - lo i) 11) := by
  let n := 2 ^ g
  let b := ncycles 12 width
  let w := 12 * b
  let rem := fun i => Nat.mod (lo i) 12
  let start := fun i => lo i - rem i
  let len := fun i => hi i - lo i
  let pay := fun i => payload width (lo i) 0 (len i)
  let mv := fun i => payload w (start i) (rem i) (rem i + len i)
  have bp : 0 < b := Nat.succ_pos _
  have maxw : width + 12 ≤ w ∧ 8 * 12 ≤ w := by
    let x := max (8 * 12) (width + 12)
    have h : x < 12 * (x / 12 + 1) := by rw [Nat.mul_comm 12]; exact (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
    exact ⟨(le_max_right ..).trans h.le, (le_max_left ..).trans h.le⟩
  have wp : 0 < w := by omega
  have old : width ≤ w := by omega
  have hi96 : 96 ≤ w := by omega
  have rl (i : ℕ) : rem i < 12 := Nat.mod_lt _ (by decide)
  have md (i : ℕ) : Nat.mod (rem i) (2 ^ 4) = rem i := Nat.mod_eq_of_lt ((rl i).trans (by decide))
  have rr (i : ℕ) : rem i ≤ lo i := Nat.mod_le ..
  have st (i : ℕ) : start i + rem i = lo i := Nat.sub_add_cancel (rr i)
  have cap (i : ℕ) (hi_lt : i < n) : rem i + len i + 49 ≤ w := by have l := fw i hi_lt; have r := rl i; dsimp [len]; omega
  have whole (i : ℕ) (hi_lt : i < n) : pay i * 2 ^ (rem i) = mv i := by
    rw [← Nat.shiftLeft_eq]; exact payload_move (rr i) (fw i hi_lt) (cap i hi_lt)
  have fit0 : Fits width n pay := fun i hi_lt => payload_fit (Nat.zero_le _) (by have := fw i hi_lt; dsimp [len]; omega)
  have fit1 : Fits w n mv := fun i hi_lt => payload_fit (by have := cap i hi_lt; omega) (by have := cap i hi_lt; omega)
  have rf : Fits 96 n rem := fun i _ => (rl i).trans_le (by decide)
  have wf : Fits w n rem := fun i hi_lt => (rf i hi_lt).trans_le (Nat.pow_le_pow_right (by decide) hi96)
  have eqn : ∀ i < n, pay i * 2 ^ (Nat.mod (rem i) (2 ^ 4)) < 2 ^ w := fun i hi_lt => by rw [md, whole i hi_lt]; exact fit1 i hi_lt
  have move := (reach_eq wp rem wf 4 (by omega) pay eqn).trans (pack_congr _ _ fun i hi_lt => by rw [md, whole i hi_lt])
  have params : 2 ^ 40 ≤ 12 * mu12 ∧ 12 * mu12 ≤ 2 ^ 40 + 12 ∧ 1000000000 * 12 < 2 ^ 40 ∧ mu12 ≤ 2 ^ 40 := by decide
  have rword := remainder_eq (by decide : 0 < 12) params.1 params.2.1 params.2.2.1 params.2.2.2 lo (n := n) fb
  change remainder 12 mu12 (ones 96 n) (packed 96 n lo) = packed 96 n rem at rword
  have rwin_ck (r : ℕ) (hr : r < 12) (ok_lt : ∀ i < n, countCell 12 (lo i) (len i) r < 256) :
      compact g w 8 (BinWindows.project 12 w b (ones w n) (ones 12 (n * b)) (residue 12 r) (packed w n mv)) =
        packed 8 n (fun i => countCell 12 (lo i) (len i) r) := by
    have hres : residue 12 r < 12 := Nat.mod_lt _ (by decide)
    have ac : ∀ i < n, window 12 b (residue 12 r) (mv i) = countCell 12 (lo i) (len i) r := fun i hi_lt => by
      have origin : 12 ∣ start i := ⟨lo i / 12, by have d := Nat.div_add_mod (lo i) 12; change 12 * (lo i / 12) + rem i = lo i at d; have := rr i; dsimp [start]; omega⟩
      have v := window_eq (by decide : 0 < 12) bp (rfl : w = 12 * b) origin (Nat.le_add_right (rem i) (len i)) (cap i hi_lt) hr
      simpa only [mv, st, Nat.add_sub_cancel_left] using v
    have okw : ∀ i < n, window 12 b (residue 12 r) (mv i) < 256 := fun i hi_lt => by rw [ac i hi_lt]; exact ok_lt i hi_lt
    rw [show packed w n mv = packed (12 * b) n mv from rfl, show w = 12 * b from rfl,
      BinWindows.project_eq (by decide) bp b256 hres mv fit1 okw,
      compact_eq g (12 * b) 8 wp (by omega) _ okw]
    exact pack_congr _ _ fun i hi_lt => ac i hi_lt
  have cnt_cap (r : ℕ) (i : ℕ) (hi_lt : i < n) : countCell 12 (lo i) (len i) r < 256 :=
    (count_cap (by decide : 0 < 12) (fg i hi_lt) (lo i) r).trans_lt (by decide)
  have m_eq : reach w (ones w n) (spread g 96 w (remainder 12 mu12 (ones 96 n) edges) g) 4 (spread g width w data g) =
      packed w n mv := by
    rw [he, rword, hd, spread_eq (by decide : 0 < 96) hi96 g rem rf, spread_eq (by omega) old g pay fit0, move]
  have h0 := rwin_ck 1 (by decide) (cnt_cap 1)
  have h1 := rwin_ck 5 (by decide) (cnt_cap 5)
  have h2 := rwin_ck 7 (by decide) (cnt_cap 7)
  have h3 := rwin_ck 11 (by decide) (cnt_cap 11)
  simp only [show residue 12 1 = 0 by decide, show residue 12 5 = 4 by decide,
    show residue 12 7 = 6 by decide, show residue 12 11 = 10 by decide] at h0 h1 h2 h3
  dsimp only [projectHalf12]
  rw [Nat.one_shiftLeft, show (2 ^ g) = n from rfl, m_eq]
  exact ⟨h0, h1, h2, h3⟩

-- Interleave 8-bit lanes + split CommonBands.b* into R=2^20 4-class Block12
def interleave8 (g l r : ℕ) : ℕ :=
  let n := 1 <<< g
  spread g 8 16 l g + (spread g 8 16 r g <<< 8)

theorem interleave8_eq (g : ℕ) (L R : ℕ → ℕ) (fL : Fits 8 (2 ^ g) L) (fR : Fits 8 (2 ^ g) R) :
    interleave8 g (packed 8 (2 ^ g) L) (packed 8 (2 ^ g) R) =
      packed 8 (2 ^ (g + 1)) (fun j => if Nat.mod j 2 = 0 then L (j / 2) else R (j / 2)) := by
  rw [interleave8, spread_eq (by decide) (by decide) g L fL, spread_eq (by decide) (by decide) g R fR,
    Nat.shiftLeft_eq, pack_scale, pack_add, pow_succ' 2 g,
    LaneTools.pairs 8 (2 ^ g) (fun j => if Nat.mod j 2 = 0 then L (j / 2) else R (j / 2)),
    show (2 * 8 : ℕ) = 16 by decide]
  apply pack_congr; intro i _
  have hev : Nat.mod (2 * i) 2 = 0 := Nat.mul_mod_right 2 i
  have hod : Nat.mod (2 * i + 1) 2 = 1 := Nat.mul_add_mod 2 i 1
  have hd0 : (2 * i) / 2 = i := by omega
  have hd1 : (2 * i + 1) / 2 = i := by omega
  simp only [hev, ite_true, hod, Nat.one_ne_zero, ite_false, hd0, hd1]

def splitProject4 {k9 t9 : ℕ} (a : Block (8 + k9) (fun i => HistTile.e 9 (startBinAt 9 t9 + i)))
    (mid : ℕ) : ℕ :=
  let g := 8 + k9
  let n9 := 1 <<< g
  let n20 := 1 <<< (g + 1)
  let w := a.width
  let lGap := spread g 96 w (mid - a.edges) g
  let bits := Nat.log2 w + 1
  let opw := ones w n9
  let rightD := reachR w opw lGap bits a.data
  let leftD := a.data - reach w opw lGap bits rightD
  let L := projectHalf12 g w a.edges leftD
  let R := projectHalf12 g w mid rightD
  let c0 := interleave8 g L.1 R.1
  let c1 := interleave8 g L.2.1 R.2.1
  let c2 := interleave8 g L.2.2.1 R.2.2.1
  let c3 := interleave8 g L.2.2.2 R.2.2.2
  let B := 8 * n20
  c0 ||| (c1 <<< B) ||| (c2 <<< (2 * B)) ||| (c3 <<< (3 * B))

noncomputable def hist12 (a j : ℕ) : ℕ := count 12 HistTile.bound (logBin (Even4AP.rate 12)) 1 a j

theorem e12_gt_one {j : ℕ} (hj : Even4AP.baseBin 12 ≤ j) : 1 < ideal (Even4AP.rate 12) j := by
  have hb : 0 < Even4AP.baseBin 12 := by decide
  by_contra! cap
  have atOne := (ideal_log (by decide : 0 < 1)).1 cap
  have z : logBin (Even4AP.rate 12) 1 = 0 := by simp [logBin]
  omega

private theorem one_count12 (B a j : ℕ) :
    BinTransfer.count 12 B (logBin (Even4AP.rate 12)) 1 a j = ((Ico (ideal (Even4AP.rate 12) j) (ideal (Even4AP.rate 12) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime LogShort.wheel ∧ Nat.mod m 12 = Nat.mod a 12)).card := by
  classical
  have char (m : ℕ) (hm : 0 < m) :
      logBin (Even4AP.rate 12) m = j ↔ m ∈ Ico (ideal (Even4AP.rate 12) j) (ideal (Even4AP.rate 12) (j + 1)) := by
    rw [mem_Ico, ideal_log hm, ← not_le, ideal_log hm]; omega
  rw [count_tuples]
  simp only [AtomTuples.index, AtomTuples.product, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← card_filter]
  apply card_bij (fun t _ => AtomTuples.value (t 0))
  · intro t ht
    obtain ⟨hjt, hct⟩ := (mem_filter.mp ht).2
    have mx : AtomTuples.value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    exact mem_filter.mpr ⟨(char _ (AtomTuples.value_pos (t 0))).mp hjt, (t 0).prop.1, mx, (t 0).prop.2, hct⟩
  · intro t _ u _ he; funext i; have ez : i = 0 := Subsingleton.elim _ _; subst i; exact Subtype.ext (Fin.ext he)
  · intro m hm
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := mem_filter.mp hm
    let v : AtomTuples.Atom B := ⟨⟨m, by omega⟩, hm1, hmw⟩
    exact ⟨fun _ => v, mem_filter.mpr ⟨mem_univ _, (char m (by omega)).mpr inCell, hmc⟩, rfl⟩

theorem hist12_eq {a j : ℕ} (ha : a < 12) (hj : 1 < ideal (Even4AP.rate 12) j) :
    hist12 a j = countCell 12 (e12 j) (e12 (j + 1) - e12 j) a := by
  classical
  have hc : hist12 a j = ((Ico (ideal (Even4AP.rate 12) j) (ideal (Even4AP.rate 12) (j + 1))).filter
      (fun m => 1 < m ∧ m ≤ HistTile.bound ∧ m.Coprime LogShort.wheel ∧ Nat.mod m 12 = Nat.mod a 12)).card := by
    rw [hist12]; exact one_count12 HistTile.bound a j
  rw [hc]
  -- Rewrite Ico bounds cleanly into countCell 12 (e12 j) (e12 (j+1) - e12 j)
  have hdle : e12 j ≤ e12 (j + 1) := e12_mono (Nat.le_succ j)
  have hlo : 1 ≤ ideal (Even4AP.rate 12) j := by omega
  have hhi : 1 ≤ ideal (Even4AP.rate 12) (j + 1) := hlo.trans (ideal_mono _ (Nat.le_succ j))
  unfold countCell active
  apply card_bij (fun m _ => m - (e12 j + 1))
  · intro m hm
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := mem_filter.mp hm
    have hmem := mem_Ico.mp inCell
    have hl : e12 j < m := by rw [e12]; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hu : m ≤ e12 (j + 1) := by
      rw [e12]; exact le_min (by omega) (by omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
    · simpa [show e12 j + (m - (e12 j + 1)) + 1 = m by omega] using hmw
    · simpa [show e12 j + (m - (e12 j + 1)) + 1 = m by omega, small_mod ha] using hmc
  · intro m1 hm1 m2 hm2 he
    have h1 : e12 j + 1 ≤ m1 := by
      have := (mem_Ico.mp (mem_filter.mp hm1).1).1; rw [e12]; exact le_trans (Nat.succ_le_succ (min_le_right _ _)) (by omega)
    have h2 : e12 j + 1 ≤ m2 := by
      have := (mem_Ico.mp (mem_filter.mp hm2).1).1; rw [e12]; exact le_trans (Nat.succ_le_succ (min_le_right _ _)) (by omega)
    omega
  · intro d hd
    obtain ⟨hd1, hmc⟩ := mem_filter.mp hd
    obtain ⟨hdr, hmw⟩ := mem_filter.mp hd1
    have hdl : d < e12 (j + 1) - e12 j := mem_range.mp hdr
    let m := e12 j + d + 1
    have hmB : m ≤ HistTile.bound := by
      have hb : e12 (j + 1) ≤ HistTile.bound := by rw [e12]; exact min_le_left _ _
      have hm_e : m ≤ e12 (j + 1) := by dsimp [m]; omega
      exact hm_e.trans hb
    have hm_low : ideal (Even4AP.rate 12) j ≤ m := by
      by_cases hb : ideal (Even4AP.rate 12) j - 1 ≤ HistTile.bound
      · have : e12 j = ideal (Even4AP.rate 12) j - 1 := min_eq_right hb; omega
      · have : e12 j = HistTile.bound := min_eq_left (by omega); omega
    have hm_up : m < ideal (Even4AP.rate 12) (j + 1) := by
      have h1 : e12 (j + 1) ≤ ideal (Even4AP.rate 12) (j + 1) - 1 := min_le_right _ _; omega
    have hm1 : 1 < m := by omega
    refine ⟨m, mem_filter.mpr ⟨mem_Ico.mpr ⟨hm_low, hm_up⟩, hm1, hmB, hmw, ?_⟩, by omega⟩
    simpa [small_mod ha] using hmc

theorem past_cap12 {a j : ℕ} (ha : a < 12) (hj : Even4AP.capBin 12 < j) : hist12 a j = 0 := by
  have hpb : logBin (Even4AP.rate 12) HistTile.bound = Even4AP.capBin 12 := pin_constants12.2.1
  have hge : HistTile.bound < ideal (Even4AP.rate 12) j := by
    by_contra! hle
    have hb := (ideal_log (by decide : 0 < HistTile.bound)).1 hle
    omega
  have h1 := hist12_eq ha (lt_trans (by decide : 1 < HistTile.bound) hge)
  have he0 : e12 j = HistTile.bound := by rw [e12]; exact min_eq_left (by omega)
  have he1 : e12 (j + 1) = HistTile.bound := by rw [e12]; exact min_eq_left (Nat.le_sub_one_of_lt (hge.trans_le (ideal_mono _ (Nat.le_succ _))))
  rw [h1, he0, he1, Nat.sub_self]
  simp [countCell, active]

def splitExtract (len c packed4 : ℕ) : ℕ :=
  let B := 8 * len
  (packed4 >>> (c * B)) &&& ((1 <<< B) - 1)

theorem splitExtract_pack4 (B c x0 x1 x2 x3 : ℕ) (hc : c < 4)
    (h0 : x0 < 2 ^ B) (h1 : x1 < 2 ^ B) (h2 : x2 < 2 ^ B) (h3 : x3 < 2 ^ B) :
    (((x0 ||| (x1 <<< B) ||| (x2 <<< (2 * B)) ||| (x3 <<< (3 * B))) >>> (c * B)) &&& ((1 <<< B) - 1)) =
      if c = 0 then x0 else if c = 1 then x1 else if c = 2 then x2 else x3 := by
  have hbit (k : ℕ) : (x0 ||| (x1 <<< B) ||| (x2 <<< (2 * B)) ||| (x3 <<< (3 * B))).testBit k =
      if k < B then x0.testBit k else if k < 2 * B then x1.testBit (k - B)
      else if k < 3 * B then x2.testBit (k - 2 * B) else x3.testBit (k - 3 * B) := by
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases k0 : k < B
    · simp [k0, show ¬ B ≤ k by omega, show ¬ 2 * B ≤ k by omega, show ¬ 3 * B ≤ k by omega]
    · have z0 := Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B ≤ k)))
      by_cases k1 : k < 2 * B
      · simp [k0, k1, z0, show B ≤ k by omega, show ¬ 2 * B ≤ k by omega, show ¬ 3 * B ≤ k by omega]
      · have z1 := Nat.testBit_lt_two_pow (h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B ≤ k - B)))
        by_cases k2 : k < 3 * B
        · simp [k0, k1, k2, z0, z1, show 2 * B ≤ k by omega, show ¬ 3 * B ≤ k by omega]
        · have z2 := Nat.testBit_lt_two_pow (h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B ≤ k - 2 * B)))
          simp [k0, k1, k2, z0, z1, z2, show 3 * B ≤ k by omega]
  have finish {y : ℕ} (hy : y < 2 ^ B) (hmatch : ∀ k < B, (x0 ||| (x1 <<< B) ||| (x2 <<< (2 * B)) ||| (x3 <<< (3 * B))).testBit (c * B + k) = y.testBit k) :
      (((x0 ||| (x1 <<< B) ||| (x2 <<< (2 * B)) ||| (x3 <<< (3 * B))) >>> (c * B)) &&& ((1 <<< B) - 1)) = y := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < B
    · simpa [hk] using hmatch k hk
    · have zy := Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B ≤ k)))
      simp [hk, zy]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · simp only [ite_true]; apply finish h0; intro k hk; rw [hbit]; simp [hk]
  · simp only [Nat.one_ne_zero, ite_false, ite_true]; apply finish h1; intro k hk
    rw [hbit, Nat.one_mul]; simp [show ¬ B + k < B by omega, show B + k < 2 * B by omega]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
    apply finish h2; intro k hk; rw [hbit]
    simp [show ¬ 2 * B + k < B by omega, show ¬ 2 * B + k < 2 * B by omega, show 2 * B + k < 3 * B by omega]
  · simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false]
    apply finish h3; intro k hk; rw [hbit]
    simp [show ¬ 3 * B + k < B by omega, show ¬ 3 * B + k < 2 * B by omega, show ¬ 3 * B + k < 3 * B by omega]

private theorem bits12_bounds {w : ℕ} (hw : 96 ≤ w) :
    2 ^ (Nat.log2 w + 1) ≤ 2 * w ∧ Nat.log2 w + 1 ≤ w ∧ ∀ x < w, x < 2 ^ (Nat.log2 w + 1) := by
  have hw0 : w ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 w ≤ w := Nat.log2_self_le hw0
  have h3 : w < 2 ^ (Nat.log2 w + 1) := (Nat.log2_lt hw0).mp (Nat.lt_succ_self _)
  have hpow : Nat.log2 w + 1 ≤ 2 ^ Nat.log2 w := by
    have step : ∀ k, 6 ≤ k → k + 1 ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ']; omega
    by_cases hk : 6 ≤ Nat.log2 w
    · exact step _ hk
    · have hw_lt : w < 2 ^ 6 := (Nat.log2_lt hw0).mp (by omega)
      omega
  exact ⟨by rw [pow_succ']; omega, hpow.trans h1, fun x hx => hx.trans h3⟩

theorem splitProject4_eq {k9 t9 : ℕ}
    (a : Block (8 + k9) (fun i => HistTile.e 9 (startBinAt 9 t9 + i)))
    (mid : ℕ) (hmid : mid = packed 96 (2 ^ (8 + k9)) (fun i => e12 (2 * (startBinAt 9 t9 + i) + 1)))
    (b256 : ncycles 12 a.width ≤ 256) (w_cap : a.width ≤ 3049)
    (c : ℕ) (hc : c < 4) :
    splitExtract (2 ^ (8 + k9 + 1)) c (splitProject4 a mid) =
      packed 8 (2 ^ (8 + k9 + 1)) (fun i => hist12 (res12 c) (2 * startBinAt 9 t9 + i)) := by
  let g := 8 + k9
  let n9 := 2 ^ g
  let n20 := 2 ^ (g + 1)
  let w := a.width
  let f19 := fun i => HistTile.e 9 (startBinAt 9 t9 + i)
  let m := fun i => e12 (2 * (startBinAt 9 t9 + i) + 1)
  let lGap := fun i => m i - f19 i
  let rGap := fun i => f19 (i + 1) - m i
  have bw : 96 ≤ w := a.minWidth
  have wp : 0 < w := by omega
  have mono_m (i : ℕ) : f19 i ≤ m i ∧ m i ≤ f19 (i + 1) := by
    dsimp only [f19, m]; rw [e9_eq_e12, e9_eq_e12]
    exact ⟨e12_mono (by omega), e12_mono (by omega)⟩
  have lGap_le (i : ℕ) (hi : i < n9) : lGap i + 49 ≤ w := by
    have s := a.span i hi; change f19 (i + 1) - f19 i + 49 ≤ w at s; have mm := mono_m i; dsimp [lGap] at *; omega
  have rGap_le (i : ℕ) (hi : i < n9) : rGap i + 49 ≤ w := by
    have s := a.span i hi; change f19 (i + 1) - f19 i + 49 ≤ w at s; have mm := mono_m i; dsimp [rGap] at *; omega
  have lGap_fit : Fits w n9 lGap := fun i hi => (by have := lGap_le i hi; omega : lGap i < w).trans Nat.lt_two_pow_self
  have lGap_fit96 : Fits 96 n9 lGap := fun i hi => by
    dsimp only [n9, g] at hi; have hb := a.bound (i + 1) (by omega)
    change f19 (i + 1) ≤ 1000000000 at hb
    have hbt : (1000000000 : ℕ) < 2 ^ 96 := (by decide : (1000000000 : ℕ) < 2 ^ 96)
    dsimp [lGap]; have := mono_m i; omega
  have gap_eq (i : ℕ) (hi : i < n9) : f19 (i + 1) - f19 i = lGap i + rGap i := by
    have mm := mono_m i; dsimp [lGap, rGap]; omega
  have pay_fit : Fits w n9 (fun i => payload w (f19 i) 0 (f19 (i + 1) - f19 i)) :=
    fun i hi => payload_fit (Nat.zero_le _) (by have s := a.span i hi; change f19 (i + 1) - f19 i + 49 ≤ w at s; omega)
  have pay_split (i : ℕ) (hi : i < n9) :
      payload w (f19 i) 0 (f19 (i + 1) - f19 i) / 2 ^ (lGap i) = payload w (m i) 0 (rGap i) ∧
      payload w (f19 i) 0 (f19 (i + 1) - f19 i) = payload w (f19 i) 0 (lGap i) + payload w (m i) 0 (rGap i) * 2 ^ (lGap i) := by
    have fl : f19 i + lGap i = m i := Nat.add_sub_of_le (mono_m i).1
    have eqw : payload w (f19 i) 0 (f19 (i + 1) - f19 i) = payload w (f19 i) 0 (lGap i) ||| (payload w (m i) 0 (rGap i) <<< lGap i) := by
      rw [gap_eq i hi]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, payload_bit (Nat.zero_le _) (by have := a.span i hi; rw [← gap_eq i hi]; exact this),
        payload_bit (Nat.zero_le _) (lGap_le i hi), payload_bit (Nat.zero_le _) (rGap_le i hi)]
      by_cases hk : k < lGap i
      · have hl : k < lGap i + rGap i := by omega
        simp [hk, hl, show ¬ lGap i ≤ k by omega]
      · have hle : lGap i ≤ k := by omega
        have hk2 : k - lGap i < rGap i ↔ k < lGap i + rGap i := by omega
        have sadd : m i + (k - lGap i) + 1 = f19 i + k + 1 := by omega
        simp [hk, hle, hk2, sadd]
    have plt : payload w (f19 i) 0 (lGap i) < 2 ^ (lGap i) := payload_lt (Nat.zero_le _) (lGap_le i hi)
    have plus : payload w (f19 i) 0 (lGap i) ||| (payload w (m i) 0 (rGap i) <<< lGap i) =
        payload w (f19 i) 0 (lGap i) + payload w (m i) 0 (rGap i) * 2 ^ (lGap i) := by
      rw [show payload w (f19 i) 0 (lGap i) + payload w (m i) 0 (rGap i) * 2 ^ (lGap i) =
          2 ^ (lGap i) * payload w (m i) 0 (rGap i) + payload w (f19 i) 0 (lGap i) by ring]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add _ plt]
      by_cases hk : k < lGap i
      · simp [hk, show ¬ lGap i ≤ k by omega]
      · have tz := Nat.testBit_lt_two_pow (plt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : lGap i ≤ k)))
        simp [hk, tz, show lGap i ≤ k by omega]
    have hsum := eqw.trans plus
    exact ⟨by rw [hsum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt plt, Nat.zero_add], hsum⟩
  have bits_bd := bits12_bounds bw
  have lGap_bits : ∀ i < n9, lGap i < 2 ^ (Nat.log2 w + 1) := fun i hi =>
    bits_bd.2.2 _ (by have := lGap_le i hi; omega)
  have h_lgap_mod (i : ℕ) (hi : i < n9) : Nat.mod (lGap i) (2 ^ (Nat.log2 w + 1)) = lGap i :=
    Nat.mod_eq_of_lt (lGap_bits i hi)
  have h_lword : spread g 96 w (mid - a.edges) g = packed w n9 lGap := by
    rw [hmid, a.edges_eq, pack_sub _ _ _ _ fun i _ => (mono_m i).1, spread_eq (by decide : 0 < 96) bw g lGap lGap_fit96]
  have h_rightD : reachR w (ones w n9) (packed w n9 lGap) (Nat.log2 w + 1) a.data =
      packed w n9 (fun i => payload w (m i) 0 (rGap i)) := by
    rw [a.data_eq, reachR_eq wp lGap lGap_fit (Nat.log2 w + 1) bits_bd.1 bits_bd.2.1 _ pay_fit]
    exact pack_congr _ _ fun i hi => by rw [h_lgap_mod i hi, (pay_split i hi).1]
  have rpay_fit : Fits w n9 (fun i => payload w (m i) 0 (rGap i)) :=
    fun i hi => payload_fit (Nat.zero_le _) (by have := rGap_le i hi; omega)
  have h_leftD : a.data - reach w (ones w n9) (packed w n9 lGap) (Nat.log2 w + 1)
        (packed w n9 (fun i => payload w (m i) 0 (rGap i))) =
      packed w n9 (fun i => payload w (f19 i) 0 (lGap i)) := by
    have req : ∀ i < n9, payload w (m i) 0 (rGap i) * 2 ^ (Nat.mod (lGap i) (2 ^ (Nat.log2 w + 1))) < 2 ^ w := fun i hi => by
      rw [h_lgap_mod i hi]
      have hpf := pay_fit i hi; dsimp only at hpf; rw [(pay_split i hi).2] at hpf
      exact (Nat.le_add_left _ _).trans_lt hpf
    have hreach := reach_eq wp lGap lGap_fit (Nat.log2 w + 1) bits_bd.2.1 (fun i => payload w (m i) 0 (rGap i)) req
    rw [a.data_eq, hreach, pack_sub _ _ _ _ fun i hi => by rw [h_lgap_mod i hi, (pay_split i hi).2]; exact Nat.le_add_left _ _]
    exact pack_congr _ _ fun i hi => by rw [h_lgap_mod i hi, (pay_split i hi).2]; omega
  have fbL : ∀ i < n9, f19 i ≤ 1000000000 := fun i hi => a.bound i hi.le
  have fbR : ∀ i < n9, m i ≤ 1000000000 := fun i _ => min_le_left _ _
  have lg_cap : ∀ i < n9, lGap i ≤ 3000 := fun i hi => by have := lGap_le i hi; omega
  have rg_cap : ∀ i < n9, rGap i ≤ 3000 := fun i hi => by have := rGap_le i hi; omega
  have hL := projectHalf12_eq g f19 m w a.edges (packed w n9 (fun i => payload w (f19 i) 0 (lGap i)))
    bw b256 fbL (fun i _ => (mono_m i).1) lg_cap lGap_le a.edges_eq rfl
  have hR := projectHalf12_eq g m (fun i => f19 (i + 1)) w mid (packed w n9 (fun i => payload w (m i) 0 (rGap i)))
    bw b256 fbR (fun i _ => (mono_m i).2) rg_cap rGap_le hmid rfl
  have merge_class (r : ℕ) (hr : r < 12) :
      interleave8 g (packed 8 n9 (fun i => countCell 12 (f19 i) (lGap i) r))
        (packed 8 n9 (fun i => countCell 12 (m i) (rGap i) r)) =
      packed 8 n20 (fun j => hist12 r (2 * startBinAt 9 t9 + j)) := by
    have fL : Fits 8 n9 (fun i => countCell 12 (f19 i) (lGap i) r) := fun i hi =>
      (count_cap (by decide : 0 < 12) (lg_cap i hi) (f19 i) r).trans_lt (by decide)
    have fR : Fits 8 n9 (fun i => countCell 12 (m i) (rGap i) r) := fun i hi =>
      (count_cap (by decide : 0 < 12) (rg_cap i hi) (m i) r).trans_lt (by decide)
    rw [interleave8_eq g _ _ fL fR]
    apply pack_congr; intro j _
    have base12_le : Even4AP.baseBin 12 ≤ 2 * startBinAt 9 t9 + j := by
      unfold startBinAt; rw [show Mesh.baseBin 9 = 1971952 by decide, show Even4AP.baseBin 12 = 3943904 by decide]; omega
    rw [hist12_eq hr (e12_gt_one base12_le)]
    have hdm := Nat.div_add_mod j 2
    change 2 * (j / 2) + Nat.mod j 2 = j at hdm
    by_cases hev : Nat.mod j 2 = 0
    · have hj_ev : 2 * (j / 2) = j := by rw [hev, Nat.add_zero] at hdm; exact hdm
      have hidx1 : 2 * startBinAt 9 t9 + j = 2 * (startBinAt 9 t9 + j / 2) := by omega
      simp only [hev, ite_true, f19, m, lGap, e9_eq_e12, hidx1]
    · have hm2 : Nat.mod j 2 < 2 := Nat.mod_lt j (by decide)
      have h1 : Nat.mod j 2 = 1 := by omega
      have hj_od : 2 * (j / 2) + 1 = j := by rw [h1] at hdm; exact hdm
      have hidx1 : 2 * startBinAt 9 t9 + j = 2 * (startBinAt 9 t9 + j / 2) + 1 := by omega
      have hidx2 : 2 * (startBinAt 9 t9 + j / 2) + 1 + 1 = 2 * (startBinAt 9 t9 + (j / 2 + 1)) := by ring
      simp only [hev, ite_false, f19, m, rGap, hidx1, hidx2, e9_eq_e12]
  have mc0 : interleave8 g (projectHalf12 g w a.edges (packed w n9 (fun i => payload w (f19 i) 0 (lGap i)))).1
      (projectHalf12 g w mid (packed w n9 (fun i => payload w (m i) 0 (rGap i)))).1 =
      packed 8 n20 (fun i => hist12 1 (2 * startBinAt 9 t9 + i)) := by
    rw [hL.1, hR.1]; exact merge_class 1 (by decide)
  have mc1 : interleave8 g (projectHalf12 g w a.edges (packed w n9 (fun i => payload w (f19 i) 0 (lGap i)))).2.1
      (projectHalf12 g w mid (packed w n9 (fun i => payload w (m i) 0 (rGap i)))).2.1 =
      packed 8 n20 (fun i => hist12 5 (2 * startBinAt 9 t9 + i)) := by
    rw [hL.2.1, hR.2.1]; exact merge_class 5 (by decide)
  have mc2 : interleave8 g (projectHalf12 g w a.edges (packed w n9 (fun i => payload w (f19 i) 0 (lGap i)))).2.2.1
      (projectHalf12 g w mid (packed w n9 (fun i => payload w (m i) 0 (rGap i)))).2.2.1 =
      packed 8 n20 (fun i => hist12 7 (2 * startBinAt 9 t9 + i)) := by
    rw [hL.2.2.1, hR.2.2.1]; exact merge_class 7 (by decide)
  have mc3 : interleave8 g (projectHalf12 g w a.edges (packed w n9 (fun i => payload w (f19 i) 0 (lGap i)))).2.2.2
      (projectHalf12 g w mid (packed w n9 (fun i => payload w (m i) 0 (rGap i)))).2.2.2 =
      packed 8 n20 (fun i => hist12 11 (2 * startBinAt 9 t9 + i)) := by
    rw [hL.2.2.2, hR.2.2.2]; exact merge_class 11 (by decide)
  have ltB (f : ℕ → ℕ) (hf : Fits 8 n20 f) : packed 8 n20 f < 2 ^ (8 * n20) :=
    packed_lt 8 n20 f hf
  have hc_lt (r : ℕ) (hr : r < 12) : packed 8 n20 (fun i => hist12 r (2 * startBinAt 9 t9 + i)) < 2 ^ (8 * n20) := by
    apply ltB; intro j hj
    have hj2 : j / 2 < n9 := by dsimp [n9, n20, g] at hj ⊢; rw [pow_succ'] at hj; omega
    have base12_le : Even4AP.baseBin 12 ≤ 2 * startBinAt 9 t9 + j := by
      unfold startBinAt; rw [show Mesh.baseBin 9 = 1971952 by decide, show Even4AP.baseBin 12 = 3943904 by decide]; omega
    dsimp only; rw [hist12_eq hr (e12_gt_one base12_le)]
    have hdm := Nat.div_add_mod j 2
    change 2 * (j / 2) + Nat.mod j 2 = j at hdm
    by_cases hev : Nat.mod j 2 = 0
    · have hj_ev : 2 * (j / 2) = j := by rw [hev, Nat.add_zero] at hdm; exact hdm
      have hidx1 : 2 * startBinAt 9 t9 + j = 2 * (startBinAt 9 t9 + j / 2) := by omega
      rw [hidx1, ← e9_eq_e12]
      exact (count_cap (by decide : 0 < 12) (lg_cap (j / 2) hj2) _ r).trans_lt (by decide)
    · have hm2 : Nat.mod j 2 < 2 := Nat.mod_lt j (by decide)
      have h1 : Nat.mod j 2 = 1 := by omega
      have hj_od : 2 * (j / 2) + 1 = j := by rw [h1] at hdm; exact hdm
      have hidx1 : 2 * startBinAt 9 t9 + j = 2 * (startBinAt 9 t9 + j / 2) + 1 := by omega
      have hidx2 : 2 * (startBinAt 9 t9 + j / 2) + 1 + 1 = 2 * (startBinAt 9 t9 + (j / 2 + 1)) := by ring
      rw [hidx1, hidx2, ← e9_eq_e12]
      exact (count_cap (by decide : 0 < 12) (rg_cap (j / 2) hj2) _ r).trans_lt (by decide)
  unfold splitExtract splitProject4
  dsimp only
  rw [Nat.one_shiftLeft (8 + k9), Nat.one_shiftLeft (8 + k9 + 1),
    h_lword, h_rightD, h_leftD, mc0, mc1, mc2, mc3]
  rw [splitExtract_pack4 (8 * n20) c _ _ _ _ hc (hc_lt 1 (by decide)) (hc_lt 5 (by decide)) (hc_lt 7 (by decide)) (hc_lt 11 (by decide))]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> (simp [res12]; rfl)

-- Padding & word-resize helpers (8, 18, 24, 64 bits)
theorem pack_pad {w n N : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) :
    packed w n f = packed w N (fun i => if i < n then f i else 0) := by
  have hdec : N = n + (N - n) := (Nat.add_sub_cancel' hn).symm
  conv_rhs => rw [hdec]; dsimp only [packed]; rw [Packing.split (2 ^ w), ← pow_mul]
  have hz : word (2 ^ w) (N - n) (fun i => if n + i < n then f (n + i) else 0) = 0 := by
    unfold word; exact sum_eq_zero fun i _ => by simp [show ¬ n + i < n by omega]
  rw [hz, Nat.mul_zero, Nat.add_zero]
  exact pack_congr _ _ fun i hi => by simp [hi]

theorem spreadPad_eq {a b g n : ℕ} (ha : 0 < a) (hab : a ≤ b) (hn : n ≤ 2 ^ g)
    (f : ℕ → ℕ) (fit : Fits a n f) :
    spread g a b (packed a n f) g = packed b n f := by
  let fPad := fun i => if i < n then f i else 0
  have fitPad : Fits a (2 ^ g) fPad := fun i _ => by
    dsimp [fPad]; split_ifs with h; exact fit i h; exact Nat.two_pow_pos a
  rw [pack_pad hn f, spread_eq ha hab g fPad fitPad, ← pack_pad hn f]

theorem compactPad_eq {a b g n : ℕ} (hb : 0 < b) (hba : b ≤ a) (hn : n ≤ 2 ^ g)
    (f : ℕ → ℕ) (fit : Fits b n f) :
    compact g a b (packed a n f) = packed b n f := by
  let fPad := fun i => if i < n then f i else 0
  have fitPad : Fits b (2 ^ g) fPad := fun i _ => by
    dsimp [fPad]; split_ifs with h; exact fit i h; exact Nat.two_pow_pos b
  rw [pack_pad hn f, compact_eq g a b (hb.trans_le hba) hba fPad fitPad, ← pack_pad hn f]

-- Unsigned 64-bit truncated multiplication step
def mulStep64 (g wa wb n x y : ℕ) : ℕ :=
  let ax := trim 64 n (spread g wa 64 x g)
  let by_ := trim 64 n (spread g wb 64 y g)
  mulLow (32 * n) ax by_

theorem mulStep64_exact {g wa wb la lb n : ℕ} (hwa : 0 < wa) (hwa64 : wa ≤ 64)
    (hwb : 0 < wb) (hwb64 : wb ≤ 64) (hla : la ≤ 2 ^ g) (hlb : lb ≤ 2 ^ g)
    (P Q : ℕ[X]) (fitP : Fits wa la P.coeff) (fitQ : Fits wb lb Q.coeff)
    (degP : ∀ i, la ≤ i → P.coeff i = 0) (degQ : ∀ i, lb ≤ i → Q.coeff i = 0) :
    Exact 64 n (P * Q) (mulStep64 g wa wb n (packed wa la P.coeff) (packed wb lb Q.coeff)) := by
  have eval_packed (L : ℕ) (R : ℕ[X]) (degR : ∀ i, L ≤ i → R.coeff i = 0) :
      packed 64 L R.coeff = R.eval (2 ^ 64) := by
    by_cases h0 : R.natDegree + 1 ≤ L
    · have dec : L = (R.natDegree + 1) + (L - (R.natDegree + 1)) := by omega
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) (2 ^ 64)]
      change word (2 ^ 64) L R.coeff = word (2 ^ 64) (R.natDegree + 1) R.coeff
      rw [dec, Packing.split (2 ^ 64)]
      have hz : word (2 ^ 64) (L - (R.natDegree + 1)) (fun i => R.coeff (R.natDegree + 1 + i)) = 0 := by
        unfold word; exact sum_eq_zero fun i _ => by
          dsimp only; rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Nat.zero_mul]
      rw [hz, Nat.mul_zero, Nat.add_zero]
    · have dec : R.natDegree + 1 = L + (R.natDegree + 1 - L) := by omega
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _) (2 ^ 64)]
      change word (2 ^ 64) L R.coeff = word (2 ^ 64) (R.natDegree + 1) R.coeff
      rw [dec, Packing.split (2 ^ 64)]
      have hz : word (2 ^ 64) (R.natDegree + 1 - L) (fun i => R.coeff (L + i)) = 0 := by
        unfold word; exact sum_eq_zero fun i _ => by dsimp only; rw [degR _ (by omega), Nat.zero_mul]
      rw [hz, Nat.mul_zero, Nat.add_zero]
  have exP : Exact 64 n P (trim 64 n (spread g wa 64 (packed wa la P.coeff) g)) := by
    rw [spreadPad_eq hwa hwa64 hla P.coeff fitP, eval_packed la P degP, trim_eq]
    rfl
  have exQ : Exact 64 n Q (trim 64 n (spread g wb 64 (packed wb lb Q.coeff) g)) := by
    rw [spreadPad_eq hwb hwb64 hlb Q.coeff fitQ, eval_packed lb Q degQ, trim_eq]
    rfl
  unfold mulStep64 Exact at exP exQ ⊢
  rw [mulLow_eq, show 2 * (32 * n) = 64 * n by ring, pow_mul]
  simp only [show ∀ x y : ℕ, Nat.mod x y = HMod.hMod x y from fun _ _ => rfl] at exP exQ ⊢
  rw [exP, exQ, ← Nat.mul_mod, ← Polynomial.eval_mul]

-- 18-bit biased (bias = 131072) signed SWAR unpack & 2^48-biased range check
def unpackBias18 (n b : ℕ) : ℕ × ℕ :=
  let bias := 131072
  let onesN := ones 18 n
  let topBit := onesN * bias
  let hiMask := b &&& topBit
  let posMask := wideMask (hiMask >>> 17) 18
  let negMask := onesN * 262143 - posMask
  ((b &&& posMask) - hiMask, (topBit - hiMask) - (b &&& negMask))

theorem unpackBias18_eq (n : ℕ) (fp fn : ℕ → ℕ)
    (hp : ∀ i < n, fp i < 131072) (hn : ∀ i < n, fn i ≤ 131072)
    (disj : ∀ i < n, fp i = 0 ∨ fn i = 0) :
    unpackBias18 n (packed 18 n (fun i => fp i + 131072 - fn i)) =
      (packed 18 n fp, packed 18 n fn) := by
  let b := fun i => fp i + 131072 - fn i
  have bf : Fits 18 n b := fun i hi => by
    have := hp i hi; have := hn i hi
    have h18 : (131072 : ℕ) + 131072 = 2 ^ 18 := (by decide : (131072 : ℕ) + 131072 = 2 ^ 18)
    dsimp [b]; omega
  let d := fun i => if fn i = 0 then 1 else 0
  let bit := fun i => d i * 131072
  have hb_top (i : ℕ) (hi : i < n) : (b i &&& 131072) = bit i := by
    have hfp := hp i hi; have hfn := hn i hi
    dsimp only [bit, d]
    rcases disj i hi with h0 | h0
    · by_cases z : fn i = 0
      · have hb : b i = 131072 := by dsimp [b]; omega
        simp [z, hb]
      · have lt : b i < 131072 := by dsimp [b]; omega
        simp only [z, ite_false, Nat.zero_mul]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        have ht : (131072 : ℕ).testBit k = decide (17 = k) := by
          have : (131072 : ℕ) = 2 ^ 17 := by decide
          rw [this, Nat.testBit_two_pow]
        by_cases hk : k = 17
        · subst hk; have lt2 : b i < 2 ^ 17 := by omega
          simp [ht, Nat.testBit_lt_two_pow lt2]
        · simp [ht, Ne.symm hk]
    · have hb : b i = fp i + 131072 := by dsimp [b]; omega
      simp only [h0, ite_true, Nat.one_mul, hb]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      have ht : (131072 : ℕ).testBit k = decide (17 = k) := by
        have : (131072 : ℕ) = 2 ^ 17 := by decide
        rw [this, Nat.testBit_two_pow]
      by_cases hk : k = 17
      · subst hk; simp only [ht, decide_true, Bool.and_true]
        have hd : (fp i + 131072) / 2 ^ 17 = 1 := by omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hd]; rfl
      · simp [ht, Ne.symm hk]
  have o_eq := ones_eq 18 n (by decide : 0 < 18)
  have top_eq : ones 18 n * 131072 = packed 18 n (fun _ => 131072) := by
    rw [o_eq, pack_scale]
  have ones_full : ones 18 n * 262143 = packed 18 n (fun _ => 262143) := by
    rw [o_eq, pack_scale]
  have hi_fit : Fits 18 n (fun _ => 131072) := fun _ _ => (by decide : (131072 : ℕ) < 2 ^ 18)
  have hiMask_eq : packed 18 n b &&& (ones 18 n * 131072) = packed 18 n bit := by
    rw [top_eq, word_and (by decide) _ _ bf hi_fit]
    exact pack_congr _ _ hb_top
  have hi_shr : packed 18 n bit >>> 17 = packed 18 n d := by
    have hsc : packed 18 n bit = packed 18 n d * 2 ^ 17 := by rw [← pack_scale]; rfl
    rw [hsc, Nat.shiftRight_eq_div_pow, Nat.mul_div_left _ (by decide : 0 < 2 ^ 17)]
  let pm := fun i => d i * 262143
  let nm := fun i => 262143 - pm i
  have pm_eq : wideMask (packed 18 n d) 18 = packed 18 n pm := by
    rw [wideMask_eq, pack_scale]; apply pack_congr; intro i _; rfl
  have pm_fit : Fits 18 n pm := fun _ _ => by dsimp [pm, d]; split <;> decide
  have pm_le : ∀ i < n, pm i ≤ 262143 := fun i _ => by dsimp [pm, d]; split <;> omega
  have nm_eq : ones 18 n * 262143 - packed 18 n pm = packed 18 n nm := by
    rw [ones_full, pack_sub _ _ _ _ pm_le]
  have nm_fit : Fits 18 n nm := fun _ _ => by dsimp [nm, pm, d]; split <;> decide
  have bit_le1 : ∀ i < n, bit i ≤ b i &&& pm i := fun i hi => by
    have := hp i hi; have := hn i hi
    rcases disj i hi with h0 | h0 <;> [by_cases z : fn i = 0; skip]
    · simp [bit, d, pm, b, h0, z]
    · simp [bit, d, pm, z]
    · have hz : b i &&& 262143 = b i := by
        rw [show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (bf i hi)]
      dsimp [bit, d, pm]; rw [if_pos h0, Nat.one_mul, hz]; dsimp [b]; omega
  have bit_le2 : ∀ i < n, bit i ≤ 131072 := fun _ _ => by dsimp [bit, d]; split <;> omega
  have neg_le : ∀ i < n, b i &&& nm i ≤ 131072 - bit i := fun i hi => by
    have := hp i hi; have := hn i hi
    rcases disj i hi with h0 | h0
    · by_cases z : fn i = 0
      · simp [nm, pm, bit, d, z]
      · have hz : b i &&& 262143 = b i := by
          rw [show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (bf i hi)]
        dsimp [nm, pm, bit, d]; rw [if_neg z, Nat.zero_mul, Nat.sub_zero, hz]; dsimp [b]; omega
    · simp [nm, pm, bit, d, h0]
  unfold unpackBias18
  dsimp only
  rw [hiMask_eq, hi_shr, pm_eq, nm_eq, top_eq,
    word_and (by decide) _ _ bf pm_fit, pack_sub _ _ _ _ bit_le1,
    pack_sub _ _ _ _ bit_le2, word_and (by decide) _ _ bf nm_fit, pack_sub _ _ _ _ neg_le]
  refine Prod.ext (pack_congr _ _ fun i hi => ?_) (pack_congr _ _ fun i hi => ?_)
  · have := hp i hi; have := hn i hi
    rcases disj i hi with h0 | h0 <;> [by_cases z : fn i = 0; skip]
    · simp [b, pm, bit, d, h0, z]
    · simp [b, pm, bit, d, h0, z]
    · have hz : b i &&& 262143 = b i := by rw [show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (bf i hi)]
      dsimp [pm, bit, d]; rw [if_pos h0, Nat.one_mul, hz]; dsimp [b]; omega
  · have := hp i hi; have := hn i hi
    rcases disj i hi with h0 | h0 <;> [by_cases z : fn i = 0; skip]
    · simp [b, nm, pm, bit, d, h0, z]
    · have hz : b i &&& 262143 = b i := by rw [show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (bf i hi)]
      dsimp [nm, pm, bit, d]; rw [if_neg z, Nat.zero_mul, Nat.sub_zero, hz]; dsimp [b]; omega
    · simp [b, nm, pm, bit, d, h0]

def biasShift64 (n p64 n64 : ℕ) : ℕ :=
  (p64 + ones 64 n * ((1 <<< 48) + 131072)) - n64

def biasOk18 (n z64 : ℕ) : Bool :=
  let keepHi := ones 64 n * ((1 <<< 64) - (1 <<< 18))
  (z64 &&& keepHi) == (ones 64 n * (1 <<< 48))

def biasExtract64 (n z64 : ℕ) : ℕ :=
  z64 &&& (ones 64 n * 262143)

theorem biasExtract64_eq {n : ℕ} (fp fn : ℕ → ℕ)
    (hp : ∀ i < n, fp i < 2 ^ 48) (hn : ∀ i < n, fn i < 2 ^ 48)
    (ok : biasOk18 n (biasShift64 n (packed 64 n fp) (packed 64 n fn)) = true) :
    (∀ i < n, fn i ≤ fp i + 131072 ∧ fp i + 131072 - fn i < 2 ^ 18) ∧
    biasExtract64 n (biasShift64 n (packed 64 n fp) (packed 64 n fn)) =
      packed 64 n (fun i => fp i + 131072 - fn i) := by
  let shift := 2 ^ 48 + 131072
  let z := fun i => fp i + shift - fn i
  have zf : Fits 64 n z := fun i hi => by have := hp i hi; have := hn i hi; dsimp [z, shift]; omega
  have o_eq := ones_eq 64 n (by decide : 0 < 64)
  have sh_eq : ones 64 n * ((1 <<< 48) + 131072) = packed 64 n (fun _ => shift) := by
    rw [o_eq, pack_scale]; apply pack_congr; intro _ _; change 1 * ((1 <<< 48) + 131072) = shift; decide
  have z_sub : ∀ i < n, fn i ≤ fp i + shift := fun i hi => by have := hn i hi; dsimp [shift]; omega
  have hz_eq : biasShift64 n (packed 64 n fp) (packed 64 n fn) = packed 64 n z := by
    unfold biasShift64; rw [sh_eq, pack_add, pack_sub _ _ _ _ z_sub]
  rw [hz_eq] at ok ⊢
  have h_hi : ∀ i < n, (z i &&& ((1 <<< 64) - (1 <<< 18))) = 2 ^ 48 := by
    have hiF : Fits 64 n (fun _ => ((1 <<< 64) - (1 <<< 18))) := fun _ _ => (by decide : ((1 <<< 64) - (1 <<< 18)) < 2 ^ 64)
    have h0 := beq_iff_eq.mp ok
    change (packed 64 n z &&& (ones 64 n * ((1 <<< 64) - (1 <<< 18)))) = ones 64 n * (1 <<< 48) at h0
    rw [o_eq, pack_scale, pack_scale] at h0
    simp only [one_mul] at h0
    rw [word_and (by decide) _ _ zf hiF] at h0
    intro i hi
    have e := congrArg (lane 64 i) h0
    rw [lane_word _ _ _ (fun j hj => Nat.and_le_left.trans_lt (zf j hj)) hi,
      lane_word _ _ (fun _ => 1 <<< 48) (fun _ _ => (by decide : (1 <<< 48) < 2 ^ 64)) hi] at e
    exact e
  have bound (i : ℕ) (hi : i < n) : fn i ≤ fp i + 131072 ∧ fp i + 131072 - fn i < 2 ^ 18 := by
    have hk := h_hi i hi
    have zlt : z i < 2 ^ 64 := zf i hi
    have hi_mask (x : ℕ) (hx : x < 2 ^ 64) : (x &&& ((1 <<< 64) - (1 <<< 18))) = (x / 2 ^ 18) * 2 ^ 18 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, show (1 <<< 64) - (1 <<< 18) = (2 ^ 46 - 1) * 2 ^ 18 by decide]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
      by_cases hk18 : k < 18
      · simp [show ¬ 18 ≤ k by omega]
      · by_cases hk64 : k < 64
        · simp [show 18 ≤ k by omega, show k - 18 < 46 by omega]
        · have zx := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ k)))
          simp [show 18 ≤ k by omega, show ¬ k - 18 < 46 by omega, zx]
    rw [hi_mask (z i) zlt] at hk
    have hq : z i / 2 ^ 18 = 2 ^ 30 := by omega
    have hlt2 : 2 ^ 48 ≤ z i ∧ z i < 2 ^ 48 + 2 ^ 18 := by omega
    dsimp [z, shift] at hlt2; omega
  refine ⟨bound, ?_⟩
  unfold biasExtract64
  have fmask : Fits 64 n (fun _ => 262143) := fun _ _ => (by decide : (262143 : ℕ) < 2 ^ 64)
  rw [o_eq, pack_scale, word_and (by decide) _ _ zf fmask]
  apply pack_congr; intro i hi
  obtain ⟨h1, h2⟩ := bound i hi
  have hz : z i = 2 ^ 48 + (fp i + 131072 - fn i) := by dsimp [z, shift]; omega
  rw [hz, show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 48 : ℕ) = 2 ^ 18 * 2 ^ 30 by decide, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]

-- Q12 NodeMoments wrappers reusing PrimePowerAP.NodeMoments verbatim
def fullLowMoment12 (splitPt len o x : ℕ) : ℕ :=
  lowMoment 24 splitPt o x + lowMoment 24 (len - splitPt) (o + splitPt) (x >>> (24 * splitPt))

theorem fullLowMoment12_eq {splitPt len o : ℕ} (sp : splitPt ≤ len)
    (capL : splitPt ≤ 2 ^ 24) (capR : len - splitPt ≤ 2 ^ 24)
    (f : ℕ → ℕ) (fit : Fits 24 len f) :
    fullLowMoment12 splitPt len o (packed 24 len f) = moment o f len := by
  have hdec : len = splitPt + (len - splitPt) := (Nat.add_sub_cancel' sp).symm
  let fR := fun i => f (splitPt + i)
  have fitL : Fits 24 splitPt f := fun i hi => fit i (hi.trans_le sp)
  have fitR : Fits 24 (len - splitPt) fR := fun i hi => fit (splitPt + i) (by omega)
  have hsp : packed 24 len f = packed 24 splitPt f + packed 24 (len - splitPt) fR * 2 ^ (24 * splitPt) := by
    have hs := Packing.split (2 ^ 24) splitPt (len - splitPt) f
    rw [← hdec, ← pow_mul, Nat.mul_comm (2 ^ (24 * splitPt))] at hs
    exact hs
  have plt : packed 24 splitPt f < 2 ^ (24 * splitPt) := packed_lt 24 splitPt f fitL
  have hshr : packed 24 len f >>> (24 * splitPt) = packed 24 (len - splitPt) fR := by
    rw [hsp, Nat.shiftRight_eq_div_pow, Nat.mul_comm (packed 24 (len - splitPt) fR),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt plt, Nat.zero_add]
  have htrim : lowMoment 24 splitPt o (packed 24 len f) = lowMoment 24 splitPt o (packed 24 splitPt f) := by
    have h0 : trim 24 splitPt (packed 24 len f) = packed 24 splitPt f := by
      rw [hsp, trim_eq, ← pow_mul]
      simp only [show ∀ x y : ℕ, Nat.mod x y = HMod.hMod x y from fun _ _ => rfl]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt plt]
    have h1 : trim 24 splitPt (packed 24 splitPt f) = packed 24 splitPt f := by
      rw [trim_eq, ← pow_mul]
      simp only [show ∀ x y : ℕ, Nat.mod x y = HMod.hMod x y from fun _ _ => rfl]
      exact Nat.mod_eq_of_lt plt
    simp only [lowMoment, h0, h1]
  rw [fullLowMoment12, htrim, hshr, lowMoment_eq (by decide) (by decide) le_rfl capL o f fitL,
    lowMoment_eq (by decide) (by decide) le_rfl capR (o + splitPt) fR fitR]
  unfold moment
  conv_rhs => rw [hdec, sum_range_add]
  congr 1
  apply sum_congr rfl; intro i _; dsimp [fR]; ring

def splitSampleWord12 (n splitPt s o x : ℕ) : ℕ :=
  let left := lowMoment 24 splitPt o x
  let right := sampleWord 24 20 n (s - splitPt) (o + splitPt) (x >>> (24 * splitPt))
  ones 96 (n + 1) * left + right

theorem splitSampleWord12_eq {n splitPt len s o : ℕ}
    (sp : splitPt ≤ s) (lim : s + 4 * n ≤ len)
    (capL : splitPt ≤ 2 ^ 24) (capR : len - splitPt ≤ 2 ^ 24)
    (_o25 : o ≤ 2 ^ 25) (ol : o + splitPt ≤ 2 ^ 25) (sz : n ≤ 2 ^ 20)
    (f : ℕ → ℕ) (fit : Fits 24 len f) :
    splitSampleWord12 n splitPt s o (packed 24 len f) =
      packed 96 (n + 1) (fun i => moment o f (s + 4 * i)) := by
  have hdec : len = splitPt + (len - splitPt) := (Nat.add_sub_cancel' (sp.trans (by omega))).symm
  let fR := fun i => f (splitPt + i)
  have fitL : Fits 24 splitPt f := fun i hi => fit i (by omega)
  have fitR : Fits 24 (len - splitPt) fR := fun i hi => fit (splitPt + i) (by omega)
  have hsp : packed 24 len f = packed 24 splitPt f + packed 24 (len - splitPt) fR * 2 ^ (24 * splitPt) := by
    have hs := Packing.split (2 ^ 24) splitPt (len - splitPt) f
    rw [← hdec, ← pow_mul, Nat.mul_comm (2 ^ (24 * splitPt))] at hs
    exact hs
  have plt : packed 24 splitPt f < 2 ^ (24 * splitPt) := packed_lt 24 splitPt f fitL
  have hshr : packed 24 len f >>> (24 * splitPt) = packed 24 (len - splitPt) fR := by
    rw [hsp, Nat.shiftRight_eq_div_pow, Nat.mul_comm (packed 24 (len - splitPt) fR),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt plt, Nat.zero_add]
  have htrim : lowMoment 24 splitPt o (packed 24 len f) = lowMoment 24 splitPt o (packed 24 splitPt f) := by
    have h0 : trim 24 splitPt (packed 24 len f) = packed 24 splitPt f := by
      rw [hsp, trim_eq, ← pow_mul]
      simp only [show ∀ x y : ℕ, Nat.mod x y = HMod.hMod x y from fun _ _ => rfl]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt plt]
    have h1 : trim 24 splitPt (packed 24 splitPt f) = packed 24 splitPt f := by
      rw [trim_eq, ← pow_mul]
      simp only [show ∀ x y : ℕ, Nat.mod x y = HMod.hMod x y from fun _ _ => rfl]
      exact Nat.mod_eq_of_lt plt
    simp only [lowMoment, h0, h1]
  have hl := (htrim.trans (lowMoment_eq (by decide) (by decide) le_rfl capL o f fitL))
  have hr := samples_eq (w := 24) (d := 20) (n := n) (len := len - splitPt) (s := s - splitPt) (o := o + splitPt)
    (by decide) (by decide) ol (by omega) capR sz fR fitR
  unfold splitSampleWord12
  dsimp only
  rw [hl, hshr, hr, show 4 * 24 = 96 by decide, ones_eq 96 (n + 1) (by decide : 0 < 96), pack_scale]
  simp only [one_mul]
  rw [pack_add]
  apply pack_congr; intro i _
  have sadd : s + 4 * i = splitPt + (s - splitPt + 4 * i) := by omega
  unfold moment
  conv_rhs => rw [sadd, sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => by dsimp [fR]; ring)

theorem div4_packed (N : ℕ) (f : ℕ → ℕ) (h4 : ∀ i < N, 4 ∣ f i) :
    packed 96 N f >>> 2 = packed 96 N (fun i => f i / 4) := by
  have hsc : packed 96 N f = 4 * packed 96 N (fun i => f i / 4) := by
    rw [Nat.mul_comm, pack_scale]; apply pack_congr; intro i hi
    exact (Nat.div_mul_cancel (h4 i hi)).symm
  rw [hsc, Nat.shiftRight_eq_div_pow, show 2 ^ 2 = 4 by decide, Nat.mul_div_right _ (by decide)]

theorem constSum12 (o M : ℕ) : ∑ i ∈ range M, (o + i) = o * M + M * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    rcases m with _ | k
    · simp
    · have hk : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      have hs2 : k + 1 - 1 = k := by omega
      rw [hs2, show (k + 1 + 1 - 1 : ℕ) = k + 1 by omega, show k + 1 + 1 = k + 2 by ring, hk, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      ring

end Even4AP.Q12Mesh
