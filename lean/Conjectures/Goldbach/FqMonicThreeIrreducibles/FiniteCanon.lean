import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteCore
import Mathlib.FieldTheory.Finite.Extension



open Polynomial
namespace FqMonicThreeOrbit
variable {K:Type*} [Field K]

def splitInto (d:ℕ) (p:K[X]) : Prop := ∃ h k:Seed K d,p=h.val+k.val

noncomputable def Seed.applyAffine {d:ℕ} (z:Seed K d) (a b:K) (ha:a≠0) : Seed K d :=
  ⟨affine d a b z.val,monic_affine d ha b z.monic z.deg,
    (natDegree_affine d ha b _).trans z.deg,(irreducible_affine_iff d ha b _).mpr z.irr⟩

theorem splitAffine {d:ℕ} {p:K[X]} (z:splitInto d p) (a b:K) (ha:a≠0) :
    splitInto d (affine d a b p) := by
  obtain ⟨h,k,rfl⟩ := z
  exact ⟨h.applyAffine a b ha,k.applyAffine a b ha,affine_add ..⟩

theorem affine_reverse (d:ℕ) {a:K} (ha:a≠0) (b:K) (p:K[X]) :
    affine d a⁻¹ (-(a⁻¹*b)) (affine d a b p)=p := by
  have hu : C a*C a⁻¹=(1:K[X]) := by rw [←map_mul,mul_inv_cancel₀ ha,map_one]
  have hs : (C a*X+C b).comp (C a⁻¹*X+C (-(a⁻¹*b)))=X := by
    simp only [add_comp,mul_comp,C_comp,X_comp,map_mul,map_neg]
    calc C a*(C a⁻¹*X+ -(C a⁻¹*C b))+C b
           = (C a*C a⁻¹)*X-(C a*C a⁻¹)*C b+C b := by ring
         _ = X := by rw [hu];ring
  have hscalar : ((a⁻¹^d)⁻¹) * (a^d)⁻¹=1 := by
    simp only [inv_pow,inv_inv,mul_inv_cancel₀ (pow_ne_zero d ha)]
  simp only [affine,mul_comp,C_comp,comp_assoc,hs,comp_X]
  rw [←mul_assoc,←map_mul,hscalar,map_one,one_mul]

theorem unsplitAffine {d:ℕ} {a:K} (ha:a≠0) (b:K) (p:K[X])
    (h:splitInto d (affine d a b p)) : splitInto d p := by
  simpa only [affine_reverse d ha b p] using splitAffine h a⁻¹ (-(a⁻¹*b)) (inv_ne_zero ha)

theorem coefScale (d:ℕ) (a:K) (p:K[X]) (j:ℕ) :
    (affine d a 0 p).coeff j=(a^d)⁻¹*(p.coeff j * a^j) := by simp [affine,coeff_C_mul]

end FqMonicThreeOrbit

namespace FqCertV3.SixLowNorm
open FqMonicThreeOrbit
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def nc (a b d e : K) : Prop :=
  b=1 ∨ (b=0 ∧ d=1) ∨ (b=0 ∧ d=0 ∧ (a=1 ∨ a=2 ∨ (a=0 ∧ (e=0 ∨ e=1 ∨ e=2))))
def sc (a:K) (j:ℕ) (x:K) : K := a^2*(x*a^j)

private theorem scale_exists : ∀ a b d e:K, ∃ t:K, t≠0 ∧
    nc (sc t 4 a) (sc t 3 b) (sc t 1 d) (sc t 0 e) := by
  unfold nc sc;decide
private theorem shift_exists : ∀ a:K,∃b:K, a+12*b=0 := by decide

theorem shift5 (p:K[X]) (hd:p.natDegree=6) (hc:p.coeff 6=2) (b:K) :
    (affine 6 1 b p).coeff 5 = p.coeff 5 +12*b := by
  rw [affine_coeff 6 one_ne_zero,hd]
  norm_num [Finset.sum_range_succ,Nat.choose,hc]; ring

theorem shift6 (p:K[X]) (hd:p.natDegree=6) (hc:p.coeff 6=2) (b:K) :
    (affine 6 1 b p).coeff 6=2 := by
  rw [affine_coeff 6 one_ne_zero,hd]
  norm_num [Finset.sum_range_succ,Nat.choose,hc]

 
theorem from_normal
    (canonical : ∀ p:K[X],p.natDegree=6 → p.coeff 6=2 → p.coeff 5=0 →
      nc (p.coeff 4) (p.coeff 3) (p.coeff 1) (p.coeff 0) → splitInto 6 p)
    (p:K[X]) (hd:p.natDegree=6) (hc:p.coeff 6=2) : splitInto 6 p := by
  obtain ⟨b,hb⟩ := shift_exists (p.coeff 5)
  let r := affine 6 1 b p
  have rd : r.natDegree=6 := (natDegree_affine 6 one_ne_zero b p).trans hd
  have r6 : r.coeff 6=2 := shift6 p hd hc b
  have r5 : r.coeff 5=0 := (shift5 p hd hc b).trans hb
  obtain ⟨a,ha,hc'⟩ := scale_exists (r.coeff 4) (r.coeff 3) (r.coeff 1) (r.coeff 0)
  apply unsplitAffine one_ne_zero b p
  change splitInto 6 r
  apply unsplitAffine ha 0 r
  apply canonical
  · exact (natDegree_affine 6 ha 0 r).trans rd
  · rw [coefScale,r6];field_simp
  · rw [coefScale,r5,zero_mul,mul_zero]
  · have hpow : ∀ y:K, y≠0 → y^4=1 := by decide
    have h4 : a^4=1 := hpow a ha
    have hInv : (a^6)⁻¹=a^2 := by
      apply inv_eq_of_mul_eq_one_right
      calc a^6*a^2 = (a^4)^2 := by ring
           _ = 1 := by rw [h4,one_pow]
    simpa only [coefScale,sc,hInv] using hc'

end FqCertV3.SixLowNorm



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Canon6
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0x15c2644b88d10c2143f87e0ce1983185b0ac1502704d0901101f8390600b81602a04e0941081f02c04806807,
0x58eb1161aba568abd55aa0534a5548a8d50ca093ba73490908fa90b1f039c700db19e338660cb18c2f05a8b1,
0x720e2dc2b7e6f6dd9ba36e6dada1b3b5f6a0d399fb38642c7d8f31a61cc25822f65eabbd742e35b0b4d692cc,
0xa854ce8bd16a2743283d049fd3ce774e59312524047c7c8f85edbda7b0f35e43bf76eed5d73ab754ea1ca392,
0xc1180afddf4be57bef45e4bbd756e65c6b7b6eedbdb3b596a6d35a3b1d60ebe579aef5c2b6567ac7576a7548,
0x39cf0ede1bb74b653c9391f1ee39c718cb12e1ec3786b0a60f]
def code : ℕ→ℕ := fixedWidth 11 codeA
private def leftIxA : Array ℕ := #[
0x30470070052061c2044050065081081440104342058060,
0x20890860410810c40000001cc1813ca0c3004285005344,
0xcd0c50801431080c21c70860460811050013402862c01c3,
0x4120a1010000c304020230a05004824d00d007081007101,
0x462470c500408510714110b0c51800881c0081182081000,
0x420833890006041da0801ce04024b142300486042205244,
0xc90800831c10404dd1400c41c200320a0428446110000c4,
0x402132401806070401047831042411462020c0104045140,
0x2400862070c100408204040104d0c404000e0c708208a281,
0x3c014c0080c52440982c32811021c55c00461441c50040d0,
0x4820461d204000409109428c3810cb3c30803821c11c4050,
0x10822831400400c23400480431962110490c328b002204,
0x450012010071000400c51c40802831411821820400800c5,
0x2812862050400070413c60050000c408c1450c10c2086080,
0x861400c10c40860801c10970c21800900450c125c003200,
0x1401996000433090480c41d200431b141049085000001189,
0x10d14558068c34f245041007605006b051c40ca080183281,
0x47010024d21c00452040800064411c54844400801c7181,
0x851811c11422001400404c51c40093815d91c20400d604b,
0x2c628d0050c40c90860860c19810844c0a401410c70c5080,
0x801872412003c20222cc05700320d001006086085481081,
0x1020c00090480401c10024040880041c109218a1400c810d,
0x1011072401002c328610218320304210324500100748108f,
0x24104200504100644500100408a0803410c10c908008a140,
0x18c0872031010c50081070030111450c610f0850c4081006,
0x410200214a05004029a00b]
def leftIx : ℕ→ℕ := fixedWidth 6 leftIxA
private def rightIxA : Array ℕ := #[
0x1013150f110e150f080a0b0e0f0a0e170a2f090b0809110b17161502032d022e,
0x1c1b1a2a182a1b1a19181c2a1b1a19182b252b1c262a1b1a1610131117150e15,
0x221c211f22231c1d1c1b1e1d1b1a1e1a1d181f1e1b181d1f2b1e1a1c1b1f1c19,
0x25242322202925242726282922211c1d222b211d1e1a2218211e2320201f1d23,
0x2a2624272b262a262b272429252b25262a29282b262122282726212524272726,
0x3438373645323438713332723331434230304544433241333c45322a26282728,
0x403c423e403f3c42414132733c423b35343c393a37363c3b703873433c353731,
0x4747554f5648564631564949565543483e3d42433d414045444342414542413d,
0x484c4b4746484e4b4b474e4d4a4a514e4d564b494c4e4d514654484746565548,
0x4b52504e534b4f4c4b4c4f3b4e504e4f4b504a4b514f504e4a4d4c4e504e4a52,
0x4b565552534a56565552544a51474f4c4b5152504e5352514e534f52504f5348,
0x5a5958576e5b6b5957575a5c6a585b6c5c596e49514e54515655525354555251,
0x655b6160595f5f595a605e5e61595759615d5a6057615b605c5f5a5b595c586c,
0x626a64656266696a65606463585e62606463655e66595e5d6266646562616466,
0x6f67686b6e6f6c676e6a6c6f696e6d6f67686469675b68636a67665268696567,
0x747776afaf7b7a767e8274827580827c74827fae82766c686b696e6d6c6b6867,
0x7c7b7d7c807fb17b7a767b787d7c7c7bb0777d7aad7b7a7b7a767b787479757b,
0x8494768783868c8e9687867e7f7e8281807f78827f7f7b7f77827f7e7d7c7d7f,
0x898584888389848b868883898b8b92878687869590858b7695838485868a8396,
0x888a88858c8a8d8a8e888d888e898c8d808e8c89968d818e8b8a88858986888a,
0x9694929391969192889093798d8a909691928d89908f8f8d938e928d87939192,
0xaa9c9a9897ac9cac9b9bac9a9c998b92959096919095948a8f92909596928f8e,
0x9a9d9998979e989d9a9f9a9b979f9c9e999d9f9e9c97abac9a9999aba39897a7,
0xa3a8a7a1a49fa3a2a29dac9ea3a0a19da59fa4a09ca5a3a4a19ea3a59d979a9f,
0xa9a0aca9a8aaa9acaba9a7a1a4a2a8a9a69aa3a2a7a0a19fa9a0a6a0a8a9a9a4,
0xa8a7abacaaa6a9ab9faaaaa795aba7]
def rightIx : ℕ→ℕ := fixedWidth 8 rightIxA
private def selA : Array ℕ := #[
0x2620460075810401fe039806680c30154024403c005f00e6023005280be00b401b804380a00172015405a009b010401a40280023007800dc00f0005,
0x42e08c012481e5048808ac10901f903c006cc0e601c7035c06540c5817202b20500093813b02a805b40c30122026c053c0b40181023a05f00b1814a,
0x56e0b2c17202fd062c0ac816302df05f00c44156830c05e60b6816082a804f60a50147827604ba094c11d0221041007bc101821c046a09380f501fe,
0x83e10181f683e307940ec41cc037f07260eb01e283de06f40e381d383c007b20dd41ea03bb07440e241b8034306b80d5c19f032506360c0817482d0,
0xe7e1c9838686f40db61b0835486900cee1978322862c0c2617e82f085c80b5e16582be85640a9614c828c850009ce133825a849c090611a82288438,
0x14be29185168a1413f627884e489b0132e25f84b2894c1266246848088e8119e22d844e888410d6214841c8820100e1fb83ea87bc0f461e283b88758,
0x1afe35986a68d341a3634086748cd0196e32786428c6c18a630e86108c0817de2f585de8ba417162dc85ac8b40164e2c3857a8adc15862aa85488a78,
0x9e21040214844208b60fdc8048ff01fae3ef87d28f8c1ee63d687a08f281e1e3bd876e8ec41d563a4873c8e601c8e38b870a8dfc1bc637286d88d98,
0x114e230042e077b0f281eb43e307620d021a6835986cc0cd0161c2d005b90ba415b824684a6097e136023a06040c3a18d832785eb0a14148c29e0555,
0x12de26204d089ba12ac2b9857f8b1816622b344f60a05143c28dc4e988f21216249049e88d90ff0204441508430fbe1bf838b87300e921b9443a888e,
0x1c3e36ec66d0cf31a1834946608be017f230486158bc71aae35c06c48da21a7c317463b0c8f195031105b18b7c172a2eb85a50a6915042a6c55a0a50,
0xb3616d02e685690816109021e845607e43d2c7b20f7d1f2c3cc87288e6a1d063a7071c0fc81fc23fe88098faf1d9c3b9c7800f191d6a37506f68e06,
0x10ae1be4389072b0e881b803f9880c104a20f83ed067c0d2a1ab836386630a0a147829b855009d817fc30c06310c94179824404a10974134c2378582,
0x143228c84e70ae115f42c4c5960ac812d4260c4ce09b512a2299053e8a96155e292c4768906123e24e046a07760f1e1ea03e0875d10e0222445108bb,
0x1b9e37a07008e1a1b6c31606388c8a194630fc6a90d6b1b08367469c8bdb17e830346130bc219aa33b86838d2019782d785bb8b9017522d144f38a00,
0xb1815cc32a063b0c4418242f80460088e10b820a83fc1d923b8877d8f141d603f0c7ee0ff5201c3ea87260e651cfc3a5c7198f461ebe3de07c88f2d,
0xf641e643c00767109020bc40b07fd0fc82314456089310f4218436886b80d3e1a1833684dd098812ac24904790ab41504294050f09ec175c2df05a5,
0x169e26fc4d3098d12e8256c51e0a23141427c44ec0ab915402a1c5370a55166c2c745820aeb15a42508494891011ee23783a707350e381c0c37507cb,
0x1fcc3f347da0e241c1637c86ec8dc01860305c5ff0be5179832b464a0c7b18c431246950d1119f0337c6630da71b1c35d46ae0d4317662e685c08b68,
0x2300459c8a711352238440c87510d12170427c843106d20a840ec8110ea11d1039bc72b0e3d1e3c3c147760ed31d743e6c7c10f691ea03cdc80c0fff,
0x247c489498312ed25a84aec95112f725bc4b14956129324f44984924122f242c47f48f211cb2364466488910f921c0431c857118f22ec45748a2112b,
0x29a452e4a50148728004f9c9e713b5273851f4a32144b28645064a3714552878508ca0513f127b04efc9d3138d26e84d6c9a1132926204a249381257,
0x2df05b7cb6316ad2d2859ecb3116492c60585caff15772abc5514a9615132be8576cae115a92b205794ae615b32b345604ab4154f2a6c5474a8214eb,
0x323c6414c7618d331746284c44186f30ac60f4c12180b2fe45f64be017a72f1c5dd4b7716d52d785a8cb45176b2ea45ce4b9017072eb85d0cb951711,
0x387c7094e061bf337b46f04dd41b8f36ec6d74da21b2b36246be4d701ac7355c6a54d3e1a63349468c4d0c19ff33cc6734cda199b330465a4ca81937,
0x3ebc7d14f961f133df47b84f641eaf3d2c79f4f321e4b3c647864f001de73b9c76d4ece1d833ad47544e9c1d1f3a0c73b4e6a1cbb39447224e381c57,
0x44fc89951262233443488050f421cf436c86750c2216b42a484e5090210741dc835505e20a3411481c502c203f404c8034ffa1fdb3f847ea4fc81f77,
0x4b3c96152b625534a74948528424ef49ac92f5252248b48e491652202427481c8fd51ee23c347548e451bc235f468c8cb518a22fb45c48b251582297,
0x517ca295446287350b4a105414280f4fec9f753e227ab4f249de53b027474e5c9c5537e26e34d949ac534c267f4ccc993531a261b4c0497a52e825b7,
0x57bcaf155d62b9356f4ad855a42b2f562cabf55722acb5564aa655402a67549ca8d550e2a0353d4a7454dc299f530ca5b54aa293b5244a42547828d7,
0x5dfcbb957662eb35d34ba057342e4f5c6cb8757022deb5ba4b6e56d02d875adcb55569e2d235a14b3c566c2cbf594cb23563a2c5b5884b0a56082bf7,
0x490291a1227a4364a2e93f9272a4cc496696512bda5624a9294c1308a5f84bbe97192d6a41d48088fad1e923b95f8cbeb57ca2f7b5ec4bd257982f17,
0x551ea3fd47328cd5168a26d385a6f24db29b01353a7884ede9d5939ea724500a9fb13e9a7ba4f42a209434a850506ea07934726754cb8990d315249a,
0x596ab271641ad645a96b4c968cad0056e0ad5d59f2b255618a5f14b1a94a5262a4614fca9e0538ea6b94caaa7654baa911515aa1255e6ab69560aaa8,
0x5db6bb09754ae905ceebd6179faf265e1abbd17eaafbc5f46be297b8ade15b90b6bd6cb2d7d57daaf515ddaba25712b1a9628ac38583eb019673acce,
0x341c67d4c32984c30666068c0098e2319262c0c4b987e32be6518c96991431f66770ce199aa332265e0bf417cf2f6c5e74bc22e5e5c8ab8b1709adfa,
0x3d4a7a30f399e5a399472c4e4c1c7f38cc6b58d5e9aa4351669c8da99b3a36426c20d779bd0376e6e78dc29b6c389a70d0e0d9c0237d26964d201a27,
0x3fa282c904ca08040ce8139097a11641fa83910659f3b3e447c24f781ed73a8e74b8e8a9cfc39c67710ed59d923af27580f209e283c1e77d8eee9ebe,
0x43ee87790e2a2a6451a89d112da24246468c29178a2d8457e8e811c3a36e46aa8cf10d6219342f485850a41fb83f3e7e18fb69f54406a80710019fea,
0x6374c6858c4316f62acc33d85b309d6108c1ad8a631336234c405874313d6248c42d87930d96180c29d847307560b8c10d81530115ff0bf7d114a210,
0x67c0cf1d9d7339566f8cd8d9a533316630cbfd97332cd648cc8b590a31fb63c4cb0d955329164f0c97d95a329b6504c9a59283237643cc8158f631d3,
0x6b30d5fdab3354d6b44d625ab835576a7cd495a8634f369b4d305a54348f68ecd175a2233bd6748ce2d9b933596874d085a0433ef67acd0ada0933f9,
0x6e64daadb4936796cc0d91db94370f6decdb75b6237196e00db9db6736b56d38da0db3536516c70d87db0335ed6ba8d6eda9a351b6a04d3a5a6835b1,
0x74a4e8e5d103a0773dce755cde39a37314e5c5cac393f724ce435c7a38db7184e2a5c48387770bce115c1638136ff4df85be437af6f2cddf5bb2374b,
0x7ae4f565ea03d277a1cf3d5e6e3cc37954f245e3c3c5f788cf0b5e0a3bfb77c4ef25dd83b9776fced95da63b337634ec05d743acf756cea75d423a6b,
0x812501e60304047805d0055ffe3fe37f94fec5fcc3f7f7eccfd35f9a3f1b7e04fba5f683eb77d3cfa15f363e537c74f885f043def7bacf6f5ed23d8b,
0x87650e661c04367869d0cd618e430385d50b4615c429f850d09b612a423b844508260f841d7837d06960c6417382b50506094410f81ed037606240ab,
0x8da51ae635046878cdd195631e46238c1517c62ec45bf8b4d16362ba455b8a8514a628844f789bd1316256449388f51186224442f882d0ff61f243cb,
0x93e527664e049a7931d25d64ae49439255244647c48df918d22b644a487b90c5212641848178ffd1f963e647b38f351e063b4474f8e6d1c7638246eb,
0x9a2533e66704cc7995d325663e4c63989530c660c4bff97cd2f365da4b9b97052da65a84b37963d2c165764ad395752a865444a6f94ad28f65124a0b,
0x8b0715aa1ed43c187510e3e1bb4f839ed53d4679c4f1f9e0d3bb676a4ebb9d453a267384e579c7d38967064df39bb537066d44d8f9aed35766a24d2b,
0x8f531e423bbc75e907f209a406c7f48fb7192e31946198c01179e22bc43e884b10321f9c4d48977128a244c4708aa314e228fc50689db173a2dac59c,
0x91ab26da4cec98492d7254a519ca1a940327a24e7cab0952f29fa532ca4c9179228e445487190b11b22357c6968cfb19923a2c72c8e271bea370c7c2,
0x9ad9354e69d4baa97232de25afcb46984f303a5facbdc97873292645cc7298b33102690cd0899df335a65ecb2d96292bee5714ac992732482483c8ee,
0x7332e601cb3b94e726ade95bc637736eb4dd0670dce029bd337426dbce989cff399a726ce349e2b3bf2771ceca9d633e4a7bccf609e8f3cba6cf4d85,
0x758aeab1dc6bb7476b6ed09d94bc0a77e2ef61ddfbba6742ce7f5cf239cb7364e089c04b7f06faedef9c4fb88670dae151c1db91c7206e3a9c68b8b8,
0x79d6f349e5cbca07b02f5a1ea7bd367a3af7f9ef2bdcc7b66f669f3dbe627c92f8c1f0bbc8778dcf155e1e3c237526e9e9d30ba48745eec41d7bbade,
0x85f305a60a84137823d0415fbabf5c7e86fca9f88bff27fb2ff01fd3bf8e80df015a01ec024801703b2069c0ba81430221f7c3edf7d8cfab5f4a3d04,
0x6158c315830b0fc622ac4b98a3b0e35ffac059817b0485fc9079a0e6c1b48337060a131c24a846308620ffc2e0858f0aba14ac27c86bb0d12195c312,
0x63ecc83d914324163bac7c590532236478c761939b28c654acaf992d3174631ac6998dfb15b61eec441894b14261bcc1fd84c30b16194c19983d3093,
0x695ad1259f2b3fe682ed0c19e6336d670cce7d9dc335466d0ce059cd33b3669ecfa9a01b41c686acf45975b304663accd9969326e650eca8195cb255,
0x6de2dc29b91b6bf6bb2d7c9b05b6246b80d571abab58e6b4ed50da7234fd6a2cd4bda65b4df69f0d445a9534c66ac2d5e9ac9b5ac6a90d189a3db494,
0x8ac1100a20dc434889b0fa627e45158a5d151e271c385873d0ede1e8436c6da6dbb1b82b71e6d74d96db3a368d6d4cd909b2b366f6d10da85b1eb6d8,
0x8e451cee36bc7ea9007207241ac7d18ce71a32352c6be8cb51db63c3479f8f711d522fb460f8c5119062eec47f893112c626544668af3164a2d5c5c4,
0x95b12bc65854b23957f25864bd49939359252252dca74951b2a9a52148e491fb245a497c8cb93bd27de5084a29938b219e44048999165213a3784709,
0x9c2336b67604ed99de53c2e753cd499ac535ee6ca4d3097a52fae6024c1d97733332672ccfe9a2f32ce5aacb6e970f2e8259e4c4f98d1320664d4c36,
0x6fd6e011c0eb7b97292e589cbdb9947260e13dc3438817134e0d9baab76e6f0ede81b9e4e439cb939d67474e2a9e7b3d5a7b7cf889e49371a6efcdf8,
0x783cecf5dab3b6f7710ec91d21ba5c74eaea39d153bba77a6efb1e02bba17580eb65d793b0b754ee719cefb9f87422e6b5c6638e571fce45dc59b7d2,
0x7fa8ffb5fc4bea87d82fb69f79be8f7b5cf71def03df97b2af2d1e66bce679fef26df15be447cbaf9d9f093d317a94f58debe3d18786ef141e34bc82,
0x861b0c9a19fc35885e9084e116424584bd07ea08cc13282970592080401f8071014603540067e4afcf9fabbf707e19027205ac0ce81cf020dfd13fbb,
0x712ae0c5ca2395d72ece63dc95b7cd6fccdffdc0c37b4718ee381c7cb912715cdd41bb4b7826f36dcde14842a985850b6e13bc196835f07220f0c17d,
0x7896f191e3ebc197576eb51d76bb067544eed5de73be77800ee71d1f3a5774e0ea25d12bb3876a2eda9dc1bb1f7382e769cf9ba0c7350e129c31b87c,
0x7e0f006a019c04c80cb0005f51bebc7daafbb9f453d2c7a8af579ebbbd137c4cf8fdf2c3e717c1af2bde643ce179f4f259ed4bdc27bb6f7d1ec83c32,
0x86750d4e177c1918355070e0ee417885170a9215ec2d684e50452096c14682bf03edfcebfb67f9effa1fc2409781610326071407e7e40fce5fa93f6b,
0x8a03146a299c54c89d1101e210443988a50fba2bf45978b6117262b2c484893b12da267c46b87150e8e1de43d586e3083a113c24084b307d61844321,
0x936325364364885913d22de429c7728f171e923dec7598cf11a4635546c38cbf1fbe404482190751f5a37ac70e8e4f1d0236e45fb8c2918b632345e2,
0x99d5340e68e4cb897af2fc2604cc22977d2b7657b4b0f96512b124f1c9fc942b28ba4e548e99205246e49a48d094c129e65494aab948f259a4bfc998,
0x9d59372e6f24dfd9c2d36ca7a14f5b9ee93e36794ce489cc339ea749ce2f9a9d359e6c04d999a6b3152636cc86993f30ee5ad4b7397192e965a0ccd1,
0x23d248088cf113a22a645b08c291212184436c87a110d215242f486b10ef2210429089f915822e24628893104020b241c884590279d8b3b7a77bcf10,
0x285a5118a2f947828284cb89a3936026f24c5495892ca25c64bf094c123924a449ac942122024684934933127f24364ad896792e826024a748db91d0,
0x2ae45438a91153b2aa855b4a8495a42b7a5758af7958b294a52f8a6b94f0291850a0a20945a28e6503c9d813c927c44fec9cb93ab27884f749fb1392,
0x2e5e5d20bb096fd2d3c5adcb6816e92d0a5a64b5916cb2dc85a00b8d97342e9a5d98b81161c2c6a5938b3396032b3e56e0ae895ea2b0c549caa01559,
0x4f2e98e5329266b4d08988126124db49e89435254a5bc4baa97b9303a5a3488a917923ba490485894fd2ac25714b1494991e423e147f4904d1d79716,
0x52b2a5c94872a215474a94d5362a085154a30d46e28f551229ccd3a627654efc9c69416a84650bea1e140a26b64d9e9ba1380a69d4f609f253f127fb,
0x5a1eb4a16a0ad5a59ecae615d8abca57c6adfd6492cab5988b37563cab1b5668ad355b32b025348a6f54eb29ef5316aa7955baad055d2aa15493a940,
0x2fc65dfd7432e9f5d70bb45736af805f32bec97e5af675c12b88971dae545be0bc0d78e2f355e9cbba96c62da55b7cb75d6b9ac15585cb11d6302bfc,
0x36386cd4da71aea34126888d1d9a5433e0643cc94194132b463d8c0a982e308e6180bfe198c334a66f8ceb9973312462acc6218dd30f25e60bd897ca,
0x39bc79b8f439ea03d727954eba1d8d3b4c76fcead9c7a392672b0e629c6137006e64dd91bcb36ce6a18d4f9ab835a269b4dfe9c16385e7120df21b03,
0x412882b50249f683f027e68fd99f4f41be83e1088a12a418c7f94fff201740607f30f759f043e3a7cd8f691df13c14788cf1e1dd839ee7440e949d42,
0x2f265eb0be297de2ef48b4d1762305463c8ae90eca1f2441688910e0235046d28e091cda33744ac89bd14422a1447a85710baa18e434e850d031207b,
0x359869a0dbd9b94375a6f18db11a04343a68d8d2799eb311a6298c5f98d830e8661ccd019b933a465b8c0818293084616cbfb990a324664f0caa98f1,
0x3d047a6cf5a1e5039e4742ce921d3d39b277b0f029e1e3c6e774ce3a9c8e394e7300e2e1afe362e6cc0da49ae537f07044e151c4337be6a04d4d1ab3,
0x427c7f80ffca01240567f1d06d20f3421884950609f633ef87e54fd71f4a40ba81d9047a0a840887b98f7f9f183e627b34eb79d883b4276e8eab1e69,
0x49f2944925723cd47cc8ffd20c23b444a289a9141a29c44708d2d1b2237d472c8cc90ea21ed440c887d0dda2ce45ce8c0118ca2b542ae85c10c4a1a2,
0x5064a12d432287d50329ce13a8a76a4f069c7d31f26574ce09a25312a5444aba95d92c7a52b4894918d23e2495486297052ed25f34c1896a1263a4e0,
0x54e2a835496294552bca5dd489aaa35578ab555772a8a5352a7094eda9f45320a2bd46428e151f4a2593daa7ce4fcea0013ce26bb4da89bb538326a2,
0x5b54b70d6ee2d78592eb2c1664ace258fcae755db2bcf57d0ae1168a2d2d5a8cb57d67dac1a5866b131632ac015640ace55a92b6b560ea89951faa58,
0x2f085e42bce97a9aeef5c1cb89d7202e595beabe157cf2fb75fa0bdb1745aea45d7abb597392d91]
def sel : ℕ→ℕ := fixedWidth 15 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate6 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5)) : Irreducible (wordPoly 5 6 k) := by
  have h' := form6 (word_monic (q:=5) 6 k) (word_degree (q:=5) 6 k)
  have he : wordPoly 5 6 k = P6 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr6 h

def left (i:ℕ):ℕ := code (leftIx i % 178)
def right (i:ℕ):ℕ := code (rightIx i % 178)
def ix (t:ℕ) : ℕ := sel t/25 % 815
def v (t:ℕ) := digitNat 5 (sel t) 1
def b (t:ℕ) := digitNat 5 (sel t) 0
def test (i:ℕ) : Prop := Gate6 (digit 5 (code i) 0) (digit 5 (code i) 1) (digit 5 (code i) 2) (digit 5 (code i) 3) (digit 5 (code i) 4) (digit 5 (code i) 5)
instance (i:ℕ) : Decidable (test i) := by unfold test Gate6; infer_instance
def normal (t:ℕ) : Prop := SixLowNorm.nc (digit 5 t 4) (digit 5 t 3) (digit 5 t 1) (digit 5 t 0)
def satisfy (t:ℕ):Prop := normal t → (v t:ZMod 5)≠0 ∧ ∀ j:Fin 6,
  (rowN 5 6 (left (ix t)) (v t) (b t) j.val + rowN 5 6 (right (ix t)) (v t) (b t) j.val) % 5 = digitNat 5 t j.val
instance (t:ℕ) : Decidable (satisfy t) := by unfold satisfy normal SixLowNorm.nc;infer_instance
end FqCertV3.Canon6



open Polynomial FqMonicThreeOrbit
namespace FqCertV3.Canon6
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem high_digit_zero {q:ℕ} (hp:0<q) (j c:ℕ) (hc:c<q^j) : digitNat q c j=0 := by
  induction j generalizing c with
  | zero =>
    have he:c=0 := by simpa using hc
    simp [he,digitNat]
  | succ j ih =>
    apply ih
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    simpa only [pow_succ] using hc

theorem canonical_split (pr:∀ i:Fin 178,test i.val) (rows:∀ i:Fin 3125,satisfy i.val)
    (p:(ZMod 5)[X]) (pd:p.natDegree=6) (p6:p.coeff 6=2) (p5:p.coeff 5=0)
    (pc:SixLowNorm.nc (p.coeff 4) (p.coeff 3) (p.coeff 1) (p.coeff 0)) : splitInto 6 p := by
  let w : Fin 5 → ZMod 5 := fun i => p.coeff i.val
  let t : Fin 3125 := ⟨pack 5 5 w,pack_lt 5 w⟩
  have mt (j:ℕ) (hj:j<6) : digit 5 t.val j=p.coeff j := by
    by_cases h:j<5
    · exact digit_pack 5 w ⟨j,h⟩
    · have e:j=5 := by omega
      subst j;rw [p5];change ((digitNat 5 t.val 5:ℕ):ZMod 5)=0
      rw [high_digit_zero (by decide) 5 t.val t.isLt,Nat.cast_zero]
  have norm : normal t.val := by
    change SixLowNorm.nc (digit 5 t.val 4) (digit 5 t.val 3) (digit 5 t.val 1) (digit 5 t.val 0)
    rw [mt 4 (by decide),mt 3 (by decide),mt 1 (by decide),mt 0 (by decide)];exact pc
  obtain ⟨hv,hs⟩ := (rows t) norm
  let il : Fin 178 := ⟨leftIx (ix t.val) % 178,Nat.mod_lt _ (by decide)⟩
  let ir : Fin 178 := ⟨rightIx (ix t.val) % 178,Nat.mod_lt _ (by decide)⟩
  let A : Seed (ZMod 5) 6 :=
    ⟨wordPoly 5 6 (left (ix t.val)),word_monic ..,word_degree ..,fromGate _ (pr il)⟩
  let B : Seed (ZMod 5) 6 :=
    ⟨wordPoly 5 6 (right (ix t.val)),word_monic ..,word_degree ..,fromGate _ (pr ir)⟩
  let g := A.applyAffine ((v t.val:ZMod 5)⁻¹) (b t.val) (inv_ne_zero hv)
  let h := B.applyAffine ((v t.val:ZMod 5)⁻¹) (b t.val) (inv_ne_zero hv)
  have low (i:Fin 6) : g.val.coeff i.val+h.val.coeff i.val=p.coeff i.val := by
    change (affine 6 _ _ (wordPoly 5 6 (left (ix t.val)))).coeff i.val +
      (affine 6 _ _ (wordPoly 5 6 (right (ix t.val)))).coeff i.val=_
    rw [← row_eq 6 (inv_ne_zero hv),← row_eq 6 (inv_ne_zero hv),
      transport_numRow _ _ hv _ i.isLt.le,transport_numRow _ _ hv _ i.isLt.le,←cast_rowN,←cast_rowN,←Nat.cast_add]
    exact (zmod_of_mod_eq (hs i)).trans (mt i.val i.isLt)
  refine ⟨g,h,?_⟩
  ext j; rw [coeff_add]
  by_cases hj:j<6
  · exact (low ⟨j,hj⟩).symm
  by_cases eq:j=6
  · subst j; have gh : g.val.coeff 6=1 := (congrArg g.val.coeff g.deg.symm).trans g.monic.coeff_natDegree
    have hh : h.val.coeff 6=1 := (congrArg h.val.coeff h.deg.symm).trans h.monic.coeff_natDegree
    rw [p6,gh,hh];ring
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega),
      coeff_eq_zero_of_natDegree_lt (show g.val.natDegree < j by rw [g.deg];omega),
      coeff_eq_zero_of_natDegree_lt (show h.val.natDegree < j by rw [h.deg];omega),add_zero]

theorem every_low (pr:∀ i:Fin 178,test i.val) (rows:∀ i:Fin 3125,satisfy i.val)
    (p:(ZMod 5)[X]) (hd:p.natDegree=6) (hc:p.coeff 6=2) : splitInto 6 p :=
  SixLowNorm.from_normal (canonical_split pr rows) p hd hc
end FqCertV3.Canon6

namespace FqMonicThreeOrbit
variable {q:ℕ} [Fact q.Prime]

theorem positive_lower_join {n s:ℕ} {I:Type*} (hs:s<n) (hq:(2:ZMod q)≠0)
    (high:I→ℕ) (irr:∀i,Irreducible (wordPoly q n (high i)))
    (H:∀ t:Fin (q^(n-s)),∃ i:I,∃ v b:ZMod q,v≠0 ∧
      ∀ j:Fin (n-s),numRow q n (high i) v b (s+j.val)=digit q t.val j.val)
    (L:∀p:(ZMod q)[X], p.natDegree=s → p.coeff s=2 → splitInto s p)
    (f:(ZMod q)[X]) (hm:f.Monic) (hd:f.natDegree=n) :
    ∃ g h k:(ZMod q)[X],g.Monic ∧ h.Monic ∧ k.Monic ∧ Irreducible g ∧
      Irreducible h ∧ Irreducible k ∧ f=g+h+k := by
  let hi : I→Seed (ZMod q) n := fun i ↦ ⟨_,word_monic ..,word_degree ..,irr i⟩
  apply cover_of_orbit_rows (J:=Seed (ZMod q) s × Seed (ZMod q) s) hs hi Prod.fst Prod.snd _ _ f hm hd
  · intro u
    obtain ⟨i,v,b,hv,hu⟩ := H ⟨pack q (n-s) u,pack_lt _ _⟩
    refine ⟨i,v⁻¹,b,inv_ne_zero hv,?_⟩
    intro j
    change row n v⁻¹ b (wordPoly q n (high i)) (s+j.val)=u j
    rw [transport_numRow _ _ hv _ (by omega)]
    exact (hu j).trans (digit_pack _ u j)
  · intro w
    let p : (ZMod q)[X] := wordPoly q s (pack q s w)+X^s
    have pc : p.coeff s=2 := by simp [p,word_coeff,vals,coeff_X_pow];ring
    have pd : p.natDegree=s := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact (natDegree_add_le ..).trans (by simp [word_degree])
      · rw [pc];exact hq
    obtain ⟨h,k,hh⟩ := L p pd pc
    refine ⟨(h,k),1,0,one_ne_zero,?_⟩
    intro i
    have hw := congrArg (fun z:(ZMod q)[X] => z.coeff i.val) hh
    have ne:i.val≠s := ne_of_lt i.isLt
    simpa [row_eq _ one_ne_zero,affine,p,word_coeff,vals,ne,Ne.symm ne,i.isLt,coeff_X_pow,digit_pack] using hw.symm

end FqMonicThreeOrbit



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Canon6
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz1 : span test 0 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz2 : span test 2 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz3 : span test 3 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz4 : span test 5 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz5 : span test 6 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz6 : span test 8 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz7 : span test 9 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz8 : span test 11 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz9 : span test 13 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz10 : span test 14 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz11 : span test 16 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz12 : span test 17 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz13 : span test 19 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz14 : span test 20 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz15 : span test 22 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz16 : span test 24 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz17 : span test 25 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz18 : span test 27 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz19 : span test 28 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz20 : span test 30 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz21 : span test 31 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz22 : span test 33 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz23 : span test 35 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz24 : span test 36 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz25 : span test 38 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz26 : span test 39 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz27 : span test 41 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz28 : span test 42 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz29 : span test 44 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz30 : span test 46 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz31 : span test 47 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz32 : span test 49 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz33 : span test 50 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz34 : span test 52 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz35 : span test 53 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz36 : span test 55 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz37 : span test 57 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz38 : span test 58 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz39 : span test 60 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz40 : span test 61 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz41 : span test 63 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz42 : span test 64 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz43 : span test 66 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz44 : span test 68 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz45 : span test 69 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz46 : span test 71 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz47 : span test 72 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz48 : span test 74 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz49 : span test 75 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz50 : span test 77 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz51 : span test 78 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz52 : span test 80 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz53 : span test 81 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz54 : span test 83 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz55 : span test 84 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz56 : span test 86 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz57 : span test 87 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz58 : span test 89 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz59 : span test 91 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz60 : span test 92 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz61 : span test 94 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz62 : span test 95 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz63 : span test 97 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz64 : span test 98 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz65 : span test 100 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz66 : span test 102 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz67 : span test 103 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz68 : span test 105 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz69 : span test 106 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz70 : span test 108 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz71 : span test 109 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz72 : span test 111 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz73 : span test 113 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz74 : span test 114 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz75 : span test 116 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz76 : span test 117 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz77 : span test 119 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz78 : span test 120 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz79 : span test 122 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz80 : span test 124 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz81 : span test 125 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz82 : span test 127 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz83 : span test 128 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz84 : span test 130 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz85 : span test 131 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz86 : span test 133 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz87 : span test 135 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz88 : span test 136 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz89 : span test 138 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz90 : span test 139 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz91 : span test 141 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz92 : span test 142 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz93 : span test 144 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz94 : span test 146 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz95 : span test 147 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz96 : span test 149 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz97 : span test 150 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz98 : span test 152 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz99 : span test 153 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz100 : span test 155 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz101 : span test 157 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz102 : span test 158 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz103 : span test 160 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz104 : span test 161 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz105 : span test 163 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz106 : span test 164 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz107 : span test 166 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz108 : span test 167 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz109 : span test 169 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz110 : span test 170 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz111 : span test 172 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz112 : span test 173 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz113 : span test 175 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testz114 : span test 176 2 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem testRoot : span test 0 178 := bisect (bisect (bisect (bisect (bisect (bisect (testz1) (bisect (testz2) (testz3))) (bisect (bisect (testz4) (testz5)) (bisect (testz6) (testz7)))) (bisect (bisect (testz8) (bisect (testz9) (testz10))) (bisect (bisect (testz11) (testz12)) (bisect (testz13) (testz14))))) (bisect (bisect (bisect (testz15) (bisect (testz16) (testz17))) (bisect (bisect (testz18) (testz19)) (bisect (testz20) (testz21)))) (bisect (bisect (testz22) (bisect (testz23) (testz24))) (bisect (bisect (testz25) (testz26)) (bisect (testz27) (testz28)))))) (bisect (bisect (bisect (bisect (testz29) (bisect (testz30) (testz31))) (bisect (bisect (testz32) (testz33)) (bisect (testz34) (testz35)))) (bisect (bisect (testz36) (bisect (testz37) (testz38))) (bisect (bisect (testz39) (testz40)) (bisect (testz41) (testz42))))) (bisect (bisect (bisect (testz43) (bisect (testz44) (testz45))) (bisect (bisect (testz46) (testz47)) (bisect (testz48) (testz49)))) (bisect (bisect (bisect (testz50) (testz51)) (bisect (testz52) (testz53))) (bisect (bisect (testz54) (testz55)) (bisect (testz56) (testz57))))))) (bisect (bisect (bisect (bisect (bisect (testz58) (bisect (testz59) (testz60))) (bisect (bisect (testz61) (testz62)) (bisect (testz63) (testz64)))) (bisect (bisect (testz65) (bisect (testz66) (testz67))) (bisect (bisect (testz68) (testz69)) (bisect (testz70) (testz71))))) (bisect (bisect (bisect (testz72) (bisect (testz73) (testz74))) (bisect (bisect (testz75) (testz76)) (bisect (testz77) (testz78)))) (bisect (bisect (testz79) (bisect (testz80) (testz81))) (bisect (bisect (testz82) (testz83)) (bisect (testz84) (testz85)))))) (bisect (bisect (bisect (bisect (testz86) (bisect (testz87) (testz88))) (bisect (bisect (testz89) (testz90)) (bisect (testz91) (testz92)))) (bisect (bisect (testz93) (bisect (testz94) (testz95))) (bisect (bisect (testz96) (testz97)) (bisect (testz98) (testz99))))) (bisect (bisect (bisect (testz100) (bisect (testz101) (testz102))) (bisect (bisect (testz103) (testz104)) (bisect (testz105) (testz106)))) (bisect (bisect (bisect (testz107) (testz108)) (bisect (testz109) (testz110))) (bisect (bisect (testz111) (testz112)) (bisect (testz113) (testz114)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem alltest : ∀ i:Fin 178,test i.val := by simpa only [span,Nat.zero_add] using testRoot
end FqCertV3.Canon6



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.Canon6
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz1 : span satisfy 0 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz2 : span satisfy 24 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz3 : span satisfy 48 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz4 : span satisfy 72 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz5 : span satisfy 97 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz6 : span satisfy 121 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz7 : span satisfy 146 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz8 : span satisfy 170 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz9 : span satisfy 195 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz10 : span satisfy 219 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz11 : span satisfy 243 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz12 : span satisfy 267 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz13 : span satisfy 292 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz14 : span satisfy 316 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz15 : span satisfy 341 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz16 : span satisfy 365 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz17 : span satisfy 390 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz18 : span satisfy 414 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz19 : span satisfy 438 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz20 : span satisfy 462 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz21 : span satisfy 487 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz22 : span satisfy 511 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz23 : span satisfy 536 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz24 : span satisfy 560 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz25 : span satisfy 585 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz26 : span satisfy 609 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz27 : span satisfy 634 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz28 : span satisfy 658 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz29 : span satisfy 683 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz30 : span satisfy 707 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz31 : span satisfy 732 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz32 : span satisfy 756 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz33 : span satisfy 781 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz34 : span satisfy 805 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz35 : span satisfy 829 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz36 : span satisfy 853 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz37 : span satisfy 878 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz38 : span satisfy 902 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz39 : span satisfy 927 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz40 : span satisfy 951 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz41 : span satisfy 976 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz42 : span satisfy 1000 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz43 : span satisfy 1024 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz44 : span satisfy 1048 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz45 : span satisfy 1073 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz46 : span satisfy 1097 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz47 : span satisfy 1122 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz48 : span satisfy 1146 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz49 : span satisfy 1171 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz50 : span satisfy 1195 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz51 : span satisfy 1219 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz52 : span satisfy 1243 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz53 : span satisfy 1268 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz54 : span satisfy 1292 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz55 : span satisfy 1317 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz56 : span satisfy 1341 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz57 : span satisfy 1366 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz58 : span satisfy 1390 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz59 : span satisfy 1415 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz60 : span satisfy 1439 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz61 : span satisfy 1464 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz62 : span satisfy 1488 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz63 : span satisfy 1513 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz64 : span satisfy 1537 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz65 : span satisfy 1562 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz66 : span satisfy 1586 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz67 : span satisfy 1610 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz68 : span satisfy 1634 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz69 : span satisfy 1659 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz70 : span satisfy 1683 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz71 : span satisfy 1708 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz72 : span satisfy 1732 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz73 : span satisfy 1757 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz74 : span satisfy 1781 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz75 : span satisfy 1805 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz76 : span satisfy 1829 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz77 : span satisfy 1854 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz78 : span satisfy 1878 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz79 : span satisfy 1903 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz80 : span satisfy 1927 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz81 : span satisfy 1952 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz82 : span satisfy 1976 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz83 : span satisfy 2000 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz84 : span satisfy 2024 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz85 : span satisfy 2049 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz86 : span satisfy 2073 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz87 : span satisfy 2098 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz88 : span satisfy 2122 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz89 : span satisfy 2147 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz90 : span satisfy 2171 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz91 : span satisfy 2196 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz92 : span satisfy 2220 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz93 : span satisfy 2245 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz94 : span satisfy 2269 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz95 : span satisfy 2294 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz96 : span satisfy 2318 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz97 : span satisfy 2343 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz98 : span satisfy 2367 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz99 : span satisfy 2391 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz100 : span satisfy 2415 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz101 : span satisfy 2440 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz102 : span satisfy 2464 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz103 : span satisfy 2489 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz104 : span satisfy 2513 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz105 : span satisfy 2538 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz106 : span satisfy 2562 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz107 : span satisfy 2587 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz108 : span satisfy 2611 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz109 : span satisfy 2636 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz110 : span satisfy 2660 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz111 : span satisfy 2685 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz112 : span satisfy 2709 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz113 : span satisfy 2734 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz114 : span satisfy 2758 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz115 : span satisfy 2782 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz116 : span satisfy 2806 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz117 : span satisfy 2831 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz118 : span satisfy 2855 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz119 : span satisfy 2880 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz120 : span satisfy 2904 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz121 : span satisfy 2929 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz122 : span satisfy 2953 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz123 : span satisfy 2978 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz124 : span satisfy 3002 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz125 : span satisfy 3027 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz126 : span satisfy 3051 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz127 : span satisfy 3076 24 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyz128 : span satisfy 3100 25 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem satisfyRoot : span satisfy 0 3125 := bisect (bisect (bisect (bisect (bisect (bisect (bisect (satisfyz1) (satisfyz2)) (bisect (satisfyz3) (satisfyz4))) (bisect (bisect (satisfyz5) (satisfyz6)) (bisect (satisfyz7) (satisfyz8)))) (bisect (bisect (bisect (satisfyz9) (satisfyz10)) (bisect (satisfyz11) (satisfyz12))) (bisect (bisect (satisfyz13) (satisfyz14)) (bisect (satisfyz15) (satisfyz16))))) (bisect (bisect (bisect (bisect (satisfyz17) (satisfyz18)) (bisect (satisfyz19) (satisfyz20))) (bisect (bisect (satisfyz21) (satisfyz22)) (bisect (satisfyz23) (satisfyz24)))) (bisect (bisect (bisect (satisfyz25) (satisfyz26)) (bisect (satisfyz27) (satisfyz28))) (bisect (bisect (satisfyz29) (satisfyz30)) (bisect (satisfyz31) (satisfyz32)))))) (bisect (bisect (bisect (bisect (bisect (satisfyz33) (satisfyz34)) (bisect (satisfyz35) (satisfyz36))) (bisect (bisect (satisfyz37) (satisfyz38)) (bisect (satisfyz39) (satisfyz40)))) (bisect (bisect (bisect (satisfyz41) (satisfyz42)) (bisect (satisfyz43) (satisfyz44))) (bisect (bisect (satisfyz45) (satisfyz46)) (bisect (satisfyz47) (satisfyz48))))) (bisect (bisect (bisect (bisect (satisfyz49) (satisfyz50)) (bisect (satisfyz51) (satisfyz52))) (bisect (bisect (satisfyz53) (satisfyz54)) (bisect (satisfyz55) (satisfyz56)))) (bisect (bisect (bisect (satisfyz57) (satisfyz58)) (bisect (satisfyz59) (satisfyz60))) (bisect (bisect (satisfyz61) (satisfyz62)) (bisect (satisfyz63) (satisfyz64))))))) (bisect (bisect (bisect (bisect (bisect (bisect (satisfyz65) (satisfyz66)) (bisect (satisfyz67) (satisfyz68))) (bisect (bisect (satisfyz69) (satisfyz70)) (bisect (satisfyz71) (satisfyz72)))) (bisect (bisect (bisect (satisfyz73) (satisfyz74)) (bisect (satisfyz75) (satisfyz76))) (bisect (bisect (satisfyz77) (satisfyz78)) (bisect (satisfyz79) (satisfyz80))))) (bisect (bisect (bisect (bisect (satisfyz81) (satisfyz82)) (bisect (satisfyz83) (satisfyz84))) (bisect (bisect (satisfyz85) (satisfyz86)) (bisect (satisfyz87) (satisfyz88)))) (bisect (bisect (bisect (satisfyz89) (satisfyz90)) (bisect (satisfyz91) (satisfyz92))) (bisect (bisect (satisfyz93) (satisfyz94)) (bisect (satisfyz95) (satisfyz96)))))) (bisect (bisect (bisect (bisect (bisect (satisfyz97) (satisfyz98)) (bisect (satisfyz99) (satisfyz100))) (bisect (bisect (satisfyz101) (satisfyz102)) (bisect (satisfyz103) (satisfyz104)))) (bisect (bisect (bisect (satisfyz105) (satisfyz106)) (bisect (satisfyz107) (satisfyz108))) (bisect (bisect (satisfyz109) (satisfyz110)) (bisect (satisfyz111) (satisfyz112))))) (bisect (bisect (bisect (bisect (satisfyz113) (satisfyz114)) (bisect (satisfyz115) (satisfyz116))) (bisect (bisect (satisfyz117) (satisfyz118)) (bisect (satisfyz119) (satisfyz120)))) (bisect (bisect (bisect (satisfyz121) (satisfyz122)) (bisect (satisfyz123) (satisfyz124))) (bisect (bisect (satisfyz125) (satisfyz126)) (bisect (satisfyz127) (satisfyz128)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem allsatisfy : ∀ i:Fin 3125,satisfy i.val := by simpa only [span,Nat.zero_add] using satisfyRoot
end FqCertV3.Canon6

