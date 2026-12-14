import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.BridgeAndCheckB
import Conjectures.Cuts.Task2cc7d5494c890b16a605349e.Karat3

namespace PrimeAP.Assemble3
open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.SharedBand
open PrimeAP.Group3 PrimeAP.HistBank3 PrimeAP.PackedPower3 PrimeAP.ScalarLayers3 PrimeAP.ClassProduct3
open PrimeAP.CellCheck3 PrimeAP.CellPages3 PrimeAP.Streaming3 PrimeAP.PrimeBand3 PrimeAP.Cyclo3 PrimeAP.FactorCyclo3

structure R19Item where
  t : ℕ
  k : ℕ
  block : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 t + i))

structure R18Item where
  t : ℕ
  k : ℕ
  block : SharedBand.Block (7 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 t + 2 * i))

structure R17Item where
  t : ℕ
  k : ℕ
  block : SharedBand.Block (6 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 t + 2 * (2 * i)))

private noncomputable def allB_0 : List R19Item := [
  ⟨0, 7, CommonBands.b0k7⟩,
  ⟨128, 7, CommonBands.b128k7⟩,
  ⟨256, 7, CommonBands.b256k7⟩,
  ⟨384, 7, CommonBands.b384k7⟩,
  ⟨512, 7, CommonBands.b512k7⟩,
  ⟨640, 7, CommonBands.b640k7⟩,
  ⟨768, 7, CommonBands.b768k7⟩,
  ⟨896, 7, CommonBands.b896k7⟩,
  ⟨1024, 7, CommonBands.b1024k7⟩,
  ⟨1152, 7, CommonBands.b1152k7⟩,
  ⟨1280, 7, CommonBands.b1280k7⟩,
  ⟨1408, 7, CommonBands.b1408k7⟩,
  ⟨1536, 7, CommonBands.b1536k7⟩,
  ⟨1664, 7, CommonBands.b1664k7⟩,
  ⟨1792, 7, CommonBands.b1792k7⟩,
  ⟨1920, 7, CommonBands.b1920k7⟩,
  ⟨2048, 7, CommonBands.b2048k7⟩,
  ⟨2176, 7, CommonBands.b2176k7⟩,
  ⟨2304, 7, CommonBands.b2304k7⟩,
  ⟨2432, 7, CommonBands.b2432k7⟩,
  ⟨2560, 7, CommonBands.b2560k7⟩,
  ⟨2688, 7, CommonBands.b2688k7⟩,
  ⟨2816, 7, CommonBands.b2816k7⟩,
  ⟨2944, 7, CommonBands.b2944k7⟩,
  ⟨3072, 7, CommonBands.b3072k7⟩,
  ⟨3200, 7, CommonBands.b3200k7⟩,
  ⟨3328, 7, CommonBands.b3328k7⟩,
  ⟨3456, 7, CommonBands.b3456k7⟩,
  ⟨3584, 7, CommonBands.b3584k7⟩,
  ⟨3712, 7, CommonBands.b3712k7⟩,
  ⟨3840, 7, CommonBands.b3840k7⟩,
  ⟨3968, 7, CommonBands.b3968k7⟩,
  ⟨4096, 7, CommonBands.b4096k7⟩,
  ⟨4224, 7, CommonBands.b4224k7⟩,
  ⟨4352, 7, CommonBands.b4352k7⟩,
  ⟨4480, 7, CommonBands.b4480k7⟩,
  ⟨4608, 7, CommonBands.b4608k7⟩,
  ⟨4736, 7, CommonBands.b4736k7⟩,
  ⟨4864, 7, CommonBands.b4864k7⟩,
  ⟨4992, 7, CommonBands.b4992k7⟩,
  ⟨5120, 7, CommonBands.b5120k7⟩,
  ⟨5248, 7, CommonBands.b5248k7⟩,
  ⟨5376, 7, CommonBands.b5376k7⟩,
  ⟨5504, 7, CommonBands.b5504k7⟩
]
private noncomputable def allB_1 : List R19Item := [
  ⟨5632, 7, CommonBands.b5632k7⟩,
  ⟨5760, 7, CommonBands.b5760k7⟩,
  ⟨5888, 7, CommonBands.b5888k7⟩,
  ⟨6016, 7, CommonBands.b6016k7⟩,
  ⟨6144, 7, CommonBands.b6144k7⟩,
  ⟨6272, 7, CommonBands.b6272k7⟩,
  ⟨6400, 7, CommonBands.b6400k7⟩,
  ⟨6528, 7, CommonBands.b6528k7⟩,
  ⟨6656, 7, CommonBands.b6656k7⟩,
  ⟨6784, 7, CommonBands.b6784k7⟩,
  ⟨6912, 7, CommonBands.b6912k7⟩,
  ⟨7040, 7, CommonBands.b7040k7⟩,
  ⟨7168, 7, CommonBands.b7168k7⟩,
  ⟨7296, 7, CommonBands.b7296k7⟩,
  ⟨7424, 7, CommonBands.b7424k7⟩,
  ⟨7552, 7, CommonBands.b7552k7⟩,
  ⟨7680, 7, CommonBands.b7680k7⟩,
  ⟨7808, 7, CommonBands.b7808k7⟩,
  ⟨7936, 7, CommonBands.b7936k7⟩,
  ⟨8064, 7, CommonBands.b8064k7⟩,
  ⟨8192, 7, CommonBands.b8192k7⟩,
  ⟨8320, 7, CommonBands.b8320k7⟩,
  ⟨8448, 7, CommonBands.b8448k7⟩,
  ⟨8576, 7, CommonBands.b8576k7⟩,
  ⟨8704, 7, CommonBands.b8704k7⟩,
  ⟨8832, 7, CommonBands.b8832k7⟩,
  ⟨8960, 7, CommonBands.b8960k7⟩,
  ⟨9088, 7, CommonBands.b9088k7⟩,
  ⟨9216, 7, CommonBands.b9216k7⟩,
  ⟨9344, 7, CommonBands.b9344k7⟩,
  ⟨9472, 7, CommonBands.b9472k7⟩,
  ⟨9600, 7, CommonBands.b9600k7⟩,
  ⟨9728, 7, CommonBands.b9728k7⟩,
  ⟨9856, 7, CommonBands.b9856k7⟩,
  ⟨9984, 7, CommonBands.b9984k7⟩,
  ⟨10112, 7, CommonBands.b10112k7⟩,
  ⟨10240, 7, CommonBands.b10240k7⟩,
  ⟨10368, 7, CommonBands.b10368k7⟩,
  ⟨10496, 7, CommonBands.b10496k7⟩,
  ⟨10624, 7, CommonBands.b10624k7⟩,
  ⟨10752, 7, CommonBands.b10752k7⟩,
  ⟨10880, 7, CommonBands.b10880k7⟩,
  ⟨11008, 7, CommonBands.b11008k7⟩,
  ⟨11136, 7, CommonBands.b11136k7⟩
]
private noncomputable def allB_2 : List R19Item := [
  ⟨11264, 7, CommonBands.b11264k7⟩,
  ⟨11392, 7, CommonBands.b11392k7⟩,
  ⟨11520, 7, CommonBands.b11520k7⟩,
  ⟨11648, 7, CommonBands.b11648k7⟩,
  ⟨11776, 7, CommonBands.b11776k7⟩,
  ⟨11904, 7, CommonBands.b11904k7⟩,
  ⟨12032, 7, CommonBands.b12032k7⟩,
  ⟨12160, 7, CommonBands.b12160k7⟩,
  ⟨12288, 7, CommonBands.b12288k7⟩,
  ⟨12416, 7, CommonBands.b12416k7⟩,
  ⟨12544, 7, CommonBands.b12544k7⟩,
  ⟨12672, 7, CommonBands.b12672k7⟩,
  ⟨12800, 7, CommonBands.b12800k7⟩,
  ⟨12928, 7, CommonBands.b12928k7⟩,
  ⟨13056, 7, CommonBands.b13056k7⟩,
  ⟨13184, 7, CommonBands.b13184k7⟩,
  ⟨13312, 7, CommonBands.b13312k7⟩,
  ⟨13440, 7, CommonBands.b13440k7⟩,
  ⟨13568, 7, CommonBands.b13568k7⟩,
  ⟨13696, 7, CommonBands.b13696k7⟩,
  ⟨13824, 7, CommonBands.b13824k7⟩,
  ⟨13952, 7, CommonBands.b13952k7⟩,
  ⟨14080, 7, CommonBands.b14080k7⟩,
  ⟨14208, 7, CommonBands.b14208k7⟩,
  ⟨14336, 7, CommonBands.b14336k7⟩,
  ⟨14464, 7, CommonBands.b14464k7⟩,
  ⟨14592, 7, CommonBands.b14592k7⟩,
  ⟨14720, 7, CommonBands.b14720k7⟩,
  ⟨14848, 7, CommonBands.b14848k7⟩,
  ⟨14976, 7, CommonBands.b14976k7⟩,
  ⟨15104, 7, CommonBands.b15104k7⟩,
  ⟨15232, 7, CommonBands.b15232k7⟩,
  ⟨15360, 7, CommonBands.b15360k7⟩,
  ⟨15488, 7, CommonBands.b15488k7⟩,
  ⟨15616, 7, CommonBands.b15616k7⟩,
  ⟨15744, 7, CommonBands.b15744k7⟩,
  ⟨15872, 7, CommonBands.b15872k7⟩,
  ⟨16000, 7, CommonBands.b16000k7⟩,
  ⟨16128, 7, CommonBands.b16128k7⟩,
  ⟨16256, 7, CommonBands.b16256k7⟩,
  ⟨16384, 7, CommonBands.b16384k7⟩,
  ⟨16512, 7, CommonBands.b16512k7⟩,
  ⟨16640, 7, CommonBands.b16640k7⟩,
  ⟨16768, 7, CommonBands.b16768k7⟩
]
private noncomputable def allB_3 : List R19Item := [
  ⟨16896, 7, CommonBands.b16896k7⟩,
  ⟨17024, 7, CommonBands.b17024k7⟩,
  ⟨17152, 7, CommonBands.b17152k7⟩,
  ⟨17280, 7, CommonBands.b17280k7⟩,
  ⟨17408, 7, CommonBands.b17408k7⟩,
  ⟨17536, 7, CommonBands.b17536k7⟩,
  ⟨17664, 7, CommonBands.b17664k7⟩,
  ⟨17792, 7, CommonBands.b17792k7⟩,
  ⟨17920, 7, CommonBands.b17920k7⟩,
  ⟨18048, 7, CommonBands.b18048k7⟩,
  ⟨18176, 7, CommonBands.b18176k7⟩,
  ⟨18304, 7, CommonBands.b18304k7⟩,
  ⟨18432, 7, CommonBands.b18432k7⟩,
  ⟨18560, 7, CommonBands.b18560k7⟩,
  ⟨18688, 7, CommonBands.b18688k7⟩,
  ⟨18816, 7, CommonBands.b18816k7⟩,
  ⟨18944, 7, CommonBands.b18944k7⟩,
  ⟨19072, 7, CommonBands.b19072k7⟩,
  ⟨19200, 7, CommonBands.b19200k7⟩,
  ⟨19328, 7, CommonBands.b19328k7⟩,
  ⟨19456, 7, CommonBands.b19456k7⟩,
  ⟨19584, 7, CommonBands.b19584k7⟩,
  ⟨19712, 7, CommonBands.b19712k7⟩,
  ⟨19840, 7, CommonBands.b19840k7⟩,
  ⟨19968, 7, CommonBands.b19968k7⟩,
  ⟨20096, 7, CommonBands.b20096k7⟩,
  ⟨20224, 7, CommonBands.b20224k7⟩,
  ⟨20352, 7, CommonBands.b20352k7⟩,
  ⟨20480, 7, CommonBands.b20480k7⟩,
  ⟨20608, 7, CommonBands.b20608k7⟩,
  ⟨20736, 7, CommonBands.b20736k7⟩,
  ⟨20864, 7, CommonBands.b20864k7⟩,
  ⟨20992, 7, CommonBands.b20992k7⟩,
  ⟨21120, 7, CommonBands.b21120k7⟩,
  ⟨21248, 7, CommonBands.b21248k7⟩,
  ⟨21376, 7, CommonBands.b21376k7⟩,
  ⟨21504, 7, CommonBands.b21504k7⟩,
  ⟨21632, 7, CommonBands.b21632k7⟩,
  ⟨21760, 7, CommonBands.b21760k7⟩,
  ⟨21888, 7, CommonBands.b21888k7⟩,
  ⟨22016, 7, CommonBands.b22016k7⟩,
  ⟨22144, 7, CommonBands.b22144k7⟩,
  ⟨22272, 7, CommonBands.b22272k7⟩,
  ⟨22400, 7, CommonBands.b22400k7⟩
]
private noncomputable def allB_4 : List R19Item := [
  ⟨22528, 7, CommonBands.b22528k7⟩,
  ⟨22656, 7, CommonBands.b22656k7⟩,
  ⟨22784, 7, CommonBands.b22784k7⟩,
  ⟨22912, 7, CommonBands.b22912k7⟩,
  ⟨23040, 7, CommonBands.b23040k7⟩,
  ⟨23168, 7, CommonBands.b23168k7⟩,
  ⟨23296, 7, CommonBands.b23296k7⟩,
  ⟨23424, 7, CommonBands.b23424k7⟩,
  ⟨23552, 7, CommonBands.b23552k7⟩,
  ⟨23680, 7, CommonBands.b23680k7⟩,
  ⟨23808, 7, CommonBands.b23808k7⟩,
  ⟨23936, 7, CommonBands.b23936k7⟩,
  ⟨24064, 7, CommonBands.b24064k7⟩,
  ⟨24192, 7, CommonBands.b24192k7⟩,
  ⟨24320, 7, CommonBands.b24320k7⟩,
  ⟨24448, 7, CommonBands.b24448k7⟩,
  ⟨24576, 7, CommonBands.b24576k7⟩,
  ⟨24704, 7, CommonBands.b24704k7⟩,
  ⟨24832, 7, CommonBands.b24832k7⟩,
  ⟨24960, 7, CommonBands.b24960k7⟩,
  ⟨25088, 7, CommonBands.b25088k7⟩,
  ⟨25216, 7, CommonBands.b25216k7⟩,
  ⟨25344, 7, CommonBands.b25344k7⟩,
  ⟨25472, 7, CommonBands.b25472k7⟩,
  ⟨25600, 7, CommonBands.b25600k7⟩,
  ⟨25728, 7, CommonBands.b25728k7⟩,
  ⟨25856, 7, CommonBands.b25856k7⟩,
  ⟨25984, 7, CommonBands.b25984k7⟩,
  ⟨26112, 7, CommonBands.b26112k7⟩,
  ⟨26240, 7, CommonBands.b26240k7⟩,
  ⟨26368, 7, CommonBands.b26368k7⟩,
  ⟨26496, 7, CommonBands.b26496k7⟩,
  ⟨26624, 7, CommonBands.b26624k7⟩,
  ⟨26752, 7, CommonBands.b26752k7⟩,
  ⟨26880, 7, CommonBands.b26880k7⟩,
  ⟨27008, 7, CommonBands.b27008k7⟩,
  ⟨27136, 7, CommonBands.b27136k7⟩,
  ⟨27264, 7, CommonBands.b27264k7⟩,
  ⟨27392, 7, CommonBands.b27392k7⟩,
  ⟨27520, 7, CommonBands.b27520k7⟩,
  ⟨27648, 7, CommonBands.b27648k7⟩,
  ⟨27776, 7, CommonBands.b27776k7⟩,
  ⟨27904, 7, CommonBands.b27904k7⟩,
  ⟨28032, 7, CommonBands.b28032k7⟩
]
private noncomputable def allB_5 : List R19Item := [
  ⟨28160, 7, CommonBands.b28160k7⟩,
  ⟨28288, 7, CommonBands.b28288k7⟩,
  ⟨28416, 7, CommonBands.b28416k7⟩,
  ⟨28544, 7, CommonBands.b28544k7⟩,
  ⟨28672, 7, CommonBands.b28672k7⟩,
  ⟨28800, 7, CommonBands.b28800k7⟩,
  ⟨28928, 7, CommonBands.b28928k7⟩,
  ⟨29056, 7, CommonBands.b29056k7⟩,
  ⟨29184, 7, CommonBands.b29184k7⟩,
  ⟨29312, 7, CommonBands.b29312k7⟩,
  ⟨29440, 7, CommonBands.b29440k7⟩,
  ⟨29568, 7, CommonBands.b29568k7⟩,
  ⟨29696, 7, CommonBands.b29696k7⟩,
  ⟨29824, 7, CommonBands.b29824k7⟩,
  ⟨29952, 7, CommonBands.b29952k7⟩,
  ⟨30080, 7, CommonBands.b30080k7⟩,
  ⟨30208, 7, CommonBands.b30208k7⟩,
  ⟨30336, 7, CommonBands.b30336k7⟩,
  ⟨30464, 7, CommonBands.b30464k7⟩,
  ⟨30592, 7, CommonBands.b30592k7⟩,
  ⟨30720, 7, CommonBands.b30720k7⟩,
  ⟨30848, 7, CommonBands.b30848k7⟩,
  ⟨30976, 7, CommonBands.b30976k7⟩,
  ⟨31104, 7, CommonBands.b31104k7⟩,
  ⟨31232, 7, CommonBands.b31232k7⟩,
  ⟨31360, 6, CommonBands.b31360k6⟩,
  ⟨31424, 6, CommonBands.b31424k6⟩,
  ⟨31488, 6, CommonBands.b31488k6⟩,
  ⟨31552, 6, CommonBands.b31552k6⟩,
  ⟨31616, 6, CommonBands.b31616k6⟩,
  ⟨31680, 6, CommonBands.b31680k6⟩,
  ⟨31744, 6, CommonBands.b31744k6⟩,
  ⟨31808, 6, CommonBands.b31808k6⟩,
  ⟨31872, 6, CommonBands.b31872k6⟩,
  ⟨31936, 6, CommonBands.b31936k6⟩,
  ⟨32000, 6, CommonBands.b32000k6⟩,
  ⟨32064, 6, CommonBands.b32064k6⟩,
  ⟨32128, 6, CommonBands.b32128k6⟩,
  ⟨32192, 6, CommonBands.b32192k6⟩,
  ⟨32256, 6, CommonBands.b32256k6⟩,
  ⟨32320, 6, CommonBands.b32320k6⟩,
  ⟨32384, 6, CommonBands.b32384k6⟩,
  ⟨32448, 6, CommonBands.b32448k6⟩,
  ⟨32512, 6, CommonBands.b32512k6⟩
]
private noncomputable def allB_6 : List R19Item := [
  ⟨32576, 6, CommonBands.b32576k6⟩,
  ⟨32640, 6, CommonBands.b32640k6⟩,
  ⟨32704, 6, CommonBands.b32704k6⟩,
  ⟨32768, 5, CommonBands.b32768k5⟩,
  ⟨32800, 5, CommonBands.b32800k5⟩,
  ⟨32832, 5, CommonBands.b32832k5⟩,
  ⟨32864, 5, CommonBands.b32864k5⟩,
  ⟨32896, 5, CommonBands.b32896k5⟩,
  ⟨32928, 5, CommonBands.b32928k5⟩,
  ⟨32960, 5, CommonBands.b32960k5⟩,
  ⟨32992, 5, CommonBands.b32992k5⟩,
  ⟨33024, 5, CommonBands.b33024k5⟩,
  ⟨33056, 5, CommonBands.b33056k5⟩,
  ⟨33088, 5, CommonBands.b33088k5⟩,
  ⟨33120, 5, CommonBands.b33120k5⟩,
  ⟨33152, 5, CommonBands.b33152k5⟩,
  ⟨33184, 5, CommonBands.b33184k5⟩,
  ⟨33216, 5, CommonBands.b33216k5⟩,
  ⟨33248, 5, CommonBands.b33248k5⟩,
  ⟨33280, 5, CommonBands.b33280k5⟩,
  ⟨33312, 5, CommonBands.b33312k5⟩,
  ⟨33344, 5, CommonBands.b33344k5⟩,
  ⟨33376, 5, CommonBands.b33376k5⟩,
  ⟨33408, 5, CommonBands.b33408k5⟩,
  ⟨33440, 5, CommonBands.b33440k5⟩,
  ⟨33472, 5, CommonBands.b33472k5⟩,
  ⟨33504, 5, CommonBands.b33504k5⟩,
  ⟨33536, 5, CommonBands.b33536k5⟩,
  ⟨33568, 5, CommonBands.b33568k5⟩,
  ⟨33600, 5, CommonBands.b33600k5⟩,
  ⟨33632, 5, CommonBands.b33632k5⟩,
  ⟨33664, 5, CommonBands.b33664k5⟩,
  ⟨33696, 5, CommonBands.b33696k5⟩,
  ⟨33728, 5, CommonBands.b33728k5⟩,
  ⟨33760, 5, CommonBands.b33760k5⟩,
  ⟨33792, 5, CommonBands.b33792k5⟩,
  ⟨33824, 5, CommonBands.b33824k5⟩,
  ⟨33856, 5, CommonBands.b33856k5⟩,
  ⟨33888, 5, CommonBands.b33888k5⟩,
  ⟨33920, 5, CommonBands.b33920k5⟩,
  ⟨33952, 5, CommonBands.b33952k5⟩,
  ⟨33984, 5, CommonBands.b33984k5⟩,
  ⟨34016, 5, CommonBands.b34016k5⟩,
  ⟨34048, 5, CommonBands.b34048k5⟩
]
private noncomputable def allB_7 : List R19Item := [
  ⟨34080, 5, CommonBands.b34080k5⟩,
  ⟨34112, 5, CommonBands.b34112k5⟩,
  ⟨34144, 5, CommonBands.b34144k5⟩,
  ⟨34176, 5, CommonBands.b34176k5⟩,
  ⟨34208, 4, CommonBands.b34208k4⟩,
  ⟨34224, 4, CommonBands.b34224k4⟩,
  ⟨34240, 4, CommonBands.b34240k4⟩,
  ⟨34256, 4, CommonBands.b34256k4⟩,
  ⟨34272, 4, CommonBands.b34272k4⟩,
  ⟨34288, 4, CommonBands.b34288k4⟩,
  ⟨34304, 4, CommonBands.b34304k4⟩,
  ⟨34320, 4, CommonBands.b34320k4⟩,
  ⟨34336, 4, CommonBands.b34336k4⟩,
  ⟨34352, 4, CommonBands.b34352k4⟩,
  ⟨34368, 4, CommonBands.b34368k4⟩,
  ⟨34384, 4, CommonBands.b34384k4⟩,
  ⟨34400, 4, CommonBands.b34400k4⟩,
  ⟨34416, 4, CommonBands.b34416k4⟩,
  ⟨34432, 4, CommonBands.b34432k4⟩,
  ⟨34448, 4, CommonBands.b34448k4⟩,
  ⟨34464, 4, CommonBands.b34464k4⟩,
  ⟨34480, 4, CommonBands.b34480k4⟩,
  ⟨34496, 4, CommonBands.b34496k4⟩,
  ⟨34512, 4, CommonBands.b34512k4⟩,
  ⟨34528, 4, CommonBands.b34528k4⟩,
  ⟨34544, 4, CommonBands.b34544k4⟩,
  ⟨34560, 4, CommonBands.b34560k4⟩,
  ⟨34576, 4, CommonBands.b34576k4⟩,
  ⟨34592, 4, CommonBands.b34592k4⟩,
  ⟨34608, 4, CommonBands.b34608k4⟩,
  ⟨34624, 4, CommonBands.b34624k4⟩,
  ⟨34640, 4, CommonBands.b34640k4⟩,
  ⟨34656, 4, CommonBands.b34656k4⟩,
  ⟨34672, 4, CommonBands.b34672k4⟩,
  ⟨34688, 4, CommonBands.b34688k4⟩,
  ⟨34704, 4, CommonBands.b34704k4⟩,
  ⟨34720, 4, CommonBands.b34720k4⟩,
  ⟨34736, 2, CommonBands.b34736k2⟩
]
noncomputable def allB : List R19Item := allB_0 ++ allB_1 ++ allB_2 ++ allB_3 ++ allB_4 ++ allB_5 ++ allB_6 ++ allB_7

private noncomputable def allHB_0 : List R18Item := [
  ⟨0, 7, CommonBands.hb0k7⟩,
  ⟨128, 7, CommonBands.hb128k7⟩,
  ⟨256, 7, CommonBands.hb256k7⟩,
  ⟨384, 7, CommonBands.hb384k7⟩,
  ⟨512, 7, CommonBands.hb512k7⟩,
  ⟨640, 7, CommonBands.hb640k7⟩,
  ⟨768, 7, CommonBands.hb768k7⟩,
  ⟨896, 7, CommonBands.hb896k7⟩,
  ⟨1024, 7, CommonBands.hb1024k7⟩,
  ⟨1152, 7, CommonBands.hb1152k7⟩,
  ⟨1280, 7, CommonBands.hb1280k7⟩,
  ⟨1408, 7, CommonBands.hb1408k7⟩,
  ⟨1536, 7, CommonBands.hb1536k7⟩,
  ⟨1664, 7, CommonBands.hb1664k7⟩,
  ⟨1792, 7, CommonBands.hb1792k7⟩,
  ⟨1920, 7, CommonBands.hb1920k7⟩,
  ⟨2048, 7, CommonBands.hb2048k7⟩,
  ⟨2176, 7, CommonBands.hb2176k7⟩,
  ⟨2304, 7, CommonBands.hb2304k7⟩,
  ⟨2432, 7, CommonBands.hb2432k7⟩,
  ⟨2560, 7, CommonBands.hb2560k7⟩,
  ⟨2688, 7, CommonBands.hb2688k7⟩,
  ⟨2816, 7, CommonBands.hb2816k7⟩,
  ⟨2944, 7, CommonBands.hb2944k7⟩,
  ⟨3072, 7, CommonBands.hb3072k7⟩,
  ⟨3200, 7, CommonBands.hb3200k7⟩,
  ⟨3328, 7, CommonBands.hb3328k7⟩,
  ⟨3456, 7, CommonBands.hb3456k7⟩,
  ⟨3584, 7, CommonBands.hb3584k7⟩,
  ⟨3712, 7, CommonBands.hb3712k7⟩,
  ⟨3840, 7, CommonBands.hb3840k7⟩,
  ⟨3968, 7, CommonBands.hb3968k7⟩,
  ⟨4096, 7, CommonBands.hb4096k7⟩,
  ⟨4224, 7, CommonBands.hb4224k7⟩,
  ⟨4352, 7, CommonBands.hb4352k7⟩,
  ⟨4480, 7, CommonBands.hb4480k7⟩,
  ⟨4608, 7, CommonBands.hb4608k7⟩,
  ⟨4736, 7, CommonBands.hb4736k7⟩,
  ⟨4864, 7, CommonBands.hb4864k7⟩,
  ⟨4992, 7, CommonBands.hb4992k7⟩,
  ⟨5120, 7, CommonBands.hb5120k7⟩,
  ⟨5248, 7, CommonBands.hb5248k7⟩,
  ⟨5376, 7, CommonBands.hb5376k7⟩,
  ⟨5504, 7, CommonBands.hb5504k7⟩
]
private noncomputable def allHB_1 : List R18Item := [
  ⟨5632, 7, CommonBands.hb5632k7⟩,
  ⟨5760, 7, CommonBands.hb5760k7⟩,
  ⟨5888, 7, CommonBands.hb5888k7⟩,
  ⟨6016, 7, CommonBands.hb6016k7⟩,
  ⟨6144, 7, CommonBands.hb6144k7⟩,
  ⟨6272, 7, CommonBands.hb6272k7⟩,
  ⟨6400, 7, CommonBands.hb6400k7⟩,
  ⟨6528, 7, CommonBands.hb6528k7⟩,
  ⟨6656, 7, CommonBands.hb6656k7⟩,
  ⟨6784, 7, CommonBands.hb6784k7⟩,
  ⟨6912, 7, CommonBands.hb6912k7⟩,
  ⟨7040, 7, CommonBands.hb7040k7⟩,
  ⟨7168, 7, CommonBands.hb7168k7⟩,
  ⟨7296, 7, CommonBands.hb7296k7⟩,
  ⟨7424, 7, CommonBands.hb7424k7⟩,
  ⟨7552, 7, CommonBands.hb7552k7⟩,
  ⟨7680, 7, CommonBands.hb7680k7⟩,
  ⟨7808, 7, CommonBands.hb7808k7⟩,
  ⟨7936, 7, CommonBands.hb7936k7⟩,
  ⟨8064, 7, CommonBands.hb8064k7⟩,
  ⟨8192, 7, CommonBands.hb8192k7⟩,
  ⟨8320, 7, CommonBands.hb8320k7⟩,
  ⟨8448, 7, CommonBands.hb8448k7⟩,
  ⟨8576, 7, CommonBands.hb8576k7⟩,
  ⟨8704, 7, CommonBands.hb8704k7⟩,
  ⟨8832, 7, CommonBands.hb8832k7⟩,
  ⟨8960, 7, CommonBands.hb8960k7⟩,
  ⟨9088, 7, CommonBands.hb9088k7⟩,
  ⟨9216, 7, CommonBands.hb9216k7⟩,
  ⟨9344, 7, CommonBands.hb9344k7⟩,
  ⟨9472, 7, CommonBands.hb9472k7⟩,
  ⟨9600, 7, CommonBands.hb9600k7⟩,
  ⟨9728, 7, CommonBands.hb9728k7⟩,
  ⟨9856, 7, CommonBands.hb9856k7⟩,
  ⟨9984, 7, CommonBands.hb9984k7⟩,
  ⟨10112, 7, CommonBands.hb10112k7⟩,
  ⟨10240, 7, CommonBands.hb10240k7⟩,
  ⟨10368, 7, CommonBands.hb10368k7⟩,
  ⟨10496, 7, CommonBands.hb10496k7⟩,
  ⟨10624, 7, CommonBands.hb10624k7⟩,
  ⟨10752, 7, CommonBands.hb10752k7⟩,
  ⟨10880, 7, CommonBands.hb10880k7⟩,
  ⟨11008, 7, CommonBands.hb11008k7⟩,
  ⟨11136, 7, CommonBands.hb11136k7⟩
]
private noncomputable def allHB_2 : List R18Item := [
  ⟨11264, 7, CommonBands.hb11264k7⟩,
  ⟨11392, 7, CommonBands.hb11392k7⟩,
  ⟨11520, 7, CommonBands.hb11520k7⟩,
  ⟨11648, 7, CommonBands.hb11648k7⟩,
  ⟨11776, 7, CommonBands.hb11776k7⟩,
  ⟨11904, 7, CommonBands.hb11904k7⟩,
  ⟨12032, 7, CommonBands.hb12032k7⟩,
  ⟨12160, 7, CommonBands.hb12160k7⟩,
  ⟨12288, 7, CommonBands.hb12288k7⟩,
  ⟨12416, 7, CommonBands.hb12416k7⟩,
  ⟨12544, 7, CommonBands.hb12544k7⟩,
  ⟨12672, 7, CommonBands.hb12672k7⟩,
  ⟨12800, 7, CommonBands.hb12800k7⟩,
  ⟨12928, 7, CommonBands.hb12928k7⟩,
  ⟨13056, 7, CommonBands.hb13056k7⟩,
  ⟨13184, 7, CommonBands.hb13184k7⟩,
  ⟨13312, 7, CommonBands.hb13312k7⟩,
  ⟨13440, 7, CommonBands.hb13440k7⟩,
  ⟨13568, 7, CommonBands.hb13568k7⟩,
  ⟨13696, 7, CommonBands.hb13696k7⟩,
  ⟨13824, 7, CommonBands.hb13824k7⟩,
  ⟨13952, 7, CommonBands.hb13952k7⟩,
  ⟨14080, 7, CommonBands.hb14080k7⟩,
  ⟨14208, 7, CommonBands.hb14208k7⟩,
  ⟨14336, 7, CommonBands.hb14336k7⟩,
  ⟨14464, 7, CommonBands.hb14464k7⟩,
  ⟨14592, 7, CommonBands.hb14592k7⟩,
  ⟨14720, 7, CommonBands.hb14720k7⟩,
  ⟨14848, 7, CommonBands.hb14848k7⟩,
  ⟨14976, 7, CommonBands.hb14976k7⟩,
  ⟨15104, 7, CommonBands.hb15104k7⟩,
  ⟨15232, 7, CommonBands.hb15232k7⟩,
  ⟨15360, 7, CommonBands.hb15360k7⟩,
  ⟨15488, 7, CommonBands.hb15488k7⟩,
  ⟨15616, 7, CommonBands.hb15616k7⟩,
  ⟨15744, 7, CommonBands.hb15744k7⟩,
  ⟨15872, 7, CommonBands.hb15872k7⟩,
  ⟨16000, 7, CommonBands.hb16000k7⟩,
  ⟨16128, 7, CommonBands.hb16128k7⟩,
  ⟨16256, 7, CommonBands.hb16256k7⟩,
  ⟨16384, 7, CommonBands.hb16384k7⟩,
  ⟨16512, 7, CommonBands.hb16512k7⟩,
  ⟨16640, 7, CommonBands.hb16640k7⟩,
  ⟨16768, 7, CommonBands.hb16768k7⟩
]
private noncomputable def allHB_3 : List R18Item := [
  ⟨16896, 7, CommonBands.hb16896k7⟩,
  ⟨17024, 7, CommonBands.hb17024k7⟩,
  ⟨17152, 7, CommonBands.hb17152k7⟩,
  ⟨17280, 7, CommonBands.hb17280k7⟩,
  ⟨17408, 7, CommonBands.hb17408k7⟩,
  ⟨17536, 7, CommonBands.hb17536k7⟩,
  ⟨17664, 7, CommonBands.hb17664k7⟩,
  ⟨17792, 7, CommonBands.hb17792k7⟩,
  ⟨17920, 7, CommonBands.hb17920k7⟩,
  ⟨18048, 7, CommonBands.hb18048k7⟩,
  ⟨18176, 7, CommonBands.hb18176k7⟩,
  ⟨18304, 7, CommonBands.hb18304k7⟩,
  ⟨18432, 7, CommonBands.hb18432k7⟩,
  ⟨18560, 7, CommonBands.hb18560k7⟩,
  ⟨18688, 7, CommonBands.hb18688k7⟩,
  ⟨18816, 7, CommonBands.hb18816k7⟩,
  ⟨18944, 7, CommonBands.hb18944k7⟩,
  ⟨19072, 7, CommonBands.hb19072k7⟩,
  ⟨19200, 7, CommonBands.hb19200k7⟩,
  ⟨19328, 7, CommonBands.hb19328k7⟩,
  ⟨19456, 7, CommonBands.hb19456k7⟩,
  ⟨19584, 7, CommonBands.hb19584k7⟩,
  ⟨19712, 7, CommonBands.hb19712k7⟩,
  ⟨19840, 7, CommonBands.hb19840k7⟩,
  ⟨19968, 7, CommonBands.hb19968k7⟩,
  ⟨20096, 7, CommonBands.hb20096k7⟩,
  ⟨20224, 7, CommonBands.hb20224k7⟩,
  ⟨20352, 7, CommonBands.hb20352k7⟩,
  ⟨20480, 7, CommonBands.hb20480k7⟩,
  ⟨20608, 7, CommonBands.hb20608k7⟩,
  ⟨20736, 7, CommonBands.hb20736k7⟩,
  ⟨20864, 7, CommonBands.hb20864k7⟩,
  ⟨20992, 7, CommonBands.hb20992k7⟩,
  ⟨21120, 7, CommonBands.hb21120k7⟩,
  ⟨21248, 7, CommonBands.hb21248k7⟩,
  ⟨21376, 7, CommonBands.hb21376k7⟩,
  ⟨21504, 7, CommonBands.hb21504k7⟩,
  ⟨21632, 7, CommonBands.hb21632k7⟩,
  ⟨21760, 7, CommonBands.hb21760k7⟩,
  ⟨21888, 7, CommonBands.hb21888k7⟩,
  ⟨22016, 7, CommonBands.hb22016k7⟩,
  ⟨22144, 7, CommonBands.hb22144k7⟩,
  ⟨22272, 7, CommonBands.hb22272k7⟩,
  ⟨22400, 7, CommonBands.hb22400k7⟩
]
private noncomputable def allHB_4 : List R18Item := [
  ⟨22528, 7, CommonBands.hb22528k7⟩,
  ⟨22656, 7, CommonBands.hb22656k7⟩,
  ⟨22784, 7, CommonBands.hb22784k7⟩,
  ⟨22912, 7, CommonBands.hb22912k7⟩,
  ⟨23040, 7, CommonBands.hb23040k7⟩,
  ⟨23168, 7, CommonBands.hb23168k7⟩,
  ⟨23296, 7, CommonBands.hb23296k7⟩,
  ⟨23424, 7, CommonBands.hb23424k7⟩,
  ⟨23552, 7, CommonBands.hb23552k7⟩,
  ⟨23680, 7, CommonBands.hb23680k7⟩,
  ⟨23808, 7, CommonBands.hb23808k7⟩,
  ⟨23936, 7, CommonBands.hb23936k7⟩,
  ⟨24064, 7, CommonBands.hb24064k7⟩,
  ⟨24192, 7, CommonBands.hb24192k7⟩,
  ⟨24320, 7, CommonBands.hb24320k7⟩,
  ⟨24448, 7, CommonBands.hb24448k7⟩,
  ⟨24576, 7, CommonBands.hb24576k7⟩,
  ⟨24704, 7, CommonBands.hb24704k7⟩,
  ⟨24832, 7, CommonBands.hb24832k7⟩,
  ⟨24960, 7, CommonBands.hb24960k7⟩,
  ⟨25088, 7, CommonBands.hb25088k7⟩,
  ⟨25216, 7, CommonBands.hb25216k7⟩,
  ⟨25344, 7, CommonBands.hb25344k7⟩,
  ⟨25472, 7, CommonBands.hb25472k7⟩,
  ⟨25600, 7, CommonBands.hb25600k7⟩,
  ⟨25728, 7, CommonBands.hb25728k7⟩,
  ⟨25856, 7, CommonBands.hb25856k7⟩,
  ⟨25984, 7, CommonBands.hb25984k7⟩,
  ⟨26112, 7, CommonBands.hb26112k7⟩,
  ⟨26240, 7, CommonBands.hb26240k7⟩,
  ⟨26368, 7, CommonBands.hb26368k7⟩,
  ⟨26496, 7, CommonBands.hb26496k7⟩,
  ⟨26624, 7, CommonBands.hb26624k7⟩,
  ⟨26752, 7, CommonBands.hb26752k7⟩,
  ⟨26880, 7, CommonBands.hb26880k7⟩,
  ⟨27008, 7, CommonBands.hb27008k7⟩,
  ⟨27136, 7, CommonBands.hb27136k7⟩,
  ⟨27264, 7, CommonBands.hb27264k7⟩,
  ⟨27392, 7, CommonBands.hb27392k7⟩,
  ⟨27520, 7, CommonBands.hb27520k7⟩,
  ⟨27648, 7, CommonBands.hb27648k7⟩,
  ⟨27776, 7, CommonBands.hb27776k7⟩,
  ⟨27904, 7, CommonBands.hb27904k7⟩,
  ⟨28032, 7, CommonBands.hb28032k7⟩
]
private noncomputable def allHB_5 : List R18Item := [
  ⟨28160, 7, CommonBands.hb28160k7⟩,
  ⟨28288, 7, CommonBands.hb28288k7⟩,
  ⟨28416, 7, CommonBands.hb28416k7⟩,
  ⟨28544, 7, CommonBands.hb28544k7⟩,
  ⟨28672, 7, CommonBands.hb28672k7⟩,
  ⟨28800, 7, CommonBands.hb28800k7⟩,
  ⟨28928, 7, CommonBands.hb28928k7⟩,
  ⟨29056, 7, CommonBands.hb29056k7⟩,
  ⟨29184, 7, CommonBands.hb29184k7⟩,
  ⟨29312, 7, CommonBands.hb29312k7⟩,
  ⟨29440, 7, CommonBands.hb29440k7⟩,
  ⟨29568, 7, CommonBands.hb29568k7⟩,
  ⟨29696, 7, CommonBands.hb29696k7⟩,
  ⟨29824, 7, CommonBands.hb29824k7⟩,
  ⟨29952, 7, CommonBands.hb29952k7⟩,
  ⟨30080, 7, CommonBands.hb30080k7⟩,
  ⟨30208, 7, CommonBands.hb30208k7⟩,
  ⟨30336, 7, CommonBands.hb30336k7⟩,
  ⟨30464, 7, CommonBands.hb30464k7⟩,
  ⟨30592, 7, CommonBands.hb30592k7⟩,
  ⟨30720, 7, CommonBands.hb30720k7⟩,
  ⟨30848, 7, CommonBands.hb30848k7⟩,
  ⟨30976, 7, CommonBands.hb30976k7⟩,
  ⟨31104, 7, CommonBands.hb31104k7⟩,
  ⟨31232, 7, CommonBands.hb31232k7⟩,
  ⟨31360, 6, CommonBands.hb31360k6⟩,
  ⟨31424, 6, CommonBands.hb31424k6⟩,
  ⟨31488, 6, CommonBands.hb31488k6⟩,
  ⟨31552, 6, CommonBands.hb31552k6⟩,
  ⟨31616, 6, CommonBands.hb31616k6⟩,
  ⟨31680, 6, CommonBands.hb31680k6⟩,
  ⟨31744, 6, CommonBands.hb31744k6⟩,
  ⟨31808, 6, CommonBands.hb31808k6⟩,
  ⟨31872, 6, CommonBands.hb31872k6⟩,
  ⟨31936, 6, CommonBands.hb31936k6⟩,
  ⟨32000, 6, CommonBands.hb32000k6⟩,
  ⟨32064, 6, CommonBands.hb32064k6⟩,
  ⟨32128, 6, CommonBands.hb32128k6⟩,
  ⟨32192, 6, CommonBands.hb32192k6⟩,
  ⟨32256, 6, CommonBands.hb32256k6⟩,
  ⟨32320, 6, CommonBands.hb32320k6⟩,
  ⟨32384, 6, CommonBands.hb32384k6⟩,
  ⟨32448, 6, CommonBands.hb32448k6⟩,
  ⟨32512, 6, CommonBands.hb32512k6⟩
]
private noncomputable def allHB_6 : List R18Item := [
  ⟨32576, 6, CommonBands.hb32576k6⟩,
  ⟨32640, 6, CommonBands.hb32640k6⟩,
  ⟨32704, 6, CommonBands.hb32704k6⟩,
  ⟨32768, 5, CommonBands.hb32768k5⟩,
  ⟨32800, 5, CommonBands.hb32800k5⟩,
  ⟨32832, 5, CommonBands.hb32832k5⟩,
  ⟨32864, 5, CommonBands.hb32864k5⟩,
  ⟨32896, 5, CommonBands.hb32896k5⟩,
  ⟨32928, 5, CommonBands.hb32928k5⟩,
  ⟨32960, 5, CommonBands.hb32960k5⟩,
  ⟨32992, 5, CommonBands.hb32992k5⟩,
  ⟨33024, 5, CommonBands.hb33024k5⟩,
  ⟨33056, 5, CommonBands.hb33056k5⟩,
  ⟨33088, 5, CommonBands.hb33088k5⟩,
  ⟨33120, 5, CommonBands.hb33120k5⟩,
  ⟨33152, 5, CommonBands.hb33152k5⟩,
  ⟨33184, 5, CommonBands.hb33184k5⟩,
  ⟨33216, 5, CommonBands.hb33216k5⟩,
  ⟨33248, 5, CommonBands.hb33248k5⟩,
  ⟨33280, 5, CommonBands.hb33280k5⟩,
  ⟨33312, 5, CommonBands.hb33312k5⟩,
  ⟨33344, 5, CommonBands.hb33344k5⟩,
  ⟨33376, 5, CommonBands.hb33376k5⟩,
  ⟨33408, 5, CommonBands.hb33408k5⟩,
  ⟨33440, 5, CommonBands.hb33440k5⟩,
  ⟨33472, 5, CommonBands.hb33472k5⟩,
  ⟨33504, 5, CommonBands.hb33504k5⟩,
  ⟨33536, 5, CommonBands.hb33536k5⟩,
  ⟨33568, 5, CommonBands.hb33568k5⟩,
  ⟨33600, 5, CommonBands.hb33600k5⟩,
  ⟨33632, 5, CommonBands.hb33632k5⟩,
  ⟨33664, 5, CommonBands.hb33664k5⟩,
  ⟨33696, 5, CommonBands.hb33696k5⟩,
  ⟨33728, 5, CommonBands.hb33728k5⟩,
  ⟨33760, 5, CommonBands.hb33760k5⟩,
  ⟨33792, 5, CommonBands.hb33792k5⟩,
  ⟨33824, 5, CommonBands.hb33824k5⟩,
  ⟨33856, 5, CommonBands.hb33856k5⟩,
  ⟨33888, 5, CommonBands.hb33888k5⟩,
  ⟨33920, 5, CommonBands.hb33920k5⟩,
  ⟨33952, 5, CommonBands.hb33952k5⟩,
  ⟨33984, 5, CommonBands.hb33984k5⟩,
  ⟨34016, 5, CommonBands.hb34016k5⟩,
  ⟨34048, 5, CommonBands.hb34048k5⟩
]
private noncomputable def allHB_7 : List R18Item := [
  ⟨34080, 5, CommonBands.hb34080k5⟩,
  ⟨34112, 5, CommonBands.hb34112k5⟩,
  ⟨34144, 5, CommonBands.hb34144k5⟩,
  ⟨34176, 5, CommonBands.hb34176k5⟩,
  ⟨34208, 4, CommonBands.hb34208k4⟩,
  ⟨34224, 4, CommonBands.hb34224k4⟩,
  ⟨34240, 4, CommonBands.hb34240k4⟩,
  ⟨34256, 4, CommonBands.hb34256k4⟩,
  ⟨34272, 4, CommonBands.hb34272k4⟩,
  ⟨34288, 4, CommonBands.hb34288k4⟩,
  ⟨34304, 4, CommonBands.hb34304k4⟩,
  ⟨34320, 4, CommonBands.hb34320k4⟩,
  ⟨34336, 4, CommonBands.hb34336k4⟩,
  ⟨34352, 4, CommonBands.hb34352k4⟩,
  ⟨34368, 4, CommonBands.hb34368k4⟩,
  ⟨34384, 4, CommonBands.hb34384k4⟩,
  ⟨34400, 4, CommonBands.hb34400k4⟩,
  ⟨34416, 4, CommonBands.hb34416k4⟩,
  ⟨34432, 4, CommonBands.hb34432k4⟩,
  ⟨34448, 4, CommonBands.hb34448k4⟩,
  ⟨34464, 4, CommonBands.hb34464k4⟩,
  ⟨34480, 4, CommonBands.hb34480k4⟩,
  ⟨34496, 4, CommonBands.hb34496k4⟩,
  ⟨34512, 4, CommonBands.hb34512k4⟩,
  ⟨34528, 4, CommonBands.hb34528k4⟩,
  ⟨34544, 4, CommonBands.hb34544k4⟩,
  ⟨34560, 4, CommonBands.hb34560k4⟩,
  ⟨34576, 4, CommonBands.hb34576k4⟩,
  ⟨34592, 4, CommonBands.hb34592k4⟩,
  ⟨34608, 4, CommonBands.hb34608k4⟩,
  ⟨34624, 4, CommonBands.hb34624k4⟩,
  ⟨34640, 4, CommonBands.hb34640k4⟩,
  ⟨34656, 4, CommonBands.hb34656k4⟩,
  ⟨34672, 4, CommonBands.hb34672k4⟩,
  ⟨34688, 4, CommonBands.hb34688k4⟩,
  ⟨34704, 4, CommonBands.hb34704k4⟩,
  ⟨34720, 4, CommonBands.hb34720k4⟩,
  ⟨34736, 2, CommonBands.hb34736k2⟩
]
noncomputable def allHB : List R18Item := allHB_0 ++ allHB_1 ++ allHB_2 ++ allHB_3 ++ allHB_4 ++ allHB_5 ++ allHB_6 ++ allHB_7

private noncomputable def allUB_0 : List R17Item := [
  ⟨0, 7, CommonBands.ub0k7⟩,
  ⟨128, 7, CommonBands.ub128k7⟩,
  ⟨256, 7, CommonBands.ub256k7⟩,
  ⟨384, 7, CommonBands.ub384k7⟩,
  ⟨512, 7, CommonBands.ub512k7⟩,
  ⟨640, 7, CommonBands.ub640k7⟩,
  ⟨768, 7, CommonBands.ub768k7⟩,
  ⟨896, 7, CommonBands.ub896k7⟩,
  ⟨1024, 7, CommonBands.ub1024k7⟩,
  ⟨1152, 7, CommonBands.ub1152k7⟩,
  ⟨1280, 7, CommonBands.ub1280k7⟩,
  ⟨1408, 7, CommonBands.ub1408k7⟩,
  ⟨1536, 7, CommonBands.ub1536k7⟩,
  ⟨1664, 7, CommonBands.ub1664k7⟩,
  ⟨1792, 7, CommonBands.ub1792k7⟩,
  ⟨1920, 7, CommonBands.ub1920k7⟩,
  ⟨2048, 7, CommonBands.ub2048k7⟩,
  ⟨2176, 7, CommonBands.ub2176k7⟩,
  ⟨2304, 7, CommonBands.ub2304k7⟩,
  ⟨2432, 7, CommonBands.ub2432k7⟩,
  ⟨2560, 7, CommonBands.ub2560k7⟩,
  ⟨2688, 7, CommonBands.ub2688k7⟩,
  ⟨2816, 7, CommonBands.ub2816k7⟩,
  ⟨2944, 7, CommonBands.ub2944k7⟩,
  ⟨3072, 7, CommonBands.ub3072k7⟩,
  ⟨3200, 7, CommonBands.ub3200k7⟩,
  ⟨3328, 7, CommonBands.ub3328k7⟩,
  ⟨3456, 7, CommonBands.ub3456k7⟩,
  ⟨3584, 7, CommonBands.ub3584k7⟩,
  ⟨3712, 7, CommonBands.ub3712k7⟩,
  ⟨3840, 7, CommonBands.ub3840k7⟩,
  ⟨3968, 7, CommonBands.ub3968k7⟩,
  ⟨4096, 7, CommonBands.ub4096k7⟩,
  ⟨4224, 7, CommonBands.ub4224k7⟩,
  ⟨4352, 7, CommonBands.ub4352k7⟩,
  ⟨4480, 7, CommonBands.ub4480k7⟩,
  ⟨4608, 7, CommonBands.ub4608k7⟩,
  ⟨4736, 7, CommonBands.ub4736k7⟩,
  ⟨4864, 7, CommonBands.ub4864k7⟩,
  ⟨4992, 7, CommonBands.ub4992k7⟩,
  ⟨5120, 7, CommonBands.ub5120k7⟩,
  ⟨5248, 7, CommonBands.ub5248k7⟩,
  ⟨5376, 7, CommonBands.ub5376k7⟩,
  ⟨5504, 7, CommonBands.ub5504k7⟩
]
private noncomputable def allUB_1 : List R17Item := [
  ⟨5632, 7, CommonBands.ub5632k7⟩,
  ⟨5760, 7, CommonBands.ub5760k7⟩,
  ⟨5888, 7, CommonBands.ub5888k7⟩,
  ⟨6016, 7, CommonBands.ub6016k7⟩,
  ⟨6144, 7, CommonBands.ub6144k7⟩,
  ⟨6272, 7, CommonBands.ub6272k7⟩,
  ⟨6400, 7, CommonBands.ub6400k7⟩,
  ⟨6528, 7, CommonBands.ub6528k7⟩,
  ⟨6656, 7, CommonBands.ub6656k7⟩,
  ⟨6784, 7, CommonBands.ub6784k7⟩,
  ⟨6912, 7, CommonBands.ub6912k7⟩,
  ⟨7040, 7, CommonBands.ub7040k7⟩,
  ⟨7168, 7, CommonBands.ub7168k7⟩,
  ⟨7296, 7, CommonBands.ub7296k7⟩,
  ⟨7424, 7, CommonBands.ub7424k7⟩,
  ⟨7552, 7, CommonBands.ub7552k7⟩,
  ⟨7680, 7, CommonBands.ub7680k7⟩,
  ⟨7808, 7, CommonBands.ub7808k7⟩,
  ⟨7936, 7, CommonBands.ub7936k7⟩,
  ⟨8064, 7, CommonBands.ub8064k7⟩,
  ⟨8192, 7, CommonBands.ub8192k7⟩,
  ⟨8320, 7, CommonBands.ub8320k7⟩,
  ⟨8448, 7, CommonBands.ub8448k7⟩,
  ⟨8576, 7, CommonBands.ub8576k7⟩,
  ⟨8704, 7, CommonBands.ub8704k7⟩,
  ⟨8832, 7, CommonBands.ub8832k7⟩,
  ⟨8960, 7, CommonBands.ub8960k7⟩,
  ⟨9088, 7, CommonBands.ub9088k7⟩,
  ⟨9216, 7, CommonBands.ub9216k7⟩,
  ⟨9344, 7, CommonBands.ub9344k7⟩,
  ⟨9472, 7, CommonBands.ub9472k7⟩,
  ⟨9600, 7, CommonBands.ub9600k7⟩,
  ⟨9728, 7, CommonBands.ub9728k7⟩,
  ⟨9856, 7, CommonBands.ub9856k7⟩,
  ⟨9984, 7, CommonBands.ub9984k7⟩,
  ⟨10112, 7, CommonBands.ub10112k7⟩,
  ⟨10240, 7, CommonBands.ub10240k7⟩,
  ⟨10368, 7, CommonBands.ub10368k7⟩,
  ⟨10496, 7, CommonBands.ub10496k7⟩,
  ⟨10624, 7, CommonBands.ub10624k7⟩,
  ⟨10752, 7, CommonBands.ub10752k7⟩,
  ⟨10880, 7, CommonBands.ub10880k7⟩,
  ⟨11008, 7, CommonBands.ub11008k7⟩,
  ⟨11136, 7, CommonBands.ub11136k7⟩
]
private noncomputable def allUB_2 : List R17Item := [
  ⟨11264, 7, CommonBands.ub11264k7⟩,
  ⟨11392, 7, CommonBands.ub11392k7⟩,
  ⟨11520, 7, CommonBands.ub11520k7⟩,
  ⟨11648, 7, CommonBands.ub11648k7⟩,
  ⟨11776, 7, CommonBands.ub11776k7⟩,
  ⟨11904, 7, CommonBands.ub11904k7⟩,
  ⟨12032, 7, CommonBands.ub12032k7⟩,
  ⟨12160, 7, CommonBands.ub12160k7⟩,
  ⟨12288, 7, CommonBands.ub12288k7⟩,
  ⟨12416, 7, CommonBands.ub12416k7⟩,
  ⟨12544, 7, CommonBands.ub12544k7⟩,
  ⟨12672, 7, CommonBands.ub12672k7⟩,
  ⟨12800, 7, CommonBands.ub12800k7⟩,
  ⟨12928, 7, CommonBands.ub12928k7⟩,
  ⟨13056, 7, CommonBands.ub13056k7⟩,
  ⟨13184, 7, CommonBands.ub13184k7⟩,
  ⟨13312, 7, CommonBands.ub13312k7⟩,
  ⟨13440, 7, CommonBands.ub13440k7⟩,
  ⟨13568, 7, CommonBands.ub13568k7⟩,
  ⟨13696, 7, CommonBands.ub13696k7⟩,
  ⟨13824, 7, CommonBands.ub13824k7⟩,
  ⟨13952, 7, CommonBands.ub13952k7⟩,
  ⟨14080, 7, CommonBands.ub14080k7⟩,
  ⟨14208, 7, CommonBands.ub14208k7⟩,
  ⟨14336, 7, CommonBands.ub14336k7⟩,
  ⟨14464, 7, CommonBands.ub14464k7⟩,
  ⟨14592, 7, CommonBands.ub14592k7⟩,
  ⟨14720, 7, CommonBands.ub14720k7⟩,
  ⟨14848, 7, CommonBands.ub14848k7⟩,
  ⟨14976, 7, CommonBands.ub14976k7⟩,
  ⟨15104, 7, CommonBands.ub15104k7⟩,
  ⟨15232, 7, CommonBands.ub15232k7⟩,
  ⟨15360, 7, CommonBands.ub15360k7⟩,
  ⟨15488, 7, CommonBands.ub15488k7⟩,
  ⟨15616, 7, CommonBands.ub15616k7⟩,
  ⟨15744, 7, CommonBands.ub15744k7⟩,
  ⟨15872, 7, CommonBands.ub15872k7⟩,
  ⟨16000, 7, CommonBands.ub16000k7⟩,
  ⟨16128, 7, CommonBands.ub16128k7⟩,
  ⟨16256, 7, CommonBands.ub16256k7⟩,
  ⟨16384, 7, CommonBands.ub16384k7⟩,
  ⟨16512, 7, CommonBands.ub16512k7⟩,
  ⟨16640, 7, CommonBands.ub16640k7⟩,
  ⟨16768, 7, CommonBands.ub16768k7⟩
]
private noncomputable def allUB_3 : List R17Item := [
  ⟨16896, 7, CommonBands.ub16896k7⟩,
  ⟨17024, 7, CommonBands.ub17024k7⟩,
  ⟨17152, 7, CommonBands.ub17152k7⟩,
  ⟨17280, 7, CommonBands.ub17280k7⟩,
  ⟨17408, 7, CommonBands.ub17408k7⟩,
  ⟨17536, 7, CommonBands.ub17536k7⟩,
  ⟨17664, 7, CommonBands.ub17664k7⟩,
  ⟨17792, 7, CommonBands.ub17792k7⟩,
  ⟨17920, 7, CommonBands.ub17920k7⟩,
  ⟨18048, 7, CommonBands.ub18048k7⟩,
  ⟨18176, 7, CommonBands.ub18176k7⟩,
  ⟨18304, 7, CommonBands.ub18304k7⟩,
  ⟨18432, 7, CommonBands.ub18432k7⟩,
  ⟨18560, 7, CommonBands.ub18560k7⟩,
  ⟨18688, 7, CommonBands.ub18688k7⟩,
  ⟨18816, 7, CommonBands.ub18816k7⟩,
  ⟨18944, 7, CommonBands.ub18944k7⟩,
  ⟨19072, 7, CommonBands.ub19072k7⟩,
  ⟨19200, 7, CommonBands.ub19200k7⟩,
  ⟨19328, 7, CommonBands.ub19328k7⟩,
  ⟨19456, 7, CommonBands.ub19456k7⟩,
  ⟨19584, 7, CommonBands.ub19584k7⟩,
  ⟨19712, 7, CommonBands.ub19712k7⟩,
  ⟨19840, 7, CommonBands.ub19840k7⟩,
  ⟨19968, 7, CommonBands.ub19968k7⟩,
  ⟨20096, 7, CommonBands.ub20096k7⟩,
  ⟨20224, 7, CommonBands.ub20224k7⟩,
  ⟨20352, 7, CommonBands.ub20352k7⟩,
  ⟨20480, 7, CommonBands.ub20480k7⟩,
  ⟨20608, 7, CommonBands.ub20608k7⟩,
  ⟨20736, 7, CommonBands.ub20736k7⟩,
  ⟨20864, 7, CommonBands.ub20864k7⟩,
  ⟨20992, 7, CommonBands.ub20992k7⟩,
  ⟨21120, 7, CommonBands.ub21120k7⟩,
  ⟨21248, 7, CommonBands.ub21248k7⟩,
  ⟨21376, 7, CommonBands.ub21376k7⟩,
  ⟨21504, 7, CommonBands.ub21504k7⟩,
  ⟨21632, 7, CommonBands.ub21632k7⟩,
  ⟨21760, 7, CommonBands.ub21760k7⟩,
  ⟨21888, 7, CommonBands.ub21888k7⟩,
  ⟨22016, 7, CommonBands.ub22016k7⟩,
  ⟨22144, 7, CommonBands.ub22144k7⟩,
  ⟨22272, 7, CommonBands.ub22272k7⟩,
  ⟨22400, 7, CommonBands.ub22400k7⟩
]
private noncomputable def allUB_4 : List R17Item := [
  ⟨22528, 7, CommonBands.ub22528k7⟩,
  ⟨22656, 7, CommonBands.ub22656k7⟩,
  ⟨22784, 7, CommonBands.ub22784k7⟩,
  ⟨22912, 7, CommonBands.ub22912k7⟩,
  ⟨23040, 7, CommonBands.ub23040k7⟩,
  ⟨23168, 7, CommonBands.ub23168k7⟩,
  ⟨23296, 7, CommonBands.ub23296k7⟩,
  ⟨23424, 7, CommonBands.ub23424k7⟩,
  ⟨23552, 7, CommonBands.ub23552k7⟩,
  ⟨23680, 7, CommonBands.ub23680k7⟩,
  ⟨23808, 7, CommonBands.ub23808k7⟩,
  ⟨23936, 7, CommonBands.ub23936k7⟩,
  ⟨24064, 7, CommonBands.ub24064k7⟩,
  ⟨24192, 7, CommonBands.ub24192k7⟩,
  ⟨24320, 7, CommonBands.ub24320k7⟩,
  ⟨24448, 7, CommonBands.ub24448k7⟩,
  ⟨24576, 7, CommonBands.ub24576k7⟩,
  ⟨24704, 7, CommonBands.ub24704k7⟩,
  ⟨24832, 7, CommonBands.ub24832k7⟩,
  ⟨24960, 7, CommonBands.ub24960k7⟩,
  ⟨25088, 7, CommonBands.ub25088k7⟩,
  ⟨25216, 7, CommonBands.ub25216k7⟩,
  ⟨25344, 7, CommonBands.ub25344k7⟩,
  ⟨25472, 7, CommonBands.ub25472k7⟩,
  ⟨25600, 7, CommonBands.ub25600k7⟩,
  ⟨25728, 7, CommonBands.ub25728k7⟩,
  ⟨25856, 7, CommonBands.ub25856k7⟩,
  ⟨25984, 7, CommonBands.ub25984k7⟩,
  ⟨26112, 7, CommonBands.ub26112k7⟩,
  ⟨26240, 7, CommonBands.ub26240k7⟩,
  ⟨26368, 7, CommonBands.ub26368k7⟩,
  ⟨26496, 7, CommonBands.ub26496k7⟩,
  ⟨26624, 7, CommonBands.ub26624k7⟩,
  ⟨26752, 7, CommonBands.ub26752k7⟩,
  ⟨26880, 7, CommonBands.ub26880k7⟩,
  ⟨27008, 7, CommonBands.ub27008k7⟩,
  ⟨27136, 7, CommonBands.ub27136k7⟩,
  ⟨27264, 7, CommonBands.ub27264k7⟩,
  ⟨27392, 7, CommonBands.ub27392k7⟩,
  ⟨27520, 7, CommonBands.ub27520k7⟩,
  ⟨27648, 7, CommonBands.ub27648k7⟩,
  ⟨27776, 7, CommonBands.ub27776k7⟩,
  ⟨27904, 7, CommonBands.ub27904k7⟩,
  ⟨28032, 7, CommonBands.ub28032k7⟩
]
private noncomputable def allUB_5 : List R17Item := [
  ⟨28160, 7, CommonBands.ub28160k7⟩,
  ⟨28288, 7, CommonBands.ub28288k7⟩,
  ⟨28416, 7, CommonBands.ub28416k7⟩,
  ⟨28544, 7, CommonBands.ub28544k7⟩,
  ⟨28672, 7, CommonBands.ub28672k7⟩,
  ⟨28800, 7, CommonBands.ub28800k7⟩,
  ⟨28928, 7, CommonBands.ub28928k7⟩,
  ⟨29056, 7, CommonBands.ub29056k7⟩,
  ⟨29184, 7, CommonBands.ub29184k7⟩,
  ⟨29312, 7, CommonBands.ub29312k7⟩,
  ⟨29440, 7, CommonBands.ub29440k7⟩,
  ⟨29568, 7, CommonBands.ub29568k7⟩,
  ⟨29696, 7, CommonBands.ub29696k7⟩,
  ⟨29824, 7, CommonBands.ub29824k7⟩,
  ⟨29952, 7, CommonBands.ub29952k7⟩,
  ⟨30080, 7, CommonBands.ub30080k7⟩,
  ⟨30208, 7, CommonBands.ub30208k7⟩,
  ⟨30336, 7, CommonBands.ub30336k7⟩,
  ⟨30464, 7, CommonBands.ub30464k7⟩,
  ⟨30592, 7, CommonBands.ub30592k7⟩,
  ⟨30720, 7, CommonBands.ub30720k7⟩,
  ⟨30848, 7, CommonBands.ub30848k7⟩,
  ⟨30976, 7, CommonBands.ub30976k7⟩,
  ⟨31104, 7, CommonBands.ub31104k7⟩,
  ⟨31232, 7, CommonBands.ub31232k7⟩,
  ⟨31360, 6, CommonBands.ub31360k6⟩,
  ⟨31424, 6, CommonBands.ub31424k6⟩,
  ⟨31488, 6, CommonBands.ub31488k6⟩,
  ⟨31552, 6, CommonBands.ub31552k6⟩,
  ⟨31616, 6, CommonBands.ub31616k6⟩,
  ⟨31680, 6, CommonBands.ub31680k6⟩,
  ⟨31744, 6, CommonBands.ub31744k6⟩,
  ⟨31808, 6, CommonBands.ub31808k6⟩,
  ⟨31872, 6, CommonBands.ub31872k6⟩,
  ⟨31936, 6, CommonBands.ub31936k6⟩,
  ⟨32000, 6, CommonBands.ub32000k6⟩,
  ⟨32064, 6, CommonBands.ub32064k6⟩,
  ⟨32128, 6, CommonBands.ub32128k6⟩,
  ⟨32192, 6, CommonBands.ub32192k6⟩,
  ⟨32256, 6, CommonBands.ub32256k6⟩,
  ⟨32320, 6, CommonBands.ub32320k6⟩,
  ⟨32384, 6, CommonBands.ub32384k6⟩,
  ⟨32448, 6, CommonBands.ub32448k6⟩,
  ⟨32512, 6, CommonBands.ub32512k6⟩
]
private noncomputable def allUB_6 : List R17Item := [
  ⟨32576, 6, CommonBands.ub32576k6⟩,
  ⟨32640, 6, CommonBands.ub32640k6⟩,
  ⟨32704, 6, CommonBands.ub32704k6⟩,
  ⟨32768, 5, CommonBands.ub32768k5⟩,
  ⟨32800, 5, CommonBands.ub32800k5⟩,
  ⟨32832, 5, CommonBands.ub32832k5⟩,
  ⟨32864, 5, CommonBands.ub32864k5⟩,
  ⟨32896, 5, CommonBands.ub32896k5⟩,
  ⟨32928, 5, CommonBands.ub32928k5⟩,
  ⟨32960, 5, CommonBands.ub32960k5⟩,
  ⟨32992, 5, CommonBands.ub32992k5⟩,
  ⟨33024, 5, CommonBands.ub33024k5⟩,
  ⟨33056, 5, CommonBands.ub33056k5⟩,
  ⟨33088, 5, CommonBands.ub33088k5⟩,
  ⟨33120, 5, CommonBands.ub33120k5⟩,
  ⟨33152, 5, CommonBands.ub33152k5⟩,
  ⟨33184, 5, CommonBands.ub33184k5⟩,
  ⟨33216, 5, CommonBands.ub33216k5⟩,
  ⟨33248, 5, CommonBands.ub33248k5⟩,
  ⟨33280, 5, CommonBands.ub33280k5⟩,
  ⟨33312, 5, CommonBands.ub33312k5⟩,
  ⟨33344, 5, CommonBands.ub33344k5⟩,
  ⟨33376, 5, CommonBands.ub33376k5⟩,
  ⟨33408, 5, CommonBands.ub33408k5⟩,
  ⟨33440, 5, CommonBands.ub33440k5⟩,
  ⟨33472, 5, CommonBands.ub33472k5⟩,
  ⟨33504, 5, CommonBands.ub33504k5⟩,
  ⟨33536, 5, CommonBands.ub33536k5⟩,
  ⟨33568, 5, CommonBands.ub33568k5⟩,
  ⟨33600, 5, CommonBands.ub33600k5⟩,
  ⟨33632, 5, CommonBands.ub33632k5⟩,
  ⟨33664, 5, CommonBands.ub33664k5⟩,
  ⟨33696, 5, CommonBands.ub33696k5⟩,
  ⟨33728, 5, CommonBands.ub33728k5⟩,
  ⟨33760, 5, CommonBands.ub33760k5⟩,
  ⟨33792, 5, CommonBands.ub33792k5⟩,
  ⟨33824, 5, CommonBands.ub33824k5⟩,
  ⟨33856, 5, CommonBands.ub33856k5⟩,
  ⟨33888, 5, CommonBands.ub33888k5⟩,
  ⟨33920, 5, CommonBands.ub33920k5⟩,
  ⟨33952, 5, CommonBands.ub33952k5⟩,
  ⟨33984, 5, CommonBands.ub33984k5⟩,
  ⟨34016, 5, CommonBands.ub34016k5⟩,
  ⟨34048, 5, CommonBands.ub34048k5⟩
]
private noncomputable def allUB_7 : List R17Item := [
  ⟨34080, 5, CommonBands.ub34080k5⟩,
  ⟨34112, 5, CommonBands.ub34112k5⟩,
  ⟨34144, 5, CommonBands.ub34144k5⟩,
  ⟨34176, 5, CommonBands.ub34176k5⟩,
  ⟨34208, 4, CommonBands.ub34208k4⟩,
  ⟨34224, 4, CommonBands.ub34224k4⟩,
  ⟨34240, 4, CommonBands.ub34240k4⟩,
  ⟨34256, 4, CommonBands.ub34256k4⟩,
  ⟨34272, 4, CommonBands.ub34272k4⟩,
  ⟨34288, 4, CommonBands.ub34288k4⟩,
  ⟨34304, 4, CommonBands.ub34304k4⟩,
  ⟨34320, 4, CommonBands.ub34320k4⟩,
  ⟨34336, 4, CommonBands.ub34336k4⟩,
  ⟨34352, 4, CommonBands.ub34352k4⟩,
  ⟨34368, 4, CommonBands.ub34368k4⟩,
  ⟨34384, 4, CommonBands.ub34384k4⟩,
  ⟨34400, 4, CommonBands.ub34400k4⟩,
  ⟨34416, 4, CommonBands.ub34416k4⟩,
  ⟨34432, 4, CommonBands.ub34432k4⟩,
  ⟨34448, 4, CommonBands.ub34448k4⟩,
  ⟨34464, 4, CommonBands.ub34464k4⟩,
  ⟨34480, 4, CommonBands.ub34480k4⟩,
  ⟨34496, 4, CommonBands.ub34496k4⟩,
  ⟨34512, 4, CommonBands.ub34512k4⟩,
  ⟨34528, 4, CommonBands.ub34528k4⟩,
  ⟨34544, 4, CommonBands.ub34544k4⟩,
  ⟨34560, 4, CommonBands.ub34560k4⟩,
  ⟨34576, 4, CommonBands.ub34576k4⟩,
  ⟨34592, 4, CommonBands.ub34592k4⟩,
  ⟨34608, 4, CommonBands.ub34608k4⟩,
  ⟨34624, 4, CommonBands.ub34624k4⟩,
  ⟨34640, 4, CommonBands.ub34640k4⟩,
  ⟨34656, 4, CommonBands.ub34656k4⟩,
  ⟨34672, 4, CommonBands.ub34672k4⟩,
  ⟨34688, 4, CommonBands.ub34688k4⟩,
  ⟨34704, 4, CommonBands.ub34704k4⟩,
  ⟨34720, 4, CommonBands.ub34720k4⟩,
  ⟨34736, 2, CommonBands.ub34736k2⟩
]
noncomputable def allUB : List R17Item := allUB_0 ++ allUB_1 ++ allUB_2 ++ allUB_3 ++ allUB_4 ++ allUB_5 ++ allUB_6 ++ allUB_7

inductive BandTree (α : Type) where
  | leaf (x : α)
  | node (l r : BandTree α)

def pairUp {α : Type} : List (BandTree α) → List (BandTree α)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => .node x y :: pairUp rest

def toTreeGo {α : Type} (dflt : α) : ℕ → List (BandTree α) → BandTree α
  | _, [] => .leaf dflt
  | _, [t] => t
  | 0, t :: _ => t
  | fuel + 1, ts => toTreeGo dflt fuel (pairUp ts)

def listToTree {α : Type} (dflt : α) (xs : List α) : BandTree α :=
  toTreeGo dflt 12 (xs.map BandTree.leaf)

noncomputable def allBTree : BandTree R19Item := listToTree ⟨0, 7, CommonBands.b0k7⟩ allB
noncomputable def allHBTree : BandTree R18Item := listToTree ⟨0, 7, CommonBands.hb0k7⟩ allHB
noncomputable def allUBTree : BandTree R17Item := listToTree ⟨0, 7, CommonBands.ub0k7⟩ allUB

noncomputable def evalTree {α : Type} (w : ℕ) (evalLeaf : α → Bool × ℕ × ℕ × List ℕ) :
    BandTree α → Bool × ℕ × ℕ × List ℕ
  | .leaf x => evalLeaf x
  | .node l r =>
    match evalTree w evalLeaf l with
    | (false, _, _, _) => (false, 0, 0, [])
    | (true, sL, nL, xsL) =>
      match evalTree w evalLeaf r with
      | (false, _, _, _) => (false, 0, 0, [])
      | (true, sR, nR, xsR) =>
        if Nat.beq (sL + nL) sR then
          Streaming3.forceList (zipShiftAdd (w * nL) xsL xsR) fun merged =>
          (true, sL, nL + nR, merged)
        else (false, 0, 0, [])

private theorem evalTree_sound {α : Type} {q : ℕ}
    (evalLeaf : α → Bool × ℕ × ℕ × List ℕ)
    (hleaf : ∀ x, (evalLeaf x).1 = true →
      (evalLeaf x).2.2.2.length = size q ∧
      ∀ c < size q, Streaming3.readAt (evalLeaf x).2.2.2 c =
        packed (PrimeAP.width q) (evalLeaf x).2.2.1
          (fun i => hist3 q (res q c) (PrimeAP.baseBin q + (evalLeaf x).2.1 + i))) :
    ∀ t : BandTree α, (evalTree (PrimeAP.width q) evalLeaf t).1 = true →
      (evalTree (PrimeAP.width q) evalLeaf t).2.2.2.length = size q ∧
      ∀ c < size q, Streaming3.readAt (evalTree (PrimeAP.width q) evalLeaf t).2.2.2 c =
        packed (PrimeAP.width q) (evalTree (PrimeAP.width q) evalLeaf t).2.2.1
          (fun i => hist3 q (res q c) (PrimeAP.baseBin q + (evalTree (PrimeAP.width q) evalLeaf t).2.1 + i))
  | .leaf x, hok => hleaf x hok
  | .node l r, hok => by
    unfold evalTree at hok ⊢
    cases hl : evalTree (PrimeAP.width q) evalLeaf l with
    | mk bL restL =>
      cases bL with
      | false => rw [hl] at hok; exact Bool.noConfusion hok
      | true =>
        rcases restL with ⟨sL, nL, xsL⟩
        cases hr : evalTree (PrimeAP.width q) evalLeaf r with
        | mk bR restR =>
          cases bR with
          | false => rw [hl, hr] at hok; exact Bool.noConfusion hok
          | true =>
            rcases restR with ⟨sR, nR, xsR⟩
            rw [hl, hr] at hok
            dsimp only at hok ⊢
            by_cases hcont : Nat.beq (sL + nL) sR = true
            · simp only [hcont, ite_true, Streaming3.forceList_eq] at hok ⊢
              have hsR : sL + nL = sR := Nat.eq_of_beq_eq_true hcont
              have ihL := evalTree_sound evalLeaf hleaf l (by rw [hl])
              rw [hl] at ihL
              have ihR := evalTree_sound evalLeaf hleaf r (by rw [hr])
              rw [hr] at ihR
              dsimp only at ihL ihR
              have hz := zipShiftAdd_spec (PrimeAP.width q * nL) xsL xsR (ihL.1.trans ihR.1.symm)
              refine ⟨hz.1.trans ihL.1, ?_⟩
              intro c hc
              rw [hz.2 c (ihL.1.symm ▸ hc), ihL.2 c hc, ihR.2 c hc,
                Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ PrimeAP.width q) ^ nL)]
              have hshift : ∀ i, PrimeAP.baseBin q + sR + i = PrimeAP.baseBin q + sL + (nL + i) := by
                intro i; omega
              simp only [hshift]
              exact (Packing.split (2 ^ PrimeAP.width q) nL nR
                (fun i => hist3 q (res q c) (PrimeAP.baseBin q + sL + i))).symm
            · simp only [hcont, Bool.false_eq_true, ite_false] at hok

private noncomputable def leafR17 (q : ℕ) (it : R17Item) : Bool × ℕ × ℕ × List ℕ :=
  if Nat.ble 2 it.k && Nat.ble it.k 7 then
    match singleBlock q it.block with
    | (true, xs) => (true, 64 * it.t, 64 * (1 <<< it.k), xs)
    | (false, _) => (false, 0, 0, [])
  else (false, 0, 0, [])

private noncomputable def leafR18 (q : ℕ) (it : R18Item) : Bool × ℕ × ℕ × List ℕ :=
  if Nat.ble 1 it.k && Nat.ble it.k 7 then
    match singleBlock q it.block with
    | (true, xs) => (true, 128 * it.t, 128 * (1 <<< it.k), xs)
    | (false, _) => (false, 0, 0, [])
  else (false, 0, 0, [])

private noncomputable def leafR19 (q : ℕ) (it : R19Item) : Bool × ℕ × ℕ × List ℕ :=
  if Nat.ble it.k 7 then
    match singleBlock q it.block with
    | (true, xs) => (true, 256 * it.t, 256 * (1 <<< it.k), xs)
    | (false, _) => (false, 0, 0, [])
  else (false, 0, 0, [])

private noncomputable def leafR20 (it : R19Item) : Bool × ℕ × ℕ × List ℕ :=
  if Nat.ble it.k 7 then
    match singleR20 it.t it.block (fun _ => rfl) with
    | (true, xs) => (true, 512 * it.t, 512 * (1 <<< it.k), xs)
    | (false, _) => (false, 0, 0, [])
  else (false, 0, 0, [])

private noncomputable def leafR21 (it : R19Item) : Bool × ℕ × ℕ × List ℕ :=
  if Nat.ble it.k 7 then
    match singleR21 it.t it.block (fun _ => rfl) with
    | (true, xs) => (true, 1024 * it.t, 1024 * (1 <<< it.k), xs)
    | (false, _) => (false, 0, 0, [])
  else (false, 0, 0, [])

private theorem leafR17_sound {q : ℕ} (hq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47) (it : R17Item)
    (hok : (leafR17 q it).1 = true) :
    (leafR17 q it).2.2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (leafR17 q it).2.2.2 c =
      packed (PrimeAP.width q) (leafR17 q it).2.2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + (leafR17 q it).2.1 + i)) := by
  unfold leafR17 at hok ⊢
  by_cases hc : (Nat.ble 2 it.k && Nat.ble it.k 7) = true
  · simp only [hc, ite_true] at hok ⊢
    simp only [Bool.and_eq_true] at hc
    cases hs : singleBlock q it.block with
    | mk ok xs =>
      cases ok with
      | false => rw [hs] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hs] at hok
        have h := singleR17_sound hq (Nat.ble_eq.mp hc.1) (Nat.ble_eq.mp hc.2) it.t it.block (fun _ => rfl) (by rw [hs])
        rw [hs] at h
        simpa only [Nat.one_shiftLeft] using h
  · simp only [hc, Bool.false_eq_true, ite_false] at hok

private theorem leafR18_sound {q : ℕ} (hq : q = 17 ∨ q = 19 ∨ q = 23) (it : R18Item)
    (hok : (leafR18 q it).1 = true) :
    (leafR18 q it).2.2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (leafR18 q it).2.2.2 c =
      packed (PrimeAP.width q) (leafR18 q it).2.2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + (leafR18 q it).2.1 + i)) := by
  unfold leafR18 at hok ⊢
  by_cases hc : (Nat.ble 1 it.k && Nat.ble it.k 7) = true
  · simp only [hc, ite_true] at hok ⊢
    simp only [Bool.and_eq_true] at hc
    cases hs : singleBlock q it.block with
    | mk ok xs =>
      cases ok with
      | false => rw [hs] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hs] at hok
        have h := singleR18_sound hq (Nat.ble_eq.mp hc.1) (Nat.ble_eq.mp hc.2) it.t it.block (fun _ => rfl) (by rw [hs])
        rw [hs] at h
        simpa only [Nat.one_shiftLeft] using h
  · simp only [hc, Bool.false_eq_true, ite_false] at hok

private theorem leafR19_sound {q : ℕ} (hq : q = 7 ∨ q = 11 ∨ q = 13) (it : R19Item)
    (hok : (leafR19 q it).1 = true) :
    (leafR19 q it).2.2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (leafR19 q it).2.2.2 c =
      packed (PrimeAP.width q) (leafR19 q it).2.2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + (leafR19 q it).2.1 + i)) := by
  unfold leafR19 at hok ⊢
  by_cases hc : Nat.ble it.k 7 = true
  · simp only [hc, ite_true] at hok ⊢
    cases hs : singleBlock q it.block with
    | mk ok xs =>
      cases ok with
      | false => rw [hs] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hs] at hok
        have h := singleR19_sound hq (Nat.ble_eq.mp hc) it.t it.block (fun _ => rfl) (by rw [hs])
        rw [hs] at h
        simpa only [Nat.one_shiftLeft] using h
  · simp only [hc, Bool.false_eq_true, ite_false] at hok

private theorem leafR20_sound (it : R19Item)
    (hok : (leafR20 it).1 = true) :
    (leafR20 it).2.2.2.length = size 5 ∧
    ∀ c < size 5, Streaming3.readAt (leafR20 it).2.2.2 c =
      packed (PrimeAP.width 5) (leafR20 it).2.2.1
        (fun i => hist3 5 (res 5 c) (PrimeAP.baseBin 5 + (leafR20 it).2.1 + i)) := by
  unfold leafR20 at hok ⊢
  by_cases hc : Nat.ble it.k 7 = true
  · simp only [hc, ite_true] at hok ⊢
    cases hs : singleR20 it.t it.block (fun _ => rfl) with
    | mk ok xs =>
      cases ok with
      | false => rw [hs] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hs] at hok
        have h := singleR20_sound (Nat.ble_eq.mp hc) it.t it.block (fun _ => rfl) (by rw [hs])
        rw [hs] at h
        simpa only [Nat.one_shiftLeft] using h
  · simp only [hc, Bool.false_eq_true, ite_false] at hok

private theorem leafR21_sound (it : R19Item)
    (hok : (leafR21 it).1 = true) :
    (leafR21 it).2.2.2.length = size 3 ∧
    ∀ c < size 3, Streaming3.readAt (leafR21 it).2.2.2 c =
      packed (PrimeAP.width 3) (leafR21 it).2.2.1
        (fun i => hist3 3 (res 3 c) (PrimeAP.baseBin 3 + (leafR21 it).2.1 + i)) := by
  unfold leafR21 at hok ⊢
  by_cases hc : Nat.ble it.k 7 = true
  · simp only [hc, ite_true] at hok ⊢
    cases hs : singleR21 it.t it.block (fun _ => rfl) with
    | mk ok xs =>
      cases ok with
      | false => rw [hs] at hok; exact Bool.noConfusion hok
      | true =>
        rw [hs] at hok
        have h := singleR21_sound (Nat.ble_eq.mp hc) it.t it.block (fun _ => rfl) (by rw [hs])
        rw [hs] at h
        simpa only [Nat.one_shiftLeft] using h
  · simp only [hc, Bool.false_eq_true, ite_false] at hok

private def finishTree (out : Bool × ℕ × ℕ × List ℕ) : Bool × ℕ × List ℕ :=
  match out with
  | (true, s, n, xs) => if Nat.beq s 0 then (true, n, xs) else (false, 0, [])
  | (false, _, _, _) => (false, 0, [])

private theorem finishTree_sound {q : ℕ} (out : Bool × ℕ × ℕ × List ℕ)
    (hout : out.1 = true → out.2.2.2.length = size q ∧
      ∀ c < size q, Streaming3.readAt out.2.2.2 c =
        packed (PrimeAP.width q) out.2.2.1 (fun i => hist3 q (res q c) (PrimeAP.baseBin q + out.2.1 + i)))
    (hok : (finishTree out).1 = true) :
    (finishTree out).2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (finishTree out).2.2 c =
      packed (PrimeAP.width q) (finishTree out).2.1 (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i)) := by
  rcases out with ⟨ok, s, n, xs⟩
  cases ok with
  | false => exact Bool.noConfusion hok
  | true =>
    unfold finishTree at hok ⊢
    dsimp only at hok ⊢
    by_cases hs : Nat.beq s 0 = true
    · simp only [hs, ite_true] at hok ⊢
      have hs0 : s = 0 := Nat.eq_of_beq_eq_true hs
      have h := hout rfl
      simpa only [hs0, Nat.add_zero] using h
    · simp only [hs, Bool.false_eq_true, ite_false] at hok

noncomputable def assemblePrime3Aux (tB : BandTree R19Item) (tHB : BandTree R18Item) (tUB : BandTree R17Item) :
    ℕ → Bool × ℕ × List ℕ
  | 3 => finishTree (evalTree (PrimeAP.width 3) leafR21 tB)
  | 5 => finishTree (evalTree (PrimeAP.width 5) leafR20 tB)
  | 7 => finishTree (evalTree (PrimeAP.width 7) (leafR19 7) tB)
  | 11 => finishTree (evalTree (PrimeAP.width 11) (leafR19 11) tB)
  | 13 => finishTree (evalTree (PrimeAP.width 13) (leafR19 13) tB)
  | 17 => finishTree (evalTree (PrimeAP.width 17) (leafR18 17) tHB)
  | 19 => finishTree (evalTree (PrimeAP.width 19) (leafR18 19) tHB)
  | 23 => finishTree (evalTree (PrimeAP.width 23) (leafR18 23) tHB)
  | q => finishTree (evalTree (PrimeAP.width q) (leafR17 q) tUB)

private theorem assemblePrime3Aux_sound (tB : BandTree R19Item) (tHB : BandTree R18Item) (tUB : BandTree R17Item)
    {q : ℕ} (hm : PrimeAP.Good q)
    (hok : (assemblePrime3Aux tB tHB tUB q).1 = true) :
    (assemblePrime3Aux tB tHB tUB q).2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (assemblePrime3Aux tB tHB tUB q).2.2 c =
      packed (PrimeAP.width q) (assemblePrime3Aux tB tHB tUB q).2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i)) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finishTree_sound _ (evalTree_sound leafR21 leafR21_sound tB) hok
  · exact finishTree_sound _ (evalTree_sound _ leafR20_sound tB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR19_sound (Or.inl rfl)) tB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR19_sound (Or.inr (Or.inl rfl))) tB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR19_sound (Or.inr (Or.inr rfl))) tB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR18_sound (Or.inl rfl)) tHB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR18_sound (Or.inr (Or.inl rfl))) tHB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR18_sound (Or.inr (Or.inr rfl))) tHB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok
  · exact finishTree_sound _ (evalTree_sound _ (leafR17_sound (by decide)) tUB) hok

noncomputable def assemblePrime3 (q : ℕ) : Bool × ℕ × List ℕ :=
  assemblePrime3Aux allBTree allHBTree allUBTree q

theorem assemblePrime3_sound {q : ℕ} (hm : PrimeAP.Good q)
    (hok : (assemblePrime3 q).1 = true) :
    (assemblePrime3 q).2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (assemblePrime3 q).2.2 c =
      packed (PrimeAP.width q) (assemblePrime3 q).2.1 (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i)) :=
  assemblePrime3Aux_sound allBTree allHBTree allUBTree hm hok

abbrev BandSliceOK (q : ℕ) (out : Bool × ℕ × ℕ × List ℕ) : Prop :=
  out.1 = true →
    out.2.2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt out.2.2.2 c =
      packed (PrimeAP.width q) out.2.2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + out.2.1 + i))

noncomputable def evalSlice (q lo len : ℕ) : Bool × ℕ × ℕ × List ℕ :=
  match q with
  | 3 => evalTree (PrimeAP.width 3) leafR21 (listToTree ⟨0, 7, CommonBands.b0k7⟩ ((allB.drop lo).take len))
  | 5 => evalTree (PrimeAP.width 5) leafR20 (listToTree ⟨0, 7, CommonBands.b0k7⟩ ((allB.drop lo).take len))
  | 7 => evalTree (PrimeAP.width 7) (leafR19 7) (listToTree ⟨0, 7, CommonBands.b0k7⟩ ((allB.drop lo).take len))
  | 11 => evalTree (PrimeAP.width 11) (leafR19 11) (listToTree ⟨0, 7, CommonBands.b0k7⟩ ((allB.drop lo).take len))
  | 13 => evalTree (PrimeAP.width 13) (leafR19 13) (listToTree ⟨0, 7, CommonBands.b0k7⟩ ((allB.drop lo).take len))
  | 17 => evalTree (PrimeAP.width 17) (leafR18 17) (listToTree ⟨0, 7, CommonBands.hb0k7⟩ ((allHB.drop lo).take len))
  | 19 => evalTree (PrimeAP.width 19) (leafR18 19) (listToTree ⟨0, 7, CommonBands.hb0k7⟩ ((allHB.drop lo).take len))
  | 23 => evalTree (PrimeAP.width 23) (leafR18 23) (listToTree ⟨0, 7, CommonBands.hb0k7⟩ ((allHB.drop lo).take len))
  | q => evalTree (PrimeAP.width q) (leafR17 q) (listToTree ⟨0, 7, CommonBands.ub0k7⟩ ((allUB.drop lo).take len))

theorem evalSlice_sound {q : ℕ} (hm : PrimeAP.Good q) (lo len : ℕ) :
    BandSliceOK q (evalSlice q lo len) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalTree_sound leafR21 leafR21_sound _
  · exact evalTree_sound leafR20 leafR20_sound _
  · exact evalTree_sound (leafR19 7) (leafR19_sound (Or.inl rfl)) _
  · exact evalTree_sound (leafR19 11) (leafR19_sound (Or.inr (Or.inl rfl))) _
  · exact evalTree_sound (leafR19 13) (leafR19_sound (Or.inr (Or.inr rfl))) _
  · exact evalTree_sound (leafR18 17) (leafR18_sound (Or.inl rfl)) _
  · exact evalTree_sound (leafR18 19) (leafR18_sound (Or.inr (Or.inl rfl))) _
  · exact evalTree_sound (leafR18 23) (leafR18_sound (Or.inr (Or.inr rfl))) _
  · exact evalTree_sound (leafR17 29) (leafR17_sound (by decide)) _
  · exact evalTree_sound (leafR17 31) (leafR17_sound (by decide)) _
  · exact evalTree_sound (leafR17 37) (leafR17_sound (by decide)) _
  · exact evalTree_sound (leafR17 41) (leafR17_sound (by decide)) _
  · exact evalTree_sound (leafR17 43) (leafR17_sound (by decide)) _
  · exact evalTree_sound (leafR17 47) (leafR17_sound (by decide)) _

def mergeTree (w : ℕ) : BandTree (Bool × ℕ × ℕ × List ℕ) → Bool × ℕ × ℕ × List ℕ
  | .leaf x => x
  | .node l r =>
    match mergeTree w l with
    | (false, _, _, _) => (false, 0, 0, [])
    | (true, sL, nL, xsL) =>
      match mergeTree w r with
      | (false, _, _, _) => (false, 0, 0, [])
      | (true, sR, nR, xsR) =>
        if Nat.beq (sL + nL) sR then
          Streaming3.forceList (zipShiftAdd (w * nL) xsL xsR) fun merged =>
          (true, sL, nL + nR, merged)
        else (false, 0, 0, [])

def mergeList (w : ℕ) (xs : List (Bool × ℕ × ℕ × List ℕ)) : Bool × ℕ × List ℕ :=
  finishTree (mergeTree w (listToTree (false, 0, 0, []) xs))

private def TreeAll {α : Type} (P : α → Prop) : BandTree α → Prop
  | .leaf x => P x
  | .node l r => TreeAll P l ∧ TreeAll P r

private theorem pairUp_all {α : Type} {P : α → Prop} :
    ∀ ts : List (BandTree α), (∀ t ∈ ts, TreeAll P t) → ∀ t ∈ pairUp ts, TreeAll P t
  | [], _, _, h => by simp [pairUp] at h
  | [x], hall, t, h => by
    simp only [pairUp, List.mem_singleton] at h
    rcases h with rfl; exact hall _ List.mem_cons_self
  | x :: y :: rest, hall, t, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | hmem
    · exact ⟨hall x List.mem_cons_self, hall y (List.mem_cons_of_mem x List.mem_cons_self)⟩
    · exact pairUp_all rest (fun z hz => hall z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) t hmem

private theorem toTreeGo_all {α : Type} {P : α → Prop} {dflt : α} (hd : P dflt) :
    ∀ (fuel : ℕ) (ts : List (BandTree α)), (∀ t ∈ ts, TreeAll P t) → TreeAll P (toTreeGo dflt fuel ts)
  | 0, [], _ => hd
  | _ + 1, [], _ => hd
  | 0, [t], hall => hall t List.mem_cons_self
  | _ + 1, [t], hall => hall t List.mem_cons_self
  | 0, t :: _ :: _, hall => hall t List.mem_cons_self
  | fuel + 1, t1 :: t2 :: rest, hall =>
    toTreeGo_all hd fuel (pairUp (t1 :: t2 :: rest)) (pairUp_all _ hall)

private theorem mergeTree_sound {q : ℕ} :
    ∀ t : BandTree (Bool × ℕ × ℕ × List ℕ), TreeAll (BandSliceOK q) t →
      BandSliceOK q (mergeTree (PrimeAP.width q) t)
  | .leaf x, hall => hall
  | .node l r, ⟨hl, hr⟩ => by
    intro hok
    unfold mergeTree at hok ⊢
    cases ml : mergeTree (PrimeAP.width q) l with
    | mk bL restL =>
      cases bL with
      | false => rw [ml] at hok; exact Bool.noConfusion hok
      | true =>
        rcases restL with ⟨sL, nL, xsL⟩
        cases mr : mergeTree (PrimeAP.width q) r with
        | mk bR restR =>
          cases bR with
          | false => rw [ml, mr] at hok; exact Bool.noConfusion hok
          | true =>
            rcases restR with ⟨sR, nR, xsR⟩
            rw [ml, mr] at hok
            dsimp only at hok ⊢
            by_cases hcont : Nat.beq (sL + nL) sR = true
            · simp only [hcont, ite_true, Streaming3.forceList_eq] at hok ⊢
              have hsR : sL + nL = sR := Nat.eq_of_beq_eq_true hcont
              have ihL := mergeTree_sound l hl (by rw [ml])
              rw [ml] at ihL
              have ihR := mergeTree_sound r hr (by rw [mr])
              rw [mr] at ihR
              dsimp only at ihL ihR
              have hz := zipShiftAdd_spec (PrimeAP.width q * nL) xsL xsR (ihL.1.trans ihR.1.symm)
              refine ⟨hz.1.trans ihL.1, ?_⟩
              intro c hc
              rw [hz.2 c (ihL.1.symm ▸ hc), ihL.2 c hc, ihR.2 c hc,
                Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ PrimeAP.width q) ^ nL)]
              have hshift : ∀ i, PrimeAP.baseBin q + sR + i = PrimeAP.baseBin q + sL + (nL + i) := by
                intro i; omega
              simp only [hshift]
              exact (Packing.split (2 ^ PrimeAP.width q) nL nR
                (fun i => hist3 q (res q c) (PrimeAP.baseBin q + sL + i))).symm
            · simp only [hcont, Bool.false_eq_true, ite_false] at hok

theorem mergeList_sound {q : ℕ} (xs : List (Bool × ℕ × ℕ × List ℕ))
    (hxs : ∀ x ∈ xs, BandSliceOK q x)
    (hok : (mergeList (PrimeAP.width q) xs).1 = true) :
    (mergeList (PrimeAP.width q) xs).2.2.length = size q ∧
    ∀ c < size q, Streaming3.readAt (mergeList (PrimeAP.width q) xs).2.2 c =
      packed (PrimeAP.width q) (mergeList (PrimeAP.width q) xs).2.1
        (fun i => hist3 q (res q c) (PrimeAP.baseBin q + i)) := by
  have hdflt : BandSliceOK q (false, 0, 0, []) := fun h => Bool.noConfusion h
  have hall : TreeAll (BandSliceOK q) (listToTree (false, 0, 0, []) xs) := by
    unfold listToTree
    apply toTreeGo_all hdflt
    intro t ht
    rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
    exact hxs x hx
  exact finishTree_sound _ (mergeTree_sound _ hall) hok

def verifyScalarChunks3 (q : ℕ) (chunks : List (Bool × ℕ × ℕ × List ℕ)) : Bool :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, covered, xs) =>
    Nat.ble (PrimeAP.baseLength q) covered &&
      Streaming3.forceList xs fun xs =>
        checkScalarFitsChunks q (scalarChunks3 q xs)
  | (false, _, _) => false

theorem verifyScalarChunks3_sound {q : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hok : verifyScalarChunks3 q chunks = true) :
    ScalarFits3 q := by
  unfold verifyScalarChunks3 at hok
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    cases ok with
    | false => rw [hres] at hok; simp at hok
    | true =>
      cases rest with
      | mk covered xs =>
        rw [hres] at hok
        dsimp only at hok
        rw [Streaming3.forceList_eq] at hok
        simp only [Bool.and_eq_true] at hok
        have hasm := mergeList_sound chunks hchunks (by rw [hres])
        rw [hres] at hasm
        have hN : PrimeAP.baseLength q ≤ covered := Nat.ble_eq.mp hok.1
        have hex := assembled_exact hm hN xs hasm.2
        have hsc := scalarChunks3_eq hm hle xs hasm.1 hex
        exact fits_of_checkScalarFitsChunks hm (scalarChunks3 q xs) hsc.1 hsc.2 hok.2

def verifySliceChunks3 (q cStart cCount : ℕ) (K : ℕ → ℕ) (chunks : List (Bool × ℕ × ℕ × List ℕ)) : Bool :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, covered, xs) =>
    Nat.ble (PrimeAP.baseLength q) covered &&
      Streaming3.forceList xs fun xs =>
        streamCheckSlice3 q (gridWord3 q K false) (gridWord3 q K true) cStart cCount (Streaming3.readAt xs)
  | (false, _, _) => false

theorem verifySliceChunks3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q) (sc : ScalarFits3 q) (K : ℕ → ℕ)
    (hgrid : PageOK3 q K (PrimeAP.regTable3 hm) 0 ((PrimeAP.cellCount q + 63) / 64))
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hok : verifySliceChunks3 q cStart cCount K chunks = true) :
    ClassRangeOK3 q cStart cCount := by
  unfold verifySliceChunks3 at hok
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    cases ok with
    | false => rw [hres] at hok; simp at hok
    | true =>
      cases rest with
      | mk covered xs =>
        rw [hres] at hok
        dsimp only at hok
        rw [Streaming3.forceList_eq] at hok
        simp only [Bool.and_eq_true] at hok
        have hasm := mergeList_sound chunks hchunks (by rw [hres])
        rw [hres] at hasm
        have hN : PrimeAP.baseLength q ≤ covered := Nat.ble_eq.mp hok.1
        have hex := assembled_exact hm hN xs hasm.2
        let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
        let G : Grid3 q 0 (PrimeAP.cellCount q) := knotGrid3 hm K (PrimeAP.regTable3 hm) (SharedPins3.pins3 hm) hgrid
        exact streamCheckSlice3_sound hm hcap G r1 sc hok.2

def mergeTreeMeta : BandTree (Bool × ℕ × ℕ) → Bool × ℕ × ℕ
  | .leaf x => x
  | .node l r =>
    match mergeTreeMeta l with
    | (false, _, _) => (false, 0, 0)
    | (true, sL, nL) =>
      match mergeTreeMeta r with
      | (false, _, _) => (false, 0, 0)
      | (true, sR, nR) =>
        if Nat.beq (sL + nL) sR then (true, sL, nL + nR) else (false, 0, 0)

private def mapTree {α β : Type} (f : α → β) : BandTree α → BandTree β
  | .leaf x => .leaf (f x)
  | .node l r => .node (mapTree f l) (mapTree f r)

private theorem pairUp_map {α β : Type} (f : α → β) :
    ∀ ts : List (BandTree α), pairUp (ts.map (mapTree f)) = (pairUp ts).map (mapTree f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    simp only [List.map_cons, pairUp, mapTree, pairUp_map f rest]

private theorem toTreeGo_map {α β : Type} (f : α → β) (dflt : α) :
    ∀ (fuel : ℕ) (ts : List (BandTree α)),
      toTreeGo (f dflt) fuel (ts.map (mapTree f)) = mapTree f (toTreeGo dflt fuel ts)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [_] => rfl
  | 0, _ :: _ :: _ => rfl
  | fuel + 1, t1 :: t2 :: rest => by
    simp only [List.map_cons, toTreeGo]
    have h1 : pairUp (mapTree f t1 :: mapTree f t2 :: rest.map (mapTree f)) =
        (pairUp (t1 :: t2 :: rest)).map (mapTree f) := pairUp_map f (t1 :: t2 :: rest)
    rw [h1, toTreeGo_map f dflt fuel (pairUp (t1 :: t2 :: rest))]

private theorem listToTree_map {α β : Type} (f : α → β) (dflt : α) (xs : List α) :
    listToTree (f dflt) (xs.map f) = mapTree f (listToTree dflt xs) := by
  unfold listToTree
  have hmp : (xs.map f).map BandTree.leaf = (xs.map BandTree.leaf).map (mapTree f) := by
    simp [List.map_map, Function.comp_def, mapTree]
  rw [hmp, toTreeGo_map]

private def sliceMeta (x : Bool × ℕ × ℕ × List ℕ) : Bool × ℕ × ℕ :=
  (x.1, x.2.1, x.2.2.1)

private theorem mergeTree_meta (w : ℕ) :
    ∀ t : BandTree (Bool × ℕ × ℕ × List ℕ),
      sliceMeta (mergeTree w t) = mergeTreeMeta (mapTree sliceMeta t)
  | .leaf _ => rfl
  | .node l r => by
    unfold mergeTree mapTree mergeTreeMeta
    have ihl := mergeTree_meta w l
    have ihr := mergeTree_meta w r
    rw [← ihl, ← ihr]
    cases ml : mergeTree w l with
    | mk bL restL =>
      cases bL with
      | false => rfl
      | true =>
        rcases restL with ⟨sL, nL, xsL⟩
        cases mr : mergeTree w r with
        | mk bR restR =>
          cases bR with
          | false => rfl
          | true =>
            rcases restR with ⟨sR, nR, xsR⟩
            dsimp only [sliceMeta]
            split_ifs with h
            · rw [Streaming3.forceList_eq]
            · rfl

def finishMeta (m : Bool × ℕ × ℕ) : Bool × ℕ :=
  match m with
  | (true, s, n) => if Nat.beq s 0 then (true, n) else (false, 0)
  | (false, _, _) => (false, 0)

def mergeListMeta (xs : List (Bool × ℕ × ℕ)) : Bool × ℕ :=
  finishMeta (mergeTreeMeta (listToTree (false, 0, 0) xs))

theorem mergeList_meta_eq (w : ℕ) (xs : List (Bool × ℕ × ℕ × List ℕ)) :
    ((mergeList w xs).1, (mergeList w xs).2.1) = mergeListMeta (xs.map sliceMeta) := by
  unfold mergeList mergeListMeta
  change _ = finishMeta (mergeTreeMeta (listToTree (sliceMeta (false, 0, 0, [])) (xs.map sliceMeta)))
  rw [listToTree_map, ← mergeTree_meta w]
  cases mergeTree w (listToTree (false, 0, 0, []) xs) with
  | mk ok rest =>
    cases ok with
    | false => rfl
    | true =>
      rcases rest with ⟨s, n, ys⟩
      unfold finishTree finishMeta sliceMeta
      dsimp only
      split_ifs <;> rfl

theorem mergeList_cover_of_meta {q : ℕ} (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hok : (mergeListMeta (chunks.map sliceMeta)).1 = true)
    (hcov : PrimeAP.baseLength q ≤ (mergeListMeta (chunks.map sliceMeta)).2) :
    (mergeList (PrimeAP.width q) chunks).1 = true ∧
    PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1 := by
  have hm := mergeList_meta_eq (PrimeAP.width q) chunks
  have h2 : (mergeList (PrimeAP.width q) chunks).2.1 = (mergeListMeta (chunks.map sliceMeta)).2 := congrArg Prod.snd hm
  exact ⟨(congrArg Prod.fst hm).trans hok, h2 ▸ hcov⟩

def mulFromChunksL2 (q d rStart rCount : ℕ) (chunks : List (Bool × ℕ × ℕ × List ℕ)) : List ℕ :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, _, xs) =>
    Streaming3.forceList xs fun xs =>
    Streaming3.forceList (initLayerFast3 q (Streaming3.readAt xs) d) fun L1d =>
      mulLayerSlice3 q d 2 rStart rCount true (IntegerMachine.read L1d) (IntegerMachine.read L1d)
  | (false, _, _) => []

def mulFromChunksL3 (q d rStart rCount : ℕ) (chunks : List (Bool × ℕ × ℕ × List ℕ)) (L2d : List ℕ) : List ℕ :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, _, xs) =>
    Streaming3.forceList xs fun xs =>
    Streaming3.forceList (initLayerFast3 q (Streaming3.readAt xs) d) fun L1d =>
      mulLayerSlice3 q d 3 rStart rCount false (IntegerMachine.read L1d) (IntegerMachine.read L2d)
  | (false, _, _) => []

private theorem chunks_rows1 {q : ℕ} (hm : PrimeAP.Good q)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1) :
    ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c)
      (Streaming3.readAt (mergeList (PrimeAP.width q) chunks).2.2 c) :=
  assembled_exact hm hcov.2 _ (mergeList_sound chunks hchunks hcov.1).2

def initFromChunks (q d : ℕ) (chunks : List (Bool × ℕ × ℕ × List ℕ)) : List ℕ :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, _, xs) => Streaming3.forceList xs fun xs => initLayerFast3 q (Streaming3.readAt xs) d
  | (false, _, _) => []

theorem initFromChunks_divOK {q d : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1) :
    DivOK3 hm hd 1 (initFromChunks q d chunks) := by
  have h1 := chunks_rows1 hm chunks hchunks hcov
  unfold initFromChunks
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    rw [hres] at hcov h1
    cases ok with
    | false => exact False.elim (Bool.noConfusion hcov.1)
    | true =>
      rcases rest with ⟨covered, xs⟩
      dsimp only at h1 ⊢
      rw [Streaming3.forceList_eq, initLayerFast3_eq hm hd]
      let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, h1⟩
      exact initLayer3_divOK hm hd r1

theorem mulFromChunksL2_divOK {q d : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1) :
    DivOK3 hm hd 2 (mulFromChunksL2 q d 0 (primDiv d).totient chunks) := by
  have h1 := chunks_rows1 hm chunks hchunks hcov
  unfold mulFromChunksL2
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    rw [hres] at hcov h1
    cases ok with
    | false => exact False.elim (Bool.noConfusion hcov.1)
    | true =>
      rcases rest with ⟨covered, xs⟩
      dsimp only at h1 ⊢
      rw [Streaming3.forceList_eq, Streaming3.forceList_eq, initLayerFast3_eq hm hd]
      let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, h1⟩
      have hL1 := initLayer3_divOK hm hd r1
      exact mulLayer3_divOK (a := 1) (b := 1) hm hd (by decide) (by decide) true _ _ (fun _ => rfl) hL1 hL1

theorem mulFromChunksL2_split_divOK {q d m : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q)
    (hmle : m ≤ (primDiv d).totient)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1) :
    DivOK3 hm hd 2
      (mulFromChunksL2 q d 0 m chunks ++ mulFromChunksL2 q d m ((primDiv d).totient - m) chunks) := by
  have h1 := chunks_rows1 hm chunks hchunks hcov
  unfold mulFromChunksL2
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    rw [hres] at hcov h1
    cases ok with
    | false => exact False.elim (Bool.noConfusion hcov.1)
    | true =>
      rcases rest with ⟨covered, xs⟩
      dsimp only at h1 ⊢
      rw [Streaming3.forceList_eq, Streaming3.forceList_eq, Streaming3.forceList_eq, Streaming3.forceList_eq, initLayerFast3_eq hm hd]
      let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, h1⟩
      have hL1 := initLayer3_divOK hm hd r1
      exact mulLayer3_split_divOK (a := 1) (b := 1) hm hd (by decide) (by decide) hmle true _ _ (fun _ => rfl) hL1 hL1

theorem mulFromChunksL3_divOK {q d : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1)
    (L2d : List ℕ) (hL2 : DivOK3 hm hd 2 L2d) :
    DivOK3 hm hd 3 (mulFromChunksL3 q d 0 (primDiv d).totient chunks L2d) := by
  have h1 := chunks_rows1 hm chunks hchunks hcov
  unfold mulFromChunksL3
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    rw [hres] at hcov h1
    cases ok with
    | false => exact False.elim (Bool.noConfusion hcov.1)
    | true =>
      rcases rest with ⟨covered, xs⟩
      dsimp only at h1 ⊢
      rw [Streaming3.forceList_eq, Streaming3.forceList_eq, initLayerFast3_eq hm hd]
      let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, h1⟩
      have hL1 := initLayer3_divOK hm hd r1
      exact mulLayer3_divOK (a := 1) (b := 2) hm hd (by decide) (by decide) false _ _ (by simp) hL1 hL2

theorem mulFromChunksL3_split_divOK {q d m : ℕ} (hm : PrimeAP.Good q) (hd : d ∣ size q)
    (hmle : m ≤ (primDiv d).totient)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1)
    (L2d : List ℕ) (hL2 : DivOK3 hm hd 2 L2d) :
    DivOK3 hm hd 3
      (mulFromChunksL3 q d 0 m chunks L2d ++ mulFromChunksL3 q d m ((primDiv d).totient - m) chunks L2d) := by
  have h1 := chunks_rows1 hm chunks hchunks hcov
  unfold mulFromChunksL3
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    rw [hres] at hcov h1
    cases ok with
    | false => exact False.elim (Bool.noConfusion hcov.1)
    | true =>
      rcases rest with ⟨covered, xs⟩
      dsimp only at h1 ⊢
      rw [Streaming3.forceList_eq, Streaming3.forceList_eq, Streaming3.forceList_eq, Streaming3.forceList_eq, initLayerFast3_eq hm hd]
      let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, h1⟩
      have hL1 := initLayer3_divOK hm hd r1
      exact mulLayer3_split_divOK (a := 1) (b := 2) hm hd (by decide) (by decide) hmle false _ _ (by simp) hL1 hL2

def verifyPrecompSlice3 (q cStart cCount : ℕ) (K : ℕ → ℕ)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ)) : Bool :=
  match mergeList (PrimeAP.width q) chunks with
  | (true, covered, xs) =>
    Nat.ble (PrimeAP.baseLength q) covered &&
      Streaming3.forceList xs fun xs =>
        checkPrecompSlice3 q (gridWord3 q K false) (gridWord3 q K true) cStart cCount
          (Streaming3.readAt xs) L2 L3 L4 L5 L6 L7
  | (false, _, _) => false

theorem verifyPrecompSlice3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q) (sc : ScalarFits3 q) (K : ℕ → ℕ)
    (hgrid : PageOK3 q K (PrimeAP.regTable3 hm) 0 ((PrimeAP.cellCount q + 63) / 64))
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ))
    (hL2 : ValidLayer3 hm 2 (evalLayer L2)) (hL3 : ValidLayer3 hm 3 (evalLayer L3))
    (hL4 : ValidLayer3 hm 4 (evalLayer L4)) (hL5 : ValidLayer3 hm 5 (evalLayer L5))
    (hL6 : ValidLayer3 hm 6 (evalLayer L6)) (hL7 : ValidLayer3 hm 7 (evalLayer L7))
    (hok : verifyPrecompSlice3 q cStart cCount K chunks L2 L3 L4 L5 L6 L7 = true) :
    ClassRangeOK3 q cStart cCount := by
  unfold verifyPrecompSlice3 at hok
  cases hres : mergeList (PrimeAP.width q) chunks with
  | mk ok rest =>
    cases ok with
    | false => rw [hres] at hok; simp at hok
    | true =>
      cases rest with
      | mk covered xs =>
        rw [hres] at hok
        dsimp only at hok
        rw [Streaming3.forceList_eq] at hok
        simp only [Bool.and_eq_true] at hok
        have hasm := mergeList_sound chunks hchunks (by rw [hres])
        rw [hres] at hasm
        have hN : PrimeAP.baseLength q ≤ covered := Nat.ble_eq.mp hok.1
        have hex := assembled_exact hm hN xs hasm.2
        let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
        let G : Grid3 q 0 (PrimeAP.cellCount q) := knotGrid3 hm K (PrimeAP.regTable3 hm) (SharedPins3.pins3 hm) hgrid
        exact checkPrecompSlice3_sound hm hcap G r1 sc L2 L3 L4 L5 L6 L7 hL2 hL3 hL4 hL5 hL6 hL7 hok.2

noncomputable def verifyAnchor3 (q : ℕ) (K : ℕ → ℕ) : Bool :=
  match assemblePrime3 q with
  | (true, covered, xs) =>
    Nat.ble (PrimeAP.baseLength q) covered &&
      Streaming3.forceList xs fun xs =>
        checkScalarFitsChunks q (scalarChunks3 q xs) &&
        streamCheck3 q (gridWord3 q K false) (gridWord3 q K true) (Streaming3.readAt xs)
  | (false, _, _) => false

noncomputable def verifyPrime3 (q : ℕ) (K : ℕ → ℕ) : Bool :=
  match assemblePrime3 q with
  | (true, covered, xs) =>
    Nat.ble (PrimeAP.baseLength q) covered &&
      Streaming3.forceList xs fun xs =>
        streamCheck3 q (gridWord3 q K false) (gridWord3 q K true) (Streaming3.readAt xs)
  | (false, _, _) => false

theorem verifyAnchor3_sound {q : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41) (K : ℕ → ℕ)
    (hgrid : PageOK3 q K (PrimeAP.regTable3 hm) 0 ((PrimeAP.cellCount q + 63) / 64))
    (hok : verifyAnchor3 q K = true) :
    ScalarFits3 q ∧ ∀ a < q, a.Coprime q → ∀ i < PrimeAP.cellCount q, checked3 q a i := by
  unfold verifyAnchor3 at hok
  cases hres : assemblePrime3 q with
  | mk ok rest =>
    cases ok with
    | false => rw [hres] at hok; simp at hok
    | true =>
      cases rest with
      | mk covered xs =>
        rw [hres] at hok
        dsimp only at hok
        rw [Streaming3.forceList_eq] at hok
        simp only [Bool.and_eq_true] at hok
        have hok1 : (assemblePrime3 q).1 = true := by rw [hres]
        have hasm := assemblePrime3_sound hm hok1
        rw [hres] at hasm
        have hlen : xs.length = size q := hasm.1
        have hN : PrimeAP.baseLength q ≤ covered := Nat.ble_eq.mp hok.1
        have hex := assembled_exact hm hN xs hasm.2
        have hsc_val := scalarChunks3_eq hm hle xs hlen hex
        have hsc : ScalarFits3 q := fits_of_checkScalarFitsChunks hm (scalarChunks3 q xs) hsc_val.1 hsc_val.2 hok.2.1
        let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
        let G : Grid3 q 0 (PrimeAP.cellCount q) := knotGrid3 hm K (PrimeAP.regTable3 hm) (SharedPins3.pins3 hm) hgrid
        exact ⟨hsc, streamCheck3_sound hm G r1 hsc hok.2.2⟩

theorem verifyPrime3_sound {q : ℕ} (hm : PrimeAP.Good q) (sc : ScalarFits3 q) (K : ℕ → ℕ)
    (hgrid : PageOK3 q K (PrimeAP.regTable3 hm) 0 ((PrimeAP.cellCount q + 63) / 64))
    (hok : verifyPrime3 q K = true) :
    ∀ a < q, a.Coprime q → ∀ i < PrimeAP.cellCount q, checked3 q a i := by
  unfold verifyPrime3 at hok
  cases hres : assemblePrime3 q with
  | mk ok rest =>
    cases ok with
    | false => rw [hres] at hok; simp at hok
    | true =>
      cases rest with
      | mk covered xs =>
        rw [hres] at hok
        dsimp only at hok
        rw [Streaming3.forceList_eq] at hok
        simp only [Bool.and_eq_true] at hok
        have hok1 : (assemblePrime3 q).1 = true := by rw [hres]
        have hasm := assemblePrime3_sound hm hok1
        rw [hres] at hasm
        have hN : PrimeAP.baseLength q ≤ covered := Nat.ble_eq.mp hok.1
        have hex := assembled_exact hm hN xs hasm.2
        let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
        let G : Grid3 q 0 (PrimeAP.cellCount q) := knotGrid3 hm K (PrimeAP.regTable3 hm) (SharedPins3.pins3 hm) hgrid
        exact streamCheck3_sound hm G r1 sc hok.2

theorem merged_exact {q : ℕ} (hm : PrimeAP.Good q)
    (chunks : List (Bool × ℕ × ℕ × List ℕ))
    (hchunks : ∀ x ∈ chunks, BandSliceOK q x)
    (hcov : (mergeList (PrimeAP.width q) chunks).1 = true ∧
      PrimeAP.baseLength q ≤ (mergeList (PrimeAP.width q) chunks).2.1)
    (xs : List ℕ) (hxs : xs = (mergeList (PrimeAP.width q) chunks).2.2) :
    xs.length = size q ∧
    ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c) := by
  subst hxs
  have hasm := mergeList_sound chunks hchunks hcov.1
  exact ⟨hasm.1, assembled_exact hm hcov.2 _ hasm.2⟩

theorem verifyPrecompDirect3_sound {q cStart cCount : ℕ} (hm : PrimeAP.Good q)
    (hcap : cStart + cCount ≤ size q) (sc : ScalarFits3 q) (K : ℕ → ℕ)
    (hgrid : PageOK3 q K (PrimeAP.regTable3 hm) 0 ((PrimeAP.cellCount q + 63) / 64))
    (gLo gHi : ℕ) (hgLo : gLo = gridWord3 q K false) (hgHi : gHi = gridWord3 q K true)
    (xs : List ℕ)
    (hxs : ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c))
    (L2 L3 L4 L5 L6 L7 : List (ℕ × List ℕ))
    (hL2 : ValidLayer3 hm 2 (evalLayer L2)) (hL3 : ValidLayer3 hm 3 (evalLayer L3))
    (hL4 : ValidLayer3 hm 4 (evalLayer L4)) (hL5 : ValidLayer3 hm 5 (evalLayer L5))
    (hL6 : ValidLayer3 hm 6 (evalLayer L6)) (hL7 : ValidLayer3 hm 7 (evalLayer L7))
    (hok : checkPrecompSlice3 q gLo gHi cStart cCount (Streaming3.readAt xs) L2 L3 L4 L5 L6 L7 = true) :
    ClassRangeOK3 q cStart cCount := by
  subst hgLo hgHi
  let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hxs⟩
  let G : Grid3 q 0 (PrimeAP.cellCount q) := knotGrid3 hm K (PrimeAP.regTable3 hm) (SharedPins3.pins3 hm) hgrid
  exact checkPrecompSlice3_sound hm hcap G r1 sc L2 L3 L4 L5 L6 L7 hL2 hL3 hL4 hL5 hL6 hL7 hok

abbrev ScalarBlockOK (q k t : ℕ) (v : ℕ) : Prop :=
  v = packed 64 chunkSlots (fun r => (SP3 q k).coeff (t * chunkSlots + r))

def spreadOneBlock3 (q t : ℕ) (xs : List ℕ) : ℕ :=
  force3 (sumList xs) fun s =>
  force3 (LaneTools.cut (PrimeAP.width q) chunkSlots (t * chunkSlots) s) fun blk =>
    LaneTools.spread 22 (PrimeAP.width q) 64 blk 22

theorem fits_layer1_3 {q : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41) :
    Fits (PrimeAP.width q) (PrimeAP.span q 1) (SP3 q 1).coeff := by
  intro i _
  rw [scalar_eq_classes_le41 hm hle 1, Polynomial.finsetSum_coeff]
  have hle_sum : (∑ c ∈ Finset.range (size q), (CP3 q 1 c).coeff i) ≤ size q * 256 := by
    calc
      _ ≤ ∑ _c ∈ Finset.range (size q), 256 := Finset.sum_le_sum fun c hc => (byte_fit3 hm (Finset.mem_range.mp hc) i).le
      _ = size q * 256 := by simp
  have hbig : size q * 256 < 2 ^ PrimeAP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hle_sum.trans_lt hbig

theorem scalarBlockOK_one_zero {q i : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41)
    (hi : PrimeAP.baseLength q ≤ i * chunkSlots) :
    ScalarBlockOK q 1 i 0 := by
  unfold ScalarBlockOK packed Packing.word
  symm
  apply Finset.sum_eq_zero
  intro r _
  dsimp only
  rw [scalar_eq_classes_le41 hm hle 1, Polynomial.finsetSum_coeff]
  have h0 : (∑ c ∈ Finset.range (size q), (CP3 q 1 c).coeff (i * chunkSlots + r)) = 0 :=
    Finset.sum_eq_zero fun c hc => base_vanish3 hm (Finset.mem_range.mp hc) (by omega)
  simp [h0]

private theorem sumList_eq' (xs : List ℕ) :
    sumList xs = ∑ c ∈ Finset.range xs.length, Streaming3.readAt xs c := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    rw [sumList, List.length_cons, Finset.sum_range_succ', ih, Nat.add_comm]
    simp [Streaming3.readAt]

theorem spreadOneBlock3_ok {q t : ℕ} (hm : PrimeAP.Good q) (hle : q ≤ 41)
    (xs : List ℕ) (hlen : xs.length = size q)
    (hex : ∀ c < size q, ScalarLayers.Exact (PrimeAP.width q) (PrimeAP.span q 1) (CP3 q 1 c) (Streaming3.readAt xs c)) :
    ScalarBlockOK q 1 t (spreadOneBlock3 q t xs) := by
  unfold spreadOneBlock3 ScalarBlockOK
  rw [force3_eq, force3_eq]
  let r1 : Rows3 q 1 := ⟨Streaming3.readAt xs, hex⟩
  have hsum_poly : SP3 q 1 = ∑ c ∈ Finset.range (size q), CP3 q 1 c := scalar_eq_classes_le41 hm hle 1
  have hsum_eval : sumList xs = (SP3 q 1).eval (2 ^ PrimeAP.width q) := by
    rw [sumList_eq', hlen, hsum_poly, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl; intro c hc
    exact first_exact3 hm r1 (Finset.mem_range.mp hc)
  let M := max (PrimeAP.baseLength q) ((t + 1) * chunkSlots)
  have hvan : ∀ i ≥ M, (SP3 q 1).coeff i = 0 := by
    intro i hi
    rw [hsum_poly, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun c hc => base_vanish3 hm (Finset.mem_range.mp hc) ((le_max_left _ _).trans hi)
  have hfit : Fits (PrimeAP.width q) M (SP3 q 1).coeff := by
    intro i _
    rw [hsum_poly, Polynomial.finsetSum_coeff]
    have hle_sum : (∑ c ∈ Finset.range (size q), (CP3 q 1 c).coeff i) ≤ size q * 256 := by
      calc
        _ ≤ ∑ _c ∈ Finset.range (size q), 256 := Finset.sum_le_sum fun c hc => (byte_fit3 hm (Finset.mem_range.mp hc) i).le
        _ = size q * 256 := by simp
    have hbig : size q * 256 < 2 ^ PrimeAP.width q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hle_sum.trans_lt hbig
  have hwpos : 0 < PrimeAP.width q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw64 : PrimeAP.width q ≤ 64 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpack : sumList xs = packed (PrimeAP.width q) M (SP3 q 1).coeff := by
    rw [hsum_eval, PackedPower.eval_of_vanish _ _ M hvan]
  have hleM : t * chunkSlots + chunkSlots ≤ M := by
    dsimp [M]; have : t * chunkSlots + chunkSlots = (t + 1) * chunkSlots := by ring
    rw [this]; exact le_max_right _ _
  rw [hpack, LaneTools.cut_eq (SP3 q 1).coeff hfit hleM]
  have hcs : chunkSlots = 2 ^ 22 := by decide
  have hfitB : Fits (PrimeAP.width q) (2 ^ 22) (fun r => (SP3 q 1).coeff (t * chunkSlots + r)) := fun r hr => by
    have hltM : t * chunkSlots + r < M := lt_of_lt_of_le (Nat.add_lt_add_left (hcs ▸ hr) _) hleM
    exact hfit (t * chunkSlots + r) hltM
  rw [hcs]
  exact LaneTools.spread_eq hwpos hw64 22 (fun r => (SP3 q 1).coeff (t * 2 ^ 22 + r)) (hcs ▸ hfitB)

private noncomputable def blockPoly (cs : ℕ) (f : ℕ → ℕ) (i : ℕ) : Polynomial ℕ :=
  ∑ p ∈ Finset.range cs, Polynomial.C (f (i * cs + p)) * Polynomial.X ^ p

private theorem blockPoly_coeff (cs : ℕ) (f : ℕ → ℕ) (i u : ℕ) :
    (blockPoly cs f i).coeff u = if u < cs then f (i * cs + u) else 0 := by
  unfold blockPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hu : u < cs
  · rw [Finset.sum_eq_single u]
    · simp [hu]
    · intro p _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_range.mpr hu)).elim
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro p hp
    have hlt := Finset.mem_range.mp hp
    have hne : u ≠ p := by omega
    simp [hne]

private theorem blockPoly_eval (cs : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (blockPoly cs f i).eval (2 ^ 64) = packed 64 cs (fun r => f (i * cs + r)) := by
  unfold blockPoly packed Packing.word
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl; intro p _
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private theorem blockPoly_mul_vanish (cs : ℕ) (f g : ℕ → ℕ) (i j u : ℕ) (hu : 2 * cs ≤ u) :
    (blockPoly cs f i * blockPoly cs g j).coeff u = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (blockPoly cs f i).coeff a * (blockPoly cs g j).coeff b) u]
  apply Finset.sum_eq_zero
  intro p hp
  have hle : p ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [blockPoly_coeff, blockPoly_coeff]
  by_cases h1 : p < cs
  · have h2 : ¬ (u - p < cs) := by omega
    simp [h2]
  · simp [h1]

private theorem blockPoly_mul_split (cs : ℕ) (f g : ℕ → ℕ) (i j : ℕ)
    (hfit : Fits 64 (2 * cs) (blockPoly cs f i * blockPoly cs g j).coeff) :
    ScalarLayers.trim 64 cs (packed 64 cs (fun r => f (i * cs + r)) * packed 64 cs (fun r => g (j * cs + r))) =
      packed 64 cs (blockPoly cs f i * blockPoly cs g j).coeff ∧
    (packed 64 cs (fun r => f (i * cs + r)) * packed 64 cs (fun r => g (j * cs + r))) >>> (64 * cs) =
      packed 64 cs (fun r => (blockPoly cs f i * blockPoly cs g j).coeff (cs + r)) := by
  have hmul : packed 64 cs (fun r => f (i * cs + r)) * packed 64 cs (fun r => g (j * cs + r)) =
      packed 64 (2 * cs) (blockPoly cs f i * blockPoly cs g j).coeff := by
    rw [← blockPoly_eval, ← blockPoly_eval, ← Polynomial.eval_mul,
      PackedPower.eval_of_vanish _ _ (2 * cs) (fun u hu => blockPoly_mul_vanish cs f g i j u hu)]
  have h2 : 2 * cs = cs + cs := by ring
  have hsp : packed 64 (2 * cs) (blockPoly cs f i * blockPoly cs g j).coeff =
      packed 64 cs (blockPoly cs f i * blockPoly cs g j).coeff +
      packed 64 cs (fun r => (blockPoly cs f i * blockPoly cs g j).coeff (cs + r)) * 2 ^ (64 * cs) := by
    rw [h2]
    have h1 := Packing.split (2 ^ 64) cs cs (blockPoly cs f i * blockPoly cs g j).coeff
    rw [← pow_mul, Nat.mul_comm (2 ^ (64 * cs))] at h1
    exact h1
  have hlt : packed 64 cs (blockPoly cs f i * blockPoly cs g j).coeff < 2 ^ (64 * cs) := by
    rw [pow_mul]
    exact Packing.word_bound (2 ^ 64) cs _ (by decide) (fun r hr => hfit r (by omega))
  rw [hmul, hsp, ScalarLayers.trim_eq, ← pow_mul, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_⟩
  · change (_ + _ * 2 ^ (64 * cs)) % 2 ^ (64 * cs) = _
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]

def blockConvAux (cs : ℕ) (xs ys : List ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
    let a := xs.getD i 0
    let b0 := ys.getD (t - i) 0
    let acc1 :=
      if Nat.beq a 0 || Nat.beq b0 0 then acc
      else
        force3 (Nat.mul a b0) fun p =>
        force3 (ScalarLayers.trim 64 cs p) fun lo =>
          Nat.add acc lo
    force3 acc1 fun acc1 =>
      if Nat.blt i t then
        let b1 := ys.getD (t - 1 - i) 0
        if Nat.beq a 0 || Nat.beq b1 0 then blockConvAux cs xs ys t i acc1
        else
          force3 (Nat.mul a b1) fun p =>
          force3 (p >>> (64 * cs)) fun hi =>
          force3 (Nat.add acc1 hi) fun acc2 =>
            blockConvAux cs xs ys t i acc2
      else
        blockConvAux cs xs ys t i acc1

def blockConv3 (xs ys : List ℕ) (t : ℕ) : ℕ :=
  blockConvAux chunkSlots xs ys t (t + 1) 0

private theorem width3_le' {q : ℕ} (hm : PrimeAP.Good q) : PrimeAP.width q ≤ 26 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem blockPoly_mul_fit3 {q k cs t i j : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ht : (t + 1) * cs ≤ PrimeAP.span q k) (hj : j ≤ t) :
    Fits 64 (2 * cs) (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff j).coeff := by
  intro u _
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (blockPoly cs (SP3 q 1).coeff i).coeff a * (blockPoly cs (SP3 q k).coeff j).coeff b) u]
  have hstep : (∑ p ∈ Finset.range (u + 1),
      (blockPoly cs (SP3 q 1).coeff i).coeff p *
      (blockPoly cs (SP3 q k).coeff j).coeff (u - p)) ≤
      (∑ p ∈ Finset.range (u + 1),
        (if p < cs then (SP3 q 1).coeff (i * cs + p) else 0) * 2 ^ PrimeAP.width q) := by
    apply Finset.sum_le_sum
    intro p _
    rw [blockPoly_coeff, blockPoly_coeff]
    by_cases hp : p < cs
    · simp only [hp, ite_true]
      by_cases hq : u - p < cs
      · simp only [hq, ite_true]
        have hlt : j * cs + (u - p) < PrimeAP.span q k := by
          have : j * cs + cs ≤ (t + 1) * cs := by
            have := Nat.mul_le_mul_right cs hj
            nlinarith
          omega
        exact Nat.mul_le_mul_left _ (hfk _ hlt).le
      · simp [hq]
    · simp [hp]
  have hsum_le : (∑ p ∈ Finset.range (u + 1), if p < cs then (SP3 q 1).coeff (i * cs + p) else 0) ≤
      HistTile.bound + 1 := by
    have h1 : (∑ p ∈ Finset.range (u + 1), if p < cs then (SP3 q 1).coeff (i * cs + p) else 0) ≤
        ∑ p ∈ Finset.range cs, (SP3 q 1).coeff (i * cs + p) := by
      have hfilt : (∑ p ∈ Finset.range (u + 1), if p < cs then (SP3 q 1).coeff (i * cs + p) else 0) =
          ∑ p ∈ (Finset.range (u + 1)).filter (· < cs), (SP3 q 1).coeff (i * cs + p) := by
        rw [Finset.sum_filter]
      rw [hfilt]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      · intro _ _ _; exact Nat.zero_le _
    have h2 : (∑ p ∈ Finset.range cs, (SP3 q 1).coeff (i * cs + p)) ≤
        ∑ m ∈ Finset.range ((i + 1) * cs), (SP3 q 1).coeff m := by
      have hmul : (i + 1) * cs = i * cs + cs := by ring
      rw [hmul, Finset.sum_range_add]
      exact Nat.le_add_left _ _
    exact (h1.trans h2).trans ((PackedPower.sum_coeff_le _ _).trans (base_total3 q))
  have hmul_le : (∑ p ∈ Finset.range (u + 1),
      (if p < cs then (SP3 q 1).coeff (i * cs + p) else 0) * 2 ^ PrimeAP.width q) ≤
      (HistTile.bound + 1) * 2 ^ PrimeAP.width q := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ hsum_le
  have hpow : 2 ^ PrimeAP.width q ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) (width3_le' hm)
  exact (hstep.trans (hmul_le.trans (Nat.mul_le_mul_left _ hpow))).trans_lt (by norm_num [HistTile.bound])

private theorem blockConvAux_eq {q k cs t : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ht : (t + 1) * cs ≤ PrimeAP.span q k)
    (xs ys : List ℕ)
    (hxs : ∀ i ≤ t, xs.getD i 0 = packed 64 cs (fun r => (SP3 q 1).coeff (i * cs + r)))
    (hys : ∀ j ≤ t, ys.getD j 0 = packed 64 cs (fun r => (SP3 q k).coeff (j * cs + r))) :
    ∀ (m acc : ℕ), m ≤ t + 1 →
      blockConvAux cs xs ys t m acc =
      acc + packed 64 cs (fun r =>
        ∑ i ∈ Finset.range m,
          ((blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff r +
           if i < t then (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - 1 - i)).coeff (cs + r) else 0))
  | 0, acc, _ => by simp [blockConvAux, packed, Packing.word]
  | i + 1, acc, hle => by
    unfold blockConvAux
    dsimp only
    rw [force3_eq]
    have hi : i ≤ t := by omega
    have hti : t - i ≤ t := by omega
    have hsp0 := blockPoly_mul_split cs (SP3 q 1).coeff (SP3 q k).coeff i (t - i)
      (blockPoly_mul_fit3 hm hfk ht hti)
    have ha := hxs i hi
    have hb0 := hys (t - i) hti
    have hacc1 : (if Nat.beq (xs.getD i 0) 0 || Nat.beq (ys.getD (t - i) 0) 0 then acc
        else force3 (Nat.mul (xs.getD i 0) (ys.getD (t - i) 0)) fun p =>
             force3 (ScalarLayers.trim 64 cs p) fun lo => Nat.add acc lo) =
        acc + packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff := by
      split_ifs with hz
      · have hprod0 : xs.getD i 0 * ys.getD (t - i) 0 = 0 := by
          rcases Bool.or_eq_true_iff.mp hz with h1 | h2
          · rw [Nat.eq_of_beq_eq_true h1, Nat.zero_mul]
          · rw [Nat.eq_of_beq_eq_true h2, Nat.mul_zero]
        have htrim0 : ScalarLayers.trim 64 cs (xs.getD i 0 * ys.getD (t - i) 0) = 0 := by
          rw [hprod0, ScalarLayers.trim_eq]; exact Nat.zero_mod ((2 ^ 64) ^ cs)
        rw [ha, hb0] at htrim0
        rw [hsp0.1] at htrim0
        rw [htrim0, Nat.add_zero]
      · simp only [force3_eq]
        change acc + ScalarLayers.trim 64 cs (xs.getD i 0 * ys.getD (t - i) 0) = _
        rw [ha, hb0, hsp0.1]
    rw [hacc1]
    by_cases hilt : i < t
    · have hblt : Nat.blt i t = true := Nat.blt_eq.mpr hilt
      simp only [hblt, ite_true]
      have hti1 : t - 1 - i ≤ t := by omega
      have hsp1 := blockPoly_mul_split cs (SP3 q 1).coeff (SP3 q k).coeff i (t - 1 - i)
        (blockPoly_mul_fit3 hm hfk ht hti1)
      have hb1 := hys (t - 1 - i) hti1
      have hstep : (if Nat.beq (xs.getD i 0) 0 || Nat.beq (ys.getD (t - 1 - i) 0) 0 then
            blockConvAux cs xs ys t i (acc + packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff)
          else
            force3 (Nat.mul (xs.getD i 0) (ys.getD (t - 1 - i) 0)) fun p =>
            force3 (p >>> (64 * cs)) fun hi =>
            force3 (Nat.add (acc + packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff) hi) fun acc2 =>
              blockConvAux cs xs ys t i acc2) =
          blockConvAux cs xs ys t i
            (acc + packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff +
             packed 64 cs (fun r => (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - 1 - i)).coeff (cs + r))) := by
        split_ifs with hz
        · have hprod0 : xs.getD i 0 * ys.getD (t - 1 - i) 0 = 0 := by
            rcases Bool.or_eq_true_iff.mp hz with h1 | h2
            · rw [Nat.eq_of_beq_eq_true h1, Nat.zero_mul]
            · rw [Nat.eq_of_beq_eq_true h2, Nat.mul_zero]
          have hhi0 : (xs.getD i 0 * ys.getD (t - 1 - i) 0) >>> (64 * cs) = 0 := by
            rw [hprod0, Nat.shiftRight_eq_div_pow, Nat.zero_div]
          rw [ha, hb1, hsp1.2] at hhi0
          rw [hhi0, Nat.add_zero]
        · simp only [force3_eq]
          change blockConvAux cs xs ys t i
            ((acc + _) + ((xs.getD i 0 * ys.getD (t - 1 - i) 0) >>> (64 * cs))) = _
          rw [ha, hb1, hsp1.2]
      rw [hstep, blockConvAux_eq hm hfk ht xs ys hxs hys i _ (by omega)]
      have hpack : packed 64 cs (fun r => ∑ j ∈ Finset.range (i + 1),
          ((blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - j)).coeff r +
           if j < t then (blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - 1 - j)).coeff (cs + r) else 0)) =
          packed 64 cs (fun r => ∑ j ∈ Finset.range i,
            ((blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - j)).coeff r +
             if j < t then (blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - 1 - j)).coeff (cs + r) else 0)) +
          packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff +
          packed 64 cs (fun r => (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - 1 - i)).coeff (cs + r)) := by
        symm
        rw [WordOps.pack_add, WordOps.pack_add]
        apply WordOps.pack_congr; intro r _
        rw [Finset.sum_range_succ, ite_eq_left hilt]; ring
      rw [hpack]; ring
    · have hblt : Nat.blt i t = false := by
        cases hq : Nat.blt i t with
        | false => rfl
        | true => exact (hilt (Nat.blt_eq.mp hq)).elim
      simp only [hblt, Bool.false_eq_true, ite_false]
      rw [blockConvAux_eq hm hfk ht xs ys hxs hys i _ (by omega)]
      have hpack : packed 64 cs (fun r => ∑ j ∈ Finset.range (i + 1),
          ((blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - j)).coeff r +
           if j < t then (blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - 1 - j)).coeff (cs + r) else 0)) =
          packed 64 cs (fun r => ∑ j ∈ Finset.range i,
            ((blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - j)).coeff r +
             if j < t then (blockPoly cs (SP3 q 1).coeff j * blockPoly cs (SP3 q k).coeff (t - 1 - j)).coeff (cs + r) else 0)) +
          packed 64 cs (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff := by
        symm
        rw [WordOps.pack_add]
        apply WordOps.pack_congr; intro r _
        rw [Finset.sum_range_succ, ite_eq_right hilt, Nat.add_zero]
      rw [hpack]; ring

private theorem blockPoly_sum_coeff (cs t : ℕ) (f : ℕ → ℕ) (u : ℕ) :
    (∑ i ∈ Finset.range (t + 1), blockPoly cs f i * Polynomial.X ^ (i * cs)).coeff u =
      if u < (t + 1) * cs then f u else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hu : u < (t + 1) * cs
  · rw [ite_eq_left hu]
    have hcs : 0 < cs := by
      by_contra h0; have : cs = 0 := by omega
      subst this; simp at hu
    let i0 := u / cs
    have hi0 : i0 < t + 1 := (Nat.div_lt_iff_lt_mul hcs).mpr hu
    rw [Finset.sum_eq_single i0]
    · rw [Polynomial.coeff_mul_X_pow']
      have hge : i0 * cs ≤ u := by dsimp [i0]; rw [Nat.mul_comm]; exact Nat.mul_div_le u cs
      rw [ite_eq_left hge, blockPoly_coeff]
      have hsub : u - i0 * cs < cs := by
        have hdm := Nat.div_add_mod u cs
        have hlt := Nat.mod_lt u hcs
        dsimp [i0]; rw [Nat.mul_comm (u / cs)]; omega
      rw [ite_eq_left hsub, Nat.add_sub_of_le hge]
    · intro i _ hne
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hge
      · rw [blockPoly_coeff]
        have hnot : ¬ (u - i * cs < cs) := by
          intro hlt
          have heq : i = i0 := by
            dsimp [i0]
            have h1 : i * cs ≤ u := hge
            have h2 : u < (i + 1) * cs := by rw [Nat.add_mul, Nat.one_mul]; omega
            have hdm := Nat.div_add_mod u cs
            rw [Nat.mul_comm cs (u / cs)] at hdm
            have hltm := Nat.mod_lt u hcs
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with hlt' | hgt'
            · have : (i + 1) * cs ≤ (u / cs) * cs := Nat.mul_le_mul_right cs hlt'
              omega
            · have : (u / cs + 1) * cs ≤ i * cs := Nat.mul_le_mul_right cs hgt'
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
          exact hne heq
        rw [ite_eq_right hnot]
      · rfl
    · intro hnot; exact (hnot (Finset.mem_range.mpr hi0)).elim
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro i hi
    have hilt := Finset.mem_range.mp hi
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hge
    · rw [blockPoly_coeff]
      have hnot : ¬ (u - i * cs < cs) := by
        have : (i + 1) * cs ≤ (t + 1) * cs := Nat.mul_le_mul_right cs (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [ite_eq_right hnot]
    · rfl

private theorem blockPoly_conv_eq (P Q : Polynomial ℕ) (cs t r : ℕ) (hr : r < cs) :
    (∑ i ∈ Finset.range (t + 1),
      ((blockPoly cs P.coeff i * blockPoly cs Q.coeff (t - i)).coeff r +
       if i < t then (blockPoly cs P.coeff i * blockPoly cs Q.coeff (t - 1 - i)).coeff (cs + r) else 0)) =
    (P * Q).coeff (t * cs + r) := by
  let PA := ∑ i ∈ Finset.range (t + 1), blockPoly cs P.coeff i * Polynomial.X ^ (i * cs)
  let PB := ∑ j ∈ Finset.range (t + 1), blockPoly cs Q.coeff j * Polynomial.X ^ (j * cs)
  have htr : (PA * PB).coeff (t * cs + r) = (P * Q).coeff (t * cs + r) := by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PA.coeff a * PB.coeff b),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * Q.coeff b)]
    apply Finset.sum_congr rfl
    intro p hp
    have hle : p ≤ t * cs + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hlt1 : p < (t + 1) * cs := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt2 : t * cs + r - p < (t + 1) * cs := by rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [PA, PB, blockPoly_sum_coeff, hlt1, hlt2, ite_true]
  rw [← htr]
  have hexp : PA * PB = ∑ i ∈ Finset.range (t + 1), ∑ j ∈ Finset.range (t + 1),
      (blockPoly cs P.coeff i * blockPoly cs Q.coeff j) *
      Polynomial.X ^ ((i + j) * cs) := by
    dsimp [PA, PB]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Nat.add_mul, pow_add]; ring
  rw [hexp, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have hilt : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.finsetSum_coeff]
  have hterm (j : ℕ) : ((blockPoly cs P.coeff i * blockPoly cs Q.coeff j) *
      Polynomial.X ^ ((i + j) * cs)).coeff (t * cs + r) =
      if j = t - i then (blockPoly cs P.coeff i * blockPoly cs Q.coeff (t - i)).coeff r
      else if i < t ∧ j = t - 1 - i then
        (blockPoly cs P.coeff i * blockPoly cs Q.coeff (t - 1 - i)).coeff (cs + r)
      else 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    by_cases h1 : j = t - i
    · subst h1
      have heq : (i + (t - i)) * cs = t * cs := by rw [Nat.add_sub_of_le hilt]
      rw [heq, ite_eq_left (by omega), ite_eq_left rfl, Nat.add_sub_cancel_left]
    · rw [ite_eq_right h1]
      by_cases h2 : i < t ∧ j = t - 1 - i
      · rcases h2 with ⟨hit, rfl⟩
        have heq : (i + (t - 1 - i)) * cs = (t - 1) * cs := by congr 1; omega
        have hsub : t * cs + r - (t - 1) * cs = cs + r := by
          have : t * cs = (t - 1) * cs + cs := by
            cases t with
            | zero => omega
            | succ t' => simp [Nat.add_mul]
          omega
        rw [heq, ite_eq_left (by omega), ite_eq_left ⟨hit, rfl⟩, hsub]
      · rw [ite_eq_right h2]
        split_ifs with hge
        · apply blockPoly_mul_vanish
          have hij : i + j + 2 ≤ t := by
            have hle_t : i + j ≤ t := by
              by_contra hgt
              have : (t + 1) * cs ≤ (i + j) * cs := Nat.mul_le_mul_right cs (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            omega
          have hmul : (i + j) * cs + 2 * cs ≤ t * cs := by
            have := Nat.mul_le_mul_right cs hij
            rw [Nat.add_mul] at this
            exact this
          omega
        · rfl
  simp_rw [hterm]
  by_cases hit : i < t
  · have hm1 : t - i ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hm2 : t - 1 - i ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
    have hne : t - 1 - i ≠ t - i := by omega
    rw [ite_eq_left hit, Finset.sum_eq_add (t - i) (t - 1 - i) hne.symm]
    · simp [hit, hne]
    · intro j _ hne1; simp [hne1.1, hne1.2]
    · intro h; exact (h hm1).elim
    · intro h; exact (h hm2).elim
  · rw [ite_eq_right hit, Nat.add_zero]
    rw [Finset.sum_eq_single (t - i)]
    · simp
    · intro j _ hne; simp [hne, hit]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem poly_mul_comm (P Q : Polynomial ℕ) : P * Q = Q * P := mul_comm P Q

private theorem blockConv3_ok_of {q k cs t : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ht : (t + 1) * cs ≤ PrimeAP.span q k)
    (xs ys : List ℕ)
    (hxs : ∀ i ≤ t, xs.getD i 0 = packed 64 cs (fun r => (SP3 q 1).coeff (i * cs + r)))
    (hys : ∀ j ≤ t, ys.getD j 0 = packed 64 cs (fun r => (SP3 q k).coeff (j * cs + r))) :
    blockConvAux cs xs ys t (t + 1) 0 =
      packed 64 cs (fun r => (SP3 q (k + 1)).coeff (t * cs + r)) := by
  have hmul : SP3 q 1 * SP3 q k = SP3 q (k + 1) :=
    (poly_mul_comm (SP3 q 1) (SP3 q k)).trans (scalar_add3 q k 1).symm
  have hconv : ∀ r < cs,
      (∑ i ∈ Finset.range (t + 1),
        ((blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - i)).coeff r +
         if i < t then (blockPoly cs (SP3 q 1).coeff i * blockPoly cs (SP3 q k).coeff (t - 1 - i)).coeff (cs + r) else 0)) =
      (SP3 q (k + 1)).coeff (t * cs + r) := fun r hr =>
    (blockPoly_conv_eq (SP3 q 1) (SP3 q k) cs t r hr).trans
      (congrArg (fun p : Polynomial ℕ => p.coeff (t * cs + r)) hmul)
  exact (blockConvAux_eq hm hfk ht xs ys hxs hys (t + 1) 0 le_rfl).trans
    ((Nat.zero_add _).trans (WordOps.pack_congr 64 cs hconv))

theorem blockConv3_ok {q k t : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (ht : (t + 1) * chunkSlots ≤ PrimeAP.span q k)
    (xs ys : List ℕ)
    (hxs : ∀ i ≤ t, ScalarBlockOK q 1 i (xs.getD i 0))
    (hys : ∀ j ≤ t, ScalarBlockOK q k j (ys.getD j 0)) :
    ScalarBlockOK q (k + 1) t (blockConv3 xs ys t) :=
  blockConv3_ok_of hm hfk ht xs ys hxs hys

def checkBlockFits3 (q k t v : ℕ) : Bool :=
  let n := PrimeAP.span q k
  let s := t * chunkSlots
  if Nat.ble n s then true
  else
    let len := min chunkSlots (n - s)
    ScalarLayers.fitsTest (PrimeAP.width q) len (ScalarLayers.trim 64 len v)

private theorem blockFits_sound_of {q k cs t v : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (hblk : v = packed 64 cs (fun r => (SP3 q (k + 1)).coeff (t * cs + r)))
    (hok : (if Nat.ble (PrimeAP.span q (k + 1)) (t * cs) then true
      else ScalarLayers.fitsTest (PrimeAP.width q) (min cs (PrimeAP.span q (k + 1) - t * cs))
        (ScalarLayers.trim 64 (min cs (PrimeAP.span q (k + 1) - t * cs)) v)) = true) :
    ∀ i, t * cs ≤ i → i < (t + 1) * cs → i < PrimeAP.span q (k + 1) →
      (SP3 q (k + 1)).coeff i < 2 ^ PrimeAP.width q := by
  intro i hlo hhi hlt
  have hnot : Nat.ble (PrimeAP.span q (k + 1)) (t * cs) = false := by
    cases hq : Nat.ble (PrimeAP.span q (k + 1)) (t * cs) with
    | false => rfl
    | true => have := Nat.ble_eq.mp hq; omega
  simp only [hnot, Bool.false_eq_true, ite_false] at hok
  let len := min cs (PrimeAP.span q (k + 1) - t * cs)
  have hlen_le : len ≤ cs := min_le_left _ _
  have hwide : Fits 64 len (fun r => (SP3 q (k + 1)).coeff (t * cs + r)) := by
    intro r hr
    have hidx : t * cs + r < PrimeAP.span q (k + 1) := by
      have : r < PrimeAP.span q (k + 1) - t * cs := hr.trans_le (min_le_right _ _)
      omega
    rw [scalar_add3 q k 1]
    have h := PackedPower.product_coeff_le (SP3 q k) (SP3 q 1)
      (hidx.trans_le (span3_le (Nat.le_succ k))) (fun j hj => (hfk j hj).le)
    exact (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (width3_le' hm))
      (base_total3 q))).trans_lt (by norm_num [HistTile.bound])
  have htrim : ScalarLayers.trim 64 len v = packed 64 len (fun r => (SP3 q (k + 1)).coeff (t * cs + r)) := by
    rw [hblk, ScalarLayers.trim_eq]
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hlen_le
    have hsp := Packing.split (2 ^ 64) len rem (fun r => (SP3 q (k + 1)).coeff (t * cs + r))
    rw [← hrem] at hsp
    change (Packing.word (2 ^ 64) cs _) % ((2 ^ 64) ^ len) = _
    rw [hsp, Nat.mul_comm ((2 ^ 64) ^ len), Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Packing.word_bound (2 ^ 64) len _ (by decide) hwide)
  rw [htrim] at hok
  have hfit := ScalarLayers.of_fits ((width3_le' hm).trans (by decide))
    (fun r => (SP3 q (k + 1)).coeff (t * cs + r)) hwide hok
  have hr : i - t * cs < len := by
    dsimp [len]
    rw [lt_min_iff]
    have hmul : (t + 1) * cs = t * cs + cs := by ring
    omega
  have heq : t * cs + (i - t * cs) = i := Nat.add_sub_of_le hlo
  simpa only [heq] using hfit (i - t * cs) hr

theorem blockFits_sound {q k t v : ℕ} (hm : PrimeAP.Good q)
    (hfk : Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff)
    (hblk : ScalarBlockOK q (k + 1) t v)
    (hok : checkBlockFits3 q (k + 1) t v = true) :
    ∀ i, t * chunkSlots ≤ i → i < (t + 1) * chunkSlots → i < PrimeAP.span q (k + 1) →
      (SP3 q (k + 1)).coeff i < 2 ^ PrimeAP.width q :=
  blockFits_sound_of (cs := chunkSlots) hm hfk hblk hok

theorem fits_of_blocks3 {q k B : ℕ} (hcov : PrimeAP.span q k ≤ B * chunkSlots)
    (h : ∀ t < B, ∀ i, t * chunkSlots ≤ i → i < (t + 1) * chunkSlots → i < PrimeAP.span q k →
      (SP3 q k).coeff i < 2 ^ PrimeAP.width q) :
    Fits (PrimeAP.width q) (PrimeAP.span q k) (SP3 q k).coeff := by
  intro i hi
  have ht : i / chunkSlots < B :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < chunkSlots)).mpr (hi.trans_le hcov)
  have h1 : (i / chunkSlots) * chunkSlots ≤ i := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le i chunkSlots
  have h2 : i < (i / chunkSlots + 1) * chunkSlots := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have hdm := Nat.div_add_mod i chunkSlots
    have hlt := Nat.mod_lt i (by decide : 0 < chunkSlots)
    omega
  exact h (i / chunkSlots) ht i h1 h2 hi

theorem scalarFits3_of_layers {q : ℕ}
    (h1 : Fits (PrimeAP.width q) (PrimeAP.span q 1) (SP3 q 1).coeff)
    (h2 : Fits (PrimeAP.width q) (PrimeAP.span q 2) (SP3 q 2).coeff)
    (h3 : Fits (PrimeAP.width q) (PrimeAP.span q 3) (SP3 q 3).coeff)
    (h4 : Fits (PrimeAP.width q) (PrimeAP.span q 4) (SP3 q 4).coeff)
    (h5 : Fits (PrimeAP.width q) (PrimeAP.span q 5) (SP3 q 5).coeff)
    (h6 : Fits (PrimeAP.width q) (PrimeAP.span q 6) (SP3 q 6).coeff)
    (h7 : Fits (PrimeAP.width q) (PrimeAP.span q 7) (SP3 q 7).coeff) :
    ScalarFits3 q := by
  have hall : ∀ n, 1 ≤ n → n ≤ 7 → Fits (PrimeAP.width q) (PrimeAP.span q n) (SP3 q n).coeff := by
    intro n hlo hhi
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  intro m
  exact hall (m.val + 1) (by omega) (by omega)

end PrimeAP.Assemble3

