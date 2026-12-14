import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeCertificate
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q25Blocks
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

namespace SourceCertifiedBlocks25Details
end SourceCertifiedBlocks25Details
open SourceCertifiedBlocks25Details

private noncomputable def SourceCertifiedBlocks25Details.segment0D10 : HistBank.Block 25 10 0 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b0x6 Q25Hist.b64x6) (HistBank.join Q25Hist.b128x6 Q25Hist.b192x6)) (HistBank.join (HistBank.join Q25Hist.b256x6 Q25Hist.b320x6) (HistBank.join Q25Hist.b384x6 Q25Hist.b448x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b512x6 Q25Hist.b576x6) (HistBank.join Q25Hist.b640x6 Q25Hist.b704x6)) (HistBank.join (HistBank.join Q25Hist.b768x6 Q25Hist.b832x6) (HistBank.join Q25Hist.b896x6 Q25Hist.b960x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment1024D10 : HistBank.Block 25 10 1024 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b1024x6 Q25Hist.b1088x6) (HistBank.join Q25Hist.b1152x6 Q25Hist.b1216x6)) (HistBank.join (HistBank.join Q25Hist.b1280x6 Q25Hist.b1344x6) (HistBank.join Q25Hist.b1408x6 Q25Hist.b1472x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b1536x6 Q25Hist.b1600x6) (HistBank.join Q25Hist.b1664x6 Q25Hist.b1728x6)) (HistBank.join (HistBank.join Q25Hist.b1792x6 Q25Hist.b1856x6) (HistBank.join Q25Hist.b1920x6 Q25Hist.b1984x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment0D11 : HistBank.Block 25 11 0 :=
  (HistBank.join segment0D10 segment1024D10)

private noncomputable def SourceCertifiedBlocks25Details.segment2048D10 : HistBank.Block 25 10 2048 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b2048x6 Q25Hist.b2112x6) (HistBank.join Q25Hist.b2176x6 Q25Hist.b2240x6)) (HistBank.join (HistBank.join Q25Hist.b2304x6 Q25Hist.b2368x6) (HistBank.join Q25Hist.b2432x6 Q25Hist.b2496x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b2560x6 Q25Hist.b2624x6) (HistBank.join Q25Hist.b2688x6 Q25Hist.b2752x6)) (HistBank.join (HistBank.join Q25Hist.b2816x6 Q25Hist.b2880x6) (HistBank.join Q25Hist.b2944x6 Q25Hist.b3008x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment3072D10 : HistBank.Block 25 10 3072 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b3072x6 Q25Hist.b3136x6) (HistBank.join Q25Hist.b3200x6 Q25Hist.b3264x6)) (HistBank.join (HistBank.join Q25Hist.b3328x6 Q25Hist.b3392x6) (HistBank.join Q25Hist.b3456x6 Q25Hist.b3520x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b3584x6 Q25Hist.b3648x6) (HistBank.join Q25Hist.b3712x6 Q25Hist.b3776x6)) (HistBank.join (HistBank.join Q25Hist.b3840x6 Q25Hist.b3904x6) (HistBank.join Q25Hist.b3968x6 Q25Hist.b4032x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment2048D11 : HistBank.Block 25 11 2048 :=
  (HistBank.join segment2048D10 segment3072D10)

private noncomputable def SourceCertifiedBlocks25Details.segment0D12 : HistBank.Block 25 12 0 :=
  (HistBank.join segment0D11 segment2048D11)

private noncomputable def SourceCertifiedBlocks25Details.segment4096D10 : HistBank.Block 25 10 4096 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b4096x6 Q25Hist.b4160x6) (HistBank.join Q25Hist.b4224x6 Q25Hist.b4288x6)) (HistBank.join (HistBank.join Q25Hist.b4352x6 Q25Hist.b4416x6) (HistBank.join Q25Hist.b4480x6 Q25Hist.b4544x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b4608x6 Q25Hist.b4672x6) (HistBank.join Q25Hist.b4736x6 Q25Hist.b4800x6)) (HistBank.join (HistBank.join Q25Hist.b4864x6 Q25Hist.b4928x6) (HistBank.join Q25Hist.b4992x6 Q25Hist.b5056x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment5120D10 : HistBank.Block 25 10 5120 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b5120x6 Q25Hist.b5184x6) (HistBank.join Q25Hist.b5248x6 Q25Hist.b5312x6)) (HistBank.join (HistBank.join Q25Hist.b5376x6 Q25Hist.b5440x6) (HistBank.join Q25Hist.b5504x6 Q25Hist.b5568x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b5632x6 Q25Hist.b5696x6) (HistBank.join Q25Hist.b5760x6 Q25Hist.b5824x6)) (HistBank.join (HistBank.join Q25Hist.b5888x6 Q25Hist.b5952x6) (HistBank.join Q25Hist.b6016x6 Q25Hist.b6080x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment4096D11 : HistBank.Block 25 11 4096 :=
  (HistBank.join segment4096D10 segment5120D10)

private noncomputable def SourceCertifiedBlocks25Details.segment6144D10 : HistBank.Block 25 10 6144 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b6144x6 Q25Hist.b6208x6) (HistBank.join Q25Hist.b6272x6 Q25Hist.b6336x6)) (HistBank.join (HistBank.join Q25Hist.b6400x6 Q25Hist.b6464x6) (HistBank.join Q25Hist.b6528x6 Q25Hist.b6592x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b6656x6 Q25Hist.b6720x6) (HistBank.join Q25Hist.b6784x6 Q25Hist.b6848x6)) (HistBank.join (HistBank.join Q25Hist.b6912x6 Q25Hist.b6976x6) (HistBank.join Q25Hist.b7040x6 Q25Hist.b7104x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment7168D10 : HistBank.Block 25 10 7168 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b7168x6 Q25Hist.b7232x6) (HistBank.join Q25Hist.b7296x6 Q25Hist.b7360x6)) (HistBank.join (HistBank.join Q25Hist.b7424x6 Q25Hist.b7488x6) (HistBank.join Q25Hist.b7552x6 Q25Hist.b7616x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b7680x6 Q25Hist.b7744x6) (HistBank.join Q25Hist.b7808x6 Q25Hist.b7872x6)) (HistBank.join (HistBank.join Q25Hist.b7936x6 Q25Hist.b8000x6) (HistBank.join Q25Hist.b8064x6 Q25Hist.b8128x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment6144D11 : HistBank.Block 25 11 6144 :=
  (HistBank.join segment6144D10 segment7168D10)

private noncomputable def SourceCertifiedBlocks25Details.segment4096D12 : HistBank.Block 25 12 4096 :=
  (HistBank.join segment4096D11 segment6144D11)

private noncomputable def SourceCertifiedBlocks25Details.segment0D13 : HistBank.Block 25 13 0 :=
  (HistBank.join segment0D12 segment4096D12)

private noncomputable def SourceCertifiedBlocks25Details.segment8192D10 : HistBank.Block 25 10 8192 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b8192x6 Q25Hist.b8256x6) (HistBank.join Q25Hist.b8320x6 Q25Hist.b8384x6)) (HistBank.join (HistBank.join Q25Hist.b8448x6 Q25Hist.b8512x6) (HistBank.join Q25Hist.b8576x6 Q25Hist.b8640x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b8704x6 Q25Hist.b8768x6) (HistBank.join Q25Hist.b8832x6 Q25Hist.b8896x6)) (HistBank.join (HistBank.join Q25Hist.b8960x6 Q25Hist.b9024x6) (HistBank.join Q25Hist.b9088x6 Q25Hist.b9152x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment9216D10 : HistBank.Block 25 10 9216 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b9216x6 Q25Hist.b9280x6) (HistBank.join Q25Hist.b9344x6 Q25Hist.b9408x6)) (HistBank.join (HistBank.join Q25Hist.b9472x6 Q25Hist.b9536x6) (HistBank.join Q25Hist.b9600x6 Q25Hist.b9664x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b9728x6 Q25Hist.b9792x6) (HistBank.join Q25Hist.b9856x6 Q25Hist.b9920x6)) (HistBank.join (HistBank.join Q25Hist.b9984x6 Q25Hist.b10048x6) (HistBank.join Q25Hist.b10112x6 Q25Hist.b10176x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment8192D11 : HistBank.Block 25 11 8192 :=
  (HistBank.join segment8192D10 segment9216D10)

private noncomputable def SourceCertifiedBlocks25Details.segment10240D10 : HistBank.Block 25 10 10240 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b10240x6 Q25Hist.b10304x6) (HistBank.join Q25Hist.b10368x6 Q25Hist.b10432x6)) (HistBank.join (HistBank.join Q25Hist.b10496x6 Q25Hist.b10560x6) (HistBank.join Q25Hist.b10624x6 Q25Hist.b10688x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b10752x6 Q25Hist.b10816x6) (HistBank.join Q25Hist.b10880x6 Q25Hist.b10944x6)) (HistBank.join (HistBank.join Q25Hist.b11008x6 Q25Hist.b11072x6) (HistBank.join Q25Hist.b11136x6 Q25Hist.b11200x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment11264D10 : HistBank.Block 25 10 11264 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b11264x6 Q25Hist.b11328x6) (HistBank.join Q25Hist.b11392x6 Q25Hist.b11456x6)) (HistBank.join (HistBank.join Q25Hist.b11520x6 Q25Hist.b11584x6) (HistBank.join Q25Hist.b11648x6 Q25Hist.b11712x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b11776x6 Q25Hist.b11840x6) (HistBank.join Q25Hist.b11904x6 Q25Hist.b11968x6)) (HistBank.join (HistBank.join Q25Hist.b12032x6 Q25Hist.b12096x6) (HistBank.join Q25Hist.b12160x6 Q25Hist.b12224x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment10240D11 : HistBank.Block 25 11 10240 :=
  (HistBank.join segment10240D10 segment11264D10)

private noncomputable def SourceCertifiedBlocks25Details.segment8192D12 : HistBank.Block 25 12 8192 :=
  (HistBank.join segment8192D11 segment10240D11)

private noncomputable def SourceCertifiedBlocks25Details.segment12288D10 : HistBank.Block 25 10 12288 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b12288x6 Q25Hist.b12352x6) (HistBank.join Q25Hist.b12416x6 Q25Hist.b12480x6)) (HistBank.join (HistBank.join Q25Hist.b12544x6 Q25Hist.b12608x6) (HistBank.join Q25Hist.b12672x6 Q25Hist.b12736x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b12800x6 Q25Hist.b12864x6) (HistBank.join Q25Hist.b12928x6 Q25Hist.b12992x6)) (HistBank.join (HistBank.join Q25Hist.b13056x6 Q25Hist.b13120x6) (HistBank.join Q25Hist.b13184x6 Q25Hist.b13248x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment13312D10 : HistBank.Block 25 10 13312 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b13312x6 Q25Hist.b13376x6) (HistBank.join Q25Hist.b13440x6 Q25Hist.b13504x6)) (HistBank.join (HistBank.join Q25Hist.b13568x6 Q25Hist.b13632x6) (HistBank.join Q25Hist.b13696x6 Q25Hist.b13760x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b13824x6 Q25Hist.b13888x6) (HistBank.join Q25Hist.b13952x6 Q25Hist.b14016x6)) (HistBank.join (HistBank.join Q25Hist.b14080x6 Q25Hist.b14144x6) (HistBank.join Q25Hist.b14208x6 Q25Hist.b14272x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment12288D11 : HistBank.Block 25 11 12288 :=
  (HistBank.join segment12288D10 segment13312D10)

private noncomputable def SourceCertifiedBlocks25Details.segment14336D10 : HistBank.Block 25 10 14336 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b14336x6 Q25Hist.b14400x6) (HistBank.join Q25Hist.b14464x6 Q25Hist.b14528x6)) (HistBank.join (HistBank.join Q25Hist.b14592x6 Q25Hist.b14656x6) (HistBank.join Q25Hist.b14720x6 Q25Hist.b14784x6))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b14848x6 Q25Hist.b14912x6) (HistBank.join Q25Hist.b14976x6 Q25Hist.b15040x6)) (HistBank.join (HistBank.join Q25Hist.b15104x6 Q25Hist.b15168x6) (HistBank.join Q25Hist.b15232x6 Q25Hist.b15296x6))))

private noncomputable def SourceCertifiedBlocks25Details.segment15360D10 : HistBank.Block 25 10 15360 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b15360x6 Q25Hist.b15424x6) (HistBank.join Q25Hist.b15488x6 Q25Hist.b15552x6)) (HistBank.join (HistBank.join Q25Hist.b15616x6 (HistBank.join Q25Hist.b15680x5 Q25Hist.b15712x5)) (HistBank.join (HistBank.join Q25Hist.b15744x5 Q25Hist.b15776x5) (HistBank.join Q25Hist.b15808x5 Q25Hist.b15840x5)))) (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b15872x5 Q25Hist.b15904x5) (HistBank.join Q25Hist.b15936x5 Q25Hist.b15968x5)) (HistBank.join (HistBank.join Q25Hist.b16000x5 Q25Hist.b16032x5) (HistBank.join Q25Hist.b16064x5 Q25Hist.b16096x5))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16128x5 Q25Hist.b16160x5) (HistBank.join Q25Hist.b16192x5 Q25Hist.b16224x5)) (HistBank.join (HistBank.join Q25Hist.b16256x5 Q25Hist.b16288x5) (HistBank.join Q25Hist.b16320x5 Q25Hist.b16352x5)))))

private noncomputable def SourceCertifiedBlocks25Details.segment14336D11 : HistBank.Block 25 11 14336 :=
  (HistBank.join segment14336D10 segment15360D10)

private noncomputable def SourceCertifiedBlocks25Details.segment12288D12 : HistBank.Block 25 12 12288 :=
  (HistBank.join segment12288D11 segment14336D11)

private noncomputable def SourceCertifiedBlocks25Details.segment8192D13 : HistBank.Block 25 13 8192 :=
  (HistBank.join segment8192D12 segment12288D12)

private noncomputable def SourceCertifiedBlocks25Details.segment0D14 : HistBank.Block 25 14 0 :=
  (HistBank.join segment0D13 segment8192D13)

private noncomputable def SourceCertifiedBlocks25Details.segment16384D10 : HistBank.Block 25 10 16384 :=
  (HistBank.join (HistBank.join (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16384x4 Q25Hist.b16400x4) (HistBank.join Q25Hist.b16416x4 Q25Hist.b16432x4)) (HistBank.join (HistBank.join Q25Hist.b16448x4 Q25Hist.b16464x4) (HistBank.join Q25Hist.b16480x4 Q25Hist.b16496x4))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16512x4 Q25Hist.b16528x4) (HistBank.join Q25Hist.b16544x4 Q25Hist.b16560x4)) (HistBank.join (HistBank.join Q25Hist.b16576x4 Q25Hist.b16592x4) (HistBank.join Q25Hist.b16608x4 Q25Hist.b16624x4)))) (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16640x4 Q25Hist.b16656x4) (HistBank.join Q25Hist.b16672x4 Q25Hist.b16688x4)) (HistBank.join (HistBank.join Q25Hist.b16704x4 Q25Hist.b16720x4) (HistBank.join Q25Hist.b16736x4 Q25Hist.b16752x4))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16768x4 Q25Hist.b16784x4) (HistBank.join Q25Hist.b16800x4 Q25Hist.b16816x4)) (HistBank.join (HistBank.join Q25Hist.b16832x4 Q25Hist.b16848x4) (HistBank.join Q25Hist.b16864x4 Q25Hist.b16880x4))))) (HistBank.join (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b16896x4 Q25Hist.b16912x4) (HistBank.join Q25Hist.b16928x4 Q25Hist.b16944x4)) (HistBank.join (HistBank.join Q25Hist.b16960x4 Q25Hist.b16976x4) (HistBank.join Q25Hist.b16992x4 Q25Hist.b17008x4))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b17024x4 Q25Hist.b17040x4) (HistBank.join Q25Hist.b17056x4 Q25Hist.b17072x4)) (HistBank.join (HistBank.join Q25Hist.b17088x4 (HistBank.join Q25Hist.b17104x3 Q25Hist.b17112x3)) (HistBank.join (HistBank.join Q25Hist.b17120x3 Q25Hist.b17128x3) (HistBank.join Q25Hist.b17136x3 Q25Hist.b17144x3))))) (HistBank.join (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b17152x3 Q25Hist.b17160x3) (HistBank.join Q25Hist.b17168x3 Q25Hist.b17176x3)) (HistBank.join (HistBank.join Q25Hist.b17184x3 Q25Hist.b17192x3) (HistBank.join Q25Hist.b17200x3 Q25Hist.b17208x3))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b17216x3 Q25Hist.b17224x3) (HistBank.join Q25Hist.b17232x3 Q25Hist.b17240x3)) (HistBank.join (HistBank.join Q25Hist.b17248x3 Q25Hist.b17256x3) (HistBank.join Q25Hist.b17264x3 Q25Hist.b17272x3)))) (HistBank.join (HistBank.join (HistBank.join (HistBank.join Q25Hist.b17280x3 Q25Hist.b17288x3) (HistBank.join Q25Hist.b17296x3 Q25Hist.b17304x3)) (HistBank.join (HistBank.join Q25Hist.b17312x3 Q25Hist.b17320x3) (HistBank.join Q25Hist.b17328x3 Q25Hist.b17336x3))) (HistBank.join (HistBank.join (HistBank.join Q25Hist.b17344x3 Q25Hist.b17352x3) (HistBank.join Q25Hist.b17360x3 (HistBank.join (HistBank.join Q25Hist.b17368x1 (HistBank.empty (by decide) (by decide))) (HistBank.empty (by decide) (by decide))))) (HistBank.empty (by decide) (by decide)))))))

private noncomputable def SourceCertifiedBlocks25Details.segment16384D11 : HistBank.Block 25 11 16384 :=
  (HistBank.join segment16384D10 (HistBank.empty (by decide) (by decide)))

private noncomputable def SourceCertifiedBlocks25Details.segment16384D12 : HistBank.Block 25 12 16384 :=
  (HistBank.join segment16384D11 (HistBank.empty (by decide) (by decide)))

private noncomputable def SourceCertifiedBlocks25Details.segment16384D13 : HistBank.Block 25 13 16384 :=
  (HistBank.join segment16384D12 (HistBank.empty (by decide) (by decide)))

private noncomputable def SourceCertifiedBlocks25Details.segment16384D14 : HistBank.Block 25 14 16384 :=
  (HistBank.join segment16384D13 (HistBank.empty (by decide) (by decide)))

noncomputable def publishedRoot25 : HistBank.Block 25 15 0 :=
  (HistBank.join segment0D14 segment16384D14)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15

def evaluateWord : ℕ → ℕ
  | 0 => 0xffff
  | 1 => 0x577f
  | 2 => 0xdd77
  | 3 => 0x75f7
  | 4 => 0x7f57
  | 5 => 0x6e9b
  | 6 => 0x5ddf
  | 7 => 0xd7d7
  | 8 => 0xe69b
  | 9 => 0xf55f
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 2 j (evaluateWord i) : ℤ) - 2

def recoverWord : ℕ → ℕ
  | 0 => 0x7c77c79999
  | 1 => 0x9879877799
  | 2 => 0x9499499999
  | 3 => 0x7899879779
  | 4 => 0x7897897799
  | 5 => 0x9497c77979
  | 6 => 0x9877899779
  | 7 => 0x7c79497979
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 4 j (recoverWord i) : ℤ) - 8

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 10, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap15.difference c i then 8 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic15
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.Edges PrimePowerAP.TileEdges

def fineEdgePacket {s : ℕ} (m : MicroTable s) : ℕ → ℕ → ℕ
  | 0,j => compact 8 384 96 (atomCuts m j)
  | d+1,j =>
    let n := 256*(1 <<< d)
    fineEdgePacket m d j+(fineEdgePacket m d (j+n) <<< (96*n))

def fineEdgeCheck {s : ℕ} (m : MicroTable s) : ℕ → ℕ → Bool
  | 0,j => tileMatches m (quick s j) && exactEdge (quick s (j+256)) && decide (edgeValue s (j+256) < 2^384)
  | d+1,j => fineEdgeCheck m d j && fineEdgeCheck m d (j+256*(1 <<< d))

theorem fineEdgePacket_eq {R : ℕ+} {s : ℕ} (hs : Covers R 1 (unit s)) (m : MicroTable s)
    (d j : ℕ) (checked : fineEdgeCheck m d j = true) :
    fineEdgePacket m d j = packed 96 (256*2^d) (fun i => atomEdge R (j+i)) := by
  induction d generalizing j with
  | zero =>
    simp only [fineEdgeCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
    rw [fineEdgePacket,atomCuts_eq hs m checked.1.1 checked.1.2 checked.2,pow_zero,mul_one]
    exact compact_eq 8 384 96 (by decide) (by decide) _
      (fun i _ => (min_le_left _ _ : atomEdge R (j+i) ≤ 10^9).trans_lt (by decide))
  | succ d ih =>
    simp only [fineEdgeCheck,Bool.and_eq_true,Nat.one_shiftLeft] at checked
    let n := 256*2^d
    have size : 256*2^(d+1)=n+n := by unfold n; rw [pow_succ]; ring
    rw [fineEdgePacket,Nat.one_shiftLeft,ih j checked.1,ih _ checked.2,size]
    simp only [Nat.shiftLeft_eq,pow_mul,Nat.add_assoc]
    rw [Nat.mul_comm (packed 96 (256*2^d) (fun i => atomEdge R (j+(256*2^d+i))))]
    simpa only [n,pow_mul] using (Packing.split (2^96) n n (fun i => atomEdge R (j+i))).symm

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LaneTools PrimePowerAP.SieveLanes
open PrimePowerAP.BinWindows PrimePowerAP.SharedBand PrimePowerAP.RotateRows

def forcedProjection {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : Block g f) :=
  let n := 1 <<< g
  let b := ncycles q a.width
  let w := q*b
  load (ones w n) fun op =>
  load (remainder q (SieveBank.mu q) (ones 96 n) a.edges) fun r =>
  load (spread g 96 w r g) fun origin =>
  load (spread g a.width w a.data g) fun v =>
  load (reach w op origin (Nat.log2 q+1) v) fun moved =>
  load (ones q (n*b)) fun pattern =>
  load (assemble q w b op pattern moved q) fun rows =>
  compact g w (8*q) rows

theorem forcedProjection_eq {g : ℕ} {f : ℕ → ℕ} (q : ℕ) (a : Block g f) :
    forcedProjection q a = projectedFor q a := by
  simp only [forcedProjection,projectedFor,load_eq]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Period PrimePowerAP.Rank PrimePowerAP.Density

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem profile1385670 : Bounds 1385670 276480 8638410 8914890 :=
  test_sound (ps:=[2, 3, 5, 11, 13, 17, 19]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel)

def prefixStage1385670 : CountStage 2 1385670 := by
  let first : CountStage 2 2 := ⟨rank0 2,initial (by decide)⟩
  let at3 := first.sift 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at5 := at3.sift 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at11 := at5.sift 11 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at13 := at11.sift 13 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at17 := at13.sift 17 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let at19 := at17.sift 19 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact at19

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Rank PrimePowerAP.Period PrimePowerAP.WordOps

theorem rank_blocks {q V a off : ℕ} {f : ℕ → ℕ → ℕ} (hf : RankCorrect q (q*V) f)
    (hq : 1 < q) (ha : a < q) (hc : a.Coprime q) (cop : q.Coprime V)
    (shift : q*(off+1) ≡ a [MOD V]) (start i : ℕ) :
    f a (q*(start+64*(i+1))) = f a (q*start) + cumulative (blockRough V (off+start+1)) i := by
  have ap : 0 < a := by
    by_contra! bad
    have he : a=0 := by omega
    subst a
    have one : q=1 := by simpa using hc
    omega
  have atK (K : ℕ) : f a (q*K) = ∑ j ∈ range K, flag V (off+j) := by
    rw [← hf a ha hc,rank_progression hq ha hc cop shift]
    have r : rank0 q a (q*K) = K := by
      rw [rank0,show q*K+q-a=q-a+q*K by omega,Nat.add_mul_div_left _ _ (by omega : 0 < q),
        Nat.div_eq_of_lt (by omega : q-a < q),zero_add]
    rw [r]
    simp only [prefixCount,total,sum_range_add,Nat.add_sub_cancel_left]
  rw [atK,atK,sum_range_add,cumulative,rough_total]
  congr 1
  apply sum_congr rfl
  intro j _
  simp only [flag,show off+(start+j)+1=off+start+1+j by omega]

def bandPageOk (q a off k num den err p : ℕ) (ps : List ℕ) (f : ℕ → ℕ → ℕ) :=
  let start := 64*2^k*p
  let cnt := f a (q*start)
  let lower := err*den+den*cnt-num*start
  let upper := err*den+num*start-den*cnt
  decide (num*start ≤ err*den+den*cnt ∧ den*cnt ≤ err*den+num*start ∧
    (64*num)*2^k+upper < 2^63 ∧ den*(64*2^k)+lower < 2^63) &&
    rankPageCheck k (64*num) den lower upper (countPage ps (off+start+1) k)

theorem bandPageOk_sound {q a off k num den err p : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q (q*ps.prod) f) (hq : 1 < q) (ha : a < q) (hc : a.Coprime q)
    (cop : q.Coprime ps.prod) (shift : q*(off+1) ≡ a [MOD ps.prod]) (hp : ∀ d ∈ ps, d.Prime)
    (small : 64*2^k < 2^64-1) (ok : bandPageOk q a off k num den err p ps f = true) {i : ℕ} (hi : i < 2^k) :
    let pos := 64*2^k*p+64*(i+1)
    num*pos ≤ err*den+den*f a (q*pos) ∧ den*f a (q*pos) ≤ err*den+num*pos := by
  let start := 64*2^k*p
  let cnt := f a (q*start)
  let lower := err*den+den*cnt-num*start
  let upper := err*den+num*start-den*cnt
  change (decide (_ ∧ _ ∧ _ ∧ _) && rankPageCheck k (64*num) den lower upper
    (countPage ps (off+start+1) k)) = true at ok
  rw [Bool.and_eq_true,decide_eq_true_eq,countPage_eq ps hp _ _ small] at ok
  obtain ⟨⟨h₀,h₁,hl,hu⟩,test⟩ := ok
  have en : 2^k < 2^64-1 := by omega
  have ⟨l,u⟩ := rankPageCheck_sound hl hu en test hi
  have low : num*start+lower=err*den+den*cnt := Nat.add_sub_cancel' h₀
  have high : den*cnt+upper=err*den+num*start := Nat.add_sub_cancel' h₁
  change num*(start+64*(i+1)) ≤ err*den+den*f a (q*(start+64*(i+1))) ∧
    den*f a (q*(start+64*(i+1))) ≤ err*den+num*(start+64*(i+1))
  rw [rank_blocks hf hq ha hc cop shift,
    Nat.mul_add num start (64*(i+1)),Nat.mul_add den (f a (q*start)),
    ← Nat.mul_assoc num 64,Nat.mul_comm num 64]
  change 64*num*(i+1) ≤ den*cumulative (blockRough ps.prod (off+start+1)) i+lower at l
  change den*cumulative (blockRough ps.prod (off+start+1)) i ≤ 64*num*(i+1)+upper at u
  change num*start+64*num*(i+1) ≤ err*den+(den*cnt+den*cumulative (blockRough ps.prod (off+start+1)) i) ∧
    den*cnt+den*cumulative (blockRough ps.prod (off+start+1)) i ≤ err*den+(num*start+64*num*(i+1))
  omega

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.ResidueTable

def Checked {q : ℕ} (g : ResidueTable q) : Prop :=
  (∀ c : Fin g.count, g.lookup (g.residue c.val)=c.val) ∧
  ∀ x : Fin q, x.val.Coprime q →
    g.lookup x.val < g.count ∧ x.val=g.residue (g.lookup x.val) ∧
    ∀ c : Fin g.count,
      Nat.mod (x.val*g.residue (g.difference c.val (g.lookup x.val))) q=g.residue c.val

theorem valid_of_checked {q : ℕ} (g : ResidueTable q) (test : g.Checked) : g.Valid := by
  intro x unit
  obtain ⟨fits,key,quotient⟩ := test.2 x unit
  refine ⟨fits,?_,?_⟩
  · intro c
    constructor
    · intro eq
      exact (congrArg g.lookup eq).trans (test.1 c)
    · intro eq
      exact key.trans (congrArg g.residue eq)
  · intro c y
    constructor
    · intro h
      have prod : x.val*y.val ≡ x.val*g.residue (g.difference c.val (g.lookup x.val)) [MOD q] :=
        h.trans (quotient c).symm
      have cancel := Nat.ModEq.cancel_left_of_coprime unit.symm prod
      change Nat.mod y.val q=Nat.mod (g.residue (g.difference c.val (g.lookup x.val))) q at cancel
      exact (Nat.mod_eq_of_lt y.isLt).symm.trans (cancel.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ g.modulus)))
    · intro h
      rw [h]
      exact quotient c

end Goldbach.SmallCompositeAP.ResidueTable
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.SharedBand

noncomputable def storeProjection {R : ℕ+} {q d t : ℕ} (g : Grid R q)
    {f : ℕ → ℕ} (block : Block (8+d) f)
    (edges : ∀ i, f i=atomEdge R (blockBase g t+i))
    (lower : 9 ≤ q := by decide) (upper : q ≤ 52 := by decide)
    (room : ncycles q block.width ≤ 256 := by decide +kernel)
    (value : {v : ℕ // v=projectedFor q block} := by
      refine ⟨?number,?agreement⟩
      case agreement => conv => rhs; whnf) : AtomSource g d t :=
  projectedSource g lower upper block edges room value

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Long PrimePowerAP.LogShort

def smallDivisors (cut x : ℕ) := (divs (10^9) x).filter (fun d => d≠1 ∧ d < cut)

theorem signedRank_tier {q a x cut : ℕ} [NeZero q] {f : ℕ → ℕ → ℕ} {ρ D E : ℚ}
    (hq : q ∣ wheel) (ha : a < q) (hc : a.Coprime q) (hu : x ≤ 10^12) (cp : 0 < cut)
    (localBand : RankBand q (10^12/cut) f ρ D) (uniform : RankBand q x f ρ E) :
    |(signedRank q a x f:ℚ)-rankModel q a x f ρ| ≤
      (tailDivs x).card*D+(smallDivisors cut x).card*(E-D) := by
  have total₁ : ((tailDivs x).card:ℚ)*D = ∑ d ∈ divs (10^9) x, if d=1 then 0 else D := by
    simp [tailDivs,sum_ite]
  have total₂ : ((smallDivisors cut x).card:ℚ)*(E-D) =
      ∑ d ∈ divs (10^9) x, if d≠1 ∧ d < cut then E-D else 0 := by simp [smallDivisors,sum_ite,mul_sub]
  have asSum : signedRank q a x f = ∑ d ∈ divs (10^9) x, shortSign d * (f (multiplierResidue q d a) (x/d):ℤ) := rfl
  rw [total₁,total₂,← sum_add_distrib,asSum,rankModel]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  by_cases h : d=1
  · simp [h,shortSign]
  · have good := (mem_filter.mp hd).2
    obtain ⟨ar,ac,_⟩ := multiplierResidue_spec (Nat.Coprime.of_dvd_right hq good) ha hc
    by_cases short : d < cut
    · have b := uniform _ ar ac (x/d) (Nat.div_le_self _ _)
      have hs : d≠1 ∧ d < cut := ⟨h,short⟩
      rw [if_pos hs]
      simpa only [if_neg h,shortSign,Int.cast_neg,Int.cast_one,
        neg_mul,one_mul,neg_sub_neg,show D+(E-D)=E by ring,abs_sub_comm] using b
    · have lim : x/d ≤ 10^12/cut :=
        (Nat.div_le_div_right hu).trans (Nat.div_le_div_left (le_of_not_gt short) cp)
      have b := localBand _ ar ac _ lim
      simpa only [h,short,and_false,ite_false,shortSign,Int.cast_neg,Int.cast_one,neg_mul,one_mul,
        neg_sub_neg,add_zero,abs_sub_comm] using b

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank33Details
end SourceWheelRank33Details
open SourceWheelRank33Details

private abbrev SourceWheelRank33Details.smallPrimes : List ℕ := [2, 5, 7, 13]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank33Details.table : {t : ℕ // t = prefixTable 14 910 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage33 : CountStage 33 304250263527210 := by
  let s0 := periodicStage 33 910 717 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 7 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 23 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 16 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 25 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 29 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.SharedBand

def fineLast (d j : ℕ) := min (10^9) (edgeValue seed1048576 (j+256*(1 <<< d))-1)

def fineWidth (last : ℕ) :=
  let n := last/1048576
  max 96 (n+n/256+54)

namespace SourceFineFlagBlockDetails
end SourceFineFlagBlockDetails
open SourceFineFlagBlockDetails

private theorem SourceFineFlagBlockDetails.fineWidth_bound {last : ℕ} (bound : last ≤ 10^9) : fineWidth last ≤ 2^14 := by
  change max 96 (last/1048576+(last/1048576)/256+54) ≤ 16384
  have small := Nat.div_le_div_right (c:=1048576) bound
  have smaller := Nat.div_le_div_right (c:=256) small
  exact max_le (by decide) (by omega)

set_option maxHeartbeats 1000000 in
noncomputable def fineFlagBlock (d j : ℕ)
    (saved : {v : ℕ // v = fineEdgePacket micro1048576 d j})
    (flags : {v : ℕ // v = flagWord (8+d) (fineWidth (fineLast d j)) saved.val (fineLast d j)})
    (check : fineEdgeCheck micro1048576 d j = true)
    (endCheck : exactEdge (quick seed1048576 (j+256*(1 <<< d))) = true)
    (capCheck : SieveBank.fitsBand (8+d) (fineWidth (fineLast d j))
      (gaps (8+d) saved.val (fineLast d j)) = true) :
    Block (8+d) (fun i => atomEdge 1048576 (j+i)) := by
  let g := 8+d
  let n := 2^g
  let f := fun i => atomEdge 1048576 (j+i)
  let delta := fun i => f (i+1)-f i
  let w := fineWidth (fineLast d j)
  have size : n=256*2^d := by dsimp [n,g]; rw [pow_add]; rfl
  have upper (i : ℕ) : f i ≤ 10^9 := min_le_left ..
  have mono (i : ℕ) : f i ≤ f (i+1) := atomEdge_mono _ (by omega)
  have coarse (i : ℕ) : delta i+49 ≤ 2299 := by
    have h := atomEdge_gap (R:=1048576) (q:=9) rate9_ok (j+i)
    simpa only [delta,f,Nat.add_assoc] using Nat.add_le_add_right h 49
  have ed : saved.val = packed 96 n f := by
    rw [size]; exact saved.property.trans (fineEdgePacket_eq unit1048576 micro1048576 d j check)
  have tail : fineLast d j = f n := by
    have endValue := edgeValue_eq unit1048576 endCheck
    simp only [Nat.one_shiftLeft] at endValue
    simp only [fineLast,f,atomEdge,size,Nat.one_shiftLeft,endValue]
  let semantic : Block g f :=
    ⟨2299,saved.val,fineLast d j,packed 2299 n (fun i => SieveLanes.payload 2299 (f i) 0 (delta i)),
      by decide,fun i _ => mono i,fun i _ => upper i,fun i _ => coarse i,ed,tail,rfl⟩
  have gw : gaps g saved.val (fineLast d j)=packed 96 n delta := SingleGap.gap_word semantic
  have wp : 96 ≤ w := le_max_left ..
  have ws : w ≤ 2^14 := fineWidth_bound (min_le_left ..)
  have marks : SieveBank.fitsBand g w (packed 96 n delta)=true := gw ▸ capCheck
  simp only [SieveBank.fitsBand,Nat.one_shiftLeft,beq_iff_eq] at marks
  change ((ones 96 n*2^95+ones 96 n*(w-49)-packed 96 n delta) &&& _)=_ at marks
  rw [constant_eq 96 n (w-49) (by decide)] at marks
  have span (i : ℕ) (hi : i < n) : delta i+49 ≤ w := by
    have h := tagged_le (by decide : 0 < 96) delta (fun _ => w-49)
      (fun k _ => (Nat.sub_le _ _).trans_lt ((upper (k+1)).trans_lt (by decide)))
      (fun _ _ => by omega) marks hi
    omega
  refine ⟨w,saved.val,fineLast d j,flags.val,wp,fun i _ => mono i,fun i _ => upper i,span,ed,tail,?_⟩
  rw [flags.property,flagWord]
  change SieveBank.bits g w saved.val 0 (gaps g saved.val (fineLast d j))=_
  rw [gw,ed]
  have zero : 0=packed 96 n (fun _ => 0) := by simp [packed,word]
  exact (congrArg (fun z => SieveBank.bits g w (packed 96 n f) z (packed 96 n delta)) zero).trans
    (SieveBank.bits_eq wp g f (fun _ => 0) delta (fun i _ => upper i) (fun _ _ => by decide)
      span ws (fun _ _ => Nat.zero_le _))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.RotateRows

def adjacentCounts (w n x : ℕ) :=
  load (mask (2*w) n w) fun m => (x &&& m) + ((x >>> w) &&& m)

theorem adjacentCounts_eq {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2*n) f) :
    adjacentCounts w n (packed w (2*n) f) = packed (2*w) n (fun i => f (2*i)+f (2*i+1)) := by
  let pair := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < n) := fit (2*i) (by omega)
  have hi (i : ℕ) (hn : i < n) := fit (2*i+1) (by omega)
  have bound : Fits (2*w) n pair := fun i h => pair_bound le_rfl (lo i h) (hi i h)
  rw [adjacentCounts,load_eq,pairs w n f]
  change slice (2*w) n 0 w (packed (2*w) n pair) +
    slice (2*w) n w w (packed (2*w) n pair) = _
  rw [slice_eq (by omega) 0 w pair bound (by omega),slice_eq (by omega) w w pair bound (by omega),pack_add]
  apply pack_congr
  intro i h
  simp only [pair,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,
    PrimePowerAP.LaneTools.add_right_mod,small_mod (lo i h),Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt (lo i h),Nat.zero_add,small_mod (hi i h)]

def cellSum (w : ℕ) (f : ℕ → ℕ) (i : ℕ) := ∑ b ∈ range w, f (w*i+b)

theorem cellSum_double (w : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    cellSum (2*w) f i=cellSum w f (2*i)+cellSum w f (2*i+1) := by
  unfold cellSum
  rw [show 2*w=w+w by omega,sum_range_add]
  congr 1 <;> apply sum_congr rfl <;> intro b _ <;> congr 1 <;> ring

def countStages : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | k+1,n,x => load (countStages k (2*n) x) (adjacentCounts (2^k) n)

theorem countStages_eq (k n : ℕ) (f : ℕ → ℕ) (small : ∀ i, f i ≤ 1) :
    countStages k n (packed 1 (2^k*n) f) = packed (2^k) n (cellSum (2^k) f) := by
  induction k generalizing n with
  | zero =>
    simp only [countStages,pow_zero,one_mul]
    apply pack_congr
    intro i _
    simp [cellSum]
  | succ k ih =>
    let w := 2^k
    have bound : Fits w (2*n) (cellSum w f) := by
      intro i _
      have limit : cellSum w f i ≤ ∑ _b ∈ range w, 1 := sum_le_sum fun b _ => small _
      exact (by simpa using limit : cellSum w f i ≤ w) |>.trans_lt (Nat.lt_two_pow_self)
    rw [countStages,load_eq,show 2^(k+1)*n=2^k*(2*n) by rw [pow_succ]; ring,ih,adjacentCounts_eq (by positivity) _ bound]
    rw [show 2^(k+1)=2*w by dsimp [w]; rw [pow_succ]; omega]
    apply pack_congr
    intro i _
    exact (cellSum_double w f i).symm

namespace SourceRankPairSumsDetails
end SourceRankPairSumsDetails
open SourceRankPairSumsDetails

private def SourceRankPairSumsDetails.roughIndicator (v off i : ℕ) := if (off+i).Coprime v then 1 else 0

theorem rankFlags_packed (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off n : ℕ) :
    rankFlags off n ps = packed 1 n (roughIndicator ps.prod off) := by
  have fit : Fits 1 n (roughIndicator ps.prod off) := by
    intro i _; unfold roughIndicator; split <;> decide
  apply word_eq_of_testBit (by decide) _ fit
  · intro i hi j hj
    have e : j=0 := by omega
    subst j
    simp only [one_mul,Nat.add_zero]
    by_cases c : (off+i).Coprime ps.prod
    · rw [(rankFlags_spec ps hp off n i).mpr ⟨hi,c⟩]
      rw [roughIndicator,ite_eq_left c]
      decide
    · rw [Bool.eq_false_iff.mpr (fun h => c ((rankFlags_spec ps hp off n i).mp h).2)]
      simp [roughIndicator,c]
  · intro t ht
    exact Bool.eq_false_iff.mpr fun h => by
      have := ((rankFlags_spec ps hp off n t).mp h).1
      omega

def countedPage (ps : List ℕ) (off k : ℕ) :=
  load (countStages 6 (2^k) (rankFlags off (64*2^k) ps)) (prefixW 64 (2^k))

theorem countedPage_eq (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off k : ℕ) :
    countedPage ps off k=countPage ps off k := by
  rw [countedPage,load_eq,countPage,rankCounts_flags ps hp,rankFlags_packed ps hp]
  congr 1
  exact countStages_eq 6 (2^k) (roughIndicator ps.prod off) (fun i => by unfold roughIndicator; split <;> decide)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open Finset PrimePowerAP PrimePowerAP.Rank

namespace SourceWholeBandDetails
end SourceWholeBandDetails
open SourceWholeBandDetails

private theorem SourceWholeBandDetails.rank_mono {q w a : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (ha : a < q) (hc : a.Coprime q) : Monotone (f a) := by
  intro l u h
  rw [← hf a ha hc,← hf a ha hc]
  apply card_le_card
  unfold Density.points
  simp only [Nat.floor_natCast]
  exact filter_subset_filter _ (Icc_subset_Icc le_rfl h)

private theorem SourceWholeBandDetails.scaled_rank {q pos cnt num den err : ℕ} {ρ : ℚ} (hd : 0 < den)
    (ratio : ρ*q*den=num)
    (low : num*pos ≤ err*den+den*cnt) (high : den*cnt ≤ err*den+num*pos) :
    |(cnt:ℚ)-ρ*(q*pos:ℕ)| ≤ err := by
  have h₀ : (num:ℚ)*pos ≤ err*den+den*cnt := by exact_mod_cast low
  have h₁ : (den:ℚ)*cnt ≤ err*den+num*pos := by exact_mod_cast high
  have dp : (0:ℚ) < den := by exact_mod_cast hd
  have eqn : ρ*(q*pos:ℕ)*den = num*pos := by push_cast; rw [← ratio]; ring
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_of_pos_right dp).mp <;> linarith only [h₀,h₁,eqn]

theorem rankBand_of_pages {q limit k pages num den err : ℕ} {ρ D : ℚ}
    {f : ℕ → ℕ → ℕ} {ps : List ℕ} {off : ℕ → ℕ}
    (hf : RankCorrect q (q*ps.prod) f) (hq : 1 < q) (cop : q.Coprime ps.prod)
    (shift : ∀ a < q, q*(off a+1) ≡ a [MOD ps.prod]) (hp : ∀ d ∈ ps, d.Prime)
    (small : 64*2^k < 2^64-1) (hd : 0 < den) (ratio : ρ*q*den=num) (hr : 0 ≤ ρ)
    (budget : err+ρ*(q*64:ℕ) ≤ D) (cover : limit ≤ (q*64)*(pages*2^k))
    (checks : ∀ a < q, a.Coprime q → ∀ p < pages, bandPageOk q a (off a) k num den err p ps f = true) :
    RankBand q limit f ρ D := by
  apply rankBand_from_grid (stride:=q*64) (cells:=pages*2^k) (e:=(err:ℚ))
    (by positivity) cover hr budget (fun _ ha hc => rank_mono hf ha hc)
  intro a ha hc i hi
  cases i with
  | zero =>
    have z : f a 0=0 := by
      rw [← hf a ha hc]
      simp [Density.count,Density.points]
    simp [z]
  | succ t =>
    have pos : 0 < 2^k := by positivity
    have page : t/2^k < pages := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have idx := Nat.mod_lt t pos
    have h := bandPageOk_sound hf hq ha hc cop (shift a ha) hp small
      (checks a ha hc _ page) idx
    have quotient := Nat.mod_add_div t (2^k)
    have atPos : 64*2^k*(t/2^k)+64*(t % 2^k+1)=64*(t+1) := by
      rw [Nat.mul_assoc,← Nat.mul_add]
      omega
    simp only [atPos] at h
    rw [Nat.mul_assoc]
    exact scaled_rank hd ratio h.1 h.2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

abbrev density33 : ℚ := 44144787456000/(304250263527210*20)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.Edges
open PrimePowerAP.TileEdges PrimePowerAP.HistSieve PrimePowerAP.SharedBand
open PrimePowerAP.BinTransfer

structure FinePageWords (q d j : ℕ) where
  data : ℕ
  correct : data=packed (8*q) (256*2^d) (fun i => atomRow 1048576 q (j+i))
  checked : fineEdgeCheck micro1048576 d j = true

def emptyFineWords {q d j : ℕ} (past : atomCap9 < j) (check : fineEdgeCheck micro1048576 d j=true) :
    FinePageWords q d j where
  data := 0
  checked := check
  correct := by
    have zero (i a : ℕ) : count q (10^9) (logBin 1048576) 1 a (j+i)=0 :=
      atom_count_after_cap (atom_cap9_eq.trans_lt (past.trans_le (Nat.le_add_right j i)))
    simp only [atomRow,packed,word,zero,zero_mul,Finset.sum_const_zero]

namespace SourceFinePageWordsDetails
end SourceFinePageWordsDetails
open SourceFinePageWordsDetails

private theorem SourceFinePageWordsDetails.fineFirst {j : ℕ} (start : atomBase9 ≤ j) : 1 < ideal 1048576 j := by
  have h : 1 < ideal 1048576 atomBase9 := by
    rw [← edgeValue_eq unit1048576 (by decide +kernel : exactEdge (quick seed1048576 atomBase9)=true)]
    decide +kernel
  exact h.trans_le (ideal_mono _ start)

def fineProjectedWords {q d j : ℕ} (lo : 9 ≤ q) (hi : q ≤ 52) (start : atomBase9 ≤ j)
    (b : Block (8+d) (fun i => atomEdge 1048576 (j+i)))
    (check : fineEdgeCheck micro1048576 d j=true) (room : ncycles q b.width ≤ 256)
    (word : {v : ℕ // v=forcedProjection q b}) : FinePageWords q d j where
  data := word.val
  checked := check
  correct := by
    have gap (i : ℕ) (_ : i < 2^(8+d)) :
        atomEdge 1048576 (j+(i+1))-atomEdge 1048576 (j+i) ≤ 250*q := by
      have h := atomEdge_gap (R:=1048576) (q:=9) rate9_ok (j+i)
      rw [Nat.add_assoc] at h
      exact h.trans (Nat.mul_le_mul_left 250 lo)
    rw [word.property,forcedProjection_eq,projectedFor_eq lo hi b room gap,pow_add,show (2:ℕ)^8=256 by decide]
    apply pack_congr
    intro i _
    apply pack_congr
    intro a ha
    simpa only [Nat.add_assoc] using (atom_cell ha (fineFirst (start.trans (Nat.le_add_right j i)))).symm

def joinFineWords {q d j : ℕ} (l : FinePageWords q d j) (r : FinePageWords q d (j+256*2^d)) :
    FinePageWords q (d+1) j where
  data := l.data+(r.data <<< ((8*q)*(256*2^d)))
  checked := by simp only [fineEdgeCheck,Nat.one_shiftLeft,l.checked,r.checked,Bool.and_self]
  correct := by
    let n := 256*2^d
    have size : 256*2^(d+1)=n+n := by unfold n; rw [pow_succ]; ring
    rw [l.correct,r.correct,size,Nat.shiftLeft_eq,pow_mul]
    rw [Nat.mul_comm (packed (8*q) _ (fun i => atomRow 1048576 q (j+256*2^d+i)))]
    simpa only [n,Nat.add_assoc] using (Packing.split (2^(8*q)) n n (fun i => atomRow 1048576 q (j+i))).symm

private theorem SourceFinePageWordsDetails.bankCheck {q d j : ℕ} (checked : fineEdgeCheck micro1048576 d j=true) :
    (atomBank micro1048576 q atomCap9 d j).1=true := by
  induction d generalizing j with
  | zero =>
    by_cases late : atomCap9 < j
    · simp only [atomBank,ite_eq_left late]
    · simpa only [atomBank,ite_eq_right late,fineEdgeCheck] using checked
  | succ d ih =>
    simp only [fineEdgeCheck,Bool.and_eq_true] at checked
    simp only [atomBank,Bool.and_eq_true]
    exact ⟨ih checked.1,ih checked.2⟩

private theorem SourceFinePageWordsDetails.fineBank_eq {q d j : ℕ} (lo : 9 ≤ q) (start : atomBase9 ≤ j) (v : FinePageWords q d j) :
    v.data=(atomBank micro1048576 q atomCap9 d j).2 := by
  have rate : Real.exp (1/(1048576:ℝ)) ≤ 1+250*(q:ℝ)/10^9 := by
    refine rate9_ok.trans ?_
    gcongr
    exact_mod_cast lo
  exact v.correct.trans (atomBank_eq (by omega) unit1048576 micro1048576 rate atom_cap9_eq.le d j
    (fineFirst start) (bankCheck v.checked)).symm

def finePage9 (p : ℕ) (v : FinePageWords 9 8 (pageStart9 p)) : AtomPage9 p :=
  ⟨v.data,fineBank_eq (by decide) (Nat.le_add_right ..) v,bankCheck v.checked⟩

def finePage15 (p : ℕ) (v : FinePageWords 15 8 (pageStart9 p)) : GridPage atomGrid15 p :=
  ⟨v.data,fineBank_eq (by decide) (Nat.le_add_right ..) v,bankCheck v.checked⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.RotateRows

theorem stripeMask_bit {p : ℕ} (hp : 0 < p) (n t : ℕ) :
    (ones p n).testBit t = true ↔ p ∣ t ∧ t < p*n := by
  have fit : Fits p n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr hp.ne'
  rw [ones_eq _ _ hp]
  by_cases h : t < p*n
  · have lo := Nat.mod_lt t hp
    have hi : t/p < n := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using h)
    have bits := word_testBit (fun _ => 1) fit hi lo
    rw [Nat.div_add_mod t p] at bits
    rw [bits,show (1:ℕ)=2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
    simp [Nat.dvd_iff_mod_eq_zero,h,eq_comm]
  · rw [high_bit _ fit (by omega)]
    simp [h]

def shiftedMask (off len p : ℕ) :=
  (ones p (len/p+2) >>> (off % p)) &&& ((1 <<< len)-1)

theorem shiftedMask_eq (off len : ℕ) {p : ℕ} (hp : 0 < p) :
    shiftedMask off len p = Sieve.multiples off len p := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [shiftedMask,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,
    stripeMask_bit hp,Sieve.multiples_spec hp]
  have a := Nat.mod_lt off hp
  have b := Nat.mod_lt len hp
  have divs : p ∣ off % p+i ↔ p ∣ off+i := by simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
  rw [divs,Nat.mul_add,Nat.mul_two]
  have decomp := Nat.div_add_mod len p
  omega

def maskedFlags (off len : ℕ) : List ℕ → ℕ
  | [] => (1 <<< len)-1
  | p::ps => maskedFlags off len ps &&& (((1 <<< len)-1) ^^^ shiftedMask off len p)

theorem maskedFlags_eq (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off len : ℕ) :
    maskedFlags off len ps = rankFlags off len ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [maskedFlags,rankFlags,shiftedMask_eq _ _ (hp p List.mem_cons_self).pos,
      ih (fun r h => hp r (List.mem_cons_of_mem _ h))]

def maskedPage (ps : List ℕ) (off k : ℕ) :=
  load (countStages 6 (2^k) (maskedFlags off (64*2^k) ps)) (prefixW 64 (2^k))

theorem maskedPage_eq (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (off k : ℕ) :
    maskedPage ps off k = countPage ps off k := by
  rw [← countedPage_eq ps hp,countedPage,maskedPage,maskedFlags_eq ps hp]

def maskedBandPage (q a off k num den err p : ℕ) (ps : List ℕ) (f : ℕ → ℕ → ℕ) :=
  let start := 64*2^k*p
  load (den*f a (q*start)) fun value =>
  let lower := err*den+value-num*start
  let upper := err*den+num*start-value
  decide (num*start ≤ err*den+value ∧ value ≤ err*den+num*start ∧
    (64*num)*2^k+upper < 2^63 ∧ den*(64*2^k)+lower < 2^63) &&
    load (maskedPage ps (off+start+1) k) (rankPageCheck k (64*num) den lower upper)

theorem maskedBandPage_eq (q a off k num den err p : ℕ) (ps : List ℕ) (hp : ∀ r ∈ ps, r.Prime)
    (f : ℕ → ℕ → ℕ) : maskedBandPage q a off k num den err p ps f = bandPageOk q a off k num den err p ps f := by
  simp only [maskedBandPage,load_eq,maskedPage_eq ps hp,bandPageOk]

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.Edges PrimePowerAP.TileEdges PrimePowerAP.SharedBand

structure StoredFineBlock (d j : ℕ) where
  data : Block (8+d) (fun i => atomEdge 1048576 (j+i))
  checked : fineEdgeCheck micro1048576 d j = true

noncomputable def storeFineBlock (d j : ℕ)
    (edges : {v : ℕ // v = fineEdgePacket micro1048576 d j})
    (flags : {v : ℕ // v = flagWord (8+d) (fineWidth (fineLast d j)) edges.val (fineLast d j)})
    (shape : fineEdgeCheck micro1048576 d j = true := by decide +kernel)
    (last : exactEdge (quick seed1048576 (j+256*(1 <<< d))) = true := by decide +kernel)
    (room : SieveBank.fitsBand (8+d) (fineWidth (fineLast d j))
      (gaps (8+d) edges.val (fineLast d j)) = true := by decide +kernel) : StoredFineBlock d j :=
  ⟨fineFlagBlock d j edges flags shape last room, shape⟩

noncomputable def storedFineWords (q : ℕ) {d j : ℕ} (b : StoredFineBlock d j)
    (lo : 9 ≤ q := by decide) (hi : q ≤ 52 := by decide) (start : atomBase9 ≤ j := by decide)
    (room : ncycles q b.data.width ≤ 256 := by decide +kernel)
    (word : {v : ℕ // v = forcedProjection q b.data} := by
      refine ⟨?number,?agreement⟩
      case agreement => conv => rhs; whnf) :
    FinePageWords q d j :=
  fineProjectedWords lo hi start b.data b.checked room word

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

def checkPages (check : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => checkPages check start n && check (start+n)

theorem checkPages_sound {check : ℕ → Bool} {start n : ℕ} (ok : checkPages check start n=true)
    (i : Fin n) : check (start+i.val)=true := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [checkPages,Bool.and_eq_true] at ok
    obtain ⟨left,right⟩ := ok
    by_cases h : i.val < n
    · exact ih left ⟨i.val,h⟩
    · have e : i.val=n := by have := i.isLt; omega
      simpa only [e] using right

def checkResiduePages (q : ℕ) (check : ℕ → ℕ → Bool) (start len : ℕ) : Bool :=
  checkPages (fun a => if a.Coprime q then checkPages (check a) start len else true) 0 q

theorem checkResiduePages_sound {q : ℕ} {check : ℕ → ℕ → Bool} {start len : ℕ}
    (ok : checkResiduePages q check start len=true) {a : Fin q} (unit : a.val.Coprime q) (i : Fin len) :
    check a.val (start+i.val)=true := by
  have h := checkPages_sound ok a
  simp only [Nat.zero_add,ite_eq_left unit] at h
  exact checkPages_sound h i

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages113Details
end SourceFineAtomPages113Details
open SourceFineAtomPages113Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 11349472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11349472)) edges0.val (fineLast 6 11349472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.band0 := storeFineBlock 6 11349472 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 11365856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11365856)) edges1.val (fineLast 6 11365856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.band1 := storeFineBlock 6 11365856 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 11382240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11382240)) edges2.val (fineLast 6 11382240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.band2 := storeFineBlock 6 11382240 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 11398624)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 11398624)) edges3.val (fineLast 6 11398624))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.band3 := storeFineBlock 6 11398624 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages113Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P113 : AtomPage9 113 := finePage9 113 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P113 : GridPage atomGrid15 113 := finePage15 113 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages170Details
end SourceFineAtomPages170Details
open SourceFineAtomPages170Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 15085024)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15085024)) edges0.val (fineLast 6 15085024))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.band0 := storeFineBlock 6 15085024 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 15101408)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15101408)) edges1.val (fineLast 6 15101408))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.band1 := storeFineBlock 6 15101408 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 15117792)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15117792)) edges2.val (fineLast 6 15117792))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.band2 := storeFineBlock 6 15117792 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15134176)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15134176)) edges3.val (fineLast 6 15134176))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.band3 := storeFineBlock 6 15134176 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages170Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P170 : AtomPage9 170 := finePage9 170 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P170 : GridPage atomGrid15 170 := finePage15 170 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.RotateRows

def rankStrike (p r : ℕ) := ((1 <<< 262144)-1) ^^^ shiftedMask r 262144 p

structure RankPageRecipe where
  strike : (p r : ℕ) → {v : ℕ // v=rankStrike p r}
  pairMask : (i : ℕ) → {v : ℕ // v=mask (2*2^i) (2^(5-i)*4096) (2^i)}
  unit : {v : ℕ // v=ones 64 4096}
  index : {v : ℕ // v=indicesPage 4096}

namespace RankPageRecipe

def flags (recipe : RankPageRecipe) (off : ℕ) : List ℕ → ℕ
  | [] => (1 <<< 262144)-1
  | p::rest => flags recipe off rest &&& (recipe.strike p (off % p)).val

theorem flags_eq (recipe : RankPageRecipe) (off : ℕ) (ps : List ℕ) :
    recipe.flags off ps=maskedFlags off 262144 ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [flags,maskedFlags,ih,(recipe.strike p _).property]
    simp only [rankStrike,shiftedMask,Nat.mod_mod]

def pair (recipe : RankPageRecipe) (i x : ℕ) :=
  let m := (recipe.pairMask i).val
  (x &&& m) + ((x >>> (2^i)) &&& m)

theorem pair_eq (recipe : RankPageRecipe) (i x : ℕ) :
    recipe.pair i x = adjacentCounts (2^i) (2^(5-i)*4096) x := by
  rw [pair,(recipe.pairMask i).property,adjacentCounts,load_eq]

def word (recipe : RankPageRecipe) (ps : List ℕ) (off : ℕ) :=
  load (recipe.flags off ps) fun x =>
  load (recipe.pair 0 x) fun a =>
  load (recipe.pair 1 a) fun b =>
  load (recipe.pair 2 b) fun c =>
  load (recipe.pair 3 c) fun d =>
  load (recipe.pair 4 d) fun e =>
  load (recipe.pair 5 e) (prefixW 64 4096)

theorem word_eq (recipe : RankPageRecipe) (ps : List ℕ) (off : ℕ) :
    recipe.word ps off=maskedPage ps off 12 := by
  simp only [word,load_eq,flags_eq,pair_eq,maskedPage,countStages]
  rfl

def inside (recipe : RankPageRecipe) (slope den lower upper data : ℕ) :=
  load (recipe.unit.val*2^63) fun tag =>
  load (slope*recipe.index.val) fun line =>
  load (den*data) fun cnt =>
    decide (((tag+(cnt+recipe.unit.val*lower)-line) &&& tag)=tag) &&
    decide (((tag+(line+recipe.unit.val*upper)-cnt) &&& tag)=tag)

theorem inside_eq (recipe : RankPageRecipe) (slope den lower upper data : ℕ) :
    recipe.inside slope den lower upper data=rankPageCheck 12 slope den lower upper data := by
  simp only [inside,load_eq,recipe.unit.property,recipe.index.property,rankPageCheck,pageLE]
  rfl

def test (recipe : RankPageRecipe) (q a off num den err p : ℕ) (ps : List ℕ) (f : ℕ → ℕ → ℕ) :=
  let start := 262144*p
  load (den*f a (q*start)) fun value =>
  let lower := err*den+value-num*start
  let upper := err*den+num*start-value
  decide (num*start ≤ err*den+value ∧ value ≤ err*den+num*start ∧
    (64*num)*4096+upper < 2^63 ∧ den*262144+lower < 2^63) &&
    load (recipe.word ps (off+start+1)) (recipe.inside (64*num) den lower upper)

theorem test_eq (recipe : RankPageRecipe) (q a off num den err p : ℕ) (ps : List ℕ)
    (hp : ∀ r ∈ ps, r.Prime) (f : ℕ → ℕ → ℕ) :
    recipe.test q a off num den err p ps f = bandPageOk q a off 12 num den err p ps f := by
  rw [← maskedBandPage_eq _ _ _ _ _ _ _ _ _ hp]
  simp only [test,maskedBandPage,load_eq,recipe.word_eq,recipe.inside_eq]
  rfl

end RankPageRecipe
end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.RankPageRecipe

open PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing PrimePowerAP.RotateRows PrimePowerAP.Rank

def acceptCount (recipe : RankPageRecipe) (num den err p count data : ℕ) :=
  let start := 262144*p
  let value := den*count
  let lower := err*den+value-num*start
  let upper := err*den+num*start-value
  decide (num*start ≤ err*den+value ∧ value ≤ err*den+num*start ∧
    (64*num)*4096+upper < 2^63 ∧ den*262144+lower < 2^63) &&
    recipe.inside (64*num) den lower upper data

theorem acceptCount_eq (recipe : RankPageRecipe) (q a off num den err p : ℕ) (ps : List ℕ)
    (f : ℕ → ℕ → ℕ) :
    recipe.acceptCount num den err p (f a (q*(262144*p))) (recipe.word ps (off+262144*p+1)) =
      recipe.test q a off num den err p ps f := by
  simp only [acceptCount,test,load_eq]

theorem countNext (recipe : RankPageRecipe) {q a off : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q (q*ps.prod) f) (hq : 1 < q) (ha : a < q) (unit : a.Coprime q)
    (cop : q.Coprime ps.prod) (shift : q*(off+1) ≡ a [MOD ps.prod]) (hp : ∀ r ∈ ps,r.Prime) (p : ℕ) :
    f a (q*(262144*(p+1))) = f a (q*(262144*p))+lane 64 4095 (recipe.word ps (off+262144*p+1)) := by
  let off' := off+262144*p+1
  let funCount := cumulative (blockRough ps.prod off')
  have fit : Fits 64 4096 funCount := by
    intro i hi
    have bound := total_cap (n:=i+1) (fun j _ => blockRough_le ps.prod off' j)
    change total (blockRough ps.prod off') (i+1) < 2^64
    omega
  rw [recipe.word_eq,maskedPage_eq ps hp,countPage_eq _ hp _ _ (by decide),
    show lane 64 4095 (packed 64 (2^12) funCount)=funCount 4095 from lane_word _ _ _ fit (by decide)]
  have step := rank_blocks hf hq ha unit cop shift (262144*p) 4095
  rw [show 262144*(p+1)=262144*p+64*(4095+1) by omega]
  exact step

def walk (recipe : RankPageRecipe) (off num den err : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | size+1,p,count =>
    load (recipe.word ps (off+262144*p+1)) fun data =>
      recipe.acceptCount num den err p count data &&
      recipe.walk off num den err ps size (p+1) (count+lane 64 4095 data)

theorem walk_sound (recipe : RankPageRecipe) {q a off num den err : ℕ} {ps : List ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q (q*ps.prod) f) (hq : 1 < q) (ha : a < q) (unit : a.Coprime q)
    (cop : q.Coprime ps.prod) (shift : q*(off+1) ≡ a [MOD ps.prod]) (hp : ∀ r ∈ ps,r.Prime)
    (size p : ℕ) (ok : recipe.walk off num den err ps size p (f a (q*(262144*p)))=true) (i : Fin size) :
    bandPageOk q a off 12 num den err (p+i.val) ps f=true := by
  induction size generalizing p with
  | zero => exact i.elim0
  | succ size ih =>
    rw [walk,load_eq,Bool.and_eq_true,acceptCount_eq,recipe.test_eq _ _ _ _ _ _ _ _ hp,
      ← recipe.countNext hf hq ha unit cop shift hp p] at ok
    cases i using Fin.cases with
    | zero => simpa using ok.1
    | succ i =>
      simpa only [Fin.val_succ,Nat.add_right_comm p 1 i.val,Nat.add_assoc] using ih (p+1) ok.2 i

end Goldbach.SmallCompositeAP.RankPageRecipe
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes11Details
end SourceRankStripes11Details
open SourceRankStripes11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R0 : {v : ℕ // v=rankStrike 11 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R1 : {v : ℕ // v=rankStrike 11 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R2 : {v : ℕ // v=rankStrike 11 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R3 : {v : ℕ // v=rankStrike 11 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R4 : {v : ℕ // v=rankStrike 11 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R5 : {v : ℕ // v=rankStrike 11 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R6 : {v : ℕ // v=rankStrike 11 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R7 : {v : ℕ // v=rankStrike 11 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R8 : {v : ℕ // v=rankStrike 11 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R9 : {v : ℕ // v=rankStrike 11 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes11Details.mask11R10 : {v : ℕ // v=rankStrike 11 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor11 : (r : ℕ) → {v : ℕ // v=rankStrike 11 r}
  | 0 => mask11R0
  | 1 => mask11R1
  | 2 => mask11R2
  | 3 => mask11R3
  | 4 => mask11R4
  | 5 => mask11R5
  | 6 => mask11R6
  | 7 => mask11R7
  | 8 => mask11R8
  | 9 => mask11R9
  | 10 => mask11R10
  | r => ⟨rankStrike 11 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes13Details
end SourceRankStripes13Details
open SourceRankStripes13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R0 : {v : ℕ // v=rankStrike 13 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R1 : {v : ℕ // v=rankStrike 13 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R2 : {v : ℕ // v=rankStrike 13 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R3 : {v : ℕ // v=rankStrike 13 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R4 : {v : ℕ // v=rankStrike 13 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R5 : {v : ℕ // v=rankStrike 13 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R6 : {v : ℕ // v=rankStrike 13 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R7 : {v : ℕ // v=rankStrike 13 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R8 : {v : ℕ // v=rankStrike 13 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R9 : {v : ℕ // v=rankStrike 13 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R10 : {v : ℕ // v=rankStrike 13 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R11 : {v : ℕ // v=rankStrike 13 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes13Details.mask13R12 : {v : ℕ // v=rankStrike 13 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor13 : (r : ℕ) → {v : ℕ // v=rankStrike 13 r}
  | 0 => mask13R0
  | 1 => mask13R1
  | 2 => mask13R2
  | 3 => mask13R3
  | 4 => mask13R4
  | 5 => mask13R5
  | 6 => mask13R6
  | 7 => mask13R7
  | 8 => mask13R8
  | 9 => mask13R9
  | 10 => mask13R10
  | 11 => mask13R11
  | 12 => mask13R12
  | r => ⟨rankStrike 13 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes17Details
end SourceRankStripes17Details
open SourceRankStripes17Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R0 : {v : ℕ // v=rankStrike 17 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R1 : {v : ℕ // v=rankStrike 17 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R2 : {v : ℕ // v=rankStrike 17 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R3 : {v : ℕ // v=rankStrike 17 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R4 : {v : ℕ // v=rankStrike 17 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R5 : {v : ℕ // v=rankStrike 17 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R6 : {v : ℕ // v=rankStrike 17 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R7 : {v : ℕ // v=rankStrike 17 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R8 : {v : ℕ // v=rankStrike 17 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R9 : {v : ℕ // v=rankStrike 17 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R10 : {v : ℕ // v=rankStrike 17 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R11 : {v : ℕ // v=rankStrike 17 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R12 : {v : ℕ // v=rankStrike 17 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R13 : {v : ℕ // v=rankStrike 17 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R14 : {v : ℕ // v=rankStrike 17 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R15 : {v : ℕ // v=rankStrike 17 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes17Details.mask17R16 : {v : ℕ // v=rankStrike 17 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor17 : (r : ℕ) → {v : ℕ // v=rankStrike 17 r}
  | 0 => mask17R0
  | 1 => mask17R1
  | 2 => mask17R2
  | 3 => mask17R3
  | 4 => mask17R4
  | 5 => mask17R5
  | 6 => mask17R6
  | 7 => mask17R7
  | 8 => mask17R8
  | 9 => mask17R9
  | 10 => mask17R10
  | 11 => mask17R11
  | 12 => mask17R12
  | 13 => mask17R13
  | 14 => mask17R14
  | 15 => mask17R15
  | 16 => mask17R16
  | r => ⟨rankStrike 17 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes19Details
end SourceRankStripes19Details
open SourceRankStripes19Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R0 : {v : ℕ // v=rankStrike 19 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R1 : {v : ℕ // v=rankStrike 19 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R2 : {v : ℕ // v=rankStrike 19 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R3 : {v : ℕ // v=rankStrike 19 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R4 : {v : ℕ // v=rankStrike 19 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R5 : {v : ℕ // v=rankStrike 19 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R6 : {v : ℕ // v=rankStrike 19 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R7 : {v : ℕ // v=rankStrike 19 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R8 : {v : ℕ // v=rankStrike 19 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R9 : {v : ℕ // v=rankStrike 19 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R10 : {v : ℕ // v=rankStrike 19 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R11 : {v : ℕ // v=rankStrike 19 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R12 : {v : ℕ // v=rankStrike 19 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R13 : {v : ℕ // v=rankStrike 19 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R14 : {v : ℕ // v=rankStrike 19 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R15 : {v : ℕ // v=rankStrike 19 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R16 : {v : ℕ // v=rankStrike 19 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R17 : {v : ℕ // v=rankStrike 19 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes19Details.mask19R18 : {v : ℕ // v=rankStrike 19 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor19 : (r : ℕ) → {v : ℕ // v=rankStrike 19 r}
  | 0 => mask19R0
  | 1 => mask19R1
  | 2 => mask19R2
  | 3 => mask19R3
  | 4 => mask19R4
  | 5 => mask19R5
  | 6 => mask19R6
  | 7 => mask19R7
  | 8 => mask19R8
  | 9 => mask19R9
  | 10 => mask19R10
  | 11 => mask19R11
  | 12 => mask19R12
  | 13 => mask19R13
  | 14 => mask19R14
  | 15 => mask19R15
  | 16 => mask19R16
  | 17 => mask19R17
  | 18 => mask19R18
  | r => ⟨rankStrike 19 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes2Details
end SourceRankStripes2Details
open SourceRankStripes2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes2Details.mask2R0 : {v : ℕ // v=rankStrike 2 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes2Details.mask2R1 : {v : ℕ // v=rankStrike 2 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor2 : (r : ℕ) → {v : ℕ // v=rankStrike 2 r}
  | 0 => mask2R0
  | 1 => mask2R1
  | r => ⟨rankStrike 2 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes23Details
end SourceRankStripes23Details
open SourceRankStripes23Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R0 : {v : ℕ // v=rankStrike 23 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R1 : {v : ℕ // v=rankStrike 23 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R2 : {v : ℕ // v=rankStrike 23 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R3 : {v : ℕ // v=rankStrike 23 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R4 : {v : ℕ // v=rankStrike 23 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R5 : {v : ℕ // v=rankStrike 23 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R6 : {v : ℕ // v=rankStrike 23 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R7 : {v : ℕ // v=rankStrike 23 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R8 : {v : ℕ // v=rankStrike 23 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R9 : {v : ℕ // v=rankStrike 23 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R10 : {v : ℕ // v=rankStrike 23 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R11 : {v : ℕ // v=rankStrike 23 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R12 : {v : ℕ // v=rankStrike 23 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R13 : {v : ℕ // v=rankStrike 23 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R14 : {v : ℕ // v=rankStrike 23 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R15 : {v : ℕ // v=rankStrike 23 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R16 : {v : ℕ // v=rankStrike 23 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R17 : {v : ℕ // v=rankStrike 23 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R18 : {v : ℕ // v=rankStrike 23 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R19 : {v : ℕ // v=rankStrike 23 19} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R20 : {v : ℕ // v=rankStrike 23 20} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R21 : {v : ℕ // v=rankStrike 23 21} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes23Details.mask23R22 : {v : ℕ // v=rankStrike 23 22} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor23 : (r : ℕ) → {v : ℕ // v=rankStrike 23 r}
  | 0 => mask23R0
  | 1 => mask23R1
  | 2 => mask23R2
  | 3 => mask23R3
  | 4 => mask23R4
  | 5 => mask23R5
  | 6 => mask23R6
  | 7 => mask23R7
  | 8 => mask23R8
  | 9 => mask23R9
  | 10 => mask23R10
  | 11 => mask23R11
  | 12 => mask23R12
  | 13 => mask23R13
  | 14 => mask23R14
  | 15 => mask23R15
  | 16 => mask23R16
  | 17 => mask23R17
  | 18 => mask23R18
  | 19 => mask23R19
  | 20 => mask23R20
  | 21 => mask23R21
  | 22 => mask23R22
  | r => ⟨rankStrike 23 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes29Details
end SourceRankStripes29Details
open SourceRankStripes29Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R0 : {v : ℕ // v=rankStrike 29 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R1 : {v : ℕ // v=rankStrike 29 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R2 : {v : ℕ // v=rankStrike 29 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R3 : {v : ℕ // v=rankStrike 29 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R4 : {v : ℕ // v=rankStrike 29 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R5 : {v : ℕ // v=rankStrike 29 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R6 : {v : ℕ // v=rankStrike 29 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R7 : {v : ℕ // v=rankStrike 29 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R8 : {v : ℕ // v=rankStrike 29 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R9 : {v : ℕ // v=rankStrike 29 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R10 : {v : ℕ // v=rankStrike 29 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R11 : {v : ℕ // v=rankStrike 29 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R12 : {v : ℕ // v=rankStrike 29 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R13 : {v : ℕ // v=rankStrike 29 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R14 : {v : ℕ // v=rankStrike 29 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R15 : {v : ℕ // v=rankStrike 29 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R16 : {v : ℕ // v=rankStrike 29 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R17 : {v : ℕ // v=rankStrike 29 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R18 : {v : ℕ // v=rankStrike 29 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R19 : {v : ℕ // v=rankStrike 29 19} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R20 : {v : ℕ // v=rankStrike 29 20} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R21 : {v : ℕ // v=rankStrike 29 21} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R22 : {v : ℕ // v=rankStrike 29 22} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R23 : {v : ℕ // v=rankStrike 29 23} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R24 : {v : ℕ // v=rankStrike 29 24} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R25 : {v : ℕ // v=rankStrike 29 25} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R26 : {v : ℕ // v=rankStrike 29 26} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R27 : {v : ℕ // v=rankStrike 29 27} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes29Details.mask29R28 : {v : ℕ // v=rankStrike 29 28} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor29 : (r : ℕ) → {v : ℕ // v=rankStrike 29 r}
  | 0 => mask29R0
  | 1 => mask29R1
  | 2 => mask29R2
  | 3 => mask29R3
  | 4 => mask29R4
  | 5 => mask29R5
  | 6 => mask29R6
  | 7 => mask29R7
  | 8 => mask29R8
  | 9 => mask29R9
  | 10 => mask29R10
  | 11 => mask29R11
  | 12 => mask29R12
  | 13 => mask29R13
  | 14 => mask29R14
  | 15 => mask29R15
  | 16 => mask29R16
  | 17 => mask29R17
  | 18 => mask29R18
  | 19 => mask29R19
  | 20 => mask29R20
  | 21 => mask29R21
  | 22 => mask29R22
  | 23 => mask29R23
  | 24 => mask29R24
  | 25 => mask29R25
  | 26 => mask29R26
  | 27 => mask29R27
  | 28 => mask29R28
  | r => ⟨rankStrike 29 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes3Details
end SourceRankStripes3Details
open SourceRankStripes3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes3Details.mask3R0 : {v : ℕ // v=rankStrike 3 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes3Details.mask3R1 : {v : ℕ // v=rankStrike 3 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes3Details.mask3R2 : {v : ℕ // v=rankStrike 3 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor3 : (r : ℕ) → {v : ℕ // v=rankStrike 3 r}
  | 0 => mask3R0
  | 1 => mask3R1
  | 2 => mask3R2
  | r => ⟨rankStrike 3 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes31Details
end SourceRankStripes31Details
open SourceRankStripes31Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R0 : {v : ℕ // v=rankStrike 31 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R1 : {v : ℕ // v=rankStrike 31 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R2 : {v : ℕ // v=rankStrike 31 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R3 : {v : ℕ // v=rankStrike 31 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R4 : {v : ℕ // v=rankStrike 31 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R5 : {v : ℕ // v=rankStrike 31 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R6 : {v : ℕ // v=rankStrike 31 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R7 : {v : ℕ // v=rankStrike 31 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R8 : {v : ℕ // v=rankStrike 31 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R9 : {v : ℕ // v=rankStrike 31 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R10 : {v : ℕ // v=rankStrike 31 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R11 : {v : ℕ // v=rankStrike 31 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R12 : {v : ℕ // v=rankStrike 31 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R13 : {v : ℕ // v=rankStrike 31 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R14 : {v : ℕ // v=rankStrike 31 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R15 : {v : ℕ // v=rankStrike 31 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R16 : {v : ℕ // v=rankStrike 31 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R17 : {v : ℕ // v=rankStrike 31 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R18 : {v : ℕ // v=rankStrike 31 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R19 : {v : ℕ // v=rankStrike 31 19} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R20 : {v : ℕ // v=rankStrike 31 20} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R21 : {v : ℕ // v=rankStrike 31 21} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R22 : {v : ℕ // v=rankStrike 31 22} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R23 : {v : ℕ // v=rankStrike 31 23} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R24 : {v : ℕ // v=rankStrike 31 24} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R25 : {v : ℕ // v=rankStrike 31 25} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R26 : {v : ℕ // v=rankStrike 31 26} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R27 : {v : ℕ // v=rankStrike 31 27} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R28 : {v : ℕ // v=rankStrike 31 28} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R29 : {v : ℕ // v=rankStrike 31 29} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes31Details.mask31R30 : {v : ℕ // v=rankStrike 31 30} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor31 : (r : ℕ) → {v : ℕ // v=rankStrike 31 r}
  | 0 => mask31R0
  | 1 => mask31R1
  | 2 => mask31R2
  | 3 => mask31R3
  | 4 => mask31R4
  | 5 => mask31R5
  | 6 => mask31R6
  | 7 => mask31R7
  | 8 => mask31R8
  | 9 => mask31R9
  | 10 => mask31R10
  | 11 => mask31R11
  | 12 => mask31R12
  | 13 => mask31R13
  | 14 => mask31R14
  | 15 => mask31R15
  | 16 => mask31R16
  | 17 => mask31R17
  | 18 => mask31R18
  | 19 => mask31R19
  | 20 => mask31R20
  | 21 => mask31R21
  | 22 => mask31R22
  | 23 => mask31R23
  | 24 => mask31R24
  | 25 => mask31R25
  | 26 => mask31R26
  | 27 => mask31R27
  | 28 => mask31R28
  | 29 => mask31R29
  | 30 => mask31R30
  | r => ⟨rankStrike 31 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes37Details
end SourceRankStripes37Details
open SourceRankStripes37Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R0 : {v : ℕ // v=rankStrike 37 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R1 : {v : ℕ // v=rankStrike 37 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R2 : {v : ℕ // v=rankStrike 37 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R3 : {v : ℕ // v=rankStrike 37 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R4 : {v : ℕ // v=rankStrike 37 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R5 : {v : ℕ // v=rankStrike 37 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R6 : {v : ℕ // v=rankStrike 37 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R7 : {v : ℕ // v=rankStrike 37 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R8 : {v : ℕ // v=rankStrike 37 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R9 : {v : ℕ // v=rankStrike 37 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R10 : {v : ℕ // v=rankStrike 37 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R11 : {v : ℕ // v=rankStrike 37 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R12 : {v : ℕ // v=rankStrike 37 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R13 : {v : ℕ // v=rankStrike 37 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R14 : {v : ℕ // v=rankStrike 37 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R15 : {v : ℕ // v=rankStrike 37 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R16 : {v : ℕ // v=rankStrike 37 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R17 : {v : ℕ // v=rankStrike 37 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R18 : {v : ℕ // v=rankStrike 37 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R19 : {v : ℕ // v=rankStrike 37 19} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R20 : {v : ℕ // v=rankStrike 37 20} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R21 : {v : ℕ // v=rankStrike 37 21} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R22 : {v : ℕ // v=rankStrike 37 22} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R23 : {v : ℕ // v=rankStrike 37 23} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R24 : {v : ℕ // v=rankStrike 37 24} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R25 : {v : ℕ // v=rankStrike 37 25} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R26 : {v : ℕ // v=rankStrike 37 26} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R27 : {v : ℕ // v=rankStrike 37 27} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R28 : {v : ℕ // v=rankStrike 37 28} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R29 : {v : ℕ // v=rankStrike 37 29} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R30 : {v : ℕ // v=rankStrike 37 30} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R31 : {v : ℕ // v=rankStrike 37 31} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R32 : {v : ℕ // v=rankStrike 37 32} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R33 : {v : ℕ // v=rankStrike 37 33} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R34 : {v : ℕ // v=rankStrike 37 34} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R35 : {v : ℕ // v=rankStrike 37 35} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes37Details.mask37R36 : {v : ℕ // v=rankStrike 37 36} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor37 : (r : ℕ) → {v : ℕ // v=rankStrike 37 r}
  | 0 => mask37R0
  | 1 => mask37R1
  | 2 => mask37R2
  | 3 => mask37R3
  | 4 => mask37R4
  | 5 => mask37R5
  | 6 => mask37R6
  | 7 => mask37R7
  | 8 => mask37R8
  | 9 => mask37R9
  | 10 => mask37R10
  | 11 => mask37R11
  | 12 => mask37R12
  | 13 => mask37R13
  | 14 => mask37R14
  | 15 => mask37R15
  | 16 => mask37R16
  | 17 => mask37R17
  | 18 => mask37R18
  | 19 => mask37R19
  | 20 => mask37R20
  | 21 => mask37R21
  | 22 => mask37R22
  | 23 => mask37R23
  | 24 => mask37R24
  | 25 => mask37R25
  | 26 => mask37R26
  | 27 => mask37R27
  | 28 => mask37R28
  | 29 => mask37R29
  | 30 => mask37R30
  | 31 => mask37R31
  | 32 => mask37R32
  | 33 => mask37R33
  | 34 => mask37R34
  | 35 => mask37R35
  | 36 => mask37R36
  | r => ⟨rankStrike 37 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes41Details
end SourceRankStripes41Details
open SourceRankStripes41Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R0 : {v : ℕ // v=rankStrike 41 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R1 : {v : ℕ // v=rankStrike 41 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R2 : {v : ℕ // v=rankStrike 41 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R3 : {v : ℕ // v=rankStrike 41 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R4 : {v : ℕ // v=rankStrike 41 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R5 : {v : ℕ // v=rankStrike 41 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R6 : {v : ℕ // v=rankStrike 41 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R7 : {v : ℕ // v=rankStrike 41 7} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R8 : {v : ℕ // v=rankStrike 41 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R9 : {v : ℕ // v=rankStrike 41 9} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R10 : {v : ℕ // v=rankStrike 41 10} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R11 : {v : ℕ // v=rankStrike 41 11} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R12 : {v : ℕ // v=rankStrike 41 12} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R13 : {v : ℕ // v=rankStrike 41 13} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R14 : {v : ℕ // v=rankStrike 41 14} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R15 : {v : ℕ // v=rankStrike 41 15} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R16 : {v : ℕ // v=rankStrike 41 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R17 : {v : ℕ // v=rankStrike 41 17} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R18 : {v : ℕ // v=rankStrike 41 18} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R19 : {v : ℕ // v=rankStrike 41 19} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R20 : {v : ℕ // v=rankStrike 41 20} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R21 : {v : ℕ // v=rankStrike 41 21} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R22 : {v : ℕ // v=rankStrike 41 22} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R23 : {v : ℕ // v=rankStrike 41 23} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R24 : {v : ℕ // v=rankStrike 41 24} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R25 : {v : ℕ // v=rankStrike 41 25} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R26 : {v : ℕ // v=rankStrike 41 26} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R27 : {v : ℕ // v=rankStrike 41 27} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R28 : {v : ℕ // v=rankStrike 41 28} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R29 : {v : ℕ // v=rankStrike 41 29} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R30 : {v : ℕ // v=rankStrike 41 30} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R31 : {v : ℕ // v=rankStrike 41 31} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R32 : {v : ℕ // v=rankStrike 41 32} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R33 : {v : ℕ // v=rankStrike 41 33} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R34 : {v : ℕ // v=rankStrike 41 34} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R35 : {v : ℕ // v=rankStrike 41 35} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R36 : {v : ℕ // v=rankStrike 41 36} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R37 : {v : ℕ // v=rankStrike 41 37} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R38 : {v : ℕ // v=rankStrike 41 38} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R39 : {v : ℕ // v=rankStrike 41 39} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes41Details.mask41R40 : {v : ℕ // v=rankStrike 41 40} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor41 : (r : ℕ) → {v : ℕ // v=rankStrike 41 r}
  | 0 => mask41R0
  | 1 => mask41R1
  | 2 => mask41R2
  | 3 => mask41R3
  | 4 => mask41R4
  | 5 => mask41R5
  | 6 => mask41R6
  | 7 => mask41R7
  | 8 => mask41R8
  | 9 => mask41R9
  | 10 => mask41R10
  | 11 => mask41R11
  | 12 => mask41R12
  | 13 => mask41R13
  | 14 => mask41R14
  | 15 => mask41R15
  | 16 => mask41R16
  | 17 => mask41R17
  | 18 => mask41R18
  | 19 => mask41R19
  | 20 => mask41R20
  | 21 => mask41R21
  | 22 => mask41R22
  | 23 => mask41R23
  | 24 => mask41R24
  | 25 => mask41R25
  | 26 => mask41R26
  | 27 => mask41R27
  | 28 => mask41R28
  | 29 => mask41R29
  | 30 => mask41R30
  | 31 => mask41R31
  | 32 => mask41R32
  | 33 => mask41R33
  | 34 => mask41R34
  | 35 => mask41R35
  | 36 => mask41R36
  | 37 => mask41R37
  | 38 => mask41R38
  | 39 => mask41R39
  | 40 => mask41R40
  | r => ⟨rankStrike 41 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes5Details
end SourceRankStripes5Details
open SourceRankStripes5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes5Details.mask5R0 : {v : ℕ // v=rankStrike 5 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes5Details.mask5R1 : {v : ℕ // v=rankStrike 5 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes5Details.mask5R2 : {v : ℕ // v=rankStrike 5 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes5Details.mask5R3 : {v : ℕ // v=rankStrike 5 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes5Details.mask5R4 : {v : ℕ // v=rankStrike 5 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor5 : (r : ℕ) → {v : ℕ // v=rankStrike 5 r}
  | 0 => mask5R0
  | 1 => mask5R1
  | 2 => mask5R2
  | 3 => mask5R3
  | 4 => mask5R4
  | r => ⟨rankStrike 5 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankStripes7Details
end SourceRankStripes7Details
open SourceRankStripes7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R0 : {v : ℕ // v=rankStrike 7 0} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R1 : {v : ℕ // v=rankStrike 7 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R2 : {v : ℕ // v=rankStrike 7 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R3 : {v : ℕ // v=rankStrike 7 3} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R4 : {v : ℕ // v=rankStrike 7 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R5 : {v : ℕ // v=rankStrike 7 5} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankStripes7Details.mask7R6 : {v : ℕ // v=rankStrike 7 6} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def stripeFor7 : (r : ℕ) → {v : ℕ // v=rankStrike 7 r}
  | 0 => mask7R0
  | 1 => mask7R1
  | 2 => mask7R2
  | 3 => mask7R3
  | 4 => mask7R4
  | 5 => mask7R5
  | 6 => mask7R6
  | r => ⟨rankStrike 7 r,rfl⟩

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.WordOps

namespace SourceRankRecipeDetails
end SourceRankRecipeDetails
open SourceRankRecipeDetails

private def SourceRankRecipeDetails.lookup : (p r : ℕ) → {v : ℕ // v=rankStrike p r}
  | 2 => stripeFor2
  | 3 => stripeFor3
  | 5 => stripeFor5
  | 7 => stripeFor7
  | 11 => stripeFor11
  | 13 => stripeFor13
  | 17 => stripeFor17
  | 19 => stripeFor19
  | 23 => stripeFor23
  | 29 => stripeFor29
  | 31 => stripeFor31
  | 37 => stripeFor37
  | 41 => stripeFor41
  | p => fun r => ⟨rankStrike p r,rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask0 : {v : ℕ // v=mask 2 131072 1} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask1 : {v : ℕ // v=mask 4 65536 2} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask2 : {v : ℕ // v=mask 8 32768 4} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask3 : {v : ℕ // v=mask 16 16384 8} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask4 : {v : ℕ // v=mask 32 8192 16} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.pairMask5 : {v : ℕ // v=mask 64 4096 32} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

private def SourceRankRecipeDetails.pairs : (i : ℕ) → {v : ℕ // v=mask (2*2^i) (2^(5-i)*4096) (2^i)}
  | 0 => pairMask0
  | 1 => pairMask1
  | 2 => pairMask2
  | 3 => pairMask3
  | 4 => pairMask4
  | 5 => pairMask5
  | i => ⟨mask (2*2^i) (2^(5-i)*4096) (2^i),rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.unitMask : {v : ℕ // v=ones 64 4096} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def SourceRankRecipeDetails.indexMask : {v : ℕ // v=indicesPage 4096} := by
  refine ⟨?number,?eq⟩
  case eq => conv => rhs; whnf

def rankRecipe : RankPageRecipe := ⟨lookup,pairs,unitMask,indexMask⟩

end Goldbach.SmallCompositeAP
end
