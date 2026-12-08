import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SeventhCheck
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SeventhRow

namespace PrimePowerAP.Q27Hist
open HistBank
noncomputable def b0x7 : HistBank.Block 27 7 0 := join b0x6 b64x6
noncomputable def b128x7 : HistBank.Block 27 7 128 := join b128x6 b192x6
noncomputable def b0x8 : HistBank.Block 27 8 0 := join b0x7 b128x7
noncomputable def b256x7 : HistBank.Block 27 7 256 := join b256x6 b320x6
noncomputable def b384x7 : HistBank.Block 27 7 384 := join b384x6 b448x6
noncomputable def b256x8 : HistBank.Block 27 8 256 := join b256x7 b384x7
noncomputable def b0x9 : HistBank.Block 27 9 0 := join b0x8 b256x8
noncomputable def b512x7 : HistBank.Block 27 7 512 := join b512x6 b576x6
noncomputable def b640x7 : HistBank.Block 27 7 640 := join b640x6 b704x6
noncomputable def b512x8 : HistBank.Block 27 8 512 := join b512x7 b640x7
noncomputable def b768x7 : HistBank.Block 27 7 768 := join b768x6 b832x6
noncomputable def b896x7 : HistBank.Block 27 7 896 := join b896x6 b960x6
noncomputable def b768x8 : HistBank.Block 27 8 768 := join b768x7 b896x7
noncomputable def b512x9 : HistBank.Block 27 9 512 := join b512x8 b768x8
noncomputable def b0x10 : HistBank.Block 27 10 0 := join b0x9 b512x9
noncomputable def b1024x7 : HistBank.Block 27 7 1024 := join b1024x6 b1088x6
noncomputable def b1152x7 : HistBank.Block 27 7 1152 := join b1152x6 b1216x6
noncomputable def b1024x8 : HistBank.Block 27 8 1024 := join b1024x7 b1152x7
noncomputable def b1280x7 : HistBank.Block 27 7 1280 := join b1280x6 b1344x6
noncomputable def b1408x7 : HistBank.Block 27 7 1408 := join b1408x6 b1472x6
noncomputable def b1280x8 : HistBank.Block 27 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : HistBank.Block 27 9 1024 := join b1024x8 b1280x8
noncomputable def b1536x7 : HistBank.Block 27 7 1536 := join b1536x6 b1600x6
noncomputable def b1664x7 : HistBank.Block 27 7 1664 := join b1664x6 b1728x6
noncomputable def b1536x8 : HistBank.Block 27 8 1536 := join b1536x7 b1664x7
noncomputable def b1792x7 : HistBank.Block 27 7 1792 := join b1792x6 b1856x6
noncomputable def b1920x7 : HistBank.Block 27 7 1920 := join b1920x6 b1984x6
noncomputable def b1792x8 : HistBank.Block 27 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : HistBank.Block 27 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : HistBank.Block 27 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : HistBank.Block 27 11 0 := join b0x10 b1024x10
noncomputable def b2048x7 : HistBank.Block 27 7 2048 := join b2048x6 b2112x6
noncomputable def b2176x7 : HistBank.Block 27 7 2176 := join b2176x6 b2240x6
noncomputable def b2048x8 : HistBank.Block 27 8 2048 := join b2048x7 b2176x7
noncomputable def b2304x7 : HistBank.Block 27 7 2304 := join b2304x6 b2368x6
noncomputable def b2432x7 : HistBank.Block 27 7 2432 := join b2432x6 b2496x6
noncomputable def b2304x8 : HistBank.Block 27 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : HistBank.Block 27 9 2048 := join b2048x8 b2304x8
noncomputable def b2560x7 : HistBank.Block 27 7 2560 := join b2560x6 b2624x6
noncomputable def b2688x7 : HistBank.Block 27 7 2688 := join b2688x6 b2752x6
noncomputable def b2560x8 : HistBank.Block 27 8 2560 := join b2560x7 b2688x7
noncomputable def b2816x7 : HistBank.Block 27 7 2816 := join b2816x6 b2880x6
noncomputable def b2944x7 : HistBank.Block 27 7 2944 := join b2944x6 b3008x6
noncomputable def b2816x8 : HistBank.Block 27 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : HistBank.Block 27 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : HistBank.Block 27 10 2048 := join b2048x9 b2560x9
noncomputable def b3072x7 : HistBank.Block 27 7 3072 := join b3072x6 b3136x6
noncomputable def b3200x7 : HistBank.Block 27 7 3200 := join b3200x6 b3264x6
noncomputable def b3072x8 : HistBank.Block 27 8 3072 := join b3072x7 b3200x7
noncomputable def b3328x7 : HistBank.Block 27 7 3328 := join b3328x6 b3392x6
noncomputable def b3456x7 : HistBank.Block 27 7 3456 := join b3456x6 b3520x6
noncomputable def b3328x8 : HistBank.Block 27 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : HistBank.Block 27 9 3072 := join b3072x8 b3328x8
noncomputable def b3584x7 : HistBank.Block 27 7 3584 := join b3584x6 b3648x6
noncomputable def b3712x7 : HistBank.Block 27 7 3712 := join b3712x6 b3776x6
noncomputable def b3584x8 : HistBank.Block 27 8 3584 := join b3584x7 b3712x7
noncomputable def b3840x7 : HistBank.Block 27 7 3840 := join b3840x6 b3904x6
noncomputable def b3968x7 : HistBank.Block 27 7 3968 := join b3968x6 b4032x6
noncomputable def b3840x8 : HistBank.Block 27 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : HistBank.Block 27 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : HistBank.Block 27 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : HistBank.Block 27 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : HistBank.Block 27 12 0 := join b0x11 b2048x11
noncomputable def b4096x7 : HistBank.Block 27 7 4096 := join b4096x6 b4160x6
noncomputable def b4224x7 : HistBank.Block 27 7 4224 := join b4224x6 b4288x6
noncomputable def b4096x8 : HistBank.Block 27 8 4096 := join b4096x7 b4224x7
noncomputable def b4352x7 : HistBank.Block 27 7 4352 := join b4352x6 b4416x6
noncomputable def b4480x7 : HistBank.Block 27 7 4480 := join b4480x6 b4544x6
noncomputable def b4352x8 : HistBank.Block 27 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : HistBank.Block 27 9 4096 := join b4096x8 b4352x8
noncomputable def b4608x7 : HistBank.Block 27 7 4608 := join b4608x6 b4672x6
noncomputable def b4736x7 : HistBank.Block 27 7 4736 := join b4736x6 b4800x6
noncomputable def b4608x8 : HistBank.Block 27 8 4608 := join b4608x7 b4736x7
noncomputable def b4864x7 : HistBank.Block 27 7 4864 := join b4864x6 b4928x6
noncomputable def b4992x7 : HistBank.Block 27 7 4992 := join b4992x6 b5056x6
noncomputable def b4864x8 : HistBank.Block 27 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : HistBank.Block 27 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : HistBank.Block 27 10 4096 := join b4096x9 b4608x9
noncomputable def b5120x7 : HistBank.Block 27 7 5120 := join b5120x6 b5184x6
noncomputable def b5248x7 : HistBank.Block 27 7 5248 := join b5248x6 b5312x6
noncomputable def b5120x8 : HistBank.Block 27 8 5120 := join b5120x7 b5248x7
noncomputable def b5376x7 : HistBank.Block 27 7 5376 := join b5376x6 b5440x6
noncomputable def b5504x7 : HistBank.Block 27 7 5504 := join b5504x6 b5568x6
noncomputable def b5376x8 : HistBank.Block 27 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : HistBank.Block 27 9 5120 := join b5120x8 b5376x8
noncomputable def b5632x7 : HistBank.Block 27 7 5632 := join b5632x6 b5696x6
noncomputable def b5760x7 : HistBank.Block 27 7 5760 := join b5760x6 b5824x6
noncomputable def b5632x8 : HistBank.Block 27 8 5632 := join b5632x7 b5760x7
noncomputable def b5888x7 : HistBank.Block 27 7 5888 := join b5888x6 b5952x6
noncomputable def b6016x7 : HistBank.Block 27 7 6016 := join b6016x6 b6080x6
noncomputable def b5888x8 : HistBank.Block 27 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : HistBank.Block 27 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : HistBank.Block 27 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : HistBank.Block 27 11 4096 := join b4096x10 b5120x10
noncomputable def b6144x7 : HistBank.Block 27 7 6144 := join b6144x6 b6208x6
noncomputable def b6272x7 : HistBank.Block 27 7 6272 := join b6272x6 b6336x6
noncomputable def b6144x8 : HistBank.Block 27 8 6144 := join b6144x7 b6272x7
noncomputable def b6400x7 : HistBank.Block 27 7 6400 := join b6400x6 b6464x6
noncomputable def b6528x7 : HistBank.Block 27 7 6528 := join b6528x6 b6592x6
noncomputable def b6400x8 : HistBank.Block 27 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : HistBank.Block 27 9 6144 := join b6144x8 b6400x8
noncomputable def b6656x7 : HistBank.Block 27 7 6656 := join b6656x6 b6720x6
noncomputable def b6784x7 : HistBank.Block 27 7 6784 := join b6784x6 b6848x6
noncomputable def b6656x8 : HistBank.Block 27 8 6656 := join b6656x7 b6784x7
noncomputable def b6912x7 : HistBank.Block 27 7 6912 := join b6912x6 b6976x6
noncomputable def b7040x7 : HistBank.Block 27 7 7040 := join b7040x6 b7104x6
noncomputable def b6912x8 : HistBank.Block 27 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : HistBank.Block 27 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : HistBank.Block 27 10 6144 := join b6144x9 b6656x9
noncomputable def b7168x7 : HistBank.Block 27 7 7168 := join b7168x6 b7232x6
noncomputable def b7296x7 : HistBank.Block 27 7 7296 := join b7296x6 b7360x6
noncomputable def b7168x8 : HistBank.Block 27 8 7168 := join b7168x7 b7296x7
noncomputable def b7424x7 : HistBank.Block 27 7 7424 := join b7424x6 b7488x6
noncomputable def b7552x7 : HistBank.Block 27 7 7552 := join b7552x6 b7616x6
noncomputable def b7424x8 : HistBank.Block 27 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : HistBank.Block 27 9 7168 := join b7168x8 b7424x8
noncomputable def b7680x7 : HistBank.Block 27 7 7680 := join b7680x6 b7744x6
noncomputable def b7808x7 : HistBank.Block 27 7 7808 := join b7808x6 b7872x6
noncomputable def b7680x8 : HistBank.Block 27 8 7680 := join b7680x7 b7808x7
noncomputable def b7936x7 : HistBank.Block 27 7 7936 := join b7936x6 b8000x6
noncomputable def b8064x7 : HistBank.Block 27 7 8064 := join b8064x6 b8128x6
noncomputable def b7936x8 : HistBank.Block 27 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : HistBank.Block 27 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : HistBank.Block 27 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : HistBank.Block 27 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : HistBank.Block 27 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : HistBank.Block 27 13 0 := join b0x12 b4096x12
noncomputable def b8192x7 : HistBank.Block 27 7 8192 := join b8192x6 b8256x6
noncomputable def b8320x7 : HistBank.Block 27 7 8320 := join b8320x6 b8384x6
noncomputable def b8192x8 : HistBank.Block 27 8 8192 := join b8192x7 b8320x7
noncomputable def b8448x7 : HistBank.Block 27 7 8448 := join b8448x6 b8512x6
noncomputable def b8576x7 : HistBank.Block 27 7 8576 := join b8576x6 b8640x6
noncomputable def b8448x8 : HistBank.Block 27 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : HistBank.Block 27 9 8192 := join b8192x8 b8448x8
noncomputable def b8704x7 : HistBank.Block 27 7 8704 := join b8704x6 b8768x6
noncomputable def b8832x7 : HistBank.Block 27 7 8832 := join b8832x6 b8896x6
noncomputable def b8704x8 : HistBank.Block 27 8 8704 := join b8704x7 b8832x7
noncomputable def b8960x7 : HistBank.Block 27 7 8960 := join b8960x6 b9024x6
noncomputable def b9088x7 : HistBank.Block 27 7 9088 := join b9088x6 b9152x6
noncomputable def b8960x8 : HistBank.Block 27 8 8960 := join b8960x7 b9088x7
noncomputable def b8704x9 : HistBank.Block 27 9 8704 := join b8704x8 b8960x8
noncomputable def b8192x10 : HistBank.Block 27 10 8192 := join b8192x9 b8704x9
noncomputable def b9216x7 : HistBank.Block 27 7 9216 := join b9216x6 b9280x6
noncomputable def b9344x7 : HistBank.Block 27 7 9344 := join b9344x6 b9408x6
noncomputable def b9216x8 : HistBank.Block 27 8 9216 := join b9216x7 b9344x7
noncomputable def b9472x7 : HistBank.Block 27 7 9472 := join b9472x6 b9536x6
noncomputable def b9600x7 : HistBank.Block 27 7 9600 := join b9600x6 b9664x6
noncomputable def b9472x8 : HistBank.Block 27 8 9472 := join b9472x7 b9600x7
noncomputable def b9216x9 : HistBank.Block 27 9 9216 := join b9216x8 b9472x8
noncomputable def b9728x7 : HistBank.Block 27 7 9728 := join b9728x6 b9792x6
noncomputable def b9856x7 : HistBank.Block 27 7 9856 := join b9856x6 b9920x6
noncomputable def b9728x8 : HistBank.Block 27 8 9728 := join b9728x7 b9856x7
noncomputable def b9984x7 : HistBank.Block 27 7 9984 := join b9984x6 b10048x6
noncomputable def b10112x7 : HistBank.Block 27 7 10112 := join b10112x6 b10176x6
noncomputable def b9984x8 : HistBank.Block 27 8 9984 := join b9984x7 b10112x7
noncomputable def b9728x9 : HistBank.Block 27 9 9728 := join b9728x8 b9984x8
noncomputable def b9216x10 : HistBank.Block 27 10 9216 := join b9216x9 b9728x9
noncomputable def b8192x11 : HistBank.Block 27 11 8192 := join b8192x10 b9216x10
noncomputable def b10240x7 : HistBank.Block 27 7 10240 := join b10240x6 b10304x6
noncomputable def b10368x7 : HistBank.Block 27 7 10368 := join b10368x6 b10432x6
noncomputable def b10240x8 : HistBank.Block 27 8 10240 := join b10240x7 b10368x7
noncomputable def b10496x7 : HistBank.Block 27 7 10496 := join b10496x6 b10560x6
noncomputable def b10624x7 : HistBank.Block 27 7 10624 := join b10624x6 b10688x6
noncomputable def b10496x8 : HistBank.Block 27 8 10496 := join b10496x7 b10624x7
noncomputable def b10240x9 : HistBank.Block 27 9 10240 := join b10240x8 b10496x8
noncomputable def b10752x7 : HistBank.Block 27 7 10752 := join b10752x6 b10816x6
noncomputable def b10880x7 : HistBank.Block 27 7 10880 := join b10880x6 b10944x6
noncomputable def b10752x8 : HistBank.Block 27 8 10752 := join b10752x7 b10880x7
noncomputable def b11008x7 : HistBank.Block 27 7 11008 := join b11008x6 b11072x6
noncomputable def b11136x7 : HistBank.Block 27 7 11136 := join b11136x6 b11200x6
noncomputable def b11008x8 : HistBank.Block 27 8 11008 := join b11008x7 b11136x7
noncomputable def b10752x9 : HistBank.Block 27 9 10752 := join b10752x8 b11008x8
noncomputable def b10240x10 : HistBank.Block 27 10 10240 := join b10240x9 b10752x9
noncomputable def b11264x7 : HistBank.Block 27 7 11264 := join b11264x6 b11328x6
noncomputable def b11392x7 : HistBank.Block 27 7 11392 := join b11392x6 b11456x6
noncomputable def b11264x8 : HistBank.Block 27 8 11264 := join b11264x7 b11392x7
noncomputable def b11520x7 : HistBank.Block 27 7 11520 := join b11520x6 b11584x6
noncomputable def b11648x7 : HistBank.Block 27 7 11648 := join b11648x6 b11712x6
noncomputable def b11520x8 : HistBank.Block 27 8 11520 := join b11520x7 b11648x7
noncomputable def b11264x9 : HistBank.Block 27 9 11264 := join b11264x8 b11520x8
noncomputable def b11776x7 : HistBank.Block 27 7 11776 := join b11776x6 b11840x6
noncomputable def b11904x7 : HistBank.Block 27 7 11904 := join b11904x6 b11968x6
noncomputable def b11776x8 : HistBank.Block 27 8 11776 := join b11776x7 b11904x7
noncomputable def b12032x7 : HistBank.Block 27 7 12032 := join b12032x6 b12096x6
noncomputable def b12160x7 : HistBank.Block 27 7 12160 := join b12160x6 b12224x6
noncomputable def b12032x8 : HistBank.Block 27 8 12032 := join b12032x7 b12160x7
noncomputable def b11776x9 : HistBank.Block 27 9 11776 := join b11776x8 b12032x8
noncomputable def b11264x10 : HistBank.Block 27 10 11264 := join b11264x9 b11776x9
noncomputable def b10240x11 : HistBank.Block 27 11 10240 := join b10240x10 b11264x10
noncomputable def b8192x12 : HistBank.Block 27 12 8192 := join b8192x11 b10240x11
noncomputable def b12288x7 : HistBank.Block 27 7 12288 := join b12288x6 b12352x6
noncomputable def b12416x7 : HistBank.Block 27 7 12416 := join b12416x6 b12480x6
noncomputable def b12288x8 : HistBank.Block 27 8 12288 := join b12288x7 b12416x7
noncomputable def b12544x7 : HistBank.Block 27 7 12544 := join b12544x6 b12608x6
noncomputable def b12672x7 : HistBank.Block 27 7 12672 := join b12672x6 b12736x6
noncomputable def b12544x8 : HistBank.Block 27 8 12544 := join b12544x7 b12672x7
noncomputable def b12288x9 : HistBank.Block 27 9 12288 := join b12288x8 b12544x8
noncomputable def b12800x7 : HistBank.Block 27 7 12800 := join b12800x6 b12864x6
noncomputable def b12928x7 : HistBank.Block 27 7 12928 := join b12928x6 b12992x6
noncomputable def b12800x8 : HistBank.Block 27 8 12800 := join b12800x7 b12928x7
noncomputable def b13056x7 : HistBank.Block 27 7 13056 := join b13056x6 b13120x6
noncomputable def b13184x7 : HistBank.Block 27 7 13184 := join b13184x6 b13248x6
noncomputable def b13056x8 : HistBank.Block 27 8 13056 := join b13056x7 b13184x7
noncomputable def b12800x9 : HistBank.Block 27 9 12800 := join b12800x8 b13056x8
noncomputable def b12288x10 : HistBank.Block 27 10 12288 := join b12288x9 b12800x9
noncomputable def b13312x7 : HistBank.Block 27 7 13312 := join b13312x6 b13376x6
noncomputable def b13440x7 : HistBank.Block 27 7 13440 := join b13440x6 b13504x6
noncomputable def b13312x8 : HistBank.Block 27 8 13312 := join b13312x7 b13440x7
noncomputable def b13568x7 : HistBank.Block 27 7 13568 := join b13568x6 b13632x6
noncomputable def b13696x7 : HistBank.Block 27 7 13696 := join b13696x6 b13760x6
noncomputable def b13568x8 : HistBank.Block 27 8 13568 := join b13568x7 b13696x7
noncomputable def b13312x9 : HistBank.Block 27 9 13312 := join b13312x8 b13568x8
noncomputable def b13824x7 : HistBank.Block 27 7 13824 := join b13824x6 b13888x6
noncomputable def b13952x7 : HistBank.Block 27 7 13952 := join b13952x6 b14016x6
noncomputable def b13824x8 : HistBank.Block 27 8 13824 := join b13824x7 b13952x7
noncomputable def b14080x7 : HistBank.Block 27 7 14080 := join b14080x6 b14144x6
noncomputable def b14208x7 : HistBank.Block 27 7 14208 := join b14208x6 b14272x6
noncomputable def b14080x8 : HistBank.Block 27 8 14080 := join b14080x7 b14208x7
noncomputable def b13824x9 : HistBank.Block 27 9 13824 := join b13824x8 b14080x8
noncomputable def b13312x10 : HistBank.Block 27 10 13312 := join b13312x9 b13824x9
noncomputable def b12288x11 : HistBank.Block 27 11 12288 := join b12288x10 b13312x10
noncomputable def b14336x7 : HistBank.Block 27 7 14336 := join b14336x6 b14400x6
noncomputable def b14464x7 : HistBank.Block 27 7 14464 := join b14464x6 b14528x6
noncomputable def b14336x8 : HistBank.Block 27 8 14336 := join b14336x7 b14464x7
noncomputable def b14592x7 : HistBank.Block 27 7 14592 := join b14592x6 b14656x6
noncomputable def b14720x7 : HistBank.Block 27 7 14720 := join b14720x6 b14784x6
noncomputable def b14592x8 : HistBank.Block 27 8 14592 := join b14592x7 b14720x7
noncomputable def b14336x9 : HistBank.Block 27 9 14336 := join b14336x8 b14592x8
noncomputable def b14848x7 : HistBank.Block 27 7 14848 := join b14848x6 b14912x6
noncomputable def b14976x7 : HistBank.Block 27 7 14976 := join b14976x6 b15040x6
noncomputable def b14848x8 : HistBank.Block 27 8 14848 := join b14848x7 b14976x7
noncomputable def b15104x7 : HistBank.Block 27 7 15104 := join b15104x6 b15168x6
noncomputable def b15232x7 : HistBank.Block 27 7 15232 := join b15232x6 b15296x6
noncomputable def b15104x8 : HistBank.Block 27 8 15104 := join b15104x7 b15232x7
noncomputable def b14848x9 : HistBank.Block 27 9 14848 := join b14848x8 b15104x8
noncomputable def b14336x10 : HistBank.Block 27 10 14336 := join b14336x9 b14848x9
noncomputable def b15360x7 : HistBank.Block 27 7 15360 := join b15360x6 b15424x6
noncomputable def b15488x7 : HistBank.Block 27 7 15488 := join b15488x6 b15552x6
noncomputable def b15360x8 : HistBank.Block 27 8 15360 := join b15360x7 b15488x7
noncomputable def b15680x6 : HistBank.Block 27 6 15680 := join b15680x5 b15712x5
noncomputable def b15616x7 : HistBank.Block 27 7 15616 := join b15616x6 b15680x6
noncomputable def b15744x6 : HistBank.Block 27 6 15744 := join b15744x5 b15776x5
noncomputable def b15808x6 : HistBank.Block 27 6 15808 := join b15808x5 b15840x5
noncomputable def b15744x7 : HistBank.Block 27 7 15744 := join b15744x6 b15808x6
noncomputable def b15616x8 : HistBank.Block 27 8 15616 := join b15616x7 b15744x7
noncomputable def b15360x9 : HistBank.Block 27 9 15360 := join b15360x8 b15616x8
noncomputable def b15872x6 : HistBank.Block 27 6 15872 := join b15872x5 b15904x5
noncomputable def b15936x6 : HistBank.Block 27 6 15936 := join b15936x5 b15968x5
noncomputable def b15872x7 : HistBank.Block 27 7 15872 := join b15872x6 b15936x6
noncomputable def b16000x6 : HistBank.Block 27 6 16000 := join b16000x5 b16032x5
noncomputable def b16064x6 : HistBank.Block 27 6 16064 := join b16064x5 b16096x5
noncomputable def b16000x7 : HistBank.Block 27 7 16000 := join b16000x6 b16064x6
noncomputable def b15872x8 : HistBank.Block 27 8 15872 := join b15872x7 b16000x7
noncomputable def b16128x6 : HistBank.Block 27 6 16128 := join b16128x5 b16160x5
noncomputable def b16192x6 : HistBank.Block 27 6 16192 := join b16192x5 b16224x5
noncomputable def b16128x7 : HistBank.Block 27 7 16128 := join b16128x6 b16192x6
noncomputable def b16256x6 : HistBank.Block 27 6 16256 := join b16256x5 b16288x5
noncomputable def b16320x6 : HistBank.Block 27 6 16320 := join b16320x5 b16352x5
noncomputable def b16256x7 : HistBank.Block 27 7 16256 := join b16256x6 b16320x6
noncomputable def b16128x8 : HistBank.Block 27 8 16128 := join b16128x7 b16256x7
noncomputable def b15872x9 : HistBank.Block 27 9 15872 := join b15872x8 b16128x8
noncomputable def b15360x10 : HistBank.Block 27 10 15360 := join b15360x9 b15872x9
noncomputable def b14336x11 : HistBank.Block 27 11 14336 := join b14336x10 b15360x10
noncomputable def b12288x12 : HistBank.Block 27 12 12288 := join b12288x11 b14336x11
noncomputable def b8192x13 : HistBank.Block 27 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : HistBank.Block 27 14 0 := join b0x13 b8192x13
noncomputable def b16384x5 : HistBank.Block 27 5 16384 := join b16384x4 b16400x4
noncomputable def b16416x5 : HistBank.Block 27 5 16416 := join b16416x4 b16432x4
noncomputable def b16384x6 : HistBank.Block 27 6 16384 := join b16384x5 b16416x5
noncomputable def b16448x5 : HistBank.Block 27 5 16448 := join b16448x4 b16464x4
noncomputable def b16480x5 : HistBank.Block 27 5 16480 := join b16480x4 b16496x4
noncomputable def b16448x6 : HistBank.Block 27 6 16448 := join b16448x5 b16480x5
noncomputable def b16384x7 : HistBank.Block 27 7 16384 := join b16384x6 b16448x6
noncomputable def b16512x5 : HistBank.Block 27 5 16512 := join b16512x4 b16528x4
noncomputable def b16544x5 : HistBank.Block 27 5 16544 := join b16544x4 b16560x4
noncomputable def b16512x6 : HistBank.Block 27 6 16512 := join b16512x5 b16544x5
noncomputable def b16576x5 : HistBank.Block 27 5 16576 := join b16576x4 b16592x4
noncomputable def b16608x5 : HistBank.Block 27 5 16608 := join b16608x4 b16624x4
noncomputable def b16576x6 : HistBank.Block 27 6 16576 := join b16576x5 b16608x5
noncomputable def b16512x7 : HistBank.Block 27 7 16512 := join b16512x6 b16576x6
noncomputable def b16384x8 : HistBank.Block 27 8 16384 := join b16384x7 b16512x7
noncomputable def b16640x5 : HistBank.Block 27 5 16640 := join b16640x4 b16656x4
noncomputable def b16672x5 : HistBank.Block 27 5 16672 := join b16672x4 b16688x4
noncomputable def b16640x6 : HistBank.Block 27 6 16640 := join b16640x5 b16672x5
noncomputable def b16704x5 : HistBank.Block 27 5 16704 := join b16704x4 b16720x4
noncomputable def b16736x5 : HistBank.Block 27 5 16736 := join b16736x4 b16752x4
noncomputable def b16704x6 : HistBank.Block 27 6 16704 := join b16704x5 b16736x5
noncomputable def b16640x7 : HistBank.Block 27 7 16640 := join b16640x6 b16704x6
noncomputable def b16768x5 : HistBank.Block 27 5 16768 := join b16768x4 b16784x4
noncomputable def b16800x5 : HistBank.Block 27 5 16800 := join b16800x4 b16816x4
noncomputable def b16768x6 : HistBank.Block 27 6 16768 := join b16768x5 b16800x5
noncomputable def b16832x5 : HistBank.Block 27 5 16832 := join b16832x4 b16848x4
noncomputable def b16864x5 : HistBank.Block 27 5 16864 := join b16864x4 b16880x4
noncomputable def b16832x6 : HistBank.Block 27 6 16832 := join b16832x5 b16864x5
noncomputable def b16768x7 : HistBank.Block 27 7 16768 := join b16768x6 b16832x6
noncomputable def b16640x8 : HistBank.Block 27 8 16640 := join b16640x7 b16768x7
noncomputable def b16384x9 : HistBank.Block 27 9 16384 := join b16384x8 b16640x8
noncomputable def b16896x5 : HistBank.Block 27 5 16896 := join b16896x4 b16912x4
noncomputable def b16928x5 : HistBank.Block 27 5 16928 := join b16928x4 b16944x4
noncomputable def b16896x6 : HistBank.Block 27 6 16896 := join b16896x5 b16928x5
noncomputable def b16960x5 : HistBank.Block 27 5 16960 := join b16960x4 b16976x4
noncomputable def b16992x5 : HistBank.Block 27 5 16992 := join b16992x4 b17008x4
noncomputable def b16960x6 : HistBank.Block 27 6 16960 := join b16960x5 b16992x5
noncomputable def b16896x7 : HistBank.Block 27 7 16896 := join b16896x6 b16960x6
noncomputable def b17024x5 : HistBank.Block 27 5 17024 := join b17024x4 b17040x4
noncomputable def b17056x5 : HistBank.Block 27 5 17056 := join b17056x4 b17072x4
noncomputable def b17024x6 : HistBank.Block 27 6 17024 := join b17024x5 b17056x5
noncomputable def b17104x4 : HistBank.Block 27 4 17104 := join b17104x3 b17112x3
noncomputable def b17088x5 : HistBank.Block 27 5 17088 := join b17088x4 b17104x4
noncomputable def b17120x4 : HistBank.Block 27 4 17120 := join b17120x3 b17128x3
noncomputable def b17136x4 : HistBank.Block 27 4 17136 := join b17136x3 b17144x3
noncomputable def b17120x5 : HistBank.Block 27 5 17120 := join b17120x4 b17136x4
noncomputable def b17088x6 : HistBank.Block 27 6 17088 := join b17088x5 b17120x5
noncomputable def b17024x7 : HistBank.Block 27 7 17024 := join b17024x6 b17088x6
noncomputable def b16896x8 : HistBank.Block 27 8 16896 := join b16896x7 b17024x7
noncomputable def b17152x4 : HistBank.Block 27 4 17152 := join b17152x3 b17160x3
noncomputable def b17168x4 : HistBank.Block 27 4 17168 := join b17168x3 b17176x3
noncomputable def b17152x5 : HistBank.Block 27 5 17152 := join b17152x4 b17168x4
noncomputable def b17184x4 : HistBank.Block 27 4 17184 := join b17184x3 b17192x3
noncomputable def b17200x4 : HistBank.Block 27 4 17200 := join b17200x3 b17208x3
noncomputable def b17184x5 : HistBank.Block 27 5 17184 := join b17184x4 b17200x4
noncomputable def b17152x6 : HistBank.Block 27 6 17152 := join b17152x5 b17184x5
noncomputable def b17216x4 : HistBank.Block 27 4 17216 := join b17216x3 b17224x3
noncomputable def b17232x4 : HistBank.Block 27 4 17232 := join b17232x3 b17240x3
noncomputable def b17216x5 : HistBank.Block 27 5 17216 := join b17216x4 b17232x4
noncomputable def b17248x4 : HistBank.Block 27 4 17248 := join b17248x3 b17256x3
noncomputable def b17264x4 : HistBank.Block 27 4 17264 := join b17264x3 b17272x3
noncomputable def b17248x5 : HistBank.Block 27 5 17248 := join b17248x4 b17264x4
noncomputable def b17216x6 : HistBank.Block 27 6 17216 := join b17216x5 b17248x5
noncomputable def b17152x7 : HistBank.Block 27 7 17152 := join b17152x6 b17216x6
noncomputable def b17280x4 : HistBank.Block 27 4 17280 := join b17280x3 b17288x3
noncomputable def b17296x4 : HistBank.Block 27 4 17296 := join b17296x3 b17304x3
noncomputable def b17280x5 : HistBank.Block 27 5 17280 := join b17280x4 b17296x4
noncomputable def b17312x4 : HistBank.Block 27 4 17312 := join b17312x3 b17320x3
noncomputable def b17328x4 : HistBank.Block 27 4 17328 := join b17328x3 b17336x3
noncomputable def b17312x5 : HistBank.Block 27 5 17312 := join b17312x4 b17328x4
noncomputable def b17280x6 : HistBank.Block 27 6 17280 := join b17280x5 b17312x5
noncomputable def b17344x4 : HistBank.Block 27 4 17344 := join b17344x3 b17352x3
noncomputable def b17370x1 : HistBank.Block 27 1 17370 := empty (by decide : Good 27) (by decide)
noncomputable def b17368x2 : HistBank.Block 27 2 17368 := join b17368x1 b17370x1
noncomputable def b17372x2 : HistBank.Block 27 2 17372 := empty (by decide : Good 27) (by decide)
noncomputable def b17368x3 : HistBank.Block 27 3 17368 := join b17368x2 b17372x2
noncomputable def b17360x4 : HistBank.Block 27 4 17360 := join b17360x3 b17368x3
noncomputable def b17344x5 : HistBank.Block 27 5 17344 := join b17344x4 b17360x4
noncomputable def b17376x5 : HistBank.Block 27 5 17376 := empty (by decide : Good 27) (by decide)
noncomputable def b17344x6 : HistBank.Block 27 6 17344 := join b17344x5 b17376x5
noncomputable def b17280x7 : HistBank.Block 27 7 17280 := join b17280x6 b17344x6
noncomputable def b17152x8 : HistBank.Block 27 8 17152 := join b17152x7 b17280x7
noncomputable def b16896x9 : HistBank.Block 27 9 16896 := join b16896x8 b17152x8
noncomputable def b16384x10 : HistBank.Block 27 10 16384 := join b16384x9 b16896x9
noncomputable def b17408x10 : HistBank.Block 27 10 17408 := empty (by decide : Good 27) (by decide)
noncomputable def b16384x11 : HistBank.Block 27 11 16384 := join b16384x10 b17408x10
noncomputable def b18432x11 : HistBank.Block 27 11 18432 := empty (by decide : Good 27) (by decide)
noncomputable def b16384x12 : HistBank.Block 27 12 16384 := join b16384x11 b18432x11
noncomputable def b20480x12 : HistBank.Block 27 12 20480 := empty (by decide : Good 27) (by decide)
noncomputable def b16384x13 : HistBank.Block 27 13 16384 := join b16384x12 b20480x12
noncomputable def b24576x13 : HistBank.Block 27 13 24576 := empty (by decide : Good 27) (by decide)
noncomputable def b16384x14 : HistBank.Block 27 14 16384 := join b16384x13 b24576x13
noncomputable def b0x15 : HistBank.Block 27 15 0 := join b0x14 b16384x14

noncomputable abbrev root := b0x15
end PrimePowerAP.Q27Hist

namespace PrimePowerAP.Q27Base

open PackedPower ScalarLayers ClassProduct

noncomputable def base : Input 27 := of_block (by decide) Q27Hist.root (by decide)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc0 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b0x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc0 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc0.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p0v8 : SeedCache.Page 27 8 0 :=
  ScalarRows.leaf (by decide) Q27Hist.b0x8 rc0 sc0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc256 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b256x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc256 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc256.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p256v8 : SeedCache.Page 27 8 256 :=
  ScalarRows.leaf (by decide) Q27Hist.b256x8 rc256 sc256
private noncomputable def p0v9 : SeedCache.Page 27 9 0 := SeedCache.join p0v8 p256v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc512 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b512x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc512 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc512.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p512v8 : SeedCache.Page 27 8 512 :=
  ScalarRows.leaf (by decide) Q27Hist.b512x8 rc512 sc512
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc768 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b768x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc768 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc768.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p768v8 : SeedCache.Page 27 8 768 :=
  ScalarRows.leaf (by decide) Q27Hist.b768x8 rc768 sc768
private noncomputable def p512v9 : SeedCache.Page 27 9 512 := SeedCache.join p512v8 p768v8
private noncomputable def p0v10 : SeedCache.Page 27 10 0 := SeedCache.join p0v9 p512v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1024 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b1024x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1024 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc1024.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1024v8 : SeedCache.Page 27 8 1024 :=
  ScalarRows.leaf (by decide) Q27Hist.b1024x8 rc1024 sc1024
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1280 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b1280x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1280 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc1280.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1280v8 : SeedCache.Page 27 8 1280 :=
  ScalarRows.leaf (by decide) Q27Hist.b1280x8 rc1280 sc1280
private noncomputable def p1024v9 : SeedCache.Page 27 9 1024 := SeedCache.join p1024v8 p1280v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1536 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b1536x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1536 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc1536.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1536v8 : SeedCache.Page 27 8 1536 :=
  ScalarRows.leaf (by decide) Q27Hist.b1536x8 rc1536 sc1536
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1792 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b1792x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1792 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc1792.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1792v8 : SeedCache.Page 27 8 1792 :=
  ScalarRows.leaf (by decide) Q27Hist.b1792x8 rc1792 sc1792
private noncomputable def p1536v9 : SeedCache.Page 27 9 1536 := SeedCache.join p1536v8 p1792v8
private noncomputable def p1024v10 : SeedCache.Page 27 10 1024 := SeedCache.join p1024v9 p1536v9
private noncomputable def p0v11 : SeedCache.Page 27 11 0 := SeedCache.join p0v10 p1024v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2048 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b2048x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2048 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc2048.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2048v8 : SeedCache.Page 27 8 2048 :=
  ScalarRows.leaf (by decide) Q27Hist.b2048x8 rc2048 sc2048
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2304 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b2304x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2304 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc2304.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2304v8 : SeedCache.Page 27 8 2304 :=
  ScalarRows.leaf (by decide) Q27Hist.b2304x8 rc2304 sc2304
private noncomputable def p2048v9 : SeedCache.Page 27 9 2048 := SeedCache.join p2048v8 p2304v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2560 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b2560x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2560 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc2560.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2560v8 : SeedCache.Page 27 8 2560 :=
  ScalarRows.leaf (by decide) Q27Hist.b2560x8 rc2560 sc2560
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2816 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b2816x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2816 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc2816.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2816v8 : SeedCache.Page 27 8 2816 :=
  ScalarRows.leaf (by decide) Q27Hist.b2816x8 rc2816 sc2816
private noncomputable def p2560v9 : SeedCache.Page 27 9 2560 := SeedCache.join p2560v8 p2816v8
private noncomputable def p2048v10 : SeedCache.Page 27 10 2048 := SeedCache.join p2048v9 p2560v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3072 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b3072x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3072 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc3072.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3072v8 : SeedCache.Page 27 8 3072 :=
  ScalarRows.leaf (by decide) Q27Hist.b3072x8 rc3072 sc3072
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3328 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b3328x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3328 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc3328.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3328v8 : SeedCache.Page 27 8 3328 :=
  ScalarRows.leaf (by decide) Q27Hist.b3328x8 rc3328 sc3328
private noncomputable def p3072v9 : SeedCache.Page 27 9 3072 := SeedCache.join p3072v8 p3328v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3584 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b3584x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3584 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc3584.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3584v8 : SeedCache.Page 27 8 3584 :=
  ScalarRows.leaf (by decide) Q27Hist.b3584x8 rc3584 sc3584
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3840 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b3840x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3840 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc3840.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3840v8 : SeedCache.Page 27 8 3840 :=
  ScalarRows.leaf (by decide) Q27Hist.b3840x8 rc3840 sc3840
private noncomputable def p3584v9 : SeedCache.Page 27 9 3584 := SeedCache.join p3584v8 p3840v8
private noncomputable def p3072v10 : SeedCache.Page 27 10 3072 := SeedCache.join p3072v9 p3584v9
private noncomputable def p2048v11 : SeedCache.Page 27 11 2048 := SeedCache.join p2048v10 p3072v10
private noncomputable def p0v12 : SeedCache.Page 27 12 0 := SeedCache.join p0v11 p2048v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4096 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b4096x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4096 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc4096.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4096v8 : SeedCache.Page 27 8 4096 :=
  ScalarRows.leaf (by decide) Q27Hist.b4096x8 rc4096 sc4096
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4352 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b4352x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4352 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc4352.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4352v8 : SeedCache.Page 27 8 4352 :=
  ScalarRows.leaf (by decide) Q27Hist.b4352x8 rc4352 sc4352
private noncomputable def p4096v9 : SeedCache.Page 27 9 4096 := SeedCache.join p4096v8 p4352v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4608 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b4608x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4608 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc4608.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4608v8 : SeedCache.Page 27 8 4608 :=
  ScalarRows.leaf (by decide) Q27Hist.b4608x8 rc4608 sc4608
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4864 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b4864x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4864 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc4864.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4864v8 : SeedCache.Page 27 8 4864 :=
  ScalarRows.leaf (by decide) Q27Hist.b4864x8 rc4864 sc4864
private noncomputable def p4608v9 : SeedCache.Page 27 9 4608 := SeedCache.join p4608v8 p4864v8
private noncomputable def p4096v10 : SeedCache.Page 27 10 4096 := SeedCache.join p4096v9 p4608v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5120 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b5120x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5120 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc5120.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5120v8 : SeedCache.Page 27 8 5120 :=
  ScalarRows.leaf (by decide) Q27Hist.b5120x8 rc5120 sc5120
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5376 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b5376x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5376 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc5376.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5376v8 : SeedCache.Page 27 8 5376 :=
  ScalarRows.leaf (by decide) Q27Hist.b5376x8 rc5376 sc5376
private noncomputable def p5120v9 : SeedCache.Page 27 9 5120 := SeedCache.join p5120v8 p5376v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5632 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b5632x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5632 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc5632.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5632v8 : SeedCache.Page 27 8 5632 :=
  ScalarRows.leaf (by decide) Q27Hist.b5632x8 rc5632 sc5632
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5888 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b5888x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5888 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc5888.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5888v8 : SeedCache.Page 27 8 5888 :=
  ScalarRows.leaf (by decide) Q27Hist.b5888x8 rc5888 sc5888
private noncomputable def p5632v9 : SeedCache.Page 27 9 5632 := SeedCache.join p5632v8 p5888v8
private noncomputable def p5120v10 : SeedCache.Page 27 10 5120 := SeedCache.join p5120v9 p5632v9
private noncomputable def p4096v11 : SeedCache.Page 27 11 4096 := SeedCache.join p4096v10 p5120v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6144 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b6144x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6144 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc6144.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6144v8 : SeedCache.Page 27 8 6144 :=
  ScalarRows.leaf (by decide) Q27Hist.b6144x8 rc6144 sc6144
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6400 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b6400x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6400 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc6400.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6400v8 : SeedCache.Page 27 8 6400 :=
  ScalarRows.leaf (by decide) Q27Hist.b6400x8 rc6400 sc6400
private noncomputable def p6144v9 : SeedCache.Page 27 9 6144 := SeedCache.join p6144v8 p6400v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6656 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b6656x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6656 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc6656.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6656v8 : SeedCache.Page 27 8 6656 :=
  ScalarRows.leaf (by decide) Q27Hist.b6656x8 rc6656 sc6656
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6912 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b6912x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6912 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc6912.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6912v8 : SeedCache.Page 27 8 6912 :=
  ScalarRows.leaf (by decide) Q27Hist.b6912x8 rc6912 sc6912
private noncomputable def p6656v9 : SeedCache.Page 27 9 6656 := SeedCache.join p6656v8 p6912v8
private noncomputable def p6144v10 : SeedCache.Page 27 10 6144 := SeedCache.join p6144v9 p6656v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7168 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b7168x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7168 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc7168.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7168v8 : SeedCache.Page 27 8 7168 :=
  ScalarRows.leaf (by decide) Q27Hist.b7168x8 rc7168 sc7168
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7424 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b7424x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7424 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc7424.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7424v8 : SeedCache.Page 27 8 7424 :=
  ScalarRows.leaf (by decide) Q27Hist.b7424x8 rc7424 sc7424
private noncomputable def p7168v9 : SeedCache.Page 27 9 7168 := SeedCache.join p7168v8 p7424v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7680 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b7680x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7680 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc7680.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7680v8 : SeedCache.Page 27 8 7680 :=
  ScalarRows.leaf (by decide) Q27Hist.b7680x8 rc7680 sc7680
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7936 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b7936x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7936 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc7936.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7936v8 : SeedCache.Page 27 8 7936 :=
  ScalarRows.leaf (by decide) Q27Hist.b7936x8 rc7936 sc7936
private noncomputable def p7680v9 : SeedCache.Page 27 9 7680 := SeedCache.join p7680v8 p7936v8
private noncomputable def p7168v10 : SeedCache.Page 27 10 7168 := SeedCache.join p7168v9 p7680v9
private noncomputable def p6144v11 : SeedCache.Page 27 11 6144 := SeedCache.join p6144v10 p7168v10
private noncomputable def p4096v12 : SeedCache.Page 27 12 4096 := SeedCache.join p4096v11 p6144v11
private noncomputable def p0v13 : SeedCache.Page 27 13 0 := SeedCache.join p0v12 p4096v12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8192 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b8192x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8192 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc8192.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8192v8 : SeedCache.Page 27 8 8192 :=
  ScalarRows.leaf (by decide) Q27Hist.b8192x8 rc8192 sc8192
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8448 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b8448x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8448 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc8448.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8448v8 : SeedCache.Page 27 8 8448 :=
  ScalarRows.leaf (by decide) Q27Hist.b8448x8 rc8448 sc8448
private noncomputable def p8192v9 : SeedCache.Page 27 9 8192 := SeedCache.join p8192v8 p8448v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8704 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b8704x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8704 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc8704.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8704v8 : SeedCache.Page 27 8 8704 :=
  ScalarRows.leaf (by decide) Q27Hist.b8704x8 rc8704 sc8704
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8960 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b8960x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8960 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc8960.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8960v8 : SeedCache.Page 27 8 8960 :=
  ScalarRows.leaf (by decide) Q27Hist.b8960x8 rc8960 sc8960
private noncomputable def p8704v9 : SeedCache.Page 27 9 8704 := SeedCache.join p8704v8 p8960v8
private noncomputable def p8192v10 : SeedCache.Page 27 10 8192 := SeedCache.join p8192v9 p8704v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9216 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b9216x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9216 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc9216.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9216v8 : SeedCache.Page 27 8 9216 :=
  ScalarRows.leaf (by decide) Q27Hist.b9216x8 rc9216 sc9216
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9472 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b9472x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9472 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc9472.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9472v8 : SeedCache.Page 27 8 9472 :=
  ScalarRows.leaf (by decide) Q27Hist.b9472x8 rc9472 sc9472
private noncomputable def p9216v9 : SeedCache.Page 27 9 9216 := SeedCache.join p9216v8 p9472v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9728 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b9728x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9728 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc9728.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9728v8 : SeedCache.Page 27 8 9728 :=
  ScalarRows.leaf (by decide) Q27Hist.b9728x8 rc9728 sc9728
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9984 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b9984x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9984 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc9984.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9984v8 : SeedCache.Page 27 8 9984 :=
  ScalarRows.leaf (by decide) Q27Hist.b9984x8 rc9984 sc9984
private noncomputable def p9728v9 : SeedCache.Page 27 9 9728 := SeedCache.join p9728v8 p9984v8
private noncomputable def p9216v10 : SeedCache.Page 27 10 9216 := SeedCache.join p9216v9 p9728v9
private noncomputable def p8192v11 : SeedCache.Page 27 11 8192 := SeedCache.join p8192v10 p9216v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10240 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b10240x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10240 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc10240.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10240v8 : SeedCache.Page 27 8 10240 :=
  ScalarRows.leaf (by decide) Q27Hist.b10240x8 rc10240 sc10240
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10496 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b10496x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10496 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc10496.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10496v8 : SeedCache.Page 27 8 10496 :=
  ScalarRows.leaf (by decide) Q27Hist.b10496x8 rc10496 sc10496
private noncomputable def p10240v9 : SeedCache.Page 27 9 10240 := SeedCache.join p10240v8 p10496v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10752 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b10752x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10752 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc10752.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10752v8 : SeedCache.Page 27 8 10752 :=
  ScalarRows.leaf (by decide) Q27Hist.b10752x8 rc10752 sc10752
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11008 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b11008x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11008 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc11008.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11008v8 : SeedCache.Page 27 8 11008 :=
  ScalarRows.leaf (by decide) Q27Hist.b11008x8 rc11008 sc11008
private noncomputable def p10752v9 : SeedCache.Page 27 9 10752 := SeedCache.join p10752v8 p11008v8
private noncomputable def p10240v10 : SeedCache.Page 27 10 10240 := SeedCache.join p10240v9 p10752v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11264 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b11264x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11264 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc11264.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11264v8 : SeedCache.Page 27 8 11264 :=
  ScalarRows.leaf (by decide) Q27Hist.b11264x8 rc11264 sc11264
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11520 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b11520x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11520 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc11520.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11520v8 : SeedCache.Page 27 8 11520 :=
  ScalarRows.leaf (by decide) Q27Hist.b11520x8 rc11520 sc11520
private noncomputable def p11264v9 : SeedCache.Page 27 9 11264 := SeedCache.join p11264v8 p11520v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11776 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b11776x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11776 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc11776.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11776v8 : SeedCache.Page 27 8 11776 :=
  ScalarRows.leaf (by decide) Q27Hist.b11776x8 rc11776 sc11776
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12032 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b12032x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12032 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc12032.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12032v8 : SeedCache.Page 27 8 12032 :=
  ScalarRows.leaf (by decide) Q27Hist.b12032x8 rc12032 sc12032
private noncomputable def p11776v9 : SeedCache.Page 27 9 11776 := SeedCache.join p11776v8 p12032v8
private noncomputable def p11264v10 : SeedCache.Page 27 10 11264 := SeedCache.join p11264v9 p11776v9
private noncomputable def p10240v11 : SeedCache.Page 27 11 10240 := SeedCache.join p10240v10 p11264v10
private noncomputable def p8192v12 : SeedCache.Page 27 12 8192 := SeedCache.join p8192v11 p10240v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12288 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b12288x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12288 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc12288.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12288v8 : SeedCache.Page 27 8 12288 :=
  ScalarRows.leaf (by decide) Q27Hist.b12288x8 rc12288 sc12288
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12544 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b12544x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12544 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc12544.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12544v8 : SeedCache.Page 27 8 12544 :=
  ScalarRows.leaf (by decide) Q27Hist.b12544x8 rc12544 sc12544
private noncomputable def p12288v9 : SeedCache.Page 27 9 12288 := SeedCache.join p12288v8 p12544v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12800 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b12800x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12800 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc12800.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12800v8 : SeedCache.Page 27 8 12800 :=
  ScalarRows.leaf (by decide) Q27Hist.b12800x8 rc12800 sc12800
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13056 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b13056x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13056 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc13056.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13056v8 : SeedCache.Page 27 8 13056 :=
  ScalarRows.leaf (by decide) Q27Hist.b13056x8 rc13056 sc13056
private noncomputable def p12800v9 : SeedCache.Page 27 9 12800 := SeedCache.join p12800v8 p13056v8
private noncomputable def p12288v10 : SeedCache.Page 27 10 12288 := SeedCache.join p12288v9 p12800v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13312 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b13312x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13312 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc13312.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13312v8 : SeedCache.Page 27 8 13312 :=
  ScalarRows.leaf (by decide) Q27Hist.b13312x8 rc13312 sc13312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13568 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b13568x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13568 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc13568.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13568v8 : SeedCache.Page 27 8 13568 :=
  ScalarRows.leaf (by decide) Q27Hist.b13568x8 rc13568 sc13568
private noncomputable def p13312v9 : SeedCache.Page 27 9 13312 := SeedCache.join p13312v8 p13568v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13824 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b13824x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13824 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc13824.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13824v8 : SeedCache.Page 27 8 13824 :=
  ScalarRows.leaf (by decide) Q27Hist.b13824x8 rc13824 sc13824
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14080 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b14080x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14080 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc14080.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14080v8 : SeedCache.Page 27 8 14080 :=
  ScalarRows.leaf (by decide) Q27Hist.b14080x8 rc14080 sc14080
private noncomputable def p13824v9 : SeedCache.Page 27 9 13824 := SeedCache.join p13824v8 p14080v8
private noncomputable def p13312v10 : SeedCache.Page 27 10 13312 := SeedCache.join p13312v9 p13824v9
private noncomputable def p12288v11 : SeedCache.Page 27 11 12288 := SeedCache.join p12288v10 p13312v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14336 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b14336x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14336 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc14336.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14336v8 : SeedCache.Page 27 8 14336 :=
  ScalarRows.leaf (by decide) Q27Hist.b14336x8 rc14336 sc14336
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14592 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b14592x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14592 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc14592.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14592v8 : SeedCache.Page 27 8 14592 :=
  ScalarRows.leaf (by decide) Q27Hist.b14592x8 rc14592 sc14592
private noncomputable def p14336v9 : SeedCache.Page 27 9 14336 := SeedCache.join p14336v8 p14592v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14848 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b14848x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14848 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc14848.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14848v8 : SeedCache.Page 27 8 14848 :=
  ScalarRows.leaf (by decide) Q27Hist.b14848x8 rc14848 sc14848
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15104 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b15104x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15104 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc15104.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15104v8 : SeedCache.Page 27 8 15104 :=
  ScalarRows.leaf (by decide) Q27Hist.b15104x8 rc15104 sc15104
private noncomputable def p14848v9 : SeedCache.Page 27 9 14848 := SeedCache.join p14848v8 p15104v8
private noncomputable def p14336v10 : SeedCache.Page 27 10 14336 := SeedCache.join p14336v9 p14848v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15360 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b15360x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15360 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc15360.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15360v8 : SeedCache.Page 27 8 15360 :=
  ScalarRows.leaf (by decide) Q27Hist.b15360x8 rc15360 sc15360
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15616 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b15616x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15616 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc15616.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15616v8 : SeedCache.Page 27 8 15616 :=
  ScalarRows.leaf (by decide) Q27Hist.b15616x8 rc15616 sc15616
private noncomputable def p15360v9 : SeedCache.Page 27 9 15360 := SeedCache.join p15360v8 p15616v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15872 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b15872x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15872 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc15872.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15872v8 : SeedCache.Page 27 8 15872 :=
  ScalarRows.leaf (by decide) Q27Hist.b15872x8 rc15872 sc15872
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16128 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b16128x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16128 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc16128.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16128v8 : SeedCache.Page 27 8 16128 :=
  ScalarRows.leaf (by decide) Q27Hist.b16128x8 rc16128 sc16128
private noncomputable def p15872v9 : SeedCache.Page 27 9 15872 := SeedCache.join p15872v8 p16128v8
private noncomputable def p15360v10 : SeedCache.Page 27 10 15360 := SeedCache.join p15360v9 p15872v9
private noncomputable def p14336v11 : SeedCache.Page 27 11 14336 := SeedCache.join p14336v10 p15360v10
private noncomputable def p12288v12 : SeedCache.Page 27 12 12288 := SeedCache.join p12288v11 p14336v11
private noncomputable def p8192v13 : SeedCache.Page 27 13 8192 := SeedCache.join p8192v12 p12288v12
private noncomputable def p0v14 : SeedCache.Page 27 14 0 := SeedCache.join p0v13 p8192v13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16384 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b16384x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16384 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc16384.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16384v8 : SeedCache.Page 27 8 16384 :=
  ScalarRows.leaf (by decide) Q27Hist.b16384x8 rc16384 sc16384
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16640 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b16640x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16640 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc16640.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16640v8 : SeedCache.Page 27 8 16640 :=
  ScalarRows.leaf (by decide) Q27Hist.b16640x8 rc16640 sc16640
private noncomputable def p16384v9 : SeedCache.Page 27 9 16384 := SeedCache.join p16384v8 p16640v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16896 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b16896x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16896 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc16896.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16896v8 : SeedCache.Page 27 8 16896 :=
  ScalarRows.leaf (by decide) Q27Hist.b16896x8 rc16896 sc16896
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc17152 : {v : List ℕ // v=SeedCache.rowVals Q27Hist.b17152x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc17152 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 27 8 rc17152.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p17152v8 : SeedCache.Page 27 8 17152 :=
  ScalarRows.leaf (by decide) Q27Hist.b17152x8 rc17152 sc17152
private noncomputable def p16896v9 : SeedCache.Page 27 9 16896 := SeedCache.join p16896v8 p17152v8
private noncomputable def p16384v10 : SeedCache.Page 27 10 16384 := SeedCache.join p16384v9 p16896v9
private noncomputable def p17408v10 : SeedCache.Page 27 10 17408 := SeedCache.empty (by decide) (by decide)
private noncomputable def p16384v11 : SeedCache.Page 27 11 16384 := SeedCache.join p16384v10 p17408v10
private noncomputable def p18432v11 : SeedCache.Page 27 11 18432 := SeedCache.empty (by decide) (by decide)
private noncomputable def p16384v12 : SeedCache.Page 27 12 16384 := SeedCache.join p16384v11 p18432v11
private noncomputable def p20480v12 : SeedCache.Page 27 12 20480 := SeedCache.empty (by decide) (by decide)
private noncomputable def p16384v13 : SeedCache.Page 27 13 16384 := SeedCache.join p16384v12 p20480v12
private noncomputable def p24576v13 : SeedCache.Page 27 13 24576 := SeedCache.empty (by decide) (by decide)
private noncomputable def p16384v14 : SeedCache.Page 27 14 16384 := SeedCache.join p16384v13 p24576v13
private noncomputable def p0v15 : SeedCache.Page 27 15 0 := SeedCache.join p0v14 p16384v14
noncomputable abbrev seed := p0v15
theorem baseScalar : scalarInput base=trim 64 (span 27 1) seed.scalar :=
  SeedCache.rootScalar (by decide) Q27Hist.root seed (by decide)
theorem baseRows : startWords base=SeedCache.starting seed :=
  SeedCache.rootRows (by decide) Q27Hist.root seed (by decide)

end PrimePowerAP.Q27Base

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q27Base

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def scalarBox1 : {v : ℕ // v=Nat.mul (trim 64 (span 27 1) seed.scalar) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s1 : Scalar 27 1 :=
  initial (by decide) base scalarBox1.val ((scalarBox1.property.trans (Nat.mul_one _)).trans baseScalar.symm) (by decide +kernel)

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q27Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q27Base

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def scalarGuard : {_u : PUnit // ScalarGuardChain.checks 27 s1.data 1 6 s1.data=true} := ⟨(),by decide +kernel⟩

noncomputable def s2 : Scalar 27 2 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 2 (by decide) (by decide)
noncomputable def s3 : Scalar 27 3 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 3 (by decide) (by decide)
noncomputable def s4 : Scalar 27 4 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 4 (by decide) (by decide)
noncomputable def s5 : Scalar 27 5 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 5 (by decide) (by decide)
noncomputable def s6 : Scalar 27 6 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 6 (by decide) (by decide)
noncomputable def s7 : Scalar 27 7 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 7 (by decide) (by decide)

end PrimePowerAP.Q27Family

namespace PrimePowerAP.Q25Family

open ScalarLayers

noncomputable def s1 : Scalar 25 1 := SharedScalar.smaller 1 Q27Family.s1
noncomputable def s2 : Scalar 25 2 := SharedScalar.smaller 2 Q27Family.s2
noncomputable def s3 : Scalar 25 3 := SharedScalar.smaller 3 Q27Family.s3
noncomputable def s4 : Scalar 25 4 := SharedScalar.smaller 4 Q27Family.s4
noncomputable def s5 : Scalar 25 5 := SharedScalar.smaller 5 Q27Family.s5
noncomputable def s6 : Scalar 25 6 := SharedScalar.smaller 6 Q27Family.s6
noncomputable def s7 : Scalar 25 7 := SharedScalar.smaller 7 Q27Family.s7

end PrimePowerAP.Q25Family
