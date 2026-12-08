import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FiniteBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

namespace PrimePowerAP.Q9Hist
open HistBank
noncomputable def b0x8 : HistBank.Block 9 8 0 := join b0x7 b128x7
noncomputable def b256x8 : HistBank.Block 9 8 256 := join b256x7 b384x7
noncomputable def b0x9 : HistBank.Block 9 9 0 := join b0x8 b256x8
noncomputable def b512x8 : HistBank.Block 9 8 512 := join b512x7 b640x7
noncomputable def b768x8 : HistBank.Block 9 8 768 := join b768x7 b896x7
noncomputable def b512x9 : HistBank.Block 9 9 512 := join b512x8 b768x8
noncomputable def b0x10 : HistBank.Block 9 10 0 := join b0x9 b512x9
noncomputable def b1024x8 : HistBank.Block 9 8 1024 := join b1024x7 b1152x7
noncomputable def b1280x8 : HistBank.Block 9 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : HistBank.Block 9 9 1024 := join b1024x8 b1280x8
noncomputable def b1536x8 : HistBank.Block 9 8 1536 := join b1536x7 b1664x7
noncomputable def b1792x8 : HistBank.Block 9 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : HistBank.Block 9 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : HistBank.Block 9 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : HistBank.Block 9 11 0 := join b0x10 b1024x10
noncomputable def b2048x8 : HistBank.Block 9 8 2048 := join b2048x7 b2176x7
noncomputable def b2304x8 : HistBank.Block 9 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : HistBank.Block 9 9 2048 := join b2048x8 b2304x8
noncomputable def b2560x8 : HistBank.Block 9 8 2560 := join b2560x7 b2688x7
noncomputable def b2816x8 : HistBank.Block 9 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : HistBank.Block 9 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : HistBank.Block 9 10 2048 := join b2048x9 b2560x9
noncomputable def b3072x8 : HistBank.Block 9 8 3072 := join b3072x7 b3200x7
noncomputable def b3328x8 : HistBank.Block 9 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : HistBank.Block 9 9 3072 := join b3072x8 b3328x8
noncomputable def b3584x8 : HistBank.Block 9 8 3584 := join b3584x7 b3712x7
noncomputable def b3840x8 : HistBank.Block 9 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : HistBank.Block 9 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : HistBank.Block 9 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : HistBank.Block 9 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : HistBank.Block 9 12 0 := join b0x11 b2048x11
noncomputable def b4096x8 : HistBank.Block 9 8 4096 := join b4096x7 b4224x7
noncomputable def b4352x8 : HistBank.Block 9 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : HistBank.Block 9 9 4096 := join b4096x8 b4352x8
noncomputable def b4608x8 : HistBank.Block 9 8 4608 := join b4608x7 b4736x7
noncomputable def b4864x8 : HistBank.Block 9 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : HistBank.Block 9 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : HistBank.Block 9 10 4096 := join b4096x9 b4608x9
noncomputable def b5120x8 : HistBank.Block 9 8 5120 := join b5120x7 b5248x7
noncomputable def b5376x8 : HistBank.Block 9 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : HistBank.Block 9 9 5120 := join b5120x8 b5376x8
noncomputable def b5632x8 : HistBank.Block 9 8 5632 := join b5632x7 b5760x7
noncomputable def b5888x8 : HistBank.Block 9 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : HistBank.Block 9 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : HistBank.Block 9 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : HistBank.Block 9 11 4096 := join b4096x10 b5120x10
noncomputable def b6144x8 : HistBank.Block 9 8 6144 := join b6144x7 b6272x7
noncomputable def b6400x8 : HistBank.Block 9 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : HistBank.Block 9 9 6144 := join b6144x8 b6400x8
noncomputable def b6656x8 : HistBank.Block 9 8 6656 := join b6656x7 b6784x7
noncomputable def b6912x8 : HistBank.Block 9 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : HistBank.Block 9 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : HistBank.Block 9 10 6144 := join b6144x9 b6656x9
noncomputable def b7168x8 : HistBank.Block 9 8 7168 := join b7168x7 b7296x7
noncomputable def b7424x8 : HistBank.Block 9 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : HistBank.Block 9 9 7168 := join b7168x8 b7424x8
noncomputable def b7680x8 : HistBank.Block 9 8 7680 := join b7680x7 b7808x7
noncomputable def b7936x8 : HistBank.Block 9 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : HistBank.Block 9 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : HistBank.Block 9 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : HistBank.Block 9 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : HistBank.Block 9 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : HistBank.Block 9 13 0 := join b0x12 b4096x12
noncomputable def b8192x8 : HistBank.Block 9 8 8192 := join b8192x7 b8320x7
noncomputable def b8448x8 : HistBank.Block 9 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : HistBank.Block 9 9 8192 := join b8192x8 b8448x8
noncomputable def b8704x8 : HistBank.Block 9 8 8704 := join b8704x7 b8832x7
noncomputable def b8960x8 : HistBank.Block 9 8 8960 := join b8960x7 b9088x7
noncomputable def b8704x9 : HistBank.Block 9 9 8704 := join b8704x8 b8960x8
noncomputable def b8192x10 : HistBank.Block 9 10 8192 := join b8192x9 b8704x9
noncomputable def b9216x8 : HistBank.Block 9 8 9216 := join b9216x7 b9344x7
noncomputable def b9472x8 : HistBank.Block 9 8 9472 := join b9472x7 b9600x7
noncomputable def b9216x9 : HistBank.Block 9 9 9216 := join b9216x8 b9472x8
noncomputable def b9728x8 : HistBank.Block 9 8 9728 := join b9728x7 b9856x7
noncomputable def b9984x8 : HistBank.Block 9 8 9984 := join b9984x7 b10112x7
noncomputable def b9728x9 : HistBank.Block 9 9 9728 := join b9728x8 b9984x8
noncomputable def b9216x10 : HistBank.Block 9 10 9216 := join b9216x9 b9728x9
noncomputable def b8192x11 : HistBank.Block 9 11 8192 := join b8192x10 b9216x10
noncomputable def b10240x8 : HistBank.Block 9 8 10240 := join b10240x7 b10368x7
noncomputable def b10496x8 : HistBank.Block 9 8 10496 := join b10496x7 b10624x7
noncomputable def b10240x9 : HistBank.Block 9 9 10240 := join b10240x8 b10496x8
noncomputable def b10752x8 : HistBank.Block 9 8 10752 := join b10752x7 b10880x7
noncomputable def b11008x8 : HistBank.Block 9 8 11008 := join b11008x7 b11136x7
noncomputable def b10752x9 : HistBank.Block 9 9 10752 := join b10752x8 b11008x8
noncomputable def b10240x10 : HistBank.Block 9 10 10240 := join b10240x9 b10752x9
noncomputable def b11264x8 : HistBank.Block 9 8 11264 := join b11264x7 b11392x7
noncomputable def b11520x8 : HistBank.Block 9 8 11520 := join b11520x7 b11648x7
noncomputable def b11264x9 : HistBank.Block 9 9 11264 := join b11264x8 b11520x8
noncomputable def b11776x8 : HistBank.Block 9 8 11776 := join b11776x7 b11904x7
noncomputable def b12032x8 : HistBank.Block 9 8 12032 := join b12032x7 b12160x7
noncomputable def b11776x9 : HistBank.Block 9 9 11776 := join b11776x8 b12032x8
noncomputable def b11264x10 : HistBank.Block 9 10 11264 := join b11264x9 b11776x9
noncomputable def b10240x11 : HistBank.Block 9 11 10240 := join b10240x10 b11264x10
noncomputable def b8192x12 : HistBank.Block 9 12 8192 := join b8192x11 b10240x11
noncomputable def b12288x8 : HistBank.Block 9 8 12288 := join b12288x7 b12416x7
noncomputable def b12544x8 : HistBank.Block 9 8 12544 := join b12544x7 b12672x7
noncomputable def b12288x9 : HistBank.Block 9 9 12288 := join b12288x8 b12544x8
noncomputable def b12800x8 : HistBank.Block 9 8 12800 := join b12800x7 b12928x7
noncomputable def b13056x8 : HistBank.Block 9 8 13056 := join b13056x7 b13184x7
noncomputable def b12800x9 : HistBank.Block 9 9 12800 := join b12800x8 b13056x8
noncomputable def b12288x10 : HistBank.Block 9 10 12288 := join b12288x9 b12800x9
noncomputable def b13312x8 : HistBank.Block 9 8 13312 := join b13312x7 b13440x7
noncomputable def b13568x8 : HistBank.Block 9 8 13568 := join b13568x7 b13696x7
noncomputable def b13312x9 : HistBank.Block 9 9 13312 := join b13312x8 b13568x8
noncomputable def b13824x8 : HistBank.Block 9 8 13824 := join b13824x7 b13952x7
noncomputable def b14080x8 : HistBank.Block 9 8 14080 := join b14080x7 b14208x7
noncomputable def b13824x9 : HistBank.Block 9 9 13824 := join b13824x8 b14080x8
noncomputable def b13312x10 : HistBank.Block 9 10 13312 := join b13312x9 b13824x9
noncomputable def b12288x11 : HistBank.Block 9 11 12288 := join b12288x10 b13312x10
noncomputable def b14336x8 : HistBank.Block 9 8 14336 := join b14336x7 b14464x7
noncomputable def b14592x8 : HistBank.Block 9 8 14592 := join b14592x7 b14720x7
noncomputable def b14336x9 : HistBank.Block 9 9 14336 := join b14336x8 b14592x8
noncomputable def b14848x8 : HistBank.Block 9 8 14848 := join b14848x7 b14976x7
noncomputable def b15104x8 : HistBank.Block 9 8 15104 := join b15104x7 b15232x7
noncomputable def b14848x9 : HistBank.Block 9 9 14848 := join b14848x8 b15104x8
noncomputable def b14336x10 : HistBank.Block 9 10 14336 := join b14336x9 b14848x9
noncomputable def b15360x8 : HistBank.Block 9 8 15360 := join b15360x7 b15488x7
noncomputable def b15616x8 : HistBank.Block 9 8 15616 := join b15616x7 b15744x7
noncomputable def b15360x9 : HistBank.Block 9 9 15360 := join b15360x8 b15616x8
noncomputable def b15872x8 : HistBank.Block 9 8 15872 := join b15872x7 b16000x7
noncomputable def b16128x8 : HistBank.Block 9 8 16128 := join b16128x7 b16256x7
noncomputable def b15872x9 : HistBank.Block 9 9 15872 := join b15872x8 b16128x8
noncomputable def b15360x10 : HistBank.Block 9 10 15360 := join b15360x9 b15872x9
noncomputable def b14336x11 : HistBank.Block 9 11 14336 := join b14336x10 b15360x10
noncomputable def b12288x12 : HistBank.Block 9 12 12288 := join b12288x11 b14336x11
noncomputable def b8192x13 : HistBank.Block 9 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : HistBank.Block 9 14 0 := join b0x13 b8192x13
noncomputable def b16384x8 : HistBank.Block 9 8 16384 := join b16384x7 b16512x7
noncomputable def b16640x8 : HistBank.Block 9 8 16640 := join b16640x7 b16768x7
noncomputable def b16384x9 : HistBank.Block 9 9 16384 := join b16384x8 b16640x8
noncomputable def b16896x8 : HistBank.Block 9 8 16896 := join b16896x7 b17024x7
noncomputable def b17152x8 : HistBank.Block 9 8 17152 := join b17152x7 b17280x7
noncomputable def b16896x9 : HistBank.Block 9 9 16896 := join b16896x8 b17152x8
noncomputable def b16384x10 : HistBank.Block 9 10 16384 := join b16384x9 b16896x9
noncomputable def b17408x8 : HistBank.Block 9 8 17408 := join b17408x7 b17536x7
noncomputable def b17664x8 : HistBank.Block 9 8 17664 := join b17664x7 b17792x7
noncomputable def b17408x9 : HistBank.Block 9 9 17408 := join b17408x8 b17664x8
noncomputable def b17920x8 : HistBank.Block 9 8 17920 := join b17920x7 b18048x7
noncomputable def b18176x8 : HistBank.Block 9 8 18176 := join b18176x7 b18304x7
noncomputable def b17920x9 : HistBank.Block 9 9 17920 := join b17920x8 b18176x8
noncomputable def b17408x10 : HistBank.Block 9 10 17408 := join b17408x9 b17920x9
noncomputable def b16384x11 : HistBank.Block 9 11 16384 := join b16384x10 b17408x10
noncomputable def b18432x8 : HistBank.Block 9 8 18432 := join b18432x7 b18560x7
noncomputable def b18688x8 : HistBank.Block 9 8 18688 := join b18688x7 b18816x7
noncomputable def b18432x9 : HistBank.Block 9 9 18432 := join b18432x8 b18688x8
noncomputable def b18944x8 : HistBank.Block 9 8 18944 := join b18944x7 b19072x7
noncomputable def b19200x8 : HistBank.Block 9 8 19200 := join b19200x7 b19328x7
noncomputable def b18944x9 : HistBank.Block 9 9 18944 := join b18944x8 b19200x8
noncomputable def b18432x10 : HistBank.Block 9 10 18432 := join b18432x9 b18944x9
noncomputable def b19456x8 : HistBank.Block 9 8 19456 := join b19456x7 b19584x7
noncomputable def b19712x8 : HistBank.Block 9 8 19712 := join b19712x7 b19840x7
noncomputable def b19456x9 : HistBank.Block 9 9 19456 := join b19456x8 b19712x8
noncomputable def b19968x8 : HistBank.Block 9 8 19968 := join b19968x7 b20096x7
noncomputable def b20224x8 : HistBank.Block 9 8 20224 := join b20224x7 b20352x7
noncomputable def b19968x9 : HistBank.Block 9 9 19968 := join b19968x8 b20224x8
noncomputable def b19456x10 : HistBank.Block 9 10 19456 := join b19456x9 b19968x9
noncomputable def b18432x11 : HistBank.Block 9 11 18432 := join b18432x10 b19456x10
noncomputable def b16384x12 : HistBank.Block 9 12 16384 := join b16384x11 b18432x11
noncomputable def b20480x8 : HistBank.Block 9 8 20480 := join b20480x7 b20608x7
noncomputable def b20736x8 : HistBank.Block 9 8 20736 := join b20736x7 b20864x7
noncomputable def b20480x9 : HistBank.Block 9 9 20480 := join b20480x8 b20736x8
noncomputable def b20992x8 : HistBank.Block 9 8 20992 := join b20992x7 b21120x7
noncomputable def b21248x8 : HistBank.Block 9 8 21248 := join b21248x7 b21376x7
noncomputable def b20992x9 : HistBank.Block 9 9 20992 := join b20992x8 b21248x8
noncomputable def b20480x10 : HistBank.Block 9 10 20480 := join b20480x9 b20992x9
noncomputable def b21504x8 : HistBank.Block 9 8 21504 := join b21504x7 b21632x7
noncomputable def b21760x8 : HistBank.Block 9 8 21760 := join b21760x7 b21888x7
noncomputable def b21504x9 : HistBank.Block 9 9 21504 := join b21504x8 b21760x8
noncomputable def b22016x8 : HistBank.Block 9 8 22016 := join b22016x7 b22144x7
noncomputable def b22272x8 : HistBank.Block 9 8 22272 := join b22272x7 b22400x7
noncomputable def b22016x9 : HistBank.Block 9 9 22016 := join b22016x8 b22272x8
noncomputable def b21504x10 : HistBank.Block 9 10 21504 := join b21504x9 b22016x9
noncomputable def b20480x11 : HistBank.Block 9 11 20480 := join b20480x10 b21504x10
noncomputable def b22528x8 : HistBank.Block 9 8 22528 := join b22528x7 b22656x7
noncomputable def b22784x8 : HistBank.Block 9 8 22784 := join b22784x7 b22912x7
noncomputable def b22528x9 : HistBank.Block 9 9 22528 := join b22528x8 b22784x8
noncomputable def b23040x8 : HistBank.Block 9 8 23040 := join b23040x7 b23168x7
noncomputable def b23296x8 : HistBank.Block 9 8 23296 := join b23296x7 b23424x7
noncomputable def b23040x9 : HistBank.Block 9 9 23040 := join b23040x8 b23296x8
noncomputable def b22528x10 : HistBank.Block 9 10 22528 := join b22528x9 b23040x9
noncomputable def b23552x8 : HistBank.Block 9 8 23552 := join b23552x7 b23680x7
noncomputable def b23808x8 : HistBank.Block 9 8 23808 := join b23808x7 b23936x7
noncomputable def b23552x9 : HistBank.Block 9 9 23552 := join b23552x8 b23808x8
noncomputable def b24064x8 : HistBank.Block 9 8 24064 := join b24064x7 b24192x7
noncomputable def b24320x8 : HistBank.Block 9 8 24320 := join b24320x7 b24448x7
noncomputable def b24064x9 : HistBank.Block 9 9 24064 := join b24064x8 b24320x8
noncomputable def b23552x10 : HistBank.Block 9 10 23552 := join b23552x9 b24064x9
noncomputable def b22528x11 : HistBank.Block 9 11 22528 := join b22528x10 b23552x10
noncomputable def b20480x12 : HistBank.Block 9 12 20480 := join b20480x11 b22528x11
noncomputable def b16384x13 : HistBank.Block 9 13 16384 := join b16384x12 b20480x12
noncomputable def b24576x8 : HistBank.Block 9 8 24576 := join b24576x7 b24704x7
noncomputable def b24832x8 : HistBank.Block 9 8 24832 := join b24832x7 b24960x7
noncomputable def b24576x9 : HistBank.Block 9 9 24576 := join b24576x8 b24832x8
noncomputable def b25088x8 : HistBank.Block 9 8 25088 := join b25088x7 b25216x7
noncomputable def b25344x8 : HistBank.Block 9 8 25344 := join b25344x7 b25472x7
noncomputable def b25088x9 : HistBank.Block 9 9 25088 := join b25088x8 b25344x8
noncomputable def b24576x10 : HistBank.Block 9 10 24576 := join b24576x9 b25088x9
noncomputable def b25600x8 : HistBank.Block 9 8 25600 := join b25600x7 b25728x7
noncomputable def b25856x8 : HistBank.Block 9 8 25856 := join b25856x7 b25984x7
noncomputable def b25600x9 : HistBank.Block 9 9 25600 := join b25600x8 b25856x8
noncomputable def b26112x8 : HistBank.Block 9 8 26112 := join b26112x7 b26240x7
noncomputable def b26368x8 : HistBank.Block 9 8 26368 := join b26368x7 b26496x7
noncomputable def b26112x9 : HistBank.Block 9 9 26112 := join b26112x8 b26368x8
noncomputable def b25600x10 : HistBank.Block 9 10 25600 := join b25600x9 b26112x9
noncomputable def b24576x11 : HistBank.Block 9 11 24576 := join b24576x10 b25600x10
noncomputable def b26624x8 : HistBank.Block 9 8 26624 := join b26624x7 b26752x7
noncomputable def b26880x8 : HistBank.Block 9 8 26880 := join b26880x7 b27008x7
noncomputable def b26624x9 : HistBank.Block 9 9 26624 := join b26624x8 b26880x8
noncomputable def b27136x8 : HistBank.Block 9 8 27136 := join b27136x7 b27264x7
noncomputable def b27392x8 : HistBank.Block 9 8 27392 := join b27392x7 b27520x7
noncomputable def b27136x9 : HistBank.Block 9 9 27136 := join b27136x8 b27392x8
noncomputable def b26624x10 : HistBank.Block 9 10 26624 := join b26624x9 b27136x9
noncomputable def b27648x8 : HistBank.Block 9 8 27648 := join b27648x7 b27776x7
noncomputable def b27904x8 : HistBank.Block 9 8 27904 := join b27904x7 b28032x7
noncomputable def b27648x9 : HistBank.Block 9 9 27648 := join b27648x8 b27904x8
noncomputable def b28160x8 : HistBank.Block 9 8 28160 := join b28160x7 b28288x7
noncomputable def b28416x8 : HistBank.Block 9 8 28416 := join b28416x7 b28544x7
noncomputable def b28160x9 : HistBank.Block 9 9 28160 := join b28160x8 b28416x8
noncomputable def b27648x10 : HistBank.Block 9 10 27648 := join b27648x9 b28160x9
noncomputable def b26624x11 : HistBank.Block 9 11 26624 := join b26624x10 b27648x10
noncomputable def b24576x12 : HistBank.Block 9 12 24576 := join b24576x11 b26624x11
noncomputable def b28672x8 : HistBank.Block 9 8 28672 := join b28672x7 b28800x7
noncomputable def b28928x8 : HistBank.Block 9 8 28928 := join b28928x7 b29056x7
noncomputable def b28672x9 : HistBank.Block 9 9 28672 := join b28672x8 b28928x8
noncomputable def b29184x8 : HistBank.Block 9 8 29184 := join b29184x7 b29312x7
noncomputable def b29440x8 : HistBank.Block 9 8 29440 := join b29440x7 b29568x7
noncomputable def b29184x9 : HistBank.Block 9 9 29184 := join b29184x8 b29440x8
noncomputable def b28672x10 : HistBank.Block 9 10 28672 := join b28672x9 b29184x9
noncomputable def b29696x8 : HistBank.Block 9 8 29696 := join b29696x7 b29824x7
noncomputable def b29952x8 : HistBank.Block 9 8 29952 := join b29952x7 b30080x7
noncomputable def b29696x9 : HistBank.Block 9 9 29696 := join b29696x8 b29952x8
noncomputable def b30208x8 : HistBank.Block 9 8 30208 := join b30208x7 b30336x7
noncomputable def b30464x8 : HistBank.Block 9 8 30464 := join b30464x7 b30592x7
noncomputable def b30208x9 : HistBank.Block 9 9 30208 := join b30208x8 b30464x8
noncomputable def b29696x10 : HistBank.Block 9 10 29696 := join b29696x9 b30208x9
noncomputable def b28672x11 : HistBank.Block 9 11 28672 := join b28672x10 b29696x10
noncomputable def b30720x8 : HistBank.Block 9 8 30720 := join b30720x7 b30848x7
noncomputable def b30976x8 : HistBank.Block 9 8 30976 := join b30976x7 b31104x7
noncomputable def b30720x9 : HistBank.Block 9 9 30720 := join b30720x8 b30976x8
noncomputable def b31360x7 : HistBank.Block 9 7 31360 := join b31360x6 b31424x6
noncomputable def b31232x8 : HistBank.Block 9 8 31232 := join b31232x7 b31360x7
noncomputable def b31488x7 : HistBank.Block 9 7 31488 := join b31488x6 b31552x6
noncomputable def b31616x7 : HistBank.Block 9 7 31616 := join b31616x6 b31680x6
noncomputable def b31488x8 : HistBank.Block 9 8 31488 := join b31488x7 b31616x7
noncomputable def b31232x9 : HistBank.Block 9 9 31232 := join b31232x8 b31488x8
noncomputable def b30720x10 : HistBank.Block 9 10 30720 := join b30720x9 b31232x9
noncomputable def b31744x7 : HistBank.Block 9 7 31744 := join b31744x6 b31808x6
noncomputable def b31872x7 : HistBank.Block 9 7 31872 := join b31872x6 b31936x6
noncomputable def b31744x8 : HistBank.Block 9 8 31744 := join b31744x7 b31872x7
noncomputable def b32000x7 : HistBank.Block 9 7 32000 := join b32000x6 b32064x6
noncomputable def b32128x7 : HistBank.Block 9 7 32128 := join b32128x6 b32192x6
noncomputable def b32000x8 : HistBank.Block 9 8 32000 := join b32000x7 b32128x7
noncomputable def b31744x9 : HistBank.Block 9 9 31744 := join b31744x8 b32000x8
noncomputable def b32256x7 : HistBank.Block 9 7 32256 := join b32256x6 b32320x6
noncomputable def b32384x7 : HistBank.Block 9 7 32384 := join b32384x6 b32448x6
noncomputable def b32256x8 : HistBank.Block 9 8 32256 := join b32256x7 b32384x7
noncomputable def b32512x7 : HistBank.Block 9 7 32512 := join b32512x6 b32576x6
noncomputable def b32640x7 : HistBank.Block 9 7 32640 := join b32640x6 b32704x6
noncomputable def b32512x8 : HistBank.Block 9 8 32512 := join b32512x7 b32640x7
noncomputable def b32256x9 : HistBank.Block 9 9 32256 := join b32256x8 b32512x8
noncomputable def b31744x10 : HistBank.Block 9 10 31744 := join b31744x9 b32256x9
noncomputable def b30720x11 : HistBank.Block 9 11 30720 := join b30720x10 b31744x10
noncomputable def b28672x12 : HistBank.Block 9 12 28672 := join b28672x11 b30720x11
noncomputable def b24576x13 : HistBank.Block 9 13 24576 := join b24576x12 b28672x12
noncomputable def b16384x14 : HistBank.Block 9 14 16384 := join b16384x13 b24576x13
noncomputable def b0x15 : HistBank.Block 9 15 0 := join b0x14 b16384x14
noncomputable def b32768x6 : HistBank.Block 9 6 32768 := join b32768x5 b32800x5
noncomputable def b32832x6 : HistBank.Block 9 6 32832 := join b32832x5 b32864x5
noncomputable def b32768x7 : HistBank.Block 9 7 32768 := join b32768x6 b32832x6
noncomputable def b32896x6 : HistBank.Block 9 6 32896 := join b32896x5 b32928x5
noncomputable def b32960x6 : HistBank.Block 9 6 32960 := join b32960x5 b32992x5
noncomputable def b32896x7 : HistBank.Block 9 7 32896 := join b32896x6 b32960x6
noncomputable def b32768x8 : HistBank.Block 9 8 32768 := join b32768x7 b32896x7
noncomputable def b33024x6 : HistBank.Block 9 6 33024 := join b33024x5 b33056x5
noncomputable def b33088x6 : HistBank.Block 9 6 33088 := join b33088x5 b33120x5
noncomputable def b33024x7 : HistBank.Block 9 7 33024 := join b33024x6 b33088x6
noncomputable def b33152x6 : HistBank.Block 9 6 33152 := join b33152x5 b33184x5
noncomputable def b33216x6 : HistBank.Block 9 6 33216 := join b33216x5 b33248x5
noncomputable def b33152x7 : HistBank.Block 9 7 33152 := join b33152x6 b33216x6
noncomputable def b33024x8 : HistBank.Block 9 8 33024 := join b33024x7 b33152x7
noncomputable def b32768x9 : HistBank.Block 9 9 32768 := join b32768x8 b33024x8
noncomputable def b33280x6 : HistBank.Block 9 6 33280 := join b33280x5 b33312x5
noncomputable def b33344x6 : HistBank.Block 9 6 33344 := join b33344x5 b33376x5
noncomputable def b33280x7 : HistBank.Block 9 7 33280 := join b33280x6 b33344x6
noncomputable def b33408x6 : HistBank.Block 9 6 33408 := join b33408x5 b33440x5
noncomputable def b33472x6 : HistBank.Block 9 6 33472 := join b33472x5 b33504x5
noncomputable def b33408x7 : HistBank.Block 9 7 33408 := join b33408x6 b33472x6
noncomputable def b33280x8 : HistBank.Block 9 8 33280 := join b33280x7 b33408x7
noncomputable def b33536x6 : HistBank.Block 9 6 33536 := join b33536x5 b33568x5
noncomputable def b33600x6 : HistBank.Block 9 6 33600 := join b33600x5 b33632x5
noncomputable def b33536x7 : HistBank.Block 9 7 33536 := join b33536x6 b33600x6
noncomputable def b33664x6 : HistBank.Block 9 6 33664 := join b33664x5 b33696x5
noncomputable def b33728x6 : HistBank.Block 9 6 33728 := join b33728x5 b33760x5
noncomputable def b33664x7 : HistBank.Block 9 7 33664 := join b33664x6 b33728x6
noncomputable def b33536x8 : HistBank.Block 9 8 33536 := join b33536x7 b33664x7
noncomputable def b33280x9 : HistBank.Block 9 9 33280 := join b33280x8 b33536x8
noncomputable def b32768x10 : HistBank.Block 9 10 32768 := join b32768x9 b33280x9
noncomputable def b33792x6 : HistBank.Block 9 6 33792 := join b33792x5 b33824x5
noncomputable def b33856x6 : HistBank.Block 9 6 33856 := join b33856x5 b33888x5
noncomputable def b33792x7 : HistBank.Block 9 7 33792 := join b33792x6 b33856x6
noncomputable def b33920x6 : HistBank.Block 9 6 33920 := join b33920x5 b33952x5
noncomputable def b33984x6 : HistBank.Block 9 6 33984 := join b33984x5 b34016x5
noncomputable def b33920x7 : HistBank.Block 9 7 33920 := join b33920x6 b33984x6
noncomputable def b33792x8 : HistBank.Block 9 8 33792 := join b33792x7 b33920x7
noncomputable def b34048x6 : HistBank.Block 9 6 34048 := join b34048x5 b34080x5
noncomputable def b34112x6 : HistBank.Block 9 6 34112 := join b34112x5 b34144x5
noncomputable def b34048x7 : HistBank.Block 9 7 34048 := join b34048x6 b34112x6
noncomputable def b34208x5 : HistBank.Block 9 5 34208 := join b34208x4 b34224x4
noncomputable def b34176x6 : HistBank.Block 9 6 34176 := join b34176x5 b34208x5
noncomputable def b34240x5 : HistBank.Block 9 5 34240 := join b34240x4 b34256x4
noncomputable def b34272x5 : HistBank.Block 9 5 34272 := join b34272x4 b34288x4
noncomputable def b34240x6 : HistBank.Block 9 6 34240 := join b34240x5 b34272x5
noncomputable def b34176x7 : HistBank.Block 9 7 34176 := join b34176x6 b34240x6
noncomputable def b34048x8 : HistBank.Block 9 8 34048 := join b34048x7 b34176x7
noncomputable def b33792x9 : HistBank.Block 9 9 33792 := join b33792x8 b34048x8
noncomputable def b34304x5 : HistBank.Block 9 5 34304 := join b34304x4 b34320x4
noncomputable def b34336x5 : HistBank.Block 9 5 34336 := join b34336x4 b34352x4
noncomputable def b34304x6 : HistBank.Block 9 6 34304 := join b34304x5 b34336x5
noncomputable def b34368x5 : HistBank.Block 9 5 34368 := join b34368x4 b34384x4
noncomputable def b34400x5 : HistBank.Block 9 5 34400 := join b34400x4 b34416x4
noncomputable def b34368x6 : HistBank.Block 9 6 34368 := join b34368x5 b34400x5
noncomputable def b34304x7 : HistBank.Block 9 7 34304 := join b34304x6 b34368x6
noncomputable def b34432x5 : HistBank.Block 9 5 34432 := join b34432x4 b34448x4
noncomputable def b34464x5 : HistBank.Block 9 5 34464 := join b34464x4 b34480x4
noncomputable def b34432x6 : HistBank.Block 9 6 34432 := join b34432x5 b34464x5
noncomputable def b34496x5 : HistBank.Block 9 5 34496 := join b34496x4 b34512x4
noncomputable def b34528x5 : HistBank.Block 9 5 34528 := join b34528x4 b34544x4
noncomputable def b34496x6 : HistBank.Block 9 6 34496 := join b34496x5 b34528x5
noncomputable def b34432x7 : HistBank.Block 9 7 34432 := join b34432x6 b34496x6
noncomputable def b34304x8 : HistBank.Block 9 8 34304 := join b34304x7 b34432x7
noncomputable def b34560x5 : HistBank.Block 9 5 34560 := join b34560x4 b34576x4
noncomputable def b34592x5 : HistBank.Block 9 5 34592 := join b34592x4 b34608x4
noncomputable def b34560x6 : HistBank.Block 9 6 34560 := join b34560x5 b34592x5
noncomputable def b34624x5 : HistBank.Block 9 5 34624 := join b34624x4 b34640x4
noncomputable def b34656x5 : HistBank.Block 9 5 34656 := join b34656x4 b34672x4
noncomputable def b34624x6 : HistBank.Block 9 6 34624 := join b34624x5 b34656x5
noncomputable def b34560x7 : HistBank.Block 9 7 34560 := join b34560x6 b34624x6
noncomputable def b34688x5 : HistBank.Block 9 5 34688 := join b34688x4 b34704x4
noncomputable def b34740x2 : HistBank.Block 9 2 34740 := empty (by decide : Good 9) (by decide)
noncomputable def b34736x3 : HistBank.Block 9 3 34736 := join b34736x2 b34740x2
noncomputable def b34744x3 : HistBank.Block 9 3 34744 := empty (by decide : Good 9) (by decide)
noncomputable def b34736x4 : HistBank.Block 9 4 34736 := join b34736x3 b34744x3
noncomputable def b34720x5 : HistBank.Block 9 5 34720 := join b34720x4 b34736x4
noncomputable def b34688x6 : HistBank.Block 9 6 34688 := join b34688x5 b34720x5
noncomputable def b34752x6 : HistBank.Block 9 6 34752 := empty (by decide : Good 9) (by decide)
noncomputable def b34688x7 : HistBank.Block 9 7 34688 := join b34688x6 b34752x6
noncomputable def b34560x8 : HistBank.Block 9 8 34560 := join b34560x7 b34688x7
noncomputable def b34304x9 : HistBank.Block 9 9 34304 := join b34304x8 b34560x8
noncomputable def b33792x10 : HistBank.Block 9 10 33792 := join b33792x9 b34304x9
noncomputable def b32768x11 : HistBank.Block 9 11 32768 := join b32768x10 b33792x10
noncomputable def b34816x11 : HistBank.Block 9 11 34816 := empty (by decide : Good 9) (by decide)
noncomputable def b32768x12 : HistBank.Block 9 12 32768 := join b32768x11 b34816x11
noncomputable def b36864x12 : HistBank.Block 9 12 36864 := empty (by decide : Good 9) (by decide)
noncomputable def b32768x13 : HistBank.Block 9 13 32768 := join b32768x12 b36864x12
noncomputable def b40960x13 : HistBank.Block 9 13 40960 := empty (by decide : Good 9) (by decide)
noncomputable def b32768x14 : HistBank.Block 9 14 32768 := join b32768x13 b40960x13
noncomputable def b49152x14 : HistBank.Block 9 14 49152 := empty (by decide : Good 9) (by decide)
noncomputable def b32768x15 : HistBank.Block 9 15 32768 := join b32768x14 b49152x14
noncomputable def b0x16 : HistBank.Block 9 16 0 := join b0x15 b32768x15

noncomputable abbrev root := b0x16
end PrimePowerAP.Q9Hist

namespace PrimePowerAP.Q9Base

open PackedPower ScalarLayers ClassProduct

noncomputable def base : Input 9 := of_block (by decide) Q9Hist.root (by decide)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc0 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b0x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc0 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b0x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p0v8 : SeedCache.Page 9 8 0 :=
  SeedCache.leaf (by decide) Q9Hist.b0x8 sc0 rc0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc256 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b256x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc256 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b256x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p256v8 : SeedCache.Page 9 8 256 :=
  SeedCache.leaf (by decide) Q9Hist.b256x8 sc256 rc256
private noncomputable def p0v9 : SeedCache.Page 9 9 0 := SeedCache.join p0v8 p256v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc512 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b512x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc512 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b512x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p512v8 : SeedCache.Page 9 8 512 :=
  SeedCache.leaf (by decide) Q9Hist.b512x8 sc512 rc512
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc768 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b768x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc768 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b768x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p768v8 : SeedCache.Page 9 8 768 :=
  SeedCache.leaf (by decide) Q9Hist.b768x8 sc768 rc768
private noncomputable def p512v9 : SeedCache.Page 9 9 512 := SeedCache.join p512v8 p768v8
private noncomputable def p0v10 : SeedCache.Page 9 10 0 := SeedCache.join p0v9 p512v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1024 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b1024x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1024 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b1024x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1024v8 : SeedCache.Page 9 8 1024 :=
  SeedCache.leaf (by decide) Q9Hist.b1024x8 sc1024 rc1024
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1280 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b1280x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1280 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b1280x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1280v8 : SeedCache.Page 9 8 1280 :=
  SeedCache.leaf (by decide) Q9Hist.b1280x8 sc1280 rc1280
private noncomputable def p1024v9 : SeedCache.Page 9 9 1024 := SeedCache.join p1024v8 p1280v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1536 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b1536x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1536 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b1536x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1536v8 : SeedCache.Page 9 8 1536 :=
  SeedCache.leaf (by decide) Q9Hist.b1536x8 sc1536 rc1536
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1792 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b1792x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1792 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b1792x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1792v8 : SeedCache.Page 9 8 1792 :=
  SeedCache.leaf (by decide) Q9Hist.b1792x8 sc1792 rc1792
private noncomputable def p1536v9 : SeedCache.Page 9 9 1536 := SeedCache.join p1536v8 p1792v8
private noncomputable def p1024v10 : SeedCache.Page 9 10 1024 := SeedCache.join p1024v9 p1536v9
private noncomputable def p0v11 : SeedCache.Page 9 11 0 := SeedCache.join p0v10 p1024v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2048 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b2048x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2048 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b2048x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2048v8 : SeedCache.Page 9 8 2048 :=
  SeedCache.leaf (by decide) Q9Hist.b2048x8 sc2048 rc2048
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2304 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b2304x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2304 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b2304x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2304v8 : SeedCache.Page 9 8 2304 :=
  SeedCache.leaf (by decide) Q9Hist.b2304x8 sc2304 rc2304
private noncomputable def p2048v9 : SeedCache.Page 9 9 2048 := SeedCache.join p2048v8 p2304v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2560 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b2560x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2560 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b2560x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2560v8 : SeedCache.Page 9 8 2560 :=
  SeedCache.leaf (by decide) Q9Hist.b2560x8 sc2560 rc2560
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2816 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b2816x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2816 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b2816x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2816v8 : SeedCache.Page 9 8 2816 :=
  SeedCache.leaf (by decide) Q9Hist.b2816x8 sc2816 rc2816
private noncomputable def p2560v9 : SeedCache.Page 9 9 2560 := SeedCache.join p2560v8 p2816v8
private noncomputable def p2048v10 : SeedCache.Page 9 10 2048 := SeedCache.join p2048v9 p2560v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3072 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b3072x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3072 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b3072x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3072v8 : SeedCache.Page 9 8 3072 :=
  SeedCache.leaf (by decide) Q9Hist.b3072x8 sc3072 rc3072
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3328 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b3328x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3328 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b3328x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3328v8 : SeedCache.Page 9 8 3328 :=
  SeedCache.leaf (by decide) Q9Hist.b3328x8 sc3328 rc3328
private noncomputable def p3072v9 : SeedCache.Page 9 9 3072 := SeedCache.join p3072v8 p3328v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3584 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b3584x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3584 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b3584x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3584v8 : SeedCache.Page 9 8 3584 :=
  SeedCache.leaf (by decide) Q9Hist.b3584x8 sc3584 rc3584
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3840 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b3840x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3840 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b3840x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3840v8 : SeedCache.Page 9 8 3840 :=
  SeedCache.leaf (by decide) Q9Hist.b3840x8 sc3840 rc3840
private noncomputable def p3584v9 : SeedCache.Page 9 9 3584 := SeedCache.join p3584v8 p3840v8
private noncomputable def p3072v10 : SeedCache.Page 9 10 3072 := SeedCache.join p3072v9 p3584v9
private noncomputable def p2048v11 : SeedCache.Page 9 11 2048 := SeedCache.join p2048v10 p3072v10
private noncomputable def p0v12 : SeedCache.Page 9 12 0 := SeedCache.join p0v11 p2048v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4096 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b4096x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4096 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b4096x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4096v8 : SeedCache.Page 9 8 4096 :=
  SeedCache.leaf (by decide) Q9Hist.b4096x8 sc4096 rc4096
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4352 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b4352x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4352 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b4352x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4352v8 : SeedCache.Page 9 8 4352 :=
  SeedCache.leaf (by decide) Q9Hist.b4352x8 sc4352 rc4352
private noncomputable def p4096v9 : SeedCache.Page 9 9 4096 := SeedCache.join p4096v8 p4352v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4608 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b4608x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4608 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b4608x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4608v8 : SeedCache.Page 9 8 4608 :=
  SeedCache.leaf (by decide) Q9Hist.b4608x8 sc4608 rc4608
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4864 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b4864x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4864 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b4864x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4864v8 : SeedCache.Page 9 8 4864 :=
  SeedCache.leaf (by decide) Q9Hist.b4864x8 sc4864 rc4864
private noncomputable def p4608v9 : SeedCache.Page 9 9 4608 := SeedCache.join p4608v8 p4864v8
private noncomputable def p4096v10 : SeedCache.Page 9 10 4096 := SeedCache.join p4096v9 p4608v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5120 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b5120x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5120 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b5120x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5120v8 : SeedCache.Page 9 8 5120 :=
  SeedCache.leaf (by decide) Q9Hist.b5120x8 sc5120 rc5120
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5376 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b5376x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5376 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b5376x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5376v8 : SeedCache.Page 9 8 5376 :=
  SeedCache.leaf (by decide) Q9Hist.b5376x8 sc5376 rc5376
private noncomputable def p5120v9 : SeedCache.Page 9 9 5120 := SeedCache.join p5120v8 p5376v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5632 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b5632x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5632 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b5632x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5632v8 : SeedCache.Page 9 8 5632 :=
  SeedCache.leaf (by decide) Q9Hist.b5632x8 sc5632 rc5632
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5888 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b5888x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5888 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b5888x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5888v8 : SeedCache.Page 9 8 5888 :=
  SeedCache.leaf (by decide) Q9Hist.b5888x8 sc5888 rc5888
private noncomputable def p5632v9 : SeedCache.Page 9 9 5632 := SeedCache.join p5632v8 p5888v8
private noncomputable def p5120v10 : SeedCache.Page 9 10 5120 := SeedCache.join p5120v9 p5632v9
private noncomputable def p4096v11 : SeedCache.Page 9 11 4096 := SeedCache.join p4096v10 p5120v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6144 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b6144x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6144 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b6144x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6144v8 : SeedCache.Page 9 8 6144 :=
  SeedCache.leaf (by decide) Q9Hist.b6144x8 sc6144 rc6144
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6400 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b6400x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6400 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b6400x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6400v8 : SeedCache.Page 9 8 6400 :=
  SeedCache.leaf (by decide) Q9Hist.b6400x8 sc6400 rc6400
private noncomputable def p6144v9 : SeedCache.Page 9 9 6144 := SeedCache.join p6144v8 p6400v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6656 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b6656x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6656 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b6656x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6656v8 : SeedCache.Page 9 8 6656 :=
  SeedCache.leaf (by decide) Q9Hist.b6656x8 sc6656 rc6656
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6912 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b6912x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6912 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b6912x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6912v8 : SeedCache.Page 9 8 6912 :=
  SeedCache.leaf (by decide) Q9Hist.b6912x8 sc6912 rc6912
private noncomputable def p6656v9 : SeedCache.Page 9 9 6656 := SeedCache.join p6656v8 p6912v8
private noncomputable def p6144v10 : SeedCache.Page 9 10 6144 := SeedCache.join p6144v9 p6656v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7168 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b7168x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7168 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b7168x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7168v8 : SeedCache.Page 9 8 7168 :=
  SeedCache.leaf (by decide) Q9Hist.b7168x8 sc7168 rc7168
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7424 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b7424x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7424 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b7424x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7424v8 : SeedCache.Page 9 8 7424 :=
  SeedCache.leaf (by decide) Q9Hist.b7424x8 sc7424 rc7424
private noncomputable def p7168v9 : SeedCache.Page 9 9 7168 := SeedCache.join p7168v8 p7424v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7680 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b7680x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7680 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b7680x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7680v8 : SeedCache.Page 9 8 7680 :=
  SeedCache.leaf (by decide) Q9Hist.b7680x8 sc7680 rc7680
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7936 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b7936x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7936 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b7936x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7936v8 : SeedCache.Page 9 8 7936 :=
  SeedCache.leaf (by decide) Q9Hist.b7936x8 sc7936 rc7936
private noncomputable def p7680v9 : SeedCache.Page 9 9 7680 := SeedCache.join p7680v8 p7936v8
private noncomputable def p7168v10 : SeedCache.Page 9 10 7168 := SeedCache.join p7168v9 p7680v9
private noncomputable def p6144v11 : SeedCache.Page 9 11 6144 := SeedCache.join p6144v10 p7168v10
private noncomputable def p4096v12 : SeedCache.Page 9 12 4096 := SeedCache.join p4096v11 p6144v11
private noncomputable def p0v13 : SeedCache.Page 9 13 0 := SeedCache.join p0v12 p4096v12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8192 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b8192x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8192 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b8192x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8192v8 : SeedCache.Page 9 8 8192 :=
  SeedCache.leaf (by decide) Q9Hist.b8192x8 sc8192 rc8192
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8448 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b8448x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8448 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b8448x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8448v8 : SeedCache.Page 9 8 8448 :=
  SeedCache.leaf (by decide) Q9Hist.b8448x8 sc8448 rc8448
private noncomputable def p8192v9 : SeedCache.Page 9 9 8192 := SeedCache.join p8192v8 p8448v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8704 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b8704x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8704 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b8704x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8704v8 : SeedCache.Page 9 8 8704 :=
  SeedCache.leaf (by decide) Q9Hist.b8704x8 sc8704 rc8704
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8960 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b8960x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8960 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b8960x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8960v8 : SeedCache.Page 9 8 8960 :=
  SeedCache.leaf (by decide) Q9Hist.b8960x8 sc8960 rc8960
private noncomputable def p8704v9 : SeedCache.Page 9 9 8704 := SeedCache.join p8704v8 p8960v8
private noncomputable def p8192v10 : SeedCache.Page 9 10 8192 := SeedCache.join p8192v9 p8704v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9216 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b9216x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9216 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b9216x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9216v8 : SeedCache.Page 9 8 9216 :=
  SeedCache.leaf (by decide) Q9Hist.b9216x8 sc9216 rc9216
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9472 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b9472x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9472 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b9472x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9472v8 : SeedCache.Page 9 8 9472 :=
  SeedCache.leaf (by decide) Q9Hist.b9472x8 sc9472 rc9472
private noncomputable def p9216v9 : SeedCache.Page 9 9 9216 := SeedCache.join p9216v8 p9472v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9728 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b9728x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9728 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b9728x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9728v8 : SeedCache.Page 9 8 9728 :=
  SeedCache.leaf (by decide) Q9Hist.b9728x8 sc9728 rc9728
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc9984 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b9984x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc9984 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b9984x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p9984v8 : SeedCache.Page 9 8 9984 :=
  SeedCache.leaf (by decide) Q9Hist.b9984x8 sc9984 rc9984
private noncomputable def p9728v9 : SeedCache.Page 9 9 9728 := SeedCache.join p9728v8 p9984v8
private noncomputable def p9216v10 : SeedCache.Page 9 10 9216 := SeedCache.join p9216v9 p9728v9
private noncomputable def p8192v11 : SeedCache.Page 9 11 8192 := SeedCache.join p8192v10 p9216v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10240 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b10240x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10240 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b10240x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10240v8 : SeedCache.Page 9 8 10240 :=
  SeedCache.leaf (by decide) Q9Hist.b10240x8 sc10240 rc10240
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10496 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b10496x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10496 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b10496x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10496v8 : SeedCache.Page 9 8 10496 :=
  SeedCache.leaf (by decide) Q9Hist.b10496x8 sc10496 rc10496
private noncomputable def p10240v9 : SeedCache.Page 9 9 10240 := SeedCache.join p10240v8 p10496v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc10752 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b10752x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc10752 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b10752x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p10752v8 : SeedCache.Page 9 8 10752 :=
  SeedCache.leaf (by decide) Q9Hist.b10752x8 sc10752 rc10752
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11008 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b11008x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11008 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b11008x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11008v8 : SeedCache.Page 9 8 11008 :=
  SeedCache.leaf (by decide) Q9Hist.b11008x8 sc11008 rc11008
private noncomputable def p10752v9 : SeedCache.Page 9 9 10752 := SeedCache.join p10752v8 p11008v8
private noncomputable def p10240v10 : SeedCache.Page 9 10 10240 := SeedCache.join p10240v9 p10752v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11264 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b11264x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11264 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b11264x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11264v8 : SeedCache.Page 9 8 11264 :=
  SeedCache.leaf (by decide) Q9Hist.b11264x8 sc11264 rc11264
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11520 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b11520x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11520 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b11520x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11520v8 : SeedCache.Page 9 8 11520 :=
  SeedCache.leaf (by decide) Q9Hist.b11520x8 sc11520 rc11520
private noncomputable def p11264v9 : SeedCache.Page 9 9 11264 := SeedCache.join p11264v8 p11520v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc11776 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b11776x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc11776 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b11776x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p11776v8 : SeedCache.Page 9 8 11776 :=
  SeedCache.leaf (by decide) Q9Hist.b11776x8 sc11776 rc11776
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12032 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b12032x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12032 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b12032x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12032v8 : SeedCache.Page 9 8 12032 :=
  SeedCache.leaf (by decide) Q9Hist.b12032x8 sc12032 rc12032
private noncomputable def p11776v9 : SeedCache.Page 9 9 11776 := SeedCache.join p11776v8 p12032v8
private noncomputable def p11264v10 : SeedCache.Page 9 10 11264 := SeedCache.join p11264v9 p11776v9
private noncomputable def p10240v11 : SeedCache.Page 9 11 10240 := SeedCache.join p10240v10 p11264v10
private noncomputable def p8192v12 : SeedCache.Page 9 12 8192 := SeedCache.join p8192v11 p10240v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12288 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b12288x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12288 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b12288x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12288v8 : SeedCache.Page 9 8 12288 :=
  SeedCache.leaf (by decide) Q9Hist.b12288x8 sc12288 rc12288
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12544 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b12544x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12544 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b12544x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12544v8 : SeedCache.Page 9 8 12544 :=
  SeedCache.leaf (by decide) Q9Hist.b12544x8 sc12544 rc12544
private noncomputable def p12288v9 : SeedCache.Page 9 9 12288 := SeedCache.join p12288v8 p12544v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc12800 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b12800x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc12800 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b12800x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p12800v8 : SeedCache.Page 9 8 12800 :=
  SeedCache.leaf (by decide) Q9Hist.b12800x8 sc12800 rc12800
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13056 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b13056x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13056 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b13056x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13056v8 : SeedCache.Page 9 8 13056 :=
  SeedCache.leaf (by decide) Q9Hist.b13056x8 sc13056 rc13056
private noncomputable def p12800v9 : SeedCache.Page 9 9 12800 := SeedCache.join p12800v8 p13056v8
private noncomputable def p12288v10 : SeedCache.Page 9 10 12288 := SeedCache.join p12288v9 p12800v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13312 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b13312x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13312 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b13312x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13312v8 : SeedCache.Page 9 8 13312 :=
  SeedCache.leaf (by decide) Q9Hist.b13312x8 sc13312 rc13312
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13568 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b13568x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13568 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b13568x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13568v8 : SeedCache.Page 9 8 13568 :=
  SeedCache.leaf (by decide) Q9Hist.b13568x8 sc13568 rc13568
private noncomputable def p13312v9 : SeedCache.Page 9 9 13312 := SeedCache.join p13312v8 p13568v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc13824 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b13824x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc13824 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b13824x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p13824v8 : SeedCache.Page 9 8 13824 :=
  SeedCache.leaf (by decide) Q9Hist.b13824x8 sc13824 rc13824
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14080 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b14080x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14080 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b14080x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14080v8 : SeedCache.Page 9 8 14080 :=
  SeedCache.leaf (by decide) Q9Hist.b14080x8 sc14080 rc14080
private noncomputable def p13824v9 : SeedCache.Page 9 9 13824 := SeedCache.join p13824v8 p14080v8
private noncomputable def p13312v10 : SeedCache.Page 9 10 13312 := SeedCache.join p13312v9 p13824v9
private noncomputable def p12288v11 : SeedCache.Page 9 11 12288 := SeedCache.join p12288v10 p13312v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14336 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b14336x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14336 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b14336x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14336v8 : SeedCache.Page 9 8 14336 :=
  SeedCache.leaf (by decide) Q9Hist.b14336x8 sc14336 rc14336
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14592 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b14592x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14592 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b14592x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14592v8 : SeedCache.Page 9 8 14592 :=
  SeedCache.leaf (by decide) Q9Hist.b14592x8 sc14592 rc14592
private noncomputable def p14336v9 : SeedCache.Page 9 9 14336 := SeedCache.join p14336v8 p14592v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc14848 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b14848x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc14848 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b14848x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p14848v8 : SeedCache.Page 9 8 14848 :=
  SeedCache.leaf (by decide) Q9Hist.b14848x8 sc14848 rc14848
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15104 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b15104x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15104 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b15104x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15104v8 : SeedCache.Page 9 8 15104 :=
  SeedCache.leaf (by decide) Q9Hist.b15104x8 sc15104 rc15104
private noncomputable def p14848v9 : SeedCache.Page 9 9 14848 := SeedCache.join p14848v8 p15104v8
private noncomputable def p14336v10 : SeedCache.Page 9 10 14336 := SeedCache.join p14336v9 p14848v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15360 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b15360x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15360 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b15360x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15360v8 : SeedCache.Page 9 8 15360 :=
  SeedCache.leaf (by decide) Q9Hist.b15360x8 sc15360 rc15360
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15616 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b15616x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15616 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b15616x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15616v8 : SeedCache.Page 9 8 15616 :=
  SeedCache.leaf (by decide) Q9Hist.b15616x8 sc15616 rc15616
private noncomputable def p15360v9 : SeedCache.Page 9 9 15360 := SeedCache.join p15360v8 p15616v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc15872 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b15872x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc15872 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b15872x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p15872v8 : SeedCache.Page 9 8 15872 :=
  SeedCache.leaf (by decide) Q9Hist.b15872x8 sc15872 rc15872
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16128 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b16128x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16128 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b16128x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16128v8 : SeedCache.Page 9 8 16128 :=
  SeedCache.leaf (by decide) Q9Hist.b16128x8 sc16128 rc16128
private noncomputable def p15872v9 : SeedCache.Page 9 9 15872 := SeedCache.join p15872v8 p16128v8
private noncomputable def p15360v10 : SeedCache.Page 9 10 15360 := SeedCache.join p15360v9 p15872v9
private noncomputable def p14336v11 : SeedCache.Page 9 11 14336 := SeedCache.join p14336v10 p15360v10
private noncomputable def p12288v12 : SeedCache.Page 9 12 12288 := SeedCache.join p12288v11 p14336v11
private noncomputable def p8192v13 : SeedCache.Page 9 13 8192 := SeedCache.join p8192v12 p12288v12
private noncomputable def p0v14 : SeedCache.Page 9 14 0 := SeedCache.join p0v13 p8192v13
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16384 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b16384x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16384 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b16384x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16384v8 : SeedCache.Page 9 8 16384 :=
  SeedCache.leaf (by decide) Q9Hist.b16384x8 sc16384 rc16384
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16640 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b16640x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16640 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b16640x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16640v8 : SeedCache.Page 9 8 16640 :=
  SeedCache.leaf (by decide) Q9Hist.b16640x8 sc16640 rc16640
private noncomputable def p16384v9 : SeedCache.Page 9 9 16384 := SeedCache.join p16384v8 p16640v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc16896 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b16896x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc16896 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b16896x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p16896v8 : SeedCache.Page 9 8 16896 :=
  SeedCache.leaf (by decide) Q9Hist.b16896x8 sc16896 rc16896
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc17152 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b17152x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc17152 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b17152x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p17152v8 : SeedCache.Page 9 8 17152 :=
  SeedCache.leaf (by decide) Q9Hist.b17152x8 sc17152 rc17152
private noncomputable def p16896v9 : SeedCache.Page 9 9 16896 := SeedCache.join p16896v8 p17152v8
private noncomputable def p16384v10 : SeedCache.Page 9 10 16384 := SeedCache.join p16384v9 p16896v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc17408 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b17408x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc17408 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b17408x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p17408v8 : SeedCache.Page 9 8 17408 :=
  SeedCache.leaf (by decide) Q9Hist.b17408x8 sc17408 rc17408
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc17664 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b17664x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc17664 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b17664x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p17664v8 : SeedCache.Page 9 8 17664 :=
  SeedCache.leaf (by decide) Q9Hist.b17664x8 sc17664 rc17664
private noncomputable def p17408v9 : SeedCache.Page 9 9 17408 := SeedCache.join p17408v8 p17664v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc17920 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b17920x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc17920 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b17920x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p17920v8 : SeedCache.Page 9 8 17920 :=
  SeedCache.leaf (by decide) Q9Hist.b17920x8 sc17920 rc17920
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc18176 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b18176x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc18176 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b18176x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p18176v8 : SeedCache.Page 9 8 18176 :=
  SeedCache.leaf (by decide) Q9Hist.b18176x8 sc18176 rc18176
private noncomputable def p17920v9 : SeedCache.Page 9 9 17920 := SeedCache.join p17920v8 p18176v8
private noncomputable def p17408v10 : SeedCache.Page 9 10 17408 := SeedCache.join p17408v9 p17920v9
private noncomputable def p16384v11 : SeedCache.Page 9 11 16384 := SeedCache.join p16384v10 p17408v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc18432 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b18432x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc18432 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b18432x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p18432v8 : SeedCache.Page 9 8 18432 :=
  SeedCache.leaf (by decide) Q9Hist.b18432x8 sc18432 rc18432
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc18688 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b18688x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc18688 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b18688x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p18688v8 : SeedCache.Page 9 8 18688 :=
  SeedCache.leaf (by decide) Q9Hist.b18688x8 sc18688 rc18688
private noncomputable def p18432v9 : SeedCache.Page 9 9 18432 := SeedCache.join p18432v8 p18688v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc18944 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b18944x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc18944 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b18944x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p18944v8 : SeedCache.Page 9 8 18944 :=
  SeedCache.leaf (by decide) Q9Hist.b18944x8 sc18944 rc18944
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc19200 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b19200x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc19200 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b19200x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p19200v8 : SeedCache.Page 9 8 19200 :=
  SeedCache.leaf (by decide) Q9Hist.b19200x8 sc19200 rc19200
private noncomputable def p18944v9 : SeedCache.Page 9 9 18944 := SeedCache.join p18944v8 p19200v8
private noncomputable def p18432v10 : SeedCache.Page 9 10 18432 := SeedCache.join p18432v9 p18944v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc19456 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b19456x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc19456 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b19456x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p19456v8 : SeedCache.Page 9 8 19456 :=
  SeedCache.leaf (by decide) Q9Hist.b19456x8 sc19456 rc19456
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc19712 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b19712x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc19712 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b19712x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p19712v8 : SeedCache.Page 9 8 19712 :=
  SeedCache.leaf (by decide) Q9Hist.b19712x8 sc19712 rc19712
private noncomputable def p19456v9 : SeedCache.Page 9 9 19456 := SeedCache.join p19456v8 p19712v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc19968 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b19968x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc19968 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b19968x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p19968v8 : SeedCache.Page 9 8 19968 :=
  SeedCache.leaf (by decide) Q9Hist.b19968x8 sc19968 rc19968
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc20224 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b20224x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc20224 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b20224x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p20224v8 : SeedCache.Page 9 8 20224 :=
  SeedCache.leaf (by decide) Q9Hist.b20224x8 sc20224 rc20224
private noncomputable def p19968v9 : SeedCache.Page 9 9 19968 := SeedCache.join p19968v8 p20224v8
private noncomputable def p19456v10 : SeedCache.Page 9 10 19456 := SeedCache.join p19456v9 p19968v9
private noncomputable def p18432v11 : SeedCache.Page 9 11 18432 := SeedCache.join p18432v10 p19456v10
private noncomputable def p16384v12 : SeedCache.Page 9 12 16384 := SeedCache.join p16384v11 p18432v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc20480 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b20480x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc20480 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b20480x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p20480v8 : SeedCache.Page 9 8 20480 :=
  SeedCache.leaf (by decide) Q9Hist.b20480x8 sc20480 rc20480
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc20736 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b20736x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc20736 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b20736x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p20736v8 : SeedCache.Page 9 8 20736 :=
  SeedCache.leaf (by decide) Q9Hist.b20736x8 sc20736 rc20736
private noncomputable def p20480v9 : SeedCache.Page 9 9 20480 := SeedCache.join p20480v8 p20736v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc20992 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b20992x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc20992 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b20992x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p20992v8 : SeedCache.Page 9 8 20992 :=
  SeedCache.leaf (by decide) Q9Hist.b20992x8 sc20992 rc20992
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc21248 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b21248x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc21248 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b21248x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p21248v8 : SeedCache.Page 9 8 21248 :=
  SeedCache.leaf (by decide) Q9Hist.b21248x8 sc21248 rc21248
private noncomputable def p20992v9 : SeedCache.Page 9 9 20992 := SeedCache.join p20992v8 p21248v8
private noncomputable def p20480v10 : SeedCache.Page 9 10 20480 := SeedCache.join p20480v9 p20992v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc21504 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b21504x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc21504 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b21504x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p21504v8 : SeedCache.Page 9 8 21504 :=
  SeedCache.leaf (by decide) Q9Hist.b21504x8 sc21504 rc21504
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc21760 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b21760x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc21760 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b21760x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p21760v8 : SeedCache.Page 9 8 21760 :=
  SeedCache.leaf (by decide) Q9Hist.b21760x8 sc21760 rc21760
private noncomputable def p21504v9 : SeedCache.Page 9 9 21504 := SeedCache.join p21504v8 p21760v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc22016 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b22016x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc22016 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b22016x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p22016v8 : SeedCache.Page 9 8 22016 :=
  SeedCache.leaf (by decide) Q9Hist.b22016x8 sc22016 rc22016
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc22272 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b22272x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc22272 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b22272x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p22272v8 : SeedCache.Page 9 8 22272 :=
  SeedCache.leaf (by decide) Q9Hist.b22272x8 sc22272 rc22272
private noncomputable def p22016v9 : SeedCache.Page 9 9 22016 := SeedCache.join p22016v8 p22272v8
private noncomputable def p21504v10 : SeedCache.Page 9 10 21504 := SeedCache.join p21504v9 p22016v9
private noncomputable def p20480v11 : SeedCache.Page 9 11 20480 := SeedCache.join p20480v10 p21504v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc22528 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b22528x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc22528 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b22528x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p22528v8 : SeedCache.Page 9 8 22528 :=
  SeedCache.leaf (by decide) Q9Hist.b22528x8 sc22528 rc22528
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc22784 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b22784x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc22784 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b22784x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p22784v8 : SeedCache.Page 9 8 22784 :=
  SeedCache.leaf (by decide) Q9Hist.b22784x8 sc22784 rc22784
private noncomputable def p22528v9 : SeedCache.Page 9 9 22528 := SeedCache.join p22528v8 p22784v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc23040 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b23040x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc23040 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b23040x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p23040v8 : SeedCache.Page 9 8 23040 :=
  SeedCache.leaf (by decide) Q9Hist.b23040x8 sc23040 rc23040
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc23296 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b23296x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc23296 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b23296x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p23296v8 : SeedCache.Page 9 8 23296 :=
  SeedCache.leaf (by decide) Q9Hist.b23296x8 sc23296 rc23296
private noncomputable def p23040v9 : SeedCache.Page 9 9 23040 := SeedCache.join p23040v8 p23296v8
private noncomputable def p22528v10 : SeedCache.Page 9 10 22528 := SeedCache.join p22528v9 p23040v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc23552 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b23552x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc23552 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b23552x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p23552v8 : SeedCache.Page 9 8 23552 :=
  SeedCache.leaf (by decide) Q9Hist.b23552x8 sc23552 rc23552
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc23808 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b23808x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc23808 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b23808x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p23808v8 : SeedCache.Page 9 8 23808 :=
  SeedCache.leaf (by decide) Q9Hist.b23808x8 sc23808 rc23808
private noncomputable def p23552v9 : SeedCache.Page 9 9 23552 := SeedCache.join p23552v8 p23808v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc24064 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b24064x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc24064 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b24064x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p24064v8 : SeedCache.Page 9 8 24064 :=
  SeedCache.leaf (by decide) Q9Hist.b24064x8 sc24064 rc24064
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc24320 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b24320x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc24320 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b24320x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p24320v8 : SeedCache.Page 9 8 24320 :=
  SeedCache.leaf (by decide) Q9Hist.b24320x8 sc24320 rc24320
private noncomputable def p24064v9 : SeedCache.Page 9 9 24064 := SeedCache.join p24064v8 p24320v8
private noncomputable def p23552v10 : SeedCache.Page 9 10 23552 := SeedCache.join p23552v9 p24064v9
private noncomputable def p22528v11 : SeedCache.Page 9 11 22528 := SeedCache.join p22528v10 p23552v10
private noncomputable def p20480v12 : SeedCache.Page 9 12 20480 := SeedCache.join p20480v11 p22528v11
private noncomputable def p16384v13 : SeedCache.Page 9 13 16384 := SeedCache.join p16384v12 p20480v12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc24576 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b24576x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc24576 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b24576x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p24576v8 : SeedCache.Page 9 8 24576 :=
  SeedCache.leaf (by decide) Q9Hist.b24576x8 sc24576 rc24576
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc24832 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b24832x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc24832 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b24832x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p24832v8 : SeedCache.Page 9 8 24832 :=
  SeedCache.leaf (by decide) Q9Hist.b24832x8 sc24832 rc24832
private noncomputable def p24576v9 : SeedCache.Page 9 9 24576 := SeedCache.join p24576v8 p24832v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc25088 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b25088x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc25088 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b25088x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p25088v8 : SeedCache.Page 9 8 25088 :=
  SeedCache.leaf (by decide) Q9Hist.b25088x8 sc25088 rc25088
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc25344 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b25344x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc25344 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b25344x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p25344v8 : SeedCache.Page 9 8 25344 :=
  SeedCache.leaf (by decide) Q9Hist.b25344x8 sc25344 rc25344
private noncomputable def p25088v9 : SeedCache.Page 9 9 25088 := SeedCache.join p25088v8 p25344v8
private noncomputable def p24576v10 : SeedCache.Page 9 10 24576 := SeedCache.join p24576v9 p25088v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc25600 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b25600x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc25600 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b25600x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p25600v8 : SeedCache.Page 9 8 25600 :=
  SeedCache.leaf (by decide) Q9Hist.b25600x8 sc25600 rc25600
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc25856 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b25856x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc25856 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b25856x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p25856v8 : SeedCache.Page 9 8 25856 :=
  SeedCache.leaf (by decide) Q9Hist.b25856x8 sc25856 rc25856
private noncomputable def p25600v9 : SeedCache.Page 9 9 25600 := SeedCache.join p25600v8 p25856v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc26112 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b26112x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc26112 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b26112x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p26112v8 : SeedCache.Page 9 8 26112 :=
  SeedCache.leaf (by decide) Q9Hist.b26112x8 sc26112 rc26112
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc26368 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b26368x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc26368 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b26368x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p26368v8 : SeedCache.Page 9 8 26368 :=
  SeedCache.leaf (by decide) Q9Hist.b26368x8 sc26368 rc26368
private noncomputable def p26112v9 : SeedCache.Page 9 9 26112 := SeedCache.join p26112v8 p26368v8
private noncomputable def p25600v10 : SeedCache.Page 9 10 25600 := SeedCache.join p25600v9 p26112v9
private noncomputable def p24576v11 : SeedCache.Page 9 11 24576 := SeedCache.join p24576v10 p25600v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc26624 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b26624x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc26624 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b26624x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p26624v8 : SeedCache.Page 9 8 26624 :=
  SeedCache.leaf (by decide) Q9Hist.b26624x8 sc26624 rc26624
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc26880 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b26880x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc26880 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b26880x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p26880v8 : SeedCache.Page 9 8 26880 :=
  SeedCache.leaf (by decide) Q9Hist.b26880x8 sc26880 rc26880
private noncomputable def p26624v9 : SeedCache.Page 9 9 26624 := SeedCache.join p26624v8 p26880v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc27136 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b27136x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc27136 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b27136x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p27136v8 : SeedCache.Page 9 8 27136 :=
  SeedCache.leaf (by decide) Q9Hist.b27136x8 sc27136 rc27136
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc27392 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b27392x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc27392 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b27392x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p27392v8 : SeedCache.Page 9 8 27392 :=
  SeedCache.leaf (by decide) Q9Hist.b27392x8 sc27392 rc27392
private noncomputable def p27136v9 : SeedCache.Page 9 9 27136 := SeedCache.join p27136v8 p27392v8
private noncomputable def p26624v10 : SeedCache.Page 9 10 26624 := SeedCache.join p26624v9 p27136v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc27648 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b27648x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc27648 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b27648x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p27648v8 : SeedCache.Page 9 8 27648 :=
  SeedCache.leaf (by decide) Q9Hist.b27648x8 sc27648 rc27648
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc27904 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b27904x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc27904 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b27904x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p27904v8 : SeedCache.Page 9 8 27904 :=
  SeedCache.leaf (by decide) Q9Hist.b27904x8 sc27904 rc27904
private noncomputable def p27648v9 : SeedCache.Page 9 9 27648 := SeedCache.join p27648v8 p27904v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc28160 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b28160x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc28160 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b28160x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p28160v8 : SeedCache.Page 9 8 28160 :=
  SeedCache.leaf (by decide) Q9Hist.b28160x8 sc28160 rc28160
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc28416 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b28416x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc28416 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b28416x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p28416v8 : SeedCache.Page 9 8 28416 :=
  SeedCache.leaf (by decide) Q9Hist.b28416x8 sc28416 rc28416
private noncomputable def p28160v9 : SeedCache.Page 9 9 28160 := SeedCache.join p28160v8 p28416v8
private noncomputable def p27648v10 : SeedCache.Page 9 10 27648 := SeedCache.join p27648v9 p28160v9
private noncomputable def p26624v11 : SeedCache.Page 9 11 26624 := SeedCache.join p26624v10 p27648v10
private noncomputable def p24576v12 : SeedCache.Page 9 12 24576 := SeedCache.join p24576v11 p26624v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc28672 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b28672x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc28672 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b28672x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p28672v8 : SeedCache.Page 9 8 28672 :=
  SeedCache.leaf (by decide) Q9Hist.b28672x8 sc28672 rc28672
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc28928 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b28928x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc28928 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b28928x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p28928v8 : SeedCache.Page 9 8 28928 :=
  SeedCache.leaf (by decide) Q9Hist.b28928x8 sc28928 rc28928
private noncomputable def p28672v9 : SeedCache.Page 9 9 28672 := SeedCache.join p28672v8 p28928v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc29184 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b29184x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc29184 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b29184x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p29184v8 : SeedCache.Page 9 8 29184 :=
  SeedCache.leaf (by decide) Q9Hist.b29184x8 sc29184 rc29184
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc29440 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b29440x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc29440 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b29440x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p29440v8 : SeedCache.Page 9 8 29440 :=
  SeedCache.leaf (by decide) Q9Hist.b29440x8 sc29440 rc29440
private noncomputable def p29184v9 : SeedCache.Page 9 9 29184 := SeedCache.join p29184v8 p29440v8
private noncomputable def p28672v10 : SeedCache.Page 9 10 28672 := SeedCache.join p28672v9 p29184v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc29696 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b29696x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc29696 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b29696x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p29696v8 : SeedCache.Page 9 8 29696 :=
  SeedCache.leaf (by decide) Q9Hist.b29696x8 sc29696 rc29696
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc29952 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b29952x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc29952 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b29952x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p29952v8 : SeedCache.Page 9 8 29952 :=
  SeedCache.leaf (by decide) Q9Hist.b29952x8 sc29952 rc29952
private noncomputable def p29696v9 : SeedCache.Page 9 9 29696 := SeedCache.join p29696v8 p29952v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc30208 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b30208x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc30208 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b30208x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p30208v8 : SeedCache.Page 9 8 30208 :=
  SeedCache.leaf (by decide) Q9Hist.b30208x8 sc30208 rc30208
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc30464 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b30464x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc30464 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b30464x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p30464v8 : SeedCache.Page 9 8 30464 :=
  SeedCache.leaf (by decide) Q9Hist.b30464x8 sc30464 rc30464
private noncomputable def p30208v9 : SeedCache.Page 9 9 30208 := SeedCache.join p30208v8 p30464v8
private noncomputable def p29696v10 : SeedCache.Page 9 10 29696 := SeedCache.join p29696v9 p30208v9
private noncomputable def p28672v11 : SeedCache.Page 9 11 28672 := SeedCache.join p28672v10 p29696v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc30720 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b30720x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc30720 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b30720x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p30720v8 : SeedCache.Page 9 8 30720 :=
  SeedCache.leaf (by decide) Q9Hist.b30720x8 sc30720 rc30720
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc30976 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b30976x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc30976 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b30976x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p30976v8 : SeedCache.Page 9 8 30976 :=
  SeedCache.leaf (by decide) Q9Hist.b30976x8 sc30976 rc30976
private noncomputable def p30720v9 : SeedCache.Page 9 9 30720 := SeedCache.join p30720v8 p30976v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc31232 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b31232x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc31232 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b31232x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p31232v8 : SeedCache.Page 9 8 31232 :=
  SeedCache.leaf (by decide) Q9Hist.b31232x8 sc31232 rc31232
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc31488 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b31488x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc31488 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b31488x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p31488v8 : SeedCache.Page 9 8 31488 :=
  SeedCache.leaf (by decide) Q9Hist.b31488x8 sc31488 rc31488
private noncomputable def p31232v9 : SeedCache.Page 9 9 31232 := SeedCache.join p31232v8 p31488v8
private noncomputable def p30720v10 : SeedCache.Page 9 10 30720 := SeedCache.join p30720v9 p31232v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc31744 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b31744x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc31744 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b31744x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p31744v8 : SeedCache.Page 9 8 31744 :=
  SeedCache.leaf (by decide) Q9Hist.b31744x8 sc31744 rc31744
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc32000 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b32000x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc32000 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b32000x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p32000v8 : SeedCache.Page 9 8 32000 :=
  SeedCache.leaf (by decide) Q9Hist.b32000x8 sc32000 rc32000
private noncomputable def p31744v9 : SeedCache.Page 9 9 31744 := SeedCache.join p31744v8 p32000v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc32256 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b32256x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc32256 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b32256x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p32256v8 : SeedCache.Page 9 8 32256 :=
  SeedCache.leaf (by decide) Q9Hist.b32256x8 sc32256 rc32256
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc32512 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b32512x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc32512 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b32512x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p32512v8 : SeedCache.Page 9 8 32512 :=
  SeedCache.leaf (by decide) Q9Hist.b32512x8 sc32512 rc32512
private noncomputable def p32256v9 : SeedCache.Page 9 9 32256 := SeedCache.join p32256v8 p32512v8
private noncomputable def p31744v10 : SeedCache.Page 9 10 31744 := SeedCache.join p31744v9 p32256v9
private noncomputable def p30720v11 : SeedCache.Page 9 11 30720 := SeedCache.join p30720v10 p31744v10
private noncomputable def p28672v12 : SeedCache.Page 9 12 28672 := SeedCache.join p28672v11 p30720v11
private noncomputable def p24576v13 : SeedCache.Page 9 13 24576 := SeedCache.join p24576v12 p28672v12
private noncomputable def p16384v14 : SeedCache.Page 9 14 16384 := SeedCache.join p16384v13 p24576v13
private noncomputable def p0v15 : SeedCache.Page 9 15 0 := SeedCache.join p0v14 p16384v14
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc32768 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b32768x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc32768 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b32768x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p32768v8 : SeedCache.Page 9 8 32768 :=
  SeedCache.leaf (by decide) Q9Hist.b32768x8 sc32768 rc32768
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc33024 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b33024x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc33024 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b33024x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p33024v8 : SeedCache.Page 9 8 33024 :=
  SeedCache.leaf (by decide) Q9Hist.b33024x8 sc33024 rc33024
private noncomputable def p32768v9 : SeedCache.Page 9 9 32768 := SeedCache.join p32768v8 p33024v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc33280 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b33280x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc33280 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b33280x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p33280v8 : SeedCache.Page 9 8 33280 :=
  SeedCache.leaf (by decide) Q9Hist.b33280x8 sc33280 rc33280
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc33536 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b33536x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc33536 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b33536x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p33536v8 : SeedCache.Page 9 8 33536 :=
  SeedCache.leaf (by decide) Q9Hist.b33536x8 sc33536 rc33536
private noncomputable def p33280v9 : SeedCache.Page 9 9 33280 := SeedCache.join p33280v8 p33536v8
private noncomputable def p32768v10 : SeedCache.Page 9 10 32768 := SeedCache.join p32768v9 p33280v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc33792 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b33792x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc33792 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b33792x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p33792v8 : SeedCache.Page 9 8 33792 :=
  SeedCache.leaf (by decide) Q9Hist.b33792x8 sc33792 rc33792
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc34048 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b34048x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc34048 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b34048x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p34048v8 : SeedCache.Page 9 8 34048 :=
  SeedCache.leaf (by decide) Q9Hist.b34048x8 sc34048 rc34048
private noncomputable def p33792v9 : SeedCache.Page 9 9 33792 := SeedCache.join p33792v8 p34048v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc34304 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b34304x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc34304 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b34304x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p34304v8 : SeedCache.Page 9 8 34304 :=
  SeedCache.leaf (by decide) Q9Hist.b34304x8 sc34304 rc34304
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc34560 : {v : ℕ // v=Nat.mul (SeedCache.scalarVal Q9Hist.b34560x8) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc34560 : {v : List ℕ // v=SeedCache.rowVals Q9Hist.b34560x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p34560v8 : SeedCache.Page 9 8 34560 :=
  SeedCache.leaf (by decide) Q9Hist.b34560x8 sc34560 rc34560
private noncomputable def p34304v9 : SeedCache.Page 9 9 34304 := SeedCache.join p34304v8 p34560v8
private noncomputable def p33792v10 : SeedCache.Page 9 10 33792 := SeedCache.join p33792v9 p34304v9
private noncomputable def p32768v11 : SeedCache.Page 9 11 32768 := SeedCache.join p32768v10 p33792v10
private noncomputable def p34816v11 : SeedCache.Page 9 11 34816 := SeedCache.empty (by decide) (by decide)
private noncomputable def p32768v12 : SeedCache.Page 9 12 32768 := SeedCache.join p32768v11 p34816v11
private noncomputable def p36864v12 : SeedCache.Page 9 12 36864 := SeedCache.empty (by decide) (by decide)
private noncomputable def p32768v13 : SeedCache.Page 9 13 32768 := SeedCache.join p32768v12 p36864v12
private noncomputable def p40960v13 : SeedCache.Page 9 13 40960 := SeedCache.empty (by decide) (by decide)
private noncomputable def p32768v14 : SeedCache.Page 9 14 32768 := SeedCache.join p32768v13 p40960v13
private noncomputable def p49152v14 : SeedCache.Page 9 14 49152 := SeedCache.empty (by decide) (by decide)
private noncomputable def p32768v15 : SeedCache.Page 9 15 32768 := SeedCache.join p32768v14 p49152v14
private noncomputable def p0v16 : SeedCache.Page 9 16 0 := SeedCache.join p0v15 p32768v15
noncomputable abbrev seed := p0v16
theorem baseScalar : scalarInput base=trim 64 (span 9 1) seed.scalar :=
  SeedCache.rootScalar (by decide) Q9Hist.root seed (by decide)
theorem baseRows : startWords base=SeedCache.starting seed :=
  SeedCache.rootRows (by decide) Q9Hist.root seed (by decide)

end PrimePowerAP.Q9Base

namespace PrimePowerAP.Q9Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q9Base

private theorem list_force (xs : List ℕ) : xs.map (fun v => Nat.mul v 1)=xs := by
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def scalarBox1 : {v : ℕ // v=Nat.mul (trim 64 (span 9 1) seed.scalar) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def s1 : Scalar 9 1 :=
  initial (by decide) base scalarBox1.val ((scalarBox1.property.trans (Nat.mul_one _)).trans baseScalar.symm) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rowsBox1 : {v : List ℕ // v=(SeedCache.starting seed).map (fun x => Nat.mul x 1)} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

noncomputable def c1 : Rows 9 1 :=
  startRows (by decide) base rowsBox1.val ((rowsBox1.property.trans (list_force _)).trans baseRows.symm)

end PrimePowerAP.Q9Family

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 9 := by decide
private theorem divides : 1 ∣ Cyclic.size 9 := by decide
noncomputable abbrev chart := ComponentCyclo.table 9 1 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q9Family.c1

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def InitialWord0 : {v : ℕ // v=Nat.mul (initWord 0) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def Initial0 : FastConvolution.Table initWord 0 1 :=
  FastConvolution.push (f:=initWord) 0 InitialWord0
    (FastConvolution.empty initWord 1)

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable def initialTable : FastConvolution.Table initWord 0 1 := Initial0
noncomputable def layer1 : FactorCyclo.Layer chart 1 :=
  FactorCyclo.initialCached (by decide) (by decide) Q9Family.c1
    (fun r=>ClassProduct.read initialTable.vals r.val)
    (fun r=>by
      have hi : r.val < 1 := r.isLt
      simpa only [Nat.zero_add] using initialTable.valid r.val hi)

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD1

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

noncomputable abbrev point2 := FactorCyclo.point (q:=9) (d:=1) (by decide) (by decide) layer1 layer1 true

end PrimePowerAP.Q9FactorD1

namespace PrimePowerAP.Q9FactorD2

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 9 := by decide
private theorem divides : 2 ∣ Cyclic.size 9 := by decide
noncomputable abbrev chart := ComponentCyclo.table 9 2 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q9Family.c1

end PrimePowerAP.Q9FactorD2

namespace PrimePowerAP.Q9FactorD3

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 9 := by decide
private theorem divides : 3 ∣ Cyclic.size 9 := by decide
noncomputable abbrev chart := ComponentCyclo.table 9 3 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q9Family.c1

end PrimePowerAP.Q9FactorD3

namespace PrimePowerAP.Q9Family

open PackedPower ScalarLayers ClassProduct SignedRows Cyclic Q9Base

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def scalarGuard : {_u : PUnit // ScalarGuardChain.checks 9 s1.data 1 6 s1.data=true} := ⟨(),by decide +kernel⟩

noncomputable def s2 : Scalar 9 2 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 2 (by decide) (by decide)
noncomputable def s3 : Scalar 9 3 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 3 (by decide) (by decide)
noncomputable def s4 : Scalar 9 4 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 4 (by decide) (by decide)
noncomputable def s5 : Scalar 9 5 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 5 (by decide) (by decide)
noncomputable def s6 : Scalar 9 6 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 6 (by decide) (by decide)
noncomputable def s7 : Scalar 9 7 := ScalarGuardChain.atOrder (by decide) s1 scalarGuard.property 7 (by decide) (by decide)

end PrimePowerAP.Q9Family

namespace PrimePowerAP.Q9FactorD6

open PackedPower HistBank Cyclic ComponentCyclo FactorCyclo

private theorem good : HistBank.Good 9 := by decide
private theorem divides : 6 ∣ Cyclic.size 9 := by decide
noncomputable abbrev chart := ComponentCyclo.table 9 6 good divides
noncomputable abbrev initWord := FactorCyclo.initialWord good divides Q9Family.c1

end PrimePowerAP.Q9FactorD6
