import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FourPole
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.High
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q49Blocks

namespace PrimePowerAP.Q49Hist
open HistBank
noncomputable def b0x6 : HistBank.Block 49 6 0 := join b0x5 b32x5
noncomputable def b64x6 : HistBank.Block 49 6 64 := join b64x5 b96x5
noncomputable def b0x7 : HistBank.Block 49 7 0 := join b0x6 b64x6
noncomputable def b128x6 : HistBank.Block 49 6 128 := join b128x5 b160x5
noncomputable def b192x6 : HistBank.Block 49 6 192 := join b192x5 b224x5
noncomputable def b128x7 : HistBank.Block 49 7 128 := join b128x6 b192x6
noncomputable def b0x8 : HistBank.Block 49 8 0 := join b0x7 b128x7
noncomputable def b256x6 : HistBank.Block 49 6 256 := join b256x5 b288x5
noncomputable def b320x6 : HistBank.Block 49 6 320 := join b320x5 b352x5
noncomputable def b256x7 : HistBank.Block 49 7 256 := join b256x6 b320x6
noncomputable def b384x6 : HistBank.Block 49 6 384 := join b384x5 b416x5
noncomputable def b448x6 : HistBank.Block 49 6 448 := join b448x5 b480x5
noncomputable def b384x7 : HistBank.Block 49 7 384 := join b384x6 b448x6
noncomputable def b256x8 : HistBank.Block 49 8 256 := join b256x7 b384x7
noncomputable def b0x9 : HistBank.Block 49 9 0 := join b0x8 b256x8
noncomputable def b512x6 : HistBank.Block 49 6 512 := join b512x5 b544x5
noncomputable def b576x6 : HistBank.Block 49 6 576 := join b576x5 b608x5
noncomputable def b512x7 : HistBank.Block 49 7 512 := join b512x6 b576x6
noncomputable def b640x6 : HistBank.Block 49 6 640 := join b640x5 b672x5
noncomputable def b704x6 : HistBank.Block 49 6 704 := join b704x5 b736x5
noncomputable def b640x7 : HistBank.Block 49 7 640 := join b640x6 b704x6
noncomputable def b512x8 : HistBank.Block 49 8 512 := join b512x7 b640x7
noncomputable def b768x6 : HistBank.Block 49 6 768 := join b768x5 b800x5
noncomputable def b832x6 : HistBank.Block 49 6 832 := join b832x5 b864x5
noncomputable def b768x7 : HistBank.Block 49 7 768 := join b768x6 b832x6
noncomputable def b896x6 : HistBank.Block 49 6 896 := join b896x5 b928x5
noncomputable def b960x6 : HistBank.Block 49 6 960 := join b960x5 b992x5
noncomputable def b896x7 : HistBank.Block 49 7 896 := join b896x6 b960x6
noncomputable def b768x8 : HistBank.Block 49 8 768 := join b768x7 b896x7
noncomputable def b512x9 : HistBank.Block 49 9 512 := join b512x8 b768x8
noncomputable def b0x10 : HistBank.Block 49 10 0 := join b0x9 b512x9
noncomputable def b1024x6 : HistBank.Block 49 6 1024 := join b1024x5 b1056x5
noncomputable def b1088x6 : HistBank.Block 49 6 1088 := join b1088x5 b1120x5
noncomputable def b1024x7 : HistBank.Block 49 7 1024 := join b1024x6 b1088x6
noncomputable def b1152x6 : HistBank.Block 49 6 1152 := join b1152x5 b1184x5
noncomputable def b1216x6 : HistBank.Block 49 6 1216 := join b1216x5 b1248x5
noncomputable def b1152x7 : HistBank.Block 49 7 1152 := join b1152x6 b1216x6
noncomputable def b1024x8 : HistBank.Block 49 8 1024 := join b1024x7 b1152x7
noncomputable def b1280x6 : HistBank.Block 49 6 1280 := join b1280x5 b1312x5
noncomputable def b1344x6 : HistBank.Block 49 6 1344 := join b1344x5 b1376x5
noncomputable def b1280x7 : HistBank.Block 49 7 1280 := join b1280x6 b1344x6
noncomputable def b1408x6 : HistBank.Block 49 6 1408 := join b1408x5 b1440x5
noncomputable def b1472x6 : HistBank.Block 49 6 1472 := join b1472x5 b1504x5
noncomputable def b1408x7 : HistBank.Block 49 7 1408 := join b1408x6 b1472x6
noncomputable def b1280x8 : HistBank.Block 49 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : HistBank.Block 49 9 1024 := join b1024x8 b1280x8
noncomputable def b1536x6 : HistBank.Block 49 6 1536 := join b1536x5 b1568x5
noncomputable def b1600x6 : HistBank.Block 49 6 1600 := join b1600x5 b1632x5
noncomputable def b1536x7 : HistBank.Block 49 7 1536 := join b1536x6 b1600x6
noncomputable def b1664x6 : HistBank.Block 49 6 1664 := join b1664x5 b1696x5
noncomputable def b1728x6 : HistBank.Block 49 6 1728 := join b1728x5 b1760x5
noncomputable def b1664x7 : HistBank.Block 49 7 1664 := join b1664x6 b1728x6
noncomputable def b1536x8 : HistBank.Block 49 8 1536 := join b1536x7 b1664x7
noncomputable def b1792x6 : HistBank.Block 49 6 1792 := join b1792x5 b1824x5
noncomputable def b1856x6 : HistBank.Block 49 6 1856 := join b1856x5 b1888x5
noncomputable def b1792x7 : HistBank.Block 49 7 1792 := join b1792x6 b1856x6
noncomputable def b1920x6 : HistBank.Block 49 6 1920 := join b1920x5 b1952x5
noncomputable def b1984x6 : HistBank.Block 49 6 1984 := join b1984x5 b2016x5
noncomputable def b1920x7 : HistBank.Block 49 7 1920 := join b1920x6 b1984x6
noncomputable def b1792x8 : HistBank.Block 49 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : HistBank.Block 49 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : HistBank.Block 49 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : HistBank.Block 49 11 0 := join b0x10 b1024x10
noncomputable def b2048x6 : HistBank.Block 49 6 2048 := join b2048x5 b2080x5
noncomputable def b2112x6 : HistBank.Block 49 6 2112 := join b2112x5 b2144x5
noncomputable def b2048x7 : HistBank.Block 49 7 2048 := join b2048x6 b2112x6
noncomputable def b2176x6 : HistBank.Block 49 6 2176 := join b2176x5 b2208x5
noncomputable def b2240x6 : HistBank.Block 49 6 2240 := join b2240x5 b2272x5
noncomputable def b2176x7 : HistBank.Block 49 7 2176 := join b2176x6 b2240x6
noncomputable def b2048x8 : HistBank.Block 49 8 2048 := join b2048x7 b2176x7
noncomputable def b2304x6 : HistBank.Block 49 6 2304 := join b2304x5 b2336x5
noncomputable def b2368x6 : HistBank.Block 49 6 2368 := join b2368x5 b2400x5
noncomputable def b2304x7 : HistBank.Block 49 7 2304 := join b2304x6 b2368x6
noncomputable def b2432x6 : HistBank.Block 49 6 2432 := join b2432x5 b2464x5
noncomputable def b2496x6 : HistBank.Block 49 6 2496 := join b2496x5 b2528x5
noncomputable def b2432x7 : HistBank.Block 49 7 2432 := join b2432x6 b2496x6
noncomputable def b2304x8 : HistBank.Block 49 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : HistBank.Block 49 9 2048 := join b2048x8 b2304x8
noncomputable def b2560x6 : HistBank.Block 49 6 2560 := join b2560x5 b2592x5
noncomputable def b2624x6 : HistBank.Block 49 6 2624 := join b2624x5 b2656x5
noncomputable def b2560x7 : HistBank.Block 49 7 2560 := join b2560x6 b2624x6
noncomputable def b2688x6 : HistBank.Block 49 6 2688 := join b2688x5 b2720x5
noncomputable def b2752x6 : HistBank.Block 49 6 2752 := join b2752x5 b2784x5
noncomputable def b2688x7 : HistBank.Block 49 7 2688 := join b2688x6 b2752x6
noncomputable def b2560x8 : HistBank.Block 49 8 2560 := join b2560x7 b2688x7
noncomputable def b2816x6 : HistBank.Block 49 6 2816 := join b2816x5 b2848x5
noncomputable def b2880x6 : HistBank.Block 49 6 2880 := join b2880x5 b2912x5
noncomputable def b2816x7 : HistBank.Block 49 7 2816 := join b2816x6 b2880x6
noncomputable def b2944x6 : HistBank.Block 49 6 2944 := join b2944x5 b2976x5
noncomputable def b3008x6 : HistBank.Block 49 6 3008 := join b3008x5 b3040x5
noncomputable def b2944x7 : HistBank.Block 49 7 2944 := join b2944x6 b3008x6
noncomputable def b2816x8 : HistBank.Block 49 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : HistBank.Block 49 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : HistBank.Block 49 10 2048 := join b2048x9 b2560x9
noncomputable def b3072x6 : HistBank.Block 49 6 3072 := join b3072x5 b3104x5
noncomputable def b3136x6 : HistBank.Block 49 6 3136 := join b3136x5 b3168x5
noncomputable def b3072x7 : HistBank.Block 49 7 3072 := join b3072x6 b3136x6
noncomputable def b3200x6 : HistBank.Block 49 6 3200 := join b3200x5 b3232x5
noncomputable def b3264x6 : HistBank.Block 49 6 3264 := join b3264x5 b3296x5
noncomputable def b3200x7 : HistBank.Block 49 7 3200 := join b3200x6 b3264x6
noncomputable def b3072x8 : HistBank.Block 49 8 3072 := join b3072x7 b3200x7
noncomputable def b3328x6 : HistBank.Block 49 6 3328 := join b3328x5 b3360x5
noncomputable def b3392x6 : HistBank.Block 49 6 3392 := join b3392x5 b3424x5
noncomputable def b3328x7 : HistBank.Block 49 7 3328 := join b3328x6 b3392x6
noncomputable def b3456x6 : HistBank.Block 49 6 3456 := join b3456x5 b3488x5
noncomputable def b3520x6 : HistBank.Block 49 6 3520 := join b3520x5 b3552x5
noncomputable def b3456x7 : HistBank.Block 49 7 3456 := join b3456x6 b3520x6
noncomputable def b3328x8 : HistBank.Block 49 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : HistBank.Block 49 9 3072 := join b3072x8 b3328x8
noncomputable def b3584x6 : HistBank.Block 49 6 3584 := join b3584x5 b3616x5
noncomputable def b3648x6 : HistBank.Block 49 6 3648 := join b3648x5 b3680x5
noncomputable def b3584x7 : HistBank.Block 49 7 3584 := join b3584x6 b3648x6
noncomputable def b3712x6 : HistBank.Block 49 6 3712 := join b3712x5 b3744x5
noncomputable def b3776x6 : HistBank.Block 49 6 3776 := join b3776x5 b3808x5
noncomputable def b3712x7 : HistBank.Block 49 7 3712 := join b3712x6 b3776x6
noncomputable def b3584x8 : HistBank.Block 49 8 3584 := join b3584x7 b3712x7
noncomputable def b3840x6 : HistBank.Block 49 6 3840 := join b3840x5 b3872x5
noncomputable def b3904x6 : HistBank.Block 49 6 3904 := join b3904x5 b3936x5
noncomputable def b3840x7 : HistBank.Block 49 7 3840 := join b3840x6 b3904x6
noncomputable def b3968x6 : HistBank.Block 49 6 3968 := join b3968x5 b4000x5
noncomputable def b4032x6 : HistBank.Block 49 6 4032 := join b4032x5 b4064x5
noncomputable def b3968x7 : HistBank.Block 49 7 3968 := join b3968x6 b4032x6
noncomputable def b3840x8 : HistBank.Block 49 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : HistBank.Block 49 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : HistBank.Block 49 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : HistBank.Block 49 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : HistBank.Block 49 12 0 := join b0x11 b2048x11
noncomputable def b4096x6 : HistBank.Block 49 6 4096 := join b4096x5 b4128x5
noncomputable def b4160x6 : HistBank.Block 49 6 4160 := join b4160x5 b4192x5
noncomputable def b4096x7 : HistBank.Block 49 7 4096 := join b4096x6 b4160x6
noncomputable def b4224x6 : HistBank.Block 49 6 4224 := join b4224x5 b4256x5
noncomputable def b4288x6 : HistBank.Block 49 6 4288 := join b4288x5 b4320x5
noncomputable def b4224x7 : HistBank.Block 49 7 4224 := join b4224x6 b4288x6
noncomputable def b4096x8 : HistBank.Block 49 8 4096 := join b4096x7 b4224x7
noncomputable def b4352x6 : HistBank.Block 49 6 4352 := join b4352x5 b4384x5
noncomputable def b4416x6 : HistBank.Block 49 6 4416 := join b4416x5 b4448x5
noncomputable def b4352x7 : HistBank.Block 49 7 4352 := join b4352x6 b4416x6
noncomputable def b4480x6 : HistBank.Block 49 6 4480 := join b4480x5 b4512x5
noncomputable def b4544x6 : HistBank.Block 49 6 4544 := join b4544x5 b4576x5
noncomputable def b4480x7 : HistBank.Block 49 7 4480 := join b4480x6 b4544x6
noncomputable def b4352x8 : HistBank.Block 49 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : HistBank.Block 49 9 4096 := join b4096x8 b4352x8
noncomputable def b4608x6 : HistBank.Block 49 6 4608 := join b4608x5 b4640x5
noncomputable def b4672x6 : HistBank.Block 49 6 4672 := join b4672x5 b4704x5
noncomputable def b4608x7 : HistBank.Block 49 7 4608 := join b4608x6 b4672x6
noncomputable def b4736x6 : HistBank.Block 49 6 4736 := join b4736x5 b4768x5
noncomputable def b4800x6 : HistBank.Block 49 6 4800 := join b4800x5 b4832x5
noncomputable def b4736x7 : HistBank.Block 49 7 4736 := join b4736x6 b4800x6
noncomputable def b4608x8 : HistBank.Block 49 8 4608 := join b4608x7 b4736x7
noncomputable def b4864x6 : HistBank.Block 49 6 4864 := join b4864x5 b4896x5
noncomputable def b4928x6 : HistBank.Block 49 6 4928 := join b4928x5 b4960x5
noncomputable def b4864x7 : HistBank.Block 49 7 4864 := join b4864x6 b4928x6
noncomputable def b4992x6 : HistBank.Block 49 6 4992 := join b4992x5 b5024x5
noncomputable def b5056x6 : HistBank.Block 49 6 5056 := join b5056x5 b5088x5
noncomputable def b4992x7 : HistBank.Block 49 7 4992 := join b4992x6 b5056x6
noncomputable def b4864x8 : HistBank.Block 49 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : HistBank.Block 49 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : HistBank.Block 49 10 4096 := join b4096x9 b4608x9
noncomputable def b5120x6 : HistBank.Block 49 6 5120 := join b5120x5 b5152x5
noncomputable def b5184x6 : HistBank.Block 49 6 5184 := join b5184x5 b5216x5
noncomputable def b5120x7 : HistBank.Block 49 7 5120 := join b5120x6 b5184x6
noncomputable def b5248x6 : HistBank.Block 49 6 5248 := join b5248x5 b5280x5
noncomputable def b5312x6 : HistBank.Block 49 6 5312 := join b5312x5 b5344x5
noncomputable def b5248x7 : HistBank.Block 49 7 5248 := join b5248x6 b5312x6
noncomputable def b5120x8 : HistBank.Block 49 8 5120 := join b5120x7 b5248x7
noncomputable def b5376x6 : HistBank.Block 49 6 5376 := join b5376x5 b5408x5
noncomputable def b5440x6 : HistBank.Block 49 6 5440 := join b5440x5 b5472x5
noncomputable def b5376x7 : HistBank.Block 49 7 5376 := join b5376x6 b5440x6
noncomputable def b5504x6 : HistBank.Block 49 6 5504 := join b5504x5 b5536x5
noncomputable def b5568x6 : HistBank.Block 49 6 5568 := join b5568x5 b5600x5
noncomputable def b5504x7 : HistBank.Block 49 7 5504 := join b5504x6 b5568x6
noncomputable def b5376x8 : HistBank.Block 49 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : HistBank.Block 49 9 5120 := join b5120x8 b5376x8
noncomputable def b5632x6 : HistBank.Block 49 6 5632 := join b5632x5 b5664x5
noncomputable def b5696x6 : HistBank.Block 49 6 5696 := join b5696x5 b5728x5
noncomputable def b5632x7 : HistBank.Block 49 7 5632 := join b5632x6 b5696x6
noncomputable def b5760x6 : HistBank.Block 49 6 5760 := join b5760x5 b5792x5
noncomputable def b5824x6 : HistBank.Block 49 6 5824 := join b5824x5 b5856x5
noncomputable def b5760x7 : HistBank.Block 49 7 5760 := join b5760x6 b5824x6
noncomputable def b5632x8 : HistBank.Block 49 8 5632 := join b5632x7 b5760x7
noncomputable def b5888x6 : HistBank.Block 49 6 5888 := join b5888x5 b5920x5
noncomputable def b5952x6 : HistBank.Block 49 6 5952 := join b5952x5 b5984x5
noncomputable def b5888x7 : HistBank.Block 49 7 5888 := join b5888x6 b5952x6
noncomputable def b6016x6 : HistBank.Block 49 6 6016 := join b6016x5 b6048x5
noncomputable def b6080x6 : HistBank.Block 49 6 6080 := join b6080x5 b6112x5
noncomputable def b6016x7 : HistBank.Block 49 7 6016 := join b6016x6 b6080x6
noncomputable def b5888x8 : HistBank.Block 49 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : HistBank.Block 49 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : HistBank.Block 49 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : HistBank.Block 49 11 4096 := join b4096x10 b5120x10
noncomputable def b6144x6 : HistBank.Block 49 6 6144 := join b6144x5 b6176x5
noncomputable def b6208x6 : HistBank.Block 49 6 6208 := join b6208x5 b6240x5
noncomputable def b6144x7 : HistBank.Block 49 7 6144 := join b6144x6 b6208x6
noncomputable def b6272x6 : HistBank.Block 49 6 6272 := join b6272x5 b6304x5
noncomputable def b6336x6 : HistBank.Block 49 6 6336 := join b6336x5 b6368x5
noncomputable def b6272x7 : HistBank.Block 49 7 6272 := join b6272x6 b6336x6
noncomputable def b6144x8 : HistBank.Block 49 8 6144 := join b6144x7 b6272x7
noncomputable def b6400x6 : HistBank.Block 49 6 6400 := join b6400x5 b6432x5
noncomputable def b6464x6 : HistBank.Block 49 6 6464 := join b6464x5 b6496x5
noncomputable def b6400x7 : HistBank.Block 49 7 6400 := join b6400x6 b6464x6
noncomputable def b6528x6 : HistBank.Block 49 6 6528 := join b6528x5 b6560x5
noncomputable def b6592x6 : HistBank.Block 49 6 6592 := join b6592x5 b6624x5
noncomputable def b6528x7 : HistBank.Block 49 7 6528 := join b6528x6 b6592x6
noncomputable def b6400x8 : HistBank.Block 49 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : HistBank.Block 49 9 6144 := join b6144x8 b6400x8
noncomputable def b6656x6 : HistBank.Block 49 6 6656 := join b6656x5 b6688x5
noncomputable def b6720x6 : HistBank.Block 49 6 6720 := join b6720x5 b6752x5
noncomputable def b6656x7 : HistBank.Block 49 7 6656 := join b6656x6 b6720x6
noncomputable def b6784x6 : HistBank.Block 49 6 6784 := join b6784x5 b6816x5
noncomputable def b6848x6 : HistBank.Block 49 6 6848 := join b6848x5 b6880x5
noncomputable def b6784x7 : HistBank.Block 49 7 6784 := join b6784x6 b6848x6
noncomputable def b6656x8 : HistBank.Block 49 8 6656 := join b6656x7 b6784x7
noncomputable def b6912x6 : HistBank.Block 49 6 6912 := join b6912x5 b6944x5
noncomputable def b6976x6 : HistBank.Block 49 6 6976 := join b6976x5 b7008x5
noncomputable def b6912x7 : HistBank.Block 49 7 6912 := join b6912x6 b6976x6
noncomputable def b7040x6 : HistBank.Block 49 6 7040 := join b7040x5 b7072x5
noncomputable def b7104x6 : HistBank.Block 49 6 7104 := join b7104x5 b7136x5
noncomputable def b7040x7 : HistBank.Block 49 7 7040 := join b7040x6 b7104x6
noncomputable def b6912x8 : HistBank.Block 49 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : HistBank.Block 49 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : HistBank.Block 49 10 6144 := join b6144x9 b6656x9
noncomputable def b7168x6 : HistBank.Block 49 6 7168 := join b7168x5 b7200x5
noncomputable def b7232x6 : HistBank.Block 49 6 7232 := join b7232x5 b7264x5
noncomputable def b7168x7 : HistBank.Block 49 7 7168 := join b7168x6 b7232x6
noncomputable def b7296x6 : HistBank.Block 49 6 7296 := join b7296x5 b7328x5
noncomputable def b7360x6 : HistBank.Block 49 6 7360 := join b7360x5 b7392x5
noncomputable def b7296x7 : HistBank.Block 49 7 7296 := join b7296x6 b7360x6
noncomputable def b7168x8 : HistBank.Block 49 8 7168 := join b7168x7 b7296x7
noncomputable def b7424x6 : HistBank.Block 49 6 7424 := join b7424x5 b7456x5
noncomputable def b7488x6 : HistBank.Block 49 6 7488 := join b7488x5 b7520x5
noncomputable def b7424x7 : HistBank.Block 49 7 7424 := join b7424x6 b7488x6
noncomputable def b7552x6 : HistBank.Block 49 6 7552 := join b7552x5 b7584x5
noncomputable def b7616x6 : HistBank.Block 49 6 7616 := join b7616x5 b7648x5
noncomputable def b7552x7 : HistBank.Block 49 7 7552 := join b7552x6 b7616x6
noncomputable def b7424x8 : HistBank.Block 49 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : HistBank.Block 49 9 7168 := join b7168x8 b7424x8
noncomputable def b7680x6 : HistBank.Block 49 6 7680 := join b7680x5 b7712x5
noncomputable def b7744x6 : HistBank.Block 49 6 7744 := join b7744x5 b7776x5
noncomputable def b7680x7 : HistBank.Block 49 7 7680 := join b7680x6 b7744x6
noncomputable def b7840x5 : HistBank.Block 49 5 7840 := join b7840x4 b7856x4
noncomputable def b7808x6 : HistBank.Block 49 6 7808 := join b7808x5 b7840x5
noncomputable def b7872x5 : HistBank.Block 49 5 7872 := join b7872x4 b7888x4
noncomputable def b7904x5 : HistBank.Block 49 5 7904 := join b7904x4 b7920x4
noncomputable def b7872x6 : HistBank.Block 49 6 7872 := join b7872x5 b7904x5
noncomputable def b7808x7 : HistBank.Block 49 7 7808 := join b7808x6 b7872x6
noncomputable def b7680x8 : HistBank.Block 49 8 7680 := join b7680x7 b7808x7
noncomputable def b7936x5 : HistBank.Block 49 5 7936 := join b7936x4 b7952x4
noncomputable def b7968x5 : HistBank.Block 49 5 7968 := join b7968x4 b7984x4
noncomputable def b7936x6 : HistBank.Block 49 6 7936 := join b7936x5 b7968x5
noncomputable def b8000x5 : HistBank.Block 49 5 8000 := join b8000x4 b8016x4
noncomputable def b8032x5 : HistBank.Block 49 5 8032 := join b8032x4 b8048x4
noncomputable def b8000x6 : HistBank.Block 49 6 8000 := join b8000x5 b8032x5
noncomputable def b7936x7 : HistBank.Block 49 7 7936 := join b7936x6 b8000x6
noncomputable def b8064x5 : HistBank.Block 49 5 8064 := join b8064x4 b8080x4
noncomputable def b8096x5 : HistBank.Block 49 5 8096 := join b8096x4 b8112x4
noncomputable def b8064x6 : HistBank.Block 49 6 8064 := join b8064x5 b8096x5
noncomputable def b8128x5 : HistBank.Block 49 5 8128 := join b8128x4 b8144x4
noncomputable def b8160x5 : HistBank.Block 49 5 8160 := join b8160x4 b8176x4
noncomputable def b8128x6 : HistBank.Block 49 6 8128 := join b8128x5 b8160x5
noncomputable def b8064x7 : HistBank.Block 49 7 8064 := join b8064x6 b8128x6
noncomputable def b7936x8 : HistBank.Block 49 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : HistBank.Block 49 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : HistBank.Block 49 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : HistBank.Block 49 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : HistBank.Block 49 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : HistBank.Block 49 13 0 := join b0x12 b4096x12
noncomputable def b8192x4 : HistBank.Block 49 4 8192 := join b8192x3 b8200x3
noncomputable def b8208x4 : HistBank.Block 49 4 8208 := join b8208x3 b8216x3
noncomputable def b8192x5 : HistBank.Block 49 5 8192 := join b8192x4 b8208x4
noncomputable def b8224x4 : HistBank.Block 49 4 8224 := join b8224x3 b8232x3
noncomputable def b8240x4 : HistBank.Block 49 4 8240 := join b8240x3 b8248x3
noncomputable def b8224x5 : HistBank.Block 49 5 8224 := join b8224x4 b8240x4
noncomputable def b8192x6 : HistBank.Block 49 6 8192 := join b8192x5 b8224x5
noncomputable def b8256x4 : HistBank.Block 49 4 8256 := join b8256x3 b8264x3
noncomputable def b8272x4 : HistBank.Block 49 4 8272 := join b8272x3 b8280x3
noncomputable def b8256x5 : HistBank.Block 49 5 8256 := join b8256x4 b8272x4
noncomputable def b8288x4 : HistBank.Block 49 4 8288 := join b8288x3 b8296x3
noncomputable def b8304x4 : HistBank.Block 49 4 8304 := join b8304x3 b8312x3
noncomputable def b8288x5 : HistBank.Block 49 5 8288 := join b8288x4 b8304x4
noncomputable def b8256x6 : HistBank.Block 49 6 8256 := join b8256x5 b8288x5
noncomputable def b8192x7 : HistBank.Block 49 7 8192 := join b8192x6 b8256x6
noncomputable def b8320x4 : HistBank.Block 49 4 8320 := join b8320x3 b8328x3
noncomputable def b8336x4 : HistBank.Block 49 4 8336 := join b8336x3 b8344x3
noncomputable def b8320x5 : HistBank.Block 49 5 8320 := join b8320x4 b8336x4
noncomputable def b8352x4 : HistBank.Block 49 4 8352 := join b8352x3 b8360x3
noncomputable def b8368x4 : HistBank.Block 49 4 8368 := join b8368x3 b8376x3
noncomputable def b8352x5 : HistBank.Block 49 5 8352 := join b8352x4 b8368x4
noncomputable def b8320x6 : HistBank.Block 49 6 8320 := join b8320x5 b8352x5
noncomputable def b8384x4 : HistBank.Block 49 4 8384 := join b8384x3 b8392x3
noncomputable def b8400x4 : HistBank.Block 49 4 8400 := join b8400x3 b8408x3
noncomputable def b8384x5 : HistBank.Block 49 5 8384 := join b8384x4 b8400x4
noncomputable def b8416x4 : HistBank.Block 49 4 8416 := join b8416x3 b8424x3
noncomputable def b8432x4 : HistBank.Block 49 4 8432 := join b8432x3 b8440x3
noncomputable def b8416x5 : HistBank.Block 49 5 8416 := join b8416x4 b8432x4
noncomputable def b8384x6 : HistBank.Block 49 6 8384 := join b8384x5 b8416x5
noncomputable def b8320x7 : HistBank.Block 49 7 8320 := join b8320x6 b8384x6
noncomputable def b8192x8 : HistBank.Block 49 8 8192 := join b8192x7 b8320x7
noncomputable def b8448x4 : HistBank.Block 49 4 8448 := join b8448x3 b8456x3
noncomputable def b8464x4 : HistBank.Block 49 4 8464 := join b8464x3 b8472x3
noncomputable def b8448x5 : HistBank.Block 49 5 8448 := join b8448x4 b8464x4
noncomputable def b8480x4 : HistBank.Block 49 4 8480 := join b8480x3 b8488x3
noncomputable def b8496x4 : HistBank.Block 49 4 8496 := join b8496x3 b8504x3
noncomputable def b8480x5 : HistBank.Block 49 5 8480 := join b8480x4 b8496x4
noncomputable def b8448x6 : HistBank.Block 49 6 8448 := join b8448x5 b8480x5
noncomputable def b8512x4 : HistBank.Block 49 4 8512 := join b8512x3 b8520x3
noncomputable def b8528x4 : HistBank.Block 49 4 8528 := join b8528x3 b8536x3
noncomputable def b8512x5 : HistBank.Block 49 5 8512 := join b8512x4 b8528x4
noncomputable def b8552x3 : HistBank.Block 49 3 8552 := join b8552x2 b8556x2
noncomputable def b8544x4 : HistBank.Block 49 4 8544 := join b8544x3 b8552x3
noncomputable def b8560x3 : HistBank.Block 49 3 8560 := join b8560x2 b8564x2
noncomputable def b8568x3 : HistBank.Block 49 3 8568 := join b8568x2 b8572x2
noncomputable def b8560x4 : HistBank.Block 49 4 8560 := join b8560x3 b8568x3
noncomputable def b8544x5 : HistBank.Block 49 5 8544 := join b8544x4 b8560x4
noncomputable def b8512x6 : HistBank.Block 49 6 8512 := join b8512x5 b8544x5
noncomputable def b8448x7 : HistBank.Block 49 7 8448 := join b8448x6 b8512x6
noncomputable def b8576x3 : HistBank.Block 49 3 8576 := join b8576x2 b8580x2
noncomputable def b8584x3 : HistBank.Block 49 3 8584 := join b8584x2 b8588x2
noncomputable def b8576x4 : HistBank.Block 49 4 8576 := join b8576x3 b8584x3
noncomputable def b8592x3 : HistBank.Block 49 3 8592 := join b8592x2 b8596x2
noncomputable def b8600x3 : HistBank.Block 49 3 8600 := join b8600x2 b8604x2
noncomputable def b8592x4 : HistBank.Block 49 4 8592 := join b8592x3 b8600x3
noncomputable def b8576x5 : HistBank.Block 49 5 8576 := join b8576x4 b8592x4
noncomputable def b8608x3 : HistBank.Block 49 3 8608 := join b8608x2 b8612x2
noncomputable def b8616x3 : HistBank.Block 49 3 8616 := join b8616x2 b8620x2
noncomputable def b8608x4 : HistBank.Block 49 4 8608 := join b8608x3 b8616x3
noncomputable def b8624x3 : HistBank.Block 49 3 8624 := join b8624x2 b8628x2
noncomputable def b8632x3 : HistBank.Block 49 3 8632 := join b8632x2 b8636x2
noncomputable def b8624x4 : HistBank.Block 49 4 8624 := join b8624x3 b8632x3
noncomputable def b8608x5 : HistBank.Block 49 5 8608 := join b8608x4 b8624x4
noncomputable def b8576x6 : HistBank.Block 49 6 8576 := join b8576x5 b8608x5
noncomputable def b8640x3 : HistBank.Block 49 3 8640 := join b8640x2 b8644x2
noncomputable def b8648x3 : HistBank.Block 49 3 8648 := join b8648x2 b8652x2
noncomputable def b8640x4 : HistBank.Block 49 4 8640 := join b8640x3 b8648x3
noncomputable def b8656x3 : HistBank.Block 49 3 8656 := join b8656x2 b8660x2
noncomputable def b8664x3 : HistBank.Block 49 3 8664 := join b8664x2 b8668x2
noncomputable def b8656x4 : HistBank.Block 49 4 8656 := join b8656x3 b8664x3
noncomputable def b8640x5 : HistBank.Block 49 5 8640 := join b8640x4 b8656x4
noncomputable def b8672x3 : HistBank.Block 49 3 8672 := join b8672x2 b8676x2
noncomputable def b8685x0 : HistBank.Block 49 0 8685 := empty (by decide : Good 49) (by decide)
noncomputable def b8684x1 : HistBank.Block 49 1 8684 := join b8684x0 b8685x0
noncomputable def b8686x1 : HistBank.Block 49 1 8686 := empty (by decide : Good 49) (by decide)
noncomputable def b8684x2 : HistBank.Block 49 2 8684 := join b8684x1 b8686x1
noncomputable def b8680x3 : HistBank.Block 49 3 8680 := join b8680x2 b8684x2
noncomputable def b8672x4 : HistBank.Block 49 4 8672 := join b8672x3 b8680x3
noncomputable def b8688x4 : HistBank.Block 49 4 8688 := empty (by decide : Good 49) (by decide)
noncomputable def b8672x5 : HistBank.Block 49 5 8672 := join b8672x4 b8688x4
noncomputable def b8640x6 : HistBank.Block 49 6 8640 := join b8640x5 b8672x5
noncomputable def b8576x7 : HistBank.Block 49 7 8576 := join b8576x6 b8640x6
noncomputable def b8448x8 : HistBank.Block 49 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : HistBank.Block 49 9 8192 := join b8192x8 b8448x8
noncomputable def b8704x9 : HistBank.Block 49 9 8704 := empty (by decide : Good 49) (by decide)
noncomputable def b8192x10 : HistBank.Block 49 10 8192 := join b8192x9 b8704x9
noncomputable def b9216x10 : HistBank.Block 49 10 9216 := empty (by decide : Good 49) (by decide)
noncomputable def b8192x11 : HistBank.Block 49 11 8192 := join b8192x10 b9216x10
noncomputable def b10240x11 : HistBank.Block 49 11 10240 := empty (by decide : Good 49) (by decide)
noncomputable def b8192x12 : HistBank.Block 49 12 8192 := join b8192x11 b10240x11
noncomputable def b12288x12 : HistBank.Block 49 12 12288 := empty (by decide : Good 49) (by decide)
noncomputable def b8192x13 : HistBank.Block 49 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : HistBank.Block 49 14 0 := join b0x13 b8192x13

noncomputable abbrev root := b0x14
end PrimePowerAP.Q49Hist

namespace PrimePowerAP.Q49Base

open PackedPower ScalarLayers ClassProduct

noncomputable def base : Input 49 := of_block (by decide) Q49Hist.root (by decide)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc0 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b0x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc0 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc0.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p0v8 : SeedCache.Page 49 8 0 :=
  ScalarRows.leaf (by decide) Q49Hist.b0x8 rc0 sc0
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc256 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b256x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc256 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc256.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p256v8 : SeedCache.Page 49 8 256 :=
  ScalarRows.leaf (by decide) Q49Hist.b256x8 rc256 sc256
private noncomputable def p0v9 : SeedCache.Page 49 9 0 := SeedCache.join p0v8 p256v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc512 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b512x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc512 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc512.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p512v8 : SeedCache.Page 49 8 512 :=
  ScalarRows.leaf (by decide) Q49Hist.b512x8 rc512 sc512
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc768 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b768x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc768 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc768.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p768v8 : SeedCache.Page 49 8 768 :=
  ScalarRows.leaf (by decide) Q49Hist.b768x8 rc768 sc768
private noncomputable def p512v9 : SeedCache.Page 49 9 512 := SeedCache.join p512v8 p768v8
private noncomputable def p0v10 : SeedCache.Page 49 10 0 := SeedCache.join p0v9 p512v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1024 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b1024x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1024 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc1024.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1024v8 : SeedCache.Page 49 8 1024 :=
  ScalarRows.leaf (by decide) Q49Hist.b1024x8 rc1024 sc1024
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1280 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b1280x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1280 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc1280.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1280v8 : SeedCache.Page 49 8 1280 :=
  ScalarRows.leaf (by decide) Q49Hist.b1280x8 rc1280 sc1280
private noncomputable def p1024v9 : SeedCache.Page 49 9 1024 := SeedCache.join p1024v8 p1280v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1536 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b1536x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1536 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc1536.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1536v8 : SeedCache.Page 49 8 1536 :=
  ScalarRows.leaf (by decide) Q49Hist.b1536x8 rc1536 sc1536
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc1792 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b1792x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc1792 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc1792.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p1792v8 : SeedCache.Page 49 8 1792 :=
  ScalarRows.leaf (by decide) Q49Hist.b1792x8 rc1792 sc1792
private noncomputable def p1536v9 : SeedCache.Page 49 9 1536 := SeedCache.join p1536v8 p1792v8
private noncomputable def p1024v10 : SeedCache.Page 49 10 1024 := SeedCache.join p1024v9 p1536v9
private noncomputable def p0v11 : SeedCache.Page 49 11 0 := SeedCache.join p0v10 p1024v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2048 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b2048x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2048 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc2048.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2048v8 : SeedCache.Page 49 8 2048 :=
  ScalarRows.leaf (by decide) Q49Hist.b2048x8 rc2048 sc2048
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2304 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b2304x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2304 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc2304.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2304v8 : SeedCache.Page 49 8 2304 :=
  ScalarRows.leaf (by decide) Q49Hist.b2304x8 rc2304 sc2304
private noncomputable def p2048v9 : SeedCache.Page 49 9 2048 := SeedCache.join p2048v8 p2304v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2560 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b2560x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2560 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc2560.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2560v8 : SeedCache.Page 49 8 2560 :=
  ScalarRows.leaf (by decide) Q49Hist.b2560x8 rc2560 sc2560
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc2816 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b2816x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc2816 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc2816.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p2816v8 : SeedCache.Page 49 8 2816 :=
  ScalarRows.leaf (by decide) Q49Hist.b2816x8 rc2816 sc2816
private noncomputable def p2560v9 : SeedCache.Page 49 9 2560 := SeedCache.join p2560v8 p2816v8
private noncomputable def p2048v10 : SeedCache.Page 49 10 2048 := SeedCache.join p2048v9 p2560v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3072 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b3072x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3072 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc3072.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3072v8 : SeedCache.Page 49 8 3072 :=
  ScalarRows.leaf (by decide) Q49Hist.b3072x8 rc3072 sc3072
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3328 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b3328x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3328 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc3328.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3328v8 : SeedCache.Page 49 8 3328 :=
  ScalarRows.leaf (by decide) Q49Hist.b3328x8 rc3328 sc3328
private noncomputable def p3072v9 : SeedCache.Page 49 9 3072 := SeedCache.join p3072v8 p3328v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3584 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b3584x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3584 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc3584.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3584v8 : SeedCache.Page 49 8 3584 :=
  ScalarRows.leaf (by decide) Q49Hist.b3584x8 rc3584 sc3584
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc3840 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b3840x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc3840 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc3840.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p3840v8 : SeedCache.Page 49 8 3840 :=
  ScalarRows.leaf (by decide) Q49Hist.b3840x8 rc3840 sc3840
private noncomputable def p3584v9 : SeedCache.Page 49 9 3584 := SeedCache.join p3584v8 p3840v8
private noncomputable def p3072v10 : SeedCache.Page 49 10 3072 := SeedCache.join p3072v9 p3584v9
private noncomputable def p2048v11 : SeedCache.Page 49 11 2048 := SeedCache.join p2048v10 p3072v10
private noncomputable def p0v12 : SeedCache.Page 49 12 0 := SeedCache.join p0v11 p2048v11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4096 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b4096x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4096 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc4096.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4096v8 : SeedCache.Page 49 8 4096 :=
  ScalarRows.leaf (by decide) Q49Hist.b4096x8 rc4096 sc4096
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4352 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b4352x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4352 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc4352.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4352v8 : SeedCache.Page 49 8 4352 :=
  ScalarRows.leaf (by decide) Q49Hist.b4352x8 rc4352 sc4352
private noncomputable def p4096v9 : SeedCache.Page 49 9 4096 := SeedCache.join p4096v8 p4352v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4608 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b4608x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4608 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc4608.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4608v8 : SeedCache.Page 49 8 4608 :=
  ScalarRows.leaf (by decide) Q49Hist.b4608x8 rc4608 sc4608
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc4864 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b4864x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc4864 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc4864.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p4864v8 : SeedCache.Page 49 8 4864 :=
  ScalarRows.leaf (by decide) Q49Hist.b4864x8 rc4864 sc4864
private noncomputable def p4608v9 : SeedCache.Page 49 9 4608 := SeedCache.join p4608v8 p4864v8
private noncomputable def p4096v10 : SeedCache.Page 49 10 4096 := SeedCache.join p4096v9 p4608v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5120 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b5120x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5120 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc5120.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5120v8 : SeedCache.Page 49 8 5120 :=
  ScalarRows.leaf (by decide) Q49Hist.b5120x8 rc5120 sc5120
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5376 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b5376x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5376 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc5376.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5376v8 : SeedCache.Page 49 8 5376 :=
  ScalarRows.leaf (by decide) Q49Hist.b5376x8 rc5376 sc5376
private noncomputable def p5120v9 : SeedCache.Page 49 9 5120 := SeedCache.join p5120v8 p5376v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5632 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b5632x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5632 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc5632.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5632v8 : SeedCache.Page 49 8 5632 :=
  ScalarRows.leaf (by decide) Q49Hist.b5632x8 rc5632 sc5632
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc5888 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b5888x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc5888 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc5888.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p5888v8 : SeedCache.Page 49 8 5888 :=
  ScalarRows.leaf (by decide) Q49Hist.b5888x8 rc5888 sc5888
private noncomputable def p5632v9 : SeedCache.Page 49 9 5632 := SeedCache.join p5632v8 p5888v8
private noncomputable def p5120v10 : SeedCache.Page 49 10 5120 := SeedCache.join p5120v9 p5632v9
private noncomputable def p4096v11 : SeedCache.Page 49 11 4096 := SeedCache.join p4096v10 p5120v10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6144 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b6144x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6144 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc6144.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6144v8 : SeedCache.Page 49 8 6144 :=
  ScalarRows.leaf (by decide) Q49Hist.b6144x8 rc6144 sc6144
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6400 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b6400x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6400 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc6400.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6400v8 : SeedCache.Page 49 8 6400 :=
  ScalarRows.leaf (by decide) Q49Hist.b6400x8 rc6400 sc6400
private noncomputable def p6144v9 : SeedCache.Page 49 9 6144 := SeedCache.join p6144v8 p6400v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6656 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b6656x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6656 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc6656.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6656v8 : SeedCache.Page 49 8 6656 :=
  ScalarRows.leaf (by decide) Q49Hist.b6656x8 rc6656 sc6656
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc6912 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b6912x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc6912 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc6912.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p6912v8 : SeedCache.Page 49 8 6912 :=
  ScalarRows.leaf (by decide) Q49Hist.b6912x8 rc6912 sc6912
private noncomputable def p6656v9 : SeedCache.Page 49 9 6656 := SeedCache.join p6656v8 p6912v8
private noncomputable def p6144v10 : SeedCache.Page 49 10 6144 := SeedCache.join p6144v9 p6656v9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7168 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b7168x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7168 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc7168.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7168v8 : SeedCache.Page 49 8 7168 :=
  ScalarRows.leaf (by decide) Q49Hist.b7168x8 rc7168 sc7168
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7424 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b7424x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7424 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc7424.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7424v8 : SeedCache.Page 49 8 7424 :=
  ScalarRows.leaf (by decide) Q49Hist.b7424x8 rc7424 sc7424
private noncomputable def p7168v9 : SeedCache.Page 49 9 7168 := SeedCache.join p7168v8 p7424v8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7680 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b7680x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7680 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc7680.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7680v8 : SeedCache.Page 49 8 7680 :=
  ScalarRows.leaf (by decide) Q49Hist.b7680x8 rc7680 sc7680
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc7936 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b7936x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc7936 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc7936.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p7936v8 : SeedCache.Page 49 8 7936 :=
  ScalarRows.leaf (by decide) Q49Hist.b7936x8 rc7936 sc7936
private noncomputable def p7680v9 : SeedCache.Page 49 9 7680 := SeedCache.join p7680v8 p7936v8
private noncomputable def p7168v10 : SeedCache.Page 49 10 7168 := SeedCache.join p7168v9 p7680v9
private noncomputable def p6144v11 : SeedCache.Page 49 11 6144 := SeedCache.join p6144v10 p7168v10
private noncomputable def p4096v12 : SeedCache.Page 49 12 4096 := SeedCache.join p4096v11 p6144v11
private noncomputable def p0v13 : SeedCache.Page 49 13 0 := SeedCache.join p0v12 p4096v12
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8192 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b8192x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8192 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc8192.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8192v8 : SeedCache.Page 49 8 8192 :=
  ScalarRows.leaf (by decide) Q49Hist.b8192x8 rc8192 sc8192
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def rc8448 : {v : List ℕ // v=SeedCache.rowVals Q49Hist.b8448x8} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def sc8448 : {v : ℕ // v=Nat.mul (ScalarRows.scalar 49 8 rc8448.val) 1} := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
private noncomputable def p8448v8 : SeedCache.Page 49 8 8448 :=
  ScalarRows.leaf (by decide) Q49Hist.b8448x8 rc8448 sc8448
private noncomputable def p8192v9 : SeedCache.Page 49 9 8192 := SeedCache.join p8192v8 p8448v8
private noncomputable def p8704v9 : SeedCache.Page 49 9 8704 := SeedCache.empty (by decide) (by decide)
private noncomputable def p8192v10 : SeedCache.Page 49 10 8192 := SeedCache.join p8192v9 p8704v9
private noncomputable def p9216v10 : SeedCache.Page 49 10 9216 := SeedCache.empty (by decide) (by decide)
private noncomputable def p8192v11 : SeedCache.Page 49 11 8192 := SeedCache.join p8192v10 p9216v10
private noncomputable def p10240v11 : SeedCache.Page 49 11 10240 := SeedCache.empty (by decide) (by decide)
private noncomputable def p8192v12 : SeedCache.Page 49 12 8192 := SeedCache.join p8192v11 p10240v11
private noncomputable def p12288v12 : SeedCache.Page 49 12 12288 := SeedCache.empty (by decide) (by decide)
private noncomputable def p8192v13 : SeedCache.Page 49 13 8192 := SeedCache.join p8192v12 p12288v12
private noncomputable def p0v14 : SeedCache.Page 49 14 0 := SeedCache.join p0v13 p8192v13
noncomputable abbrev seed := p0v14
theorem baseScalar : scalarInput base=trim 64 (span 49 1) seed.scalar :=
  SeedCache.rootScalar (by decide) Q49Hist.root seed (by decide)
theorem baseRows : startWords base=SeedCache.starting seed :=
  SeedCache.rootRows (by decide) Q49Hist.root seed (by decide)

end PrimePowerAP.Q49Base
