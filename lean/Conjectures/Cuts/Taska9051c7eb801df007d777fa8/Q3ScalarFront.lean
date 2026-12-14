import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q3Hist

namespace AP3361.Q3Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem room : span 3 1 ≤ 8388608*7 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w0x10 : Piece Q3Hist.b0x10 := by
  refine piece (by decide) (by decide) Q3Hist.b0x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1024x10 : Piece Q3Hist.b1024x10 := by
  refine piece (by decide) (by decide) Q3Hist.b1024x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w0x11 : Piece Q3Hist.b0x11 := fuse (by decide) (by decide) w0x10 w1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2048x10 : Piece Q3Hist.b2048x10 := by
  refine piece (by decide) (by decide) Q3Hist.b2048x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3072x10 : Piece Q3Hist.b3072x10 := by
  refine piece (by decide) (by decide) Q3Hist.b3072x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2048x11 : Piece Q3Hist.b2048x11 := fuse (by decide) (by decide) w2048x10 w3072x10
noncomputable def w0x12 : Piece Q3Hist.b0x12 := fuse (by decide) (by decide) w0x11 w2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4096x10 : Piece Q3Hist.b4096x10 := by
  refine piece (by decide) (by decide) Q3Hist.b4096x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5120x10 : Piece Q3Hist.b5120x10 := by
  refine piece (by decide) (by decide) Q3Hist.b5120x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4096x11 : Piece Q3Hist.b4096x11 := fuse (by decide) (by decide) w4096x10 w5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6144x10 : Piece Q3Hist.b6144x10 := by
  refine piece (by decide) (by decide) Q3Hist.b6144x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7168x10 : Piece Q3Hist.b7168x10 := by
  refine piece (by decide) (by decide) Q3Hist.b7168x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6144x11 : Piece Q3Hist.b6144x11 := fuse (by decide) (by decide) w6144x10 w7168x10
noncomputable def w4096x12 : Piece Q3Hist.b4096x12 := fuse (by decide) (by decide) w4096x11 w6144x11
noncomputable def w0x13 : Piece Q3Hist.b0x13 := fuse (by decide) (by decide) w0x12 w4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8192x10 : Piece Q3Hist.b8192x10 := by
  refine piece (by decide) (by decide) Q3Hist.b8192x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9216x10 : Piece Q3Hist.b9216x10 := by
  refine piece (by decide) (by decide) Q3Hist.b9216x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8192x11 : Piece Q3Hist.b8192x11 := fuse (by decide) (by decide) w8192x10 w9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10240x10 : Piece Q3Hist.b10240x10 := by
  refine piece (by decide) (by decide) Q3Hist.b10240x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11264x10 : Piece Q3Hist.b11264x10 := by
  refine piece (by decide) (by decide) Q3Hist.b11264x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w10240x11 : Piece Q3Hist.b10240x11 := fuse (by decide) (by decide) w10240x10 w11264x10
noncomputable def w8192x12 : Piece Q3Hist.b8192x12 := fuse (by decide) (by decide) w8192x11 w10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12288x10 : Piece Q3Hist.b12288x10 := by
  refine piece (by decide) (by decide) Q3Hist.b12288x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13312x10 : Piece Q3Hist.b13312x10 := by
  refine piece (by decide) (by decide) Q3Hist.b13312x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w12288x11 : Piece Q3Hist.b12288x11 := fuse (by decide) (by decide) w12288x10 w13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14336x10 : Piece Q3Hist.b14336x10 := by
  refine piece (by decide) (by decide) Q3Hist.b14336x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15360x10 : Piece Q3Hist.b15360x10 := by
  refine piece (by decide) (by decide) Q3Hist.b15360x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w14336x11 : Piece Q3Hist.b14336x11 := fuse (by decide) (by decide) w14336x10 w15360x10
noncomputable def w12288x12 : Piece Q3Hist.b12288x12 := fuse (by decide) (by decide) w12288x11 w14336x11
noncomputable def w8192x13 : Piece Q3Hist.b8192x13 := fuse (by decide) (by decide) w8192x12 w12288x12
noncomputable def w0x14 : Piece Q3Hist.b0x14 := fuse (by decide) (by decide) w0x13 w8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16384x10 : Piece Q3Hist.b16384x10 := by
  refine piece (by decide) (by decide) Q3Hist.b16384x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w17408x10 : Piece Q3Hist.b17408x10 := by
  refine piece (by decide) (by decide) Q3Hist.b17408x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w16384x11 : Piece Q3Hist.b16384x11 := fuse (by decide) (by decide) w16384x10 w17408x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w18432x10 : Piece Q3Hist.b18432x10 := by
  refine piece (by decide) (by decide) Q3Hist.b18432x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w19456x10 : Piece Q3Hist.b19456x10 := by
  refine piece (by decide) (by decide) Q3Hist.b19456x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w18432x11 : Piece Q3Hist.b18432x11 := fuse (by decide) (by decide) w18432x10 w19456x10
noncomputable def w16384x12 : Piece Q3Hist.b16384x12 := fuse (by decide) (by decide) w16384x11 w18432x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w20480x10 : Piece Q3Hist.b20480x10 := by
  refine piece (by decide) (by decide) Q3Hist.b20480x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w21504x10 : Piece Q3Hist.b21504x10 := by
  refine piece (by decide) (by decide) Q3Hist.b21504x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w20480x11 : Piece Q3Hist.b20480x11 := fuse (by decide) (by decide) w20480x10 w21504x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w22528x10 : Piece Q3Hist.b22528x10 := by
  refine piece (by decide) (by decide) Q3Hist.b22528x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w23552x10 : Piece Q3Hist.b23552x10 := by
  refine piece (by decide) (by decide) Q3Hist.b23552x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w22528x11 : Piece Q3Hist.b22528x11 := fuse (by decide) (by decide) w22528x10 w23552x10
noncomputable def w20480x12 : Piece Q3Hist.b20480x12 := fuse (by decide) (by decide) w20480x11 w22528x11
noncomputable def w16384x13 : Piece Q3Hist.b16384x13 := fuse (by decide) (by decide) w16384x12 w20480x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w24576x10 : Piece Q3Hist.b24576x10 := by
  refine piece (by decide) (by decide) Q3Hist.b24576x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w25600x10 : Piece Q3Hist.b25600x10 := by
  refine piece (by decide) (by decide) Q3Hist.b25600x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w24576x11 : Piece Q3Hist.b24576x11 := fuse (by decide) (by decide) w24576x10 w25600x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w26624x10 : Piece Q3Hist.b26624x10 := by
  refine piece (by decide) (by decide) Q3Hist.b26624x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w27648x10 : Piece Q3Hist.b27648x10 := by
  refine piece (by decide) (by decide) Q3Hist.b27648x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w26624x11 : Piece Q3Hist.b26624x11 := fuse (by decide) (by decide) w26624x10 w27648x10
noncomputable def w24576x12 : Piece Q3Hist.b24576x12 := fuse (by decide) (by decide) w24576x11 w26624x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w28672x10 : Piece Q3Hist.b28672x10 := by
  refine piece (by decide) (by decide) Q3Hist.b28672x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w29696x10 : Piece Q3Hist.b29696x10 := by
  refine piece (by decide) (by decide) Q3Hist.b29696x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w28672x11 : Piece Q3Hist.b28672x11 := fuse (by decide) (by decide) w28672x10 w29696x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w30720x10 : Piece Q3Hist.b30720x10 := by
  refine piece (by decide) (by decide) Q3Hist.b30720x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w31744x10 : Piece Q3Hist.b31744x10 := by
  refine piece (by decide) (by decide) Q3Hist.b31744x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w30720x11 : Piece Q3Hist.b30720x11 := fuse (by decide) (by decide) w30720x10 w31744x10
noncomputable def w28672x12 : Piece Q3Hist.b28672x12 := fuse (by decide) (by decide) w28672x11 w30720x11
noncomputable def w24576x13 : Piece Q3Hist.b24576x13 := fuse (by decide) (by decide) w24576x12 w28672x12
noncomputable def w16384x14 : Piece Q3Hist.b16384x14 := fuse (by decide) (by decide) w16384x13 w24576x13
noncomputable def base0 : Piece Q3Hist.b0x15 := fuse (by decide) (by decide) w0x14 w16384x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w32768x10 : Piece Q3Hist.b32768x10 := by
  refine piece (by decide) (by decide) Q3Hist.b32768x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w33792x10 : Piece Q3Hist.b33792x10 := by
  refine piece (by decide) (by decide) Q3Hist.b33792x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w32768x11 : Piece Q3Hist.b32768x11 := fuse (by decide) (by decide) w32768x10 w33792x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w34816x10 : Piece Q3Hist.b34816x10 := by
  refine piece (by decide) (by decide) Q3Hist.b34816x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w35840x10 : Piece Q3Hist.b35840x10 := by
  refine piece (by decide) (by decide) Q3Hist.b35840x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w34816x11 : Piece Q3Hist.b34816x11 := fuse (by decide) (by decide) w34816x10 w35840x10
noncomputable def w32768x12 : Piece Q3Hist.b32768x12 := fuse (by decide) (by decide) w32768x11 w34816x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w36864x10 : Piece Q3Hist.b36864x10 := by
  refine piece (by decide) (by decide) Q3Hist.b36864x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w37888x10 : Piece Q3Hist.b37888x10 := by
  refine piece (by decide) (by decide) Q3Hist.b37888x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w36864x11 : Piece Q3Hist.b36864x11 := fuse (by decide) (by decide) w36864x10 w37888x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w38912x10 : Piece Q3Hist.b38912x10 := by
  refine piece (by decide) (by decide) Q3Hist.b38912x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w39936x10 : Piece Q3Hist.b39936x10 := by
  refine piece (by decide) (by decide) Q3Hist.b39936x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w38912x11 : Piece Q3Hist.b38912x11 := fuse (by decide) (by decide) w38912x10 w39936x10
noncomputable def w36864x12 : Piece Q3Hist.b36864x12 := fuse (by decide) (by decide) w36864x11 w38912x11
noncomputable def w32768x13 : Piece Q3Hist.b32768x13 := fuse (by decide) (by decide) w32768x12 w36864x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w40960x10 : Piece Q3Hist.b40960x10 := by
  refine piece (by decide) (by decide) Q3Hist.b40960x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w41984x10 : Piece Q3Hist.b41984x10 := by
  refine piece (by decide) (by decide) Q3Hist.b41984x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w40960x11 : Piece Q3Hist.b40960x11 := fuse (by decide) (by decide) w40960x10 w41984x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w43008x10 : Piece Q3Hist.b43008x10 := by
  refine piece (by decide) (by decide) Q3Hist.b43008x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w44032x10 : Piece Q3Hist.b44032x10 := by
  refine piece (by decide) (by decide) Q3Hist.b44032x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w43008x11 : Piece Q3Hist.b43008x11 := fuse (by decide) (by decide) w43008x10 w44032x10
noncomputable def w40960x12 : Piece Q3Hist.b40960x12 := fuse (by decide) (by decide) w40960x11 w43008x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w45056x10 : Piece Q3Hist.b45056x10 := by
  refine piece (by decide) (by decide) Q3Hist.b45056x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w46080x10 : Piece Q3Hist.b46080x10 := by
  refine piece (by decide) (by decide) Q3Hist.b46080x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w45056x11 : Piece Q3Hist.b45056x11 := fuse (by decide) (by decide) w45056x10 w46080x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w47104x10 : Piece Q3Hist.b47104x10 := by
  refine piece (by decide) (by decide) Q3Hist.b47104x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w48128x10 : Piece Q3Hist.b48128x10 := by
  refine piece (by decide) (by decide) Q3Hist.b48128x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w47104x11 : Piece Q3Hist.b47104x11 := fuse (by decide) (by decide) w47104x10 w48128x10
noncomputable def w45056x12 : Piece Q3Hist.b45056x12 := fuse (by decide) (by decide) w45056x11 w47104x11
noncomputable def w40960x13 : Piece Q3Hist.b40960x13 := fuse (by decide) (by decide) w40960x12 w45056x12
noncomputable def w32768x14 : Piece Q3Hist.b32768x14 := fuse (by decide) (by decide) w32768x13 w40960x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w49152x10 : Piece Q3Hist.b49152x10 := by
  refine piece (by decide) (by decide) Q3Hist.b49152x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w50176x10 : Piece Q3Hist.b50176x10 := by
  refine piece (by decide) (by decide) Q3Hist.b50176x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w49152x11 : Piece Q3Hist.b49152x11 := fuse (by decide) (by decide) w49152x10 w50176x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w51200x10 : Piece Q3Hist.b51200x10 := by
  refine piece (by decide) (by decide) Q3Hist.b51200x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w52224x10 : Piece Q3Hist.b52224x10 := by
  refine piece (by decide) (by decide) Q3Hist.b52224x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w51200x11 : Piece Q3Hist.b51200x11 := fuse (by decide) (by decide) w51200x10 w52224x10
noncomputable def w49152x12 : Piece Q3Hist.b49152x12 := fuse (by decide) (by decide) w49152x11 w51200x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w53248x10 : Piece Q3Hist.b53248x10 := by
  refine piece (by decide) (by decide) Q3Hist.b53248x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w54272x10 : Piece Q3Hist.b54272x10 := by
  refine piece (by decide) (by decide) Q3Hist.b54272x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w53248x11 : Piece Q3Hist.b53248x11 := fuse (by decide) (by decide) w53248x10 w54272x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w55296x10 : Piece Q3Hist.b55296x10 := by
  refine piece (by decide) (by decide) Q3Hist.b55296x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w56320x10 : Piece Q3Hist.b56320x10 := by
  refine piece (by decide) (by decide) Q3Hist.b56320x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w55296x11 : Piece Q3Hist.b55296x11 := fuse (by decide) (by decide) w55296x10 w56320x10
noncomputable def w53248x12 : Piece Q3Hist.b53248x12 := fuse (by decide) (by decide) w53248x11 w55296x11
noncomputable def w49152x13 : Piece Q3Hist.b49152x13 := fuse (by decide) (by decide) w49152x12 w53248x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w57344x10 : Piece Q3Hist.b57344x10 := by
  refine piece (by decide) (by decide) Q3Hist.b57344x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w58368x10 : Piece Q3Hist.b58368x10 := by
  refine piece (by decide) (by decide) Q3Hist.b58368x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w57344x11 : Piece Q3Hist.b57344x11 := fuse (by decide) (by decide) w57344x10 w58368x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w59392x10 : Piece Q3Hist.b59392x10 := by
  refine piece (by decide) (by decide) Q3Hist.b59392x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w60416x10 : Piece Q3Hist.b60416x10 := by
  refine piece (by decide) (by decide) Q3Hist.b60416x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w59392x11 : Piece Q3Hist.b59392x11 := fuse (by decide) (by decide) w59392x10 w60416x10
noncomputable def w57344x12 : Piece Q3Hist.b57344x12 := fuse (by decide) (by decide) w57344x11 w59392x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w61440x10 : Piece Q3Hist.b61440x10 := by
  refine piece (by decide) (by decide) Q3Hist.b61440x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w62464x10 : Piece Q3Hist.b62464x10 := by
  refine piece (by decide) (by decide) Q3Hist.b62464x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w61440x11 : Piece Q3Hist.b61440x11 := fuse (by decide) (by decide) w61440x10 w62464x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w63488x10 : Piece Q3Hist.b63488x10 := by
  refine piece (by decide) (by decide) Q3Hist.b63488x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w64512x10 : Piece Q3Hist.b64512x10 := by
  refine piece (by decide) (by decide) Q3Hist.b64512x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w63488x11 : Piece Q3Hist.b63488x11 := fuse (by decide) (by decide) w63488x10 w64512x10
noncomputable def w61440x12 : Piece Q3Hist.b61440x12 := fuse (by decide) (by decide) w61440x11 w63488x11
noncomputable def w57344x13 : Piece Q3Hist.b57344x13 := fuse (by decide) (by decide) w57344x12 w61440x12
noncomputable def w49152x14 : Piece Q3Hist.b49152x14 := fuse (by decide) (by decide) w49152x13 w57344x13
noncomputable def base1 : Piece Q3Hist.b32768x15 := fuse (by decide) (by decide) w32768x14 w49152x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w65536x10 : Piece Q3Hist.b65536x10 := by
  refine piece (by decide) (by decide) Q3Hist.b65536x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w66560x10 : Piece Q3Hist.b66560x10 := by
  refine piece (by decide) (by decide) Q3Hist.b66560x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w65536x11 : Piece Q3Hist.b65536x11 := fuse (by decide) (by decide) w65536x10 w66560x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w67584x10 : Piece Q3Hist.b67584x10 := by
  refine piece (by decide) (by decide) Q3Hist.b67584x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w68608x10 : Piece Q3Hist.b68608x10 := by
  refine piece (by decide) (by decide) Q3Hist.b68608x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w67584x11 : Piece Q3Hist.b67584x11 := fuse (by decide) (by decide) w67584x10 w68608x10
noncomputable def w65536x12 : Piece Q3Hist.b65536x12 := fuse (by decide) (by decide) w65536x11 w67584x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w69632x10 : Piece Q3Hist.b69632x10 := by
  refine piece (by decide) (by decide) Q3Hist.b69632x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w70656x10 : Piece Q3Hist.b70656x10 := by
  refine piece (by decide) (by decide) Q3Hist.b70656x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w69632x11 : Piece Q3Hist.b69632x11 := fuse (by decide) (by decide) w69632x10 w70656x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w71680x10 : Piece Q3Hist.b71680x10 := by
  refine piece (by decide) (by decide) Q3Hist.b71680x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w72704x10 : Piece Q3Hist.b72704x10 := by
  refine piece (by decide) (by decide) Q3Hist.b72704x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w71680x11 : Piece Q3Hist.b71680x11 := fuse (by decide) (by decide) w71680x10 w72704x10
noncomputable def w69632x12 : Piece Q3Hist.b69632x12 := fuse (by decide) (by decide) w69632x11 w71680x11
noncomputable def w65536x13 : Piece Q3Hist.b65536x13 := fuse (by decide) (by decide) w65536x12 w69632x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w73728x10 : Piece Q3Hist.b73728x10 := by
  refine piece (by decide) (by decide) Q3Hist.b73728x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w74752x10 : Piece Q3Hist.b74752x10 := by
  refine piece (by decide) (by decide) Q3Hist.b74752x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w73728x11 : Piece Q3Hist.b73728x11 := fuse (by decide) (by decide) w73728x10 w74752x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w75776x10 : Piece Q3Hist.b75776x10 := by
  refine piece (by decide) (by decide) Q3Hist.b75776x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w76800x10 : Piece Q3Hist.b76800x10 := by
  refine piece (by decide) (by decide) Q3Hist.b76800x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w75776x11 : Piece Q3Hist.b75776x11 := fuse (by decide) (by decide) w75776x10 w76800x10
noncomputable def w73728x12 : Piece Q3Hist.b73728x12 := fuse (by decide) (by decide) w73728x11 w75776x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w77824x10 : Piece Q3Hist.b77824x10 := by
  refine piece (by decide) (by decide) Q3Hist.b77824x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w78848x10 : Piece Q3Hist.b78848x10 := by
  refine piece (by decide) (by decide) Q3Hist.b78848x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w77824x11 : Piece Q3Hist.b77824x11 := fuse (by decide) (by decide) w77824x10 w78848x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w79872x10 : Piece Q3Hist.b79872x10 := by
  refine piece (by decide) (by decide) Q3Hist.b79872x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w80896x10 : Piece Q3Hist.b80896x10 := by
  refine piece (by decide) (by decide) Q3Hist.b80896x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w79872x11 : Piece Q3Hist.b79872x11 := fuse (by decide) (by decide) w79872x10 w80896x10
noncomputable def w77824x12 : Piece Q3Hist.b77824x12 := fuse (by decide) (by decide) w77824x11 w79872x11
noncomputable def w73728x13 : Piece Q3Hist.b73728x13 := fuse (by decide) (by decide) w73728x12 w77824x12
noncomputable def w65536x14 : Piece Q3Hist.b65536x14 := fuse (by decide) (by decide) w65536x13 w73728x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w81920x10 : Piece Q3Hist.b81920x10 := by
  refine piece (by decide) (by decide) Q3Hist.b81920x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w82944x10 : Piece Q3Hist.b82944x10 := by
  refine piece (by decide) (by decide) Q3Hist.b82944x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w81920x11 : Piece Q3Hist.b81920x11 := fuse (by decide) (by decide) w81920x10 w82944x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w83968x10 : Piece Q3Hist.b83968x10 := by
  refine piece (by decide) (by decide) Q3Hist.b83968x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w84992x10 : Piece Q3Hist.b84992x10 := by
  refine piece (by decide) (by decide) Q3Hist.b84992x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w83968x11 : Piece Q3Hist.b83968x11 := fuse (by decide) (by decide) w83968x10 w84992x10
noncomputable def w81920x12 : Piece Q3Hist.b81920x12 := fuse (by decide) (by decide) w81920x11 w83968x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w86016x10 : Piece Q3Hist.b86016x10 := by
  refine piece (by decide) (by decide) Q3Hist.b86016x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w87040x10 : Piece Q3Hist.b87040x10 := by
  refine piece (by decide) (by decide) Q3Hist.b87040x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w86016x11 : Piece Q3Hist.b86016x11 := fuse (by decide) (by decide) w86016x10 w87040x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w88064x10 : Piece Q3Hist.b88064x10 := by
  refine piece (by decide) (by decide) Q3Hist.b88064x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w89088x10 : Piece Q3Hist.b89088x10 := by
  refine piece (by decide) (by decide) Q3Hist.b89088x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w88064x11 : Piece Q3Hist.b88064x11 := fuse (by decide) (by decide) w88064x10 w89088x10
noncomputable def w86016x12 : Piece Q3Hist.b86016x12 := fuse (by decide) (by decide) w86016x11 w88064x11
noncomputable def w81920x13 : Piece Q3Hist.b81920x13 := fuse (by decide) (by decide) w81920x12 w86016x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w90112x10 : Piece Q3Hist.b90112x10 := by
  refine piece (by decide) (by decide) Q3Hist.b90112x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w91136x10 : Piece Q3Hist.b91136x10 := by
  refine piece (by decide) (by decide) Q3Hist.b91136x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w90112x11 : Piece Q3Hist.b90112x11 := fuse (by decide) (by decide) w90112x10 w91136x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w92160x10 : Piece Q3Hist.b92160x10 := by
  refine piece (by decide) (by decide) Q3Hist.b92160x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w93184x10 : Piece Q3Hist.b93184x10 := by
  refine piece (by decide) (by decide) Q3Hist.b93184x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w92160x11 : Piece Q3Hist.b92160x11 := fuse (by decide) (by decide) w92160x10 w93184x10
noncomputable def w90112x12 : Piece Q3Hist.b90112x12 := fuse (by decide) (by decide) w90112x11 w92160x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w94208x10 : Piece Q3Hist.b94208x10 := by
  refine piece (by decide) (by decide) Q3Hist.b94208x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w95232x10 : Piece Q3Hist.b95232x10 := by
  refine piece (by decide) (by decide) Q3Hist.b95232x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w94208x11 : Piece Q3Hist.b94208x11 := fuse (by decide) (by decide) w94208x10 w95232x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w96256x10 : Piece Q3Hist.b96256x10 := by
  refine piece (by decide) (by decide) Q3Hist.b96256x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w97280x10 : Piece Q3Hist.b97280x10 := by
  refine piece (by decide) (by decide) Q3Hist.b97280x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w96256x11 : Piece Q3Hist.b96256x11 := fuse (by decide) (by decide) w96256x10 w97280x10
noncomputable def w94208x12 : Piece Q3Hist.b94208x12 := fuse (by decide) (by decide) w94208x11 w96256x11
noncomputable def w90112x13 : Piece Q3Hist.b90112x13 := fuse (by decide) (by decide) w90112x12 w94208x12
noncomputable def w81920x14 : Piece Q3Hist.b81920x14 := fuse (by decide) (by decide) w81920x13 w90112x13
noncomputable def base2 : Piece Q3Hist.b65536x15 := fuse (by decide) (by decide) w65536x14 w81920x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w98304x10 : Piece Q3Hist.b98304x10 := by
  refine piece (by decide) (by decide) Q3Hist.b98304x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w99328x10 : Piece Q3Hist.b99328x10 := by
  refine piece (by decide) (by decide) Q3Hist.b99328x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w98304x11 : Piece Q3Hist.b98304x11 := fuse (by decide) (by decide) w98304x10 w99328x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w100352x10 : Piece Q3Hist.b100352x10 := by
  refine piece (by decide) (by decide) Q3Hist.b100352x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w101376x10 : Piece Q3Hist.b101376x10 := by
  refine piece (by decide) (by decide) Q3Hist.b101376x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w100352x11 : Piece Q3Hist.b100352x11 := fuse (by decide) (by decide) w100352x10 w101376x10
noncomputable def w98304x12 : Piece Q3Hist.b98304x12 := fuse (by decide) (by decide) w98304x11 w100352x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w102400x10 : Piece Q3Hist.b102400x10 := by
  refine piece (by decide) (by decide) Q3Hist.b102400x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w103424x10 : Piece Q3Hist.b103424x10 := by
  refine piece (by decide) (by decide) Q3Hist.b103424x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w102400x11 : Piece Q3Hist.b102400x11 := fuse (by decide) (by decide) w102400x10 w103424x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w104448x10 : Piece Q3Hist.b104448x10 := by
  refine piece (by decide) (by decide) Q3Hist.b104448x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w105472x10 : Piece Q3Hist.b105472x10 := by
  refine piece (by decide) (by decide) Q3Hist.b105472x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w104448x11 : Piece Q3Hist.b104448x11 := fuse (by decide) (by decide) w104448x10 w105472x10
noncomputable def w102400x12 : Piece Q3Hist.b102400x12 := fuse (by decide) (by decide) w102400x11 w104448x11
noncomputable def w98304x13 : Piece Q3Hist.b98304x13 := fuse (by decide) (by decide) w98304x12 w102400x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w106496x10 : Piece Q3Hist.b106496x10 := by
  refine piece (by decide) (by decide) Q3Hist.b106496x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w107520x10 : Piece Q3Hist.b107520x10 := by
  refine piece (by decide) (by decide) Q3Hist.b107520x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w106496x11 : Piece Q3Hist.b106496x11 := fuse (by decide) (by decide) w106496x10 w107520x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w108544x10 : Piece Q3Hist.b108544x10 := by
  refine piece (by decide) (by decide) Q3Hist.b108544x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w109568x10 : Piece Q3Hist.b109568x10 := by
  refine piece (by decide) (by decide) Q3Hist.b109568x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w108544x11 : Piece Q3Hist.b108544x11 := fuse (by decide) (by decide) w108544x10 w109568x10
noncomputable def w106496x12 : Piece Q3Hist.b106496x12 := fuse (by decide) (by decide) w106496x11 w108544x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w110592x10 : Piece Q3Hist.b110592x10 := by
  refine piece (by decide) (by decide) Q3Hist.b110592x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w111616x10 : Piece Q3Hist.b111616x10 := by
  refine piece (by decide) (by decide) Q3Hist.b111616x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w110592x11 : Piece Q3Hist.b110592x11 := fuse (by decide) (by decide) w110592x10 w111616x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w112640x10 : Piece Q3Hist.b112640x10 := by
  refine piece (by decide) (by decide) Q3Hist.b112640x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w113664x10 : Piece Q3Hist.b113664x10 := by
  refine piece (by decide) (by decide) Q3Hist.b113664x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w112640x11 : Piece Q3Hist.b112640x11 := fuse (by decide) (by decide) w112640x10 w113664x10
noncomputable def w110592x12 : Piece Q3Hist.b110592x12 := fuse (by decide) (by decide) w110592x11 w112640x11
noncomputable def w106496x13 : Piece Q3Hist.b106496x13 := fuse (by decide) (by decide) w106496x12 w110592x12
noncomputable def w98304x14 : Piece Q3Hist.b98304x14 := fuse (by decide) (by decide) w98304x13 w106496x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w114688x10 : Piece Q3Hist.b114688x10 := by
  refine piece (by decide) (by decide) Q3Hist.b114688x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w115712x10 : Piece Q3Hist.b115712x10 := by
  refine piece (by decide) (by decide) Q3Hist.b115712x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w114688x11 : Piece Q3Hist.b114688x11 := fuse (by decide) (by decide) w114688x10 w115712x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w116736x10 : Piece Q3Hist.b116736x10 := by
  refine piece (by decide) (by decide) Q3Hist.b116736x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w117760x10 : Piece Q3Hist.b117760x10 := by
  refine piece (by decide) (by decide) Q3Hist.b117760x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w116736x11 : Piece Q3Hist.b116736x11 := fuse (by decide) (by decide) w116736x10 w117760x10
noncomputable def w114688x12 : Piece Q3Hist.b114688x12 := fuse (by decide) (by decide) w114688x11 w116736x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w118784x10 : Piece Q3Hist.b118784x10 := by
  refine piece (by decide) (by decide) Q3Hist.b118784x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w119808x10 : Piece Q3Hist.b119808x10 := by
  refine piece (by decide) (by decide) Q3Hist.b119808x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w118784x11 : Piece Q3Hist.b118784x11 := fuse (by decide) (by decide) w118784x10 w119808x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w120832x10 : Piece Q3Hist.b120832x10 := by
  refine piece (by decide) (by decide) Q3Hist.b120832x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w121856x10 : Piece Q3Hist.b121856x10 := by
  refine piece (by decide) (by decide) Q3Hist.b121856x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w120832x11 : Piece Q3Hist.b120832x11 := fuse (by decide) (by decide) w120832x10 w121856x10
noncomputable def w118784x12 : Piece Q3Hist.b118784x12 := fuse (by decide) (by decide) w118784x11 w120832x11
noncomputable def w114688x13 : Piece Q3Hist.b114688x13 := fuse (by decide) (by decide) w114688x12 w118784x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w122880x10 : Piece Q3Hist.b122880x10 := by
  refine piece (by decide) (by decide) Q3Hist.b122880x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w123904x10 : Piece Q3Hist.b123904x10 := by
  refine piece (by decide) (by decide) Q3Hist.b123904x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w122880x11 : Piece Q3Hist.b122880x11 := fuse (by decide) (by decide) w122880x10 w123904x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w124928x10 : Piece Q3Hist.b124928x10 := by
  refine piece (by decide) (by decide) Q3Hist.b124928x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w125952x10 : Piece Q3Hist.b125952x10 := by
  refine piece (by decide) (by decide) Q3Hist.b125952x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w124928x11 : Piece Q3Hist.b124928x11 := fuse (by decide) (by decide) w124928x10 w125952x10
noncomputable def w122880x12 : Piece Q3Hist.b122880x12 := fuse (by decide) (by decide) w122880x11 w124928x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w126976x10 : Piece Q3Hist.b126976x10 := by
  refine piece (by decide) (by decide) Q3Hist.b126976x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w128000x10 : Piece Q3Hist.b128000x10 := by
  refine piece (by decide) (by decide) Q3Hist.b128000x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w126976x11 : Piece Q3Hist.b126976x11 := fuse (by decide) (by decide) w126976x10 w128000x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w129024x10 : Piece Q3Hist.b129024x10 := by
  refine piece (by decide) (by decide) Q3Hist.b129024x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w130048x10 : Piece Q3Hist.b130048x10 := by
  refine piece (by decide) (by decide) Q3Hist.b130048x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w129024x11 : Piece Q3Hist.b129024x11 := fuse (by decide) (by decide) w129024x10 w130048x10
noncomputable def w126976x12 : Piece Q3Hist.b126976x12 := fuse (by decide) (by decide) w126976x11 w129024x11
noncomputable def w122880x13 : Piece Q3Hist.b122880x13 := fuse (by decide) (by decide) w122880x12 w126976x12
noncomputable def w114688x14 : Piece Q3Hist.b114688x14 := fuse (by decide) (by decide) w114688x13 w122880x13
noncomputable def base3 : Piece Q3Hist.b98304x15 := fuse (by decide) (by decide) w98304x14 w114688x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w131072x10 : Piece Q3Hist.b131072x10 := by
  refine piece (by decide) (by decide) Q3Hist.b131072x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w132096x10 : Piece Q3Hist.b132096x10 := by
  refine piece (by decide) (by decide) Q3Hist.b132096x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w131072x11 : Piece Q3Hist.b131072x11 := fuse (by decide) (by decide) w131072x10 w132096x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w133120x10 : Piece Q3Hist.b133120x10 := by
  refine piece (by decide) (by decide) Q3Hist.b133120x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w134144x10 : Piece Q3Hist.b134144x10 := by
  refine piece (by decide) (by decide) Q3Hist.b134144x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w133120x11 : Piece Q3Hist.b133120x11 := fuse (by decide) (by decide) w133120x10 w134144x10
noncomputable def w131072x12 : Piece Q3Hist.b131072x12 := fuse (by decide) (by decide) w131072x11 w133120x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w135168x10 : Piece Q3Hist.b135168x10 := by
  refine piece (by decide) (by decide) Q3Hist.b135168x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w136192x10 : Piece Q3Hist.b136192x10 := by
  refine piece (by decide) (by decide) Q3Hist.b136192x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w135168x11 : Piece Q3Hist.b135168x11 := fuse (by decide) (by decide) w135168x10 w136192x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w137216x10 : Piece Q3Hist.b137216x10 := by
  refine piece (by decide) (by decide) Q3Hist.b137216x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w138240x10 : Piece Q3Hist.b138240x10 := by
  refine piece (by decide) (by decide) Q3Hist.b138240x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w137216x11 : Piece Q3Hist.b137216x11 := fuse (by decide) (by decide) w137216x10 w138240x10
noncomputable def w135168x12 : Piece Q3Hist.b135168x12 := fuse (by decide) (by decide) w135168x11 w137216x11
noncomputable def w131072x13 : Piece Q3Hist.b131072x13 := fuse (by decide) (by decide) w131072x12 w135168x12
noncomputable def w139264x13 := blank (q:=3) (d:=13) (t:=139264) (by decide) (by decide) (by decide)
noncomputable def w131072x14 : Piece Q3Hist.b131072x14 := fuse (by decide) (by decide) w131072x13 w139264x13
noncomputable def w147456x14 := blank (q:=3) (d:=14) (t:=147456) (by decide) (by decide) (by decide)
noncomputable def base4 : Piece Q3Hist.b131072x15 := fuse (by decide) (by decide) w131072x14 w147456x14

noncomputable def past5 : PrimeHist.Block 3 15 163840 := PrimeHist.empty (by decide)
noncomputable def past6 : PrimeHist.Block 3 15 196608 := PrimeHist.empty (by decide)

noncomputable def first : ℕ → ℕ
  | 0 => base0.val
  | 1 => base1.val
  | 2 => base2.val
  | 3 => base3.val
  | 4 => base4.val
  | 5 => 0
  | 6 => 0
  | _ => 0

noncomputable def row1 : Row 3 1 8388608 7 :=
  initial (q := 3) (d := 15) (m := 7) (by decide) (by decide) first (by
    intro i hi
    interval_cases i
    · exact ⟨Q3Hist.b0x15, base0.correct⟩
    · exact ⟨Q3Hist.b32768x15, base1.correct⟩
    · exact ⟨Q3Hist.b65536x15, base2.correct⟩
    · exact ⟨Q3Hist.b98304x15, base3.correct⟩
    · exact ⟨Q3Hist.b131072x15, base4.correct⟩
    · exact ⟨past5, (baseWord_empty (d:=15) (q:=3) (t:=163840) (by decide) (by decide) (by decide)).symm⟩
    · exact ⟨past6, (baseWord_empty (d:=15) (q:=3) (t:=196608) (by decide) (by decide) (by decide)).symm⟩
  ) room

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v0 : {v : ℕ // v = Nat.mul (nextData row1 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v1 : {v : ℕ // v = Nat.mul (nextData row1 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v2 : {v : ℕ // v = Nat.mul (nextData row1 row1 2) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v3 : {v : ℕ // v = Nat.mul (nextData row1 row1 3) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v4 : {v : ℕ // v = Nat.mul (nextData row1 row1 4) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v5 : {v : ℕ // v = Nat.mul (nextData row1 row1 5) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val2 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row1 row1 i) 1}
  | 0 => u2v0
  | 1 => u2v1
  | 2 => u2v2
  | 3 => u2v3
  | 4 => u2v4
  | 5 => u2v5
  | i => remember (nextData row1 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row2 : Row 3 2 8388608 7 :=
  cachedNext row1 row1 room val2 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v0 : {v : ℕ // v = Nat.mul (nextData row2 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v1 : {v : ℕ // v = Nat.mul (nextData row2 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v2 : {v : ℕ // v = Nat.mul (nextData row2 row1 2) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v3 : {v : ℕ // v = Nat.mul (nextData row2 row1 3) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v4 : {v : ℕ // v = Nat.mul (nextData row2 row1 4) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val3 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row2 row1 i) 1}
  | 0 => u3v0
  | 1 => u3v1
  | 2 => u3v2
  | 3 => u3v3
  | 4 => u3v4
  | i => remember (nextData row2 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row3 : Row 3 3 8388608 7 :=
  cachedNext row2 row1 room val3 (by decide +kernel)

end AP3361.Q3Scalar
