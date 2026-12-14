import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q5Hist

namespace AP3361.Q5Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem room : span 5 1 ≤ 8388608*4 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w0x10 : Piece Q5Hist.b0x10 := by
  refine piece (by decide) (by decide) Q5Hist.b0x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1024x10 : Piece Q5Hist.b1024x10 := by
  refine piece (by decide) (by decide) Q5Hist.b1024x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w0x11 : Piece Q5Hist.b0x11 := fuse (by decide) (by decide) w0x10 w1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2048x10 : Piece Q5Hist.b2048x10 := by
  refine piece (by decide) (by decide) Q5Hist.b2048x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3072x10 : Piece Q5Hist.b3072x10 := by
  refine piece (by decide) (by decide) Q5Hist.b3072x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2048x11 : Piece Q5Hist.b2048x11 := fuse (by decide) (by decide) w2048x10 w3072x10
noncomputable def w0x12 : Piece Q5Hist.b0x12 := fuse (by decide) (by decide) w0x11 w2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4096x10 : Piece Q5Hist.b4096x10 := by
  refine piece (by decide) (by decide) Q5Hist.b4096x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5120x10 : Piece Q5Hist.b5120x10 := by
  refine piece (by decide) (by decide) Q5Hist.b5120x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4096x11 : Piece Q5Hist.b4096x11 := fuse (by decide) (by decide) w4096x10 w5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6144x10 : Piece Q5Hist.b6144x10 := by
  refine piece (by decide) (by decide) Q5Hist.b6144x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7168x10 : Piece Q5Hist.b7168x10 := by
  refine piece (by decide) (by decide) Q5Hist.b7168x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6144x11 : Piece Q5Hist.b6144x11 := fuse (by decide) (by decide) w6144x10 w7168x10
noncomputable def w4096x12 : Piece Q5Hist.b4096x12 := fuse (by decide) (by decide) w4096x11 w6144x11
noncomputable def w0x13 : Piece Q5Hist.b0x13 := fuse (by decide) (by decide) w0x12 w4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8192x10 : Piece Q5Hist.b8192x10 := by
  refine piece (by decide) (by decide) Q5Hist.b8192x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9216x10 : Piece Q5Hist.b9216x10 := by
  refine piece (by decide) (by decide) Q5Hist.b9216x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8192x11 : Piece Q5Hist.b8192x11 := fuse (by decide) (by decide) w8192x10 w9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10240x10 : Piece Q5Hist.b10240x10 := by
  refine piece (by decide) (by decide) Q5Hist.b10240x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11264x10 : Piece Q5Hist.b11264x10 := by
  refine piece (by decide) (by decide) Q5Hist.b11264x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w10240x11 : Piece Q5Hist.b10240x11 := fuse (by decide) (by decide) w10240x10 w11264x10
noncomputable def w8192x12 : Piece Q5Hist.b8192x12 := fuse (by decide) (by decide) w8192x11 w10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12288x10 : Piece Q5Hist.b12288x10 := by
  refine piece (by decide) (by decide) Q5Hist.b12288x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13312x10 : Piece Q5Hist.b13312x10 := by
  refine piece (by decide) (by decide) Q5Hist.b13312x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w12288x11 : Piece Q5Hist.b12288x11 := fuse (by decide) (by decide) w12288x10 w13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14336x10 : Piece Q5Hist.b14336x10 := by
  refine piece (by decide) (by decide) Q5Hist.b14336x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15360x10 : Piece Q5Hist.b15360x10 := by
  refine piece (by decide) (by decide) Q5Hist.b15360x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w14336x11 : Piece Q5Hist.b14336x11 := fuse (by decide) (by decide) w14336x10 w15360x10
noncomputable def w12288x12 : Piece Q5Hist.b12288x12 := fuse (by decide) (by decide) w12288x11 w14336x11
noncomputable def w8192x13 : Piece Q5Hist.b8192x13 := fuse (by decide) (by decide) w8192x12 w12288x12
noncomputable def w0x14 : Piece Q5Hist.b0x14 := fuse (by decide) (by decide) w0x13 w8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16384x10 : Piece Q5Hist.b16384x10 := by
  refine piece (by decide) (by decide) Q5Hist.b16384x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w17408x10 : Piece Q5Hist.b17408x10 := by
  refine piece (by decide) (by decide) Q5Hist.b17408x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w16384x11 : Piece Q5Hist.b16384x11 := fuse (by decide) (by decide) w16384x10 w17408x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w18432x10 : Piece Q5Hist.b18432x10 := by
  refine piece (by decide) (by decide) Q5Hist.b18432x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w19456x10 : Piece Q5Hist.b19456x10 := by
  refine piece (by decide) (by decide) Q5Hist.b19456x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w18432x11 : Piece Q5Hist.b18432x11 := fuse (by decide) (by decide) w18432x10 w19456x10
noncomputable def w16384x12 : Piece Q5Hist.b16384x12 := fuse (by decide) (by decide) w16384x11 w18432x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w20480x10 : Piece Q5Hist.b20480x10 := by
  refine piece (by decide) (by decide) Q5Hist.b20480x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w21504x10 : Piece Q5Hist.b21504x10 := by
  refine piece (by decide) (by decide) Q5Hist.b21504x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w20480x11 : Piece Q5Hist.b20480x11 := fuse (by decide) (by decide) w20480x10 w21504x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w22528x10 : Piece Q5Hist.b22528x10 := by
  refine piece (by decide) (by decide) Q5Hist.b22528x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w23552x10 : Piece Q5Hist.b23552x10 := by
  refine piece (by decide) (by decide) Q5Hist.b23552x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w22528x11 : Piece Q5Hist.b22528x11 := fuse (by decide) (by decide) w22528x10 w23552x10
noncomputable def w20480x12 : Piece Q5Hist.b20480x12 := fuse (by decide) (by decide) w20480x11 w22528x11
noncomputable def w16384x13 : Piece Q5Hist.b16384x13 := fuse (by decide) (by decide) w16384x12 w20480x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w24576x10 : Piece Q5Hist.b24576x10 := by
  refine piece (by decide) (by decide) Q5Hist.b24576x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w25600x10 : Piece Q5Hist.b25600x10 := by
  refine piece (by decide) (by decide) Q5Hist.b25600x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w24576x11 : Piece Q5Hist.b24576x11 := fuse (by decide) (by decide) w24576x10 w25600x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w26624x10 : Piece Q5Hist.b26624x10 := by
  refine piece (by decide) (by decide) Q5Hist.b26624x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w27648x10 : Piece Q5Hist.b27648x10 := by
  refine piece (by decide) (by decide) Q5Hist.b27648x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w26624x11 : Piece Q5Hist.b26624x11 := fuse (by decide) (by decide) w26624x10 w27648x10
noncomputable def w24576x12 : Piece Q5Hist.b24576x12 := fuse (by decide) (by decide) w24576x11 w26624x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w28672x10 : Piece Q5Hist.b28672x10 := by
  refine piece (by decide) (by decide) Q5Hist.b28672x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w29696x10 : Piece Q5Hist.b29696x10 := by
  refine piece (by decide) (by decide) Q5Hist.b29696x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w28672x11 : Piece Q5Hist.b28672x11 := fuse (by decide) (by decide) w28672x10 w29696x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w30720x10 : Piece Q5Hist.b30720x10 := by
  refine piece (by decide) (by decide) Q5Hist.b30720x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w31744x10 : Piece Q5Hist.b31744x10 := by
  refine piece (by decide) (by decide) Q5Hist.b31744x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w30720x11 : Piece Q5Hist.b30720x11 := fuse (by decide) (by decide) w30720x10 w31744x10
noncomputable def w28672x12 : Piece Q5Hist.b28672x12 := fuse (by decide) (by decide) w28672x11 w30720x11
noncomputable def w24576x13 : Piece Q5Hist.b24576x13 := fuse (by decide) (by decide) w24576x12 w28672x12
noncomputable def w16384x14 : Piece Q5Hist.b16384x14 := fuse (by decide) (by decide) w16384x13 w24576x13
noncomputable def base0 : Piece Q5Hist.b0x15 := fuse (by decide) (by decide) w0x14 w16384x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w32768x10 : Piece Q5Hist.b32768x10 := by
  refine piece (by decide) (by decide) Q5Hist.b32768x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w33792x10 : Piece Q5Hist.b33792x10 := by
  refine piece (by decide) (by decide) Q5Hist.b33792x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w32768x11 : Piece Q5Hist.b32768x11 := fuse (by decide) (by decide) w32768x10 w33792x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w34816x10 : Piece Q5Hist.b34816x10 := by
  refine piece (by decide) (by decide) Q5Hist.b34816x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w35840x10 : Piece Q5Hist.b35840x10 := by
  refine piece (by decide) (by decide) Q5Hist.b35840x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w34816x11 : Piece Q5Hist.b34816x11 := fuse (by decide) (by decide) w34816x10 w35840x10
noncomputable def w32768x12 : Piece Q5Hist.b32768x12 := fuse (by decide) (by decide) w32768x11 w34816x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w36864x10 : Piece Q5Hist.b36864x10 := by
  refine piece (by decide) (by decide) Q5Hist.b36864x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w37888x10 : Piece Q5Hist.b37888x10 := by
  refine piece (by decide) (by decide) Q5Hist.b37888x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w36864x11 : Piece Q5Hist.b36864x11 := fuse (by decide) (by decide) w36864x10 w37888x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w38912x10 : Piece Q5Hist.b38912x10 := by
  refine piece (by decide) (by decide) Q5Hist.b38912x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w39936x10 : Piece Q5Hist.b39936x10 := by
  refine piece (by decide) (by decide) Q5Hist.b39936x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w38912x11 : Piece Q5Hist.b38912x11 := fuse (by decide) (by decide) w38912x10 w39936x10
noncomputable def w36864x12 : Piece Q5Hist.b36864x12 := fuse (by decide) (by decide) w36864x11 w38912x11
noncomputable def w32768x13 : Piece Q5Hist.b32768x13 := fuse (by decide) (by decide) w32768x12 w36864x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w40960x10 : Piece Q5Hist.b40960x10 := by
  refine piece (by decide) (by decide) Q5Hist.b40960x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w41984x10 : Piece Q5Hist.b41984x10 := by
  refine piece (by decide) (by decide) Q5Hist.b41984x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w40960x11 : Piece Q5Hist.b40960x11 := fuse (by decide) (by decide) w40960x10 w41984x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w43008x10 : Piece Q5Hist.b43008x10 := by
  refine piece (by decide) (by decide) Q5Hist.b43008x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w44032x10 : Piece Q5Hist.b44032x10 := by
  refine piece (by decide) (by decide) Q5Hist.b44032x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w43008x11 : Piece Q5Hist.b43008x11 := fuse (by decide) (by decide) w43008x10 w44032x10
noncomputable def w40960x12 : Piece Q5Hist.b40960x12 := fuse (by decide) (by decide) w40960x11 w43008x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w45056x10 : Piece Q5Hist.b45056x10 := by
  refine piece (by decide) (by decide) Q5Hist.b45056x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w46080x10 : Piece Q5Hist.b46080x10 := by
  refine piece (by decide) (by decide) Q5Hist.b46080x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w45056x11 : Piece Q5Hist.b45056x11 := fuse (by decide) (by decide) w45056x10 w46080x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w47104x10 : Piece Q5Hist.b47104x10 := by
  refine piece (by decide) (by decide) Q5Hist.b47104x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w48128x10 : Piece Q5Hist.b48128x10 := by
  refine piece (by decide) (by decide) Q5Hist.b48128x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w47104x11 : Piece Q5Hist.b47104x11 := fuse (by decide) (by decide) w47104x10 w48128x10
noncomputable def w45056x12 : Piece Q5Hist.b45056x12 := fuse (by decide) (by decide) w45056x11 w47104x11
noncomputable def w40960x13 : Piece Q5Hist.b40960x13 := fuse (by decide) (by decide) w40960x12 w45056x12
noncomputable def w32768x14 : Piece Q5Hist.b32768x14 := fuse (by decide) (by decide) w32768x13 w40960x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w49152x10 : Piece Q5Hist.b49152x10 := by
  refine piece (by decide) (by decide) Q5Hist.b49152x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w50176x10 : Piece Q5Hist.b50176x10 := by
  refine piece (by decide) (by decide) Q5Hist.b50176x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w49152x11 : Piece Q5Hist.b49152x11 := fuse (by decide) (by decide) w49152x10 w50176x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w51200x10 : Piece Q5Hist.b51200x10 := by
  refine piece (by decide) (by decide) Q5Hist.b51200x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w52224x10 : Piece Q5Hist.b52224x10 := by
  refine piece (by decide) (by decide) Q5Hist.b52224x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w51200x11 : Piece Q5Hist.b51200x11 := fuse (by decide) (by decide) w51200x10 w52224x10
noncomputable def w49152x12 : Piece Q5Hist.b49152x12 := fuse (by decide) (by decide) w49152x11 w51200x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w53248x10 : Piece Q5Hist.b53248x10 := by
  refine piece (by decide) (by decide) Q5Hist.b53248x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w54272x10 : Piece Q5Hist.b54272x10 := by
  refine piece (by decide) (by decide) Q5Hist.b54272x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w53248x11 : Piece Q5Hist.b53248x11 := fuse (by decide) (by decide) w53248x10 w54272x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w55296x10 : Piece Q5Hist.b55296x10 := by
  refine piece (by decide) (by decide) Q5Hist.b55296x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w56320x10 : Piece Q5Hist.b56320x10 := by
  refine piece (by decide) (by decide) Q5Hist.b56320x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w55296x11 : Piece Q5Hist.b55296x11 := fuse (by decide) (by decide) w55296x10 w56320x10
noncomputable def w53248x12 : Piece Q5Hist.b53248x12 := fuse (by decide) (by decide) w53248x11 w55296x11
noncomputable def w49152x13 : Piece Q5Hist.b49152x13 := fuse (by decide) (by decide) w49152x12 w53248x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w57344x10 : Piece Q5Hist.b57344x10 := by
  refine piece (by decide) (by decide) Q5Hist.b57344x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w58368x10 : Piece Q5Hist.b58368x10 := by
  refine piece (by decide) (by decide) Q5Hist.b58368x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w57344x11 : Piece Q5Hist.b57344x11 := fuse (by decide) (by decide) w57344x10 w58368x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w59392x10 : Piece Q5Hist.b59392x10 := by
  refine piece (by decide) (by decide) Q5Hist.b59392x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w60416x10 : Piece Q5Hist.b60416x10 := by
  refine piece (by decide) (by decide) Q5Hist.b60416x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w59392x11 : Piece Q5Hist.b59392x11 := fuse (by decide) (by decide) w59392x10 w60416x10
noncomputable def w57344x12 : Piece Q5Hist.b57344x12 := fuse (by decide) (by decide) w57344x11 w59392x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w61440x10 : Piece Q5Hist.b61440x10 := by
  refine piece (by decide) (by decide) Q5Hist.b61440x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w62464x10 : Piece Q5Hist.b62464x10 := by
  refine piece (by decide) (by decide) Q5Hist.b62464x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w61440x11 : Piece Q5Hist.b61440x11 := fuse (by decide) (by decide) w61440x10 w62464x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w63488x10 : Piece Q5Hist.b63488x10 := by
  refine piece (by decide) (by decide) Q5Hist.b63488x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w64512x10 : Piece Q5Hist.b64512x10 := by
  refine piece (by decide) (by decide) Q5Hist.b64512x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w63488x11 : Piece Q5Hist.b63488x11 := fuse (by decide) (by decide) w63488x10 w64512x10
noncomputable def w61440x12 : Piece Q5Hist.b61440x12 := fuse (by decide) (by decide) w61440x11 w63488x11
noncomputable def w57344x13 : Piece Q5Hist.b57344x13 := fuse (by decide) (by decide) w57344x12 w61440x12
noncomputable def w49152x14 : Piece Q5Hist.b49152x14 := fuse (by decide) (by decide) w49152x13 w57344x13
noncomputable def base1 : Piece Q5Hist.b32768x15 := fuse (by decide) (by decide) w32768x14 w49152x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w65536x10 : Piece Q5Hist.b65536x10 := by
  refine piece (by decide) (by decide) Q5Hist.b65536x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w66560x10 : Piece Q5Hist.b66560x10 := by
  refine piece (by decide) (by decide) Q5Hist.b66560x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w65536x11 : Piece Q5Hist.b65536x11 := fuse (by decide) (by decide) w65536x10 w66560x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w67584x10 : Piece Q5Hist.b67584x10 := by
  refine piece (by decide) (by decide) Q5Hist.b67584x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w68608x10 : Piece Q5Hist.b68608x10 := by
  refine piece (by decide) (by decide) Q5Hist.b68608x10 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w67584x11 : Piece Q5Hist.b67584x11 := fuse (by decide) (by decide) w67584x10 w68608x10
noncomputable def w65536x12 : Piece Q5Hist.b65536x12 := fuse (by decide) (by decide) w65536x11 w67584x11
noncomputable def w69632x12 := blank (q:=5) (d:=12) (t:=69632) (by decide) (by decide) (by decide)
noncomputable def w65536x13 : Piece Q5Hist.b65536x13 := fuse (by decide) (by decide) w65536x12 w69632x12
noncomputable def w73728x13 := blank (q:=5) (d:=13) (t:=73728) (by decide) (by decide) (by decide)
noncomputable def w65536x14 : Piece Q5Hist.b65536x14 := fuse (by decide) (by decide) w65536x13 w73728x13
noncomputable def w81920x14 := blank (q:=5) (d:=14) (t:=81920) (by decide) (by decide) (by decide)
noncomputable def base2 : Piece Q5Hist.b65536x15 := fuse (by decide) (by decide) w65536x14 w81920x14

noncomputable def past3 : PrimeHist.Block 5 15 98304 := PrimeHist.empty (by decide)

noncomputable def first : ℕ → ℕ
  | 0 => base0.val
  | 1 => base1.val
  | 2 => base2.val
  | 3 => 0
  | _ => 0

noncomputable def row1 : Row 5 1 8388608 4 :=
  initial (q := 5) (d := 15) (m := 4) (by decide) (by decide) first (by
    intro i hi
    interval_cases i
    · exact ⟨Q5Hist.b0x15, base0.correct⟩
    · exact ⟨Q5Hist.b32768x15, base1.correct⟩
    · exact ⟨Q5Hist.b65536x15, base2.correct⟩
    · exact ⟨past3, (baseWord_empty (d:=15) (q:=5) (t:=98304) (by decide) (by decide) (by decide)).symm⟩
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

noncomputable def val2 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row1 row1 i) 1}
  | 0 => u2v0
  | 1 => u2v1
  | 2 => u2v2
  | i => remember (nextData row1 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row2 : Row 5 2 8388608 4 :=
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

noncomputable def val3 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row2 row1 i) 1}
  | 0 => u3v0
  | 1 => u3v1
  | 2 => u3v2
  | i => remember (nextData row2 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row3 : Row 5 3 8388608 4 :=
  cachedNext row2 row1 room val3 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v0 : {v : ℕ // v = Nat.mul (nextData row3 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v1 : {v : ℕ // v = Nat.mul (nextData row3 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val4 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row3 row1 i) 1}
  | 0 => u4v0
  | 1 => u4v1
  | i => remember (nextData row3 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row4 : Row 5 4 8388608 4 :=
  cachedNext row3 row1 room val4 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v0 : {v : ℕ // v = Nat.mul (nextData row4 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v1 : {v : ℕ // v = Nat.mul (nextData row4 row1 1) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val5 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row4 row1 i) 1}
  | 0 => u5v0
  | 1 => u5v1
  | i => remember (nextData row4 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row5 : Row 5 5 8388608 4 :=
  cachedNext row4 row1 room val5 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u6v0 : {v : ℕ // v = Nat.mul (nextData row5 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val6 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row5 row1 i) 1}
  | 0 => u6v0
  | i => remember (nextData row5 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row6 : Row 5 6 8388608 4 :=
  cachedNext row5 row1 room val6 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u7v0 : {v : ℕ // v = Nat.mul (nextData row6 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val7 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row6 row1 i) 1}
  | 0 => u7v0
  | i => remember (nextData row6 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row7 : Row 5 7 8388608 4 :=
  cachedNext row6 row1 room val7 (by decide +kernel)

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 5 k := by
  interval_cases k
  · exact row1.small
  · exact row2.small
  · exact row3.small
  · exact row4.small
  · exact row5.small
  · exact row6.small
  · exact row7.small

end AP3361.Q5Scalar
