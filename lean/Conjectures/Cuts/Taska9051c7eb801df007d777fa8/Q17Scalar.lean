import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q17Hist

section
namespace AP3361.Q17Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem room : span 17 1 ≤ 8388608*1 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w0x8 : Piece Q17Hist.b0x8 := by
  refine piece (by decide) (by decide) Q17Hist.b0x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w256x8 : Piece Q17Hist.b256x8 := by
  refine piece (by decide) (by decide) Q17Hist.b256x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w0x9 : Piece Q17Hist.b0x9 := fuse (by decide) (by decide) w0x8 w256x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w512x8 : Piece Q17Hist.b512x8 := by
  refine piece (by decide) (by decide) Q17Hist.b512x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w768x8 : Piece Q17Hist.b768x8 := by
  refine piece (by decide) (by decide) Q17Hist.b768x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w512x9 : Piece Q17Hist.b512x9 := fuse (by decide) (by decide) w512x8 w768x8
noncomputable def w0x10 : Piece Q17Hist.b0x10 := fuse (by decide) (by decide) w0x9 w512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1024x8 : Piece Q17Hist.b1024x8 := by
  refine piece (by decide) (by decide) Q17Hist.b1024x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1280x8 : Piece Q17Hist.b1280x8 := by
  refine piece (by decide) (by decide) Q17Hist.b1280x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1024x9 : Piece Q17Hist.b1024x9 := fuse (by decide) (by decide) w1024x8 w1280x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1536x8 : Piece Q17Hist.b1536x8 := by
  refine piece (by decide) (by decide) Q17Hist.b1536x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1792x8 : Piece Q17Hist.b1792x8 := by
  refine piece (by decide) (by decide) Q17Hist.b1792x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1536x9 : Piece Q17Hist.b1536x9 := fuse (by decide) (by decide) w1536x8 w1792x8
noncomputable def w1024x10 : Piece Q17Hist.b1024x10 := fuse (by decide) (by decide) w1024x9 w1536x9
noncomputable def w0x11 : Piece Q17Hist.b0x11 := fuse (by decide) (by decide) w0x10 w1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2048x8 : Piece Q17Hist.b2048x8 := by
  refine piece (by decide) (by decide) Q17Hist.b2048x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2304x8 : Piece Q17Hist.b2304x8 := by
  refine piece (by decide) (by decide) Q17Hist.b2304x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2048x9 : Piece Q17Hist.b2048x9 := fuse (by decide) (by decide) w2048x8 w2304x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2560x8 : Piece Q17Hist.b2560x8 := by
  refine piece (by decide) (by decide) Q17Hist.b2560x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2816x8 : Piece Q17Hist.b2816x8 := by
  refine piece (by decide) (by decide) Q17Hist.b2816x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2560x9 : Piece Q17Hist.b2560x9 := fuse (by decide) (by decide) w2560x8 w2816x8
noncomputable def w2048x10 : Piece Q17Hist.b2048x10 := fuse (by decide) (by decide) w2048x9 w2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3072x8 : Piece Q17Hist.b3072x8 := by
  refine piece (by decide) (by decide) Q17Hist.b3072x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3328x8 : Piece Q17Hist.b3328x8 := by
  refine piece (by decide) (by decide) Q17Hist.b3328x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3072x9 : Piece Q17Hist.b3072x9 := fuse (by decide) (by decide) w3072x8 w3328x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3584x8 : Piece Q17Hist.b3584x8 := by
  refine piece (by decide) (by decide) Q17Hist.b3584x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3840x8 : Piece Q17Hist.b3840x8 := by
  refine piece (by decide) (by decide) Q17Hist.b3840x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3584x9 : Piece Q17Hist.b3584x9 := fuse (by decide) (by decide) w3584x8 w3840x8
noncomputable def w3072x10 : Piece Q17Hist.b3072x10 := fuse (by decide) (by decide) w3072x9 w3584x9
noncomputable def w2048x11 : Piece Q17Hist.b2048x11 := fuse (by decide) (by decide) w2048x10 w3072x10
noncomputable def w0x12 : Piece Q17Hist.b0x12 := fuse (by decide) (by decide) w0x11 w2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4096x8 : Piece Q17Hist.b4096x8 := by
  refine piece (by decide) (by decide) Q17Hist.b4096x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4352x8 : Piece Q17Hist.b4352x8 := by
  refine piece (by decide) (by decide) Q17Hist.b4352x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4096x9 : Piece Q17Hist.b4096x9 := fuse (by decide) (by decide) w4096x8 w4352x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4608x8 : Piece Q17Hist.b4608x8 := by
  refine piece (by decide) (by decide) Q17Hist.b4608x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4864x8 : Piece Q17Hist.b4864x8 := by
  refine piece (by decide) (by decide) Q17Hist.b4864x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4608x9 : Piece Q17Hist.b4608x9 := fuse (by decide) (by decide) w4608x8 w4864x8
noncomputable def w4096x10 : Piece Q17Hist.b4096x10 := fuse (by decide) (by decide) w4096x9 w4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5120x8 : Piece Q17Hist.b5120x8 := by
  refine piece (by decide) (by decide) Q17Hist.b5120x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5376x8 : Piece Q17Hist.b5376x8 := by
  refine piece (by decide) (by decide) Q17Hist.b5376x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5120x9 : Piece Q17Hist.b5120x9 := fuse (by decide) (by decide) w5120x8 w5376x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5632x8 : Piece Q17Hist.b5632x8 := by
  refine piece (by decide) (by decide) Q17Hist.b5632x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5888x8 : Piece Q17Hist.b5888x8 := by
  refine piece (by decide) (by decide) Q17Hist.b5888x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5632x9 : Piece Q17Hist.b5632x9 := fuse (by decide) (by decide) w5632x8 w5888x8
noncomputable def w5120x10 : Piece Q17Hist.b5120x10 := fuse (by decide) (by decide) w5120x9 w5632x9
noncomputable def w4096x11 : Piece Q17Hist.b4096x11 := fuse (by decide) (by decide) w4096x10 w5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6144x8 : Piece Q17Hist.b6144x8 := by
  refine piece (by decide) (by decide) Q17Hist.b6144x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6400x8 : Piece Q17Hist.b6400x8 := by
  refine piece (by decide) (by decide) Q17Hist.b6400x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6144x9 : Piece Q17Hist.b6144x9 := fuse (by decide) (by decide) w6144x8 w6400x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6656x8 : Piece Q17Hist.b6656x8 := by
  refine piece (by decide) (by decide) Q17Hist.b6656x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6912x8 : Piece Q17Hist.b6912x8 := by
  refine piece (by decide) (by decide) Q17Hist.b6912x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6656x9 : Piece Q17Hist.b6656x9 := fuse (by decide) (by decide) w6656x8 w6912x8
noncomputable def w6144x10 : Piece Q17Hist.b6144x10 := fuse (by decide) (by decide) w6144x9 w6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7168x8 : Piece Q17Hist.b7168x8 := by
  refine piece (by decide) (by decide) Q17Hist.b7168x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7424x8 : Piece Q17Hist.b7424x8 := by
  refine piece (by decide) (by decide) Q17Hist.b7424x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7168x9 : Piece Q17Hist.b7168x9 := fuse (by decide) (by decide) w7168x8 w7424x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7680x8 : Piece Q17Hist.b7680x8 := by
  refine piece (by decide) (by decide) Q17Hist.b7680x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7936x8 : Piece Q17Hist.b7936x8 := by
  refine piece (by decide) (by decide) Q17Hist.b7936x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7680x9 : Piece Q17Hist.b7680x9 := fuse (by decide) (by decide) w7680x8 w7936x8
noncomputable def w7168x10 : Piece Q17Hist.b7168x10 := fuse (by decide) (by decide) w7168x9 w7680x9
noncomputable def w6144x11 : Piece Q17Hist.b6144x11 := fuse (by decide) (by decide) w6144x10 w7168x10
noncomputable def w4096x12 : Piece Q17Hist.b4096x12 := fuse (by decide) (by decide) w4096x11 w6144x11
noncomputable def w0x13 : Piece Q17Hist.b0x13 := fuse (by decide) (by decide) w0x12 w4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8192x8 : Piece Q17Hist.b8192x8 := by
  refine piece (by decide) (by decide) Q17Hist.b8192x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8448x8 : Piece Q17Hist.b8448x8 := by
  refine piece (by decide) (by decide) Q17Hist.b8448x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8192x9 : Piece Q17Hist.b8192x9 := fuse (by decide) (by decide) w8192x8 w8448x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8704x8 : Piece Q17Hist.b8704x8 := by
  refine piece (by decide) (by decide) Q17Hist.b8704x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8960x8 : Piece Q17Hist.b8960x8 := by
  refine piece (by decide) (by decide) Q17Hist.b8960x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8704x9 : Piece Q17Hist.b8704x9 := fuse (by decide) (by decide) w8704x8 w8960x8
noncomputable def w8192x10 : Piece Q17Hist.b8192x10 := fuse (by decide) (by decide) w8192x9 w8704x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9216x8 : Piece Q17Hist.b9216x8 := by
  refine piece (by decide) (by decide) Q17Hist.b9216x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9472x8 : Piece Q17Hist.b9472x8 := by
  refine piece (by decide) (by decide) Q17Hist.b9472x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w9216x9 : Piece Q17Hist.b9216x9 := fuse (by decide) (by decide) w9216x8 w9472x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9728x8 : Piece Q17Hist.b9728x8 := by
  refine piece (by decide) (by decide) Q17Hist.b9728x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9984x8 : Piece Q17Hist.b9984x8 := by
  refine piece (by decide) (by decide) Q17Hist.b9984x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w9728x9 : Piece Q17Hist.b9728x9 := fuse (by decide) (by decide) w9728x8 w9984x8
noncomputable def w9216x10 : Piece Q17Hist.b9216x10 := fuse (by decide) (by decide) w9216x9 w9728x9
noncomputable def w8192x11 : Piece Q17Hist.b8192x11 := fuse (by decide) (by decide) w8192x10 w9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10240x8 : Piece Q17Hist.b10240x8 := by
  refine piece (by decide) (by decide) Q17Hist.b10240x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10496x8 : Piece Q17Hist.b10496x8 := by
  refine piece (by decide) (by decide) Q17Hist.b10496x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w10240x9 : Piece Q17Hist.b10240x9 := fuse (by decide) (by decide) w10240x8 w10496x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10752x8 : Piece Q17Hist.b10752x8 := by
  refine piece (by decide) (by decide) Q17Hist.b10752x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11008x8 : Piece Q17Hist.b11008x8 := by
  refine piece (by decide) (by decide) Q17Hist.b11008x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w10752x9 : Piece Q17Hist.b10752x9 := fuse (by decide) (by decide) w10752x8 w11008x8
noncomputable def w10240x10 : Piece Q17Hist.b10240x10 := fuse (by decide) (by decide) w10240x9 w10752x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11264x8 : Piece Q17Hist.b11264x8 := by
  refine piece (by decide) (by decide) Q17Hist.b11264x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11520x8 : Piece Q17Hist.b11520x8 := by
  refine piece (by decide) (by decide) Q17Hist.b11520x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w11264x9 : Piece Q17Hist.b11264x9 := fuse (by decide) (by decide) w11264x8 w11520x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11776x8 : Piece Q17Hist.b11776x8 := by
  refine piece (by decide) (by decide) Q17Hist.b11776x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12032x8 : Piece Q17Hist.b12032x8 := by
  refine piece (by decide) (by decide) Q17Hist.b12032x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w11776x9 : Piece Q17Hist.b11776x9 := fuse (by decide) (by decide) w11776x8 w12032x8
noncomputable def w11264x10 : Piece Q17Hist.b11264x10 := fuse (by decide) (by decide) w11264x9 w11776x9
noncomputable def w10240x11 : Piece Q17Hist.b10240x11 := fuse (by decide) (by decide) w10240x10 w11264x10
noncomputable def w8192x12 : Piece Q17Hist.b8192x12 := fuse (by decide) (by decide) w8192x11 w10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12288x8 : Piece Q17Hist.b12288x8 := by
  refine piece (by decide) (by decide) Q17Hist.b12288x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12544x8 : Piece Q17Hist.b12544x8 := by
  refine piece (by decide) (by decide) Q17Hist.b12544x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w12288x9 : Piece Q17Hist.b12288x9 := fuse (by decide) (by decide) w12288x8 w12544x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12800x8 : Piece Q17Hist.b12800x8 := by
  refine piece (by decide) (by decide) Q17Hist.b12800x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13056x8 : Piece Q17Hist.b13056x8 := by
  refine piece (by decide) (by decide) Q17Hist.b13056x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w12800x9 : Piece Q17Hist.b12800x9 := fuse (by decide) (by decide) w12800x8 w13056x8
noncomputable def w12288x10 : Piece Q17Hist.b12288x10 := fuse (by decide) (by decide) w12288x9 w12800x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13312x8 : Piece Q17Hist.b13312x8 := by
  refine piece (by decide) (by decide) Q17Hist.b13312x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13568x8 : Piece Q17Hist.b13568x8 := by
  refine piece (by decide) (by decide) Q17Hist.b13568x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w13312x9 : Piece Q17Hist.b13312x9 := fuse (by decide) (by decide) w13312x8 w13568x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13824x8 : Piece Q17Hist.b13824x8 := by
  refine piece (by decide) (by decide) Q17Hist.b13824x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14080x8 : Piece Q17Hist.b14080x8 := by
  refine piece (by decide) (by decide) Q17Hist.b14080x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w13824x9 : Piece Q17Hist.b13824x9 := fuse (by decide) (by decide) w13824x8 w14080x8
noncomputable def w13312x10 : Piece Q17Hist.b13312x10 := fuse (by decide) (by decide) w13312x9 w13824x9
noncomputable def w12288x11 : Piece Q17Hist.b12288x11 := fuse (by decide) (by decide) w12288x10 w13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14336x8 : Piece Q17Hist.b14336x8 := by
  refine piece (by decide) (by decide) Q17Hist.b14336x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14592x8 : Piece Q17Hist.b14592x8 := by
  refine piece (by decide) (by decide) Q17Hist.b14592x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w14336x9 : Piece Q17Hist.b14336x9 := fuse (by decide) (by decide) w14336x8 w14592x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14848x8 : Piece Q17Hist.b14848x8 := by
  refine piece (by decide) (by decide) Q17Hist.b14848x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15104x8 : Piece Q17Hist.b15104x8 := by
  refine piece (by decide) (by decide) Q17Hist.b15104x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w14848x9 : Piece Q17Hist.b14848x9 := fuse (by decide) (by decide) w14848x8 w15104x8
noncomputable def w14336x10 : Piece Q17Hist.b14336x10 := fuse (by decide) (by decide) w14336x9 w14848x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15360x8 : Piece Q17Hist.b15360x8 := by
  refine piece (by decide) (by decide) Q17Hist.b15360x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15616x8 : Piece Q17Hist.b15616x8 := by
  refine piece (by decide) (by decide) Q17Hist.b15616x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w15360x9 : Piece Q17Hist.b15360x9 := fuse (by decide) (by decide) w15360x8 w15616x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15872x8 : Piece Q17Hist.b15872x8 := by
  refine piece (by decide) (by decide) Q17Hist.b15872x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16128x8 : Piece Q17Hist.b16128x8 := by
  refine piece (by decide) (by decide) Q17Hist.b16128x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w15872x9 : Piece Q17Hist.b15872x9 := fuse (by decide) (by decide) w15872x8 w16128x8
noncomputable def w15360x10 : Piece Q17Hist.b15360x10 := fuse (by decide) (by decide) w15360x9 w15872x9
noncomputable def w14336x11 : Piece Q17Hist.b14336x11 := fuse (by decide) (by decide) w14336x10 w15360x10
noncomputable def w12288x12 : Piece Q17Hist.b12288x12 := fuse (by decide) (by decide) w12288x11 w14336x11
noncomputable def w8192x13 : Piece Q17Hist.b8192x13 := fuse (by decide) (by decide) w8192x12 w12288x12
noncomputable def w0x14 : Piece Q17Hist.b0x14 := fuse (by decide) (by decide) w0x13 w8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16384x8 : Piece Q17Hist.b16384x8 := by
  refine piece (by decide) (by decide) Q17Hist.b16384x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16640x8 : Piece Q17Hist.b16640x8 := by
  refine piece (by decide) (by decide) Q17Hist.b16640x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w16384x9 : Piece Q17Hist.b16384x9 := fuse (by decide) (by decide) w16384x8 w16640x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16896x8 : Piece Q17Hist.b16896x8 := by
  refine piece (by decide) (by decide) Q17Hist.b16896x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w17152x8 : Piece Q17Hist.b17152x8 := by
  refine piece (by decide) (by decide) Q17Hist.b17152x8 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w16896x9 : Piece Q17Hist.b16896x9 := fuse (by decide) (by decide) w16896x8 w17152x8
noncomputable def w16384x10 : Piece Q17Hist.b16384x10 := fuse (by decide) (by decide) w16384x9 w16896x9
noncomputable def w17408x10 := blank (q:=17) (d:=10) (t:=17408) (by decide) (by decide) (by decide)
noncomputable def w16384x11 : Piece Q17Hist.b16384x11 := fuse (by decide) (by decide) w16384x10 w17408x10
noncomputable def w18432x11 := blank (q:=17) (d:=11) (t:=18432) (by decide) (by decide) (by decide)
noncomputable def w16384x12 : Piece Q17Hist.b16384x12 := fuse (by decide) (by decide) w16384x11 w18432x11
noncomputable def w20480x12 := blank (q:=17) (d:=12) (t:=20480) (by decide) (by decide) (by decide)
noncomputable def w16384x13 : Piece Q17Hist.b16384x13 := fuse (by decide) (by decide) w16384x12 w20480x12
noncomputable def w24576x13 := blank (q:=17) (d:=13) (t:=24576) (by decide) (by decide) (by decide)
noncomputable def w16384x14 : Piece Q17Hist.b16384x14 := fuse (by decide) (by decide) w16384x13 w24576x13
noncomputable def base0 : Piece Q17Hist.b0x15 := fuse (by decide) (by decide) w0x14 w16384x14


noncomputable def first : ℕ → ℕ
  | 0 => base0.val
  | _ => 0

noncomputable def row1 : Row 17 1 8388608 1 :=
  initial (q := 17) (d := 15) (m := 1) (by decide) (by decide) first (by
    intro i hi
    interval_cases i
    · exact ⟨Q17Hist.b0x15, base0.correct⟩
  ) room

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u2v0 : {v : ℕ // v = Nat.mul (nextData row1 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val2 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row1 row1 i) 1}
  | 0 => u2v0
  | i => remember (nextData row1 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row2 : Row 17 2 8388608 1 :=
  cachedNext row1 row1 room val2 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u3v0 : {v : ℕ // v = Nat.mul (nextData row2 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val3 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row2 row1 i) 1}
  | 0 => u3v0
  | i => remember (nextData row2 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row3 : Row 17 3 8388608 1 :=
  cachedNext row2 row1 room val3 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u4v0 : {v : ℕ // v = Nat.mul (nextData row3 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val4 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row3 row1 i) 1}
  | 0 => u4v0
  | i => remember (nextData row3 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row4 : Row 17 4 8388608 1 :=
  cachedNext row3 row1 room val4 (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def u5v0 : {v : ℕ // v = Nat.mul (nextData row4 row1 0) 1} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def val5 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row4 row1 i) 1}
  | 0 => u5v0
  | i => remember (nextData row4 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row5 : Row 17 5 8388608 1 :=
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
noncomputable def row6 : Row 17 6 8388608 1 :=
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
noncomputable def row7 : Row 17 7 8388608 1 :=
  cachedNext row6 row1 room val7 (by decide +kernel)

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 17 k := by
  interval_cases k
  · exact row1.small
  · exact row2.small
  · exact row3.small
  · exact row4.small
  · exact row5.small
  · exact row6.small
  · exact row7.small

end AP3361.Q17Scalar
end

section
namespace AP3361.Q19Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 19 k :=
  Q17Scalar.small k hk hu

end AP3361.Q19Scalar
end

namespace AP3361.Q23Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 23 k :=
  Q17Scalar.small k hk hu

end AP3361.Q23Scalar
