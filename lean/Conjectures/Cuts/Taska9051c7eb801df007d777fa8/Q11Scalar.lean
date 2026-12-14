import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q11Hist

section
namespace AP3361.Q11Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem room : span 11 1 ≤ 8388608*2 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w0x9 : Piece Q11Hist.b0x9 := by
  refine piece (by decide) (by decide) Q11Hist.b0x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w512x9 : Piece Q11Hist.b512x9 := by
  refine piece (by decide) (by decide) Q11Hist.b512x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w0x10 : Piece Q11Hist.b0x10 := fuse (by decide) (by decide) w0x9 w512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1024x9 : Piece Q11Hist.b1024x9 := by
  refine piece (by decide) (by decide) Q11Hist.b1024x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1536x9 : Piece Q11Hist.b1536x9 := by
  refine piece (by decide) (by decide) Q11Hist.b1536x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1024x10 : Piece Q11Hist.b1024x10 := fuse (by decide) (by decide) w1024x9 w1536x9
noncomputable def w0x11 : Piece Q11Hist.b0x11 := fuse (by decide) (by decide) w0x10 w1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2048x9 : Piece Q11Hist.b2048x9 := by
  refine piece (by decide) (by decide) Q11Hist.b2048x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2560x9 : Piece Q11Hist.b2560x9 := by
  refine piece (by decide) (by decide) Q11Hist.b2560x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2048x10 : Piece Q11Hist.b2048x10 := fuse (by decide) (by decide) w2048x9 w2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3072x9 : Piece Q11Hist.b3072x9 := by
  refine piece (by decide) (by decide) Q11Hist.b3072x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3584x9 : Piece Q11Hist.b3584x9 := by
  refine piece (by decide) (by decide) Q11Hist.b3584x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3072x10 : Piece Q11Hist.b3072x10 := fuse (by decide) (by decide) w3072x9 w3584x9
noncomputable def w2048x11 : Piece Q11Hist.b2048x11 := fuse (by decide) (by decide) w2048x10 w3072x10
noncomputable def w0x12 : Piece Q11Hist.b0x12 := fuse (by decide) (by decide) w0x11 w2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4096x9 : Piece Q11Hist.b4096x9 := by
  refine piece (by decide) (by decide) Q11Hist.b4096x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4608x9 : Piece Q11Hist.b4608x9 := by
  refine piece (by decide) (by decide) Q11Hist.b4608x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4096x10 : Piece Q11Hist.b4096x10 := fuse (by decide) (by decide) w4096x9 w4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5120x9 : Piece Q11Hist.b5120x9 := by
  refine piece (by decide) (by decide) Q11Hist.b5120x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5632x9 : Piece Q11Hist.b5632x9 := by
  refine piece (by decide) (by decide) Q11Hist.b5632x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5120x10 : Piece Q11Hist.b5120x10 := fuse (by decide) (by decide) w5120x9 w5632x9
noncomputable def w4096x11 : Piece Q11Hist.b4096x11 := fuse (by decide) (by decide) w4096x10 w5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6144x9 : Piece Q11Hist.b6144x9 := by
  refine piece (by decide) (by decide) Q11Hist.b6144x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6656x9 : Piece Q11Hist.b6656x9 := by
  refine piece (by decide) (by decide) Q11Hist.b6656x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6144x10 : Piece Q11Hist.b6144x10 := fuse (by decide) (by decide) w6144x9 w6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7168x9 : Piece Q11Hist.b7168x9 := by
  refine piece (by decide) (by decide) Q11Hist.b7168x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7680x9 : Piece Q11Hist.b7680x9 := by
  refine piece (by decide) (by decide) Q11Hist.b7680x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7168x10 : Piece Q11Hist.b7168x10 := fuse (by decide) (by decide) w7168x9 w7680x9
noncomputable def w6144x11 : Piece Q11Hist.b6144x11 := fuse (by decide) (by decide) w6144x10 w7168x10
noncomputable def w4096x12 : Piece Q11Hist.b4096x12 := fuse (by decide) (by decide) w4096x11 w6144x11
noncomputable def w0x13 : Piece Q11Hist.b0x13 := fuse (by decide) (by decide) w0x12 w4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8192x9 : Piece Q11Hist.b8192x9 := by
  refine piece (by decide) (by decide) Q11Hist.b8192x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8704x9 : Piece Q11Hist.b8704x9 := by
  refine piece (by decide) (by decide) Q11Hist.b8704x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8192x10 : Piece Q11Hist.b8192x10 := fuse (by decide) (by decide) w8192x9 w8704x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9216x9 : Piece Q11Hist.b9216x9 := by
  refine piece (by decide) (by decide) Q11Hist.b9216x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w9728x9 : Piece Q11Hist.b9728x9 := by
  refine piece (by decide) (by decide) Q11Hist.b9728x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w9216x10 : Piece Q11Hist.b9216x10 := fuse (by decide) (by decide) w9216x9 w9728x9
noncomputable def w8192x11 : Piece Q11Hist.b8192x11 := fuse (by decide) (by decide) w8192x10 w9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10240x9 : Piece Q11Hist.b10240x9 := by
  refine piece (by decide) (by decide) Q11Hist.b10240x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w10752x9 : Piece Q11Hist.b10752x9 := by
  refine piece (by decide) (by decide) Q11Hist.b10752x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w10240x10 : Piece Q11Hist.b10240x10 := fuse (by decide) (by decide) w10240x9 w10752x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11264x9 : Piece Q11Hist.b11264x9 := by
  refine piece (by decide) (by decide) Q11Hist.b11264x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w11776x9 : Piece Q11Hist.b11776x9 := by
  refine piece (by decide) (by decide) Q11Hist.b11776x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w11264x10 : Piece Q11Hist.b11264x10 := fuse (by decide) (by decide) w11264x9 w11776x9
noncomputable def w10240x11 : Piece Q11Hist.b10240x11 := fuse (by decide) (by decide) w10240x10 w11264x10
noncomputable def w8192x12 : Piece Q11Hist.b8192x12 := fuse (by decide) (by decide) w8192x11 w10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12288x9 : Piece Q11Hist.b12288x9 := by
  refine piece (by decide) (by decide) Q11Hist.b12288x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w12800x9 : Piece Q11Hist.b12800x9 := by
  refine piece (by decide) (by decide) Q11Hist.b12800x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w12288x10 : Piece Q11Hist.b12288x10 := fuse (by decide) (by decide) w12288x9 w12800x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13312x9 : Piece Q11Hist.b13312x9 := by
  refine piece (by decide) (by decide) Q11Hist.b13312x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w13824x9 : Piece Q11Hist.b13824x9 := by
  refine piece (by decide) (by decide) Q11Hist.b13824x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w13312x10 : Piece Q11Hist.b13312x10 := fuse (by decide) (by decide) w13312x9 w13824x9
noncomputable def w12288x11 : Piece Q11Hist.b12288x11 := fuse (by decide) (by decide) w12288x10 w13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14336x9 : Piece Q11Hist.b14336x9 := by
  refine piece (by decide) (by decide) Q11Hist.b14336x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w14848x9 : Piece Q11Hist.b14848x9 := by
  refine piece (by decide) (by decide) Q11Hist.b14848x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w14336x10 : Piece Q11Hist.b14336x10 := fuse (by decide) (by decide) w14336x9 w14848x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15360x9 : Piece Q11Hist.b15360x9 := by
  refine piece (by decide) (by decide) Q11Hist.b15360x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w15872x9 : Piece Q11Hist.b15872x9 := by
  refine piece (by decide) (by decide) Q11Hist.b15872x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w15360x10 : Piece Q11Hist.b15360x10 := fuse (by decide) (by decide) w15360x9 w15872x9
noncomputable def w14336x11 : Piece Q11Hist.b14336x11 := fuse (by decide) (by decide) w14336x10 w15360x10
noncomputable def w12288x12 : Piece Q11Hist.b12288x12 := fuse (by decide) (by decide) w12288x11 w14336x11
noncomputable def w8192x13 : Piece Q11Hist.b8192x13 := fuse (by decide) (by decide) w8192x12 w12288x12
noncomputable def w0x14 : Piece Q11Hist.b0x14 := fuse (by decide) (by decide) w0x13 w8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16384x9 : Piece Q11Hist.b16384x9 := by
  refine piece (by decide) (by decide) Q11Hist.b16384x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w16896x9 : Piece Q11Hist.b16896x9 := by
  refine piece (by decide) (by decide) Q11Hist.b16896x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w16384x10 : Piece Q11Hist.b16384x10 := fuse (by decide) (by decide) w16384x9 w16896x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w17408x9 : Piece Q11Hist.b17408x9 := by
  refine piece (by decide) (by decide) Q11Hist.b17408x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w17920x9 : Piece Q11Hist.b17920x9 := by
  refine piece (by decide) (by decide) Q11Hist.b17920x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w17408x10 : Piece Q11Hist.b17408x10 := fuse (by decide) (by decide) w17408x9 w17920x9
noncomputable def w16384x11 : Piece Q11Hist.b16384x11 := fuse (by decide) (by decide) w16384x10 w17408x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w18432x9 : Piece Q11Hist.b18432x9 := by
  refine piece (by decide) (by decide) Q11Hist.b18432x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w18944x9 : Piece Q11Hist.b18944x9 := by
  refine piece (by decide) (by decide) Q11Hist.b18944x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w18432x10 : Piece Q11Hist.b18432x10 := fuse (by decide) (by decide) w18432x9 w18944x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w19456x9 : Piece Q11Hist.b19456x9 := by
  refine piece (by decide) (by decide) Q11Hist.b19456x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w19968x9 : Piece Q11Hist.b19968x9 := by
  refine piece (by decide) (by decide) Q11Hist.b19968x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w19456x10 : Piece Q11Hist.b19456x10 := fuse (by decide) (by decide) w19456x9 w19968x9
noncomputable def w18432x11 : Piece Q11Hist.b18432x11 := fuse (by decide) (by decide) w18432x10 w19456x10
noncomputable def w16384x12 : Piece Q11Hist.b16384x12 := fuse (by decide) (by decide) w16384x11 w18432x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w20480x9 : Piece Q11Hist.b20480x9 := by
  refine piece (by decide) (by decide) Q11Hist.b20480x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w20992x9 : Piece Q11Hist.b20992x9 := by
  refine piece (by decide) (by decide) Q11Hist.b20992x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w20480x10 : Piece Q11Hist.b20480x10 := fuse (by decide) (by decide) w20480x9 w20992x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w21504x9 : Piece Q11Hist.b21504x9 := by
  refine piece (by decide) (by decide) Q11Hist.b21504x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w22016x9 : Piece Q11Hist.b22016x9 := by
  refine piece (by decide) (by decide) Q11Hist.b22016x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w21504x10 : Piece Q11Hist.b21504x10 := fuse (by decide) (by decide) w21504x9 w22016x9
noncomputable def w20480x11 : Piece Q11Hist.b20480x11 := fuse (by decide) (by decide) w20480x10 w21504x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w22528x9 : Piece Q11Hist.b22528x9 := by
  refine piece (by decide) (by decide) Q11Hist.b22528x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w23040x9 : Piece Q11Hist.b23040x9 := by
  refine piece (by decide) (by decide) Q11Hist.b23040x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w22528x10 : Piece Q11Hist.b22528x10 := fuse (by decide) (by decide) w22528x9 w23040x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w23552x9 : Piece Q11Hist.b23552x9 := by
  refine piece (by decide) (by decide) Q11Hist.b23552x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w24064x9 : Piece Q11Hist.b24064x9 := by
  refine piece (by decide) (by decide) Q11Hist.b24064x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w23552x10 : Piece Q11Hist.b23552x10 := fuse (by decide) (by decide) w23552x9 w24064x9
noncomputable def w22528x11 : Piece Q11Hist.b22528x11 := fuse (by decide) (by decide) w22528x10 w23552x10
noncomputable def w20480x12 : Piece Q11Hist.b20480x12 := fuse (by decide) (by decide) w20480x11 w22528x11
noncomputable def w16384x13 : Piece Q11Hist.b16384x13 := fuse (by decide) (by decide) w16384x12 w20480x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w24576x9 : Piece Q11Hist.b24576x9 := by
  refine piece (by decide) (by decide) Q11Hist.b24576x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w25088x9 : Piece Q11Hist.b25088x9 := by
  refine piece (by decide) (by decide) Q11Hist.b25088x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w24576x10 : Piece Q11Hist.b24576x10 := fuse (by decide) (by decide) w24576x9 w25088x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w25600x9 : Piece Q11Hist.b25600x9 := by
  refine piece (by decide) (by decide) Q11Hist.b25600x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w26112x9 : Piece Q11Hist.b26112x9 := by
  refine piece (by decide) (by decide) Q11Hist.b26112x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w25600x10 : Piece Q11Hist.b25600x10 := fuse (by decide) (by decide) w25600x9 w26112x9
noncomputable def w24576x11 : Piece Q11Hist.b24576x11 := fuse (by decide) (by decide) w24576x10 w25600x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w26624x9 : Piece Q11Hist.b26624x9 := by
  refine piece (by decide) (by decide) Q11Hist.b26624x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w27136x9 : Piece Q11Hist.b27136x9 := by
  refine piece (by decide) (by decide) Q11Hist.b27136x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w26624x10 : Piece Q11Hist.b26624x10 := fuse (by decide) (by decide) w26624x9 w27136x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w27648x9 : Piece Q11Hist.b27648x9 := by
  refine piece (by decide) (by decide) Q11Hist.b27648x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w28160x9 : Piece Q11Hist.b28160x9 := by
  refine piece (by decide) (by decide) Q11Hist.b28160x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w27648x10 : Piece Q11Hist.b27648x10 := fuse (by decide) (by decide) w27648x9 w28160x9
noncomputable def w26624x11 : Piece Q11Hist.b26624x11 := fuse (by decide) (by decide) w26624x10 w27648x10
noncomputable def w24576x12 : Piece Q11Hist.b24576x12 := fuse (by decide) (by decide) w24576x11 w26624x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w28672x9 : Piece Q11Hist.b28672x9 := by
  refine piece (by decide) (by decide) Q11Hist.b28672x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w29184x9 : Piece Q11Hist.b29184x9 := by
  refine piece (by decide) (by decide) Q11Hist.b29184x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w28672x10 : Piece Q11Hist.b28672x10 := fuse (by decide) (by decide) w28672x9 w29184x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w29696x9 : Piece Q11Hist.b29696x9 := by
  refine piece (by decide) (by decide) Q11Hist.b29696x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w30208x9 : Piece Q11Hist.b30208x9 := by
  refine piece (by decide) (by decide) Q11Hist.b30208x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w29696x10 : Piece Q11Hist.b29696x10 := fuse (by decide) (by decide) w29696x9 w30208x9
noncomputable def w28672x11 : Piece Q11Hist.b28672x11 := fuse (by decide) (by decide) w28672x10 w29696x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w30720x9 : Piece Q11Hist.b30720x9 := by
  refine piece (by decide) (by decide) Q11Hist.b30720x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w31232x9 : Piece Q11Hist.b31232x9 := by
  refine piece (by decide) (by decide) Q11Hist.b31232x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w30720x10 : Piece Q11Hist.b30720x10 := fuse (by decide) (by decide) w30720x9 w31232x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w31744x9 : Piece Q11Hist.b31744x9 := by
  refine piece (by decide) (by decide) Q11Hist.b31744x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w32256x9 : Piece Q11Hist.b32256x9 := by
  refine piece (by decide) (by decide) Q11Hist.b32256x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w31744x10 : Piece Q11Hist.b31744x10 := fuse (by decide) (by decide) w31744x9 w32256x9
noncomputable def w30720x11 : Piece Q11Hist.b30720x11 := fuse (by decide) (by decide) w30720x10 w31744x10
noncomputable def w28672x12 : Piece Q11Hist.b28672x12 := fuse (by decide) (by decide) w28672x11 w30720x11
noncomputable def w24576x13 : Piece Q11Hist.b24576x13 := fuse (by decide) (by decide) w24576x12 w28672x12
noncomputable def w16384x14 : Piece Q11Hist.b16384x14 := fuse (by decide) (by decide) w16384x13 w24576x13
noncomputable def base0 : Piece Q11Hist.b0x15 := fuse (by decide) (by decide) w0x14 w16384x14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w32768x9 : Piece Q11Hist.b32768x9 := by
  refine piece (by decide) (by decide) Q11Hist.b32768x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w33280x9 : Piece Q11Hist.b33280x9 := by
  refine piece (by decide) (by decide) Q11Hist.b33280x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w32768x10 : Piece Q11Hist.b32768x10 := fuse (by decide) (by decide) w32768x9 w33280x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w33792x9 : Piece Q11Hist.b33792x9 := by
  refine piece (by decide) (by decide) Q11Hist.b33792x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w34304x9 : Piece Q11Hist.b34304x9 := by
  refine piece (by decide) (by decide) Q11Hist.b34304x9 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w33792x10 : Piece Q11Hist.b33792x10 := fuse (by decide) (by decide) w33792x9 w34304x9
noncomputable def w32768x11 : Piece Q11Hist.b32768x11 := fuse (by decide) (by decide) w32768x10 w33792x10
noncomputable def w34816x11 := blank (q:=11) (d:=11) (t:=34816) (by decide) (by decide) (by decide)
noncomputable def w32768x12 : Piece Q11Hist.b32768x12 := fuse (by decide) (by decide) w32768x11 w34816x11
noncomputable def w36864x12 := blank (q:=11) (d:=12) (t:=36864) (by decide) (by decide) (by decide)
noncomputable def w32768x13 : Piece Q11Hist.b32768x13 := fuse (by decide) (by decide) w32768x12 w36864x12
noncomputable def w40960x13 := blank (q:=11) (d:=13) (t:=40960) (by decide) (by decide) (by decide)
noncomputable def w32768x14 : Piece Q11Hist.b32768x14 := fuse (by decide) (by decide) w32768x13 w40960x13
noncomputable def w49152x14 := blank (q:=11) (d:=14) (t:=49152) (by decide) (by decide) (by decide)
noncomputable def base1 : Piece Q11Hist.b32768x15 := fuse (by decide) (by decide) w32768x14 w49152x14


noncomputable def first : ℕ → ℕ
  | 0 => base0.val
  | 1 => base1.val
  | _ => 0

noncomputable def row1 : Row 11 1 8388608 2 :=
  initial (q := 11) (d := 15) (m := 2) (by decide) (by decide) first (by
    intro i hi
    interval_cases i
    · exact ⟨Q11Hist.b0x15, base0.correct⟩
    · exact ⟨Q11Hist.b32768x15, base1.correct⟩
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

noncomputable def val2 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row1 row1 i) 1}
  | 0 => u2v0
  | 1 => u2v1
  | i => remember (nextData row1 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row2 : Row 11 2 8388608 2 :=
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

noncomputable def val3 : (i : ℕ) → {v : ℕ // v = Nat.mul (nextData row2 row1 i) 1}
  | 0 => u3v0
  | 1 => u3v1
  | i => remember (nextData row2 row1 i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def row3 : Row 11 3 8388608 2 :=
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
noncomputable def row4 : Row 11 4 8388608 2 :=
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
noncomputable def row5 : Row 11 5 8388608 2 :=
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
noncomputable def row6 : Row 11 6 8388608 2 :=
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
noncomputable def row7 : Row 11 7 8388608 2 :=
  cachedNext row6 row1 room val7 (by decide +kernel)

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 11 k := by
  interval_cases k
  · exact row1.small
  · exact row2.small
  · exact row3.small
  · exact row4.small
  · exact row5.small
  · exact row6.small
  · exact row7.small

end AP3361.Q11Scalar
end

section
namespace AP3361.Q7Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 7 k :=
  Q11Scalar.small k hk hu

end AP3361.Q7Scalar
end

namespace AP3361.Q13Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 13 k :=
  Q11Scalar.small k hk hu

end AP3361.Q13Scalar
