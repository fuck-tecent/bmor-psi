import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.Q37Hist

section
namespace AP3361.Q37Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem room : span 37 1 ≤ 8388608*1 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w0x7 : Piece Q37Hist.b0x7 := by
  refine piece (by decide) (by decide) Q37Hist.b0x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w128x7 : Piece Q37Hist.b128x7 := by
  refine piece (by decide) (by decide) Q37Hist.b128x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w0x8 : Piece Q37Hist.b0x8 := fuse (by decide) (by decide) w0x7 w128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w256x7 : Piece Q37Hist.b256x7 := by
  refine piece (by decide) (by decide) Q37Hist.b256x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w384x7 : Piece Q37Hist.b384x7 := by
  refine piece (by decide) (by decide) Q37Hist.b384x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w256x8 : Piece Q37Hist.b256x8 := fuse (by decide) (by decide) w256x7 w384x7
noncomputable def w0x9 : Piece Q37Hist.b0x9 := fuse (by decide) (by decide) w0x8 w256x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w512x7 : Piece Q37Hist.b512x7 := by
  refine piece (by decide) (by decide) Q37Hist.b512x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w640x7 : Piece Q37Hist.b640x7 := by
  refine piece (by decide) (by decide) Q37Hist.b640x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w512x8 : Piece Q37Hist.b512x8 := fuse (by decide) (by decide) w512x7 w640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w768x7 : Piece Q37Hist.b768x7 := by
  refine piece (by decide) (by decide) Q37Hist.b768x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w896x7 : Piece Q37Hist.b896x7 := by
  refine piece (by decide) (by decide) Q37Hist.b896x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w768x8 : Piece Q37Hist.b768x8 := fuse (by decide) (by decide) w768x7 w896x7
noncomputable def w512x9 : Piece Q37Hist.b512x9 := fuse (by decide) (by decide) w512x8 w768x8
noncomputable def w0x10 : Piece Q37Hist.b0x10 := fuse (by decide) (by decide) w0x9 w512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1024x7 : Piece Q37Hist.b1024x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1024x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1152x7 : Piece Q37Hist.b1152x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1152x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1024x8 : Piece Q37Hist.b1024x8 := fuse (by decide) (by decide) w1024x7 w1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1280x7 : Piece Q37Hist.b1280x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1280x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1408x7 : Piece Q37Hist.b1408x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1408x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1280x8 : Piece Q37Hist.b1280x8 := fuse (by decide) (by decide) w1280x7 w1408x7
noncomputable def w1024x9 : Piece Q37Hist.b1024x9 := fuse (by decide) (by decide) w1024x8 w1280x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1536x7 : Piece Q37Hist.b1536x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1536x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1664x7 : Piece Q37Hist.b1664x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1664x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1536x8 : Piece Q37Hist.b1536x8 := fuse (by decide) (by decide) w1536x7 w1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1792x7 : Piece Q37Hist.b1792x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1792x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w1920x7 : Piece Q37Hist.b1920x7 := by
  refine piece (by decide) (by decide) Q37Hist.b1920x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w1792x8 : Piece Q37Hist.b1792x8 := fuse (by decide) (by decide) w1792x7 w1920x7
noncomputable def w1536x9 : Piece Q37Hist.b1536x9 := fuse (by decide) (by decide) w1536x8 w1792x8
noncomputable def w1024x10 : Piece Q37Hist.b1024x10 := fuse (by decide) (by decide) w1024x9 w1536x9
noncomputable def w0x11 : Piece Q37Hist.b0x11 := fuse (by decide) (by decide) w0x10 w1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2048x7 : Piece Q37Hist.b2048x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2048x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2176x7 : Piece Q37Hist.b2176x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2176x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2048x8 : Piece Q37Hist.b2048x8 := fuse (by decide) (by decide) w2048x7 w2176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2304x7 : Piece Q37Hist.b2304x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2304x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2432x7 : Piece Q37Hist.b2432x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2432x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2304x8 : Piece Q37Hist.b2304x8 := fuse (by decide) (by decide) w2304x7 w2432x7
noncomputable def w2048x9 : Piece Q37Hist.b2048x9 := fuse (by decide) (by decide) w2048x8 w2304x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2560x7 : Piece Q37Hist.b2560x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2560x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2688x7 : Piece Q37Hist.b2688x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2688x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2560x8 : Piece Q37Hist.b2560x8 := fuse (by decide) (by decide) w2560x7 w2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2816x7 : Piece Q37Hist.b2816x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2816x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w2944x7 : Piece Q37Hist.b2944x7 := by
  refine piece (by decide) (by decide) Q37Hist.b2944x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w2816x8 : Piece Q37Hist.b2816x8 := fuse (by decide) (by decide) w2816x7 w2944x7
noncomputable def w2560x9 : Piece Q37Hist.b2560x9 := fuse (by decide) (by decide) w2560x8 w2816x8
noncomputable def w2048x10 : Piece Q37Hist.b2048x10 := fuse (by decide) (by decide) w2048x9 w2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3072x7 : Piece Q37Hist.b3072x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3072x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3200x7 : Piece Q37Hist.b3200x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3200x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3072x8 : Piece Q37Hist.b3072x8 := fuse (by decide) (by decide) w3072x7 w3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3328x7 : Piece Q37Hist.b3328x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3328x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3456x7 : Piece Q37Hist.b3456x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3456x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3328x8 : Piece Q37Hist.b3328x8 := fuse (by decide) (by decide) w3328x7 w3456x7
noncomputable def w3072x9 : Piece Q37Hist.b3072x9 := fuse (by decide) (by decide) w3072x8 w3328x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3584x7 : Piece Q37Hist.b3584x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3584x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3712x7 : Piece Q37Hist.b3712x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3712x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3584x8 : Piece Q37Hist.b3584x8 := fuse (by decide) (by decide) w3584x7 w3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3840x7 : Piece Q37Hist.b3840x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3840x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w3968x7 : Piece Q37Hist.b3968x7 := by
  refine piece (by decide) (by decide) Q37Hist.b3968x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w3840x8 : Piece Q37Hist.b3840x8 := fuse (by decide) (by decide) w3840x7 w3968x7
noncomputable def w3584x9 : Piece Q37Hist.b3584x9 := fuse (by decide) (by decide) w3584x8 w3840x8
noncomputable def w3072x10 : Piece Q37Hist.b3072x10 := fuse (by decide) (by decide) w3072x9 w3584x9
noncomputable def w2048x11 : Piece Q37Hist.b2048x11 := fuse (by decide) (by decide) w2048x10 w3072x10
noncomputable def w0x12 : Piece Q37Hist.b0x12 := fuse (by decide) (by decide) w0x11 w2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4096x7 : Piece Q37Hist.b4096x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4096x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4224x7 : Piece Q37Hist.b4224x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4224x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4096x8 : Piece Q37Hist.b4096x8 := fuse (by decide) (by decide) w4096x7 w4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4352x7 : Piece Q37Hist.b4352x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4352x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4480x7 : Piece Q37Hist.b4480x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4480x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4352x8 : Piece Q37Hist.b4352x8 := fuse (by decide) (by decide) w4352x7 w4480x7
noncomputable def w4096x9 : Piece Q37Hist.b4096x9 := fuse (by decide) (by decide) w4096x8 w4352x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4608x7 : Piece Q37Hist.b4608x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4608x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4736x7 : Piece Q37Hist.b4736x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4736x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4608x8 : Piece Q37Hist.b4608x8 := fuse (by decide) (by decide) w4608x7 w4736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4864x7 : Piece Q37Hist.b4864x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4864x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w4992x7 : Piece Q37Hist.b4992x7 := by
  refine piece (by decide) (by decide) Q37Hist.b4992x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w4864x8 : Piece Q37Hist.b4864x8 := fuse (by decide) (by decide) w4864x7 w4992x7
noncomputable def w4608x9 : Piece Q37Hist.b4608x9 := fuse (by decide) (by decide) w4608x8 w4864x8
noncomputable def w4096x10 : Piece Q37Hist.b4096x10 := fuse (by decide) (by decide) w4096x9 w4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5120x7 : Piece Q37Hist.b5120x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5120x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5248x7 : Piece Q37Hist.b5248x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5248x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5120x8 : Piece Q37Hist.b5120x8 := fuse (by decide) (by decide) w5120x7 w5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5376x7 : Piece Q37Hist.b5376x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5376x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5504x7 : Piece Q37Hist.b5504x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5504x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5376x8 : Piece Q37Hist.b5376x8 := fuse (by decide) (by decide) w5376x7 w5504x7
noncomputable def w5120x9 : Piece Q37Hist.b5120x9 := fuse (by decide) (by decide) w5120x8 w5376x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5632x7 : Piece Q37Hist.b5632x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5632x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5760x7 : Piece Q37Hist.b5760x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5760x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5632x8 : Piece Q37Hist.b5632x8 := fuse (by decide) (by decide) w5632x7 w5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w5888x7 : Piece Q37Hist.b5888x7 := by
  refine piece (by decide) (by decide) Q37Hist.b5888x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6016x7 : Piece Q37Hist.b6016x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6016x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w5888x8 : Piece Q37Hist.b5888x8 := fuse (by decide) (by decide) w5888x7 w6016x7
noncomputable def w5632x9 : Piece Q37Hist.b5632x9 := fuse (by decide) (by decide) w5632x8 w5888x8
noncomputable def w5120x10 : Piece Q37Hist.b5120x10 := fuse (by decide) (by decide) w5120x9 w5632x9
noncomputable def w4096x11 : Piece Q37Hist.b4096x11 := fuse (by decide) (by decide) w4096x10 w5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6144x7 : Piece Q37Hist.b6144x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6144x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6272x7 : Piece Q37Hist.b6272x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6272x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6144x8 : Piece Q37Hist.b6144x8 := fuse (by decide) (by decide) w6144x7 w6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6400x7 : Piece Q37Hist.b6400x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6400x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6528x7 : Piece Q37Hist.b6528x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6528x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6400x8 : Piece Q37Hist.b6400x8 := fuse (by decide) (by decide) w6400x7 w6528x7
noncomputable def w6144x9 : Piece Q37Hist.b6144x9 := fuse (by decide) (by decide) w6144x8 w6400x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6656x7 : Piece Q37Hist.b6656x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6656x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6784x7 : Piece Q37Hist.b6784x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6784x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6656x8 : Piece Q37Hist.b6656x8 := fuse (by decide) (by decide) w6656x7 w6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w6912x7 : Piece Q37Hist.b6912x7 := by
  refine piece (by decide) (by decide) Q37Hist.b6912x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7040x7 : Piece Q37Hist.b7040x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7040x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w6912x8 : Piece Q37Hist.b6912x8 := fuse (by decide) (by decide) w6912x7 w7040x7
noncomputable def w6656x9 : Piece Q37Hist.b6656x9 := fuse (by decide) (by decide) w6656x8 w6912x8
noncomputable def w6144x10 : Piece Q37Hist.b6144x10 := fuse (by decide) (by decide) w6144x9 w6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7168x7 : Piece Q37Hist.b7168x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7168x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7296x7 : Piece Q37Hist.b7296x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7296x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7168x8 : Piece Q37Hist.b7168x8 := fuse (by decide) (by decide) w7168x7 w7296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7424x7 : Piece Q37Hist.b7424x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7424x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7552x7 : Piece Q37Hist.b7552x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7552x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7424x8 : Piece Q37Hist.b7424x8 := fuse (by decide) (by decide) w7424x7 w7552x7
noncomputable def w7168x9 : Piece Q37Hist.b7168x9 := fuse (by decide) (by decide) w7168x8 w7424x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7680x7 : Piece Q37Hist.b7680x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7680x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7808x7 : Piece Q37Hist.b7808x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7808x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7680x8 : Piece Q37Hist.b7680x8 := fuse (by decide) (by decide) w7680x7 w7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w7936x7 : Piece Q37Hist.b7936x7 := by
  refine piece (by decide) (by decide) Q37Hist.b7936x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8064x7 : Piece Q37Hist.b8064x7 := by
  refine piece (by decide) (by decide) Q37Hist.b8064x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w7936x8 : Piece Q37Hist.b7936x8 := fuse (by decide) (by decide) w7936x7 w8064x7
noncomputable def w7680x9 : Piece Q37Hist.b7680x9 := fuse (by decide) (by decide) w7680x8 w7936x8
noncomputable def w7168x10 : Piece Q37Hist.b7168x10 := fuse (by decide) (by decide) w7168x9 w7680x9
noncomputable def w6144x11 : Piece Q37Hist.b6144x11 := fuse (by decide) (by decide) w6144x10 w7168x10
noncomputable def w4096x12 : Piece Q37Hist.b4096x12 := fuse (by decide) (by decide) w4096x11 w6144x11
noncomputable def w0x13 : Piece Q37Hist.b0x13 := fuse (by decide) (by decide) w0x12 w4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8192x7 : Piece Q37Hist.b8192x7 := by
  refine piece (by decide) (by decide) Q37Hist.b8192x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8320x7 : Piece Q37Hist.b8320x7 := by
  refine piece (by decide) (by decide) Q37Hist.b8320x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8192x8 : Piece Q37Hist.b8192x8 := fuse (by decide) (by decide) w8192x7 w8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8448x7 : Piece Q37Hist.b8448x7 := by
  refine piece (by decide) (by decide) Q37Hist.b8448x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def w8576x7 : Piece Q37Hist.b8576x7 := by
  refine piece (by decide) (by decide) Q37Hist.b8576x7 ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def w8448x8 : Piece Q37Hist.b8448x8 := fuse (by decide) (by decide) w8448x7 w8576x7
noncomputable def w8192x9 : Piece Q37Hist.b8192x9 := fuse (by decide) (by decide) w8192x8 w8448x8
noncomputable def w8704x9 := blank (q:=37) (d:=9) (t:=8704) (by decide) (by decide) (by decide)
noncomputable def w8192x10 : Piece Q37Hist.b8192x10 := fuse (by decide) (by decide) w8192x9 w8704x9
noncomputable def w9216x10 := blank (q:=37) (d:=10) (t:=9216) (by decide) (by decide) (by decide)
noncomputable def w8192x11 : Piece Q37Hist.b8192x11 := fuse (by decide) (by decide) w8192x10 w9216x10
noncomputable def w10240x11 := blank (q:=37) (d:=11) (t:=10240) (by decide) (by decide) (by decide)
noncomputable def w8192x12 : Piece Q37Hist.b8192x12 := fuse (by decide) (by decide) w8192x11 w10240x11
noncomputable def w12288x12 := blank (q:=37) (d:=12) (t:=12288) (by decide) (by decide) (by decide)
noncomputable def w8192x13 : Piece Q37Hist.b8192x13 := fuse (by decide) (by decide) w8192x12 w12288x12
noncomputable def w0x14 : Piece Q37Hist.b0x14 := fuse (by decide) (by decide) w0x13 w8192x13
noncomputable def w16384x14 := blank (q:=37) (d:=14) (t:=16384) (by decide) (by decide) (by decide)
noncomputable def base0 : Piece Q37Hist.b0x15 := fuse (by decide) (by decide) w0x14 w16384x14


noncomputable def first : ℕ → ℕ
  | 0 => base0.val
  | _ => 0

noncomputable def row1 : Row 37 1 8388608 1 :=
  initial (q := 37) (d := 15) (m := 1) (by decide) (by decide) first (by
    intro i hi
    interval_cases i
    · exact ⟨Q37Hist.b0x15, base0.correct⟩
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
noncomputable def row2 : Row 37 2 8388608 1 :=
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
noncomputable def row3 : Row 37 3 8388608 1 :=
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
noncomputable def row4 : Row 37 4 8388608 1 :=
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
noncomputable def row5 : Row 37 5 8388608 1 :=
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
noncomputable def row6 : Row 37 6 8388608 1 :=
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
noncomputable def row7 : Row 37 7 8388608 1 :=
  cachedNext row6 row1 room val7 (by decide +kernel)

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 37 k := by
  interval_cases k
  · exact row1.small
  · exact row2.small
  · exact row3.small
  · exact row4.small
  · exact row5.small
  · exact row6.small
  · exact row7.small

end AP3361.Q37Scalar
end

section
namespace AP3361.Q29Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 29 k :=
  Q37Scalar.small k hk hu

end AP3361.Q29Scalar
end

section
namespace AP3361.Q31Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 31 k :=
  Q37Scalar.small k hk hu

end AP3361.Q31Scalar
end

section
namespace AP3361.Q41Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 41 k :=
  Q37Scalar.small k hk hu

end AP3361.Q41Scalar
end

section
namespace AP3361.Q43Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 43 k :=
  Q37Scalar.small k hk hu

end AP3361.Q43Scalar
end

namespace AP3361.Q47Scalar

open AP3361.PrimeLayers AP3361.PrimeScalar

theorem small (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 7) : ScalarFit 47 k :=
  Q37Scalar.small k hk hu

end AP3361.Q47Scalar
