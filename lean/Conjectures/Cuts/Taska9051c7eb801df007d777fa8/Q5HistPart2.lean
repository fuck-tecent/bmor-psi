import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q5Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b512x7 : Block 5 7 512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b640x7 : Block 5 7 640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b512x8 : Block 5 8 512 := join b512x7 b640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1280x7 : Block 5 7 1280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1408x7 : Block 5 7 1408 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1280x8 : Block 5 8 1280 := join b1280x7 b1408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2048x7 : Block 5 7 2048 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2176x7 : Block 5 7 2176 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2048x8 : Block 5 8 2048 := join b2048x7 b2176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2816x7 : Block 5 7 2816 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2944x7 : Block 5 7 2944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2816x8 : Block 5 8 2816 := join b2816x7 b2944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3584x7 : Block 5 7 3584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3712x7 : Block 5 7 3712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3584x8 : Block 5 8 3584 := join b3584x7 b3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4352x7 : Block 5 7 4352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4480x7 : Block 5 7 4480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4352x8 : Block 5 8 4352 := join b4352x7 b4480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5120x7 : Block 5 7 5120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5248x7 : Block 5 7 5248 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5120x8 : Block 5 8 5120 := join b5120x7 b5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5888x7 : Block 5 7 5888 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6016x7 : Block 5 7 6016 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5888x8 : Block 5 8 5888 := join b5888x7 b6016x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6656x7 : Block 5 7 6656 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6784x7 : Block 5 7 6784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6656x8 : Block 5 8 6656 := join b6656x7 b6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7424x7 : Block 5 7 7424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7552x7 : Block 5 7 7552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7424x8 : Block 5 8 7424 := join b7424x7 b7552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8192x7 : Block 5 7 8192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8320x7 : Block 5 7 8320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8192x8 : Block 5 8 8192 := join b8192x7 b8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8960x7 : Block 5 7 8960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9088x7 : Block 5 7 9088 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8960x8 : Block 5 8 8960 := join b8960x7 b9088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9728x7 : Block 5 7 9728 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9856x7 : Block 5 7 9856 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9728x8 : Block 5 8 9728 := join b9728x7 b9856x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10496x7 : Block 5 7 10496 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10624x7 : Block 5 7 10624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10496x8 : Block 5 8 10496 := join b10496x7 b10624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11264x7 : Block 5 7 11264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11392x7 : Block 5 7 11392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11264x8 : Block 5 8 11264 := join b11264x7 b11392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12032x7 : Block 5 7 12032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12160x7 : Block 5 7 12160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12032x8 : Block 5 8 12032 := join b12032x7 b12160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12800x7 : Block 5 7 12800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12928x7 : Block 5 7 12928 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12800x8 : Block 5 8 12800 := join b12800x7 b12928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13568x7 : Block 5 7 13568 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13696x7 : Block 5 7 13696 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13568x8 : Block 5 8 13568 := join b13568x7 b13696x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14336x7 : Block 5 7 14336 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14464x7 : Block 5 7 14464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14336x8 : Block 5 8 14336 := join b14336x7 b14464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15104x7 : Block 5 7 15104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15232x7 : Block 5 7 15232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15104x8 : Block 5 8 15104 := join b15104x7 b15232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15872x7 : Block 5 7 15872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16000x7 : Block 5 7 16000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15872x8 : Block 5 8 15872 := join b15872x7 b16000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16640x7 : Block 5 7 16640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16768x7 : Block 5 7 16768 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16640x8 : Block 5 8 16640 := join b16640x7 b16768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17408x7 : Block 5 7 17408 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17536x7 : Block 5 7 17536 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17408x8 : Block 5 8 17408 := join b17408x7 b17536x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18176x7 : Block 5 7 18176 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18304x7 : Block 5 7 18304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18176x8 : Block 5 8 18176 := join b18176x7 b18304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18944x7 : Block 5 7 18944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19072x7 : Block 5 7 19072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18944x8 : Block 5 8 18944 := join b18944x7 b19072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19712x7 : Block 5 7 19712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19840x7 : Block 5 7 19840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19712x8 : Block 5 8 19712 := join b19712x7 b19840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20480x7 : Block 5 7 20480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20608x7 : Block 5 7 20608 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20480x8 : Block 5 8 20480 := join b20480x7 b20608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21248x7 : Block 5 7 21248 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21376x7 : Block 5 7 21376 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b21248x8 : Block 5 8 21248 := join b21248x7 b21376x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22016x7 : Block 5 7 22016 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22144x7 : Block 5 7 22144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22016x8 : Block 5 8 22016 := join b22016x7 b22144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22784x7 : Block 5 7 22784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22912x7 : Block 5 7 22912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22784x8 : Block 5 8 22784 := join b22784x7 b22912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23552x7 : Block 5 7 23552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23680x7 : Block 5 7 23680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23552x8 : Block 5 8 23552 := join b23552x7 b23680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24320x7 : Block 5 7 24320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24448x7 : Block 5 7 24448 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24320x8 : Block 5 8 24320 := join b24320x7 b24448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25088x7 : Block 5 7 25088 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25216x7 : Block 5 7 25216 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25088x8 : Block 5 8 25088 := join b25088x7 b25216x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25856x7 : Block 5 7 25856 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25984x7 : Block 5 7 25984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25856x8 : Block 5 8 25856 := join b25856x7 b25984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26624x7 : Block 5 7 26624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26752x7 : Block 5 7 26752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26624x8 : Block 5 8 26624 := join b26624x7 b26752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27392x7 : Block 5 7 27392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27520x7 : Block 5 7 27520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27392x8 : Block 5 8 27392 := join b27392x7 b27520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28160x7 : Block 5 7 28160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28288x7 : Block 5 7 28288 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28160x8 : Block 5 8 28160 := join b28160x7 b28288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28928x7 : Block 5 7 28928 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29056x7 : Block 5 7 29056 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28928x8 : Block 5 8 28928 := join b28928x7 b29056x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29696x7 : Block 5 7 29696 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29824x7 : Block 5 7 29824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29696x8 : Block 5 8 29696 := join b29696x7 b29824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30464x7 : Block 5 7 30464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30592x7 : Block 5 7 30592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30464x8 : Block 5 8 30464 := join b30464x7 b30592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31232x7 : Block 5 7 31232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31360x7 : Block 5 7 31360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b31232x8 : Block 5 8 31232 := join b31232x7 b31360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32000x7 : Block 5 7 32000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32128x7 : Block 5 7 32128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32000x8 : Block 5 8 32000 := join b32000x7 b32128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32768x6 : Block 5 6 32768 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32832x6 : Block 5 6 32832 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32768x7 : Block 5 7 32768 := join b32768x6 b32832x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32896x6 : Block 5 6 32896 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32960x6 : Block 5 6 32960 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32896x7 : Block 5 7 32896 := join b32896x6 b32960x6
noncomputable def b32768x8 : Block 5 8 32768 := join b32768x7 b32896x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33536x6 : Block 5 6 33536 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33600x6 : Block 5 6 33600 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33536x7 : Block 5 7 33536 := join b33536x6 b33600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33664x6 : Block 5 6 33664 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33728x6 : Block 5 6 33728 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33664x7 : Block 5 7 33664 := join b33664x6 b33728x6
noncomputable def b33536x8 : Block 5 8 33536 := join b33536x7 b33664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34304x6 : Block 5 6 34304 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34368x6 : Block 5 6 34368 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34304x7 : Block 5 7 34304 := join b34304x6 b34368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34432x6 : Block 5 6 34432 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34496x6 : Block 5 6 34496 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34432x7 : Block 5 7 34432 := join b34432x6 b34496x6
noncomputable def b34304x8 : Block 5 8 34304 := join b34304x7 b34432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35072x6 : Block 5 6 35072 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35136x6 : Block 5 6 35136 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35072x7 : Block 5 7 35072 := join b35072x6 b35136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35200x6 : Block 5 6 35200 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35264x6 : Block 5 6 35264 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35200x7 : Block 5 7 35200 := join b35200x6 b35264x6
noncomputable def b35072x8 : Block 5 8 35072 := join b35072x7 b35200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35840x6 : Block 5 6 35840 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35904x6 : Block 5 6 35904 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35840x7 : Block 5 7 35840 := join b35840x6 b35904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35968x6 : Block 5 6 35968 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36032x6 : Block 5 6 36032 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35968x7 : Block 5 7 35968 := join b35968x6 b36032x6
noncomputable def b35840x8 : Block 5 8 35840 := join b35840x7 b35968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36608x6 : Block 5 6 36608 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36672x6 : Block 5 6 36672 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36608x7 : Block 5 7 36608 := join b36608x6 b36672x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36736x6 : Block 5 6 36736 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36800x6 : Block 5 6 36800 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36736x7 : Block 5 7 36736 := join b36736x6 b36800x6
noncomputable def b36608x8 : Block 5 8 36608 := join b36608x7 b36736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37376x6 : Block 5 6 37376 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37440x6 : Block 5 6 37440 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37376x7 : Block 5 7 37376 := join b37376x6 b37440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37504x6 : Block 5 6 37504 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37568x6 : Block 5 6 37568 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37504x7 : Block 5 7 37504 := join b37504x6 b37568x6
noncomputable def b37376x8 : Block 5 8 37376 := join b37376x7 b37504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38144x6 : Block 5 6 38144 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38208x6 : Block 5 6 38208 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38144x7 : Block 5 7 38144 := join b38144x6 b38208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38272x6 : Block 5 6 38272 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38336x6 : Block 5 6 38336 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38272x7 : Block 5 7 38272 := join b38272x6 b38336x6
noncomputable def b38144x8 : Block 5 8 38144 := join b38144x7 b38272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38912x6 : Block 5 6 38912 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38976x6 : Block 5 6 38976 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38912x7 : Block 5 7 38912 := join b38912x6 b38976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39040x6 : Block 5 6 39040 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39104x6 : Block 5 6 39104 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39040x7 : Block 5 7 39040 := join b39040x6 b39104x6
noncomputable def b38912x8 : Block 5 8 38912 := join b38912x7 b39040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39680x6 : Block 5 6 39680 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39744x6 : Block 5 6 39744 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39680x7 : Block 5 7 39680 := join b39680x6 b39744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39808x6 : Block 5 6 39808 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39872x6 : Block 5 6 39872 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39808x7 : Block 5 7 39808 := join b39808x6 b39872x6
noncomputable def b39680x8 : Block 5 8 39680 := join b39680x7 b39808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40448x6 : Block 5 6 40448 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40512x6 : Block 5 6 40512 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40448x7 : Block 5 7 40448 := join b40448x6 b40512x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40576x6 : Block 5 6 40576 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40640x6 : Block 5 6 40640 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40576x7 : Block 5 7 40576 := join b40576x6 b40640x6
noncomputable def b40448x8 : Block 5 8 40448 := join b40448x7 b40576x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41216x6 : Block 5 6 41216 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41280x6 : Block 5 6 41280 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41216x7 : Block 5 7 41216 := join b41216x6 b41280x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41344x6 : Block 5 6 41344 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41408x6 : Block 5 6 41408 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41344x7 : Block 5 7 41344 := join b41344x6 b41408x6
noncomputable def b41216x8 : Block 5 8 41216 := join b41216x7 b41344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41984x6 : Block 5 6 41984 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42048x6 : Block 5 6 42048 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41984x7 : Block 5 7 41984 := join b41984x6 b42048x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42112x6 : Block 5 6 42112 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42176x6 : Block 5 6 42176 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42112x7 : Block 5 7 42112 := join b42112x6 b42176x6
noncomputable def b41984x8 : Block 5 8 41984 := join b41984x7 b42112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42752x6 : Block 5 6 42752 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42816x6 : Block 5 6 42816 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42752x7 : Block 5 7 42752 := join b42752x6 b42816x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42880x6 : Block 5 6 42880 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42944x6 : Block 5 6 42944 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42880x7 : Block 5 7 42880 := join b42880x6 b42944x6
noncomputable def b42752x8 : Block 5 8 42752 := join b42752x7 b42880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43520x6 : Block 5 6 43520 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43584x6 : Block 5 6 43584 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43520x7 : Block 5 7 43520 := join b43520x6 b43584x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43648x6 : Block 5 6 43648 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43712x6 : Block 5 6 43712 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43648x7 : Block 5 7 43648 := join b43648x6 b43712x6
noncomputable def b43520x8 : Block 5 8 43520 := join b43520x7 b43648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44288x6 : Block 5 6 44288 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44352x6 : Block 5 6 44352 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44288x7 : Block 5 7 44288 := join b44288x6 b44352x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44416x6 : Block 5 6 44416 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44480x6 : Block 5 6 44480 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44416x7 : Block 5 7 44416 := join b44416x6 b44480x6
noncomputable def b44288x8 : Block 5 8 44288 := join b44288x7 b44416x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45056x6 : Block 5 6 45056 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45120x6 : Block 5 6 45120 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45056x7 : Block 5 7 45056 := join b45056x6 b45120x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45184x6 : Block 5 6 45184 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45248x6 : Block 5 6 45248 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45184x7 : Block 5 7 45184 := join b45184x6 b45248x6
noncomputable def b45056x8 : Block 5 8 45056 := join b45056x7 b45184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45824x6 : Block 5 6 45824 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45888x6 : Block 5 6 45888 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45824x7 : Block 5 7 45824 := join b45824x6 b45888x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45952x6 : Block 5 6 45952 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46016x6 : Block 5 6 46016 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45952x7 : Block 5 7 45952 := join b45952x6 b46016x6
noncomputable def b45824x8 : Block 5 8 45824 := join b45824x7 b45952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46592x6 : Block 5 6 46592 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46656x6 : Block 5 6 46656 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46592x7 : Block 5 7 46592 := join b46592x6 b46656x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46720x6 : Block 5 6 46720 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46784x6 : Block 5 6 46784 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46720x7 : Block 5 7 46720 := join b46720x6 b46784x6
noncomputable def b46592x8 : Block 5 8 46592 := join b46592x7 b46720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47360x6 : Block 5 6 47360 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47424x6 : Block 5 6 47424 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47360x7 : Block 5 7 47360 := join b47360x6 b47424x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47488x6 : Block 5 6 47488 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47552x6 : Block 5 6 47552 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47488x7 : Block 5 7 47488 := join b47488x6 b47552x6
noncomputable def b47360x8 : Block 5 8 47360 := join b47360x7 b47488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48128x6 : Block 5 6 48128 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48192x6 : Block 5 6 48192 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48128x7 : Block 5 7 48128 := join b48128x6 b48192x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48256x6 : Block 5 6 48256 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48320x6 : Block 5 6 48320 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48256x7 : Block 5 7 48256 := join b48256x6 b48320x6
noncomputable def b48128x8 : Block 5 8 48128 := join b48128x7 b48256x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48896x6 : Block 5 6 48896 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48960x6 : Block 5 6 48960 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48896x7 : Block 5 7 48896 := join b48896x6 b48960x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49024x6 : Block 5 6 49024 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49088x6 : Block 5 6 49088 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49024x7 : Block 5 7 49024 := join b49024x6 b49088x6
noncomputable def b48896x8 : Block 5 8 48896 := join b48896x7 b49024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49664x6 : Block 5 6 49664 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49728x6 : Block 5 6 49728 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49664x7 : Block 5 7 49664 := join b49664x6 b49728x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49792x6 : Block 5 6 49792 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49856x6 : Block 5 6 49856 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49792x7 : Block 5 7 49792 := join b49792x6 b49856x6
noncomputable def b49664x8 : Block 5 8 49664 := join b49664x7 b49792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50432x6 : Block 5 6 50432 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50496x6 : Block 5 6 50496 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50432x7 : Block 5 7 50432 := join b50432x6 b50496x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50560x6 : Block 5 6 50560 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50624x6 : Block 5 6 50624 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50560x7 : Block 5 7 50560 := join b50560x6 b50624x6
noncomputable def b50432x8 : Block 5 8 50432 := join b50432x7 b50560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51200x6 : Block 5 6 51200 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51264x6 : Block 5 6 51264 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51200x7 : Block 5 7 51200 := join b51200x6 b51264x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51328x6 : Block 5 6 51328 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51392x6 : Block 5 6 51392 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51328x7 : Block 5 7 51328 := join b51328x6 b51392x6
noncomputable def b51200x8 : Block 5 8 51200 := join b51200x7 b51328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51968x6 : Block 5 6 51968 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52032x6 : Block 5 6 52032 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51968x7 : Block 5 7 51968 := join b51968x6 b52032x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52096x6 : Block 5 6 52096 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52160x6 : Block 5 6 52160 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52096x7 : Block 5 7 52096 := join b52096x6 b52160x6
noncomputable def b51968x8 : Block 5 8 51968 := join b51968x7 b52096x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52736x6 : Block 5 6 52736 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52800x6 : Block 5 6 52800 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52736x7 : Block 5 7 52736 := join b52736x6 b52800x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52864x6 : Block 5 6 52864 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52928x6 : Block 5 6 52928 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52864x7 : Block 5 7 52864 := join b52864x6 b52928x6
noncomputable def b52736x8 : Block 5 8 52736 := join b52736x7 b52864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53504x6 : Block 5 6 53504 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53568x6 : Block 5 6 53568 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53504x7 : Block 5 7 53504 := join b53504x6 b53568x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53632x6 : Block 5 6 53632 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53696x6 : Block 5 6 53696 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53632x7 : Block 5 7 53632 := join b53632x6 b53696x6
noncomputable def b53504x8 : Block 5 8 53504 := join b53504x7 b53632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54272x6 : Block 5 6 54272 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54336x6 : Block 5 6 54336 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54272x7 : Block 5 7 54272 := join b54272x6 b54336x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54400x6 : Block 5 6 54400 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54464x6 : Block 5 6 54464 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54400x7 : Block 5 7 54400 := join b54400x6 b54464x6
noncomputable def b54272x8 : Block 5 8 54272 := join b54272x7 b54400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55040x6 : Block 5 6 55040 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55104x6 : Block 5 6 55104 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55040x7 : Block 5 7 55040 := join b55040x6 b55104x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55168x6 : Block 5 6 55168 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55232x6 : Block 5 6 55232 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55168x7 : Block 5 7 55168 := join b55168x6 b55232x6
noncomputable def b55040x8 : Block 5 8 55040 := join b55040x7 b55168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55808x6 : Block 5 6 55808 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55872x6 : Block 5 6 55872 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55808x7 : Block 5 7 55808 := join b55808x6 b55872x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55936x6 : Block 5 6 55936 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56000x6 : Block 5 6 56000 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55936x7 : Block 5 7 55936 := join b55936x6 b56000x6
noncomputable def b55808x8 : Block 5 8 55808 := join b55808x7 b55936x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56576x6 : Block 5 6 56576 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56640x6 : Block 5 6 56640 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56576x7 : Block 5 7 56576 := join b56576x6 b56640x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56704x6 : Block 5 6 56704 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56768x6 : Block 5 6 56768 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56704x7 : Block 5 7 56704 := join b56704x6 b56768x6
noncomputable def b56576x8 : Block 5 8 56576 := join b56576x7 b56704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57344x6 : Block 5 6 57344 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57408x6 : Block 5 6 57408 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57344x7 : Block 5 7 57344 := join b57344x6 b57408x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57472x6 : Block 5 6 57472 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57536x6 : Block 5 6 57536 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57472x7 : Block 5 7 57472 := join b57472x6 b57536x6
noncomputable def b57344x8 : Block 5 8 57344 := join b57344x7 b57472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58112x6 : Block 5 6 58112 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58176x6 : Block 5 6 58176 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58112x7 : Block 5 7 58112 := join b58112x6 b58176x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58240x6 : Block 5 6 58240 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58304x6 : Block 5 6 58304 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58240x7 : Block 5 7 58240 := join b58240x6 b58304x6
noncomputable def b58112x8 : Block 5 8 58112 := join b58112x7 b58240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58880x6 : Block 5 6 58880 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58944x6 : Block 5 6 58944 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58880x7 : Block 5 7 58880 := join b58880x6 b58944x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59008x6 : Block 5 6 59008 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59072x6 : Block 5 6 59072 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59008x7 : Block 5 7 59008 := join b59008x6 b59072x6
noncomputable def b58880x8 : Block 5 8 58880 := join b58880x7 b59008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59648x6 : Block 5 6 59648 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59712x6 : Block 5 6 59712 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59648x7 : Block 5 7 59648 := join b59648x6 b59712x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59776x6 : Block 5 6 59776 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59840x6 : Block 5 6 59840 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59776x7 : Block 5 7 59776 := join b59776x6 b59840x6
noncomputable def b59648x8 : Block 5 8 59648 := join b59648x7 b59776x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60416x6 : Block 5 6 60416 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60480x6 : Block 5 6 60480 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60416x7 : Block 5 7 60416 := join b60416x6 b60480x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60544x6 : Block 5 6 60544 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60608x6 : Block 5 6 60608 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60544x7 : Block 5 7 60544 := join b60544x6 b60608x6
noncomputable def b60416x8 : Block 5 8 60416 := join b60416x7 b60544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61184x6 : Block 5 6 61184 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61248x6 : Block 5 6 61248 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61184x7 : Block 5 7 61184 := join b61184x6 b61248x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61312x6 : Block 5 6 61312 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61376x6 : Block 5 6 61376 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61312x7 : Block 5 7 61312 := join b61312x6 b61376x6
noncomputable def b61184x8 : Block 5 8 61184 := join b61184x7 b61312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61952x6 : Block 5 6 61952 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62016x6 : Block 5 6 62016 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61952x7 : Block 5 7 61952 := join b61952x6 b62016x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62080x6 : Block 5 6 62080 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62144x6 : Block 5 6 62144 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62080x7 : Block 5 7 62080 := join b62080x6 b62144x6
noncomputable def b61952x8 : Block 5 8 61952 := join b61952x7 b62080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62720x6 : Block 5 6 62720 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62784x6 : Block 5 6 62784 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62720x7 : Block 5 7 62720 := join b62720x6 b62784x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62848x6 : Block 5 6 62848 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62912x6 : Block 5 6 62912 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62848x7 : Block 5 7 62848 := join b62848x6 b62912x6
noncomputable def b62720x8 : Block 5 8 62720 := join b62720x7 b62848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63488x6 : Block 5 6 63488 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63552x6 : Block 5 6 63552 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63488x7 : Block 5 7 63488 := join b63488x6 b63552x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63616x6 : Block 5 6 63616 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63680x6 : Block 5 6 63680 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63616x7 : Block 5 7 63616 := join b63616x6 b63680x6
noncomputable def b63488x8 : Block 5 8 63488 := join b63488x7 b63616x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64256x6 : Block 5 6 64256 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64320x6 : Block 5 6 64320 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64256x7 : Block 5 7 64256 := join b64256x6 b64320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64384x6 : Block 5 6 64384 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64448x6 : Block 5 6 64448 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64384x7 : Block 5 7 64384 := join b64384x6 b64448x6
noncomputable def b64256x8 : Block 5 8 64256 := join b64256x7 b64384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65024x6 : Block 5 6 65024 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65088x6 : Block 5 6 65088 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65024x7 : Block 5 7 65024 := join b65024x6 b65088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65152x6 : Block 5 6 65152 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65216x6 : Block 5 6 65216 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65152x7 : Block 5 7 65152 := join b65152x6 b65216x6
noncomputable def b65024x8 : Block 5 8 65024 := join b65024x7 b65152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65792x6 : Block 5 6 65792 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65856x6 : Block 5 6 65856 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65792x7 : Block 5 7 65792 := join b65792x6 b65856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65920x6 : Block 5 6 65920 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65984x6 : Block 5 6 65984 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65920x7 : Block 5 7 65920 := join b65920x6 b65984x6
noncomputable def b65792x8 : Block 5 8 65792 := join b65792x7 b65920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66560x6 : Block 5 6 66560 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66624x6 : Block 5 6 66624 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66560x7 : Block 5 7 66560 := join b66560x6 b66624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66688x6 : Block 5 6 66688 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66752x6 : Block 5 6 66752 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b66688x7 : Block 5 7 66688 := join b66688x6 b66752x6
noncomputable def b66560x8 : Block 5 8 66560 := join b66560x7 b66688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67328x6 : Block 5 6 67328 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67392x6 : Block 5 6 67392 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67328x7 : Block 5 7 67328 := join b67328x6 b67392x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67456x6 : Block 5 6 67456 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67520x6 : Block 5 6 67520 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67456x7 : Block 5 7 67456 := join b67456x6 b67520x6
noncomputable def b67328x8 : Block 5 8 67328 := join b67328x7 b67456x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68096x6 : Block 5 6 68096 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68160x6 : Block 5 6 68160 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68096x7 : Block 5 7 68096 := join b68096x6 b68160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68224x6 : Block 5 6 68224 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68288x6 : Block 5 6 68288 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68224x7 : Block 5 7 68224 := join b68224x6 b68288x6
noncomputable def b68096x8 : Block 5 8 68096 := join b68096x7 b68224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68864x6 : Block 5 6 68864 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68928x6 : Block 5 6 68928 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68864x7 : Block 5 7 68864 := join b68864x6 b68928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68992x6 : Block 5 6 68992 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69056x6 : Block 5 6 69056 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68992x7 : Block 5 7 68992 := join b68992x6 b69056x6
noncomputable def b68864x8 : Block 5 8 68864 := join b68864x7 b68992x7

end AP3361.Q5Hist
