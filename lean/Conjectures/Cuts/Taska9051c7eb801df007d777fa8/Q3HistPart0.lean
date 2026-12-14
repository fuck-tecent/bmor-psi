import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q3Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0x7 : Block 3 7 0 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128x7 : Block 3 7 128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b0x8 : Block 3 8 0 := join b0x7 b128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1280x7 : Block 3 7 1280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1408x7 : Block 3 7 1408 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1280x8 : Block 3 8 1280 := join b1280x7 b1408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2560x7 : Block 3 7 2560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2688x7 : Block 3 7 2688 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2560x8 : Block 3 8 2560 := join b2560x7 b2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3840x7 : Block 3 7 3840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3968x7 : Block 3 7 3968 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3840x8 : Block 3 8 3840 := join b3840x7 b3968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5120x7 : Block 3 7 5120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5248x7 : Block 3 7 5248 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5120x8 : Block 3 8 5120 := join b5120x7 b5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6400x7 : Block 3 7 6400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6528x7 : Block 3 7 6528 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6400x8 : Block 3 8 6400 := join b6400x7 b6528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7680x7 : Block 3 7 7680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7808x7 : Block 3 7 7808 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7680x8 : Block 3 8 7680 := join b7680x7 b7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8960x7 : Block 3 7 8960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9088x7 : Block 3 7 9088 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8960x8 : Block 3 8 8960 := join b8960x7 b9088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10240x7 : Block 3 7 10240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10368x7 : Block 3 7 10368 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10240x8 : Block 3 8 10240 := join b10240x7 b10368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11520x7 : Block 3 7 11520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11648x7 : Block 3 7 11648 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11520x8 : Block 3 8 11520 := join b11520x7 b11648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12800x7 : Block 3 7 12800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12928x7 : Block 3 7 12928 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12800x8 : Block 3 8 12800 := join b12800x7 b12928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14080x7 : Block 3 7 14080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14208x7 : Block 3 7 14208 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14080x8 : Block 3 8 14080 := join b14080x7 b14208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15360x7 : Block 3 7 15360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15488x7 : Block 3 7 15488 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15360x8 : Block 3 8 15360 := join b15360x7 b15488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16640x7 : Block 3 7 16640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16768x7 : Block 3 7 16768 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16640x8 : Block 3 8 16640 := join b16640x7 b16768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17920x7 : Block 3 7 17920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18048x7 : Block 3 7 18048 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17920x8 : Block 3 8 17920 := join b17920x7 b18048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19200x7 : Block 3 7 19200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19328x7 : Block 3 7 19328 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19200x8 : Block 3 8 19200 := join b19200x7 b19328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20480x7 : Block 3 7 20480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20608x7 : Block 3 7 20608 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20480x8 : Block 3 8 20480 := join b20480x7 b20608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21760x7 : Block 3 7 21760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21888x7 : Block 3 7 21888 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b21760x8 : Block 3 8 21760 := join b21760x7 b21888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23040x7 : Block 3 7 23040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23168x7 : Block 3 7 23168 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23040x8 : Block 3 8 23040 := join b23040x7 b23168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24320x7 : Block 3 7 24320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24448x7 : Block 3 7 24448 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24320x8 : Block 3 8 24320 := join b24320x7 b24448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25600x7 : Block 3 7 25600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25728x7 : Block 3 7 25728 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25600x8 : Block 3 8 25600 := join b25600x7 b25728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26880x7 : Block 3 7 26880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27008x7 : Block 3 7 27008 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26880x8 : Block 3 8 26880 := join b26880x7 b27008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28160x7 : Block 3 7 28160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28288x7 : Block 3 7 28288 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28160x8 : Block 3 8 28160 := join b28160x7 b28288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29440x7 : Block 3 7 29440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29568x7 : Block 3 7 29568 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29440x8 : Block 3 8 29440 := join b29440x7 b29568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30720x7 : Block 3 7 30720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30848x7 : Block 3 7 30848 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30720x8 : Block 3 8 30720 := join b30720x7 b30848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32000x7 : Block 3 7 32000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32128x7 : Block 3 7 32128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32000x8 : Block 3 8 32000 := join b32000x7 b32128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33280x7 : Block 3 7 33280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33408x7 : Block 3 7 33408 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b33280x8 : Block 3 8 33280 := join b33280x7 b33408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34560x7 : Block 3 7 34560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34688x7 : Block 3 7 34688 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b34560x8 : Block 3 8 34560 := join b34560x7 b34688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35840x7 : Block 3 7 35840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35968x7 : Block 3 7 35968 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b35840x8 : Block 3 8 35840 := join b35840x7 b35968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37120x7 : Block 3 7 37120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37248x7 : Block 3 7 37248 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b37120x8 : Block 3 8 37120 := join b37120x7 b37248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38400x7 : Block 3 7 38400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38528x7 : Block 3 7 38528 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b38400x8 : Block 3 8 38400 := join b38400x7 b38528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39680x7 : Block 3 7 39680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39808x7 : Block 3 7 39808 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b39680x8 : Block 3 8 39680 := join b39680x7 b39808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40960x7 : Block 3 7 40960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41088x7 : Block 3 7 41088 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b40960x8 : Block 3 8 40960 := join b40960x7 b41088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42240x7 : Block 3 7 42240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42368x7 : Block 3 7 42368 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b42240x8 : Block 3 8 42240 := join b42240x7 b42368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43520x7 : Block 3 7 43520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43648x7 : Block 3 7 43648 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b43520x8 : Block 3 8 43520 := join b43520x7 b43648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44800x7 : Block 3 7 44800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44928x7 : Block 3 7 44928 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b44800x8 : Block 3 8 44800 := join b44800x7 b44928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46080x7 : Block 3 7 46080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46208x7 : Block 3 7 46208 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b46080x8 : Block 3 8 46080 := join b46080x7 b46208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47360x7 : Block 3 7 47360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47488x7 : Block 3 7 47488 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b47360x8 : Block 3 8 47360 := join b47360x7 b47488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48640x7 : Block 3 7 48640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48768x7 : Block 3 7 48768 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b48640x8 : Block 3 8 48640 := join b48640x7 b48768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49920x7 : Block 3 7 49920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50048x7 : Block 3 7 50048 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b49920x8 : Block 3 8 49920 := join b49920x7 b50048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51200x7 : Block 3 7 51200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51328x7 : Block 3 7 51328 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b51200x8 : Block 3 8 51200 := join b51200x7 b51328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52480x7 : Block 3 7 52480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52608x7 : Block 3 7 52608 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b52480x8 : Block 3 8 52480 := join b52480x7 b52608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53760x7 : Block 3 7 53760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53888x7 : Block 3 7 53888 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b53760x8 : Block 3 8 53760 := join b53760x7 b53888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55040x7 : Block 3 7 55040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55168x7 : Block 3 7 55168 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b55040x8 : Block 3 8 55040 := join b55040x7 b55168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56320x7 : Block 3 7 56320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56448x7 : Block 3 7 56448 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b56320x8 : Block 3 8 56320 := join b56320x7 b56448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57600x7 : Block 3 7 57600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57728x7 : Block 3 7 57728 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b57600x8 : Block 3 8 57600 := join b57600x7 b57728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58880x7 : Block 3 7 58880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59008x7 : Block 3 7 59008 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b58880x8 : Block 3 8 58880 := join b58880x7 b59008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60160x7 : Block 3 7 60160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60288x7 : Block 3 7 60288 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b60160x8 : Block 3 8 60160 := join b60160x7 b60288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61440x7 : Block 3 7 61440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61568x7 : Block 3 7 61568 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b61440x8 : Block 3 8 61440 := join b61440x7 b61568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62720x7 : Block 3 7 62720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62848x7 : Block 3 7 62848 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b62720x8 : Block 3 8 62720 := join b62720x7 b62848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64000x7 : Block 3 7 64000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64128x7 : Block 3 7 64128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b64000x8 : Block 3 8 64000 := join b64000x7 b64128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65280x7 : Block 3 7 65280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65408x7 : Block 3 7 65408 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b65280x8 : Block 3 8 65280 := join b65280x7 b65408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66560x6 : Block 3 6 66560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66624x6 : Block 3 6 66624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66560x7 : Block 3 7 66560 := join b66560x6 b66624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66688x6 : Block 3 6 66688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66752x6 : Block 3 6 66752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66688x7 : Block 3 7 66688 := join b66688x6 b66752x6
noncomputable def b66560x8 : Block 3 8 66560 := join b66560x7 b66688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67840x6 : Block 3 6 67840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67904x6 : Block 3 6 67904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67840x7 : Block 3 7 67840 := join b67840x6 b67904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67968x6 : Block 3 6 67968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68032x6 : Block 3 6 68032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67968x7 : Block 3 7 67968 := join b67968x6 b68032x6
noncomputable def b67840x8 : Block 3 8 67840 := join b67840x7 b67968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69120x6 : Block 3 6 69120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69184x6 : Block 3 6 69184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69120x7 : Block 3 7 69120 := join b69120x6 b69184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69248x6 : Block 3 6 69248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69312x6 : Block 3 6 69312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69248x7 : Block 3 7 69248 := join b69248x6 b69312x6
noncomputable def b69120x8 : Block 3 8 69120 := join b69120x7 b69248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70400x6 : Block 3 6 70400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70464x6 : Block 3 6 70464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70400x7 : Block 3 7 70400 := join b70400x6 b70464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70528x6 : Block 3 6 70528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70592x6 : Block 3 6 70592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70528x7 : Block 3 7 70528 := join b70528x6 b70592x6
noncomputable def b70400x8 : Block 3 8 70400 := join b70400x7 b70528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71680x6 : Block 3 6 71680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71744x6 : Block 3 6 71744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71680x7 : Block 3 7 71680 := join b71680x6 b71744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71808x6 : Block 3 6 71808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71872x6 : Block 3 6 71872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71808x7 : Block 3 7 71808 := join b71808x6 b71872x6
noncomputable def b71680x8 : Block 3 8 71680 := join b71680x7 b71808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72960x6 : Block 3 6 72960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73024x6 : Block 3 6 73024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72960x7 : Block 3 7 72960 := join b72960x6 b73024x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73088x6 : Block 3 6 73088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73152x6 : Block 3 6 73152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73088x7 : Block 3 7 73088 := join b73088x6 b73152x6
noncomputable def b72960x8 : Block 3 8 72960 := join b72960x7 b73088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74240x6 : Block 3 6 74240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74304x6 : Block 3 6 74304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74240x7 : Block 3 7 74240 := join b74240x6 b74304x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74368x6 : Block 3 6 74368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74432x6 : Block 3 6 74432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74368x7 : Block 3 7 74368 := join b74368x6 b74432x6
noncomputable def b74240x8 : Block 3 8 74240 := join b74240x7 b74368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75520x6 : Block 3 6 75520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75584x6 : Block 3 6 75584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75520x7 : Block 3 7 75520 := join b75520x6 b75584x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75648x6 : Block 3 6 75648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75712x6 : Block 3 6 75712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75648x7 : Block 3 7 75648 := join b75648x6 b75712x6
noncomputable def b75520x8 : Block 3 8 75520 := join b75520x7 b75648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76800x6 : Block 3 6 76800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76864x6 : Block 3 6 76864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76800x7 : Block 3 7 76800 := join b76800x6 b76864x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76928x6 : Block 3 6 76928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76992x6 : Block 3 6 76992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76928x7 : Block 3 7 76928 := join b76928x6 b76992x6
noncomputable def b76800x8 : Block 3 8 76800 := join b76800x7 b76928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78080x6 : Block 3 6 78080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78144x6 : Block 3 6 78144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78080x7 : Block 3 7 78080 := join b78080x6 b78144x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78208x6 : Block 3 6 78208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78272x6 : Block 3 6 78272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78208x7 : Block 3 7 78208 := join b78208x6 b78272x6
noncomputable def b78080x8 : Block 3 8 78080 := join b78080x7 b78208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79360x6 : Block 3 6 79360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79424x6 : Block 3 6 79424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79360x7 : Block 3 7 79360 := join b79360x6 b79424x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79488x6 : Block 3 6 79488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79552x6 : Block 3 6 79552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79488x7 : Block 3 7 79488 := join b79488x6 b79552x6
noncomputable def b79360x8 : Block 3 8 79360 := join b79360x7 b79488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80640x6 : Block 3 6 80640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80704x6 : Block 3 6 80704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80640x7 : Block 3 7 80640 := join b80640x6 b80704x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80768x6 : Block 3 6 80768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80832x6 : Block 3 6 80832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80768x7 : Block 3 7 80768 := join b80768x6 b80832x6
noncomputable def b80640x8 : Block 3 8 80640 := join b80640x7 b80768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81920x6 : Block 3 6 81920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81984x6 : Block 3 6 81984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81920x7 : Block 3 7 81920 := join b81920x6 b81984x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82048x6 : Block 3 6 82048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82112x6 : Block 3 6 82112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82048x7 : Block 3 7 82048 := join b82048x6 b82112x6
noncomputable def b81920x8 : Block 3 8 81920 := join b81920x7 b82048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83200x6 : Block 3 6 83200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83264x6 : Block 3 6 83264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83200x7 : Block 3 7 83200 := join b83200x6 b83264x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83328x6 : Block 3 6 83328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83392x6 : Block 3 6 83392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83328x7 : Block 3 7 83328 := join b83328x6 b83392x6
noncomputable def b83200x8 : Block 3 8 83200 := join b83200x7 b83328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84480x6 : Block 3 6 84480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84544x6 : Block 3 6 84544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84480x7 : Block 3 7 84480 := join b84480x6 b84544x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84608x6 : Block 3 6 84608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84672x6 : Block 3 6 84672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84608x7 : Block 3 7 84608 := join b84608x6 b84672x6
noncomputable def b84480x8 : Block 3 8 84480 := join b84480x7 b84608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85760x6 : Block 3 6 85760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85824x6 : Block 3 6 85824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b85760x7 : Block 3 7 85760 := join b85760x6 b85824x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85888x6 : Block 3 6 85888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85952x6 : Block 3 6 85952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b85888x7 : Block 3 7 85888 := join b85888x6 b85952x6
noncomputable def b85760x8 : Block 3 8 85760 := join b85760x7 b85888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87040x6 : Block 3 6 87040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87104x6 : Block 3 6 87104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87040x7 : Block 3 7 87040 := join b87040x6 b87104x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87168x6 : Block 3 6 87168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87232x6 : Block 3 6 87232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87168x7 : Block 3 7 87168 := join b87168x6 b87232x6
noncomputable def b87040x8 : Block 3 8 87040 := join b87040x7 b87168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88320x6 : Block 3 6 88320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88384x6 : Block 3 6 88384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88320x7 : Block 3 7 88320 := join b88320x6 b88384x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88448x6 : Block 3 6 88448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88512x6 : Block 3 6 88512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88448x7 : Block 3 7 88448 := join b88448x6 b88512x6
noncomputable def b88320x8 : Block 3 8 88320 := join b88320x7 b88448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89600x6 : Block 3 6 89600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89664x6 : Block 3 6 89664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89600x7 : Block 3 7 89600 := join b89600x6 b89664x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89728x6 : Block 3 6 89728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89792x6 : Block 3 6 89792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89728x7 : Block 3 7 89728 := join b89728x6 b89792x6
noncomputable def b89600x8 : Block 3 8 89600 := join b89600x7 b89728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90880x6 : Block 3 6 90880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90944x6 : Block 3 6 90944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b90880x7 : Block 3 7 90880 := join b90880x6 b90944x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91008x6 : Block 3 6 91008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91072x6 : Block 3 6 91072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91008x7 : Block 3 7 91008 := join b91008x6 b91072x6
noncomputable def b90880x8 : Block 3 8 90880 := join b90880x7 b91008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92160x6 : Block 3 6 92160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92224x6 : Block 3 6 92224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92160x7 : Block 3 7 92160 := join b92160x6 b92224x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92288x6 : Block 3 6 92288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92352x6 : Block 3 6 92352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92288x7 : Block 3 7 92288 := join b92288x6 b92352x6
noncomputable def b92160x8 : Block 3 8 92160 := join b92160x7 b92288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93440x6 : Block 3 6 93440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93504x6 : Block 3 6 93504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93440x7 : Block 3 7 93440 := join b93440x6 b93504x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93568x6 : Block 3 6 93568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93632x6 : Block 3 6 93632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93568x7 : Block 3 7 93568 := join b93568x6 b93632x6
noncomputable def b93440x8 : Block 3 8 93440 := join b93440x7 b93568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94720x6 : Block 3 6 94720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94784x6 : Block 3 6 94784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94720x7 : Block 3 7 94720 := join b94720x6 b94784x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94848x6 : Block 3 6 94848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94912x6 : Block 3 6 94912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94848x7 : Block 3 7 94848 := join b94848x6 b94912x6
noncomputable def b94720x8 : Block 3 8 94720 := join b94720x7 b94848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96000x6 : Block 3 6 96000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96064x6 : Block 3 6 96064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96000x7 : Block 3 7 96000 := join b96000x6 b96064x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96128x6 : Block 3 6 96128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96192x6 : Block 3 6 96192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96128x7 : Block 3 7 96128 := join b96128x6 b96192x6
noncomputable def b96000x8 : Block 3 8 96000 := join b96000x7 b96128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97280x6 : Block 3 6 97280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97344x6 : Block 3 6 97344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97280x7 : Block 3 7 97280 := join b97280x6 b97344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97408x6 : Block 3 6 97408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97472x6 : Block 3 6 97472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97408x7 : Block 3 7 97408 := join b97408x6 b97472x6
noncomputable def b97280x8 : Block 3 8 97280 := join b97280x7 b97408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98560x6 : Block 3 6 98560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98624x6 : Block 3 6 98624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98560x7 : Block 3 7 98560 := join b98560x6 b98624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98688x6 : Block 3 6 98688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98752x6 : Block 3 6 98752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98688x7 : Block 3 7 98688 := join b98688x6 b98752x6
noncomputable def b98560x8 : Block 3 8 98560 := join b98560x7 b98688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99840x6 : Block 3 6 99840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99904x6 : Block 3 6 99904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99840x7 : Block 3 7 99840 := join b99840x6 b99904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99968x6 : Block 3 6 99968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100032x6 : Block 3 6 100032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99968x7 : Block 3 7 99968 := join b99968x6 b100032x6
noncomputable def b99840x8 : Block 3 8 99840 := join b99840x7 b99968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101120x6 : Block 3 6 101120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101184x6 : Block 3 6 101184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101120x7 : Block 3 7 101120 := join b101120x6 b101184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101248x6 : Block 3 6 101248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101312x6 : Block 3 6 101312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101248x7 : Block 3 7 101248 := join b101248x6 b101312x6
noncomputable def b101120x8 : Block 3 8 101120 := join b101120x7 b101248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102400x6 : Block 3 6 102400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102464x6 : Block 3 6 102464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102400x7 : Block 3 7 102400 := join b102400x6 b102464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102528x6 : Block 3 6 102528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102592x6 : Block 3 6 102592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102528x7 : Block 3 7 102528 := join b102528x6 b102592x6
noncomputable def b102400x8 : Block 3 8 102400 := join b102400x7 b102528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103680x6 : Block 3 6 103680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103744x6 : Block 3 6 103744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103680x7 : Block 3 7 103680 := join b103680x6 b103744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103808x6 : Block 3 6 103808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103872x6 : Block 3 6 103872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103808x7 : Block 3 7 103808 := join b103808x6 b103872x6
noncomputable def b103680x8 : Block 3 8 103680 := join b103680x7 b103808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104960x6 : Block 3 6 104960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105024x6 : Block 3 6 105024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104960x7 : Block 3 7 104960 := join b104960x6 b105024x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105088x6 : Block 3 6 105088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105152x6 : Block 3 6 105152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105088x7 : Block 3 7 105088 := join b105088x6 b105152x6
noncomputable def b104960x8 : Block 3 8 104960 := join b104960x7 b105088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106240x6 : Block 3 6 106240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106304x6 : Block 3 6 106304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106240x7 : Block 3 7 106240 := join b106240x6 b106304x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106368x6 : Block 3 6 106368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106432x6 : Block 3 6 106432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106368x7 : Block 3 7 106368 := join b106368x6 b106432x6
noncomputable def b106240x8 : Block 3 8 106240 := join b106240x7 b106368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107520x6 : Block 3 6 107520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107584x6 : Block 3 6 107584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107520x7 : Block 3 7 107520 := join b107520x6 b107584x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107648x6 : Block 3 6 107648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107712x6 : Block 3 6 107712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107648x7 : Block 3 7 107648 := join b107648x6 b107712x6
noncomputable def b107520x8 : Block 3 8 107520 := join b107520x7 b107648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108800x6 : Block 3 6 108800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108864x6 : Block 3 6 108864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108800x7 : Block 3 7 108800 := join b108800x6 b108864x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108928x6 : Block 3 6 108928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108992x6 : Block 3 6 108992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108928x7 : Block 3 7 108928 := join b108928x6 b108992x6
noncomputable def b108800x8 : Block 3 8 108800 := join b108800x7 b108928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110080x6 : Block 3 6 110080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110144x6 : Block 3 6 110144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110080x7 : Block 3 7 110080 := join b110080x6 b110144x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110208x6 : Block 3 6 110208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110272x6 : Block 3 6 110272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110208x7 : Block 3 7 110208 := join b110208x6 b110272x6
noncomputable def b110080x8 : Block 3 8 110080 := join b110080x7 b110208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111360x6 : Block 3 6 111360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111424x6 : Block 3 6 111424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111360x7 : Block 3 7 111360 := join b111360x6 b111424x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111488x6 : Block 3 6 111488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111552x6 : Block 3 6 111552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111488x7 : Block 3 7 111488 := join b111488x6 b111552x6
noncomputable def b111360x8 : Block 3 8 111360 := join b111360x7 b111488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112640x6 : Block 3 6 112640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112704x6 : Block 3 6 112704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112640x7 : Block 3 7 112640 := join b112640x6 b112704x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112768x6 : Block 3 6 112768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112832x6 : Block 3 6 112832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112768x7 : Block 3 7 112768 := join b112768x6 b112832x6
noncomputable def b112640x8 : Block 3 8 112640 := join b112640x7 b112768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113920x6 : Block 3 6 113920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113984x6 : Block 3 6 113984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113920x7 : Block 3 7 113920 := join b113920x6 b113984x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114048x6 : Block 3 6 114048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114112x6 : Block 3 6 114112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114048x7 : Block 3 7 114048 := join b114048x6 b114112x6
noncomputable def b113920x8 : Block 3 8 113920 := join b113920x7 b114048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115200x6 : Block 3 6 115200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115264x6 : Block 3 6 115264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115200x7 : Block 3 7 115200 := join b115200x6 b115264x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115328x6 : Block 3 6 115328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115392x6 : Block 3 6 115392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115328x7 : Block 3 7 115328 := join b115328x6 b115392x6
noncomputable def b115200x8 : Block 3 8 115200 := join b115200x7 b115328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116480x6 : Block 3 6 116480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116544x6 : Block 3 6 116544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116480x7 : Block 3 7 116480 := join b116480x6 b116544x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116608x6 : Block 3 6 116608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116672x6 : Block 3 6 116672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116608x7 : Block 3 7 116608 := join b116608x6 b116672x6
noncomputable def b116480x8 : Block 3 8 116480 := join b116480x7 b116608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117760x6 : Block 3 6 117760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117824x6 : Block 3 6 117824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b117760x7 : Block 3 7 117760 := join b117760x6 b117824x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117888x6 : Block 3 6 117888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117952x6 : Block 3 6 117952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b117888x7 : Block 3 7 117888 := join b117888x6 b117952x6
noncomputable def b117760x8 : Block 3 8 117760 := join b117760x7 b117888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119040x6 : Block 3 6 119040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119104x6 : Block 3 6 119104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119040x7 : Block 3 7 119040 := join b119040x6 b119104x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119168x6 : Block 3 6 119168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119232x6 : Block 3 6 119232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119168x7 : Block 3 7 119168 := join b119168x6 b119232x6
noncomputable def b119040x8 : Block 3 8 119040 := join b119040x7 b119168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120320x6 : Block 3 6 120320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120384x6 : Block 3 6 120384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120320x7 : Block 3 7 120320 := join b120320x6 b120384x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120448x6 : Block 3 6 120448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120512x6 : Block 3 6 120512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120448x7 : Block 3 7 120448 := join b120448x6 b120512x6
noncomputable def b120320x8 : Block 3 8 120320 := join b120320x7 b120448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121600x6 : Block 3 6 121600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121664x6 : Block 3 6 121664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121600x7 : Block 3 7 121600 := join b121600x6 b121664x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121728x6 : Block 3 6 121728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121792x6 : Block 3 6 121792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121728x7 : Block 3 7 121728 := join b121728x6 b121792x6
noncomputable def b121600x8 : Block 3 8 121600 := join b121600x7 b121728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122880x6 : Block 3 6 122880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122944x6 : Block 3 6 122944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b122880x7 : Block 3 7 122880 := join b122880x6 b122944x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123008x6 : Block 3 6 123008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123072x6 : Block 3 6 123072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123008x7 : Block 3 7 123008 := join b123008x6 b123072x6
noncomputable def b122880x8 : Block 3 8 122880 := join b122880x7 b123008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124160x6 : Block 3 6 124160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124224x6 : Block 3 6 124224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124160x7 : Block 3 7 124160 := join b124160x6 b124224x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124288x6 : Block 3 6 124288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124352x6 : Block 3 6 124352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124288x7 : Block 3 7 124288 := join b124288x6 b124352x6
noncomputable def b124160x8 : Block 3 8 124160 := join b124160x7 b124288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125440x6 : Block 3 6 125440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125504x6 : Block 3 6 125504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125440x7 : Block 3 7 125440 := join b125440x6 b125504x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125568x6 : Block 3 6 125568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125632x6 : Block 3 6 125632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125568x7 : Block 3 7 125568 := join b125568x6 b125632x6
noncomputable def b125440x8 : Block 3 8 125440 := join b125440x7 b125568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126720x6 : Block 3 6 126720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126784x6 : Block 3 6 126784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126720x7 : Block 3 7 126720 := join b126720x6 b126784x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126848x6 : Block 3 6 126848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126912x6 : Block 3 6 126912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126848x7 : Block 3 7 126848 := join b126848x6 b126912x6
noncomputable def b126720x8 : Block 3 8 126720 := join b126720x7 b126848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128000x6 : Block 3 6 128000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128064x6 : Block 3 6 128064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128000x7 : Block 3 7 128000 := join b128000x6 b128064x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128128x6 : Block 3 6 128128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128192x6 : Block 3 6 128192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128128x7 : Block 3 7 128128 := join b128128x6 b128192x6
noncomputable def b128000x8 : Block 3 8 128000 := join b128000x7 b128128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129280x6 : Block 3 6 129280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129344x6 : Block 3 6 129344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129280x7 : Block 3 7 129280 := join b129280x6 b129344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129408x6 : Block 3 6 129408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129472x6 : Block 3 6 129472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129408x7 : Block 3 7 129408 := join b129408x6 b129472x6
noncomputable def b129280x8 : Block 3 8 129280 := join b129280x7 b129408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130560x6 : Block 3 6 130560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130624x6 : Block 3 6 130624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130560x7 : Block 3 7 130560 := join b130560x6 b130624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130688x6 : Block 3 6 130688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130752x6 : Block 3 6 130752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130688x7 : Block 3 7 130688 := join b130688x6 b130752x6
noncomputable def b130560x8 : Block 3 8 130560 := join b130560x7 b130688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131840x6 : Block 3 6 131840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131904x6 : Block 3 6 131904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131840x7 : Block 3 7 131840 := join b131840x6 b131904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131968x6 : Block 3 6 131968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132032x6 : Block 3 6 132032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131968x7 : Block 3 7 131968 := join b131968x6 b132032x6
noncomputable def b131840x8 : Block 3 8 131840 := join b131840x7 b131968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133120x6 : Block 3 6 133120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133184x6 : Block 3 6 133184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133120x7 : Block 3 7 133120 := join b133120x6 b133184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133248x6 : Block 3 6 133248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133312x6 : Block 3 6 133312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133248x7 : Block 3 7 133248 := join b133248x6 b133312x6
noncomputable def b133120x8 : Block 3 8 133120 := join b133120x7 b133248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134400x6 : Block 3 6 134400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134464x6 : Block 3 6 134464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134400x7 : Block 3 7 134400 := join b134400x6 b134464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134528x6 : Block 3 6 134528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134592x6 : Block 3 6 134592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134528x7 : Block 3 7 134528 := join b134528x6 b134592x6
noncomputable def b134400x8 : Block 3 8 134400 := join b134400x7 b134528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135680x6 : Block 3 6 135680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135744x6 : Block 3 6 135744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135680x7 : Block 3 7 135680 := join b135680x6 b135744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135808x6 : Block 3 6 135808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135872x6 : Block 3 6 135872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135808x7 : Block 3 7 135808 := join b135808x6 b135872x6
noncomputable def b135680x8 : Block 3 8 135680 := join b135680x7 b135808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136960x6 : Block 3 6 136960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137024x6 : Block 3 6 137024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136960x7 : Block 3 7 136960 := join b136960x6 b137024x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137088x6 : Block 3 6 137088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137152x6 : Block 3 6 137152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137088x7 : Block 3 7 137088 := join b137088x6 b137152x6
noncomputable def b136960x8 : Block 3 8 136960 := join b136960x7 b137088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138240x6 : Block 3 6 138240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138304x6 : Block 3 6 138304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138240x7 : Block 3 7 138240 := join b138240x6 b138304x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138368x6 : Block 3 6 138368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138432x6 : Block 3 6 138432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138368x7 : Block 3 7 138368 := join b138368x6 b138432x6
noncomputable def b138240x8 : Block 3 8 138240 := join b138240x7 b138368x7

end AP3361.Q3Hist
