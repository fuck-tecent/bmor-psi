import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q3Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b512x7 : Block 3 7 512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b640x7 : Block 3 7 640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b512x8 : Block 3 8 512 := join b512x7 b640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1792x7 : Block 3 7 1792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1920x7 : Block 3 7 1920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1792x8 : Block 3 8 1792 := join b1792x7 b1920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3072x7 : Block 3 7 3072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3200x7 : Block 3 7 3200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3072x8 : Block 3 8 3072 := join b3072x7 b3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4352x7 : Block 3 7 4352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4480x7 : Block 3 7 4480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4352x8 : Block 3 8 4352 := join b4352x7 b4480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5632x7 : Block 3 7 5632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5760x7 : Block 3 7 5760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5632x8 : Block 3 8 5632 := join b5632x7 b5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6912x7 : Block 3 7 6912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7040x7 : Block 3 7 7040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6912x8 : Block 3 8 6912 := join b6912x7 b7040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8192x7 : Block 3 7 8192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8320x7 : Block 3 7 8320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8192x8 : Block 3 8 8192 := join b8192x7 b8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9472x7 : Block 3 7 9472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9600x7 : Block 3 7 9600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9472x8 : Block 3 8 9472 := join b9472x7 b9600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10752x7 : Block 3 7 10752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10880x7 : Block 3 7 10880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10752x8 : Block 3 8 10752 := join b10752x7 b10880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12032x7 : Block 3 7 12032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12160x7 : Block 3 7 12160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12032x8 : Block 3 8 12032 := join b12032x7 b12160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13312x7 : Block 3 7 13312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13440x7 : Block 3 7 13440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13312x8 : Block 3 8 13312 := join b13312x7 b13440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14592x7 : Block 3 7 14592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14720x7 : Block 3 7 14720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14592x8 : Block 3 8 14592 := join b14592x7 b14720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15872x7 : Block 3 7 15872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16000x7 : Block 3 7 16000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15872x8 : Block 3 8 15872 := join b15872x7 b16000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17152x7 : Block 3 7 17152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17280x7 : Block 3 7 17280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17152x8 : Block 3 8 17152 := join b17152x7 b17280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18432x7 : Block 3 7 18432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18560x7 : Block 3 7 18560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18432x8 : Block 3 8 18432 := join b18432x7 b18560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19712x7 : Block 3 7 19712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19840x7 : Block 3 7 19840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19712x8 : Block 3 8 19712 := join b19712x7 b19840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20992x7 : Block 3 7 20992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21120x7 : Block 3 7 21120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20992x8 : Block 3 8 20992 := join b20992x7 b21120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22272x7 : Block 3 7 22272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22400x7 : Block 3 7 22400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22272x8 : Block 3 8 22272 := join b22272x7 b22400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23552x7 : Block 3 7 23552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23680x7 : Block 3 7 23680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23552x8 : Block 3 8 23552 := join b23552x7 b23680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24832x7 : Block 3 7 24832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24960x7 : Block 3 7 24960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24832x8 : Block 3 8 24832 := join b24832x7 b24960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26112x7 : Block 3 7 26112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26240x7 : Block 3 7 26240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26112x8 : Block 3 8 26112 := join b26112x7 b26240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27392x7 : Block 3 7 27392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27520x7 : Block 3 7 27520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27392x8 : Block 3 8 27392 := join b27392x7 b27520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28672x7 : Block 3 7 28672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28800x7 : Block 3 7 28800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28672x8 : Block 3 8 28672 := join b28672x7 b28800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29952x7 : Block 3 7 29952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30080x7 : Block 3 7 30080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29952x8 : Block 3 8 29952 := join b29952x7 b30080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31232x7 : Block 3 7 31232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31360x7 : Block 3 7 31360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b31232x8 : Block 3 8 31232 := join b31232x7 b31360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32512x7 : Block 3 7 32512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32640x7 : Block 3 7 32640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32512x8 : Block 3 8 32512 := join b32512x7 b32640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33792x7 : Block 3 7 33792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33920x7 : Block 3 7 33920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b33792x8 : Block 3 8 33792 := join b33792x7 b33920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35072x7 : Block 3 7 35072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35200x7 : Block 3 7 35200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b35072x8 : Block 3 8 35072 := join b35072x7 b35200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36352x7 : Block 3 7 36352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36480x7 : Block 3 7 36480 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b36352x8 : Block 3 8 36352 := join b36352x7 b36480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37632x7 : Block 3 7 37632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37760x7 : Block 3 7 37760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b37632x8 : Block 3 8 37632 := join b37632x7 b37760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38912x7 : Block 3 7 38912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39040x7 : Block 3 7 39040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b38912x8 : Block 3 8 38912 := join b38912x7 b39040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40192x7 : Block 3 7 40192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40320x7 : Block 3 7 40320 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b40192x8 : Block 3 8 40192 := join b40192x7 b40320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41472x7 : Block 3 7 41472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41600x7 : Block 3 7 41600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b41472x8 : Block 3 8 41472 := join b41472x7 b41600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42752x7 : Block 3 7 42752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42880x7 : Block 3 7 42880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b42752x8 : Block 3 8 42752 := join b42752x7 b42880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44032x7 : Block 3 7 44032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44160x7 : Block 3 7 44160 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b44032x8 : Block 3 8 44032 := join b44032x7 b44160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45312x7 : Block 3 7 45312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45440x7 : Block 3 7 45440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b45312x8 : Block 3 8 45312 := join b45312x7 b45440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46592x7 : Block 3 7 46592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46720x7 : Block 3 7 46720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b46592x8 : Block 3 8 46592 := join b46592x7 b46720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47872x7 : Block 3 7 47872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48000x7 : Block 3 7 48000 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b47872x8 : Block 3 8 47872 := join b47872x7 b48000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49152x7 : Block 3 7 49152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49280x7 : Block 3 7 49280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b49152x8 : Block 3 8 49152 := join b49152x7 b49280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50432x7 : Block 3 7 50432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50560x7 : Block 3 7 50560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b50432x8 : Block 3 8 50432 := join b50432x7 b50560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51712x7 : Block 3 7 51712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51840x7 : Block 3 7 51840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b51712x8 : Block 3 8 51712 := join b51712x7 b51840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52992x7 : Block 3 7 52992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53120x7 : Block 3 7 53120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b52992x8 : Block 3 8 52992 := join b52992x7 b53120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54272x7 : Block 3 7 54272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54400x7 : Block 3 7 54400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b54272x8 : Block 3 8 54272 := join b54272x7 b54400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55552x7 : Block 3 7 55552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55680x7 : Block 3 7 55680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b55552x8 : Block 3 8 55552 := join b55552x7 b55680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56832x7 : Block 3 7 56832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56960x7 : Block 3 7 56960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b56832x8 : Block 3 8 56832 := join b56832x7 b56960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58112x7 : Block 3 7 58112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58240x7 : Block 3 7 58240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b58112x8 : Block 3 8 58112 := join b58112x7 b58240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59392x7 : Block 3 7 59392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59520x7 : Block 3 7 59520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b59392x8 : Block 3 8 59392 := join b59392x7 b59520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60672x7 : Block 3 7 60672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60800x7 : Block 3 7 60800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b60672x8 : Block 3 8 60672 := join b60672x7 b60800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61952x7 : Block 3 7 61952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62080x7 : Block 3 7 62080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b61952x8 : Block 3 8 61952 := join b61952x7 b62080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63232x7 : Block 3 7 63232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63360x7 : Block 3 7 63360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b63232x8 : Block 3 8 63232 := join b63232x7 b63360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64512x7 : Block 3 7 64512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64640x7 : Block 3 7 64640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b64512x8 : Block 3 8 64512 := join b64512x7 b64640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65792x6 : Block 3 6 65792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65856x6 : Block 3 6 65856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65792x7 : Block 3 7 65792 := join b65792x6 b65856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65920x6 : Block 3 6 65920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65984x6 : Block 3 6 65984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65920x7 : Block 3 7 65920 := join b65920x6 b65984x6
noncomputable def b65792x8 : Block 3 8 65792 := join b65792x7 b65920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67072x6 : Block 3 6 67072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67136x6 : Block 3 6 67136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67072x7 : Block 3 7 67072 := join b67072x6 b67136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67200x6 : Block 3 6 67200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67264x6 : Block 3 6 67264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67200x7 : Block 3 7 67200 := join b67200x6 b67264x6
noncomputable def b67072x8 : Block 3 8 67072 := join b67072x7 b67200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68352x6 : Block 3 6 68352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68416x6 : Block 3 6 68416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68352x7 : Block 3 7 68352 := join b68352x6 b68416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68480x6 : Block 3 6 68480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68544x6 : Block 3 6 68544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68480x7 : Block 3 7 68480 := join b68480x6 b68544x6
noncomputable def b68352x8 : Block 3 8 68352 := join b68352x7 b68480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69632x6 : Block 3 6 69632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69696x6 : Block 3 6 69696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69632x7 : Block 3 7 69632 := join b69632x6 b69696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69760x6 : Block 3 6 69760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69824x6 : Block 3 6 69824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69760x7 : Block 3 7 69760 := join b69760x6 b69824x6
noncomputable def b69632x8 : Block 3 8 69632 := join b69632x7 b69760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70912x6 : Block 3 6 70912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70976x6 : Block 3 6 70976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70912x7 : Block 3 7 70912 := join b70912x6 b70976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71040x6 : Block 3 6 71040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71104x6 : Block 3 6 71104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71040x7 : Block 3 7 71040 := join b71040x6 b71104x6
noncomputable def b70912x8 : Block 3 8 70912 := join b70912x7 b71040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72192x6 : Block 3 6 72192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72256x6 : Block 3 6 72256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72192x7 : Block 3 7 72192 := join b72192x6 b72256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72320x6 : Block 3 6 72320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72384x6 : Block 3 6 72384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72320x7 : Block 3 7 72320 := join b72320x6 b72384x6
noncomputable def b72192x8 : Block 3 8 72192 := join b72192x7 b72320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73472x6 : Block 3 6 73472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73536x6 : Block 3 6 73536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73472x7 : Block 3 7 73472 := join b73472x6 b73536x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73600x6 : Block 3 6 73600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73664x6 : Block 3 6 73664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73600x7 : Block 3 7 73600 := join b73600x6 b73664x6
noncomputable def b73472x8 : Block 3 8 73472 := join b73472x7 b73600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74752x6 : Block 3 6 74752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74816x6 : Block 3 6 74816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74752x7 : Block 3 7 74752 := join b74752x6 b74816x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74880x6 : Block 3 6 74880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74944x6 : Block 3 6 74944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74880x7 : Block 3 7 74880 := join b74880x6 b74944x6
noncomputable def b74752x8 : Block 3 8 74752 := join b74752x7 b74880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76032x6 : Block 3 6 76032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76096x6 : Block 3 6 76096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76032x7 : Block 3 7 76032 := join b76032x6 b76096x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76160x6 : Block 3 6 76160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76224x6 : Block 3 6 76224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76160x7 : Block 3 7 76160 := join b76160x6 b76224x6
noncomputable def b76032x8 : Block 3 8 76032 := join b76032x7 b76160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77312x6 : Block 3 6 77312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77376x6 : Block 3 6 77376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77312x7 : Block 3 7 77312 := join b77312x6 b77376x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77440x6 : Block 3 6 77440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77504x6 : Block 3 6 77504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77440x7 : Block 3 7 77440 := join b77440x6 b77504x6
noncomputable def b77312x8 : Block 3 8 77312 := join b77312x7 b77440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78592x6 : Block 3 6 78592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78656x6 : Block 3 6 78656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78592x7 : Block 3 7 78592 := join b78592x6 b78656x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78720x6 : Block 3 6 78720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78784x6 : Block 3 6 78784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78720x7 : Block 3 7 78720 := join b78720x6 b78784x6
noncomputable def b78592x8 : Block 3 8 78592 := join b78592x7 b78720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79872x6 : Block 3 6 79872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79936x6 : Block 3 6 79936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79872x7 : Block 3 7 79872 := join b79872x6 b79936x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80000x6 : Block 3 6 80000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80064x6 : Block 3 6 80064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80000x7 : Block 3 7 80000 := join b80000x6 b80064x6
noncomputable def b79872x8 : Block 3 8 79872 := join b79872x7 b80000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81152x6 : Block 3 6 81152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81216x6 : Block 3 6 81216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81152x7 : Block 3 7 81152 := join b81152x6 b81216x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81280x6 : Block 3 6 81280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81344x6 : Block 3 6 81344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81280x7 : Block 3 7 81280 := join b81280x6 b81344x6
noncomputable def b81152x8 : Block 3 8 81152 := join b81152x7 b81280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82432x6 : Block 3 6 82432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82496x6 : Block 3 6 82496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82432x7 : Block 3 7 82432 := join b82432x6 b82496x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82560x6 : Block 3 6 82560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82624x6 : Block 3 6 82624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82560x7 : Block 3 7 82560 := join b82560x6 b82624x6
noncomputable def b82432x8 : Block 3 8 82432 := join b82432x7 b82560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83712x6 : Block 3 6 83712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83776x6 : Block 3 6 83776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83712x7 : Block 3 7 83712 := join b83712x6 b83776x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83840x6 : Block 3 6 83840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83904x6 : Block 3 6 83904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83840x7 : Block 3 7 83840 := join b83840x6 b83904x6
noncomputable def b83712x8 : Block 3 8 83712 := join b83712x7 b83840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84992x6 : Block 3 6 84992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85056x6 : Block 3 6 85056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84992x7 : Block 3 7 84992 := join b84992x6 b85056x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85120x6 : Block 3 6 85120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85184x6 : Block 3 6 85184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b85120x7 : Block 3 7 85120 := join b85120x6 b85184x6
noncomputable def b84992x8 : Block 3 8 84992 := join b84992x7 b85120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86272x6 : Block 3 6 86272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86336x6 : Block 3 6 86336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86272x7 : Block 3 7 86272 := join b86272x6 b86336x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86400x6 : Block 3 6 86400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86464x6 : Block 3 6 86464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86400x7 : Block 3 7 86400 := join b86400x6 b86464x6
noncomputable def b86272x8 : Block 3 8 86272 := join b86272x7 b86400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87552x6 : Block 3 6 87552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87616x6 : Block 3 6 87616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87552x7 : Block 3 7 87552 := join b87552x6 b87616x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87680x6 : Block 3 6 87680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87744x6 : Block 3 6 87744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87680x7 : Block 3 7 87680 := join b87680x6 b87744x6
noncomputable def b87552x8 : Block 3 8 87552 := join b87552x7 b87680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88832x6 : Block 3 6 88832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88896x6 : Block 3 6 88896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88832x7 : Block 3 7 88832 := join b88832x6 b88896x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88960x6 : Block 3 6 88960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89024x6 : Block 3 6 89024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88960x7 : Block 3 7 88960 := join b88960x6 b89024x6
noncomputable def b88832x8 : Block 3 8 88832 := join b88832x7 b88960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90112x6 : Block 3 6 90112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90176x6 : Block 3 6 90176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b90112x7 : Block 3 7 90112 := join b90112x6 b90176x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90240x6 : Block 3 6 90240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90304x6 : Block 3 6 90304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b90240x7 : Block 3 7 90240 := join b90240x6 b90304x6
noncomputable def b90112x8 : Block 3 8 90112 := join b90112x7 b90240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91392x6 : Block 3 6 91392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91456x6 : Block 3 6 91456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91392x7 : Block 3 7 91392 := join b91392x6 b91456x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91520x6 : Block 3 6 91520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91584x6 : Block 3 6 91584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91520x7 : Block 3 7 91520 := join b91520x6 b91584x6
noncomputable def b91392x8 : Block 3 8 91392 := join b91392x7 b91520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92672x6 : Block 3 6 92672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92736x6 : Block 3 6 92736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92672x7 : Block 3 7 92672 := join b92672x6 b92736x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92800x6 : Block 3 6 92800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92864x6 : Block 3 6 92864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92800x7 : Block 3 7 92800 := join b92800x6 b92864x6
noncomputable def b92672x8 : Block 3 8 92672 := join b92672x7 b92800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93952x6 : Block 3 6 93952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94016x6 : Block 3 6 94016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93952x7 : Block 3 7 93952 := join b93952x6 b94016x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94080x6 : Block 3 6 94080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94144x6 : Block 3 6 94144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94080x7 : Block 3 7 94080 := join b94080x6 b94144x6
noncomputable def b93952x8 : Block 3 8 93952 := join b93952x7 b94080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95232x6 : Block 3 6 95232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95296x6 : Block 3 6 95296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b95232x7 : Block 3 7 95232 := join b95232x6 b95296x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95360x6 : Block 3 6 95360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95424x6 : Block 3 6 95424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b95360x7 : Block 3 7 95360 := join b95360x6 b95424x6
noncomputable def b95232x8 : Block 3 8 95232 := join b95232x7 b95360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96512x6 : Block 3 6 96512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96576x6 : Block 3 6 96576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96512x7 : Block 3 7 96512 := join b96512x6 b96576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96640x6 : Block 3 6 96640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96704x6 : Block 3 6 96704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96640x7 : Block 3 7 96640 := join b96640x6 b96704x6
noncomputable def b96512x8 : Block 3 8 96512 := join b96512x7 b96640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97792x6 : Block 3 6 97792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97856x6 : Block 3 6 97856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97792x7 : Block 3 7 97792 := join b97792x6 b97856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97920x6 : Block 3 6 97920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97984x6 : Block 3 6 97984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97920x7 : Block 3 7 97920 := join b97920x6 b97984x6
noncomputable def b97792x8 : Block 3 8 97792 := join b97792x7 b97920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99072x6 : Block 3 6 99072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99136x6 : Block 3 6 99136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99072x7 : Block 3 7 99072 := join b99072x6 b99136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99200x6 : Block 3 6 99200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99264x6 : Block 3 6 99264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99200x7 : Block 3 7 99200 := join b99200x6 b99264x6
noncomputable def b99072x8 : Block 3 8 99072 := join b99072x7 b99200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100352x6 : Block 3 6 100352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100416x6 : Block 3 6 100416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100352x7 : Block 3 7 100352 := join b100352x6 b100416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100480x6 : Block 3 6 100480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100544x6 : Block 3 6 100544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100480x7 : Block 3 7 100480 := join b100480x6 b100544x6
noncomputable def b100352x8 : Block 3 8 100352 := join b100352x7 b100480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101632x6 : Block 3 6 101632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101696x6 : Block 3 6 101696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101632x7 : Block 3 7 101632 := join b101632x6 b101696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101760x6 : Block 3 6 101760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101824x6 : Block 3 6 101824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101760x7 : Block 3 7 101760 := join b101760x6 b101824x6
noncomputable def b101632x8 : Block 3 8 101632 := join b101632x7 b101760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102912x6 : Block 3 6 102912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102976x6 : Block 3 6 102976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102912x7 : Block 3 7 102912 := join b102912x6 b102976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103040x6 : Block 3 6 103040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103104x6 : Block 3 6 103104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103040x7 : Block 3 7 103040 := join b103040x6 b103104x6
noncomputable def b102912x8 : Block 3 8 102912 := join b102912x7 b103040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104192x6 : Block 3 6 104192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104256x6 : Block 3 6 104256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104192x7 : Block 3 7 104192 := join b104192x6 b104256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104320x6 : Block 3 6 104320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104384x6 : Block 3 6 104384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104320x7 : Block 3 7 104320 := join b104320x6 b104384x6
noncomputable def b104192x8 : Block 3 8 104192 := join b104192x7 b104320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105472x6 : Block 3 6 105472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105536x6 : Block 3 6 105536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105472x7 : Block 3 7 105472 := join b105472x6 b105536x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105600x6 : Block 3 6 105600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105664x6 : Block 3 6 105664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105600x7 : Block 3 7 105600 := join b105600x6 b105664x6
noncomputable def b105472x8 : Block 3 8 105472 := join b105472x7 b105600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106752x6 : Block 3 6 106752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106816x6 : Block 3 6 106816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106752x7 : Block 3 7 106752 := join b106752x6 b106816x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106880x6 : Block 3 6 106880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106944x6 : Block 3 6 106944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106880x7 : Block 3 7 106880 := join b106880x6 b106944x6
noncomputable def b106752x8 : Block 3 8 106752 := join b106752x7 b106880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108032x6 : Block 3 6 108032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108096x6 : Block 3 6 108096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108032x7 : Block 3 7 108032 := join b108032x6 b108096x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108160x6 : Block 3 6 108160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108224x6 : Block 3 6 108224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108160x7 : Block 3 7 108160 := join b108160x6 b108224x6
noncomputable def b108032x8 : Block 3 8 108032 := join b108032x7 b108160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109312x6 : Block 3 6 109312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109376x6 : Block 3 6 109376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109312x7 : Block 3 7 109312 := join b109312x6 b109376x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109440x6 : Block 3 6 109440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109504x6 : Block 3 6 109504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109440x7 : Block 3 7 109440 := join b109440x6 b109504x6
noncomputable def b109312x8 : Block 3 8 109312 := join b109312x7 b109440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110592x6 : Block 3 6 110592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110656x6 : Block 3 6 110656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110592x7 : Block 3 7 110592 := join b110592x6 b110656x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110720x6 : Block 3 6 110720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110784x6 : Block 3 6 110784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110720x7 : Block 3 7 110720 := join b110720x6 b110784x6
noncomputable def b110592x8 : Block 3 8 110592 := join b110592x7 b110720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111872x6 : Block 3 6 111872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111936x6 : Block 3 6 111936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111872x7 : Block 3 7 111872 := join b111872x6 b111936x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112000x6 : Block 3 6 112000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112064x6 : Block 3 6 112064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112000x7 : Block 3 7 112000 := join b112000x6 b112064x6
noncomputable def b111872x8 : Block 3 8 111872 := join b111872x7 b112000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113152x6 : Block 3 6 113152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113216x6 : Block 3 6 113216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113152x7 : Block 3 7 113152 := join b113152x6 b113216x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113280x6 : Block 3 6 113280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113344x6 : Block 3 6 113344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113280x7 : Block 3 7 113280 := join b113280x6 b113344x6
noncomputable def b113152x8 : Block 3 8 113152 := join b113152x7 b113280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114432x6 : Block 3 6 114432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114496x6 : Block 3 6 114496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114432x7 : Block 3 7 114432 := join b114432x6 b114496x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114560x6 : Block 3 6 114560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114624x6 : Block 3 6 114624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114560x7 : Block 3 7 114560 := join b114560x6 b114624x6
noncomputable def b114432x8 : Block 3 8 114432 := join b114432x7 b114560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115712x6 : Block 3 6 115712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115776x6 : Block 3 6 115776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115712x7 : Block 3 7 115712 := join b115712x6 b115776x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115840x6 : Block 3 6 115840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115904x6 : Block 3 6 115904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115840x7 : Block 3 7 115840 := join b115840x6 b115904x6
noncomputable def b115712x8 : Block 3 8 115712 := join b115712x7 b115840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116992x6 : Block 3 6 116992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117056x6 : Block 3 6 117056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116992x7 : Block 3 7 116992 := join b116992x6 b117056x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117120x6 : Block 3 6 117120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117184x6 : Block 3 6 117184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b117120x7 : Block 3 7 117120 := join b117120x6 b117184x6
noncomputable def b116992x8 : Block 3 8 116992 := join b116992x7 b117120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118272x6 : Block 3 6 118272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118336x6 : Block 3 6 118336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118272x7 : Block 3 7 118272 := join b118272x6 b118336x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118400x6 : Block 3 6 118400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118464x6 : Block 3 6 118464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118400x7 : Block 3 7 118400 := join b118400x6 b118464x6
noncomputable def b118272x8 : Block 3 8 118272 := join b118272x7 b118400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119552x6 : Block 3 6 119552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119616x6 : Block 3 6 119616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119552x7 : Block 3 7 119552 := join b119552x6 b119616x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119680x6 : Block 3 6 119680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119744x6 : Block 3 6 119744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119680x7 : Block 3 7 119680 := join b119680x6 b119744x6
noncomputable def b119552x8 : Block 3 8 119552 := join b119552x7 b119680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120832x6 : Block 3 6 120832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120896x6 : Block 3 6 120896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120832x7 : Block 3 7 120832 := join b120832x6 b120896x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120960x6 : Block 3 6 120960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121024x6 : Block 3 6 121024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120960x7 : Block 3 7 120960 := join b120960x6 b121024x6
noncomputable def b120832x8 : Block 3 8 120832 := join b120832x7 b120960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122112x6 : Block 3 6 122112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122176x6 : Block 3 6 122176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b122112x7 : Block 3 7 122112 := join b122112x6 b122176x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122240x6 : Block 3 6 122240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122304x6 : Block 3 6 122304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b122240x7 : Block 3 7 122240 := join b122240x6 b122304x6
noncomputable def b122112x8 : Block 3 8 122112 := join b122112x7 b122240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123392x6 : Block 3 6 123392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123456x6 : Block 3 6 123456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123392x7 : Block 3 7 123392 := join b123392x6 b123456x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123520x6 : Block 3 6 123520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123584x6 : Block 3 6 123584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123520x7 : Block 3 7 123520 := join b123520x6 b123584x6
noncomputable def b123392x8 : Block 3 8 123392 := join b123392x7 b123520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124672x6 : Block 3 6 124672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124736x6 : Block 3 6 124736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124672x7 : Block 3 7 124672 := join b124672x6 b124736x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124800x6 : Block 3 6 124800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124864x6 : Block 3 6 124864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124800x7 : Block 3 7 124800 := join b124800x6 b124864x6
noncomputable def b124672x8 : Block 3 8 124672 := join b124672x7 b124800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125952x6 : Block 3 6 125952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126016x6 : Block 3 6 126016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125952x7 : Block 3 7 125952 := join b125952x6 b126016x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126080x6 : Block 3 6 126080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126144x6 : Block 3 6 126144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126080x7 : Block 3 7 126080 := join b126080x6 b126144x6
noncomputable def b125952x8 : Block 3 8 125952 := join b125952x7 b126080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127232x6 : Block 3 6 127232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127296x6 : Block 3 6 127296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b127232x7 : Block 3 7 127232 := join b127232x6 b127296x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127360x6 : Block 3 6 127360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127424x6 : Block 3 6 127424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b127360x7 : Block 3 7 127360 := join b127360x6 b127424x6
noncomputable def b127232x8 : Block 3 8 127232 := join b127232x7 b127360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128512x6 : Block 3 6 128512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128576x6 : Block 3 6 128576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128512x7 : Block 3 7 128512 := join b128512x6 b128576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128640x6 : Block 3 6 128640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128704x6 : Block 3 6 128704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128640x7 : Block 3 7 128640 := join b128640x6 b128704x6
noncomputable def b128512x8 : Block 3 8 128512 := join b128512x7 b128640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129792x6 : Block 3 6 129792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129856x6 : Block 3 6 129856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129792x7 : Block 3 7 129792 := join b129792x6 b129856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129920x6 : Block 3 6 129920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129984x6 : Block 3 6 129984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129920x7 : Block 3 7 129920 := join b129920x6 b129984x6
noncomputable def b129792x8 : Block 3 8 129792 := join b129792x7 b129920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131072x6 : Block 3 6 131072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131136x6 : Block 3 6 131136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131072x7 : Block 3 7 131072 := join b131072x6 b131136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131200x6 : Block 3 6 131200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131264x6 : Block 3 6 131264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131200x7 : Block 3 7 131200 := join b131200x6 b131264x6
noncomputable def b131072x8 : Block 3 8 131072 := join b131072x7 b131200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132352x6 : Block 3 6 132352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132416x6 : Block 3 6 132416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132352x7 : Block 3 7 132352 := join b132352x6 b132416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132480x6 : Block 3 6 132480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132544x6 : Block 3 6 132544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132480x7 : Block 3 7 132480 := join b132480x6 b132544x6
noncomputable def b132352x8 : Block 3 8 132352 := join b132352x7 b132480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133632x6 : Block 3 6 133632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133696x6 : Block 3 6 133696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133632x7 : Block 3 7 133632 := join b133632x6 b133696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133760x6 : Block 3 6 133760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133824x6 : Block 3 6 133824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133760x7 : Block 3 7 133760 := join b133760x6 b133824x6
noncomputable def b133632x8 : Block 3 8 133632 := join b133632x7 b133760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134912x6 : Block 3 6 134912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134976x6 : Block 3 6 134976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134912x7 : Block 3 7 134912 := join b134912x6 b134976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135040x6 : Block 3 6 135040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135104x6 : Block 3 6 135104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135040x7 : Block 3 7 135040 := join b135040x6 b135104x6
noncomputable def b134912x8 : Block 3 8 134912 := join b134912x7 b135040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136192x6 : Block 3 6 136192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136256x6 : Block 3 6 136256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136192x7 : Block 3 7 136192 := join b136192x6 b136256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136320x6 : Block 3 6 136320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136384x6 : Block 3 6 136384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136320x7 : Block 3 7 136320 := join b136320x6 b136384x6
noncomputable def b136192x8 : Block 3 8 136192 := join b136192x7 b136320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137472x6 : Block 3 6 137472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137536x6 : Block 3 6 137536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137472x7 : Block 3 7 137472 := join b137472x6 b137536x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137600x6 : Block 3 6 137600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137664x6 : Block 3 6 137664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137600x7 : Block 3 7 137600 := join b137600x6 b137664x6
noncomputable def b137472x8 : Block 3 8 137472 := join b137472x7 b137600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138752x6 : Block 3 6 138752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138816x6 : Block 3 6 138816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138752x7 : Block 3 7 138752 := join b138752x6 b138816x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138880x6 : Block 3 6 138880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138944x6 : Block 3 6 138944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138880x7 : Block 3 7 138880 := join b138880x6 b138944x6
noncomputable def b138752x8 : Block 3 8 138752 := join b138752x7 b138880x7

end AP3361.Q3Hist
