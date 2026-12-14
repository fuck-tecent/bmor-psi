import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q5Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b256x7 : Block 5 7 256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b384x7 : Block 5 7 384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b256x8 : Block 5 8 256 := join b256x7 b384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1024x7 : Block 5 7 1024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1152x7 : Block 5 7 1152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1024x8 : Block 5 8 1024 := join b1024x7 b1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1792x7 : Block 5 7 1792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1920x7 : Block 5 7 1920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1792x8 : Block 5 8 1792 := join b1792x7 b1920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2560x7 : Block 5 7 2560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2688x7 : Block 5 7 2688 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2560x8 : Block 5 8 2560 := join b2560x7 b2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3328x7 : Block 5 7 3328 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3456x7 : Block 5 7 3456 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3328x8 : Block 5 8 3328 := join b3328x7 b3456x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4096x7 : Block 5 7 4096 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4224x7 : Block 5 7 4224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4096x8 : Block 5 8 4096 := join b4096x7 b4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4864x7 : Block 5 7 4864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4992x7 : Block 5 7 4992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4864x8 : Block 5 8 4864 := join b4864x7 b4992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5632x7 : Block 5 7 5632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5760x7 : Block 5 7 5760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5632x8 : Block 5 8 5632 := join b5632x7 b5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6400x7 : Block 5 7 6400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6528x7 : Block 5 7 6528 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6400x8 : Block 5 8 6400 := join b6400x7 b6528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7168x7 : Block 5 7 7168 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7296x7 : Block 5 7 7296 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7168x8 : Block 5 8 7168 := join b7168x7 b7296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7936x7 : Block 5 7 7936 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8064x7 : Block 5 7 8064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7936x8 : Block 5 8 7936 := join b7936x7 b8064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8704x7 : Block 5 7 8704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8832x7 : Block 5 7 8832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8704x8 : Block 5 8 8704 := join b8704x7 b8832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9472x7 : Block 5 7 9472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9600x7 : Block 5 7 9600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9472x8 : Block 5 8 9472 := join b9472x7 b9600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10240x7 : Block 5 7 10240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10368x7 : Block 5 7 10368 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10240x8 : Block 5 8 10240 := join b10240x7 b10368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11008x7 : Block 5 7 11008 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11136x7 : Block 5 7 11136 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11008x8 : Block 5 8 11008 := join b11008x7 b11136x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11776x7 : Block 5 7 11776 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11904x7 : Block 5 7 11904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11776x8 : Block 5 8 11776 := join b11776x7 b11904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12544x7 : Block 5 7 12544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12672x7 : Block 5 7 12672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12544x8 : Block 5 8 12544 := join b12544x7 b12672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13312x7 : Block 5 7 13312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13440x7 : Block 5 7 13440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13312x8 : Block 5 8 13312 := join b13312x7 b13440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14080x7 : Block 5 7 14080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14208x7 : Block 5 7 14208 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14080x8 : Block 5 8 14080 := join b14080x7 b14208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14848x7 : Block 5 7 14848 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14976x7 : Block 5 7 14976 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14848x8 : Block 5 8 14848 := join b14848x7 b14976x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15616x7 : Block 5 7 15616 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15744x7 : Block 5 7 15744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15616x8 : Block 5 8 15616 := join b15616x7 b15744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16384x7 : Block 5 7 16384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16512x7 : Block 5 7 16512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16384x8 : Block 5 8 16384 := join b16384x7 b16512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17152x7 : Block 5 7 17152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17280x7 : Block 5 7 17280 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17152x8 : Block 5 8 17152 := join b17152x7 b17280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17920x7 : Block 5 7 17920 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18048x7 : Block 5 7 18048 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17920x8 : Block 5 8 17920 := join b17920x7 b18048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18688x7 : Block 5 7 18688 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18816x7 : Block 5 7 18816 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18688x8 : Block 5 8 18688 := join b18688x7 b18816x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19456x7 : Block 5 7 19456 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19584x7 : Block 5 7 19584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19456x8 : Block 5 8 19456 := join b19456x7 b19584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20224x7 : Block 5 7 20224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20352x7 : Block 5 7 20352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20224x8 : Block 5 8 20224 := join b20224x7 b20352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20992x7 : Block 5 7 20992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21120x7 : Block 5 7 21120 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20992x8 : Block 5 8 20992 := join b20992x7 b21120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21760x7 : Block 5 7 21760 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21888x7 : Block 5 7 21888 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b21760x8 : Block 5 8 21760 := join b21760x7 b21888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22528x7 : Block 5 7 22528 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22656x7 : Block 5 7 22656 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22528x8 : Block 5 8 22528 := join b22528x7 b22656x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23296x7 : Block 5 7 23296 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23424x7 : Block 5 7 23424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23296x8 : Block 5 8 23296 := join b23296x7 b23424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24064x7 : Block 5 7 24064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24192x7 : Block 5 7 24192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24064x8 : Block 5 8 24064 := join b24064x7 b24192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24832x7 : Block 5 7 24832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24960x7 : Block 5 7 24960 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24832x8 : Block 5 8 24832 := join b24832x7 b24960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25600x7 : Block 5 7 25600 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25728x7 : Block 5 7 25728 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25600x8 : Block 5 8 25600 := join b25600x7 b25728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26368x7 : Block 5 7 26368 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26496x7 : Block 5 7 26496 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26368x8 : Block 5 8 26368 := join b26368x7 b26496x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27136x7 : Block 5 7 27136 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27264x7 : Block 5 7 27264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27136x8 : Block 5 8 27136 := join b27136x7 b27264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27904x7 : Block 5 7 27904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28032x7 : Block 5 7 28032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27904x8 : Block 5 8 27904 := join b27904x7 b28032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28672x7 : Block 5 7 28672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28800x7 : Block 5 7 28800 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28672x8 : Block 5 8 28672 := join b28672x7 b28800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29440x7 : Block 5 7 29440 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29568x7 : Block 5 7 29568 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29440x8 : Block 5 8 29440 := join b29440x7 b29568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30208x7 : Block 5 7 30208 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30336x7 : Block 5 7 30336 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30208x8 : Block 5 8 30208 := join b30208x7 b30336x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30976x7 : Block 5 7 30976 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31104x7 : Block 5 7 31104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30976x8 : Block 5 8 30976 := join b30976x7 b31104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31744x7 : Block 5 7 31744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31872x7 : Block 5 7 31872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b31744x8 : Block 5 8 31744 := join b31744x7 b31872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32512x7 : Block 5 7 32512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32640x7 : Block 5 7 32640 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32512x8 : Block 5 8 32512 := join b32512x7 b32640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33280x6 : Block 5 6 33280 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33344x6 : Block 5 6 33344 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33280x7 : Block 5 7 33280 := join b33280x6 b33344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33408x6 : Block 5 6 33408 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33472x6 : Block 5 6 33472 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33408x7 : Block 5 7 33408 := join b33408x6 b33472x6
noncomputable def b33280x8 : Block 5 8 33280 := join b33280x7 b33408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34048x6 : Block 5 6 34048 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34112x6 : Block 5 6 34112 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34048x7 : Block 5 7 34048 := join b34048x6 b34112x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34176x6 : Block 5 6 34176 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34240x6 : Block 5 6 34240 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34176x7 : Block 5 7 34176 := join b34176x6 b34240x6
noncomputable def b34048x8 : Block 5 8 34048 := join b34048x7 b34176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34816x6 : Block 5 6 34816 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34880x6 : Block 5 6 34880 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34816x7 : Block 5 7 34816 := join b34816x6 b34880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34944x6 : Block 5 6 34944 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35008x6 : Block 5 6 35008 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34944x7 : Block 5 7 34944 := join b34944x6 b35008x6
noncomputable def b34816x8 : Block 5 8 34816 := join b34816x7 b34944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35584x6 : Block 5 6 35584 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35648x6 : Block 5 6 35648 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35584x7 : Block 5 7 35584 := join b35584x6 b35648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35712x6 : Block 5 6 35712 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35776x6 : Block 5 6 35776 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35712x7 : Block 5 7 35712 := join b35712x6 b35776x6
noncomputable def b35584x8 : Block 5 8 35584 := join b35584x7 b35712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36352x6 : Block 5 6 36352 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36416x6 : Block 5 6 36416 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36352x7 : Block 5 7 36352 := join b36352x6 b36416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36480x6 : Block 5 6 36480 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36544x6 : Block 5 6 36544 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36480x7 : Block 5 7 36480 := join b36480x6 b36544x6
noncomputable def b36352x8 : Block 5 8 36352 := join b36352x7 b36480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37120x6 : Block 5 6 37120 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37184x6 : Block 5 6 37184 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37120x7 : Block 5 7 37120 := join b37120x6 b37184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37248x6 : Block 5 6 37248 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37312x6 : Block 5 6 37312 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37248x7 : Block 5 7 37248 := join b37248x6 b37312x6
noncomputable def b37120x8 : Block 5 8 37120 := join b37120x7 b37248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37888x6 : Block 5 6 37888 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37952x6 : Block 5 6 37952 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37888x7 : Block 5 7 37888 := join b37888x6 b37952x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38016x6 : Block 5 6 38016 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38080x6 : Block 5 6 38080 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38016x7 : Block 5 7 38016 := join b38016x6 b38080x6
noncomputable def b37888x8 : Block 5 8 37888 := join b37888x7 b38016x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38656x6 : Block 5 6 38656 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38720x6 : Block 5 6 38720 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38656x7 : Block 5 7 38656 := join b38656x6 b38720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38784x6 : Block 5 6 38784 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38848x6 : Block 5 6 38848 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38784x7 : Block 5 7 38784 := join b38784x6 b38848x6
noncomputable def b38656x8 : Block 5 8 38656 := join b38656x7 b38784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39424x6 : Block 5 6 39424 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39488x6 : Block 5 6 39488 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39424x7 : Block 5 7 39424 := join b39424x6 b39488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39552x6 : Block 5 6 39552 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39616x6 : Block 5 6 39616 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39552x7 : Block 5 7 39552 := join b39552x6 b39616x6
noncomputable def b39424x8 : Block 5 8 39424 := join b39424x7 b39552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40192x6 : Block 5 6 40192 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40256x6 : Block 5 6 40256 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40192x7 : Block 5 7 40192 := join b40192x6 b40256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40320x6 : Block 5 6 40320 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40384x6 : Block 5 6 40384 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40320x7 : Block 5 7 40320 := join b40320x6 b40384x6
noncomputable def b40192x8 : Block 5 8 40192 := join b40192x7 b40320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40960x6 : Block 5 6 40960 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41024x6 : Block 5 6 41024 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40960x7 : Block 5 7 40960 := join b40960x6 b41024x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41088x6 : Block 5 6 41088 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41152x6 : Block 5 6 41152 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41088x7 : Block 5 7 41088 := join b41088x6 b41152x6
noncomputable def b40960x8 : Block 5 8 40960 := join b40960x7 b41088x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41728x6 : Block 5 6 41728 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41792x6 : Block 5 6 41792 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41728x7 : Block 5 7 41728 := join b41728x6 b41792x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41856x6 : Block 5 6 41856 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41920x6 : Block 5 6 41920 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41856x7 : Block 5 7 41856 := join b41856x6 b41920x6
noncomputable def b41728x8 : Block 5 8 41728 := join b41728x7 b41856x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42496x6 : Block 5 6 42496 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42560x6 : Block 5 6 42560 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42496x7 : Block 5 7 42496 := join b42496x6 b42560x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42624x6 : Block 5 6 42624 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42688x6 : Block 5 6 42688 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42624x7 : Block 5 7 42624 := join b42624x6 b42688x6
noncomputable def b42496x8 : Block 5 8 42496 := join b42496x7 b42624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43264x6 : Block 5 6 43264 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43328x6 : Block 5 6 43328 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43264x7 : Block 5 7 43264 := join b43264x6 b43328x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43392x6 : Block 5 6 43392 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43456x6 : Block 5 6 43456 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43392x7 : Block 5 7 43392 := join b43392x6 b43456x6
noncomputable def b43264x8 : Block 5 8 43264 := join b43264x7 b43392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44032x6 : Block 5 6 44032 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44096x6 : Block 5 6 44096 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44032x7 : Block 5 7 44032 := join b44032x6 b44096x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44160x6 : Block 5 6 44160 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44224x6 : Block 5 6 44224 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44160x7 : Block 5 7 44160 := join b44160x6 b44224x6
noncomputable def b44032x8 : Block 5 8 44032 := join b44032x7 b44160x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44800x6 : Block 5 6 44800 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44864x6 : Block 5 6 44864 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44800x7 : Block 5 7 44800 := join b44800x6 b44864x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44928x6 : Block 5 6 44928 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44992x6 : Block 5 6 44992 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44928x7 : Block 5 7 44928 := join b44928x6 b44992x6
noncomputable def b44800x8 : Block 5 8 44800 := join b44800x7 b44928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45568x6 : Block 5 6 45568 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45632x6 : Block 5 6 45632 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45568x7 : Block 5 7 45568 := join b45568x6 b45632x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45696x6 : Block 5 6 45696 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45760x6 : Block 5 6 45760 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45696x7 : Block 5 7 45696 := join b45696x6 b45760x6
noncomputable def b45568x8 : Block 5 8 45568 := join b45568x7 b45696x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46336x6 : Block 5 6 46336 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46400x6 : Block 5 6 46400 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46336x7 : Block 5 7 46336 := join b46336x6 b46400x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46464x6 : Block 5 6 46464 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46528x6 : Block 5 6 46528 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46464x7 : Block 5 7 46464 := join b46464x6 b46528x6
noncomputable def b46336x8 : Block 5 8 46336 := join b46336x7 b46464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47104x6 : Block 5 6 47104 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47168x6 : Block 5 6 47168 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47104x7 : Block 5 7 47104 := join b47104x6 b47168x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47232x6 : Block 5 6 47232 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47296x6 : Block 5 6 47296 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47232x7 : Block 5 7 47232 := join b47232x6 b47296x6
noncomputable def b47104x8 : Block 5 8 47104 := join b47104x7 b47232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47872x6 : Block 5 6 47872 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47936x6 : Block 5 6 47936 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47872x7 : Block 5 7 47872 := join b47872x6 b47936x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48000x6 : Block 5 6 48000 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48064x6 : Block 5 6 48064 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48000x7 : Block 5 7 48000 := join b48000x6 b48064x6
noncomputable def b47872x8 : Block 5 8 47872 := join b47872x7 b48000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48640x6 : Block 5 6 48640 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48704x6 : Block 5 6 48704 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48640x7 : Block 5 7 48640 := join b48640x6 b48704x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48768x6 : Block 5 6 48768 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48832x6 : Block 5 6 48832 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48768x7 : Block 5 7 48768 := join b48768x6 b48832x6
noncomputable def b48640x8 : Block 5 8 48640 := join b48640x7 b48768x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49408x6 : Block 5 6 49408 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49472x6 : Block 5 6 49472 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49408x7 : Block 5 7 49408 := join b49408x6 b49472x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49536x6 : Block 5 6 49536 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49600x6 : Block 5 6 49600 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49536x7 : Block 5 7 49536 := join b49536x6 b49600x6
noncomputable def b49408x8 : Block 5 8 49408 := join b49408x7 b49536x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50176x6 : Block 5 6 50176 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50240x6 : Block 5 6 50240 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50176x7 : Block 5 7 50176 := join b50176x6 b50240x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50304x6 : Block 5 6 50304 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50368x6 : Block 5 6 50368 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50304x7 : Block 5 7 50304 := join b50304x6 b50368x6
noncomputable def b50176x8 : Block 5 8 50176 := join b50176x7 b50304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50944x6 : Block 5 6 50944 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51008x6 : Block 5 6 51008 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50944x7 : Block 5 7 50944 := join b50944x6 b51008x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51072x6 : Block 5 6 51072 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51136x6 : Block 5 6 51136 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51072x7 : Block 5 7 51072 := join b51072x6 b51136x6
noncomputable def b50944x8 : Block 5 8 50944 := join b50944x7 b51072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51712x6 : Block 5 6 51712 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51776x6 : Block 5 6 51776 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51712x7 : Block 5 7 51712 := join b51712x6 b51776x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51840x6 : Block 5 6 51840 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51904x6 : Block 5 6 51904 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51840x7 : Block 5 7 51840 := join b51840x6 b51904x6
noncomputable def b51712x8 : Block 5 8 51712 := join b51712x7 b51840x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52480x6 : Block 5 6 52480 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52544x6 : Block 5 6 52544 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52480x7 : Block 5 7 52480 := join b52480x6 b52544x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52608x6 : Block 5 6 52608 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52672x6 : Block 5 6 52672 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52608x7 : Block 5 7 52608 := join b52608x6 b52672x6
noncomputable def b52480x8 : Block 5 8 52480 := join b52480x7 b52608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53248x6 : Block 5 6 53248 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53312x6 : Block 5 6 53312 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53248x7 : Block 5 7 53248 := join b53248x6 b53312x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53376x6 : Block 5 6 53376 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53440x6 : Block 5 6 53440 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53376x7 : Block 5 7 53376 := join b53376x6 b53440x6
noncomputable def b53248x8 : Block 5 8 53248 := join b53248x7 b53376x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54016x6 : Block 5 6 54016 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54080x6 : Block 5 6 54080 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54016x7 : Block 5 7 54016 := join b54016x6 b54080x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54144x6 : Block 5 6 54144 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54208x6 : Block 5 6 54208 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54144x7 : Block 5 7 54144 := join b54144x6 b54208x6
noncomputable def b54016x8 : Block 5 8 54016 := join b54016x7 b54144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54784x6 : Block 5 6 54784 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54848x6 : Block 5 6 54848 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54784x7 : Block 5 7 54784 := join b54784x6 b54848x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54912x6 : Block 5 6 54912 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54976x6 : Block 5 6 54976 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54912x7 : Block 5 7 54912 := join b54912x6 b54976x6
noncomputable def b54784x8 : Block 5 8 54784 := join b54784x7 b54912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55552x6 : Block 5 6 55552 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55616x6 : Block 5 6 55616 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55552x7 : Block 5 7 55552 := join b55552x6 b55616x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55680x6 : Block 5 6 55680 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55744x6 : Block 5 6 55744 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55680x7 : Block 5 7 55680 := join b55680x6 b55744x6
noncomputable def b55552x8 : Block 5 8 55552 := join b55552x7 b55680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56320x6 : Block 5 6 56320 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56384x6 : Block 5 6 56384 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56320x7 : Block 5 7 56320 := join b56320x6 b56384x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56448x6 : Block 5 6 56448 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56512x6 : Block 5 6 56512 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56448x7 : Block 5 7 56448 := join b56448x6 b56512x6
noncomputable def b56320x8 : Block 5 8 56320 := join b56320x7 b56448x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57088x6 : Block 5 6 57088 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57152x6 : Block 5 6 57152 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57088x7 : Block 5 7 57088 := join b57088x6 b57152x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57216x6 : Block 5 6 57216 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57280x6 : Block 5 6 57280 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57216x7 : Block 5 7 57216 := join b57216x6 b57280x6
noncomputable def b57088x8 : Block 5 8 57088 := join b57088x7 b57216x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57856x6 : Block 5 6 57856 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57920x6 : Block 5 6 57920 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57856x7 : Block 5 7 57856 := join b57856x6 b57920x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57984x6 : Block 5 6 57984 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58048x6 : Block 5 6 58048 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57984x7 : Block 5 7 57984 := join b57984x6 b58048x6
noncomputable def b57856x8 : Block 5 8 57856 := join b57856x7 b57984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58624x6 : Block 5 6 58624 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58688x6 : Block 5 6 58688 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58624x7 : Block 5 7 58624 := join b58624x6 b58688x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58752x6 : Block 5 6 58752 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58816x6 : Block 5 6 58816 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58752x7 : Block 5 7 58752 := join b58752x6 b58816x6
noncomputable def b58624x8 : Block 5 8 58624 := join b58624x7 b58752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59392x6 : Block 5 6 59392 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59456x6 : Block 5 6 59456 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59392x7 : Block 5 7 59392 := join b59392x6 b59456x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59520x6 : Block 5 6 59520 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59584x6 : Block 5 6 59584 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59520x7 : Block 5 7 59520 := join b59520x6 b59584x6
noncomputable def b59392x8 : Block 5 8 59392 := join b59392x7 b59520x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60160x6 : Block 5 6 60160 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60224x6 : Block 5 6 60224 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60160x7 : Block 5 7 60160 := join b60160x6 b60224x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60288x6 : Block 5 6 60288 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60352x6 : Block 5 6 60352 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60288x7 : Block 5 7 60288 := join b60288x6 b60352x6
noncomputable def b60160x8 : Block 5 8 60160 := join b60160x7 b60288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60928x6 : Block 5 6 60928 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60992x6 : Block 5 6 60992 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60928x7 : Block 5 7 60928 := join b60928x6 b60992x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61056x6 : Block 5 6 61056 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61120x6 : Block 5 6 61120 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61056x7 : Block 5 7 61056 := join b61056x6 b61120x6
noncomputable def b60928x8 : Block 5 8 60928 := join b60928x7 b61056x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61696x6 : Block 5 6 61696 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61760x6 : Block 5 6 61760 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61696x7 : Block 5 7 61696 := join b61696x6 b61760x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61824x6 : Block 5 6 61824 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61888x6 : Block 5 6 61888 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61824x7 : Block 5 7 61824 := join b61824x6 b61888x6
noncomputable def b61696x8 : Block 5 8 61696 := join b61696x7 b61824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62464x6 : Block 5 6 62464 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62528x6 : Block 5 6 62528 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62464x7 : Block 5 7 62464 := join b62464x6 b62528x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62592x6 : Block 5 6 62592 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62656x6 : Block 5 6 62656 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62592x7 : Block 5 7 62592 := join b62592x6 b62656x6
noncomputable def b62464x8 : Block 5 8 62464 := join b62464x7 b62592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63232x6 : Block 5 6 63232 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63296x6 : Block 5 6 63296 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63232x7 : Block 5 7 63232 := join b63232x6 b63296x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63360x6 : Block 5 6 63360 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63424x6 : Block 5 6 63424 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63360x7 : Block 5 7 63360 := join b63360x6 b63424x6
noncomputable def b63232x8 : Block 5 8 63232 := join b63232x7 b63360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64000x6 : Block 5 6 64000 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64064x6 : Block 5 6 64064 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64000x7 : Block 5 7 64000 := join b64000x6 b64064x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64128x6 : Block 5 6 64128 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64192x6 : Block 5 6 64192 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64128x7 : Block 5 7 64128 := join b64128x6 b64192x6
noncomputable def b64000x8 : Block 5 8 64000 := join b64000x7 b64128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64768x6 : Block 5 6 64768 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64832x6 : Block 5 6 64832 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64768x7 : Block 5 7 64768 := join b64768x6 b64832x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64896x6 : Block 5 6 64896 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64960x6 : Block 5 6 64960 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64896x7 : Block 5 7 64896 := join b64896x6 b64960x6
noncomputable def b64768x8 : Block 5 8 64768 := join b64768x7 b64896x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65536x6 : Block 5 6 65536 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65600x6 : Block 5 6 65600 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65536x7 : Block 5 7 65536 := join b65536x6 b65600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65664x6 : Block 5 6 65664 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65728x6 : Block 5 6 65728 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65664x7 : Block 5 7 65664 := join b65664x6 b65728x6
noncomputable def b65536x8 : Block 5 8 65536 := join b65536x7 b65664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66304x6 : Block 5 6 66304 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66368x6 : Block 5 6 66368 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66304x7 : Block 5 7 66304 := join b66304x6 b66368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66432x6 : Block 5 6 66432 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66496x6 : Block 5 6 66496 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66432x7 : Block 5 7 66432 := join b66432x6 b66496x6
noncomputable def b66304x8 : Block 5 8 66304 := join b66304x7 b66432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67072x6 : Block 5 6 67072 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67136x6 : Block 5 6 67136 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67072x7 : Block 5 7 67072 := join b67072x6 b67136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67200x6 : Block 5 6 67200 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67264x6 : Block 5 6 67264 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67200x7 : Block 5 7 67200 := join b67200x6 b67264x6
noncomputable def b67072x8 : Block 5 8 67072 := join b67072x7 b67200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67840x6 : Block 5 6 67840 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67904x6 : Block 5 6 67904 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67840x7 : Block 5 7 67840 := join b67840x6 b67904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67968x6 : Block 5 6 67968 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68032x6 : Block 5 6 68032 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67968x7 : Block 5 7 67968 := join b67968x6 b68032x6
noncomputable def b67840x8 : Block 5 8 67840 := join b67840x7 b67968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68608x6 : Block 5 6 68608 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68672x6 : Block 5 6 68672 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68608x7 : Block 5 7 68608 := join b68608x6 b68672x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68736x6 : Block 5 6 68736 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68800x6 : Block 5 6 68800 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68736x7 : Block 5 7 68736 := join b68736x6 b68800x6
noncomputable def b68608x8 : Block 5 8 68608 := join b68608x7 b68736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69376x6 : Block 5 6 69376 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69440x6 : Block 5 6 69440 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b69376x7 : Block 5 7 69376 := join b69376x6 b69440x6
noncomputable def b69504x7 : Block 5 7 69504 := PrimeHist.empty (by decide)
noncomputable def b69376x8 : Block 5 8 69376 := join b69376x7 b69504x7

end AP3361.Q5Hist
