import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q3Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b256x7 : Block 3 7 256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b384x7 : Block 3 7 384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b256x8 : Block 3 8 256 := join b256x7 b384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1536x7 : Block 3 7 1536 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1664x7 : Block 3 7 1664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1536x8 : Block 3 8 1536 := join b1536x7 b1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2816x7 : Block 3 7 2816 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2944x7 : Block 3 7 2944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2816x8 : Block 3 8 2816 := join b2816x7 b2944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4096x7 : Block 3 7 4096 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4224x7 : Block 3 7 4224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4096x8 : Block 3 8 4096 := join b4096x7 b4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5376x7 : Block 3 7 5376 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5504x7 : Block 3 7 5504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5376x8 : Block 3 8 5376 := join b5376x7 b5504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6656x7 : Block 3 7 6656 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6784x7 : Block 3 7 6784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6656x8 : Block 3 8 6656 := join b6656x7 b6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7936x7 : Block 3 7 7936 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8064x7 : Block 3 7 8064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7936x8 : Block 3 8 7936 := join b7936x7 b8064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9216x7 : Block 3 7 9216 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9344x7 : Block 3 7 9344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9216x8 : Block 3 8 9216 := join b9216x7 b9344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10496x7 : Block 3 7 10496 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10624x7 : Block 3 7 10624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10496x8 : Block 3 8 10496 := join b10496x7 b10624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11776x7 : Block 3 7 11776 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11904x7 : Block 3 7 11904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11776x8 : Block 3 8 11776 := join b11776x7 b11904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13056x7 : Block 3 7 13056 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13184x7 : Block 3 7 13184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13056x8 : Block 3 8 13056 := join b13056x7 b13184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14336x7 : Block 3 7 14336 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14464x7 : Block 3 7 14464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14336x8 : Block 3 8 14336 := join b14336x7 b14464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15616x7 : Block 3 7 15616 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15744x7 : Block 3 7 15744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15616x8 : Block 3 8 15616 := join b15616x7 b15744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16896x7 : Block 3 7 16896 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17024x7 : Block 3 7 17024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16896x8 : Block 3 8 16896 := join b16896x7 b17024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18176x7 : Block 3 7 18176 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18304x7 : Block 3 7 18304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18176x8 : Block 3 8 18176 := join b18176x7 b18304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19456x7 : Block 3 7 19456 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19584x7 : Block 3 7 19584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19456x8 : Block 3 8 19456 := join b19456x7 b19584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20736x7 : Block 3 7 20736 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20864x7 : Block 3 7 20864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20736x8 : Block 3 8 20736 := join b20736x7 b20864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22016x7 : Block 3 7 22016 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22144x7 : Block 3 7 22144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22016x8 : Block 3 8 22016 := join b22016x7 b22144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23296x7 : Block 3 7 23296 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23424x7 : Block 3 7 23424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23296x8 : Block 3 8 23296 := join b23296x7 b23424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24576x7 : Block 3 7 24576 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24704x7 : Block 3 7 24704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24576x8 : Block 3 8 24576 := join b24576x7 b24704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25856x7 : Block 3 7 25856 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25984x7 : Block 3 7 25984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25856x8 : Block 3 8 25856 := join b25856x7 b25984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27136x7 : Block 3 7 27136 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27264x7 : Block 3 7 27264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27136x8 : Block 3 8 27136 := join b27136x7 b27264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28416x7 : Block 3 7 28416 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28544x7 : Block 3 7 28544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28416x8 : Block 3 8 28416 := join b28416x7 b28544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29696x7 : Block 3 7 29696 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29824x7 : Block 3 7 29824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29696x8 : Block 3 8 29696 := join b29696x7 b29824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30976x7 : Block 3 7 30976 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31104x7 : Block 3 7 31104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30976x8 : Block 3 8 30976 := join b30976x7 b31104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32256x7 : Block 3 7 32256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32384x7 : Block 3 7 32384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32256x8 : Block 3 8 32256 := join b32256x7 b32384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33536x7 : Block 3 7 33536 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33664x7 : Block 3 7 33664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b33536x8 : Block 3 8 33536 := join b33536x7 b33664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34816x7 : Block 3 7 34816 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34944x7 : Block 3 7 34944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b34816x8 : Block 3 8 34816 := join b34816x7 b34944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36096x7 : Block 3 7 36096 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36224x7 : Block 3 7 36224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b36096x8 : Block 3 8 36096 := join b36096x7 b36224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37376x7 : Block 3 7 37376 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37504x7 : Block 3 7 37504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b37376x8 : Block 3 8 37376 := join b37376x7 b37504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38656x7 : Block 3 7 38656 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38784x7 : Block 3 7 38784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b38656x8 : Block 3 8 38656 := join b38656x7 b38784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39936x7 : Block 3 7 39936 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40064x7 : Block 3 7 40064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b39936x8 : Block 3 8 39936 := join b39936x7 b40064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41216x7 : Block 3 7 41216 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41344x7 : Block 3 7 41344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b41216x8 : Block 3 8 41216 := join b41216x7 b41344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42496x7 : Block 3 7 42496 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42624x7 : Block 3 7 42624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b42496x8 : Block 3 8 42496 := join b42496x7 b42624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43776x7 : Block 3 7 43776 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43904x7 : Block 3 7 43904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b43776x8 : Block 3 8 43776 := join b43776x7 b43904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45056x7 : Block 3 7 45056 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45184x7 : Block 3 7 45184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b45056x8 : Block 3 8 45056 := join b45056x7 b45184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46336x7 : Block 3 7 46336 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46464x7 : Block 3 7 46464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b46336x8 : Block 3 8 46336 := join b46336x7 b46464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47616x7 : Block 3 7 47616 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47744x7 : Block 3 7 47744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b47616x8 : Block 3 8 47616 := join b47616x7 b47744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48896x7 : Block 3 7 48896 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49024x7 : Block 3 7 49024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b48896x8 : Block 3 8 48896 := join b48896x7 b49024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50176x7 : Block 3 7 50176 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50304x7 : Block 3 7 50304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b50176x8 : Block 3 8 50176 := join b50176x7 b50304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51456x7 : Block 3 7 51456 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51584x7 : Block 3 7 51584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b51456x8 : Block 3 8 51456 := join b51456x7 b51584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52736x7 : Block 3 7 52736 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52864x7 : Block 3 7 52864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b52736x8 : Block 3 8 52736 := join b52736x7 b52864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54016x7 : Block 3 7 54016 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54144x7 : Block 3 7 54144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b54016x8 : Block 3 8 54016 := join b54016x7 b54144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55296x7 : Block 3 7 55296 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55424x7 : Block 3 7 55424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b55296x8 : Block 3 8 55296 := join b55296x7 b55424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56576x7 : Block 3 7 56576 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56704x7 : Block 3 7 56704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b56576x8 : Block 3 8 56576 := join b56576x7 b56704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57856x7 : Block 3 7 57856 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57984x7 : Block 3 7 57984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b57856x8 : Block 3 8 57856 := join b57856x7 b57984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59136x7 : Block 3 7 59136 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59264x7 : Block 3 7 59264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b59136x8 : Block 3 8 59136 := join b59136x7 b59264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60416x7 : Block 3 7 60416 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60544x7 : Block 3 7 60544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b60416x8 : Block 3 8 60416 := join b60416x7 b60544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61696x7 : Block 3 7 61696 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61824x7 : Block 3 7 61824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b61696x8 : Block 3 8 61696 := join b61696x7 b61824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62976x7 : Block 3 7 62976 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63104x7 : Block 3 7 63104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b62976x8 : Block 3 8 62976 := join b62976x7 b63104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64256x7 : Block 3 7 64256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64384x7 : Block 3 7 64384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b64256x8 : Block 3 8 64256 := join b64256x7 b64384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65536x6 : Block 3 6 65536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65600x6 : Block 3 6 65600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65536x7 : Block 3 7 65536 := join b65536x6 b65600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65664x6 : Block 3 6 65664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65728x6 : Block 3 6 65728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65664x7 : Block 3 7 65664 := join b65664x6 b65728x6
noncomputable def b65536x8 : Block 3 8 65536 := join b65536x7 b65664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66816x6 : Block 3 6 66816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66880x6 : Block 3 6 66880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66816x7 : Block 3 7 66816 := join b66816x6 b66880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66944x6 : Block 3 6 66944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67008x6 : Block 3 6 67008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66944x7 : Block 3 7 66944 := join b66944x6 b67008x6
noncomputable def b66816x8 : Block 3 8 66816 := join b66816x7 b66944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68096x6 : Block 3 6 68096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68160x6 : Block 3 6 68160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68096x7 : Block 3 7 68096 := join b68096x6 b68160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68224x6 : Block 3 6 68224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68288x6 : Block 3 6 68288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68224x7 : Block 3 7 68224 := join b68224x6 b68288x6
noncomputable def b68096x8 : Block 3 8 68096 := join b68096x7 b68224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69376x6 : Block 3 6 69376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69440x6 : Block 3 6 69440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69376x7 : Block 3 7 69376 := join b69376x6 b69440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69504x6 : Block 3 6 69504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69568x6 : Block 3 6 69568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b69504x7 : Block 3 7 69504 := join b69504x6 b69568x6
noncomputable def b69376x8 : Block 3 8 69376 := join b69376x7 b69504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70656x6 : Block 3 6 70656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70720x6 : Block 3 6 70720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70656x7 : Block 3 7 70656 := join b70656x6 b70720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70784x6 : Block 3 6 70784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70848x6 : Block 3 6 70848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70784x7 : Block 3 7 70784 := join b70784x6 b70848x6
noncomputable def b70656x8 : Block 3 8 70656 := join b70656x7 b70784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71936x6 : Block 3 6 71936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72000x6 : Block 3 6 72000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71936x7 : Block 3 7 71936 := join b71936x6 b72000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72064x6 : Block 3 6 72064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72128x6 : Block 3 6 72128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72064x7 : Block 3 7 72064 := join b72064x6 b72128x6
noncomputable def b71936x8 : Block 3 8 71936 := join b71936x7 b72064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73216x6 : Block 3 6 73216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73280x6 : Block 3 6 73280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73216x7 : Block 3 7 73216 := join b73216x6 b73280x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73344x6 : Block 3 6 73344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73408x6 : Block 3 6 73408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73344x7 : Block 3 7 73344 := join b73344x6 b73408x6
noncomputable def b73216x8 : Block 3 8 73216 := join b73216x7 b73344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74496x6 : Block 3 6 74496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74560x6 : Block 3 6 74560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74496x7 : Block 3 7 74496 := join b74496x6 b74560x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74624x6 : Block 3 6 74624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74688x6 : Block 3 6 74688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74624x7 : Block 3 7 74624 := join b74624x6 b74688x6
noncomputable def b74496x8 : Block 3 8 74496 := join b74496x7 b74624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75776x6 : Block 3 6 75776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75840x6 : Block 3 6 75840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75776x7 : Block 3 7 75776 := join b75776x6 b75840x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75904x6 : Block 3 6 75904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75968x6 : Block 3 6 75968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75904x7 : Block 3 7 75904 := join b75904x6 b75968x6
noncomputable def b75776x8 : Block 3 8 75776 := join b75776x7 b75904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77056x6 : Block 3 6 77056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77120x6 : Block 3 6 77120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77056x7 : Block 3 7 77056 := join b77056x6 b77120x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77184x6 : Block 3 6 77184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77248x6 : Block 3 6 77248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77184x7 : Block 3 7 77184 := join b77184x6 b77248x6
noncomputable def b77056x8 : Block 3 8 77056 := join b77056x7 b77184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78336x6 : Block 3 6 78336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78400x6 : Block 3 6 78400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78336x7 : Block 3 7 78336 := join b78336x6 b78400x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78464x6 : Block 3 6 78464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78528x6 : Block 3 6 78528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b78464x7 : Block 3 7 78464 := join b78464x6 b78528x6
noncomputable def b78336x8 : Block 3 8 78336 := join b78336x7 b78464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79616x6 : Block 3 6 79616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79680x6 : Block 3 6 79680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79616x7 : Block 3 7 79616 := join b79616x6 b79680x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79744x6 : Block 3 6 79744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79808x6 : Block 3 6 79808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79744x7 : Block 3 7 79744 := join b79744x6 b79808x6
noncomputable def b79616x8 : Block 3 8 79616 := join b79616x7 b79744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80896x6 : Block 3 6 80896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80960x6 : Block 3 6 80960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80896x7 : Block 3 7 80896 := join b80896x6 b80960x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81024x6 : Block 3 6 81024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81088x6 : Block 3 6 81088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81024x7 : Block 3 7 81024 := join b81024x6 b81088x6
noncomputable def b80896x8 : Block 3 8 80896 := join b80896x7 b81024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82176x6 : Block 3 6 82176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82240x6 : Block 3 6 82240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82176x7 : Block 3 7 82176 := join b82176x6 b82240x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82304x6 : Block 3 6 82304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82368x6 : Block 3 6 82368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82304x7 : Block 3 7 82304 := join b82304x6 b82368x6
noncomputable def b82176x8 : Block 3 8 82176 := join b82176x7 b82304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83456x6 : Block 3 6 83456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83520x6 : Block 3 6 83520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83456x7 : Block 3 7 83456 := join b83456x6 b83520x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83584x6 : Block 3 6 83584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83648x6 : Block 3 6 83648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83584x7 : Block 3 7 83584 := join b83584x6 b83648x6
noncomputable def b83456x8 : Block 3 8 83456 := join b83456x7 b83584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84736x6 : Block 3 6 84736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84800x6 : Block 3 6 84800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84736x7 : Block 3 7 84736 := join b84736x6 b84800x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84864x6 : Block 3 6 84864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84928x6 : Block 3 6 84928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84864x7 : Block 3 7 84864 := join b84864x6 b84928x6
noncomputable def b84736x8 : Block 3 8 84736 := join b84736x7 b84864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86016x6 : Block 3 6 86016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86080x6 : Block 3 6 86080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86016x7 : Block 3 7 86016 := join b86016x6 b86080x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86144x6 : Block 3 6 86144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86208x6 : Block 3 6 86208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86144x7 : Block 3 7 86144 := join b86144x6 b86208x6
noncomputable def b86016x8 : Block 3 8 86016 := join b86016x7 b86144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87296x6 : Block 3 6 87296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87360x6 : Block 3 6 87360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87296x7 : Block 3 7 87296 := join b87296x6 b87360x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87424x6 : Block 3 6 87424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87488x6 : Block 3 6 87488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b87424x7 : Block 3 7 87424 := join b87424x6 b87488x6
noncomputable def b87296x8 : Block 3 8 87296 := join b87296x7 b87424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88576x6 : Block 3 6 88576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88640x6 : Block 3 6 88640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88576x7 : Block 3 7 88576 := join b88576x6 b88640x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88704x6 : Block 3 6 88704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88768x6 : Block 3 6 88768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88704x7 : Block 3 7 88704 := join b88704x6 b88768x6
noncomputable def b88576x8 : Block 3 8 88576 := join b88576x7 b88704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89856x6 : Block 3 6 89856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89920x6 : Block 3 6 89920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89856x7 : Block 3 7 89856 := join b89856x6 b89920x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89984x6 : Block 3 6 89984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90048x6 : Block 3 6 90048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89984x7 : Block 3 7 89984 := join b89984x6 b90048x6
noncomputable def b89856x8 : Block 3 8 89856 := join b89856x7 b89984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91136x6 : Block 3 6 91136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91200x6 : Block 3 6 91200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91136x7 : Block 3 7 91136 := join b91136x6 b91200x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91264x6 : Block 3 6 91264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91328x6 : Block 3 6 91328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91264x7 : Block 3 7 91264 := join b91264x6 b91328x6
noncomputable def b91136x8 : Block 3 8 91136 := join b91136x7 b91264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92416x6 : Block 3 6 92416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92480x6 : Block 3 6 92480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92416x7 : Block 3 7 92416 := join b92416x6 b92480x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92544x6 : Block 3 6 92544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92608x6 : Block 3 6 92608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92544x7 : Block 3 7 92544 := join b92544x6 b92608x6
noncomputable def b92416x8 : Block 3 8 92416 := join b92416x7 b92544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93696x6 : Block 3 6 93696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93760x6 : Block 3 6 93760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93696x7 : Block 3 7 93696 := join b93696x6 b93760x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93824x6 : Block 3 6 93824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93888x6 : Block 3 6 93888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93824x7 : Block 3 7 93824 := join b93824x6 b93888x6
noncomputable def b93696x8 : Block 3 8 93696 := join b93696x7 b93824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94976x6 : Block 3 6 94976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95040x6 : Block 3 6 95040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94976x7 : Block 3 7 94976 := join b94976x6 b95040x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95104x6 : Block 3 6 95104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95168x6 : Block 3 6 95168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b95104x7 : Block 3 7 95104 := join b95104x6 b95168x6
noncomputable def b94976x8 : Block 3 8 94976 := join b94976x7 b95104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96256x6 : Block 3 6 96256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96320x6 : Block 3 6 96320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96256x7 : Block 3 7 96256 := join b96256x6 b96320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96384x6 : Block 3 6 96384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96448x6 : Block 3 6 96448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b96384x7 : Block 3 7 96384 := join b96384x6 b96448x6
noncomputable def b96256x8 : Block 3 8 96256 := join b96256x7 b96384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97536x6 : Block 3 6 97536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97600x6 : Block 3 6 97600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97536x7 : Block 3 7 97536 := join b97536x6 b97600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97664x6 : Block 3 6 97664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97728x6 : Block 3 6 97728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97664x7 : Block 3 7 97664 := join b97664x6 b97728x6
noncomputable def b97536x8 : Block 3 8 97536 := join b97536x7 b97664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98816x6 : Block 3 6 98816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98880x6 : Block 3 6 98880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98816x7 : Block 3 7 98816 := join b98816x6 b98880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98944x6 : Block 3 6 98944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99008x6 : Block 3 6 99008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98944x7 : Block 3 7 98944 := join b98944x6 b99008x6
noncomputable def b98816x8 : Block 3 8 98816 := join b98816x7 b98944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100096x6 : Block 3 6 100096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100160x6 : Block 3 6 100160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100096x7 : Block 3 7 100096 := join b100096x6 b100160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100224x6 : Block 3 6 100224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100288x6 : Block 3 6 100288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100224x7 : Block 3 7 100224 := join b100224x6 b100288x6
noncomputable def b100096x8 : Block 3 8 100096 := join b100096x7 b100224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101376x6 : Block 3 6 101376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101440x6 : Block 3 6 101440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101376x7 : Block 3 7 101376 := join b101376x6 b101440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101504x6 : Block 3 6 101504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101568x6 : Block 3 6 101568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b101504x7 : Block 3 7 101504 := join b101504x6 b101568x6
noncomputable def b101376x8 : Block 3 8 101376 := join b101376x7 b101504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102656x6 : Block 3 6 102656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102720x6 : Block 3 6 102720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102656x7 : Block 3 7 102656 := join b102656x6 b102720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102784x6 : Block 3 6 102784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102848x6 : Block 3 6 102848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102784x7 : Block 3 7 102784 := join b102784x6 b102848x6
noncomputable def b102656x8 : Block 3 8 102656 := join b102656x7 b102784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103936x6 : Block 3 6 103936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104000x6 : Block 3 6 104000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103936x7 : Block 3 7 103936 := join b103936x6 b104000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104064x6 : Block 3 6 104064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104128x6 : Block 3 6 104128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104064x7 : Block 3 7 104064 := join b104064x6 b104128x6
noncomputable def b103936x8 : Block 3 8 103936 := join b103936x7 b104064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105216x6 : Block 3 6 105216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105280x6 : Block 3 6 105280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105216x7 : Block 3 7 105216 := join b105216x6 b105280x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105344x6 : Block 3 6 105344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105408x6 : Block 3 6 105408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105344x7 : Block 3 7 105344 := join b105344x6 b105408x6
noncomputable def b105216x8 : Block 3 8 105216 := join b105216x7 b105344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106496x6 : Block 3 6 106496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106560x6 : Block 3 6 106560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106496x7 : Block 3 7 106496 := join b106496x6 b106560x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106624x6 : Block 3 6 106624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106688x6 : Block 3 6 106688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106624x7 : Block 3 7 106624 := join b106624x6 b106688x6
noncomputable def b106496x8 : Block 3 8 106496 := join b106496x7 b106624x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107776x6 : Block 3 6 107776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107840x6 : Block 3 6 107840 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107776x7 : Block 3 7 107776 := join b107776x6 b107840x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107904x6 : Block 3 6 107904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107968x6 : Block 3 6 107968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107904x7 : Block 3 7 107904 := join b107904x6 b107968x6
noncomputable def b107776x8 : Block 3 8 107776 := join b107776x7 b107904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109056x6 : Block 3 6 109056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109120x6 : Block 3 6 109120 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109056x7 : Block 3 7 109056 := join b109056x6 b109120x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109184x6 : Block 3 6 109184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109248x6 : Block 3 6 109248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109184x7 : Block 3 7 109184 := join b109184x6 b109248x6
noncomputable def b109056x8 : Block 3 8 109056 := join b109056x7 b109184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110336x6 : Block 3 6 110336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110400x6 : Block 3 6 110400 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110336x7 : Block 3 7 110336 := join b110336x6 b110400x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110464x6 : Block 3 6 110464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110528x6 : Block 3 6 110528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b110464x7 : Block 3 7 110464 := join b110464x6 b110528x6
noncomputable def b110336x8 : Block 3 8 110336 := join b110336x7 b110464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111616x6 : Block 3 6 111616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111680x6 : Block 3 6 111680 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111616x7 : Block 3 7 111616 := join b111616x6 b111680x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111744x6 : Block 3 6 111744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111808x6 : Block 3 6 111808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111744x7 : Block 3 7 111744 := join b111744x6 b111808x6
noncomputable def b111616x8 : Block 3 8 111616 := join b111616x7 b111744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112896x6 : Block 3 6 112896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112960x6 : Block 3 6 112960 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112896x7 : Block 3 7 112896 := join b112896x6 b112960x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113024x6 : Block 3 6 113024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113088x6 : Block 3 6 113088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113024x7 : Block 3 7 113024 := join b113024x6 b113088x6
noncomputable def b112896x8 : Block 3 8 112896 := join b112896x7 b113024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114176x6 : Block 3 6 114176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114240x6 : Block 3 6 114240 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114176x7 : Block 3 7 114176 := join b114176x6 b114240x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114304x6 : Block 3 6 114304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114368x6 : Block 3 6 114368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114304x7 : Block 3 7 114304 := join b114304x6 b114368x6
noncomputable def b114176x8 : Block 3 8 114176 := join b114176x7 b114304x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115456x6 : Block 3 6 115456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115520x6 : Block 3 6 115520 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115456x7 : Block 3 7 115456 := join b115456x6 b115520x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115584x6 : Block 3 6 115584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115648x6 : Block 3 6 115648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115584x7 : Block 3 7 115584 := join b115584x6 b115648x6
noncomputable def b115456x8 : Block 3 8 115456 := join b115456x7 b115584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116736x6 : Block 3 6 116736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116800x6 : Block 3 6 116800 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116736x7 : Block 3 7 116736 := join b116736x6 b116800x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116864x6 : Block 3 6 116864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116928x6 : Block 3 6 116928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116864x7 : Block 3 7 116864 := join b116864x6 b116928x6
noncomputable def b116736x8 : Block 3 8 116736 := join b116736x7 b116864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118016x6 : Block 3 6 118016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118080x6 : Block 3 6 118080 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118016x7 : Block 3 7 118016 := join b118016x6 b118080x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118144x6 : Block 3 6 118144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118208x6 : Block 3 6 118208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118144x7 : Block 3 7 118144 := join b118144x6 b118208x6
noncomputable def b118016x8 : Block 3 8 118016 := join b118016x7 b118144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119296x6 : Block 3 6 119296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119360x6 : Block 3 6 119360 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119296x7 : Block 3 7 119296 := join b119296x6 b119360x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119424x6 : Block 3 6 119424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119488x6 : Block 3 6 119488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b119424x7 : Block 3 7 119424 := join b119424x6 b119488x6
noncomputable def b119296x8 : Block 3 8 119296 := join b119296x7 b119424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120576x6 : Block 3 6 120576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120640x6 : Block 3 6 120640 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120576x7 : Block 3 7 120576 := join b120576x6 b120640x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120704x6 : Block 3 6 120704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120768x6 : Block 3 6 120768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120704x7 : Block 3 7 120704 := join b120704x6 b120768x6
noncomputable def b120576x8 : Block 3 8 120576 := join b120576x7 b120704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121856x6 : Block 3 6 121856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121920x6 : Block 3 6 121920 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121856x7 : Block 3 7 121856 := join b121856x6 b121920x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121984x6 : Block 3 6 121984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122048x6 : Block 3 6 122048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121984x7 : Block 3 7 121984 := join b121984x6 b122048x6
noncomputable def b121856x8 : Block 3 8 121856 := join b121856x7 b121984x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123136x6 : Block 3 6 123136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123200x6 : Block 3 6 123200 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123136x7 : Block 3 7 123136 := join b123136x6 b123200x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123264x6 : Block 3 6 123264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123328x6 : Block 3 6 123328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123264x7 : Block 3 7 123264 := join b123264x6 b123328x6
noncomputable def b123136x8 : Block 3 8 123136 := join b123136x7 b123264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124416x6 : Block 3 6 124416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124480x6 : Block 3 6 124480 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124416x7 : Block 3 7 124416 := join b124416x6 b124480x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124544x6 : Block 3 6 124544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124608x6 : Block 3 6 124608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124544x7 : Block 3 7 124544 := join b124544x6 b124608x6
noncomputable def b124416x8 : Block 3 8 124416 := join b124416x7 b124544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125696x6 : Block 3 6 125696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125760x6 : Block 3 6 125760 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125696x7 : Block 3 7 125696 := join b125696x6 b125760x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125824x6 : Block 3 6 125824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125888x6 : Block 3 6 125888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125824x7 : Block 3 7 125824 := join b125824x6 b125888x6
noncomputable def b125696x8 : Block 3 8 125696 := join b125696x7 b125824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126976x6 : Block 3 6 126976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127040x6 : Block 3 6 127040 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126976x7 : Block 3 7 126976 := join b126976x6 b127040x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127104x6 : Block 3 6 127104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127168x6 : Block 3 6 127168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b127104x7 : Block 3 7 127104 := join b127104x6 b127168x6
noncomputable def b126976x8 : Block 3 8 126976 := join b126976x7 b127104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128256x6 : Block 3 6 128256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128320x6 : Block 3 6 128320 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128256x7 : Block 3 7 128256 := join b128256x6 b128320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128384x6 : Block 3 6 128384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128448x6 : Block 3 6 128448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128384x7 : Block 3 7 128384 := join b128384x6 b128448x6
noncomputable def b128256x8 : Block 3 8 128256 := join b128256x7 b128384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129536x6 : Block 3 6 129536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129600x6 : Block 3 6 129600 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129536x7 : Block 3 7 129536 := join b129536x6 b129600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129664x6 : Block 3 6 129664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129728x6 : Block 3 6 129728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129664x7 : Block 3 7 129664 := join b129664x6 b129728x6
noncomputable def b129536x8 : Block 3 8 129536 := join b129536x7 b129664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130816x6 : Block 3 6 130816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130880x6 : Block 3 6 130880 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130816x7 : Block 3 7 130816 := join b130816x6 b130880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130944x6 : Block 3 6 130944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131008x6 : Block 3 6 131008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130944x7 : Block 3 7 130944 := join b130944x6 b131008x6
noncomputable def b130816x8 : Block 3 8 130816 := join b130816x7 b130944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132096x6 : Block 3 6 132096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132160x6 : Block 3 6 132160 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132096x7 : Block 3 7 132096 := join b132096x6 b132160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132224x6 : Block 3 6 132224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132288x6 : Block 3 6 132288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132224x7 : Block 3 7 132224 := join b132224x6 b132288x6
noncomputable def b132096x8 : Block 3 8 132096 := join b132096x7 b132224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133376x6 : Block 3 6 133376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133440x6 : Block 3 6 133440 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133376x7 : Block 3 7 133376 := join b133376x6 b133440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133504x6 : Block 3 6 133504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133568x6 : Block 3 6 133568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b133504x7 : Block 3 7 133504 := join b133504x6 b133568x6
noncomputable def b133376x8 : Block 3 8 133376 := join b133376x7 b133504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134656x6 : Block 3 6 134656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134720x6 : Block 3 6 134720 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134656x7 : Block 3 7 134656 := join b134656x6 b134720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134784x6 : Block 3 6 134784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134848x6 : Block 3 6 134848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134784x7 : Block 3 7 134784 := join b134784x6 b134848x6
noncomputable def b134656x8 : Block 3 8 134656 := join b134656x7 b134784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135936x6 : Block 3 6 135936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136000x6 : Block 3 6 136000 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135936x7 : Block 3 7 135936 := join b135936x6 b136000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136064x6 : Block 3 6 136064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136128x6 : Block 3 6 136128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136064x7 : Block 3 7 136064 := join b136064x6 b136128x6
noncomputable def b135936x8 : Block 3 8 135936 := join b135936x7 b136064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137216x6 : Block 3 6 137216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137280x6 : Block 3 6 137280 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137216x7 : Block 3 7 137216 := join b137216x6 b137280x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137344x6 : Block 3 6 137344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137408x6 : Block 3 6 137408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137344x7 : Block 3 7 137344 := join b137344x6 b137408x6
noncomputable def b137216x8 : Block 3 8 137216 := join b137216x7 b137344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138496x6 : Block 3 6 138496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138560x6 : Block 3 6 138560 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138496x7 : Block 3 7 138496 := join b138496x6 b138560x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138624x6 : Block 3 6 138624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138688x6 : Block 3 6 138688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138624x7 : Block 3 7 138624 := join b138624x6 b138688x6
noncomputable def b138496x8 : Block 3 8 138496 := join b138496x7 b138624x7

end AP3361.Q3Hist
