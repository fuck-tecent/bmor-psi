import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q5Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0x7 : Block 5 7 0 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128x7 : Block 5 7 128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b0x8 : Block 5 8 0 := join b0x7 b128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b768x7 : Block 5 7 768 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b896x7 : Block 5 7 896 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b768x8 : Block 5 8 768 := join b768x7 b896x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1536x7 : Block 5 7 1536 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1664x7 : Block 5 7 1664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1536x8 : Block 5 8 1536 := join b1536x7 b1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2304x7 : Block 5 7 2304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2432x7 : Block 5 7 2432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2304x8 : Block 5 8 2304 := join b2304x7 b2432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3072x7 : Block 5 7 3072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3200x7 : Block 5 7 3200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3072x8 : Block 5 8 3072 := join b3072x7 b3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3840x7 : Block 5 7 3840 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3968x7 : Block 5 7 3968 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3840x8 : Block 5 8 3840 := join b3840x7 b3968x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4608x7 : Block 5 7 4608 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4736x7 : Block 5 7 4736 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4608x8 : Block 5 8 4608 := join b4608x7 b4736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5376x7 : Block 5 7 5376 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5504x7 : Block 5 7 5504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b5376x8 : Block 5 8 5376 := join b5376x7 b5504x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6144x7 : Block 5 7 6144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6272x7 : Block 5 7 6272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6144x8 : Block 5 8 6144 := join b6144x7 b6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6912x7 : Block 5 7 6912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7040x7 : Block 5 7 7040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6912x8 : Block 5 8 6912 := join b6912x7 b7040x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7680x7 : Block 5 7 7680 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7808x7 : Block 5 7 7808 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7680x8 : Block 5 8 7680 := join b7680x7 b7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8448x7 : Block 5 7 8448 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8576x7 : Block 5 7 8576 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8448x8 : Block 5 8 8448 := join b8448x7 b8576x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9216x7 : Block 5 7 9216 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9344x7 : Block 5 7 9344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9216x8 : Block 5 8 9216 := join b9216x7 b9344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9984x7 : Block 5 7 9984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10112x7 : Block 5 7 10112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9984x8 : Block 5 8 9984 := join b9984x7 b10112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10752x7 : Block 5 7 10752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10880x7 : Block 5 7 10880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b10752x8 : Block 5 8 10752 := join b10752x7 b10880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11520x7 : Block 5 7 11520 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11648x7 : Block 5 7 11648 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11520x8 : Block 5 8 11520 := join b11520x7 b11648x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12288x7 : Block 5 7 12288 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12416x7 : Block 5 7 12416 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12288x8 : Block 5 8 12288 := join b12288x7 b12416x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13056x7 : Block 5 7 13056 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13184x7 : Block 5 7 13184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13056x8 : Block 5 8 13056 := join b13056x7 b13184x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13824x7 : Block 5 7 13824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13952x7 : Block 5 7 13952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13824x8 : Block 5 8 13824 := join b13824x7 b13952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14592x7 : Block 5 7 14592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14720x7 : Block 5 7 14720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b14592x8 : Block 5 8 14592 := join b14592x7 b14720x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15360x7 : Block 5 7 15360 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15488x7 : Block 5 7 15488 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15360x8 : Block 5 8 15360 := join b15360x7 b15488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16128x7 : Block 5 7 16128 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16256x7 : Block 5 7 16256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16128x8 : Block 5 8 16128 := join b16128x7 b16256x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16896x7 : Block 5 7 16896 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17024x7 : Block 5 7 17024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16896x8 : Block 5 8 16896 := join b16896x7 b17024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17664x7 : Block 5 7 17664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17792x7 : Block 5 7 17792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17664x8 : Block 5 8 17664 := join b17664x7 b17792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18432x7 : Block 5 7 18432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18560x7 : Block 5 7 18560 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18432x8 : Block 5 8 18432 := join b18432x7 b18560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19200x7 : Block 5 7 19200 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19328x7 : Block 5 7 19328 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19200x8 : Block 5 8 19200 := join b19200x7 b19328x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19968x7 : Block 5 7 19968 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20096x7 : Block 5 7 20096 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b19968x8 : Block 5 8 19968 := join b19968x7 b20096x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20736x7 : Block 5 7 20736 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20864x7 : Block 5 7 20864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20736x8 : Block 5 8 20736 := join b20736x7 b20864x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21504x7 : Block 5 7 21504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21632x7 : Block 5 7 21632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b21504x8 : Block 5 8 21504 := join b21504x7 b21632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22272x7 : Block 5 7 22272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22400x7 : Block 5 7 22400 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22272x8 : Block 5 8 22272 := join b22272x7 b22400x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23040x7 : Block 5 7 23040 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23168x7 : Block 5 7 23168 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23040x8 : Block 5 8 23040 := join b23040x7 b23168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23808x7 : Block 5 7 23808 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23936x7 : Block 5 7 23936 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b23808x8 : Block 5 8 23808 := join b23808x7 b23936x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24576x7 : Block 5 7 24576 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24704x7 : Block 5 7 24704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24576x8 : Block 5 8 24576 := join b24576x7 b24704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25344x7 : Block 5 7 25344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25472x7 : Block 5 7 25472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25344x8 : Block 5 8 25344 := join b25344x7 b25472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26112x7 : Block 5 7 26112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26240x7 : Block 5 7 26240 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26112x8 : Block 5 8 26112 := join b26112x7 b26240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26880x7 : Block 5 7 26880 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27008x7 : Block 5 7 27008 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26880x8 : Block 5 8 26880 := join b26880x7 b27008x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27648x7 : Block 5 7 27648 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27776x7 : Block 5 7 27776 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27648x8 : Block 5 8 27648 := join b27648x7 b27776x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28416x7 : Block 5 7 28416 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28544x7 : Block 5 7 28544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b28416x8 : Block 5 8 28416 := join b28416x7 b28544x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29184x7 : Block 5 7 29184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29312x7 : Block 5 7 29312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29184x8 : Block 5 8 29184 := join b29184x7 b29312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29952x7 : Block 5 7 29952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30080x7 : Block 5 7 30080 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29952x8 : Block 5 8 29952 := join b29952x7 b30080x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30720x7 : Block 5 7 30720 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30848x7 : Block 5 7 30848 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30720x8 : Block 5 8 30720 := join b30720x7 b30848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31488x7 : Block 5 7 31488 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31616x7 : Block 5 7 31616 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b31488x8 : Block 5 8 31488 := join b31488x7 b31616x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32256x7 : Block 5 7 32256 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32384x7 : Block 5 7 32384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b32256x8 : Block 5 8 32256 := join b32256x7 b32384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33024x6 : Block 5 6 33024 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33088x6 : Block 5 6 33088 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33024x7 : Block 5 7 33024 := join b33024x6 b33088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33152x6 : Block 5 6 33152 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33216x6 : Block 5 6 33216 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33152x7 : Block 5 7 33152 := join b33152x6 b33216x6
noncomputable def b33024x8 : Block 5 8 33024 := join b33024x7 b33152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33792x6 : Block 5 6 33792 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33856x6 : Block 5 6 33856 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33792x7 : Block 5 7 33792 := join b33792x6 b33856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33920x6 : Block 5 6 33920 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33984x6 : Block 5 6 33984 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33920x7 : Block 5 7 33920 := join b33920x6 b33984x6
noncomputable def b33792x8 : Block 5 8 33792 := join b33792x7 b33920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34560x6 : Block 5 6 34560 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34624x6 : Block 5 6 34624 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34560x7 : Block 5 7 34560 := join b34560x6 b34624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34688x6 : Block 5 6 34688 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34752x6 : Block 5 6 34752 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34688x7 : Block 5 7 34688 := join b34688x6 b34752x6
noncomputable def b34560x8 : Block 5 8 34560 := join b34560x7 b34688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35328x6 : Block 5 6 35328 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35392x6 : Block 5 6 35392 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35328x7 : Block 5 7 35328 := join b35328x6 b35392x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35456x6 : Block 5 6 35456 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35520x6 : Block 5 6 35520 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b35456x7 : Block 5 7 35456 := join b35456x6 b35520x6
noncomputable def b35328x8 : Block 5 8 35328 := join b35328x7 b35456x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36096x6 : Block 5 6 36096 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36160x6 : Block 5 6 36160 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36096x7 : Block 5 7 36096 := join b36096x6 b36160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36224x6 : Block 5 6 36224 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36288x6 : Block 5 6 36288 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36224x7 : Block 5 7 36224 := join b36224x6 b36288x6
noncomputable def b36096x8 : Block 5 8 36096 := join b36096x7 b36224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36864x6 : Block 5 6 36864 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36928x6 : Block 5 6 36928 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36864x7 : Block 5 7 36864 := join b36864x6 b36928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36992x6 : Block 5 6 36992 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37056x6 : Block 5 6 37056 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b36992x7 : Block 5 7 36992 := join b36992x6 b37056x6
noncomputable def b36864x8 : Block 5 8 36864 := join b36864x7 b36992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37632x6 : Block 5 6 37632 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37696x6 : Block 5 6 37696 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37632x7 : Block 5 7 37632 := join b37632x6 b37696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37760x6 : Block 5 6 37760 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37824x6 : Block 5 6 37824 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b37760x7 : Block 5 7 37760 := join b37760x6 b37824x6
noncomputable def b37632x8 : Block 5 8 37632 := join b37632x7 b37760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38400x6 : Block 5 6 38400 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38464x6 : Block 5 6 38464 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38400x7 : Block 5 7 38400 := join b38400x6 b38464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38528x6 : Block 5 6 38528 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38592x6 : Block 5 6 38592 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b38528x7 : Block 5 7 38528 := join b38528x6 b38592x6
noncomputable def b38400x8 : Block 5 8 38400 := join b38400x7 b38528x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39168x6 : Block 5 6 39168 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39232x6 : Block 5 6 39232 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39168x7 : Block 5 7 39168 := join b39168x6 b39232x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39296x6 : Block 5 6 39296 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39360x6 : Block 5 6 39360 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39296x7 : Block 5 7 39296 := join b39296x6 b39360x6
noncomputable def b39168x8 : Block 5 8 39168 := join b39168x7 b39296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39936x6 : Block 5 6 39936 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40000x6 : Block 5 6 40000 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b39936x7 : Block 5 7 39936 := join b39936x6 b40000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40064x6 : Block 5 6 40064 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40128x6 : Block 5 6 40128 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40064x7 : Block 5 7 40064 := join b40064x6 b40128x6
noncomputable def b39936x8 : Block 5 8 39936 := join b39936x7 b40064x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40704x6 : Block 5 6 40704 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40768x6 : Block 5 6 40768 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40704x7 : Block 5 7 40704 := join b40704x6 b40768x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40832x6 : Block 5 6 40832 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40896x6 : Block 5 6 40896 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b40832x7 : Block 5 7 40832 := join b40832x6 b40896x6
noncomputable def b40704x8 : Block 5 8 40704 := join b40704x7 b40832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41472x6 : Block 5 6 41472 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41536x6 : Block 5 6 41536 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41472x7 : Block 5 7 41472 := join b41472x6 b41536x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41600x6 : Block 5 6 41600 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41664x6 : Block 5 6 41664 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b41600x7 : Block 5 7 41600 := join b41600x6 b41664x6
noncomputable def b41472x8 : Block 5 8 41472 := join b41472x7 b41600x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42240x6 : Block 5 6 42240 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42304x6 : Block 5 6 42304 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42240x7 : Block 5 7 42240 := join b42240x6 b42304x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42368x6 : Block 5 6 42368 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42432x6 : Block 5 6 42432 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b42368x7 : Block 5 7 42368 := join b42368x6 b42432x6
noncomputable def b42240x8 : Block 5 8 42240 := join b42240x7 b42368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43008x6 : Block 5 6 43008 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43072x6 : Block 5 6 43072 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43008x7 : Block 5 7 43008 := join b43008x6 b43072x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43136x6 : Block 5 6 43136 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43200x6 : Block 5 6 43200 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43136x7 : Block 5 7 43136 := join b43136x6 b43200x6
noncomputable def b43008x8 : Block 5 8 43008 := join b43008x7 b43136x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43776x6 : Block 5 6 43776 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43840x6 : Block 5 6 43840 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43776x7 : Block 5 7 43776 := join b43776x6 b43840x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43904x6 : Block 5 6 43904 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43968x6 : Block 5 6 43968 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b43904x7 : Block 5 7 43904 := join b43904x6 b43968x6
noncomputable def b43776x8 : Block 5 8 43776 := join b43776x7 b43904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44544x6 : Block 5 6 44544 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44608x6 : Block 5 6 44608 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44544x7 : Block 5 7 44544 := join b44544x6 b44608x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44672x6 : Block 5 6 44672 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44736x6 : Block 5 6 44736 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b44672x7 : Block 5 7 44672 := join b44672x6 b44736x6
noncomputable def b44544x8 : Block 5 8 44544 := join b44544x7 b44672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45312x6 : Block 5 6 45312 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45376x6 : Block 5 6 45376 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45312x7 : Block 5 7 45312 := join b45312x6 b45376x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45440x6 : Block 5 6 45440 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45504x6 : Block 5 6 45504 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b45440x7 : Block 5 7 45440 := join b45440x6 b45504x6
noncomputable def b45312x8 : Block 5 8 45312 := join b45312x7 b45440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46080x6 : Block 5 6 46080 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46144x6 : Block 5 6 46144 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46080x7 : Block 5 7 46080 := join b46080x6 b46144x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46208x6 : Block 5 6 46208 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46272x6 : Block 5 6 46272 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46208x7 : Block 5 7 46208 := join b46208x6 b46272x6
noncomputable def b46080x8 : Block 5 8 46080 := join b46080x7 b46208x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46848x6 : Block 5 6 46848 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46912x6 : Block 5 6 46912 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46848x7 : Block 5 7 46848 := join b46848x6 b46912x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46976x6 : Block 5 6 46976 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47040x6 : Block 5 6 47040 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b46976x7 : Block 5 7 46976 := join b46976x6 b47040x6
noncomputable def b46848x8 : Block 5 8 46848 := join b46848x7 b46976x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47616x6 : Block 5 6 47616 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47680x6 : Block 5 6 47680 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47616x7 : Block 5 7 47616 := join b47616x6 b47680x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47744x6 : Block 5 6 47744 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47808x6 : Block 5 6 47808 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b47744x7 : Block 5 7 47744 := join b47744x6 b47808x6
noncomputable def b47616x8 : Block 5 8 47616 := join b47616x7 b47744x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48384x6 : Block 5 6 48384 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48448x6 : Block 5 6 48448 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48384x7 : Block 5 7 48384 := join b48384x6 b48448x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48512x6 : Block 5 6 48512 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48576x6 : Block 5 6 48576 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b48512x7 : Block 5 7 48512 := join b48512x6 b48576x6
noncomputable def b48384x8 : Block 5 8 48384 := join b48384x7 b48512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49152x6 : Block 5 6 49152 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49216x6 : Block 5 6 49216 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49152x7 : Block 5 7 49152 := join b49152x6 b49216x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49280x6 : Block 5 6 49280 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49344x6 : Block 5 6 49344 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49280x7 : Block 5 7 49280 := join b49280x6 b49344x6
noncomputable def b49152x8 : Block 5 8 49152 := join b49152x7 b49280x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49920x6 : Block 5 6 49920 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49984x6 : Block 5 6 49984 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b49920x7 : Block 5 7 49920 := join b49920x6 b49984x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50048x6 : Block 5 6 50048 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50112x6 : Block 5 6 50112 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50048x7 : Block 5 7 50048 := join b50048x6 b50112x6
noncomputable def b49920x8 : Block 5 8 49920 := join b49920x7 b50048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50688x6 : Block 5 6 50688 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50752x6 : Block 5 6 50752 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50688x7 : Block 5 7 50688 := join b50688x6 b50752x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50816x6 : Block 5 6 50816 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50880x6 : Block 5 6 50880 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b50816x7 : Block 5 7 50816 := join b50816x6 b50880x6
noncomputable def b50688x8 : Block 5 8 50688 := join b50688x7 b50816x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51456x6 : Block 5 6 51456 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51520x6 : Block 5 6 51520 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51456x7 : Block 5 7 51456 := join b51456x6 b51520x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51584x6 : Block 5 6 51584 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51648x6 : Block 5 6 51648 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b51584x7 : Block 5 7 51584 := join b51584x6 b51648x6
noncomputable def b51456x8 : Block 5 8 51456 := join b51456x7 b51584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52224x6 : Block 5 6 52224 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52288x6 : Block 5 6 52288 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52224x7 : Block 5 7 52224 := join b52224x6 b52288x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52352x6 : Block 5 6 52352 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52416x6 : Block 5 6 52416 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52352x7 : Block 5 7 52352 := join b52352x6 b52416x6
noncomputable def b52224x8 : Block 5 8 52224 := join b52224x7 b52352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52992x6 : Block 5 6 52992 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53056x6 : Block 5 6 53056 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b52992x7 : Block 5 7 52992 := join b52992x6 b53056x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53120x6 : Block 5 6 53120 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53184x6 : Block 5 6 53184 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53120x7 : Block 5 7 53120 := join b53120x6 b53184x6
noncomputable def b52992x8 : Block 5 8 52992 := join b52992x7 b53120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53760x6 : Block 5 6 53760 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53824x6 : Block 5 6 53824 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53760x7 : Block 5 7 53760 := join b53760x6 b53824x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53888x6 : Block 5 6 53888 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53952x6 : Block 5 6 53952 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b53888x7 : Block 5 7 53888 := join b53888x6 b53952x6
noncomputable def b53760x8 : Block 5 8 53760 := join b53760x7 b53888x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54528x6 : Block 5 6 54528 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54592x6 : Block 5 6 54592 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54528x7 : Block 5 7 54528 := join b54528x6 b54592x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54656x6 : Block 5 6 54656 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54720x6 : Block 5 6 54720 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b54656x7 : Block 5 7 54656 := join b54656x6 b54720x6
noncomputable def b54528x8 : Block 5 8 54528 := join b54528x7 b54656x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55296x6 : Block 5 6 55296 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55360x6 : Block 5 6 55360 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55296x7 : Block 5 7 55296 := join b55296x6 b55360x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55424x6 : Block 5 6 55424 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55488x6 : Block 5 6 55488 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b55424x7 : Block 5 7 55424 := join b55424x6 b55488x6
noncomputable def b55296x8 : Block 5 8 55296 := join b55296x7 b55424x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56064x6 : Block 5 6 56064 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56128x6 : Block 5 6 56128 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56064x7 : Block 5 7 56064 := join b56064x6 b56128x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56192x6 : Block 5 6 56192 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56256x6 : Block 5 6 56256 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56192x7 : Block 5 7 56192 := join b56192x6 b56256x6
noncomputable def b56064x8 : Block 5 8 56064 := join b56064x7 b56192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56832x6 : Block 5 6 56832 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56896x6 : Block 5 6 56896 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56832x7 : Block 5 7 56832 := join b56832x6 b56896x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56960x6 : Block 5 6 56960 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57024x6 : Block 5 6 57024 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b56960x7 : Block 5 7 56960 := join b56960x6 b57024x6
noncomputable def b56832x8 : Block 5 8 56832 := join b56832x7 b56960x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57600x6 : Block 5 6 57600 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57664x6 : Block 5 6 57664 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57600x7 : Block 5 7 57600 := join b57600x6 b57664x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57728x6 : Block 5 6 57728 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57792x6 : Block 5 6 57792 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b57728x7 : Block 5 7 57728 := join b57728x6 b57792x6
noncomputable def b57600x8 : Block 5 8 57600 := join b57600x7 b57728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58368x6 : Block 5 6 58368 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58432x6 : Block 5 6 58432 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58368x7 : Block 5 7 58368 := join b58368x6 b58432x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58496x6 : Block 5 6 58496 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58560x6 : Block 5 6 58560 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b58496x7 : Block 5 7 58496 := join b58496x6 b58560x6
noncomputable def b58368x8 : Block 5 8 58368 := join b58368x7 b58496x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59136x6 : Block 5 6 59136 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59200x6 : Block 5 6 59200 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59136x7 : Block 5 7 59136 := join b59136x6 b59200x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59264x6 : Block 5 6 59264 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59328x6 : Block 5 6 59328 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59264x7 : Block 5 7 59264 := join b59264x6 b59328x6
noncomputable def b59136x8 : Block 5 8 59136 := join b59136x7 b59264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59904x6 : Block 5 6 59904 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59968x6 : Block 5 6 59968 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b59904x7 : Block 5 7 59904 := join b59904x6 b59968x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60032x6 : Block 5 6 60032 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60096x6 : Block 5 6 60096 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60032x7 : Block 5 7 60032 := join b60032x6 b60096x6
noncomputable def b59904x8 : Block 5 8 59904 := join b59904x7 b60032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60672x6 : Block 5 6 60672 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60736x6 : Block 5 6 60736 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60672x7 : Block 5 7 60672 := join b60672x6 b60736x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60800x6 : Block 5 6 60800 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60864x6 : Block 5 6 60864 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b60800x7 : Block 5 7 60800 := join b60800x6 b60864x6
noncomputable def b60672x8 : Block 5 8 60672 := join b60672x7 b60800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61440x6 : Block 5 6 61440 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61504x6 : Block 5 6 61504 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61440x7 : Block 5 7 61440 := join b61440x6 b61504x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61568x6 : Block 5 6 61568 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61632x6 : Block 5 6 61632 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b61568x7 : Block 5 7 61568 := join b61568x6 b61632x6
noncomputable def b61440x8 : Block 5 8 61440 := join b61440x7 b61568x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62208x6 : Block 5 6 62208 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62272x6 : Block 5 6 62272 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62208x7 : Block 5 7 62208 := join b62208x6 b62272x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62336x6 : Block 5 6 62336 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62400x6 : Block 5 6 62400 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62336x7 : Block 5 7 62336 := join b62336x6 b62400x6
noncomputable def b62208x8 : Block 5 8 62208 := join b62208x7 b62336x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62976x6 : Block 5 6 62976 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63040x6 : Block 5 6 63040 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b62976x7 : Block 5 7 62976 := join b62976x6 b63040x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63104x6 : Block 5 6 63104 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63168x6 : Block 5 6 63168 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63104x7 : Block 5 7 63104 := join b63104x6 b63168x6
noncomputable def b62976x8 : Block 5 8 62976 := join b62976x7 b63104x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63744x6 : Block 5 6 63744 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63808x6 : Block 5 6 63808 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63744x7 : Block 5 7 63744 := join b63744x6 b63808x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63872x6 : Block 5 6 63872 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63936x6 : Block 5 6 63936 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b63872x7 : Block 5 7 63872 := join b63872x6 b63936x6
noncomputable def b63744x8 : Block 5 8 63744 := join b63744x7 b63872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64512x6 : Block 5 6 64512 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64576x6 : Block 5 6 64576 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64512x7 : Block 5 7 64512 := join b64512x6 b64576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64640x6 : Block 5 6 64640 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64704x6 : Block 5 6 64704 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64640x7 : Block 5 7 64640 := join b64640x6 b64704x6
noncomputable def b64512x8 : Block 5 8 64512 := join b64512x7 b64640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65280x6 : Block 5 6 65280 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65344x6 : Block 5 6 65344 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65280x7 : Block 5 7 65280 := join b65280x6 b65344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65408x6 : Block 5 6 65408 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65472x6 : Block 5 6 65472 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b65408x7 : Block 5 7 65408 := join b65408x6 b65472x6
noncomputable def b65280x8 : Block 5 8 65280 := join b65280x7 b65408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66048x6 : Block 5 6 66048 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66112x6 : Block 5 6 66112 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66048x7 : Block 5 7 66048 := join b66048x6 b66112x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66176x6 : Block 5 6 66176 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66240x6 : Block 5 6 66240 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66176x7 : Block 5 7 66176 := join b66176x6 b66240x6
noncomputable def b66048x8 : Block 5 8 66048 := join b66048x7 b66176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66816x6 : Block 5 6 66816 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66880x6 : Block 5 6 66880 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b66816x7 : Block 5 7 66816 := join b66816x6 b66880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66944x6 : Block 5 6 66944 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67008x6 : Block 5 6 67008 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b66944x7 : Block 5 7 66944 := join b66944x6 b67008x6
noncomputable def b66816x8 : Block 5 8 66816 := join b66816x7 b66944x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67584x6 : Block 5 6 67584 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67648x6 : Block 5 6 67648 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67584x7 : Block 5 7 67584 := join b67584x6 b67648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67712x6 : Block 5 6 67712 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67776x6 : Block 5 6 67776 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b67712x7 : Block 5 7 67712 := join b67712x6 b67776x6
noncomputable def b67584x8 : Block 5 8 67584 := join b67584x7 b67712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68352x6 : Block 5 6 68352 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68416x6 : Block 5 6 68416 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68352x7 : Block 5 7 68352 := join b68352x6 b68416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68480x6 : Block 5 6 68480 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68544x6 : Block 5 6 68544 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b68480x7 : Block 5 7 68480 := join b68480x6 b68544x6
noncomputable def b68352x8 : Block 5 8 68352 := join b68352x7 b68480x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69120x6 : Block 5 6 69120 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69184x6 : Block 5 6 69184 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b69120x7 : Block 5 7 69120 := join b69120x6 b69184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69248x6 : Block 5 6 69248 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69312x6 : Block 5 6 69312 := by
  refine PrimeBands.dense5 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl
noncomputable def b69248x7 : Block 5 7 69248 := join b69248x6 b69312x6
noncomputable def b69120x8 : Block 5 8 69120 := join b69120x7 b69248x7

end AP3361.Q5Hist
