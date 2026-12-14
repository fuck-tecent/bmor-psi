import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact

namespace AP3361.Q3Hist
open AP3361.PrimeHist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1024x7 : Block 3 7 1024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1152x7 : Block 3 7 1152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b1024x8 : Block 3 8 1024 := join b1024x7 b1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2304x7 : Block 3 7 2304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2432x7 : Block 3 7 2432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b2304x8 : Block 3 8 2304 := join b2304x7 b2432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3584x7 : Block 3 7 3584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3712x7 : Block 3 7 3712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b3584x8 : Block 3 8 3584 := join b3584x7 b3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4864x7 : Block 3 7 4864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4992x7 : Block 3 7 4992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b4864x8 : Block 3 8 4864 := join b4864x7 b4992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6144x7 : Block 3 7 6144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6272x7 : Block 3 7 6272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b6144x8 : Block 3 8 6144 := join b6144x7 b6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7424x7 : Block 3 7 7424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7552x7 : Block 3 7 7552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b7424x8 : Block 3 8 7424 := join b7424x7 b7552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8704x7 : Block 3 7 8704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8832x7 : Block 3 7 8832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b8704x8 : Block 3 8 8704 := join b8704x7 b8832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9984x7 : Block 3 7 9984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10112x7 : Block 3 7 10112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b9984x8 : Block 3 8 9984 := join b9984x7 b10112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11264x7 : Block 3 7 11264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11392x7 : Block 3 7 11392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b11264x8 : Block 3 8 11264 := join b11264x7 b11392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12544x7 : Block 3 7 12544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12672x7 : Block 3 7 12672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b12544x8 : Block 3 8 12544 := join b12544x7 b12672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13824x7 : Block 3 7 13824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13952x7 : Block 3 7 13952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b13824x8 : Block 3 8 13824 := join b13824x7 b13952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15104x7 : Block 3 7 15104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15232x7 : Block 3 7 15232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b15104x8 : Block 3 8 15104 := join b15104x7 b15232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16384x7 : Block 3 7 16384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16512x7 : Block 3 7 16512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b16384x8 : Block 3 8 16384 := join b16384x7 b16512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17664x7 : Block 3 7 17664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17792x7 : Block 3 7 17792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b17664x8 : Block 3 8 17664 := join b17664x7 b17792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18944x7 : Block 3 7 18944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19072x7 : Block 3 7 19072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b18944x8 : Block 3 8 18944 := join b18944x7 b19072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20224x7 : Block 3 7 20224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20352x7 : Block 3 7 20352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b20224x8 : Block 3 8 20224 := join b20224x7 b20352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21504x7 : Block 3 7 21504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21632x7 : Block 3 7 21632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b21504x8 : Block 3 8 21504 := join b21504x7 b21632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22784x7 : Block 3 7 22784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22912x7 : Block 3 7 22912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b22784x8 : Block 3 8 22784 := join b22784x7 b22912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24064x7 : Block 3 7 24064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24192x7 : Block 3 7 24192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b24064x8 : Block 3 8 24064 := join b24064x7 b24192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25344x7 : Block 3 7 25344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25472x7 : Block 3 7 25472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b25344x8 : Block 3 8 25344 := join b25344x7 b25472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26624x7 : Block 3 7 26624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26752x7 : Block 3 7 26752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b26624x8 : Block 3 8 26624 := join b26624x7 b26752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27904x7 : Block 3 7 27904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28032x7 : Block 3 7 28032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b27904x8 : Block 3 8 27904 := join b27904x7 b28032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29184x7 : Block 3 7 29184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29312x7 : Block 3 7 29312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b29184x8 : Block 3 8 29184 := join b29184x7 b29312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30464x7 : Block 3 7 30464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30592x7 : Block 3 7 30592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b30464x8 : Block 3 8 30464 := join b30464x7 b30592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31744x7 : Block 3 7 31744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31872x7 : Block 3 7 31872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b31744x8 : Block 3 8 31744 := join b31744x7 b31872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33024x7 : Block 3 7 33024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33152x7 : Block 3 7 33152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b33024x8 : Block 3 8 33024 := join b33024x7 b33152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34304x7 : Block 3 7 34304 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34432x7 : Block 3 7 34432 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b34304x8 : Block 3 8 34304 := join b34304x7 b34432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35584x7 : Block 3 7 35584 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35712x7 : Block 3 7 35712 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b35584x8 : Block 3 8 35584 := join b35584x7 b35712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36864x7 : Block 3 7 36864 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36992x7 : Block 3 7 36992 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b36864x8 : Block 3 8 36864 := join b36864x7 b36992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38144x7 : Block 3 7 38144 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38272x7 : Block 3 7 38272 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b38144x8 : Block 3 8 38144 := join b38144x7 b38272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39424x7 : Block 3 7 39424 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39552x7 : Block 3 7 39552 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b39424x8 : Block 3 8 39424 := join b39424x7 b39552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40704x7 : Block 3 7 40704 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40832x7 : Block 3 7 40832 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b40704x8 : Block 3 8 40704 := join b40704x7 b40832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41984x7 : Block 3 7 41984 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42112x7 : Block 3 7 42112 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b41984x8 : Block 3 8 41984 := join b41984x7 b42112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43264x7 : Block 3 7 43264 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43392x7 : Block 3 7 43392 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b43264x8 : Block 3 8 43264 := join b43264x7 b43392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44544x7 : Block 3 7 44544 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44672x7 : Block 3 7 44672 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b44544x8 : Block 3 8 44544 := join b44544x7 b44672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45824x7 : Block 3 7 45824 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45952x7 : Block 3 7 45952 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b45824x8 : Block 3 8 45824 := join b45824x7 b45952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47104x7 : Block 3 7 47104 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47232x7 : Block 3 7 47232 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b47104x8 : Block 3 8 47104 := join b47104x7 b47232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48384x7 : Block 3 7 48384 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48512x7 : Block 3 7 48512 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b48384x8 : Block 3 8 48384 := join b48384x7 b48512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49664x7 : Block 3 7 49664 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49792x7 : Block 3 7 49792 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b49664x8 : Block 3 8 49664 := join b49664x7 b49792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50944x7 : Block 3 7 50944 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51072x7 : Block 3 7 51072 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b50944x8 : Block 3 8 50944 := join b50944x7 b51072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52224x7 : Block 3 7 52224 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52352x7 : Block 3 7 52352 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b52224x8 : Block 3 8 52224 := join b52224x7 b52352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53504x7 : Block 3 7 53504 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53632x7 : Block 3 7 53632 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b53504x8 : Block 3 8 53504 := join b53504x7 b53632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54784x7 : Block 3 7 54784 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54912x7 : Block 3 7 54912 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b54784x8 : Block 3 8 54784 := join b54784x7 b54912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56064x7 : Block 3 7 56064 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56192x7 : Block 3 7 56192 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b56064x8 : Block 3 8 56064 := join b56064x7 b56192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57344x7 : Block 3 7 57344 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57472x7 : Block 3 7 57472 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b57344x8 : Block 3 8 57344 := join b57344x7 b57472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58624x7 : Block 3 7 58624 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58752x7 : Block 3 7 58752 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b58624x8 : Block 3 8 58624 := join b58624x7 b58752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59904x7 : Block 3 7 59904 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60032x7 : Block 3 7 60032 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b59904x8 : Block 3 8 59904 := join b59904x7 b60032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61184x7 : Block 3 7 61184 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61312x7 : Block 3 7 61312 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b61184x8 : Block 3 8 61184 := join b61184x7 b61312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62464x7 : Block 3 7 62464 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62592x7 : Block 3 7 62592 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b62464x8 : Block 3 8 62464 := join b62464x7 b62592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63744x7 : Block 3 7 63744 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63872x7 : Block 3 7 63872 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b63744x8 : Block 3 8 63744 := join b63744x7 b63872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65024x7 : Block 3 7 65024 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65152x7 : Block 3 7 65152 := by
  refine leafSparse (by decide) ?v (by decide +kernel)
  refine ⟨?val, ?eqn⟩
  case eqn => reduce; rfl
noncomputable def b65024x8 : Block 3 8 65024 := join b65024x7 b65152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66304x6 : Block 3 6 66304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66368x6 : Block 3 6 66368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66304x7 : Block 3 7 66304 := join b66304x6 b66368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66432x6 : Block 3 6 66432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66496x6 : Block 3 6 66496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b66432x7 : Block 3 7 66432 := join b66432x6 b66496x6
noncomputable def b66304x8 : Block 3 8 66304 := join b66304x7 b66432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67584x6 : Block 3 6 67584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67648x6 : Block 3 6 67648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67584x7 : Block 3 7 67584 := join b67584x6 b67648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67712x6 : Block 3 6 67712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67776x6 : Block 3 6 67776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b67712x7 : Block 3 7 67712 := join b67712x6 b67776x6
noncomputable def b67584x8 : Block 3 8 67584 := join b67584x7 b67712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68864x6 : Block 3 6 68864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68928x6 : Block 3 6 68928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68864x7 : Block 3 7 68864 := join b68864x6 b68928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68992x6 : Block 3 6 68992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69056x6 : Block 3 6 69056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b68992x7 : Block 3 7 68992 := join b68992x6 b69056x6
noncomputable def b68864x8 : Block 3 8 68864 := join b68864x7 b68992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70144x6 : Block 3 6 70144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70208x6 : Block 3 6 70208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70144x7 : Block 3 7 70144 := join b70144x6 b70208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70272x6 : Block 3 6 70272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70336x6 : Block 3 6 70336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b70272x7 : Block 3 7 70272 := join b70272x6 b70336x6
noncomputable def b70144x8 : Block 3 8 70144 := join b70144x7 b70272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71424x6 : Block 3 6 71424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71488x6 : Block 3 6 71488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71424x7 : Block 3 7 71424 := join b71424x6 b71488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71552x6 : Block 3 6 71552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71616x6 : Block 3 6 71616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b71552x7 : Block 3 7 71552 := join b71552x6 b71616x6
noncomputable def b71424x8 : Block 3 8 71424 := join b71424x7 b71552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72704x6 : Block 3 6 72704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72768x6 : Block 3 6 72768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72704x7 : Block 3 7 72704 := join b72704x6 b72768x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72832x6 : Block 3 6 72832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72896x6 : Block 3 6 72896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b72832x7 : Block 3 7 72832 := join b72832x6 b72896x6
noncomputable def b72704x8 : Block 3 8 72704 := join b72704x7 b72832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73984x6 : Block 3 6 73984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74048x6 : Block 3 6 74048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b73984x7 : Block 3 7 73984 := join b73984x6 b74048x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74112x6 : Block 3 6 74112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74176x6 : Block 3 6 74176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b74112x7 : Block 3 7 74112 := join b74112x6 b74176x6
noncomputable def b73984x8 : Block 3 8 73984 := join b73984x7 b74112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75264x6 : Block 3 6 75264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75328x6 : Block 3 6 75328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75264x7 : Block 3 7 75264 := join b75264x6 b75328x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75392x6 : Block 3 6 75392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75456x6 : Block 3 6 75456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b75392x7 : Block 3 7 75392 := join b75392x6 b75456x6
noncomputable def b75264x8 : Block 3 8 75264 := join b75264x7 b75392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76544x6 : Block 3 6 76544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76608x6 : Block 3 6 76608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76544x7 : Block 3 7 76544 := join b76544x6 b76608x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76672x6 : Block 3 6 76672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76736x6 : Block 3 6 76736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b76672x7 : Block 3 7 76672 := join b76672x6 b76736x6
noncomputable def b76544x8 : Block 3 8 76544 := join b76544x7 b76672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77824x6 : Block 3 6 77824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77888x6 : Block 3 6 77888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77824x7 : Block 3 7 77824 := join b77824x6 b77888x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77952x6 : Block 3 6 77952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78016x6 : Block 3 6 78016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b77952x7 : Block 3 7 77952 := join b77952x6 b78016x6
noncomputable def b77824x8 : Block 3 8 77824 := join b77824x7 b77952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79104x6 : Block 3 6 79104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79168x6 : Block 3 6 79168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79104x7 : Block 3 7 79104 := join b79104x6 b79168x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79232x6 : Block 3 6 79232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79296x6 : Block 3 6 79296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b79232x7 : Block 3 7 79232 := join b79232x6 b79296x6
noncomputable def b79104x8 : Block 3 8 79104 := join b79104x7 b79232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80384x6 : Block 3 6 80384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80448x6 : Block 3 6 80448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80384x7 : Block 3 7 80384 := join b80384x6 b80448x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80512x6 : Block 3 6 80512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80576x6 : Block 3 6 80576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b80512x7 : Block 3 7 80512 := join b80512x6 b80576x6
noncomputable def b80384x8 : Block 3 8 80384 := join b80384x7 b80512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81664x6 : Block 3 6 81664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81728x6 : Block 3 6 81728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81664x7 : Block 3 7 81664 := join b81664x6 b81728x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81792x6 : Block 3 6 81792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81856x6 : Block 3 6 81856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b81792x7 : Block 3 7 81792 := join b81792x6 b81856x6
noncomputable def b81664x8 : Block 3 8 81664 := join b81664x7 b81792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82944x6 : Block 3 6 82944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83008x6 : Block 3 6 83008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b82944x7 : Block 3 7 82944 := join b82944x6 b83008x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83072x6 : Block 3 6 83072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83136x6 : Block 3 6 83136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b83072x7 : Block 3 7 83072 := join b83072x6 b83136x6
noncomputable def b82944x8 : Block 3 8 82944 := join b82944x7 b83072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84224x6 : Block 3 6 84224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84288x6 : Block 3 6 84288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84224x7 : Block 3 7 84224 := join b84224x6 b84288x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84352x6 : Block 3 6 84352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84416x6 : Block 3 6 84416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b84352x7 : Block 3 7 84352 := join b84352x6 b84416x6
noncomputable def b84224x8 : Block 3 8 84224 := join b84224x7 b84352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85504x6 : Block 3 6 85504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85568x6 : Block 3 6 85568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b85504x7 : Block 3 7 85504 := join b85504x6 b85568x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85632x6 : Block 3 6 85632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85696x6 : Block 3 6 85696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b85632x7 : Block 3 7 85632 := join b85632x6 b85696x6
noncomputable def b85504x8 : Block 3 8 85504 := join b85504x7 b85632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86784x6 : Block 3 6 86784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86848x6 : Block 3 6 86848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86784x7 : Block 3 7 86784 := join b86784x6 b86848x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86912x6 : Block 3 6 86912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86976x6 : Block 3 6 86976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b86912x7 : Block 3 7 86912 := join b86912x6 b86976x6
noncomputable def b86784x8 : Block 3 8 86784 := join b86784x7 b86912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88064x6 : Block 3 6 88064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88128x6 : Block 3 6 88128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88064x7 : Block 3 7 88064 := join b88064x6 b88128x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88192x6 : Block 3 6 88192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88256x6 : Block 3 6 88256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b88192x7 : Block 3 7 88192 := join b88192x6 b88256x6
noncomputable def b88064x8 : Block 3 8 88064 := join b88064x7 b88192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89344x6 : Block 3 6 89344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89408x6 : Block 3 6 89408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89344x7 : Block 3 7 89344 := join b89344x6 b89408x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89472x6 : Block 3 6 89472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89536x6 : Block 3 6 89536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b89472x7 : Block 3 7 89472 := join b89472x6 b89536x6
noncomputable def b89344x8 : Block 3 8 89344 := join b89344x7 b89472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90624x6 : Block 3 6 90624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90688x6 : Block 3 6 90688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b90624x7 : Block 3 7 90624 := join b90624x6 b90688x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90752x6 : Block 3 6 90752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90816x6 : Block 3 6 90816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b90752x7 : Block 3 7 90752 := join b90752x6 b90816x6
noncomputable def b90624x8 : Block 3 8 90624 := join b90624x7 b90752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91904x6 : Block 3 6 91904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91968x6 : Block 3 6 91968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b91904x7 : Block 3 7 91904 := join b91904x6 b91968x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92032x6 : Block 3 6 92032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92096x6 : Block 3 6 92096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b92032x7 : Block 3 7 92032 := join b92032x6 b92096x6
noncomputable def b91904x8 : Block 3 8 91904 := join b91904x7 b92032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93184x6 : Block 3 6 93184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93248x6 : Block 3 6 93248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93184x7 : Block 3 7 93184 := join b93184x6 b93248x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93312x6 : Block 3 6 93312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93376x6 : Block 3 6 93376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b93312x7 : Block 3 7 93312 := join b93312x6 b93376x6
noncomputable def b93184x8 : Block 3 8 93184 := join b93184x7 b93312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94464x6 : Block 3 6 94464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94528x6 : Block 3 6 94528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94464x7 : Block 3 7 94464 := join b94464x6 b94528x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94592x6 : Block 3 6 94592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94656x6 : Block 3 6 94656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b94592x7 : Block 3 7 94592 := join b94592x6 b94656x6
noncomputable def b94464x8 : Block 3 8 94464 := join b94464x7 b94592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95744x6 : Block 3 6 95744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95808x6 : Block 3 6 95808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b95744x7 : Block 3 7 95744 := join b95744x6 b95808x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95872x6 : Block 3 6 95872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95936x6 : Block 3 6 95936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b95872x7 : Block 3 7 95872 := join b95872x6 b95936x6
noncomputable def b95744x8 : Block 3 8 95744 := join b95744x7 b95872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97024x6 : Block 3 6 97024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97088x6 : Block 3 6 97088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97024x7 : Block 3 7 97024 := join b97024x6 b97088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97152x6 : Block 3 6 97152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97216x6 : Block 3 6 97216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b97152x7 : Block 3 7 97152 := join b97152x6 b97216x6
noncomputable def b97024x8 : Block 3 8 97024 := join b97024x7 b97152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98304x6 : Block 3 6 98304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98368x6 : Block 3 6 98368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98304x7 : Block 3 7 98304 := join b98304x6 b98368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98432x6 : Block 3 6 98432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98496x6 : Block 3 6 98496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b98432x7 : Block 3 7 98432 := join b98432x6 b98496x6
noncomputable def b98304x8 : Block 3 8 98304 := join b98304x7 b98432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99584x6 : Block 3 6 99584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99648x6 : Block 3 6 99648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99584x7 : Block 3 7 99584 := join b99584x6 b99648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99712x6 : Block 3 6 99712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99776x6 : Block 3 6 99776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b99712x7 : Block 3 7 99712 := join b99712x6 b99776x6
noncomputable def b99584x8 : Block 3 8 99584 := join b99584x7 b99712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100864x6 : Block 3 6 100864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100928x6 : Block 3 6 100928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100864x7 : Block 3 7 100864 := join b100864x6 b100928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100992x6 : Block 3 6 100992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101056x6 : Block 3 6 101056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b100992x7 : Block 3 7 100992 := join b100992x6 b101056x6
noncomputable def b100864x8 : Block 3 8 100864 := join b100864x7 b100992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102144x6 : Block 3 6 102144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102208x6 : Block 3 6 102208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102144x7 : Block 3 7 102144 := join b102144x6 b102208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102272x6 : Block 3 6 102272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102336x6 : Block 3 6 102336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b102272x7 : Block 3 7 102272 := join b102272x6 b102336x6
noncomputable def b102144x8 : Block 3 8 102144 := join b102144x7 b102272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103424x6 : Block 3 6 103424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103488x6 : Block 3 6 103488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103424x7 : Block 3 7 103424 := join b103424x6 b103488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103552x6 : Block 3 6 103552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103616x6 : Block 3 6 103616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b103552x7 : Block 3 7 103552 := join b103552x6 b103616x6
noncomputable def b103424x8 : Block 3 8 103424 := join b103424x7 b103552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104704x6 : Block 3 6 104704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104768x6 : Block 3 6 104768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104704x7 : Block 3 7 104704 := join b104704x6 b104768x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104832x6 : Block 3 6 104832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104896x6 : Block 3 6 104896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b104832x7 : Block 3 7 104832 := join b104832x6 b104896x6
noncomputable def b104704x8 : Block 3 8 104704 := join b104704x7 b104832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105984x6 : Block 3 6 105984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106048x6 : Block 3 6 106048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b105984x7 : Block 3 7 105984 := join b105984x6 b106048x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106112x6 : Block 3 6 106112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106176x6 : Block 3 6 106176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b106112x7 : Block 3 7 106112 := join b106112x6 b106176x6
noncomputable def b105984x8 : Block 3 8 105984 := join b105984x7 b106112x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107264x6 : Block 3 6 107264 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107328x6 : Block 3 6 107328 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107264x7 : Block 3 7 107264 := join b107264x6 b107328x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107392x6 : Block 3 6 107392 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107456x6 : Block 3 6 107456 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b107392x7 : Block 3 7 107392 := join b107392x6 b107456x6
noncomputable def b107264x8 : Block 3 8 107264 := join b107264x7 b107392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108544x6 : Block 3 6 108544 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108608x6 : Block 3 6 108608 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108544x7 : Block 3 7 108544 := join b108544x6 b108608x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108672x6 : Block 3 6 108672 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108736x6 : Block 3 6 108736 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b108672x7 : Block 3 7 108672 := join b108672x6 b108736x6
noncomputable def b108544x8 : Block 3 8 108544 := join b108544x7 b108672x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109824x6 : Block 3 6 109824 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109888x6 : Block 3 6 109888 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109824x7 : Block 3 7 109824 := join b109824x6 b109888x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109952x6 : Block 3 6 109952 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110016x6 : Block 3 6 110016 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b109952x7 : Block 3 7 109952 := join b109952x6 b110016x6
noncomputable def b109824x8 : Block 3 8 109824 := join b109824x7 b109952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111104x6 : Block 3 6 111104 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111168x6 : Block 3 6 111168 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111104x7 : Block 3 7 111104 := join b111104x6 b111168x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111232x6 : Block 3 6 111232 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111296x6 : Block 3 6 111296 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b111232x7 : Block 3 7 111232 := join b111232x6 b111296x6
noncomputable def b111104x8 : Block 3 8 111104 := join b111104x7 b111232x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112384x6 : Block 3 6 112384 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112448x6 : Block 3 6 112448 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112384x7 : Block 3 7 112384 := join b112384x6 b112448x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112512x6 : Block 3 6 112512 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112576x6 : Block 3 6 112576 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b112512x7 : Block 3 7 112512 := join b112512x6 b112576x6
noncomputable def b112384x8 : Block 3 8 112384 := join b112384x7 b112512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113664x6 : Block 3 6 113664 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113728x6 : Block 3 6 113728 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113664x7 : Block 3 7 113664 := join b113664x6 b113728x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113792x6 : Block 3 6 113792 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113856x6 : Block 3 6 113856 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b113792x7 : Block 3 7 113792 := join b113792x6 b113856x6
noncomputable def b113664x8 : Block 3 8 113664 := join b113664x7 b113792x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114944x6 : Block 3 6 114944 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115008x6 : Block 3 6 115008 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b114944x7 : Block 3 7 114944 := join b114944x6 b115008x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115072x6 : Block 3 6 115072 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115136x6 : Block 3 6 115136 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b115072x7 : Block 3 7 115072 := join b115072x6 b115136x6
noncomputable def b114944x8 : Block 3 8 114944 := join b114944x7 b115072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116224x6 : Block 3 6 116224 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116288x6 : Block 3 6 116288 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116224x7 : Block 3 7 116224 := join b116224x6 b116288x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116352x6 : Block 3 6 116352 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116416x6 : Block 3 6 116416 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b116352x7 : Block 3 7 116352 := join b116352x6 b116416x6
noncomputable def b116224x8 : Block 3 8 116224 := join b116224x7 b116352x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117504x6 : Block 3 6 117504 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117568x6 : Block 3 6 117568 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b117504x7 : Block 3 7 117504 := join b117504x6 b117568x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117632x6 : Block 3 6 117632 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117696x6 : Block 3 6 117696 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b117632x7 : Block 3 7 117632 := join b117632x6 b117696x6
noncomputable def b117504x8 : Block 3 8 117504 := join b117504x7 b117632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118784x6 : Block 3 6 118784 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118848x6 : Block 3 6 118848 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118784x7 : Block 3 7 118784 := join b118784x6 b118848x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118912x6 : Block 3 6 118912 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118976x6 : Block 3 6 118976 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b118912x7 : Block 3 7 118912 := join b118912x6 b118976x6
noncomputable def b118784x8 : Block 3 8 118784 := join b118784x7 b118912x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120064x6 : Block 3 6 120064 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120128x6 : Block 3 6 120128 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120064x7 : Block 3 7 120064 := join b120064x6 b120128x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120192x6 : Block 3 6 120192 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120256x6 : Block 3 6 120256 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b120192x7 : Block 3 7 120192 := join b120192x6 b120256x6
noncomputable def b120064x8 : Block 3 8 120064 := join b120064x7 b120192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121344x6 : Block 3 6 121344 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121408x6 : Block 3 6 121408 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121344x7 : Block 3 7 121344 := join b121344x6 b121408x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121472x6 : Block 3 6 121472 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121536x6 : Block 3 6 121536 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b121472x7 : Block 3 7 121472 := join b121472x6 b121536x6
noncomputable def b121344x8 : Block 3 8 121344 := join b121344x7 b121472x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122624x6 : Block 3 6 122624 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122688x6 : Block 3 6 122688 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b122624x7 : Block 3 7 122624 := join b122624x6 b122688x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122752x6 : Block 3 6 122752 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122816x6 : Block 3 6 122816 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b122752x7 : Block 3 7 122752 := join b122752x6 b122816x6
noncomputable def b122624x8 : Block 3 8 122624 := join b122624x7 b122752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123904x6 : Block 3 6 123904 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123968x6 : Block 3 6 123968 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b123904x7 : Block 3 7 123904 := join b123904x6 b123968x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124032x6 : Block 3 6 124032 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124096x6 : Block 3 6 124096 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b124032x7 : Block 3 7 124032 := join b124032x6 b124096x6
noncomputable def b123904x8 : Block 3 8 123904 := join b123904x7 b124032x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125184x6 : Block 3 6 125184 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125248x6 : Block 3 6 125248 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125184x7 : Block 3 7 125184 := join b125184x6 b125248x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125312x6 : Block 3 6 125312 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125376x6 : Block 3 6 125376 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b125312x7 : Block 3 7 125312 := join b125312x6 b125376x6
noncomputable def b125184x8 : Block 3 8 125184 := join b125184x7 b125312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126464x6 : Block 3 6 126464 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126528x6 : Block 3 6 126528 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126464x7 : Block 3 7 126464 := join b126464x6 b126528x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126592x6 : Block 3 6 126592 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126656x6 : Block 3 6 126656 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b126592x7 : Block 3 7 126592 := join b126592x6 b126656x6
noncomputable def b126464x8 : Block 3 8 126464 := join b126464x7 b126592x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127744x6 : Block 3 6 127744 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127808x6 : Block 3 6 127808 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b127744x7 : Block 3 7 127744 := join b127744x6 b127808x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127872x6 : Block 3 6 127872 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127936x6 : Block 3 6 127936 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b127872x7 : Block 3 7 127872 := join b127872x6 b127936x6
noncomputable def b127744x8 : Block 3 8 127744 := join b127744x7 b127872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129024x6 : Block 3 6 129024 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129088x6 : Block 3 6 129088 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129024x7 : Block 3 7 129024 := join b129024x6 b129088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129152x6 : Block 3 6 129152 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129216x6 : Block 3 6 129216 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b129152x7 : Block 3 7 129152 := join b129152x6 b129216x6
noncomputable def b129024x8 : Block 3 8 129024 := join b129024x7 b129152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130304x6 : Block 3 6 130304 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130368x6 : Block 3 6 130368 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130304x7 : Block 3 7 130304 := join b130304x6 b130368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130432x6 : Block 3 6 130432 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130496x6 : Block 3 6 130496 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b130432x7 : Block 3 7 130432 := join b130432x6 b130496x6
noncomputable def b130304x8 : Block 3 8 130304 := join b130304x7 b130432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131584x6 : Block 3 6 131584 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131648x6 : Block 3 6 131648 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131584x7 : Block 3 7 131584 := join b131584x6 b131648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131712x6 : Block 3 6 131712 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131776x6 : Block 3 6 131776 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b131712x7 : Block 3 7 131712 := join b131712x6 b131776x6
noncomputable def b131584x8 : Block 3 8 131584 := join b131584x7 b131712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132864x6 : Block 3 6 132864 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132928x6 : Block 3 6 132928 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132864x7 : Block 3 7 132864 := join b132864x6 b132928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132992x6 : Block 3 6 132992 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133056x6 : Block 3 6 133056 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b132992x7 : Block 3 7 132992 := join b132992x6 b133056x6
noncomputable def b132864x8 : Block 3 8 132864 := join b132864x7 b132992x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134144x6 : Block 3 6 134144 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134208x6 : Block 3 6 134208 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134144x7 : Block 3 7 134144 := join b134144x6 b134208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134272x6 : Block 3 6 134272 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134336x6 : Block 3 6 134336 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b134272x7 : Block 3 7 134272 := join b134272x6 b134336x6
noncomputable def b134144x8 : Block 3 8 134144 := join b134144x7 b134272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135424x6 : Block 3 6 135424 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135488x6 : Block 3 6 135488 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135424x7 : Block 3 7 135424 := join b135424x6 b135488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135552x6 : Block 3 6 135552 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135616x6 : Block 3 6 135616 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b135552x7 : Block 3 7 135552 := join b135552x6 b135616x6
noncomputable def b135424x8 : Block 3 8 135424 := join b135424x7 b135552x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136704x6 : Block 3 6 136704 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136768x6 : Block 3 6 136768 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136704x7 : Block 3 7 136704 := join b136704x6 b136768x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136832x6 : Block 3 6 136832 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136896x6 : Block 3 6 136896 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b136832x7 : Block 3 7 136832 := join b136832x6 b136896x6
noncomputable def b136704x8 : Block 3 8 136704 := join b136704x7 b136832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137984x6 : Block 3 6 137984 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138048x6 : Block 3 6 138048 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b137984x7 : Block 3 7 137984 := join b137984x6 b138048x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138112x6 : Block 3 6 138112 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138176x6 : Block 3 6 138176 := by
  refine PrimeBands.dense3 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b138112x7 : Block 3 7 138112 := join b138112x6 b138176x6
noncomputable def b137984x8 : Block 3 8 137984 := join b137984x7 b138112x7

end AP3361.Q3Hist
