import Conjectures.Goldbach.Anon16Fermat5p23.Part2Norm

/- Integral power basis for the unramified branch.
   PARI supplies candidates. Each norm and residue test is verified below. -/
namespace Fermat523.D23.Certificate.CRows

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_3 : Checked 0 3 := by
  refine ⟨2, [(3,[-1,0,1]),
    (177147,[1,-1,2,0,1,-2,1,1,-1,2,-3,1,-1,-1,-1,-1,1,-1,1,-1,1,1]),
    (177147,[-5,-2,1,1,2,3,1,-3,-3,-1,1,1,2,2,0,-3,-2,0,1,1,2,1,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_5 : Checked 0 5 := by
  refine ⟨3, [(5,[1,0,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_7 : Checked 0 7 := by
  refine ⟨4, [(7,[-1,0,0,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_11 : Checked 0 11 := by
  refine ⟨7, [(11,[1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_13 : Checked 0 13 := by
  refine ⟨7, [(13,[1,0,-1,0,1]),
    (1792160394037,[-3,-4,1,-6,2,-2,-1,2,0,3,1,4,-1,3,1,-1,2,-3,0,-2,-1,-2,-1]),
    (1792160394037,[5,1,-6,6,0,-4,5,-2,-1,2,-2,0,0,-2,0,1,-4,3,0,-4,4,-1,-2])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_17 : Checked 0 17 := by
  refine ⟨9, [(17,[-1,0,0,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_19 : Checked 0 19 := by
  refine ⟨15, [(19,[-1,0,-1,-1,-1,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_29 : Checked 0 29 := by
  refine ⟨18, [(29,[-1,-2,1,2,-1,-2,1,1,-1,-1,1,1,-1,-1,1,0,-1,0,1,0,-1,0,1]),
    (12200509765705829,[-1,1,-4,0,-1,-1,2,1,0,0,-3,3,1,4,-2,-2,-3,-1,1,-1,3,0,3]),
    (12200509765705829,[3,7,-3,7,2,-4,4,-2,0,6,-3,0,-1,-3,0,-1,0,0,2,0,-1,2,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_31 : Checked 0 31 := by
  refine ⟨4, [(31,[-1,0,0,0,0,1]),
    (25408476896404831,[-5,-1,-4,-1,3,-5,1,-5,1,-3,-1,0,-1,0,-3,-2,-2,1,-1,-2,-1,-2,1]),
    (25408476896404831,[-5,1,1,0,4,0,1,4,-3,-1,2,-4,-1,1,0,2,0,-1,2,-1,-3,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_37 : Checked 0 37 := by
  refine ⟨13, [(37,[5,4,3,5,4,3,4,4,3,3,4,3,3,3,3,2,3,3,2,2,3,2,2])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_41 : Checked 0 41 := by
  refine ⟨5, [(41,[-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,-1]),
    (550329031716248441,[5,-1,-2,3,8,4,-1,-1,0,1,-2,-3,-1,0,-2,-6,-1,0,2,-3,-3,-1,4]),
    (550329031716248441,[13,7,7,10,4,10,4,11,4,7,5,3,8,1,8,2,5,4,3,6,1,8])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_43 : Checked 0 43 := by
  refine ⟨27, [(43,[-1,1,-1,1,-1,1,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_53 : Checked 0 53 := by
  refine ⟨50, [(53,[93,-70,-79,77,63,-80,-50,83,35,-82,-23,81,10,-77,0,73,-10,-67,18,61,-25,-54,31])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_59 : Checked 0 59 := by
  refine ⟨24, [(59,[7,7,8,6,7,7,6,6,6,6,5,6,5,5,5,5,5,4,5,4,4,4,4])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_61 : Checked 0 61 := by
  refine ⟨17, [(61,[-1,-1,-1,1,2,-1,-2,1,1,0,-1,-1,1,1,-1,-1,0,1,1,-1,-1,1,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_67 : Checked 0 67 := by
  refine ⟨7, [(67,[-33,-2,31,-2,-29,5,27,-9,-24,11,21,-14,-18,15,15,-16,-12,17,9,-17,-6,17,4])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_71 : Checked 0 71 := by
  refine ⟨9, [(71,[1,-2,3,-1,3,-1,0,0,-1,2,-1,2,-1,1,0,0,1,-1,1,-1,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_73 : Checked 0 73 := by
  refine ⟨4, [(73,[1,0,0,1,0,0,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_79 : Checked 0 79 := by
  refine ⟨11, [(79,[-21,13,17,-15,-14,16,12,-16,-8,17,6,-16,-3,16,1,-15,1,14,-3,-13,4,11,-6])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_83 : Checked 0 83 := by
  refine ⟨22, [(83,[-1,-1,-2,-1,-1,-1,-2,-1,-1,-2,-1,0,-2,-1,0,-2,-1,0,-1,-1,0,-1,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_89 : Checked 0 89 := by
  refine ⟨2, [(89,[-1,1,-1,-1,1,-1,1,1,-1,1,0,0,1,0,0,0,0,0,0,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_97 : Checked 0 97 := by
  refine ⟨48, [(97,[1,2,0,2,1,0,2,1,0,1,1,0,2,0,0,2,0,1,1,0,1,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_101 : Checked 0 101 := by
  refine ⟨46, [(101,[-1,0,1,-1,1,-1,0,1,-1,1,0,0,1,-1,1,0,-1,1,-1,0,0,-1,1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_103 : Checked 0 103 := by
  refine ⟨36, [(103,[-1,-1,-1,-1,-1,-1,-1,-1,0,0,0,0,0,-1,-1,-1,-1,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_107 : Checked 0 107 := by
  refine ⟨73, [(107,[-3,-2,-2,-3,-1,-2,-3,-1,-2,-2,-1,-2,-2,-1,-2,-2,-1,-2,-1,-1,-2,-1,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_109 : Checked 0 109 := by
  refine ⟨86, [(109,[1,0,-1,0,1,0,-1,0,1,-1,-1,1,1,-1,-1,1,0,-1,0,1,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_113 : Checked 0 113 := by
  refine ⟨14, [(113,[1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_127 : Checked 0 127 := by
  refine ⟨16, [(127,[1,0,0,0,0,0,0,-1])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_131 : Checked 0 131 := by
  refine ⟨72, [(131,[-583,335,505,-382,-425,416,345,-437,-267,447,192,-446,-122,436,57,-418,2,393,-54,-363,99,329,-137])], ?_⟩
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem row_137 : Checked 0 137 := by
  refine ⟨8, [(137,[-1,-2,-1,-1,-2,-2,-3,-1,-1,0,-2,-1,-2,-1,-2,-1,-1,0,-1,-1,-2,-1,-1]),
    (18769,[3,2,0,-1,0,0,-1,0,2,3,0,-2,-2,1,2,1,-1,0,1,1,-1,-1]),
    (18769,[-1,2,4,2,-2,1,3,1,-1,3,3,0,-1,2,2,0,0,3,2,-1,0,2,1]),
    (18769,[-1,1,1,0,-1,0,1,0,0,0,0,0,-1,0,0,-1,0,0,0,0,0,1]),
    (18769,[-1,-2,1,1,-2,-1,1,1,-1,-1,2,1,-2,0,2,0,-1,0,1,0,-1,0,1]),
    (18769,[67,-131,-45,130,26,-126,-8,119,-9,-111,23,102,-35,-91,45,80,-53,-68,59,56,-63,-45,65]),
    (18769,[1,1,2,0,0,0,-1,-1,-1,1,0,0,0,1,0,-1,1,0,0,-1,0,0,-1]),
    (18769,[-1,4,1,-3,-2,0,2,0,-2,0,3,1,-2,-2,1,2,0,-3,-1,2,2,0,-2]),
    (18769,[2689,3395,-2980,-2800,3178,2217,-3284,-1651,3312,1117,-3265,-618,3157,165,-2993,242,2787,-596,-2544,899,2277,-1147,-1991]),
    (18769,[1,1,-3,-2,1,1,-4,-1,1,0,-3,-1,2,-1,-2,-1,2,-1,-2,0,1,-1,-2]),
    (18769,[-1,-1,1,0,-1,1,1,0,-1,1,1,-1,0,0,0,0,0,0,0,-1,0,0,1]),
    (18769,[63,-31,-55,36,47,-41,-39,43,31,-45,-23,45,16,-45,-9,43,3,-41,3,38,-8,-35,12])], ?_⟩
  decide +kernel

def primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

theorem all_checked : ∀ p ∈ primes, Checked 0 p := by
  intro p hp
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_3
  · exact row_5
  · exact row_7
  · exact row_11
  · exact row_13
  · exact row_17
  · exact row_19
  · exact row_29
  · exact row_31
  · exact row_37
  · exact row_41
  · exact row_43
  · exact row_53
  · exact row_59
  · exact row_61
  · exact row_67
  · exact row_71
  · exact row_73
  · exact row_79
  · exact row_83
  · exact row_89
  · exact row_97
  · exact row_101
  · exact row_103
  · exact row_107
  · exact row_109
  · exact row_113
  · exact row_127
  · exact row_131
  · exact row_137

end Fermat523.D23.Certificate.CRows
