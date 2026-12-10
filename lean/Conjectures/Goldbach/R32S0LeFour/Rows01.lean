import Conjectures.Goldbach.R32S0LeFour.Batch06
import Conjectures.Goldbach.R32S0LeFour.Expansion
import Conjectures.Goldbach.R32S0LeFour.Check0Part10
import Conjectures.Goldbach.R32S0LeFour.Check1Part17
import Conjectures.Goldbach.R32S0LeFour.Check2Part03
import Conjectures.Goldbach.R32S0LeFour.Check3Part15

/- Certificate data and proofs adapted from elliotglazer/ternary-goldbach
   at 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott.
   Changed the table representation, source layout and command limits. -/

open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid

namespace ProfileG0R0N4
theorem scalar0 : (profilePriceExpr 1 true).real (fun i => val (v0 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked0 178 (by decide +kernel) _ ProfileTape1touching.formula cap0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row0 : profilePrice (val (v0 0)) (val (v0 1)) (val (v0 2)) (val (v0 3)) 100000000 1 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.315 := by
  have h := scalar0
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v0,args0,val,scale]
theorem scalar1 : (profilePriceExpr 1 false).real (fun i => val (v1 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked1 184 (by decide +kernel) _ ProfileTape1positive.formula cap1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row1 : profilePrice (val (v1 0)) (val (v1 1)) (val (v1 2)) (val (v1 3)) 100000000 1 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.315 := by
  have h := scalar1
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v1,args1,val,scale]
theorem scalar2 : (profilePriceExpr 1 false).real (fun i => val (v2 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked2 184 (by decide +kernel) _ ProfileTape1positive.formula cap2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row2 : profilePrice (val (v2 0)) (val (v2 1)) (val (v2 2)) (val (v2 3)) 100000000 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.315 := by
  have h := scalar2
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v2,args2,val,scale]
theorem scalar3 : (profilePriceExpr 1 false).real (fun i => val (v3 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked3 184 (by decide +kernel) _ ProfileTape1positive.formula cap3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row3 : profilePrice (val (v3 0)) (val (v3 1)) (val (v3 2)) (val (v3 3)) 100000000 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.315 := by
  have h := scalar3
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v3,args3,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one0 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 0 1 := by
  apply Between.one
  have shape : pieces0[0]! = (⟨0,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one1 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 1 2 := by
  apply Between.one
  have shape : pieces0[1]! = (⟨5072425032,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one2 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 2 3 := by
  apply Between.one
  have shape : pieces0[2]! = (⟨16135465114,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one3 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 3 4 := by
  apply Between.one
  have shape : pieces0[3]! = (⟨40264132377,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 0 4 := (Between.join (Between.join one0 one1) (Between.join one2 one3))
end ProfileG0R0N4

namespace ProfileG0R4N12
theorem scalar4 : (profilePriceExpr 1 false).real (fun i => val (v4 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked4 184 (by decide +kernel) _ ProfileTape1positive.formula cap4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row4 : profilePrice (val (v4 0)) (val (v4 1)) (val (v4 2)) (val (v4 3)) 100000000 1 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.315 := by
  have h := scalar4
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v4,args4,val,scale]
theorem scalar5 : (profilePriceExpr 1 false).real (fun i => val (v5 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked5 184 (by decide +kernel) _ ProfileTape1positive.formula cap5
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row5 : profilePrice (val (v5 0)) (val (v5 1)) (val (v5 2)) (val (v5 3)) 100000000 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.315 := by
  have h := scalar5
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v5,args5,val,scale]
theorem scalar6 : (profilePriceExpr 1 false).real (fun i => val (v6 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked6 184 (by decide +kernel) _ ProfileTape1positive.formula cap6
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row6 : profilePrice (val (v6 0)) (val (v6 1)) (val (v6 2)) (val (v6 3)) 100000000 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.315 := by
  have h := scalar6
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v6,args6,val,scale]
theorem scalar7 : (profilePriceExpr 1 false).real (fun i => val (v7 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked7 184 (by decide +kernel) _ ProfileTape1positive.formula cap7
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row7 : profilePrice (val (v7 0)) (val (v7 1)) (val (v7 2)) (val (v7 3)) 100000000 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.315 := by
  have h := scalar7
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v7,args7,val,scale]
theorem scalar8 : (profilePriceExpr 1 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 184 (by decide +kernel) _ ProfileTape1positive.formula cap8
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 100000000 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem scalar9 : (profilePriceExpr 1 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 184 (by decide +kernel) _ ProfileTape1positive.formula cap9
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 100000000 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem scalar10 : (profilePriceExpr 1 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 184 (by decide +kernel) _ ProfileTape1positive.formula cap10
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 100000000 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
theorem scalar11 : (profilePriceExpr 1 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 184 (by decide +kernel) _ ProfileTape1positive.formula cap11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 100000000 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
theorem scalar12 : (profilePriceExpr 1 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 184 (by decide +kernel) _ ProfileTape1positive.formula cap12
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 100000000 1 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v12,args12,val,scale]
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 100000000 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
theorem scalar14 : (profilePriceExpr 1 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 184 (by decide +kernel) _ ProfileTape1positive.formula cap14
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row14 : profilePrice (val (v14 0)) (val (v14 1)) (val (v14 2)) (val (v14 3)) 100000000 1 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.315 := by
  have h := scalar14
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v14,args14,val,scale]
theorem scalar15 : (profilePriceExpr 1 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 184 (by decide +kernel) _ ProfileTape1positive.formula cap15
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row15 : profilePrice (val (v15 0)) (val (v15 1)) (val (v15 2)) (val (v15 3)) 100000000 1 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.315 := by
  have h := scalar15
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v15,args15,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one4 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 4 5 := by
  apply Between.one
  have shape : pieces0[4]! = (⟨92889141385,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one5 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 5 6 := by
  apply Between.one
  have shape : pieces0[5]! = (⟨139229082483,207665127256,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one6 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 6 7 := by
  apply Between.one
  have shape : pieces0[6]! = (⟨207665127256,229366156257,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one7 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 7 8 := by
  apply Between.one
  have shape : pieces0[7]! = (⟨229366156257,253288993382,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one8 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 8 9 := by
  apply Between.one
  have shape : pieces0[8]! = (⟨253288993382,279661113157,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one9 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 9 10 := by
  apply Between.one
  have shape : pieces0[9]! = (⟨279661113157,308733279550,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one10 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 10 11 := by
  apply Between.one
  have shape : pieces0[10]! = (⟨308733279550,340781930394,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one11 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 11 12 := by
  apply Between.one
  have shape : pieces0[11]! = (⟨340781930394,376111805957,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one12 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 12 13 := by
  apply Between.one
  have shape : pieces0[12]! = (⟨376111805957,415058846608,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one13 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 13 14 := by
  apply Between.one
  have shape : pieces0[13]! = (⟨415058846608,457993387174,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one14 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 14 15 := by
  apply Between.one
  have shape : pieces0[14]! = (⟨457993387174,505323678325,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one15 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 15 16 := by
  apply Between.one
  have shape : pieces0[15]! = (⟨505323678325,557499768508,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 4 16 := (Between.join (Between.join (Between.join one4 (Between.join one5 one6)) (Between.join one7 (Between.join one8 one9))) (Between.join (Between.join one10 (Between.join one11 one12)) (Between.join one13 (Between.join one14 one15))))
end ProfileG0R4N12

namespace ProfileG0R16N12
theorem scalar16 : (profilePriceExpr 1 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 184 (by decide +kernel) _ ProfileTape1positive.formula cap16
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row16 : profilePrice (val (v16 0)) (val (v16 1)) (val (v16 2)) (val (v16 3)) 100000000 1 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 0.315 := by
  have h := scalar16
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v16,args16,val,scale]
theorem scalar17 : (profilePriceExpr 1 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 184 (by decide +kernel) _ ProfileTape1positive.formula cap17
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row17 : profilePrice (val (v17 0)) (val (v17 1)) (val (v17 2)) (val (v17 3)) 100000000 1 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 0.315 := by
  have h := scalar17
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v17,args17,val,scale]
theorem scalar18 : (profilePriceExpr 1 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 184 (by decide +kernel) _ ProfileTape1positive.formula cap18
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row18 : profilePrice (val (v18 0)) (val (v18 1)) (val (v18 2)) (val (v18 3)) 100000000 1 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 0.315 := by
  have h := scalar18
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v18,args18,val,scale]
theorem scalar19 : (profilePriceExpr 1 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 184 (by decide +kernel) _ ProfileTape1positive.formula cap19
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row19 : profilePrice (val (v19 0)) (val (v19 1)) (val (v19 2)) (val (v19 3)) 100000000 1 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 0.315 := by
  have h := scalar19
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v19,args19,val,scale]
theorem scalar20 : (profilePriceExpr 1 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 184 (by decide +kernel) _ ProfileTape1positive.formula cap20
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row20 : profilePrice (val (v20 0)) (val (v20 1)) (val (v20 2)) (val (v20 3)) 100000000 1 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.315 := by
  have h := scalar20
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v20,args20,val,scale]
theorem scalar21 : (profilePriceExpr 1 false).real (fun i => val (v21 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked21 184 (by decide +kernel) _ ProfileTape1positive.formula cap21
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row21 : profilePrice (val (v21 0)) (val (v21 1)) (val (v21 2)) (val (v21 3)) 100000000 1 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 0.315 := by
  have h := scalar21
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v21,args21,val,scale]
theorem scalar22 : (profilePriceExpr 1 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 184 (by decide +kernel) _ ProfileTape1positive.formula cap22
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row22 : profilePrice (val (v22 0)) (val (v22 1)) (val (v22 2)) (val (v22 3)) 100000000 1 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.315 := by
  have h := scalar22
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v22,args22,val,scale]
theorem scalar23 : (profilePriceExpr 1 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 184 (by decide +kernel) _ ProfileTape1positive.formula cap23
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row23 : profilePrice (val (v23 0)) (val (v23 1)) (val (v23 2)) (val (v23 3)) 100000000 1 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 0.315 := by
  have h := scalar23
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v23,args23,val,scale]
theorem scalar24 : (profilePriceExpr 1 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 184 (by decide +kernel) _ ProfileTape1positive.formula cap24
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row24 : profilePrice (val (v24 0)) (val (v24 1)) (val (v24 2)) (val (v24 3)) 100000000 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.315 := by
  have h := scalar24
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v24,args24,val,scale]
theorem scalar25 : (profilePriceExpr 1 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 184 (by decide +kernel) _ ProfileTape1positive.formula cap25
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row25 : profilePrice (val (v25 0)) (val (v25 1)) (val (v25 2)) (val (v25 3)) 100000000 1 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 0.315 := by
  have h := scalar25
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v25,args25,val,scale]
theorem scalar26 : (profilePriceExpr 1 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 184 (by decide +kernel) _ ProfileTape1positive.formula cap26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row26 : profilePrice (val (v26 0)) (val (v26 1)) (val (v26 2)) (val (v26 3)) 100000000 1 (val (v26 5)) (val (v26 6)) (val (v26 7)) (val (v26 8)) ≤ 0.315 := by
  have h := scalar26
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v26,args26,val,scale]
theorem scalar27 : (profilePriceExpr 1 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 184 (by decide +kernel) _ ProfileTape1positive.formula cap27
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row27 : profilePrice (val (v27 0)) (val (v27 1)) (val (v27 2)) (val (v27 3)) 100000000 1 (val (v27 5)) (val (v27 6)) (val (v27 7)) (val (v27 8)) ≤ 0.315 := by
  have h := scalar27
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v27,args27,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one16 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 16 17 := by
  apply Between.one
  have shape : pieces0[16]! = (⟨557499768508,615017783305,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one17 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 17 18 := by
  apply Between.one
  have shape : pieces0[17]! = (⟨615017783305,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one18 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 18 19 := by
  apply Between.one
  have shape : pieces0[18]! = (⟨678424642934,825378286095,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one19 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 19 20 := by
  apply Between.one
  have shape : pieces0[19]! = (⟨825378286095,1003963323632,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one20 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 20 21 := by
  apply Between.one
  have shape : pieces0[20]! = (⟨1003963323632,1220988331965,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one21 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 21 22 := by
  apply Between.one
  have shape : pieces0[21]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one22 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 22 23 := by
  apply Between.one
  have shape : pieces0[22]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one23 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 23 24 := by
  apply Between.one
  have shape : pieces0[23]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one24 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 24 25 := by
  apply Between.one
  have shape : pieces0[24]! = (⟨2194732482556,2668067494945,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one25 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 25 26 := by
  apply Between.one
  have shape : pieces0[25]! = (⟨2668067494945,3243286653424,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one26 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 26 27 := by
  apply Between.one
  have shape : pieces0[26]! = (⟨3243286653424,3942320258841,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one27 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 27 28 := by
  apply Between.one
  have shape : pieces0[27]! = (⟨3942320258841,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 16 28 := (Between.join (Between.join (Between.join one16 (Between.join one17 one18)) (Between.join one19 (Between.join one20 one21))) (Between.join (Between.join one22 (Between.join one23 one24)) (Between.join one25 (Between.join one26 one27))))
end ProfileG0R16N12

namespace ProfileG0R28N12
theorem scalar28 : (profilePriceExpr 1 false).real (fun i => val (v28 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked28 184 (by decide +kernel) _ ProfileTape1positive.formula cap28
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row28 : profilePrice (val (v28 0)) (val (v28 1)) (val (v28 2)) (val (v28 3)) 100000000 1 (val (v28 5)) (val (v28 6)) (val (v28 7)) (val (v28 8)) ≤ 0.315 := by
  have h := scalar28
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v28,args28,val,scale]
theorem scalar29 : (profilePriceExpr 1 false).real (fun i => val (v29 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked29 184 (by decide +kernel) _ ProfileTape1positive.formula cap29
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row29 : profilePrice (val (v29 0)) (val (v29 1)) (val (v29 2)) (val (v29 3)) 100000000 1 (val (v29 5)) (val (v29 6)) (val (v29 7)) (val (v29 8)) ≤ 0.315 := by
  have h := scalar29
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v29,args29,val,scale]
theorem scalar30 : (profilePriceExpr 1 false).real (fun i => val (v30 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked30 184 (by decide +kernel) _ ProfileTape1positive.formula cap30
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row30 : profilePrice (val (v30 0)) (val (v30 1)) (val (v30 2)) (val (v30 3)) 100000000 1 (val (v30 5)) (val (v30 6)) (val (v30 7)) (val (v30 8)) ≤ 0.315 := by
  have h := scalar30
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v30,args30,val,scale]
theorem scalar31 : (profilePriceExpr 1 false).real (fun i => val (v31 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked31 184 (by decide +kernel) _ ProfileTape1positive.formula cap31
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row31 : profilePrice (val (v31 0)) (val (v31 1)) (val (v31 2)) (val (v31 3)) 100000000 1 (val (v31 5)) (val (v31 6)) (val (v31 7)) (val (v31 8)) ≤ 0.315 := by
  have h := scalar31
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v31,args31,val,scale]
theorem scalar32 : (profilePriceExpr 1 false).real (fun i => val (v32 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked32 184 (by decide +kernel) _ ProfileTape1positive.formula cap32
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row32 : profilePrice (val (v32 0)) (val (v32 1)) (val (v32 2)) (val (v32 3)) 100000000 1 (val (v32 5)) (val (v32 6)) (val (v32 7)) (val (v32 8)) ≤ 0.315 := by
  have h := scalar32
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v32,args32,val,scale]
theorem scalar33 : (profilePriceExpr 1 false).real (fun i => val (v33 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked33 184 (by decide +kernel) _ ProfileTape1positive.formula cap33
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row33 : profilePrice (val (v33 0)) (val (v33 1)) (val (v33 2)) (val (v33 3)) 100000000 1 (val (v33 5)) (val (v33 6)) (val (v33 7)) (val (v33 8)) ≤ 0.315 := by
  have h := scalar33
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v33,args33,val,scale]
theorem scalar34 : (profilePriceExpr 1 false).real (fun i => val (v34 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked34 184 (by decide +kernel) _ ProfileTape1positive.formula cap34
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row34 : profilePrice (val (v34 0)) (val (v34 1)) (val (v34 2)) (val (v34 3)) 100000000 1 (val (v34 5)) (val (v34 6)) (val (v34 7)) (val (v34 8)) ≤ 0.315 := by
  have h := scalar34
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v34,args34,val,scale]
theorem scalar35 : (profilePriceExpr 1 false).real (fun i => val (v35 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked35 184 (by decide +kernel) _ ProfileTape1positive.formula cap35
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row35 : profilePrice (val (v35 0)) (val (v35 1)) (val (v35 2)) (val (v35 3)) 100000000 1 (val (v35 5)) (val (v35 6)) (val (v35 7)) (val (v35 8)) ≤ 0.315 := by
  have h := scalar35
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v35,args35,val,scale]
theorem scalar36 : (profilePriceExpr 1 false).real (fun i => val (v36 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked36 184 (by decide +kernel) _ ProfileTape1positive.formula cap36
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row36 : profilePrice (val (v36 0)) (val (v36 1)) (val (v36 2)) (val (v36 3)) 100000000 1 (val (v36 5)) (val (v36 6)) (val (v36 7)) (val (v36 8)) ≤ 0.315 := by
  have h := scalar36
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v36,args36,val,scale]
theorem scalar37 : (profilePriceExpr 1 false).real (fun i => val (v37 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked37 184 (by decide +kernel) _ ProfileTape1positive.formula cap37
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row37 : profilePrice (val (v37 0)) (val (v37 1)) (val (v37 2)) (val (v37 3)) 100000000 1 (val (v37 5)) (val (v37 6)) (val (v37 7)) (val (v37 8)) ≤ 0.315 := by
  have h := scalar37
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v37,args37,val,scale]
theorem scalar38 : (profilePriceExpr 1 false).real (fun i => val (v38 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked38 184 (by decide +kernel) _ ProfileTape1positive.formula cap38
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row38 : profilePrice (val (v38 0)) (val (v38 1)) (val (v38 2)) (val (v38 3)) 100000000 1 (val (v38 5)) (val (v38 6)) (val (v38 7)) (val (v38 8)) ≤ 0.315 := by
  have h := scalar38
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v38,args38,val,scale]
theorem scalar39 : (profilePriceExpr 1 false).real (fun i => val (v39 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked39 184 (by decide +kernel) _ ProfileTape1positive.formula cap39
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row39 : profilePrice (val (v39 0)) (val (v39 1)) (val (v39 2)) (val (v39 3)) 100000000 1 (val (v39 5)) (val (v39 6)) (val (v39 7)) (val (v39 8)) ≤ 0.315 := by
  have h := scalar39
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v39,args39,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one28 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 28 29 := by
  apply Between.one
  have shape : pieces0[28]! = (⟨4791819052997,5824170281433,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one29 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 29 30 := by
  apply Between.one
  have shape : pieces0[29]! = (⟨5824170281433,7078732461141,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one30 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 30 31 := by
  apply Between.one
  have shape : pieces0[30]! = (⟨7078732461141,8603335928835,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one31 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 31 32 := by
  apply Between.one
  have shape : pieces0[31]! = (⟨8603335928835,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one32 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 32 33 := by
  apply Between.one
  have shape : pieces0[32]! = (⟨10456106378402,12707680910090,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one33 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 33 34 := by
  apply Between.one
  have shape : pieces0[33]! = (⟨12707680910090,15443901078616,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one34 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 34 35 := by
  apply Between.one
  have shape : pieces0[34]! = (⟨15443901078616,18769085612938,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one35 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 35 36 := by
  apply Between.one
  have shape : pieces0[35]! = (⟨18769085612938,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one36 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 36 37 := by
  apply Between.one
  have shape : pieces0[36]! = (⟨22810007580578,27720727626340,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one37 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 37 38 := by
  apply Between.one
  have shape : pieces0[37]! = (⟨27720727626340,33688467553261,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one38 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 38 39 := by
  apply Between.one
  have shape : pieces0[38]! = (⟨33688467553261,40940748176770,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one39 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 39 40 := by
  apply Between.one
  have shape : pieces0[39]! = (⟨40940748176770,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 28 40 := (Between.join (Between.join (Between.join one28 (Between.join one29 one30)) (Between.join one31 (Between.join one32 one33))) (Between.join (Between.join one34 (Between.join one35 one36)) (Between.join one37 (Between.join one38 one39))))
end ProfileG0R28N12

namespace ProfileG0R40N12
theorem scalar40 : (profilePriceExpr 1 false).real (fun i => val (v40 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked40 184 (by decide +kernel) _ ProfileTape1positive.formula cap40
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row40 : profilePrice (val (v40 0)) (val (v40 1)) (val (v40 2)) (val (v40 3)) 100000000 1 (val (v40 5)) (val (v40 6)) (val (v40 7)) (val (v40 8)) ≤ 0.315 := by
  have h := scalar40
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v40,args40,val,scale]
theorem scalar41 : (profilePriceExpr 1 false).real (fun i => val (v41 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked41 184 (by decide +kernel) _ ProfileTape1positive.formula cap41
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row41 : profilePrice (val (v41 0)) (val (v41 1)) (val (v41 2)) (val (v41 3)) 100000000 1 (val (v41 5)) (val (v41 6)) (val (v41 7)) (val (v41 8)) ≤ 0.315 := by
  have h := scalar41
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v41,args41,val,scale]
theorem scalar42 : (profilePriceExpr 1 false).real (fun i => val (v42 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked42 184 (by decide +kernel) _ ProfileTape1positive.formula cap42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row42 : profilePrice (val (v42 0)) (val (v42 1)) (val (v42 2)) (val (v42 3)) 100000000 1 (val (v42 5)) (val (v42 6)) (val (v42 7)) (val (v42 8)) ≤ 0.315 := by
  have h := scalar42
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v42,args42,val,scale]
theorem scalar43 : (profilePriceExpr 1 false).real (fun i => val (v43 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked43 184 (by decide +kernel) _ ProfileTape1positive.formula cap43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row43 : profilePrice (val (v43 0)) (val (v43 1)) (val (v43 2)) (val (v43 3)) 100000000 1 (val (v43 5)) (val (v43 6)) (val (v43 7)) (val (v43 8)) ≤ 0.315 := by
  have h := scalar43
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v43,args43,val,scale]
theorem scalar44 : (profilePriceExpr 1 false).real (fun i => val (v44 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked44 184 (by decide +kernel) _ ProfileTape1positive.formula cap44
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row44 : profilePrice (val (v44 0)) (val (v44 1)) (val (v44 2)) (val (v44 3)) 100000000 1 (val (v44 5)) (val (v44 6)) (val (v44 7)) (val (v44 8)) ≤ 0.315 := by
  have h := scalar44
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v44,args44,val,scale]
theorem scalar45 : (profilePriceExpr 1 false).real (fun i => val (v45 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked45 184 (by decide +kernel) _ ProfileTape1positive.formula cap45
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row45 : profilePrice (val (v45 0)) (val (v45 1)) (val (v45 2)) (val (v45 3)) 100000000 1 (val (v45 5)) (val (v45 6)) (val (v45 7)) (val (v45 8)) ≤ 0.315 := by
  have h := scalar45
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v45,args45,val,scale]
theorem scalar46 : (profilePriceExpr 1 false).real (fun i => val (v46 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked46 184 (by decide +kernel) _ ProfileTape1positive.formula cap46
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row46 : profilePrice (val (v46 0)) (val (v46 1)) (val (v46 2)) (val (v46 3)) 100000000 1 (val (v46 5)) (val (v46 6)) (val (v46 7)) (val (v46 8)) ≤ 0.315 := by
  have h := scalar46
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v46,args46,val,scale]
theorem scalar47 : (profilePriceExpr 1 false).real (fun i => val (v47 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked47 184 (by decide +kernel) _ ProfileTape1positive.formula cap47
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row47 : profilePrice (val (v47 0)) (val (v47 1)) (val (v47 2)) (val (v47 3)) 100000000 1 (val (v47 5)) (val (v47 6)) (val (v47 7)) (val (v47 8)) ≤ 0.315 := by
  have h := scalar47
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v47,args47,val,scale]
theorem scalar48 : (profilePriceExpr 1 false).real (fun i => val (v48 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked48 184 (by decide +kernel) _ ProfileTape1positive.formula cap48
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row48 : profilePrice (val (v48 0)) (val (v48 1)) (val (v48 2)) (val (v48 3)) 100000000 1 (val (v48 5)) (val (v48 6)) (val (v48 7)) (val (v48 8)) ≤ 0.315 := by
  have h := scalar48
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v48,args48,val,scale]
theorem scalar49 : (profilePriceExpr 1 false).real (fun i => val (v49 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked49 184 (by decide +kernel) _ ProfileTape1positive.formula cap49
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row49 : profilePrice (val (v49 0)) (val (v49 1)) (val (v49 2)) (val (v49 3)) 100000000 1 (val (v49 5)) (val (v49 6)) (val (v49 7)) (val (v49 8)) ≤ 0.315 := by
  have h := scalar49
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v49,args49,val,scale]
theorem scalar50 : (profilePriceExpr 1 false).real (fun i => val (v50 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked50 184 (by decide +kernel) _ ProfileTape1positive.formula cap50
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row50 : profilePrice (val (v50 0)) (val (v50 1)) (val (v50 2)) (val (v50 3)) 100000000 1 (val (v50 5)) (val (v50 6)) (val (v50 7)) (val (v50 8)) ≤ 0.315 := by
  have h := scalar50
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v50,args50,val,scale]
theorem scalar51 : (profilePriceExpr 1 false).real (fun i => val (v51 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked51 184 (by decide +kernel) _ ProfileTape1positive.formula cap51
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row51 : profilePrice (val (v51 0)) (val (v51 1)) (val (v51 2)) (val (v51 3)) 100000000 1 (val (v51 5)) (val (v51 6)) (val (v51 7)) (val (v51 8)) ≤ 0.315 := by
  have h := scalar51
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v51,args51,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one40 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 40 41 := by
  apply Between.one
  have shape : pieces0[40]! = (⟨49754063583642,60464422502902,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one41 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 41 42 := by
  apply Between.one
  have shape : pieces0[41]! = (⟨60464422502902,73480158679773,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one42 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 42 43 := by
  apply Between.one
  have shape : pieces0[42]! = (⟨73480158679773,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one43 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 43 44 := by
  apply Between.one
  have shape : pieces0[43]! = (⟨89297498649703,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one44 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 44 45 := by
  apply Between.one
  have shape : pieces0[44]! = (⟨108519480435792,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one45 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 45 46 := by
  apply Between.one
  have shape : pieces0[45]! = (⟨131878944447258,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one46 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 46 47 := by
  apply Between.one
  have shape : pieces0[46]! = (⟨160266473109777,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one47 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 47 48 := by
  apply Between.one
  have shape : pieces0[47]! = (⟨194764344429502,236687793974573,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one48 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 48 49 := by
  apply Between.one
  have shape : pieces0[48]! = (⟨236687793974573,287635158392186,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one49 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 49 50 := by
  apply Between.one
  have shape : pieces0[49]! = (⟨287635158392186,349548812188989,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one50 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 50 51 := by
  apply Between.one
  have shape : pieces0[50]! = (⟨349548812188989,424789220996966,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one51 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 51 52 := by
  apply Between.one
  have shape : pieces0[51]! = (⟨424789220996966,516224934614696,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row51
  norm_num [Piece.Price,point,v51,args51,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 40 52 := (Between.join (Between.join (Between.join one40 (Between.join one41 one42)) (Between.join one43 (Between.join one44 one45))) (Between.join (Between.join one46 (Between.join one47 one48)) (Between.join one49 (Between.join one50 one51))))
end ProfileG0R40N12

namespace ProfileG0R52N4
theorem scalar52 : (profilePriceExpr 1 false).real (fun i => val (v52 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked52 184 (by decide +kernel) _ ProfileTape1positive.formula cap52
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row52 : profilePrice (val (v52 0)) (val (v52 1)) (val (v52 2)) (val (v52 3)) 100000000 1 (val (v52 5)) (val (v52 6)) (val (v52 7)) (val (v52 8)) ≤ 0.315 := by
  have h := scalar52
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v52,args52,val,scale]
theorem scalar53 : (profilePriceExpr 1 false).real (fun i => val (v53 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked53 184 (by decide +kernel) _ ProfileTape1positive.formula cap53
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row53 : profilePrice (val (v53 0)) (val (v53 1)) (val (v53 2)) (val (v53 3)) 100000000 1 (val (v53 5)) (val (v53 6)) (val (v53 7)) (val (v53 8)) ≤ 0.315 := by
  have h := scalar53
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v53,args53,val,scale]
theorem scalar54 : (profilePriceExpr 1 false).real (fun i => val (v54 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked54 184 (by decide +kernel) _ ProfileTape1positive.formula cap54
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row54 : profilePrice (val (v54 0)) (val (v54 1)) (val (v54 2)) (val (v54 3)) 100000000 1 (val (v54 5)) (val (v54 6)) (val (v54 7)) (val (v54 8)) ≤ 0.315 := by
  have h := scalar54
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v54,args54,val,scale]
theorem scalar55 : (profilePriceExpr 1 false).real (fun i => val (v55 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked55 184 (by decide +kernel) _ ProfileTape1positive.formula cap55
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row55 : profilePrice (val (v55 0)) (val (v55 1)) (val (v55 2)) (val (v55 3)) 100000000 1 (val (v55 5)) (val (v55 6)) (val (v55 7)) (val (v55 8)) ≤ 0.315 := by
  have h := scalar55
  rw [profilePriceExpr_real _ 1 100000000 _] at h
  · exact h
  all_goals norm_num [v55,args55,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one52 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 52 53 := by
  apply Between.one
  have shape : pieces0[52]! = (⟨516224934614696,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one53 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 53 54 := by
  apply Between.one
  have shape : pieces0[53]! = (⟨627341950819648,762376619460303,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one54 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 54 55 := by
  apply Between.one
  have shape : pieces0[54]! = (⟨762376619460303,926477153812830,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one55 : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 55 56 := by
  apply Between.one
  have shape : pieces0[55]! = (⟨926477153812830,1125899906842624,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row55
  norm_num [Piece.Price,point,v55,args55,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 1 100000000) pieces0 52 56 := (Between.join (Between.join one52 one53) (Between.join one54 one55))
end ProfileG0R52N4

namespace ProfileGroup0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem rows : PriceRows 44.44 46.052 30 1 100000000 pieces0 := Between.all (n:=56) (by decide +kernel) (Between.join (Between.join ProfileG0R0N4.interval (Between.join ProfileG0R4N12.interval ProfileG0R16N12.interval)) (Between.join ProfileG0R28N12.interval (Between.join ProfileG0R40N12.interval ProfileG0R52N4.interval)))
end ProfileGroup0

namespace ProfileG1R0N12
theorem scalar0 : (profilePriceExpr 2 true).real (fun i => val (v0 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked0 215 (by decide +kernel) _ ProfileTape2touching.formula cap0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row0 : profilePrice (val (v0 0)) (val (v0 1)) (val (v0 2)) (val (v0 3)) 4047962620 2 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.315 := by
  have h := scalar0
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v0,args0,val,scale]
theorem scalar1 : (profilePriceExpr 2 false).real (fun i => val (v1 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked1 224 (by decide +kernel) _ ProfileTape2positive.formula cap1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row1 : profilePrice (val (v1 0)) (val (v1 1)) (val (v1 2)) (val (v1 3)) 4047962620 2 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.315 := by
  have h := scalar1
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v1,args1,val,scale]
theorem scalar2 : (profilePriceExpr 1 false).real (fun i => val (v2 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked2 184 (by decide +kernel) _ ProfileTape1positive.formula cap2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row2 : profilePrice (val (v2 0)) (val (v2 1)) (val (v2 2)) (val (v2 3)) 4047962620 1 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.315 := by
  have h := scalar2
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v2,args2,val,scale]
theorem scalar3 : (profilePriceExpr 1 false).real (fun i => val (v3 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked3 184 (by decide +kernel) _ ProfileTape1positive.formula cap3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row3 : profilePrice (val (v3 0)) (val (v3 1)) (val (v3 2)) (val (v3 3)) 4047962620 1 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.315 := by
  have h := scalar3
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v3,args3,val,scale]
theorem scalar4 : (profilePriceExpr 2 false).real (fun i => val (v4 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked4 224 (by decide +kernel) _ ProfileTape2positive.formula cap4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row4 : profilePrice (val (v4 0)) (val (v4 1)) (val (v4 2)) (val (v4 3)) 4047962620 2 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.315 := by
  have h := scalar4
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v4,args4,val,scale]
theorem scalar5 : (profilePriceExpr 1 false).real (fun i => val (v5 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked5 184 (by decide +kernel) _ ProfileTape1positive.formula cap5
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row5 : profilePrice (val (v5 0)) (val (v5 1)) (val (v5 2)) (val (v5 3)) 4047962620 1 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.315 := by
  have h := scalar5
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v5,args5,val,scale]
theorem scalar6 : (profilePriceExpr 1 false).real (fun i => val (v6 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked6 184 (by decide +kernel) _ ProfileTape1positive.formula cap6
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row6 : profilePrice (val (v6 0)) (val (v6 1)) (val (v6 2)) (val (v6 3)) 4047962620 1 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.315 := by
  have h := scalar6
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v6,args6,val,scale]
theorem scalar7 : (profilePriceExpr 1 false).real (fun i => val (v7 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked7 184 (by decide +kernel) _ ProfileTape1positive.formula cap7
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row7 : profilePrice (val (v7 0)) (val (v7 1)) (val (v7 2)) (val (v7 3)) 4047962620 1 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.315 := by
  have h := scalar7
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v7,args7,val,scale]
theorem scalar8 : (profilePriceExpr 1 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 184 (by decide +kernel) _ ProfileTape1positive.formula cap8
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 4047962620 1 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem scalar9 : (profilePriceExpr 1 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 184 (by decide +kernel) _ ProfileTape1positive.formula cap9
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 4047962620 1 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem scalar10 : (profilePriceExpr 1 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 184 (by decide +kernel) _ ProfileTape1positive.formula cap10
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 4047962620 1 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
theorem scalar11 : (profilePriceExpr 1 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 184 (by decide +kernel) _ ProfileTape1positive.formula cap11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 4047962620 1 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one0 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 0 1 := by
  apply Between.one
  have shape : pieces1[0]! = (⟨0,214508281,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one1 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 1 2 := by
  apply Between.one
  have shape : pieces1[1]! = (⟨214508281,439729987,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one2 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 2 3 := by
  apply Between.one
  have shape : pieces1[2]! = (⟨439729987,556524554,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one3 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 3 4 := by
  apply Between.one
  have shape : pieces1[3]! = (⟨556524554,676200188,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one4 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 4 5 := by
  apply Between.one
  have shape : pieces1[4]! = (⟨676200188,924480682,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one5 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 5 6 := by
  apply Between.one
  have shape : pieces1[5]! = (⟨924480682,1185161320,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one6 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 6 7 := by
  apply Between.one
  have shape : pieces1[6]! = (⟨1185161320,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one7 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 7 8 := by
  apply Between.one
  have shape : pieces1[7]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one8 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 8 9 := by
  apply Between.one
  have shape : pieces1[8]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one9 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 9 10 := by
  apply Between.one
  have shape : pieces1[9]! = (⟨2047953458,2364744935,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one10 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 10 11 := by
  apply Between.one
  have shape : pieces1[10]! = (⟨2364744935,2697358278,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one11 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 11 12 := by
  apply Between.one
  have shape : pieces1[11]! = (⟨2697358278,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 0 12 := (Between.join (Between.join (Between.join one0 (Between.join one1 one2)) (Between.join one3 (Between.join one4 one5))) (Between.join (Between.join one6 (Between.join one7 one8)) (Between.join one9 (Between.join one10 one11))))
end ProfileG1R0N12

namespace ProfileG1R12N1
theorem scalar12 : (profilePriceExpr 2 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 224 (by decide +kernel) _ ProfileTape2positive.formula cap12
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 4047962620 2 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v12,args12,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one12 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 12 13 := by
  apply Between.one
  have shape : pieces1[12]! = (⟨3413250864,4202438405,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 12 13 := one12
end ProfileG1R12N1

namespace ProfileG1R13N12
theorem scalar13 : (profilePriceExpr 1 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 184 (by decide +kernel) _ ProfileTape1positive.formula cap13
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 4047962620 1 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
theorem scalar14 : (profilePriceExpr 1 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 184 (by decide +kernel) _ ProfileTape1positive.formula cap14
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row14 : profilePrice (val (v14 0)) (val (v14 1)) (val (v14 2)) (val (v14 3)) 4047962620 1 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.315 := by
  have h := scalar14
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v14,args14,val,scale]
theorem scalar15 : (profilePriceExpr 1 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 184 (by decide +kernel) _ ProfileTape1positive.formula cap15
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row15 : profilePrice (val (v15 0)) (val (v15 1)) (val (v15 2)) (val (v15 3)) 4047962620 1 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.315 := by
  have h := scalar15
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v15,args15,val,scale]
theorem scalar16 : (profilePriceExpr 1 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 184 (by decide +kernel) _ ProfileTape1positive.formula cap16
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row16 : profilePrice (val (v16 0)) (val (v16 1)) (val (v16 2)) (val (v16 3)) 4047962620 1 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 0.315 := by
  have h := scalar16
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v16,args16,val,scale]
theorem scalar17 : (profilePriceExpr 1 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 184 (by decide +kernel) _ ProfileTape1positive.formula cap17
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row17 : profilePrice (val (v17 0)) (val (v17 1)) (val (v17 2)) (val (v17 3)) 4047962620 1 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 0.315 := by
  have h := scalar17
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v17,args17,val,scale]
theorem scalar18 : (profilePriceExpr 1 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 184 (by decide +kernel) _ ProfileTape1positive.formula cap18
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row18 : profilePrice (val (v18 0)) (val (v18 1)) (val (v18 2)) (val (v18 3)) 4047962620 1 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 0.315 := by
  have h := scalar18
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v18,args18,val,scale]
theorem scalar19 : (profilePriceExpr 1 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 184 (by decide +kernel) _ ProfileTape1positive.formula cap19
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row19 : profilePrice (val (v19 0)) (val (v19 1)) (val (v19 2)) (val (v19 3)) 4047962620 1 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 0.315 := by
  have h := scalar19
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v19,args19,val,scale]
theorem scalar20 : (profilePriceExpr 2 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 224 (by decide +kernel) _ ProfileTape2positive.formula cap20
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row20 : profilePrice (val (v20 0)) (val (v20 1)) (val (v20 2)) (val (v20 3)) 4047962620 2 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.315 := by
  have h := scalar20
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v20,args20,val,scale]
theorem scalar21 : (profilePriceExpr 2 false).real (fun i => val (v21 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked21 224 (by decide +kernel) _ ProfileTape2positive.formula cap21
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row21 : profilePrice (val (v21 0)) (val (v21 1)) (val (v21 2)) (val (v21 3)) 4047962620 2 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 0.315 := by
  have h := scalar21
  rw [profilePriceExpr_real _ 2 4047962620 _] at h
  · exact h
  all_goals norm_num [v21,args21,val,scale]
theorem scalar22 : (profilePriceExpr 1 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 184 (by decide +kernel) _ ProfileTape1positive.formula cap22
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row22 : profilePrice (val (v22 0)) (val (v22 1)) (val (v22 2)) (val (v22 3)) 4047962620 1 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.315 := by
  have h := scalar22
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v22,args22,val,scale]
theorem scalar23 : (profilePriceExpr 1 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 184 (by decide +kernel) _ ProfileTape1positive.formula cap23
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row23 : profilePrice (val (v23 0)) (val (v23 1)) (val (v23 2)) (val (v23 3)) 4047962620 1 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 0.315 := by
  have h := scalar23
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v23,args23,val,scale]
theorem scalar24 : (profilePriceExpr 1 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 184 (by decide +kernel) _ ProfileTape1positive.formula cap24
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row24 : profilePrice (val (v24 0)) (val (v24 1)) (val (v24 2)) (val (v24 3)) 4047962620 1 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.315 := by
  have h := scalar24
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v24,args24,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one13 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 13 14 := by
  apply Between.one
  have shape : pieces1[13]! = (⟨4202438405,4626833697,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one14 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 14 15 := by
  apply Between.one
  have shape : pieces1[14]! = (⟨4626833697,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one15 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 15 16 := by
  apply Between.one
  have shape : pieces1[15]! = (⟨5072425032,5540271024,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one16 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 16 17 := by
  apply Between.one
  have shape : pieces1[16]! = (⟨5540271024,6031483165,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one17 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 17 18 := by
  apply Between.one
  have shape : pieces1[17]! = (⟨6031483165,6286213984,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one18 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 18 19 := by
  apply Between.one
  have shape : pieces1[18]! = (⟨6286213984,6547228454,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one19 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 19 20 := by
  apply Between.one
  have shape : pieces1[19]! = (⟨6547228454,6814681576,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one20 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 20 21 := by
  apply Between.one
  have shape : pieces1[20]! = (⟨6814681576,7088732179,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one21 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 21 22 := by
  apply Between.one
  have shape : pieces1[21]! = (⟨7088732179,7369543006,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one22 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 22 23 := by
  apply Between.one
  have shape : pieces1[22]! = (⟨7369543006,7657280820,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one23 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 23 24 := by
  apply Between.one
  have shape : pieces1[23]! = (⟨7657280820,7952116492,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one24 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 24 25 := by
  apply Between.one
  have shape : pieces1[24]! = (⟨7952116492,8254225113,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 13 25 := (Between.join (Between.join (Between.join one13 (Between.join one14 one15)) (Between.join one16 (Between.join one17 one18))) (Between.join (Between.join one19 (Between.join one20 one21)) (Between.join one22 (Between.join one23 one24))))
end ProfileG1R13N12

namespace ProfileG1R25N12
theorem scalar25 : (profilePriceExpr 1 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 184 (by decide +kernel) _ ProfileTape1positive.formula cap25
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row25 : profilePrice (val (v25 0)) (val (v25 1)) (val (v25 2)) (val (v25 3)) 4047962620 1 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 0.315 := by
  have h := scalar25
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v25,args25,val,scale]
theorem scalar26 : (profilePriceExpr 1 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 184 (by decide +kernel) _ ProfileTape1positive.formula cap26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row26 : profilePrice (val (v26 0)) (val (v26 1)) (val (v26 2)) (val (v26 3)) 4047962620 1 (val (v26 5)) (val (v26 6)) (val (v26 7)) (val (v26 8)) ≤ 0.315 := by
  have h := scalar26
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v26,args26,val,scale]
theorem scalar27 : (profilePriceExpr 1 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 184 (by decide +kernel) _ ProfileTape1positive.formula cap27
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row27 : profilePrice (val (v27 0)) (val (v27 1)) (val (v27 2)) (val (v27 3)) 4047962620 1 (val (v27 5)) (val (v27 6)) (val (v27 7)) (val (v27 8)) ≤ 0.315 := by
  have h := scalar27
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v27,args27,val,scale]
theorem scalar28 : (profilePriceExpr 1 false).real (fun i => val (v28 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked28 184 (by decide +kernel) _ ProfileTape1positive.formula cap28
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row28 : profilePrice (val (v28 0)) (val (v28 1)) (val (v28 2)) (val (v28 3)) 4047962620 1 (val (v28 5)) (val (v28 6)) (val (v28 7)) (val (v28 8)) ≤ 0.315 := by
  have h := scalar28
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v28,args28,val,scale]
theorem scalar29 : (profilePriceExpr 1 false).real (fun i => val (v29 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked29 184 (by decide +kernel) _ ProfileTape1positive.formula cap29
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row29 : profilePrice (val (v29 0)) (val (v29 1)) (val (v29 2)) (val (v29 3)) 4047962620 1 (val (v29 5)) (val (v29 6)) (val (v29 7)) (val (v29 8)) ≤ 0.315 := by
  have h := scalar29
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v29,args29,val,scale]
theorem scalar30 : (profilePriceExpr 1 false).real (fun i => val (v30 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked30 184 (by decide +kernel) _ ProfileTape1positive.formula cap30
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row30 : profilePrice (val (v30 0)) (val (v30 1)) (val (v30 2)) (val (v30 3)) 4047962620 1 (val (v30 5)) (val (v30 6)) (val (v30 7)) (val (v30 8)) ≤ 0.315 := by
  have h := scalar30
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v30,args30,val,scale]
theorem scalar31 : (profilePriceExpr 1 false).real (fun i => val (v31 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked31 184 (by decide +kernel) _ ProfileTape1positive.formula cap31
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row31 : profilePrice (val (v31 0)) (val (v31 1)) (val (v31 2)) (val (v31 3)) 4047962620 1 (val (v31 5)) (val (v31 6)) (val (v31 7)) (val (v31 8)) ≤ 0.315 := by
  have h := scalar31
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v31,args31,val,scale]
theorem scalar32 : (profilePriceExpr 1 false).real (fun i => val (v32 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked32 184 (by decide +kernel) _ ProfileTape1positive.formula cap32
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row32 : profilePrice (val (v32 0)) (val (v32 1)) (val (v32 2)) (val (v32 3)) 4047962620 1 (val (v32 5)) (val (v32 6)) (val (v32 7)) (val (v32 8)) ≤ 0.315 := by
  have h := scalar32
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v32,args32,val,scale]
theorem scalar33 : (profilePriceExpr 1 false).real (fun i => val (v33 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked33 184 (by decide +kernel) _ ProfileTape1positive.formula cap33
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row33 : profilePrice (val (v33 0)) (val (v33 1)) (val (v33 2)) (val (v33 3)) 4047962620 1 (val (v33 5)) (val (v33 6)) (val (v33 7)) (val (v33 8)) ≤ 0.315 := by
  have h := scalar33
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v33,args33,val,scale]
theorem scalar34 : (profilePriceExpr 1 false).real (fun i => val (v34 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked34 184 (by decide +kernel) _ ProfileTape1positive.formula cap34
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row34 : profilePrice (val (v34 0)) (val (v34 1)) (val (v34 2)) (val (v34 3)) 4047962620 1 (val (v34 5)) (val (v34 6)) (val (v34 7)) (val (v34 8)) ≤ 0.315 := by
  have h := scalar34
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v34,args34,val,scale]
theorem scalar35 : (profilePriceExpr 1 false).real (fun i => val (v35 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked35 184 (by decide +kernel) _ ProfileTape1positive.formula cap35
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row35 : profilePrice (val (v35 0)) (val (v35 1)) (val (v35 2)) (val (v35 3)) 4047962620 1 (val (v35 5)) (val (v35 6)) (val (v35 7)) (val (v35 8)) ≤ 0.315 := by
  have h := scalar35
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v35,args35,val,scale]
theorem scalar36 : (profilePriceExpr 1 false).real (fun i => val (v36 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked36 184 (by decide +kernel) _ ProfileTape1positive.formula cap36
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row36 : profilePrice (val (v36 0)) (val (v36 1)) (val (v36 2)) (val (v36 3)) 4047962620 1 (val (v36 5)) (val (v36 6)) (val (v36 7)) (val (v36 8)) ≤ 0.315 := by
  have h := scalar36
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v36,args36,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one25 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 25 26 := by
  apply Between.one
  have shape : pieces1[25]! = (⟨8254225113,8880983251,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one26 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 26 27 := by
  apply Between.one
  have shape : pieces1[26]! = (⟨8880983251,9539044263,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one27 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 27 28 := by
  apply Between.one
  have shape : pieces1[27]! = (⟨9539044263,10229971539,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one28 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 28 29 := by
  apply Between.one
  have shape : pieces1[28]! = (⟨10229971539,10955406558,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one29 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 29 30 := by
  apply Between.one
  have shape : pieces1[29]! = (⟨10955406558,12516779731,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one30 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 30 31 := by
  apply Between.one
  have shape : pieces1[30]! = (⟨12516779731,14238010374,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one31 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 31 32 := by
  apply Between.one
  have shape : pieces1[31]! = (⟨14238010374,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one32 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 32 33 := by
  apply Between.one
  have shape : pieces1[32]! = (⟨16135465114,20533063233,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one33 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 33 34 := by
  apply Between.one
  have shape : pieces1[33]! = (⟨20533063233,25877233056,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one34 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 34 35 := by
  apply Between.one
  have shape : pieces1[34]! = (⟨25877233056,32371721712,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one35 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 35 36 := by
  apply Between.one
  have shape : pieces1[35]! = (⟨32371721712,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one36 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 36 37 := by
  apply Between.one
  have shape : pieces1[36]! = (⟨40264132377,49855364172,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 25 37 := (Between.join (Between.join (Between.join one25 (Between.join one26 one27)) (Between.join one28 (Between.join one29 one30))) (Between.join (Between.join one31 (Between.join one32 one33)) (Between.join one34 (Between.join one35 one36))))
end ProfileG1R25N12

namespace ProfileG1R37N12
theorem scalar37 : (profilePriceExpr 1 false).real (fun i => val (v37 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked37 184 (by decide +kernel) _ ProfileTape1positive.formula cap37
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row37 : profilePrice (val (v37 0)) (val (v37 1)) (val (v37 2)) (val (v37 3)) 4047962620 1 (val (v37 5)) (val (v37 6)) (val (v37 7)) (val (v37 8)) ≤ 0.315 := by
  have h := scalar37
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v37,args37,val,scale]
theorem scalar38 : (profilePriceExpr 1 false).real (fun i => val (v38 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked38 184 (by decide +kernel) _ ProfileTape1positive.formula cap38
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row38 : profilePrice (val (v38 0)) (val (v38 1)) (val (v38 2)) (val (v38 3)) 4047962620 1 (val (v38 5)) (val (v38 6)) (val (v38 7)) (val (v38 8)) ≤ 0.315 := by
  have h := scalar38
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v38,args38,val,scale]
theorem scalar39 : (profilePriceExpr 1 false).real (fun i => val (v39 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked39 184 (by decide +kernel) _ ProfileTape1positive.formula cap39
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row39 : profilePrice (val (v39 0)) (val (v39 1)) (val (v39 2)) (val (v39 3)) 4047962620 1 (val (v39 5)) (val (v39 6)) (val (v39 7)) (val (v39 8)) ≤ 0.315 := by
  have h := scalar39
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v39,args39,val,scale]
theorem scalar40 : (profilePriceExpr 1 false).real (fun i => val (v40 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked40 184 (by decide +kernel) _ ProfileTape1positive.formula cap40
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row40 : profilePrice (val (v40 0)) (val (v40 1)) (val (v40 2)) (val (v40 3)) 4047962620 1 (val (v40 5)) (val (v40 6)) (val (v40 7)) (val (v40 8)) ≤ 0.315 := by
  have h := scalar40
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v40,args40,val,scale]
theorem scalar41 : (profilePriceExpr 1 false).real (fun i => val (v41 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked41 184 (by decide +kernel) _ ProfileTape1positive.formula cap41
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row41 : profilePrice (val (v41 0)) (val (v41 1)) (val (v41 2)) (val (v41 3)) 4047962620 1 (val (v41 5)) (val (v41 6)) (val (v41 7)) (val (v41 8)) ≤ 0.315 := by
  have h := scalar41
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v41,args41,val,scale]
theorem scalar42 : (profilePriceExpr 1 false).real (fun i => val (v42 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked42 184 (by decide +kernel) _ ProfileTape1positive.formula cap42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row42 : profilePrice (val (v42 0)) (val (v42 1)) (val (v42 2)) (val (v42 3)) 4047962620 1 (val (v42 5)) (val (v42 6)) (val (v42 7)) (val (v42 8)) ≤ 0.315 := by
  have h := scalar42
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v42,args42,val,scale]
theorem scalar43 : (profilePriceExpr 1 false).real (fun i => val (v43 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked43 184 (by decide +kernel) _ ProfileTape1positive.formula cap43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row43 : profilePrice (val (v43 0)) (val (v43 1)) (val (v43 2)) (val (v43 3)) 4047962620 1 (val (v43 5)) (val (v43 6)) (val (v43 7)) (val (v43 8)) ≤ 0.315 := by
  have h := scalar43
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v43,args43,val,scale]
theorem scalar44 : (profilePriceExpr 1 false).real (fun i => val (v44 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked44 184 (by decide +kernel) _ ProfileTape1positive.formula cap44
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row44 : profilePrice (val (v44 0)) (val (v44 1)) (val (v44 2)) (val (v44 3)) 4047962620 1 (val (v44 5)) (val (v44 6)) (val (v44 7)) (val (v44 8)) ≤ 0.315 := by
  have h := scalar44
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v44,args44,val,scale]
theorem scalar45 : (profilePriceExpr 1 false).real (fun i => val (v45 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked45 184 (by decide +kernel) _ ProfileTape1positive.formula cap45
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row45 : profilePrice (val (v45 0)) (val (v45 1)) (val (v45 2)) (val (v45 3)) 4047962620 1 (val (v45 5)) (val (v45 6)) (val (v45 7)) (val (v45 8)) ≤ 0.315 := by
  have h := scalar45
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v45,args45,val,scale]
theorem scalar46 : (profilePriceExpr 1 false).real (fun i => val (v46 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked46 184 (by decide +kernel) _ ProfileTape1positive.formula cap46
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row46 : profilePrice (val (v46 0)) (val (v46 1)) (val (v46 2)) (val (v46 3)) 4047962620 1 (val (v46 5)) (val (v46 6)) (val (v46 7)) (val (v46 8)) ≤ 0.315 := by
  have h := scalar46
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v46,args46,val,scale]
theorem scalar47 : (profilePriceExpr 1 false).real (fun i => val (v47 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked47 184 (by decide +kernel) _ ProfileTape1positive.formula cap47
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row47 : profilePrice (val (v47 0)) (val (v47 1)) (val (v47 2)) (val (v47 3)) 4047962620 1 (val (v47 5)) (val (v47 6)) (val (v47 7)) (val (v47 8)) ≤ 0.315 := by
  have h := scalar47
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v47,args47,val,scale]
theorem scalar48 : (profilePriceExpr 1 false).real (fun i => val (v48 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked48 184 (by decide +kernel) _ ProfileTape1positive.formula cap48
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row48 : profilePrice (val (v48 0)) (val (v48 1)) (val (v48 2)) (val (v48 3)) 4047962620 1 (val (v48 5)) (val (v48 6)) (val (v48 7)) (val (v48 8)) ≤ 0.315 := by
  have h := scalar48
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v48,args48,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one37 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 37 38 := by
  apply Between.one
  have shape : pieces1[37]! = (⟨49855364172,61511083986,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one38 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 38 39 := by
  apply Between.one
  have shape : pieces1[38]! = (⟨61511083986,75675667562,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one39 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 39 40 := by
  apply Between.one
  have shape : pieces1[39]! = (⟨75675667562,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one40 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 40 41 := by
  apply Between.one
  have shape : pieces1[40]! = (⟨92889141385,113807771249,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one41 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 41 42 := by
  apply Between.one
  have shape : pieces1[41]! = (⟨113807771249,139229082483,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one42 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 42 43 := by
  apply Between.one
  have shape : pieces1[42]! = (⟨139229082483,170122265687,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one43 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 43 44 := by
  apply Between.one
  have shape : pieces1[43]! = (⟨170122265687,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one44 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 44 45 := by
  apply Between.one
  have shape : pieces1[44]! = (⟨207665127256,253288993382,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one45 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 45 46 := by
  apply Between.one
  have shape : pieces1[45]! = (⟨253288993382,308733279550,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one46 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 46 47 := by
  apply Between.one
  have shape : pieces1[46]! = (⟨308733279550,376111805957,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one47 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 47 48 := by
  apply Between.one
  have shape : pieces1[47]! = (⟨376111805957,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one48 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 48 49 := by
  apply Between.one
  have shape : pieces1[48]! = (⟨457993387174,557499768508,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 37 49 := (Between.join (Between.join (Between.join one37 (Between.join one38 one39)) (Between.join one40 (Between.join one41 one42))) (Between.join (Between.join one43 (Between.join one44 one45)) (Between.join one46 (Between.join one47 one48))))
end ProfileG1R37N12

namespace ProfileG1R49N12
theorem scalar49 : (profilePriceExpr 1 false).real (fun i => val (v49 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked49 184 (by decide +kernel) _ ProfileTape1positive.formula cap49
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row49 : profilePrice (val (v49 0)) (val (v49 1)) (val (v49 2)) (val (v49 3)) 4047962620 1 (val (v49 5)) (val (v49 6)) (val (v49 7)) (val (v49 8)) ≤ 0.315 := by
  have h := scalar49
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v49,args49,val,scale]
theorem scalar50 : (profilePriceExpr 1 false).real (fun i => val (v50 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked50 184 (by decide +kernel) _ ProfileTape1positive.formula cap50
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row50 : profilePrice (val (v50 0)) (val (v50 1)) (val (v50 2)) (val (v50 3)) 4047962620 1 (val (v50 5)) (val (v50 6)) (val (v50 7)) (val (v50 8)) ≤ 0.315 := by
  have h := scalar50
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v50,args50,val,scale]
theorem scalar51 : (profilePriceExpr 1 false).real (fun i => val (v51 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked51 184 (by decide +kernel) _ ProfileTape1positive.formula cap51
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row51 : profilePrice (val (v51 0)) (val (v51 1)) (val (v51 2)) (val (v51 3)) 4047962620 1 (val (v51 5)) (val (v51 6)) (val (v51 7)) (val (v51 8)) ≤ 0.315 := by
  have h := scalar51
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v51,args51,val,scale]
theorem scalar52 : (profilePriceExpr 1 false).real (fun i => val (v52 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked52 184 (by decide +kernel) _ ProfileTape1positive.formula cap52
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row52 : profilePrice (val (v52 0)) (val (v52 1)) (val (v52 2)) (val (v52 3)) 4047962620 1 (val (v52 5)) (val (v52 6)) (val (v52 7)) (val (v52 8)) ≤ 0.315 := by
  have h := scalar52
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v52,args52,val,scale]
theorem scalar53 : (profilePriceExpr 1 false).real (fun i => val (v53 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked53 184 (by decide +kernel) _ ProfileTape1positive.formula cap53
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row53 : profilePrice (val (v53 0)) (val (v53 1)) (val (v53 2)) (val (v53 3)) 4047962620 1 (val (v53 5)) (val (v53 6)) (val (v53 7)) (val (v53 8)) ≤ 0.315 := by
  have h := scalar53
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v53,args53,val,scale]
theorem scalar54 : (profilePriceExpr 1 false).real (fun i => val (v54 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked54 184 (by decide +kernel) _ ProfileTape1positive.formula cap54
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row54 : profilePrice (val (v54 0)) (val (v54 1)) (val (v54 2)) (val (v54 3)) 4047962620 1 (val (v54 5)) (val (v54 6)) (val (v54 7)) (val (v54 8)) ≤ 0.315 := by
  have h := scalar54
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v54,args54,val,scale]
theorem scalar55 : (profilePriceExpr 1 false).real (fun i => val (v55 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked55 184 (by decide +kernel) _ ProfileTape1positive.formula cap55
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row55 : profilePrice (val (v55 0)) (val (v55 1)) (val (v55 2)) (val (v55 3)) 4047962620 1 (val (v55 5)) (val (v55 6)) (val (v55 7)) (val (v55 8)) ≤ 0.315 := by
  have h := scalar55
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v55,args55,val,scale]
theorem scalar56 : (profilePriceExpr 1 false).real (fun i => val (v56 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked56 184 (by decide +kernel) _ ProfileTape1positive.formula cap56
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row56 : profilePrice (val (v56 0)) (val (v56 1)) (val (v56 2)) (val (v56 3)) 4047962620 1 (val (v56 5)) (val (v56 6)) (val (v56 7)) (val (v56 8)) ≤ 0.315 := by
  have h := scalar56
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v56,args56,val,scale]
theorem scalar57 : (profilePriceExpr 1 false).real (fun i => val (v57 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked57 184 (by decide +kernel) _ ProfileTape1positive.formula cap57
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row57 : profilePrice (val (v57 0)) (val (v57 1)) (val (v57 2)) (val (v57 3)) 4047962620 1 (val (v57 5)) (val (v57 6)) (val (v57 7)) (val (v57 8)) ≤ 0.315 := by
  have h := scalar57
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v57,args57,val,scale]
theorem scalar58 : (profilePriceExpr 1 false).real (fun i => val (v58 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked58 184 (by decide +kernel) _ ProfileTape1positive.formula cap58
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row58 : profilePrice (val (v58 0)) (val (v58 1)) (val (v58 2)) (val (v58 3)) 4047962620 1 (val (v58 5)) (val (v58 6)) (val (v58 7)) (val (v58 8)) ≤ 0.315 := by
  have h := scalar58
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v58,args58,val,scale]
theorem scalar59 : (profilePriceExpr 1 false).real (fun i => val (v59 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked59 184 (by decide +kernel) _ ProfileTape1positive.formula cap59
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row59 : profilePrice (val (v59 0)) (val (v59 1)) (val (v59 2)) (val (v59 3)) 4047962620 1 (val (v59 5)) (val (v59 6)) (val (v59 7)) (val (v59 8)) ≤ 0.315 := by
  have h := scalar59
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v59,args59,val,scale]
theorem scalar60 : (profilePriceExpr 1 false).real (fun i => val (v60 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked60 184 (by decide +kernel) _ ProfileTape1positive.formula cap60
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row60 : profilePrice (val (v60 0)) (val (v60 1)) (val (v60 2)) (val (v60 3)) 4047962620 1 (val (v60 5)) (val (v60 6)) (val (v60 7)) (val (v60 8)) ≤ 0.315 := by
  have h := scalar60
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v60,args60,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one49 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 49 50 := by
  apply Between.one
  have shape : pieces1[49]! = (⟨557499768508,678424642934,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one50 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 50 51 := by
  apply Between.one
  have shape : pieces1[50]! = (⟨678424642934,825378286095,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one51 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 51 52 := by
  apply Between.one
  have shape : pieces1[51]! = (⟨825378286095,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row51
  norm_num [Piece.Price,point,v51,args51,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one52 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 52 53 := by
  apply Between.one
  have shape : pieces1[52]! = (⟨1003963323632,1220988331965,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row52
  norm_num [Piece.Price,point,v52,args52,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one53 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 53 54 := by
  apply Between.one
  have shape : pieces1[53]! = (⟨1220988331965,1484727416112,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row53
  norm_num [Piece.Price,point,v53,args53,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one54 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 54 55 := by
  apply Between.one
  have shape : pieces1[54]! = (⟨1484727416112,1805235660949,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row54
  norm_num [Piece.Price,point,v54,args54,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one55 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 55 56 := by
  apply Between.one
  have shape : pieces1[55]! = (⟨1805235660949,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row55
  norm_num [Piece.Price,point,v55,args55,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one56 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 56 57 := by
  apply Between.one
  have shape : pieces1[56]! = (⟨2194732482556,2668067494945,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row56
  norm_num [Piece.Price,point,v56,args56,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one57 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 57 58 := by
  apply Between.one
  have shape : pieces1[57]! = (⟨2668067494945,3243286653424,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row57
  norm_num [Piece.Price,point,v57,args57,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one58 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 58 59 := by
  apply Between.one
  have shape : pieces1[58]! = (⟨3243286653424,3942320258841,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row58
  norm_num [Piece.Price,point,v58,args58,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one59 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 59 60 := by
  apply Between.one
  have shape : pieces1[59]! = (⟨3942320258841,4791819052997,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row59
  norm_num [Piece.Price,point,v59,args59,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one60 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 60 61 := by
  apply Between.one
  have shape : pieces1[60]! = (⟨4791819052997,5824170281433,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row60
  norm_num [Piece.Price,point,v60,args60,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 49 61 := (Between.join (Between.join (Between.join one49 (Between.join one50 one51)) (Between.join one52 (Between.join one53 one54))) (Between.join (Between.join one55 (Between.join one56 one57)) (Between.join one58 (Between.join one59 one60))))
end ProfileG1R49N12

namespace ProfileG1R61N12
theorem scalar61 : (profilePriceExpr 1 false).real (fun i => val (v61 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked61 184 (by decide +kernel) _ ProfileTape1positive.formula cap61
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row61 : profilePrice (val (v61 0)) (val (v61 1)) (val (v61 2)) (val (v61 3)) 4047962620 1 (val (v61 5)) (val (v61 6)) (val (v61 7)) (val (v61 8)) ≤ 0.315 := by
  have h := scalar61
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v61,args61,val,scale]
theorem scalar62 : (profilePriceExpr 1 false).real (fun i => val (v62 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked62 184 (by decide +kernel) _ ProfileTape1positive.formula cap62
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row62 : profilePrice (val (v62 0)) (val (v62 1)) (val (v62 2)) (val (v62 3)) 4047962620 1 (val (v62 5)) (val (v62 6)) (val (v62 7)) (val (v62 8)) ≤ 0.315 := by
  have h := scalar62
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v62,args62,val,scale]
theorem scalar63 : (profilePriceExpr 1 false).real (fun i => val (v63 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked63 184 (by decide +kernel) _ ProfileTape1positive.formula cap63
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row63 : profilePrice (val (v63 0)) (val (v63 1)) (val (v63 2)) (val (v63 3)) 4047962620 1 (val (v63 5)) (val (v63 6)) (val (v63 7)) (val (v63 8)) ≤ 0.315 := by
  have h := scalar63
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v63,args63,val,scale]
theorem scalar64 : (profilePriceExpr 1 false).real (fun i => val (v64 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked64 184 (by decide +kernel) _ ProfileTape1positive.formula cap64
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row64 : profilePrice (val (v64 0)) (val (v64 1)) (val (v64 2)) (val (v64 3)) 4047962620 1 (val (v64 5)) (val (v64 6)) (val (v64 7)) (val (v64 8)) ≤ 0.315 := by
  have h := scalar64
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v64,args64,val,scale]
theorem scalar65 : (profilePriceExpr 1 false).real (fun i => val (v65 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked65 184 (by decide +kernel) _ ProfileTape1positive.formula cap65
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row65 : profilePrice (val (v65 0)) (val (v65 1)) (val (v65 2)) (val (v65 3)) 4047962620 1 (val (v65 5)) (val (v65 6)) (val (v65 7)) (val (v65 8)) ≤ 0.315 := by
  have h := scalar65
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v65,args65,val,scale]
theorem scalar66 : (profilePriceExpr 1 false).real (fun i => val (v66 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked66 184 (by decide +kernel) _ ProfileTape1positive.formula cap66
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row66 : profilePrice (val (v66 0)) (val (v66 1)) (val (v66 2)) (val (v66 3)) 4047962620 1 (val (v66 5)) (val (v66 6)) (val (v66 7)) (val (v66 8)) ≤ 0.315 := by
  have h := scalar66
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v66,args66,val,scale]
theorem scalar67 : (profilePriceExpr 1 false).real (fun i => val (v67 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked67 184 (by decide +kernel) _ ProfileTape1positive.formula cap67
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row67 : profilePrice (val (v67 0)) (val (v67 1)) (val (v67 2)) (val (v67 3)) 4047962620 1 (val (v67 5)) (val (v67 6)) (val (v67 7)) (val (v67 8)) ≤ 0.315 := by
  have h := scalar67
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v67,args67,val,scale]
theorem scalar68 : (profilePriceExpr 1 false).real (fun i => val (v68 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked68 184 (by decide +kernel) _ ProfileTape1positive.formula cap68
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row68 : profilePrice (val (v68 0)) (val (v68 1)) (val (v68 2)) (val (v68 3)) 4047962620 1 (val (v68 5)) (val (v68 6)) (val (v68 7)) (val (v68 8)) ≤ 0.315 := by
  have h := scalar68
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v68,args68,val,scale]
theorem scalar69 : (profilePriceExpr 1 false).real (fun i => val (v69 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked69 184 (by decide +kernel) _ ProfileTape1positive.formula cap69
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row69 : profilePrice (val (v69 0)) (val (v69 1)) (val (v69 2)) (val (v69 3)) 4047962620 1 (val (v69 5)) (val (v69 6)) (val (v69 7)) (val (v69 8)) ≤ 0.315 := by
  have h := scalar69
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v69,args69,val,scale]
theorem scalar70 : (profilePriceExpr 1 false).real (fun i => val (v70 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked70 184 (by decide +kernel) _ ProfileTape1positive.formula cap70
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row70 : profilePrice (val (v70 0)) (val (v70 1)) (val (v70 2)) (val (v70 3)) 4047962620 1 (val (v70 5)) (val (v70 6)) (val (v70 7)) (val (v70 8)) ≤ 0.315 := by
  have h := scalar70
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v70,args70,val,scale]
theorem scalar71 : (profilePriceExpr 1 false).real (fun i => val (v71 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked71 184 (by decide +kernel) _ ProfileTape1positive.formula cap71
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row71 : profilePrice (val (v71 0)) (val (v71 1)) (val (v71 2)) (val (v71 3)) 4047962620 1 (val (v71 5)) (val (v71 6)) (val (v71 7)) (val (v71 8)) ≤ 0.315 := by
  have h := scalar71
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v71,args71,val,scale]
theorem scalar72 : (profilePriceExpr 1 false).real (fun i => val (v72 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked72 184 (by decide +kernel) _ ProfileTape1positive.formula cap72
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row72 : profilePrice (val (v72 0)) (val (v72 1)) (val (v72 2)) (val (v72 3)) 4047962620 1 (val (v72 5)) (val (v72 6)) (val (v72 7)) (val (v72 8)) ≤ 0.315 := by
  have h := scalar72
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v72,args72,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one61 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 61 62 := by
  apply Between.one
  have shape : pieces1[61]! = (⟨5824170281433,7078732461141,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row61
  norm_num [Piece.Price,point,v61,args61,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one62 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 62 63 := by
  apply Between.one
  have shape : pieces1[62]! = (⟨7078732461141,8603335928835,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row62
  norm_num [Piece.Price,point,v62,args62,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one63 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 63 64 := by
  apply Between.one
  have shape : pieces1[63]! = (⟨8603335928835,10456106378402,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row63
  norm_num [Piece.Price,point,v63,args63,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one64 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 64 65 := by
  apply Between.one
  have shape : pieces1[64]! = (⟨10456106378402,12707680910090,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row64
  norm_num [Piece.Price,point,v64,args64,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one65 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 65 66 := by
  apply Between.one
  have shape : pieces1[65]! = (⟨12707680910090,15443901078616,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row65
  norm_num [Piece.Price,point,v65,args65,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one66 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 66 67 := by
  apply Between.one
  have shape : pieces1[66]! = (⟨15443901078616,18769085612938,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row66
  norm_num [Piece.Price,point,v66,args66,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one67 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 67 68 := by
  apply Between.one
  have shape : pieces1[67]! = (⟨18769085612938,22810007580578,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row67
  norm_num [Piece.Price,point,v67,args67,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one68 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 68 69 := by
  apply Between.one
  have shape : pieces1[68]! = (⟨22810007580578,27720727626340,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row68
  norm_num [Piece.Price,point,v68,args68,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one69 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 69 70 := by
  apply Between.one
  have shape : pieces1[69]! = (⟨27720727626340,33688467553261,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row69
  norm_num [Piece.Price,point,v69,args69,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one70 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 70 71 := by
  apply Between.one
  have shape : pieces1[70]! = (⟨33688467553261,40940748176770,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row70
  norm_num [Piece.Price,point,v70,args70,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one71 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 71 72 := by
  apply Between.one
  have shape : pieces1[71]! = (⟨40940748176770,49754063583642,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row71
  norm_num [Piece.Price,point,v71,args71,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one72 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 72 73 := by
  apply Between.one
  have shape : pieces1[72]! = (⟨49754063583642,60464422502902,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row72
  norm_num [Piece.Price,point,v72,args72,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 61 73 := (Between.join (Between.join (Between.join one61 (Between.join one62 one63)) (Between.join one64 (Between.join one65 one66))) (Between.join (Between.join one67 (Between.join one68 one69)) (Between.join one70 (Between.join one71 one72))))
end ProfileG1R61N12

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x7 : RangeOK 140631867398 141672054790 :=
  checked dataBatch06x7 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x8 : RangeOK 141672054790 142712242182 :=
  checked dataBatch06x8 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x9 : RangeOK 142712242182 143752429574 :=
  checked dataBatch06x9 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x10 : RangeOK 143752429574 144792616966 :=
  checked dataBatch06x10 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x11 : RangeOK 144792616966 145832804358 :=
  checked dataBatch06x11 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch06x12 : RangeOK 145832804358 146872991750 :=
  checked dataBatch06x12 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
