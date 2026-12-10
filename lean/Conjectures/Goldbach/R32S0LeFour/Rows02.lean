import Conjectures.Goldbach.R32S0LeFour.Batch17
import Conjectures.Goldbach.R32S0LeFour.Rows01

/- Certificate data and proofs adapted from elliotglazer/ternary-goldbach
   at 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott.
   Changed the table representation, source layout and command limits. -/

open GoldbachEnergy GoldbachEnergy.Profile ScaledGrid

namespace ProfileG1R73N12
theorem scalar73 : (profilePriceExpr 1 false).real (fun i => val (v73 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked73 184 (by decide +kernel) _ ProfileTape1positive.formula cap73
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row73 : profilePrice (val (v73 0)) (val (v73 1)) (val (v73 2)) (val (v73 3)) 4047962620 1 (val (v73 5)) (val (v73 6)) (val (v73 7)) (val (v73 8)) ≤ 0.315 := by
  have h := scalar73
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v73,args73,val,scale]
theorem scalar74 : (profilePriceExpr 1 false).real (fun i => val (v74 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked74 184 (by decide +kernel) _ ProfileTape1positive.formula cap74
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row74 : profilePrice (val (v74 0)) (val (v74 1)) (val (v74 2)) (val (v74 3)) 4047962620 1 (val (v74 5)) (val (v74 6)) (val (v74 7)) (val (v74 8)) ≤ 0.315 := by
  have h := scalar74
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v74,args74,val,scale]
theorem scalar75 : (profilePriceExpr 1 false).real (fun i => val (v75 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked75 184 (by decide +kernel) _ ProfileTape1positive.formula cap75
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row75 : profilePrice (val (v75 0)) (val (v75 1)) (val (v75 2)) (val (v75 3)) 4047962620 1 (val (v75 5)) (val (v75 6)) (val (v75 7)) (val (v75 8)) ≤ 0.315 := by
  have h := scalar75
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v75,args75,val,scale]
theorem scalar76 : (profilePriceExpr 1 false).real (fun i => val (v76 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked76 184 (by decide +kernel) _ ProfileTape1positive.formula cap76
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row76 : profilePrice (val (v76 0)) (val (v76 1)) (val (v76 2)) (val (v76 3)) 4047962620 1 (val (v76 5)) (val (v76 6)) (val (v76 7)) (val (v76 8)) ≤ 0.315 := by
  have h := scalar76
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v76,args76,val,scale]
theorem scalar77 : (profilePriceExpr 1 false).real (fun i => val (v77 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked77 184 (by decide +kernel) _ ProfileTape1positive.formula cap77
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row77 : profilePrice (val (v77 0)) (val (v77 1)) (val (v77 2)) (val (v77 3)) 4047962620 1 (val (v77 5)) (val (v77 6)) (val (v77 7)) (val (v77 8)) ≤ 0.315 := by
  have h := scalar77
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v77,args77,val,scale]
theorem scalar78 : (profilePriceExpr 1 false).real (fun i => val (v78 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked78 184 (by decide +kernel) _ ProfileTape1positive.formula cap78
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row78 : profilePrice (val (v78 0)) (val (v78 1)) (val (v78 2)) (val (v78 3)) 4047962620 1 (val (v78 5)) (val (v78 6)) (val (v78 7)) (val (v78 8)) ≤ 0.315 := by
  have h := scalar78
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v78,args78,val,scale]
theorem scalar79 : (profilePriceExpr 1 false).real (fun i => val (v79 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked79 184 (by decide +kernel) _ ProfileTape1positive.formula cap79
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row79 : profilePrice (val (v79 0)) (val (v79 1)) (val (v79 2)) (val (v79 3)) 4047962620 1 (val (v79 5)) (val (v79 6)) (val (v79 7)) (val (v79 8)) ≤ 0.315 := by
  have h := scalar79
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v79,args79,val,scale]
theorem scalar80 : (profilePriceExpr 1 false).real (fun i => val (v80 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked80 184 (by decide +kernel) _ ProfileTape1positive.formula cap80
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row80 : profilePrice (val (v80 0)) (val (v80 1)) (val (v80 2)) (val (v80 3)) 4047962620 1 (val (v80 5)) (val (v80 6)) (val (v80 7)) (val (v80 8)) ≤ 0.315 := by
  have h := scalar80
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v80,args80,val,scale]
theorem scalar81 : (profilePriceExpr 1 false).real (fun i => val (v81 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked81 184 (by decide +kernel) _ ProfileTape1positive.formula cap81
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row81 : profilePrice (val (v81 0)) (val (v81 1)) (val (v81 2)) (val (v81 3)) 4047962620 1 (val (v81 5)) (val (v81 6)) (val (v81 7)) (val (v81 8)) ≤ 0.315 := by
  have h := scalar81
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v81,args81,val,scale]
theorem scalar82 : (profilePriceExpr 1 false).real (fun i => val (v82 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked82 184 (by decide +kernel) _ ProfileTape1positive.formula cap82
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row82 : profilePrice (val (v82 0)) (val (v82 1)) (val (v82 2)) (val (v82 3)) 4047962620 1 (val (v82 5)) (val (v82 6)) (val (v82 7)) (val (v82 8)) ≤ 0.315 := by
  have h := scalar82
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v82,args82,val,scale]
theorem scalar83 : (profilePriceExpr 1 false).real (fun i => val (v83 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked83 184 (by decide +kernel) _ ProfileTape1positive.formula cap83
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row83 : profilePrice (val (v83 0)) (val (v83 1)) (val (v83 2)) (val (v83 3)) 4047962620 1 (val (v83 5)) (val (v83 6)) (val (v83 7)) (val (v83 8)) ≤ 0.315 := by
  have h := scalar83
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v83,args83,val,scale]
theorem scalar84 : (profilePriceExpr 1 false).real (fun i => val (v84 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked84 184 (by decide +kernel) _ ProfileTape1positive.formula cap84
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row84 : profilePrice (val (v84 0)) (val (v84 1)) (val (v84 2)) (val (v84 3)) 4047962620 1 (val (v84 5)) (val (v84 6)) (val (v84 7)) (val (v84 8)) ≤ 0.315 := by
  have h := scalar84
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v84,args84,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one73 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 73 74 := by
  apply Between.one
  have shape : pieces1[73]! = (⟨60464422502902,73480158679773,8,8,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row73
  norm_num [Piece.Price,point,v73,args73,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one74 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 74 75 := by
  apply Between.one
  have shape : pieces1[74]! = (⟨73480158679773,81003689291346,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row74
  norm_num [Piece.Price,point,v74,args74,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one75 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 75 76 := by
  apply Between.one
  have shape : pieces1[75]! = (⟨81003689291346,89297498649703,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row75
  norm_num [Piece.Price,point,v75,args75,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one76 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 76 77 := by
  apply Between.one
  have shape : pieces1[76]! = (⟨89297498649703,98440449908111,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row76
  norm_num [Piece.Price,point,v76,args76,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one77 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 77 78 := by
  apply Between.one
  have shape : pieces1[77]! = (⟨98440449908111,108519480435792,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row77
  norm_num [Piece.Price,point,v77,args77,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one78 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 78 79 := by
  apply Between.one
  have shape : pieces1[78]! = (⟨108519480435792,119630428477265,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row78
  norm_num [Piece.Price,point,v78,args78,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one79 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 79 80 := by
  apply Between.one
  have shape : pieces1[79]! = (⟨119630428477265,131878944447258,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row79
  norm_num [Piece.Price,point,v79,args79,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one80 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 80 81 := by
  apply Between.one
  have shape : pieces1[80]! = (⟨131878944447258,145381495526352,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row80
  norm_num [Piece.Price,point,v80,args80,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one81 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 81 82 := by
  apply Between.one
  have shape : pieces1[81]! = (⟨145381495526352,160266473109777,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row81
  norm_num [Piece.Price,point,v81,args81,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one82 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 82 83 := by
  apply Between.one
  have shape : pieces1[82]! = (⟨160266473109777,176675413639695,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row82
  norm_num [Piece.Price,point,v82,args82,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one83 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 83 84 := by
  apply Between.one
  have shape : pieces1[83]! = (⟨176675413639695,194764344429502,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row83
  norm_num [Piece.Price,point,v83,args83,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one84 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 84 85 := by
  apply Between.one
  have shape : pieces1[84]! = (⟨194764344429502,214705267277131,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row84
  norm_num [Piece.Price,point,v84,args84,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 73 85 := (Between.join (Between.join (Between.join one73 (Between.join one74 one75)) (Between.join one76 (Between.join one77 one78))) (Between.join (Between.join one79 (Between.join one80 one81)) (Between.join one82 (Between.join one83 one84))))
end ProfileG1R73N12

namespace ProfileG1R85N12
theorem scalar85 : (profilePriceExpr 1 false).real (fun i => val (v85 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked85 184 (by decide +kernel) _ ProfileTape1positive.formula cap85
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row85 : profilePrice (val (v85 0)) (val (v85 1)) (val (v85 2)) (val (v85 3)) 4047962620 1 (val (v85 5)) (val (v85 6)) (val (v85 7)) (val (v85 8)) ≤ 0.315 := by
  have h := scalar85
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v85,args85,val,scale]
theorem scalar86 : (profilePriceExpr 1 false).real (fun i => val (v86 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked86 184 (by decide +kernel) _ ProfileTape1positive.formula cap86
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row86 : profilePrice (val (v86 0)) (val (v86 1)) (val (v86 2)) (val (v86 3)) 4047962620 1 (val (v86 5)) (val (v86 6)) (val (v86 7)) (val (v86 8)) ≤ 0.315 := by
  have h := scalar86
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v86,args86,val,scale]
theorem scalar87 : (profilePriceExpr 1 false).real (fun i => val (v87 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked87 184 (by decide +kernel) _ ProfileTape1positive.formula cap87
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row87 : profilePrice (val (v87 0)) (val (v87 1)) (val (v87 2)) (val (v87 3)) 4047962620 1 (val (v87 5)) (val (v87 6)) (val (v87 7)) (val (v87 8)) ≤ 0.315 := by
  have h := scalar87
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v87,args87,val,scale]
theorem scalar88 : (profilePriceExpr 1 false).real (fun i => val (v88 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked88 184 (by decide +kernel) _ ProfileTape1positive.formula cap88
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row88 : profilePrice (val (v88 0)) (val (v88 1)) (val (v88 2)) (val (v88 3)) 4047962620 1 (val (v88 5)) (val (v88 6)) (val (v88 7)) (val (v88 8)) ≤ 0.315 := by
  have h := scalar88
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v88,args88,val,scale]
theorem scalar89 : (profilePriceExpr 1 false).real (fun i => val (v89 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked89 184 (by decide +kernel) _ ProfileTape1positive.formula cap89
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row89 : profilePrice (val (v89 0)) (val (v89 1)) (val (v89 2)) (val (v89 3)) 4047962620 1 (val (v89 5)) (val (v89 6)) (val (v89 7)) (val (v89 8)) ≤ 0.315 := by
  have h := scalar89
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v89,args89,val,scale]
theorem scalar90 : (profilePriceExpr 1 false).real (fun i => val (v90 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked90 184 (by decide +kernel) _ ProfileTape1positive.formula cap90
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row90 : profilePrice (val (v90 0)) (val (v90 1)) (val (v90 2)) (val (v90 3)) 4047962620 1 (val (v90 5)) (val (v90 6)) (val (v90 7)) (val (v90 8)) ≤ 0.315 := by
  have h := scalar90
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v90,args90,val,scale]
theorem scalar91 : (profilePriceExpr 1 false).real (fun i => val (v91 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked91 184 (by decide +kernel) _ ProfileTape1positive.formula cap91
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row91 : profilePrice (val (v91 0)) (val (v91 1)) (val (v91 2)) (val (v91 3)) 4047962620 1 (val (v91 5)) (val (v91 6)) (val (v91 7)) (val (v91 8)) ≤ 0.315 := by
  have h := scalar91
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v91,args91,val,scale]
theorem scalar92 : (profilePriceExpr 1 false).real (fun i => val (v92 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked92 184 (by decide +kernel) _ ProfileTape1positive.formula cap92
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row92 : profilePrice (val (v92 0)) (val (v92 1)) (val (v92 2)) (val (v92 3)) 4047962620 1 (val (v92 5)) (val (v92 6)) (val (v92 7)) (val (v92 8)) ≤ 0.315 := by
  have h := scalar92
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v92,args92,val,scale]
theorem scalar93 : (profilePriceExpr 1 false).real (fun i => val (v93 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked93 184 (by decide +kernel) _ ProfileTape1positive.formula cap93
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row93 : profilePrice (val (v93 0)) (val (v93 1)) (val (v93 2)) (val (v93 3)) 4047962620 1 (val (v93 5)) (val (v93 6)) (val (v93 7)) (val (v93 8)) ≤ 0.315 := by
  have h := scalar93
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v93,args93,val,scale]
theorem scalar94 : (profilePriceExpr 1 false).real (fun i => val (v94 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked94 184 (by decide +kernel) _ ProfileTape1positive.formula cap94
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row94 : profilePrice (val (v94 0)) (val (v94 1)) (val (v94 2)) (val (v94 3)) 4047962620 1 (val (v94 5)) (val (v94 6)) (val (v94 7)) (val (v94 8)) ≤ 0.315 := by
  have h := scalar94
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v94,args94,val,scale]
theorem scalar95 : (profilePriceExpr 1 false).real (fun i => val (v95 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked95 184 (by decide +kernel) _ ProfileTape1positive.formula cap95
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row95 : profilePrice (val (v95 0)) (val (v95 1)) (val (v95 2)) (val (v95 3)) 4047962620 1 (val (v95 5)) (val (v95 6)) (val (v95 7)) (val (v95 8)) ≤ 0.315 := by
  have h := scalar95
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v95,args95,val,scale]
theorem scalar96 : (profilePriceExpr 1 false).real (fun i => val (v96 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked96 184 (by decide +kernel) _ ProfileTape1positive.formula cap96
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row96 : profilePrice (val (v96 0)) (val (v96 1)) (val (v96 2)) (val (v96 3)) 4047962620 1 (val (v96 5)) (val (v96 6)) (val (v96 7)) (val (v96 8)) ≤ 0.315 := by
  have h := scalar96
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v96,args96,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one85 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 85 86 := by
  apply Between.one
  have shape : pieces1[85]! = (⟨214705267277131,236687793974573,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row85
  norm_num [Piece.Price,point,v85,args85,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one86 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 86 87 := by
  apply Between.one
  have shape : pieces1[86]! = (⟨236687793974573,260920949265133,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row86
  norm_num [Piece.Price,point,v86,args86,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one87 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 87 88 := by
  apply Between.one
  have shape : pieces1[87]! = (⟨260920949265133,287635158392186,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row87
  norm_num [Piece.Price,point,v87,args87,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one88 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 88 89 := by
  apply Between.one
  have shape : pieces1[88]! = (⟨287635158392186,317084438138347,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row88
  norm_num [Piece.Price,point,v88,args88,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one89 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 89 90 := by
  apply Between.one
  have shape : pieces1[89]! = (⟨317084438138347,349548812188989,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row89
  norm_num [Piece.Price,point,v89,args89,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one90 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 90 91 := by
  apply Between.one
  have shape : pieces1[90]! = (⟨349548812188989,385336973786974,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row90
  norm_num [Piece.Price,point,v90,args90,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one91 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 91 92 := by
  apply Between.one
  have shape : pieces1[91]! = (⟨385336973786974,424789220996966,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row91
  norm_num [Piece.Price,point,v91,args91,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one92 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 92 93 := by
  apply Between.one
  have shape : pieces1[92]! = (⟨424789220996966,468280692489761,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row92
  norm_num [Piece.Price,point,v92,args92,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one93 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 93 94 := by
  apply Between.one
  have shape : pieces1[93]! = (⟨468280692489761,516224934614696,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row93
  norm_num [Piece.Price,point,v93,args93,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one94 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 94 95 := by
  apply Between.one
  have shape : pieces1[94]! = (⟨516224934614696,569077833678252,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row94
  norm_num [Piece.Price,point,v94,args94,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one95 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 95 96 := by
  apply Between.one
  have shape : pieces1[95]! = (⟨569077833678252,627341950819648,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row95
  norm_num [Piece.Price,point,v95,args95,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one96 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 96 97 := by
  apply Between.one
  have shape : pieces1[96]! = (⟨627341950819648,691571300702310,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row96
  norm_num [Piece.Price,point,v96,args96,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 85 97 := (Between.join (Between.join (Between.join one85 (Between.join one86 one87)) (Between.join one88 (Between.join one89 one90))) (Between.join (Between.join one91 (Between.join one92 one93)) (Between.join one94 (Between.join one95 one96))))
end ProfileG1R85N12

namespace ProfileG1R97N5
theorem scalar97 : (profilePriceExpr 1 false).real (fun i => val (v97 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked97 184 (by decide +kernel) _ ProfileTape1positive.formula cap97
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row97 : profilePrice (val (v97 0)) (val (v97 1)) (val (v97 2)) (val (v97 3)) 4047962620 1 (val (v97 5)) (val (v97 6)) (val (v97 7)) (val (v97 8)) ≤ 0.315 := by
  have h := scalar97
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v97,args97,val,scale]
theorem scalar98 : (profilePriceExpr 1 false).real (fun i => val (v98 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked98 184 (by decide +kernel) _ ProfileTape1positive.formula cap98
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row98 : profilePrice (val (v98 0)) (val (v98 1)) (val (v98 2)) (val (v98 3)) 4047962620 1 (val (v98 5)) (val (v98 6)) (val (v98 7)) (val (v98 8)) ≤ 0.315 := by
  have h := scalar98
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v98,args98,val,scale]
theorem scalar99 : (profilePriceExpr 1 false).real (fun i => val (v99 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked99 184 (by decide +kernel) _ ProfileTape1positive.formula cap99
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row99 : profilePrice (val (v99 0)) (val (v99 1)) (val (v99 2)) (val (v99 3)) 4047962620 1 (val (v99 5)) (val (v99 6)) (val (v99 7)) (val (v99 8)) ≤ 0.315 := by
  have h := scalar99
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v99,args99,val,scale]
theorem scalar100 : (profilePriceExpr 1 false).real (fun i => val (v100 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked100 184 (by decide +kernel) _ ProfileTape1positive.formula cap100
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row100 : profilePrice (val (v100 0)) (val (v100 1)) (val (v100 2)) (val (v100 3)) 4047962620 1 (val (v100 5)) (val (v100 6)) (val (v100 7)) (val (v100 8)) ≤ 0.315 := by
  have h := scalar100
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v100,args100,val,scale]
theorem scalar101 : (profilePriceExpr 1 false).real (fun i => val (v101 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked101 184 (by decide +kernel) _ ProfileTape1positive.formula cap101
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row101 : profilePrice (val (v101 0)) (val (v101 1)) (val (v101 2)) (val (v101 3)) 4047962620 1 (val (v101 5)) (val (v101 6)) (val (v101 7)) (val (v101 8)) ≤ 0.315 := by
  have h := scalar101
  rw [profilePriceExpr_real _ 1 4047962620 _] at h
  · exact h
  all_goals norm_num [v101,args101,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one97 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 97 98 := by
  apply Between.one
  have shape : pieces1[97]! = (⟨691571300702310,762376619460303,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row97
  norm_num [Piece.Price,point,v97,args97,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one98 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 98 99 := by
  apply Between.one
  have shape : pieces1[98]! = (⟨762376619460303,840431171990875,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row98
  norm_num [Piece.Price,point,v98,args98,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one99 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 99 100 := by
  apply Between.one
  have shape : pieces1[99]! = (⟨840431171990875,926477153812830,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row99
  norm_num [Piece.Price,point,v99,args99,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one100 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 100 101 := by
  apply Between.one
  have shape : pieces1[100]! = (⟨926477153812830,1021332748363888,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row100
  norm_num [Piece.Price,point,v100,args100,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one101 : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 101 102 := by
  apply Between.one
  have shape : pieces1[101]! = (⟨1021332748363888,1125899906842624,4,7,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row101
  norm_num [Piece.Price,point,v101,args101,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 44.44 46.052 30 100000000 4047962620) pieces1 97 102 := (Between.join (Between.join one97 one98) (Between.join one99 (Between.join one100 one101)))
end ProfileG1R97N5

namespace ProfileGroup1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem rows : PriceRows 44.44 46.052 30 100000000 4047962620 pieces1 := Between.all (n:=102) (by decide +kernel) (Between.join (Between.join (Between.join ProfileG1R0N12.interval ProfileG1R12N1.interval) (Between.join ProfileG1R13N12.interval (Between.join ProfileG1R25N12.interval ProfileG1R37N12.interval))) (Between.join (Between.join ProfileG1R49N12.interval ProfileG1R61N12.interval) (Between.join ProfileG1R73N12.interval (Between.join ProfileG1R85N12.interval ProfileG1R97N5.interval))))
end ProfileGroup1

namespace ProfileG2R0N12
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one0 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 0 1 := by
  apply Between.one
  have shape : pieces2[0]! = (⟨0,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one1 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 1 2 := by
  apply Between.one
  have shape : pieces2[1]! = (⟨16135465114,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one2 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 2 3 := by
  apply Between.one
  have shape : pieces2[2]! = (⟨92889141385,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one3 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 3 4 := by
  apply Between.one
  have shape : pieces2[3]! = (⟨207665127256,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one4 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 4 5 := by
  apply Between.one
  have shape : pieces2[4]! = (⟨457993387174,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one5 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 5 6 := by
  apply Between.one
  have shape : pieces2[5]! = (⟨1003963323632,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one6 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 6 7 := by
  apply Between.one
  have shape : pieces2[6]! = (⟨2194732482556,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one7 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 7 8 := by
  apply Between.one
  have shape : pieces2[7]! = (⟨4791819052997,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one8 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 8 9 := by
  apply Between.one
  have shape : pieces2[8]! = (⟨10456106378402,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one9 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 9 10 := by
  apply Between.one
  have shape : pieces2[9]! = (⟨22810007580578,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one10 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 10 11 := by
  apply Between.one
  have shape : pieces2[10]! = (⟨49754063583642,108519480435792,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one11 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 11 12 := by
  apply Between.one
  have shape : pieces2[11]! = (⟨108519480435792,236687793974573,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 0 12 := (Between.join (Between.join (Between.join one0 (Between.join one1 one2)) (Between.join one3 (Between.join one4 one5))) (Between.join (Between.join one6 (Between.join one7 one8)) (Between.join one9 (Between.join one10 one11))))
end ProfileG2R0N12

namespace ProfileG2R12N2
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
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one12 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 12 13 := by
  apply Between.one
  have shape : pieces2[12]! = (⟨236687793974573,516224934614696,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one13 : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 13 14 := by
  apply Between.one
  have shape : pieces2[13]! = (⟨516224934614696,1125899906842624,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 1 100000000) pieces2 12 14 := (Between.join one12 one13)
end ProfileG2R12N2

namespace ProfileGroup2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem rows : PriceRows 46.05 56 70 1 100000000 pieces2 := Between.all (n:=14) (by decide +kernel) (Between.join ProfileG2R0N12.interval ProfileG2R12N2.interval)
end ProfileGroup2

namespace ProfileG3R0N12
theorem scalar0 : (profilePriceExpr 2 true).real (fun i => val (v0 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked0 215 (by decide +kernel) _ ProfileTape2touching.formula cap0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row0 : profilePrice (val (v0 0)) (val (v0 1)) (val (v0 2)) (val (v0 3)) 48189030400 2 (val (v0 5)) (val (v0 6)) (val (v0 7)) (val (v0 8)) ≤ 0.315 := by
  have h := scalar0
  rw [profilePriceExpr_real _ 2 48189030400 _] at h
  · exact h
  all_goals norm_num [v0,args0,val,scale]
theorem scalar1 : (profilePriceExpr 8 false).real (fun i => val (v1 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked1 410 (by decide +kernel) _ ProfileTape8positive.formula cap1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row1 : profilePrice (val (v1 0)) (val (v1 1)) (val (v1 2)) (val (v1 3)) 48189030400 8 (val (v1 5)) (val (v1 6)) (val (v1 7)) (val (v1 8)) ≤ 0.315 := by
  have h := scalar1
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v1,args1,val,scale]
theorem scalar2 : (profilePriceExpr 8 false).real (fun i => val (v2 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked2 410 (by decide +kernel) _ ProfileTape8positive.formula cap2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row2 : profilePrice (val (v2 0)) (val (v2 1)) (val (v2 2)) (val (v2 3)) 48189030400 8 (val (v2 5)) (val (v2 6)) (val (v2 7)) (val (v2 8)) ≤ 0.315 := by
  have h := scalar2
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v2,args2,val,scale]
theorem scalar3 : (profilePriceExpr 8 false).real (fun i => val (v3 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked3 410 (by decide +kernel) _ ProfileTape8positive.formula cap3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row3 : profilePrice (val (v3 0)) (val (v3 1)) (val (v3 2)) (val (v3 3)) 48189030400 8 (val (v3 5)) (val (v3 6)) (val (v3 7)) (val (v3 8)) ≤ 0.315 := by
  have h := scalar3
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v3,args3,val,scale]
theorem scalar4 : (profilePriceExpr 16 false).real (fun i => val (v4 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked4 656 (by decide +kernel) _ ProfileTape16positive.formula cap4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row4 : profilePrice (val (v4 0)) (val (v4 1)) (val (v4 2)) (val (v4 3)) 48189030400 16 (val (v4 5)) (val (v4 6)) (val (v4 7)) (val (v4 8)) ≤ 0.315 := by
  have h := scalar4
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v4,args4,val,scale]
theorem scalar5 : (profilePriceExpr 8 false).real (fun i => val (v5 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked5 410 (by decide +kernel) _ ProfileTape8positive.formula cap5
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row5 : profilePrice (val (v5 0)) (val (v5 1)) (val (v5 2)) (val (v5 3)) 48189030400 8 (val (v5 5)) (val (v5 6)) (val (v5 7)) (val (v5 8)) ≤ 0.315 := by
  have h := scalar5
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v5,args5,val,scale]
theorem scalar6 : (profilePriceExpr 8 false).real (fun i => val (v6 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked6 410 (by decide +kernel) _ ProfileTape8positive.formula cap6
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row6 : profilePrice (val (v6 0)) (val (v6 1)) (val (v6 2)) (val (v6 3)) 48189030400 8 (val (v6 5)) (val (v6 6)) (val (v6 7)) (val (v6 8)) ≤ 0.315 := by
  have h := scalar6
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v6,args6,val,scale]
theorem scalar7 : (profilePriceExpr 8 false).real (fun i => val (v7 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked7 410 (by decide +kernel) _ ProfileTape8positive.formula cap7
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row7 : profilePrice (val (v7 0)) (val (v7 1)) (val (v7 2)) (val (v7 3)) 48189030400 8 (val (v7 5)) (val (v7 6)) (val (v7 7)) (val (v7 8)) ≤ 0.315 := by
  have h := scalar7
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v7,args7,val,scale]
theorem scalar8 : (profilePriceExpr 8 false).real (fun i => val (v8 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked8 410 (by decide +kernel) _ ProfileTape8positive.formula cap8
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row8 : profilePrice (val (v8 0)) (val (v8 1)) (val (v8 2)) (val (v8 3)) 48189030400 8 (val (v8 5)) (val (v8 6)) (val (v8 7)) (val (v8 8)) ≤ 0.315 := by
  have h := scalar8
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v8,args8,val,scale]
theorem scalar9 : (profilePriceExpr 8 false).real (fun i => val (v9 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked9 410 (by decide +kernel) _ ProfileTape8positive.formula cap9
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row9 : profilePrice (val (v9 0)) (val (v9 1)) (val (v9 2)) (val (v9 3)) 48189030400 8 (val (v9 5)) (val (v9 6)) (val (v9 7)) (val (v9 8)) ≤ 0.315 := by
  have h := scalar9
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v9,args9,val,scale]
theorem scalar10 : (profilePriceExpr 16 false).real (fun i => val (v10 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked10 656 (by decide +kernel) _ ProfileTape16positive.formula cap10
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row10 : profilePrice (val (v10 0)) (val (v10 1)) (val (v10 2)) (val (v10 3)) 48189030400 16 (val (v10 5)) (val (v10 6)) (val (v10 7)) (val (v10 8)) ≤ 0.315 := by
  have h := scalar10
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v10,args10,val,scale]
theorem scalar11 : (profilePriceExpr 16 false).real (fun i => val (v11 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked11 656 (by decide +kernel) _ ProfileTape16positive.formula cap11
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row11 : profilePrice (val (v11 0)) (val (v11 1)) (val (v11 2)) (val (v11 3)) 48189030400 16 (val (v11 5)) (val (v11 6)) (val (v11 7)) (val (v11 8)) ≤ 0.315 := by
  have h := scalar11
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v11,args11,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one0 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 0 1 := by
  apply Between.one
  have shape : pieces3[0]! = (⟨0,105947395,2,5,2⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row0
  norm_num [Piece.Price,point,v0,args0,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one1 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 1 2 := by
  apply Between.one
  have shape : pieces3[1]! = (⟨105947395,214508281,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row1
  norm_num [Piece.Price,point,v1,args1,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one2 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 2 3 := by
  apply Between.one
  have shape : pieces3[2]! = (⟨214508281,269788867,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row2
  norm_num [Piece.Price,point,v2,args2,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one3 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 3 4 := by
  apply Between.one
  have shape : pieces3[3]! = (⟨269788867,325747125,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row3
  norm_num [Piece.Price,point,v3,args3,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one4 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 4 5 := by
  apply Between.one
  have shape : pieces3[4]! = (⟨325747125,382391361,6,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row4
  norm_num [Piece.Price,point,v4,args4,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one5 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 5 6 := by
  apply Between.one
  have shape : pieces3[5]! = (⟨382391361,410973345,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row5
  norm_num [Piece.Price,point,v5,args5,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one6 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 6 7 := by
  apply Between.one
  have shape : pieces3[6]! = (⟨410973345,439729987,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row6
  norm_num [Piece.Price,point,v6,args6,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one7 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 7 8 := by
  apply Between.one
  have shape : pieces3[7]! = (⟨439729987,468662350,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row7
  norm_num [Piece.Price,point,v7,args7,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one8 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 8 9 := by
  apply Between.one
  have shape : pieces3[8]! = (⟨468662350,497771511,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row8
  norm_num [Piece.Price,point,v8,args8,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one9 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 9 10 := by
  apply Between.one
  have shape : pieces3[9]! = (⟨497771511,527058550,2,5,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row9
  norm_num [Piece.Price,point,v9,args9,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one10 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 10 11 := by
  apply Between.one
  have shape : pieces3[10]! = (⟨527058550,556524554,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row10
  norm_num [Piece.Price,point,v10,args10,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one11 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 11 12 := by
  apply Between.one
  have shape : pieces3[11]! = (⟨556524554,586170615,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row11
  norm_num [Piece.Price,point,v11,args11,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 0 12 := (Between.join (Between.join (Between.join one0 (Between.join one1 one2)) (Between.join one3 (Between.join one4 one5))) (Between.join (Between.join one6 (Between.join one7 one8)) (Between.join one9 (Between.join one10 one11))))
end ProfileG3R0N12

namespace ProfileG3R12N9
theorem scalar12 : (profilePriceExpr 16 false).real (fun i => val (v12 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked12 656 (by decide +kernel) _ ProfileTape16positive.formula cap12
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row12 : profilePrice (val (v12 0)) (val (v12 1)) (val (v12 2)) (val (v12 3)) 48189030400 16 (val (v12 5)) (val (v12 6)) (val (v12 7)) (val (v12 8)) ≤ 0.315 := by
  have h := scalar12
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v12,args12,val,scale]
theorem scalar13 : (profilePriceExpr 16 false).real (fun i => val (v13 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked13 656 (by decide +kernel) _ ProfileTape16positive.formula cap13
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row13 : profilePrice (val (v13 0)) (val (v13 1)) (val (v13 2)) (val (v13 3)) 48189030400 16 (val (v13 5)) (val (v13 6)) (val (v13 7)) (val (v13 8)) ≤ 0.315 := by
  have h := scalar13
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v13,args13,val,scale]
theorem scalar14 : (profilePriceExpr 16 false).real (fun i => val (v14 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked14 656 (by decide +kernel) _ ProfileTape16positive.formula cap14
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row14 : profilePrice (val (v14 0)) (val (v14 1)) (val (v14 2)) (val (v14 3)) 48189030400 16 (val (v14 5)) (val (v14 6)) (val (v14 7)) (val (v14 8)) ≤ 0.315 := by
  have h := scalar14
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v14,args14,val,scale]
theorem scalar15 : (profilePriceExpr 16 false).real (fun i => val (v15 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked15 656 (by decide +kernel) _ ProfileTape16positive.formula cap15
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row15 : profilePrice (val (v15 0)) (val (v15 1)) (val (v15 2)) (val (v15 3)) 48189030400 16 (val (v15 5)) (val (v15 6)) (val (v15 7)) (val (v15 8)) ≤ 0.315 := by
  have h := scalar15
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v15,args15,val,scale]
theorem scalar16 : (profilePriceExpr 16 false).real (fun i => val (v16 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked16 656 (by decide +kernel) _ ProfileTape16positive.formula cap16
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row16 : profilePrice (val (v16 0)) (val (v16 1)) (val (v16 2)) (val (v16 3)) 48189030400 16 (val (v16 5)) (val (v16 6)) (val (v16 7)) (val (v16 8)) ≤ 0.315 := by
  have h := scalar16
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v16,args16,val,scale]
theorem scalar17 : (profilePriceExpr 16 false).real (fun i => val (v17 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked17 656 (by decide +kernel) _ ProfileTape16positive.formula cap17
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row17 : profilePrice (val (v17 0)) (val (v17 1)) (val (v17 2)) (val (v17 3)) 48189030400 16 (val (v17 5)) (val (v17 6)) (val (v17 7)) (val (v17 8)) ≤ 0.315 := by
  have h := scalar17
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v17,args17,val,scale]
theorem scalar18 : (profilePriceExpr 16 false).real (fun i => val (v18 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked18 656 (by decide +kernel) _ ProfileTape16positive.formula cap18
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row18 : profilePrice (val (v18 0)) (val (v18 1)) (val (v18 2)) (val (v18 3)) 48189030400 16 (val (v18 5)) (val (v18 6)) (val (v18 7)) (val (v18 8)) ≤ 0.315 := by
  have h := scalar18
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v18,args18,val,scale]
theorem scalar19 : (profilePriceExpr 16 false).real (fun i => val (v19 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked19 656 (by decide +kernel) _ ProfileTape16positive.formula cap19
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row19 : profilePrice (val (v19 0)) (val (v19 1)) (val (v19 2)) (val (v19 3)) 48189030400 16 (val (v19 5)) (val (v19 6)) (val (v19 7)) (val (v19 8)) ≤ 0.315 := by
  have h := scalar19
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v19,args19,val,scale]
theorem scalar20 : (profilePriceExpr 16 false).real (fun i => val (v20 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked20 656 (by decide +kernel) _ ProfileTape16positive.formula cap20
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row20 : profilePrice (val (v20 0)) (val (v20 1)) (val (v20 2)) (val (v20 3)) 48189030400 16 (val (v20 5)) (val (v20 6)) (val (v20 7)) (val (v20 8)) ≤ 0.315 := by
  have h := scalar20
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v20,args20,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one12 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 12 13 := by
  apply Between.one
  have shape : pieces3[12]! = (⟨586170615,615997836,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row12
  norm_num [Piece.Price,point,v12,args12,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one13 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 13 14 := by
  apply Between.one
  have shape : pieces3[13]! = (⟨615997836,646007322,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row13
  norm_num [Piece.Price,point,v13,args13,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one14 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 14 15 := by
  apply Between.one
  have shape : pieces3[14]! = (⟨646007322,676200188,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row14
  norm_num [Piece.Price,point,v14,args14,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one15 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 15 16 := by
  apply Between.one
  have shape : pieces3[15]! = (⟨676200188,706577552,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row15
  norm_num [Piece.Price,point,v15,args15,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one16 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 16 17 := by
  apply Between.one
  have shape : pieces3[16]! = (⟨706577552,737140545,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row16
  norm_num [Piece.Price,point,v16,args16,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one17 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 17 18 := by
  apply Between.one
  have shape : pieces3[17]! = (⟨737140545,767890299,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row17
  norm_num [Piece.Price,point,v17,args17,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one18 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 18 19 := by
  apply Between.one
  have shape : pieces3[18]! = (⟨767890299,798827956,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row18
  norm_num [Piece.Price,point,v18,args18,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one19 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 19 20 := by
  apply Between.one
  have shape : pieces3[19]! = (⟨798827956,829954663,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row19
  norm_num [Piece.Price,point,v19,args19,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one20 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 20 21 := by
  apply Between.one
  have shape : pieces3[20]! = (⟨829954663,861271578,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row20
  norm_num [Piece.Price,point,v20,args20,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 12 21 := (Between.join (Between.join (Between.join one12 one13) (Between.join one14 one15)) (Between.join (Between.join one16 one17) (Between.join one18 (Between.join one19 one20))))
end ProfileG3R12N9

namespace ProfileG3R21N1
theorem scalar21 : (profilePriceExpr 16 false).real (fun i => val (v21 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked21 656 (by decide +kernel) _ ProfileTape16positive.formula cap21
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row21 : profilePrice (val (v21 0)) (val (v21 1)) (val (v21 2)) (val (v21 3)) 48189030400 16 (val (v21 5)) (val (v21 6)) (val (v21 7)) (val (v21 8)) ≤ 0.315 := by
  have h := scalar21
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v21,args21,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one21 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 21 22 := by
  apply Between.one
  have shape : pieces3[21]! = (⟨861271578,892779861,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row21
  norm_num [Piece.Price,point,v21,args21,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 21 22 := one21
end ProfileG3R21N1

namespace ProfileG3R22N1
theorem scalar22 : (profilePriceExpr 16 false).real (fun i => val (v22 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked22 656 (by decide +kernel) _ ProfileTape16positive.formula cap22
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row22 : profilePrice (val (v22 0)) (val (v22 1)) (val (v22 2)) (val (v22 3)) 48189030400 16 (val (v22 5)) (val (v22 6)) (val (v22 7)) (val (v22 8)) ≤ 0.315 := by
  have h := scalar22
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v22,args22,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one22 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 22 23 := by
  apply Between.one
  have shape : pieces3[22]! = (⟨892779861,924480682,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row22
  norm_num [Piece.Price,point,v22,args22,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 22 23 := one22
end ProfileG3R22N1

namespace ProfileG3R23N12
theorem scalar23 : (profilePriceExpr 16 false).real (fun i => val (v23 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked23 656 (by decide +kernel) _ ProfileTape16positive.formula cap23
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row23 : profilePrice (val (v23 0)) (val (v23 1)) (val (v23 2)) (val (v23 3)) 48189030400 16 (val (v23 5)) (val (v23 6)) (val (v23 7)) (val (v23 8)) ≤ 0.315 := by
  have h := scalar23
  rw [profilePriceExpr_real _ 16 48189030400 _] at h
  · exact h
  all_goals norm_num [v23,args23,val,scale]
theorem scalar24 : (profilePriceExpr 8 false).real (fun i => val (v24 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked24 410 (by decide +kernel) _ ProfileTape8positive.formula cap24
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row24 : profilePrice (val (v24 0)) (val (v24 1)) (val (v24 2)) (val (v24 3)) 48189030400 8 (val (v24 5)) (val (v24 6)) (val (v24 7)) (val (v24 8)) ≤ 0.315 := by
  have h := scalar24
  rw [profilePriceExpr_real _ 8 48189030400 _] at h
  · exact h
  all_goals norm_num [v24,args24,val,scale]
theorem scalar25 : (profilePriceExpr 4 false).real (fun i => val (v25 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked25 286 (by decide +kernel) _ ProfileTape4positive.formula cap25
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row25 : profilePrice (val (v25 0)) (val (v25 1)) (val (v25 2)) (val (v25 3)) 48189030400 4 (val (v25 5)) (val (v25 6)) (val (v25 7)) (val (v25 8)) ≤ 0.315 := by
  have h := scalar25
  rw [profilePriceExpr_real _ 4 48189030400 _] at h
  · exact h
  all_goals norm_num [v25,args25,val,scale]
theorem scalar26 : (profilePriceExpr 4 false).real (fun i => val (v26 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked26 286 (by decide +kernel) _ ProfileTape4positive.formula cap26
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row26 : profilePrice (val (v26 0)) (val (v26 1)) (val (v26 2)) (val (v26 3)) 48189030400 4 (val (v26 5)) (val (v26 6)) (val (v26 7)) (val (v26 8)) ≤ 0.315 := by
  have h := scalar26
  rw [profilePriceExpr_real _ 4 48189030400 _] at h
  · exact h
  all_goals norm_num [v26,args26,val,scale]
theorem scalar27 : (profilePriceExpr 4 false).real (fun i => val (v27 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked27 286 (by decide +kernel) _ ProfileTape4positive.formula cap27
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row27 : profilePrice (val (v27 0)) (val (v27 1)) (val (v27 2)) (val (v27 3)) 48189030400 4 (val (v27 5)) (val (v27 6)) (val (v27 7)) (val (v27 8)) ≤ 0.315 := by
  have h := scalar27
  rw [profilePriceExpr_real _ 4 48189030400 _] at h
  · exact h
  all_goals norm_num [v27,args27,val,scale]
theorem scalar28 : (profilePriceExpr 4 false).real (fun i => val (v28 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked28 286 (by decide +kernel) _ ProfileTape4positive.formula cap28
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row28 : profilePrice (val (v28 0)) (val (v28 1)) (val (v28 2)) (val (v28 3)) 48189030400 4 (val (v28 5)) (val (v28 6)) (val (v28 7)) (val (v28 8)) ≤ 0.315 := by
  have h := scalar28
  rw [profilePriceExpr_real _ 4 48189030400 _] at h
  · exact h
  all_goals norm_num [v28,args28,val,scale]
theorem scalar29 : (profilePriceExpr 4 false).real (fun i => val (v29 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked29 286 (by decide +kernel) _ ProfileTape4positive.formula cap29
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row29 : profilePrice (val (v29 0)) (val (v29 1)) (val (v29 2)) (val (v29 3)) 48189030400 4 (val (v29 5)) (val (v29 6)) (val (v29 7)) (val (v29 8)) ≤ 0.315 := by
  have h := scalar29
  rw [profilePriceExpr_real _ 4 48189030400 _] at h
  · exact h
  all_goals norm_num [v29,args29,val,scale]
theorem scalar30 : (profilePriceExpr 1 false).real (fun i => val (v30 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked30 184 (by decide +kernel) _ ProfileTape1positive.formula cap30
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row30 : profilePrice (val (v30 0)) (val (v30 1)) (val (v30 2)) (val (v30 3)) 48189030400 1 (val (v30 5)) (val (v30 6)) (val (v30 7)) (val (v30 8)) ≤ 0.315 := by
  have h := scalar30
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v30,args30,val,scale]
theorem scalar31 : (profilePriceExpr 1 false).real (fun i => val (v31 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked31 184 (by decide +kernel) _ ProfileTape1positive.formula cap31
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row31 : profilePrice (val (v31 0)) (val (v31 1)) (val (v31 2)) (val (v31 3)) 48189030400 1 (val (v31 5)) (val (v31 6)) (val (v31 7)) (val (v31 8)) ≤ 0.315 := by
  have h := scalar31
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v31,args31,val,scale]
theorem scalar32 : (profilePriceExpr 1 false).real (fun i => val (v32 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked32 184 (by decide +kernel) _ ProfileTape1positive.formula cap32
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row32 : profilePrice (val (v32 0)) (val (v32 1)) (val (v32 2)) (val (v32 3)) 48189030400 1 (val (v32 5)) (val (v32 6)) (val (v32 7)) (val (v32 8)) ≤ 0.315 := by
  have h := scalar32
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v32,args32,val,scale]
theorem scalar33 : (profilePriceExpr 1 false).real (fun i => val (v33 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked33 184 (by decide +kernel) _ ProfileTape1positive.formula cap33
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row33 : profilePrice (val (v33 0)) (val (v33 1)) (val (v33 2)) (val (v33 3)) 48189030400 1 (val (v33 5)) (val (v33 6)) (val (v33 7)) (val (v33 8)) ≤ 0.315 := by
  have h := scalar33
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v33,args33,val,scale]
theorem scalar34 : (profilePriceExpr 1 false).real (fun i => val (v34 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked34 184 (by decide +kernel) _ ProfileTape1positive.formula cap34
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row34 : profilePrice (val (v34 0)) (val (v34 1)) (val (v34 2)) (val (v34 3)) 48189030400 1 (val (v34 5)) (val (v34 6)) (val (v34 7)) (val (v34 8)) ≤ 0.315 := by
  have h := scalar34
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v34,args34,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one23 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 23 24 := by
  apply Between.one
  have shape : pieces3[23]! = (⟨924480682,956375216,4,7,16⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row23
  norm_num [Piece.Price,point,v23,args23,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one24 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 24 25 := by
  apply Between.one
  have shape : pieces3[24]! = (⟨956375216,988464649,4,7,8⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row24
  norm_num [Piece.Price,point,v24,args24,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one25 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 25 26 := by
  apply Between.one
  have shape : pieces3[25]! = (⟨988464649,1020750171,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row25
  norm_num [Piece.Price,point,v25,args25,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one26 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 26 27 := by
  apply Between.one
  have shape : pieces3[26]! = (⟨1020750171,1053232982,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row26
  norm_num [Piece.Price,point,v26,args26,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one27 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 27 28 := by
  apply Between.one
  have shape : pieces3[27]! = (⟨1053232982,1118795294,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row27
  norm_num [Piece.Price,point,v27,args27,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one28 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 28 29 := by
  apply Between.one
  have shape : pieces3[28]! = (⟨1118795294,1185161320,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row28
  norm_num [Piece.Price,point,v28,args28,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one29 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 29 30 := by
  apply Between.one
  have shape : pieces3[29]! = (⟨1185161320,1320344039,4,7,4⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row29
  norm_num [Piece.Price,point,v29,args29,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one30 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 30 31 := by
  apply Between.one
  have shape : pieces3[30]! = (⟨1320344039,1458861420,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row30
  norm_num [Piece.Price,point,v30,args30,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one31 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 31 32 := by
  apply Between.one
  have shape : pieces3[31]! = (⟨1458861420,1746231225,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row31
  norm_num [Piece.Price,point,v31,args31,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one32 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 32 33 := by
  apply Between.one
  have shape : pieces3[32]! = (⟨1746231225,2047953458,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row32
  norm_num [Piece.Price,point,v32,args32,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one33 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 33 34 := by
  apply Between.one
  have shape : pieces3[33]! = (⟨2047953458,3413250864,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row33
  norm_num [Piece.Price,point,v33,args33,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one34 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 34 35 := by
  apply Between.one
  have shape : pieces3[34]! = (⟨3413250864,5072425032,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row34
  norm_num [Piece.Price,point,v34,args34,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 23 35 := (Between.join (Between.join (Between.join one23 (Between.join one24 one25)) (Between.join one26 (Between.join one27 one28))) (Between.join (Between.join one29 (Between.join one30 one31)) (Between.join one32 (Between.join one33 one34))))
end ProfileG3R23N12

namespace ProfileG3R35N12
theorem scalar35 : (profilePriceExpr 1 false).real (fun i => val (v35 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked35 184 (by decide +kernel) _ ProfileTape1positive.formula cap35
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row35 : profilePrice (val (v35 0)) (val (v35 1)) (val (v35 2)) (val (v35 3)) 48189030400 1 (val (v35 5)) (val (v35 6)) (val (v35 7)) (val (v35 8)) ≤ 0.315 := by
  have h := scalar35
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v35,args35,val,scale]
theorem scalar36 : (profilePriceExpr 1 false).real (fun i => val (v36 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked36 184 (by decide +kernel) _ ProfileTape1positive.formula cap36
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row36 : profilePrice (val (v36 0)) (val (v36 1)) (val (v36 2)) (val (v36 3)) 48189030400 1 (val (v36 5)) (val (v36 6)) (val (v36 7)) (val (v36 8)) ≤ 0.315 := by
  have h := scalar36
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v36,args36,val,scale]
theorem scalar37 : (profilePriceExpr 1 false).real (fun i => val (v37 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked37 184 (by decide +kernel) _ ProfileTape1positive.formula cap37
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row37 : profilePrice (val (v37 0)) (val (v37 1)) (val (v37 2)) (val (v37 3)) 48189030400 1 (val (v37 5)) (val (v37 6)) (val (v37 7)) (val (v37 8)) ≤ 0.315 := by
  have h := scalar37
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v37,args37,val,scale]
theorem scalar38 : (profilePriceExpr 1 false).real (fun i => val (v38 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked38 184 (by decide +kernel) _ ProfileTape1positive.formula cap38
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row38 : profilePrice (val (v38 0)) (val (v38 1)) (val (v38 2)) (val (v38 3)) 48189030400 1 (val (v38 5)) (val (v38 6)) (val (v38 7)) (val (v38 8)) ≤ 0.315 := by
  have h := scalar38
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v38,args38,val,scale]
theorem scalar39 : (profilePriceExpr 1 false).real (fun i => val (v39 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked39 184 (by decide +kernel) _ ProfileTape1positive.formula cap39
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row39 : profilePrice (val (v39 0)) (val (v39 1)) (val (v39 2)) (val (v39 3)) 48189030400 1 (val (v39 5)) (val (v39 6)) (val (v39 7)) (val (v39 8)) ≤ 0.315 := by
  have h := scalar39
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v39,args39,val,scale]
theorem scalar40 : (profilePriceExpr 1 false).real (fun i => val (v40 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked40 184 (by decide +kernel) _ ProfileTape1positive.formula cap40
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row40 : profilePrice (val (v40 0)) (val (v40 1)) (val (v40 2)) (val (v40 3)) 48189030400 1 (val (v40 5)) (val (v40 6)) (val (v40 7)) (val (v40 8)) ≤ 0.315 := by
  have h := scalar40
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v40,args40,val,scale]
theorem scalar41 : (profilePriceExpr 1 false).real (fun i => val (v41 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked41 184 (by decide +kernel) _ ProfileTape1positive.formula cap41
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row41 : profilePrice (val (v41 0)) (val (v41 1)) (val (v41 2)) (val (v41 3)) 48189030400 1 (val (v41 5)) (val (v41 6)) (val (v41 7)) (val (v41 8)) ≤ 0.315 := by
  have h := scalar41
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v41,args41,val,scale]
theorem scalar42 : (profilePriceExpr 1 false).real (fun i => val (v42 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked42 184 (by decide +kernel) _ ProfileTape1positive.formula cap42
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row42 : profilePrice (val (v42 0)) (val (v42 1)) (val (v42 2)) (val (v42 3)) 48189030400 1 (val (v42 5)) (val (v42 6)) (val (v42 7)) (val (v42 8)) ≤ 0.315 := by
  have h := scalar42
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v42,args42,val,scale]
theorem scalar43 : (profilePriceExpr 1 false).real (fun i => val (v43 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked43 184 (by decide +kernel) _ ProfileTape1positive.formula cap43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row43 : profilePrice (val (v43 0)) (val (v43 1)) (val (v43 2)) (val (v43 3)) 48189030400 1 (val (v43 5)) (val (v43 6)) (val (v43 7)) (val (v43 8)) ≤ 0.315 := by
  have h := scalar43
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v43,args43,val,scale]
theorem scalar44 : (profilePriceExpr 1 false).real (fun i => val (v44 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked44 184 (by decide +kernel) _ ProfileTape1positive.formula cap44
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row44 : profilePrice (val (v44 0)) (val (v44 1)) (val (v44 2)) (val (v44 3)) 48189030400 1 (val (v44 5)) (val (v44 6)) (val (v44 7)) (val (v44 8)) ≤ 0.315 := by
  have h := scalar44
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v44,args44,val,scale]
theorem scalar45 : (profilePriceExpr 1 false).real (fun i => val (v45 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked45 184 (by decide +kernel) _ ProfileTape1positive.formula cap45
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row45 : profilePrice (val (v45 0)) (val (v45 1)) (val (v45 2)) (val (v45 3)) 48189030400 1 (val (v45 5)) (val (v45 6)) (val (v45 7)) (val (v45 8)) ≤ 0.315 := by
  have h := scalar45
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v45,args45,val,scale]
theorem scalar46 : (profilePriceExpr 1 false).real (fun i => val (v46 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked46 184 (by decide +kernel) _ ProfileTape1positive.formula cap46
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row46 : profilePrice (val (v46 0)) (val (v46 1)) (val (v46 2)) (val (v46 3)) 48189030400 1 (val (v46 5)) (val (v46 6)) (val (v46 7)) (val (v46 8)) ≤ 0.315 := by
  have h := scalar46
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v46,args46,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one35 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 35 36 := by
  apply Between.one
  have shape : pieces3[35]! = (⟨5072425032,9539044263,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row35
  norm_num [Piece.Price,point,v35,args35,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one36 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 36 37 := by
  apply Between.one
  have shape : pieces3[36]! = (⟨9539044263,16135465114,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row36
  norm_num [Piece.Price,point,v36,args36,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one37 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 37 38 := by
  apply Between.one
  have shape : pieces3[37]! = (⟨16135465114,40264132377,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row37
  norm_num [Piece.Price,point,v37,args37,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one38 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 38 39 := by
  apply Between.one
  have shape : pieces3[38]! = (⟨40264132377,92889141385,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row38
  norm_num [Piece.Price,point,v38,args38,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one39 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 39 40 := by
  apply Between.one
  have shape : pieces3[39]! = (⟨92889141385,207665127256,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row39
  norm_num [Piece.Price,point,v39,args39,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one40 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 40 41 := by
  apply Between.one
  have shape : pieces3[40]! = (⟨207665127256,457993387174,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row40
  norm_num [Piece.Price,point,v40,args40,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one41 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 41 42 := by
  apply Between.one
  have shape : pieces3[41]! = (⟨457993387174,1003963323632,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row41
  norm_num [Piece.Price,point,v41,args41,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one42 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 42 43 := by
  apply Between.one
  have shape : pieces3[42]! = (⟨1003963323632,2194732482556,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row42
  norm_num [Piece.Price,point,v42,args42,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one43 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 43 44 := by
  apply Between.one
  have shape : pieces3[43]! = (⟨2194732482556,4791819052997,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row43
  norm_num [Piece.Price,point,v43,args43,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one44 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 44 45 := by
  apply Between.one
  have shape : pieces3[44]! = (⟨4791819052997,10456106378402,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row44
  norm_num [Piece.Price,point,v44,args44,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one45 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 45 46 := by
  apply Between.one
  have shape : pieces3[45]! = (⟨10456106378402,22810007580578,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row45
  norm_num [Piece.Price,point,v45,args45,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one46 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 46 47 := by
  apply Between.one
  have shape : pieces3[46]! = (⟨22810007580578,49754063583642,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row46
  norm_num [Piece.Price,point,v46,args46,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 35 47 := (Between.join (Between.join (Between.join one35 (Between.join one36 one37)) (Between.join one38 (Between.join one39 one40))) (Between.join (Between.join one41 (Between.join one42 one43)) (Between.join one44 (Between.join one45 one46))))
end ProfileG3R35N12

namespace ProfileG3R47N4
theorem scalar47 : (profilePriceExpr 1 false).real (fun i => val (v47 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked47 184 (by decide +kernel) _ ProfileTape1positive.formula cap47
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row47 : profilePrice (val (v47 0)) (val (v47 1)) (val (v47 2)) (val (v47 3)) 48189030400 1 (val (v47 5)) (val (v47 6)) (val (v47 7)) (val (v47 8)) ≤ 0.315 := by
  have h := scalar47
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v47,args47,val,scale]
theorem scalar48 : (profilePriceExpr 1 false).real (fun i => val (v48 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked48 184 (by decide +kernel) _ ProfileTape1positive.formula cap48
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row48 : profilePrice (val (v48 0)) (val (v48 1)) (val (v48 2)) (val (v48 3)) 48189030400 1 (val (v48 5)) (val (v48 6)) (val (v48 7)) (val (v48 8)) ≤ 0.315 := by
  have h := scalar48
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v48,args48,val,scale]
theorem scalar49 : (profilePriceExpr 1 false).real (fun i => val (v49 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked49 184 (by decide +kernel) _ ProfileTape1positive.formula cap49
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row49 : profilePrice (val (v49 0)) (val (v49 1)) (val (v49 2)) (val (v49 3)) 48189030400 1 (val (v49 5)) (val (v49 6)) (val (v49 7)) (val (v49 8)) ≤ 0.315 := by
  have h := scalar49
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v49,args49,val,scale]
theorem scalar50 : (profilePriceExpr 1 false).real (fun i => val (v50 i)) ≤ 0.315 :=
  direct_upper expOK atanOK checked50 184 (by decide +kernel) _ ProfileTape1positive.formula cap50
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem row50 : profilePrice (val (v50 0)) (val (v50 1)) (val (v50 2)) (val (v50 3)) 48189030400 1 (val (v50 5)) (val (v50 6)) (val (v50 7)) (val (v50 8)) ≤ 0.315 := by
  have h := scalar50
  rw [profilePriceExpr_real _ 1 48189030400 _] at h
  · exact h
  all_goals norm_num [v50,args50,val,scale]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one47 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 47 48 := by
  apply Between.one
  have shape : pieces3[47]! = (⟨49754063583642,108519480435792,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row47
  norm_num [Piece.Price,point,v47,args47,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one48 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 48 49 := by
  apply Between.one
  have shape : pieces3[48]! = (⟨108519480435792,236687793974573,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row48
  norm_num [Piece.Price,point,v48,args48,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one49 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 49 50 := by
  apply Between.one
  have shape : pieces3[49]! = (⟨236687793974573,516224934614696,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row49
  norm_num [Piece.Price,point,v49,args49,val,scale] at h ⊢ <;> exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem one50 : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 50 51 := by
  apply Between.one
  have shape : pieces3[50]! = (⟨516224934614696,1125899906842624,2,5,1⟩ : Piece) := by decide +kernel
  rw [shape]
  have h := row50
  norm_num [Piece.Price,point,v50,args50,val,scale] at h ⊢ <;> exact h
theorem interval : Between (Piece.Price 46.05 56 70 100000000 48189030400) pieces3 47 51 := (Between.join (Between.join one47 one48) (Between.join one49 one50))
end ProfileG3R47N4

namespace ProfileGroup3
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem rows : PriceRows 46.05 56 70 100000000 48189030400 pieces3 := Between.all (n:=51) (by decide +kernel) (Between.join (Between.join ProfileG3R0N12.interval (Between.join ProfileG3R12N9.interval ProfileG3R21N1.interval)) (Between.join (Between.join ProfileG3R22N1.interval ProfileG3R23N12.interval) (Between.join ProfileG3R35N12.interval ProfileG3R47N4.interval)))
end ProfileGroup3

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x13 : RangeOK 363199463430 364239650822 :=
  checked dataBatch17x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x14 : RangeOK 364239650822 365279838214 :=
  checked dataBatch17x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x15 : RangeOK 365279838214 366320025606 :=
  checked dataBatch17x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x16 : RangeOK 366320025606 367360212998 :=
  checked dataBatch17x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x17 : RangeOK 367360212998 368400400390 :=
  checked dataBatch17x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch17x18 : RangeOK 368400400390 369343070214 :=
  checked dataBatch17x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
