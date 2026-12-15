import Conjectures.Erdos.Oai14Beal.TacticPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
namespace OAI.NumberTheory.Beal.Tactic.PackedRing.EdwardsIdentities
noncomputable section

def hintsOfList {n : Nat} (rows : List (Option (List Int))) : Hints n :=
  fun k => (rows.getD k none).map fun row i => row.getD i.val 0

def varsOfList {R : Type*} [CommRing R] (n : Nat) (xs : List R) : Fin n → R :=
  fun i => xs.getD i.val 0


def d0 : Expr 2 := .var ⟨0, by decide⟩
def d1 : Expr 2 := .var ⟨1, by decide⟩
def d2 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d0 11) d1) (.mul (.mul (.num 11) (.pow d0 6)) (.pow d1 6))) (.mul d0 (.pow d1 11)))
def d3 : Expr 2 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d0 20) (.mul (.mul (.num 228) (.pow d0 15)) (.pow d1 5))) (.mul (.mul (.num 494) (.pow d0 10)) (.pow d1 10))) (.mul (.mul (.num 228) (.pow d0 5)) (.pow d1 15))) (.pow d1 20))
def d4 : Expr 2 := .mul (.num 2985984) (.sub (.add (.add (.add (.sub (.neg (.pow d0 30)) (.mul (.mul (.num 522) (.pow d0 25)) (.pow d1 5))) (.mul (.mul (.num 10005) (.pow d0 20)) (.pow d1 10))) (.mul (.mul (.num 10005) (.pow d0 10)) (.pow d1 20))) (.mul (.mul (.num 522) (.pow d0 5)) (.pow d1 25))) (.pow d1 30))
def d5 : Expr 2 := .add (.add (.pow d2 5) (.pow d3 3)) (.pow d4 2)
def d6 : Expr 2 := .num 0
def d7 : Expr 3 := .var ⟨0, by decide⟩
def d8 : Expr 3 := .var ⟨1, by decide⟩
def d9 : Expr 3 := .var ⟨2, by decide⟩
def d10 : Expr 3 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.mul d7 d8) 11) (.mul d7 d9)) (.mul (.mul (.num 11) (.pow (.mul d7 d8) 6)) (.pow (.mul d7 d9) 6))) (.mul (.mul d7 d8) (.pow (.mul d7 d9) 11)))
def d11 : Expr 3 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d8 11) d9) (.mul (.mul (.num 11) (.pow d8 6)) (.pow d9 6))) (.mul d8 (.pow d9 11)))
def d12 : Expr 3 := .mul (.pow d7 12) d11
def d13 : Expr 3 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow (.mul d7 d8) 20) (.mul (.mul (.num 228) (.pow (.mul d7 d8) 15)) (.pow (.mul d7 d9) 5))) (.mul (.mul (.num 494) (.pow (.mul d7 d8) 10)) (.pow (.mul d7 d9) 10))) (.mul (.mul (.num 228) (.pow (.mul d7 d8) 5)) (.pow (.mul d7 d9) 15))) (.pow (.mul d7 d9) 20))
def d14 : Expr 3 := .mul (.pow d7 20) (.mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d8 20) (.mul (.mul (.num 228) (.pow d8 15)) (.pow d9 5))) (.mul (.mul (.num 494) (.pow d8 10)) (.pow d9 10))) (.mul (.mul (.num 228) (.pow d8 5)) (.pow d9 15))) (.pow d9 20)))
def d15 : Expr 4 := .var ⟨2, by decide⟩
def d16 : Expr 4 := .var ⟨3, by decide⟩
def d17 : Expr 4 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d15 20) (.mul (.mul (.num 228) (.pow d15 15)) (.pow d16 5))) (.mul (.mul (.num 494) (.pow d15 10)) (.pow d16 10))) (.mul (.mul (.num 228) (.pow d15 5)) (.pow d16 15))) (.pow d16 20))
def d18 : Expr 4 := .var ⟨0, by decide⟩
def d19 : Expr 4 := .var ⟨1, by decide⟩
def d20 : Expr 4 := .sub (.mul d15 d18) (.mul d16 d19)
def d21 : Expr 4 := .mul d17 (.pow d20 2)
def d22 : Expr 4 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d15 11) d16) (.mul (.mul (.num 11) (.pow d15 6)) (.pow d16 6))) (.mul d15 (.pow d16 11)))
def d23 : Expr 4 := .mul (.num 10) (.pow d19 2)
def d24 : Expr 4 := .mul (.num 30) (.pow d19 2)
def d25 : Expr 4 := .mul (.mul (.num 2) d19) d18
def d26 : Expr 4 := .mul (.num 30) (.pow d18 2)
def d27 : Expr 4 := .mul (.num 10) (.pow d18 2)
def d28 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d23 (.pow d15 9)) d16) (.mul (.mul d24 (.pow d15 4)) (.pow d16 6))) (.mul d25 (.pow d15 10))) (.mul (.mul (.mul (.mul (.num 72) d19) d18) (.pow d15 5)) (.pow d16 5))) (.mul d25 (.pow d16 10))) (.mul (.mul d26 (.pow d15 6)) (.pow d16 4))) (.mul (.mul d27 d15) (.pow d16 9)))
def d29 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d19) (.pow d15 10)) d16) (.mul (.mul (.mul (.num 66) d19) (.pow d15 5)) (.pow d16 6))) (.mul d19 (.pow d16 11))) (.mul d18 (.pow d15 11))) (.mul (.mul (.mul (.num 66) d18) (.pow d15 6)) (.pow d16 5))) (.mul (.mul (.mul (.num 11) d18) d15) (.pow d16 10)))
def d30 : Expr 4 := .sub (.mul d22 d28) (.pow d29 2)
def d31 : Expr 4 := .mul (.num 2985984) (.sub (.add (.add (.add (.sub (.neg (.pow d15 30)) (.mul (.mul (.num 522) (.pow d15 25)) (.pow d16 5))) (.mul (.mul (.num 10005) (.pow d15 20)) (.pow d16 10))) (.mul (.mul (.num 10005) (.pow d15 10)) (.pow d16 20))) (.mul (.mul (.num 522) (.pow d15 5)) (.pow d16 25))) (.pow d16 30))
def d32 : Expr 4 := .mul (.num 2) (.mul (.pow d20 3) d31)
def d33 : Expr 4 := .mul (.num 9) (.pow d19 3)
def d34 : Expr 4 := .mul (.num 12) (.pow d19 3)
def d35 : Expr 4 := .sub (.add (.add (.add (.add (.mul (.mul d33 (.pow d15 8)) d16) (.mul (.mul d34 (.pow d15 3)) (.pow d16 6))) (.mul (.mul (.mul (.num 3) (.pow d19 2)) d18) (.pow d15 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d19 2)) d18) (.pow d15 4)) (.pow d16 5))) (.mul (.mul (.mul (.mul (.num 54) d19) (.pow d18 2)) (.pow d15 5)) (.pow d16 4))) (.mul (.mul (.mul (.num 3) d19) (.pow d18 2)) (.pow d16 9))
def d36 : Expr 4 := .mul (.num 12) (.pow d18 3)
def d37 : Expr 4 := .mul (.num 9) (.pow d18 3)
def d38 : Expr 4 := .sub (.mul d22 (.mul (.neg (.num 144)) (.sub (.add d35 (.mul (.mul d36 (.pow d15 6)) (.pow d16 3))) (.mul (.mul d37 d15) (.pow d16 8))))) (.mul d29 d28)
def d39 : Expr 4 := .sub (.mul d22 d38) (.mul (.mul (.num 2) d29) d21)
def d40 : Expr 4 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d18 4)) (.pow d15 7)) d16) (.mul (.mul (.mul (.num 4) (.pow d18 4)) (.pow d15 2)) (.pow d16 6))) (.mul (.mul (.mul (.num 4) (.pow d18 3)) d19) (.pow d15 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d18 3)) d19) (.pow d15 3)) (.pow d16 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d18 2)) (.pow d19 2)) (.pow d15 4)) (.pow d16 4))
def d41 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d18) (.pow d15 10)) d16) (.mul (.mul (.mul (.num 66) d18) (.pow d15 5)) (.pow d16 6))) (.mul d18 (.pow d16 11))) (.mul d19 (.pow d15 11))) (.mul (.mul (.mul (.num 66) d19) (.pow d15 6)) (.pow d16 5))) (.mul (.mul (.mul (.num 11) d19) d15) (.pow d16 10)))
def d42 : Expr 4 := .sub (.add (.add (.add (.add (.mul (.mul d37 (.pow d15 8)) d16) (.mul (.mul d36 (.pow d15 3)) (.pow d16 6))) (.mul (.mul (.mul (.num 3) (.pow d18 2)) d19) (.pow d15 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d18 2)) d19) (.pow d15 4)) (.pow d16 5))) (.mul (.mul (.mul (.mul (.num 54) d18) (.pow d19 2)) (.pow d15 5)) (.pow d16 4))) (.mul (.mul (.mul (.num 3) d18) (.pow d19 2)) (.pow d16 9))
def d43 : Expr 4 := .sub (.mul d22 (.mul (.neg (.num 144)) (.sub (.add (.sub (.add d40 (.mul (.mul (.mul (.mul (.num 32) d18) (.pow d19 3)) (.pow d15 5)) (.pow d16 3))) (.mul (.mul (.mul (.num 4) d18) (.pow d19 3)) (.pow d16 8))) (.mul (.mul (.mul (.num 4) (.pow d19 4)) (.pow d15 6)) (.pow d16 2))) (.mul (.mul (.mul (.num 8) (.pow d19 4)) d15) (.pow d16 7))))) (.mul (.mul (.num 4) d41) (.mul (.neg (.num 144)) (.sub (.add d42 (.mul (.mul d34 (.pow d15 6)) (.pow d16 3))) (.mul (.mul d33 d15) (.pow d16 8)))))
def d44 : Expr 4 := .mul (.mul (.num 2) d18) d19
def d45 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d27 (.pow d15 9)) d16) (.mul (.mul d26 (.pow d15 4)) (.pow d16 6))) (.mul d44 (.pow d15 10))) (.mul (.mul (.mul (.mul (.num 72) d18) d19) (.pow d15 5)) (.pow d16 5))) (.mul d44 (.pow d16 10))) (.mul (.mul d24 (.pow d15 6)) (.pow d16 4))) (.mul (.mul d23 d15) (.pow d16 9)))
def d46 : Expr 4 := .add d43 (.mul (.num 3) (.pow d45 2))
def d47 : Expr 4 := .num 0
def d48 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.mul (.mul (.num 11) (.pow d15 10)) d16) (.mul (.mul (.num 66) (.pow d15 5)) (.pow d16 6))) (.pow d16 11))
def d49 : Expr 4 := .mul (.mul (.num 20736) (.pow d15 4)) (.sub (.sub (.add (.neg (.pow d15 15)) (.mul (.mul (.num 171) (.pow d15 10)) (.pow d16 5))) (.mul (.mul (.num 247) (.pow d15 5)) (.pow d16 10))) (.mul (.num 57) (.pow d16 15)))
def d50 : Expr 4 := .add (.mul d18 d48) (.mul d19 d49)
def d51 : Expr 4 := .mul (.num 144) (.sub (.add (.pow d15 11) (.mul (.mul (.num 66) (.pow d15 6)) (.pow d16 5))) (.mul (.mul (.num 11) d15) (.pow d16 10)))
def d52 : Expr 4 := .mul (.num 20736) (.pow d16 4)
def d53 : Expr 4 := .mul d52 (.add (.add (.add (.mul (.neg (.num 57)) (.pow d15 15)) (.mul (.mul (.num 247) (.pow d15 10)) (.pow d16 5))) (.mul (.mul (.num 171) (.pow d15 5)) (.pow d16 10))) (.pow d16 15))
def d54 : Expr 4 := .add (.mul d18 d51) (.mul d19 d53)
def d55 : Expr 4 := .sub (.mul d15 d50) (.mul d16 d54)
def d56 : Expr 4 := .add (.mul d18 d22) (.mul d19 d17)
def d57 : Expr 4 := .mul d22 d54
def d58 : Expr 4 := .add (.mul d56 d51) (.mul (.mul (.neg d19) d31) d15)
def d59 : Expr 4 := .mul d22 d50
def d60 : Expr 4 := .add (.mul d56 d48) (.mul (.mul (.neg d19) d31) d16)
def d61 : Expr 4 := .mul d17 d54
def d62 : Expr 4 := .add (.mul d56 d53) (.mul (.mul d18 d31) d15)
def d63 : Expr 4 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d16 20) (.mul (.mul (.num 228) (.pow d16 15)) (.pow d15 5))) (.mul (.mul (.num 494) (.pow d16 10)) (.pow d15 10))) (.mul (.mul (.num 228) (.pow d16 5)) (.pow d15 15))) (.pow d15 20))
def d64 : Expr 4 := .mul d52 (.sub (.sub (.add (.neg (.pow d16 15)) (.mul (.mul (.num 171) (.pow d16 10)) (.pow d15 5))) (.mul (.mul (.num 247) (.pow d16 5)) (.pow d15 10))) (.mul (.num 57) (.pow d15 15)))
def d65 : Expr 4 := .mul d63 (.add (.mul d18 (.mul (.neg (.num 144)) (.sub (.add (.mul (.mul (.num 11) (.pow d16 10)) d15) (.mul (.mul (.num 66) (.pow d16 5)) (.pow d15 6))) (.pow d15 11)))) (.mul d19 d64))
def d66 : Expr 4 := .add (.mul (.add (.mul d18 (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d16 11) d15) (.mul (.mul (.num 11) (.pow d16 6)) (.pow d15 6))) (.mul d16 (.pow d15 11))))) (.mul d19 d63)) d64) (.mul (.mul d18 (.mul (.num 2985984) (.sub (.add (.add (.add (.sub (.neg (.pow d16 30)) (.mul (.mul (.num 522) (.pow d16 25)) (.pow d15 5))) (.mul (.mul (.num 10005) (.pow d16 20)) (.pow d15 10))) (.mul (.mul (.num 10005) (.pow d16 10)) (.pow d15 20))) (.mul (.mul (.num 522) (.pow d16 5)) (.pow d15 25))) (.pow d15 30)))) d15)
def d67 : Expr 4 := .mul d22 d18
def d68 : Expr 4 := .add (.mul (.sub (.mul d15 d19) (.mul d16 d18)) d51) (.mul d41 d15)
def d69 : Expr 4 := .add (.mul d20 d48) (.mul d29 d16)
def d70 : Expr 4 := .mul (.mul (.num 2) d17) (.pow d20 2)
def d71 : Expr 4 := .mul d70 d19
def d72 : Expr 4 := .mul (.pow d20 2) d20
def d73 : Expr 4 := .add (.mul (.num 2) (.mul d72 d53)) (.mul d38 d15)
def d74 : Expr 4 := .mul d70 d18
def d75 : Expr 4 := .add (.mul (.num 2) (.mul d72 d49)) (.mul d38 d16)
def d76 : Expr 4 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d18 6)) (.pow d19 5)) d15) (.mul (.pow d18 6) (.pow d15 6))) (.mul (.mul (.mul (.num 42) (.pow d18 5)) d16) (.pow d19 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d18 5)) d16) d19) (.pow d15 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d18 4)) (.pow d16 2)) (.pow d19 2)) (.pow d15 4))
def d77 : Expr 4 := .sub (.add (.add (.add d76 (.mul (.mul (.mul (.mul (.num 400) (.pow d18 3)) (.pow d16 3)) (.pow d19 3)) (.pow d15 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d18 2)) (.pow d16 4)) (.pow d19 4)) (.pow d15 2))) (.mul (.mul (.mul (.mul (.num 36) d18) (.pow d16 5)) (.pow d19 5)) d15)) (.mul (.mul (.mul (.num 42) d18) (.pow d16 5)) (.pow d15 6))
def d78 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add d77 (.mul (.pow d16 6) (.pow d19 6))) (.mul (.mul (.mul (.num 42) (.pow d16 6)) d19) (.pow d15 5)))
def d79 : Expr 4 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d19 6)) (.pow d18 5)) d16) (.mul (.pow d19 6) (.pow d16 6))) (.mul (.mul (.mul (.num 42) (.pow d19 5)) d15) (.pow d18 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d19 5)) d15) d18) (.pow d16 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d19 4)) (.pow d15 2)) (.pow d18 2)) (.pow d16 4))
def d80 : Expr 4 := .sub (.add (.add (.add d79 (.mul (.mul (.mul (.mul (.num 400) (.pow d19 3)) (.pow d15 3)) (.pow d18 3)) (.pow d16 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d19 2)) (.pow d15 4)) (.pow d18 4)) (.pow d16 2))) (.mul (.mul (.mul (.mul (.num 36) d19) (.pow d15 5)) (.pow d18 5)) d16)) (.mul (.mul (.mul (.num 42) d19) (.pow d15 5)) (.pow d16 6))
def d81 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add d80 (.mul (.pow d15 6) (.pow d18 6))) (.mul (.mul (.mul (.num 42) (.pow d15 6)) d18) (.pow d16 5)))
def d82 : Expr 3 := .mul (.pow d7 0) d11
def d83 : Expr 5 := .var ⟨0, by decide⟩
def d84 : Expr 5 := .var ⟨1, by decide⟩
def d85 : Expr 5 := .var ⟨3, by decide⟩
def d86 : Expr 5 := .var ⟨4, by decide⟩
def d87 : Expr 5 := .var ⟨2, by decide⟩
def d88 : Expr 5 := .sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) (.mul d83 d84)) (.pow d85 10)) d86) (.mul (.mul (.mul (.num 66) (.mul d83 d84)) (.pow d85 5)) (.pow d86 6))) (.mul (.mul d83 d84) (.pow d86 11))) (.mul (.mul d83 d87) (.pow d85 11))) (.mul (.mul (.mul (.num 66) (.mul d83 d87)) (.pow d85 6)) (.pow d86 5))) (.mul (.mul (.mul (.num 11) (.mul d83 d87)) d85) (.pow d86 10))
def d89 : Expr 5 := .mul (.neg (.num 144)) d88
def d90 : Expr 5 := .mul d84 (.pow d86 11)
def d91 : Expr 5 := .mul d87 (.pow d85 11)
def d92 : Expr 5 := .mul (.mul (.mul (.num 66) d87) (.pow d85 6)) (.pow d86 5)
def d93 : Expr 5 := .mul (.mul (.mul (.num 11) d87) d85) (.pow d86 10)
def d94 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d84) (.pow d85 10)) d86) (.mul (.mul (.mul (.num 66) d84) (.pow d85 5)) (.pow d86 6))) d90) d91) d92) d93)
def d95 : Expr 5 := .mul (.pow d83 1) d94
def d96 : Expr 5 := .pow (.mul d83 d84) 2
def d97 : Expr 5 := .mul (.mul (.num 2) (.mul d83 d84)) (.mul d83 d87)
def d98 : Expr 5 := .pow (.mul d83 d87) 2
def d99 : Expr 5 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) d96) (.pow d85 9)) d86) (.mul (.mul (.mul (.num 30) d96) (.pow d85 4)) (.pow d86 6))) (.mul d97 (.pow d85 10))) (.mul (.mul (.mul (.mul (.num 72) (.mul d83 d84)) (.mul d83 d87)) (.pow d85 5)) (.pow d86 5))) (.mul d97 (.pow d86 10))) (.mul (.mul (.mul (.num 30) d98) (.pow d85 6)) (.pow d86 4))
def d100 : Expr 5 := .mul (.neg (.num 144)) (.sub d99 (.mul (.mul (.mul (.num 10) d98) d85) (.pow d86 9)))
def d101 : Expr 5 := .mul (.num 10) (.pow d84 2)
def d102 : Expr 5 := .mul (.num 30) (.pow d84 2)
def d103 : Expr 5 := .mul (.mul (.num 2) d84) d87
def d104 : Expr 5 := .mul (.mul (.num 72) d84) d87
def d105 : Expr 5 := .mul (.num 30) (.pow d87 2)
def d106 : Expr 5 := .mul (.mul d105 (.pow d85 6)) (.pow d86 4)
def d107 : Expr 5 := .mul (.num 10) (.pow d87 2)
def d108 : Expr 5 := .mul (.mul d107 d85) (.pow d86 9)
def d109 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d101 (.pow d85 9)) d86) (.mul (.mul d102 (.pow d85 4)) (.pow d86 6))) (.mul d103 (.pow d85 10))) (.mul (.mul d104 (.pow d85 5)) (.pow d86 5))) (.mul d103 (.pow d86 10))) d106) d108)
def d110 : Expr 5 := .mul (.pow d83 2) d109
def d111 : Expr 5 := .pow (.mul d83 d84) 3
def d112 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) d111) (.pow d85 8)) d86) (.mul (.mul (.mul (.num 12) d111) (.pow d85 3)) (.pow d86 6))) (.mul (.mul (.mul (.num 3) d96) (.mul d83 d87)) (.pow d85 9))) (.mul (.mul (.mul (.mul (.num 54) d96) (.mul d83 d87)) (.pow d85 4)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 54) (.mul d83 d84)) d98) (.pow d85 5)) (.pow d86 4))
def d113 : Expr 5 := .pow (.mul d83 d87) 3
def d114 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub d112 (.mul (.mul (.mul (.num 3) (.mul d83 d84)) d98) (.pow d86 9))) (.mul (.mul (.mul (.num 12) d113) (.pow d85 6)) (.pow d86 3))) (.mul (.mul (.mul (.num 9) d113) d85) (.pow d86 8)))
def d115 : Expr 5 := .mul (.num 9) (.pow d84 3)
def d116 : Expr 5 := .mul (.num 12) (.pow d84 3)
def d117 : Expr 5 := .mul (.num 3) (.pow d84 2)
def d118 : Expr 5 := .mul (.num 54) (.pow d84 2)
def d119 : Expr 5 := .mul (.mul (.num 54) d84) (.pow d87 2)
def d120 : Expr 5 := .mul (.mul (.num 3) d84) (.pow d87 2)
def d121 : Expr 5 := .mul (.num 12) (.pow d87 3)
def d122 : Expr 5 := .mul (.mul d121 (.pow d85 6)) (.pow d86 3)
def d123 : Expr 5 := .mul (.num 9) (.pow d87 3)
def d124 : Expr 5 := .mul (.mul d123 d85) (.pow d86 8)
def d125 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d115 (.pow d85 8)) d86) (.mul (.mul d116 (.pow d85 3)) (.pow d86 6))) (.mul (.mul d117 d87) (.pow d85 9))) (.mul (.mul (.mul d118 d87) (.pow d85 4)) (.pow d86 5))) (.mul (.mul d119 (.pow d85 5)) (.pow d86 4))) (.mul d120 (.pow d86 9))) d122) d124)
def d126 : Expr 5 := .mul (.pow d83 3) d125
def d127 : Expr 5 := .pow (.mul d83 d84) 4
def d128 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) d127) (.pow d85 7)) d86) (.mul (.mul (.mul (.num 4) d127) (.pow d85 2)) (.pow d86 6))) (.mul (.mul (.mul (.num 4) d111) (.mul d83 d87)) (.pow d85 8))) (.mul (.mul (.mul (.mul (.num 32) d111) (.mul d83 d87)) (.pow d85 3)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 60) d96) d98) (.pow d85 4)) (.pow d86 4))
def d129 : Expr 5 := .pow (.mul d83 d87) 4
def d130 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d128 (.mul (.mul (.mul (.mul (.num 32) (.mul d83 d84)) d113) (.pow d85 5)) (.pow d86 3))) (.mul (.mul (.mul (.num 4) (.mul d83 d84)) d113) (.pow d86 8))) (.mul (.mul (.mul (.num 4) d129) (.pow d85 6)) (.pow d86 2))) (.mul (.mul (.mul (.num 8) d129) d85) (.pow d86 7)))
def d131 : Expr 5 := .mul (.num 8) (.pow d84 4)
def d132 : Expr 5 := .mul (.num 4) (.pow d84 4)
def d133 : Expr 5 := .mul (.num 4) (.pow d84 3)
def d134 : Expr 5 := .mul (.num 32) (.pow d84 3)
def d135 : Expr 5 := .mul (.num 60) (.pow d84 2)
def d136 : Expr 5 := .mul d135 (.pow d87 2)
def d137 : Expr 5 := .mul (.mul (.num 32) d84) (.pow d87 3)
def d138 : Expr 5 := .mul (.mul (.num 4) d84) (.pow d87 3)
def d139 : Expr 5 := .mul (.num 4) (.pow d87 4)
def d140 : Expr 5 := .mul (.mul d139 (.pow d85 6)) (.pow d86 2)
def d141 : Expr 5 := .mul (.num 8) (.pow d87 4)
def d142 : Expr 5 := .mul (.mul d141 d85) (.pow d86 7)
def d143 : Expr 5 := .sub (.add (.sub (.add (.add (.add (.add (.add (.mul (.mul d131 (.pow d85 7)) d86) (.mul (.mul d132 (.pow d85 2)) (.pow d86 6))) (.mul (.mul d133 d87) (.pow d85 8))) (.mul (.mul (.mul d134 d87) (.pow d85 3)) (.pow d86 5))) (.mul (.mul d136 (.pow d85 4)) (.pow d86 4))) (.mul (.mul d137 (.pow d85 5)) (.pow d86 3))) (.mul d138 (.pow d86 8))) d140) d142
def d144 : Expr 5 := .mul (.neg (.num 144)) d143
def d145 : Expr 5 := .mul (.pow d83 4) d144
def d146 : Expr 5 := .pow (.mul d83 d84) 5
def d147 : Expr 5 := .add (.add (.add (.add (.add (.mul (.mul (.mul (.num 7) d146) (.pow d85 6)) d86) (.mul (.mul d146 d85) (.pow d86 6))) (.mul (.mul (.mul (.num 5) d127) (.mul d83 d87)) (.pow d85 7))) (.mul (.mul (.mul (.mul (.num 15) d127) (.mul d83 d87)) (.pow d85 2)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 50) d111) d98) (.pow d85 3)) (.pow d86 4))) (.mul (.mul (.mul (.mul (.num 50) d96) d113) (.pow d85 4)) (.pow d86 3))
def d148 : Expr 5 := .pow (.mul d83 d87) 5
def d149 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d147 (.mul (.mul (.mul (.mul (.num 15) (.mul d83 d84)) d129) (.pow d85 5)) (.pow d86 2))) (.mul (.mul (.mul (.num 5) (.mul d83 d84)) d129) (.pow d86 7))) (.mul (.mul d148 (.pow d85 6)) d86)) (.mul (.mul (.mul (.num 7) d148) d85) (.pow d86 6)))
def d150 : Expr 5 := .mul (.num 7) (.pow d84 5)
def d151 : Expr 5 := .mul (.num 5) (.pow d84 4)
def d152 : Expr 5 := .mul (.num 15) (.pow d84 4)
def d153 : Expr 5 := .mul (.num 50) (.pow d84 3)
def d154 : Expr 5 := .mul d153 (.pow d87 2)
def d155 : Expr 5 := .mul (.num 50) (.pow d84 2)
def d156 : Expr 5 := .mul d155 (.pow d87 3)
def d157 : Expr 5 := .mul (.mul (.num 15) d84) (.pow d87 4)
def d158 : Expr 5 := .add (.add (.add (.add (.add (.add (.mul (.mul d150 (.pow d85 6)) d86) (.mul (.mul (.pow d84 5) d85) (.pow d86 6))) (.mul (.mul d151 d87) (.pow d85 7))) (.mul (.mul (.mul d152 d87) (.pow d85 2)) (.pow d86 5))) (.mul (.mul d154 (.pow d85 3)) (.pow d86 4))) (.mul (.mul d156 (.pow d85 4)) (.pow d86 3))) (.mul (.mul d157 (.pow d85 5)) (.pow d86 2))
def d159 : Expr 5 := .mul (.mul (.num 5) d84) (.pow d87 4)
def d160 : Expr 5 := .mul (.mul (.pow d87 5) (.pow d85 6)) d86
def d161 : Expr 5 := .mul (.num 7) (.pow d87 5)
def d162 : Expr 5 := .mul (.mul d161 d85) (.pow d86 6)
def d163 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub d158 (.mul d159 (.pow d86 7))) d160) d162)
def d164 : Expr 5 := .mul (.pow d83 5) d163
def d165 : Expr 5 := .pow (.mul d83 d84) 6
def d166 : Expr 5 := .pow (.mul d83 d86) 2
def d167 : Expr 5 := .pow (.mul d83 d86) 3
def d168 : Expr 5 := .add (.add (.add (.add (.add (.mul (.mul (.mul (.num 42) d165) (.pow d87 5)) d85) (.mul d165 (.pow d85 6))) (.mul (.mul (.mul (.num 42) d146) (.mul d83 d86)) (.pow d87 6))) (.mul (.mul (.mul (.mul (.num 36) d146) (.mul d83 d86)) d87) (.pow d85 5))) (.mul (.mul (.mul (.mul (.num 225) d127) d166) (.pow d87 2)) (.pow d85 4))) (.mul (.mul (.mul (.mul (.num 400) d111) d167) (.pow d87 3)) (.pow d85 3))
def d169 : Expr 5 := .pow (.mul d83 d86) 4
def d170 : Expr 5 := .pow (.mul d83 d86) 5
def d171 : Expr 5 := .pow (.mul d83 d86) 6
def d172 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add d168 (.mul (.mul (.mul (.mul (.num 225) d96) d169) (.pow d87 4)) (.pow d85 2))) (.mul (.mul (.mul (.mul (.num 36) (.mul d83 d84)) d170) (.pow d87 5)) d85)) (.mul (.mul (.mul (.num 42) (.mul d83 d84)) d170) (.pow d85 6))) (.mul d171 (.pow d87 6))) (.mul (.mul (.mul (.num 42) d171) d87) (.pow d85 5)))
def d173 : Expr 5 := .mul (.num 42) (.pow d84 6)
def d174 : Expr 5 := .mul (.num 42) (.pow d84 5)
def d175 : Expr 5 := .mul (.num 36) (.pow d84 5)
def d176 : Expr 5 := .mul (.num 225) (.pow d84 4)
def d177 : Expr 5 := .mul (.num 400) (.pow d84 3)
def d178 : Expr 5 := .mul (.num 225) (.pow d84 2)
def d179 : Expr 5 := .add (.add (.add (.add (.add (.add (.mul (.mul d173 (.pow d87 5)) d85) (.mul (.pow d84 6) (.pow d85 6))) (.mul (.mul d174 d86) (.pow d87 6))) (.mul (.mul (.mul d175 d86) d87) (.pow d85 5))) (.mul (.mul (.mul d176 (.pow d86 2)) (.pow d87 2)) (.pow d85 4))) (.mul (.mul (.mul d177 (.pow d86 3)) (.pow d87 3)) (.pow d85 3))) (.mul (.mul (.mul d178 (.pow d86 4)) (.pow d87 4)) (.pow d85 2))
def d180 : Expr 5 := .mul (.pow d83 6) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add d179 (.mul (.mul (.mul (.mul (.num 36) d84) (.pow d86 5)) (.pow d87 5)) d85)) (.mul (.mul (.mul (.num 42) d84) (.pow d86 5)) (.pow d85 6))) (.mul (.pow d86 6) (.pow d87 6))) (.mul (.mul (.mul (.num 42) (.pow d86 6)) d87) (.pow d85 5))))
def d181 : Expr 5 := .pow (.mul d83 d85) 6
def d182 : Expr 5 := .pow (.mul d83 d85) 7
def d183 : Expr 5 := .pow (.mul d83 d85) 2
def d184 : Expr 5 := .pow (.mul d83 d85) 3
def d185 : Expr 5 := .pow (.mul d83 d85) 4
def d186 : Expr 5 := .pow (.mul d83 d85) 5
def d187 : Expr 5 := .pow (.mul d83 d86) 7
def d188 : Expr 5 := .add (.sub (.add (.add (.add (.add (.add (.add (.mul (.mul d150 d181) (.mul d83 d86)) (.mul (.mul (.pow d84 5) (.mul d83 d85)) d171)) (.mul (.mul d151 d87) d182)) (.mul (.mul (.mul d152 d87) d183) d170)) (.mul (.mul d154 d184) d169)) (.mul (.mul d156 d185) d167)) (.mul (.mul d157 d186) d166)) (.mul d159 d187)) (.mul (.mul (.pow d87 5) d181) (.mul d83 d86))
def d189 : Expr 5 := .mul (.neg (.num 144)) (.sub d188 (.mul (.mul d161 (.mul d83 d85)) d171))
def d190 : Expr 5 := .mul (.pow d83 7) d163
def d191 : Expr 5 := .pow (.mul d83 d85) 8
def d192 : Expr 5 := .pow (.mul d83 d86) 8
def d193 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.add (.mul (.mul d131 d182) (.mul d83 d86)) (.mul (.mul d132 d183) d171)) (.mul (.mul d133 d87) d191)) (.mul (.mul (.mul d134 d87) d184) d170)) (.mul (.mul d136 d185) d169)) (.mul (.mul d137 d186) d167)) (.mul d138 d192)) (.mul (.mul d139 d181) d166)) (.mul (.mul d141 (.mul d83 d85)) d187))
def d194 : Expr 5 := .mul (.pow d83 8) d144
def d195 : Expr 5 := .pow (.mul d83 d85) 9
def d196 : Expr 5 := .pow (.mul d83 d86) 9
def d197 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d115 d191) (.mul d83 d86)) (.mul (.mul d116 d184) d171)) (.mul (.mul d117 d87) d195)) (.mul (.mul (.mul d118 d87) d185) d170)) (.mul (.mul d119 d186) d169)) (.mul d120 d196)) (.mul (.mul d121 d181) d167)) (.mul (.mul d123 (.mul d83 d85)) d192))
def d198 : Expr 5 := .mul (.pow d83 9) d125
def d199 : Expr 5 := .pow (.mul d83 d85) 10
def d200 : Expr 5 := .pow (.mul d83 d86) 10
def d201 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d101 d195) (.mul d83 d86)) (.mul (.mul d102 d185) d171)) (.mul d103 d199)) (.mul (.mul d104 d186) d170)) (.mul d103 d200)) (.mul (.mul d105 d181) d169)) (.mul (.mul d107 (.mul d83 d85)) d196))
def d202 : Expr 5 := .mul (.pow d83 10) d109
def d203 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d84) d199) (.mul d83 d86)) (.mul (.mul (.mul (.num 66) d84) d186) d171)) (.mul d84 (.pow (.mul d83 d86) 11))) (.mul d87 (.pow (.mul d83 d85) 11))) (.mul (.mul (.mul (.num 66) d87) d181) d170)) (.mul (.mul (.mul (.num 11) d87) (.mul d83 d85)) d200))
def d204 : Expr 5 := .mul (.pow d83 11) d94
def d205 : Expr 5 := .add d83 (.mul d84 d85)
def d206 : Expr 5 := .add d87 (.mul d84 d86)
def d207 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d205) (.pow d85 10)) d86) (.mul (.mul (.mul (.num 66) d205) (.pow d85 5)) (.pow d86 6))) (.mul d205 (.pow d86 11))) (.mul d206 (.pow d85 11))) (.mul (.mul (.mul (.num 66) d206) (.pow d85 6)) (.pow d86 5))) (.mul (.mul (.mul (.num 11) d206) d85) (.pow d86 10)))
def d208 : Expr 5 := .mul d83 (.pow d86 11)
def d209 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d83) (.pow d85 10)) d86) (.mul (.mul (.mul (.num 66) d83) (.pow d85 5)) (.pow d86 6))) d208) d91) d92) d93)
def d210 : Expr 5 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d85 11) d86) (.mul (.mul (.num 11) (.pow d85 6)) (.pow d86 6))) (.mul d85 (.pow d86 11)))
def d211 : Expr 5 := .add d209 (.mul d84 d210)
def d212 : Expr 5 := .mul (.mul (.num 2) d205) d206
def d213 : Expr 5 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d205 2)) (.pow d85 9)) d86) (.mul (.mul (.mul (.num 30) (.pow d205 2)) (.pow d85 4)) (.pow d86 6))) (.mul d212 (.pow d85 10))) (.mul (.mul (.mul (.mul (.num 72) d205) d206) (.pow d85 5)) (.pow d86 5))) (.mul d212 (.pow d86 10))) (.mul (.mul (.mul (.num 30) (.pow d206 2)) (.pow d85 6)) (.pow d86 4))
def d214 : Expr 5 := .mul (.neg (.num 144)) (.sub d213 (.mul (.mul (.mul (.num 10) (.pow d206 2)) d85) (.pow d86 9)))
def d215 : Expr 5 := .mul (.num 10) (.pow d83 2)
def d216 : Expr 5 := .mul (.num 30) (.pow d83 2)
def d217 : Expr 5 := .mul (.mul (.num 2) d83) d87
def d218 : Expr 5 := .mul d217 (.pow d85 10)
def d219 : Expr 5 := .mul (.mul (.num 72) d83) d87
def d220 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d215 (.pow d85 9)) d86) (.mul (.mul d216 (.pow d85 4)) (.pow d86 6))) d218) (.mul (.mul d219 (.pow d85 5)) (.pow d86 5))) (.mul d217 (.pow d86 10))) d106) d108)
def d221 : Expr 5 := .add d220 (.mul d84 (.add (.mul (.num 2) d209) (.mul d84 d210)))
def d222 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) (.pow d205 3)) (.pow d85 8)) d86) (.mul (.mul (.mul (.num 12) (.pow d205 3)) (.pow d85 3)) (.pow d86 6))) (.mul (.mul (.mul (.num 3) (.pow d205 2)) d206) (.pow d85 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d205 2)) d206) (.pow d85 4)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 54) d205) (.pow d206 2)) (.pow d85 5)) (.pow d86 4))
def d223 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub d222 (.mul (.mul (.mul (.num 3) d205) (.pow d206 2)) (.pow d86 9))) (.mul (.mul (.mul (.num 12) (.pow d206 3)) (.pow d85 6)) (.pow d86 3))) (.mul (.mul (.mul (.num 9) (.pow d206 3)) d85) (.pow d86 8)))
def d224 : Expr 5 := .mul (.num 9) (.pow d83 3)
def d225 : Expr 5 := .mul (.num 12) (.pow d83 3)
def d226 : Expr 5 := .mul (.num 3) (.pow d83 2)
def d227 : Expr 5 := .mul (.num 54) (.pow d83 2)
def d228 : Expr 5 := .mul (.mul (.num 54) d83) (.pow d87 2)
def d229 : Expr 5 := .mul (.mul (.num 3) d83) (.pow d87 2)
def d230 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d224 (.pow d85 8)) d86) (.mul (.mul d225 (.pow d85 3)) (.pow d86 6))) (.mul (.mul d226 d87) (.pow d85 9))) (.mul (.mul (.mul d227 d87) (.pow d85 4)) (.pow d86 5))) (.mul (.mul d228 (.pow d85 5)) (.pow d86 4))) (.mul d229 (.pow d86 9))) d122) d124)
def d231 : Expr 5 := .add d230 (.mul d84 (.add (.mul (.num 3) d220) (.mul d84 (.add (.mul (.num 3) d209) (.mul d84 d210)))))
def d232 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d205 4)) (.pow d85 7)) d86) (.mul (.mul (.mul (.num 4) (.pow d205 4)) (.pow d85 2)) (.pow d86 6))) (.mul (.mul (.mul (.num 4) (.pow d205 3)) d206) (.pow d85 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d205 3)) d206) (.pow d85 3)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d205 2)) (.pow d206 2)) (.pow d85 4)) (.pow d86 4))
def d233 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d232 (.mul (.mul (.mul (.mul (.num 32) d205) (.pow d206 3)) (.pow d85 5)) (.pow d86 3))) (.mul (.mul (.mul (.num 4) d205) (.pow d206 3)) (.pow d86 8))) (.mul (.mul (.mul (.num 4) (.pow d206 4)) (.pow d85 6)) (.pow d86 2))) (.mul (.mul (.mul (.num 8) (.pow d206 4)) d85) (.pow d86 7)))
def d234 : Expr 5 := .mul (.num 8) (.pow d83 4)
def d235 : Expr 5 := .mul (.num 4) (.pow d83 4)
def d236 : Expr 5 := .mul (.num 4) (.pow d83 3)
def d237 : Expr 5 := .mul (.num 32) (.pow d83 3)
def d238 : Expr 5 := .mul (.num 60) (.pow d83 2)
def d239 : Expr 5 := .mul d238 (.pow d87 2)
def d240 : Expr 5 := .mul (.mul (.num 32) d83) (.pow d87 3)
def d241 : Expr 5 := .mul (.mul (.num 4) d83) (.pow d87 3)
def d242 : Expr 5 := .sub (.add (.sub (.add (.add (.add (.add (.add (.mul (.mul d234 (.pow d85 7)) d86) (.mul (.mul d235 (.pow d85 2)) (.pow d86 6))) (.mul (.mul d236 d87) (.pow d85 8))) (.mul (.mul (.mul d237 d87) (.pow d85 3)) (.pow d86 5))) (.mul (.mul d239 (.pow d85 4)) (.pow d86 4))) (.mul (.mul d240 (.pow d85 5)) (.pow d86 3))) (.mul d241 (.pow d86 8))) d140) d142
def d243 : Expr 5 := .mul (.neg (.num 144)) d242
def d244 : Expr 5 := .add d243 (.mul d84 (.add (.mul (.num 4) d230) (.mul d84 (.add (.mul (.num 6) d220) (.mul d84 (.add (.mul (.num 4) d209) (.mul d84 d210)))))))
def d245 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 7) (.pow d205 5)) (.pow d85 6)) d86) (.mul (.mul (.pow d205 5) d85) (.pow d86 6))) (.mul (.mul (.mul (.num 5) (.pow d205 4)) d206) (.pow d85 7))) (.mul (.mul (.mul (.mul (.num 15) (.pow d205 4)) d206) (.pow d85 2)) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow d205 3)) (.pow d206 2)) (.pow d85 3)) (.pow d86 4))
def d246 : Expr 5 := .sub (.add (.sub (.add (.add d245 (.mul (.mul (.mul (.mul (.num 50) (.pow d205 2)) (.pow d206 3)) (.pow d85 4)) (.pow d86 3))) (.mul (.mul (.mul (.mul (.num 15) d205) (.pow d206 4)) (.pow d85 5)) (.pow d86 2))) (.mul (.mul (.mul (.num 5) d205) (.pow d206 4)) (.pow d86 7))) (.mul (.mul (.pow d206 5) (.pow d85 6)) d86)) (.mul (.mul (.mul (.num 7) (.pow d206 5)) d85) (.pow d86 6))
def d247 : Expr 5 := .mul (.neg (.num 144)) d246
def d248 : Expr 5 := .mul (.num 7) (.pow d83 5)
def d249 : Expr 5 := .mul (.num 5) (.pow d83 4)
def d250 : Expr 5 := .mul (.num 15) (.pow d83 4)
def d251 : Expr 5 := .mul (.num 50) (.pow d83 3)
def d252 : Expr 5 := .mul d251 (.pow d87 2)
def d253 : Expr 5 := .mul (.num 50) (.pow d83 2)
def d254 : Expr 5 := .mul d253 (.pow d87 3)
def d255 : Expr 5 := .mul (.mul (.num 15) d83) (.pow d87 4)
def d256 : Expr 5 := .add (.add (.add (.add (.add (.add (.mul (.mul d248 (.pow d85 6)) d86) (.mul (.mul (.pow d83 5) d85) (.pow d86 6))) (.mul (.mul d249 d87) (.pow d85 7))) (.mul (.mul (.mul d250 d87) (.pow d85 2)) (.pow d86 5))) (.mul (.mul d252 (.pow d85 3)) (.pow d86 4))) (.mul (.mul d254 (.pow d85 4)) (.pow d86 3))) (.mul (.mul d255 (.pow d85 5)) (.pow d86 2))
def d257 : Expr 5 := .mul (.mul (.num 5) d83) (.pow d87 4)
def d258 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub d256 (.mul d257 (.pow d86 7))) d160) d162)
def d259 : Expr 5 := .add d258 (.mul d84 (.add (.mul (.num 5) d243) (.mul d84 (.add (.mul (.num 10) d230) (.mul d84 (.add (.mul (.num 10) d220) (.mul d84 (.add (.mul (.num 5) d209) (.mul d84 d210)))))))))
def d260 : Expr 5 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d205 6)) (.pow d85 5)) d86) (.mul (.pow d205 6) (.pow d86 6))) (.mul (.mul (.mul (.num 42) (.pow d205 5)) d206) (.pow d85 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d205 5)) d206) d85) (.pow d86 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d205 4)) (.pow d206 2)) (.pow d85 2)) (.pow d86 4))
def d261 : Expr 5 := .sub (.add (.add (.add d260 (.mul (.mul (.mul (.mul (.num 400) (.pow d205 3)) (.pow d206 3)) (.pow d85 3)) (.pow d86 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d205 2)) (.pow d206 4)) (.pow d85 4)) (.pow d86 2))) (.mul (.mul (.mul (.mul (.num 36) d205) (.pow d206 5)) (.pow d85 5)) d86)) (.mul (.mul (.mul (.num 42) d205) (.pow d206 5)) (.pow d86 6))
def d262 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add d261 (.mul (.pow d206 6) (.pow d85 6))) (.mul (.mul (.mul (.num 42) (.pow d206 6)) d85) (.pow d86 5)))
def d263 : Expr 5 := .mul (.num 42) (.pow d83 6)
def d264 : Expr 5 := .mul (.mul (.num 42) (.pow d83 5)) d87
def d265 : Expr 5 := .mul (.mul (.num 36) (.pow d83 5)) d87
def d266 : Expr 5 := .mul (.mul (.num 225) (.pow d83 4)) (.pow d87 2)
def d267 : Expr 5 := .mul (.mul (.num 400) (.pow d83 3)) (.pow d87 3)
def d268 : Expr 5 := .mul (.mul (.num 225) (.pow d83 2)) (.pow d87 4)
def d269 : Expr 5 := .mul (.mul (.num 36) d83) (.pow d87 5)
def d270 : Expr 5 := .add (.add (.add (.add (.add (.add (.add (.mul (.mul d263 (.pow d85 5)) d86) (.mul (.pow d83 6) (.pow d86 6))) (.mul d264 (.pow d85 6))) (.mul (.mul d265 d85) (.pow d86 5))) (.mul (.mul d266 (.pow d85 2)) (.pow d86 4))) (.mul (.mul d267 (.pow d85 3)) (.pow d86 3))) (.mul (.mul d268 (.pow d85 4)) (.pow d86 2))) (.mul (.mul d269 (.pow d85 5)) d86)
def d271 : Expr 5 := .mul (.mul (.num 42) d83) (.pow d87 5)
def d272 : Expr 5 := .mul (.num 42) (.pow d87 6)
def d273 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub d270 (.mul d271 (.pow d86 6))) (.mul (.pow d87 6) (.pow d85 6))) (.mul (.mul d272 d85) (.pow d86 5)))
def d274 : Expr 5 := .add d273 (.mul d84 (.add (.mul (.num 42) d258) (.mul d84 (.add (.mul (.num 105) d243) (.mul d84 (.add (.mul (.num 140) d230) (.mul d84 (.add (.mul (.num 105) d220) (.mul d84 (.add (.mul (.num 42) d209) (.mul d84 (.mul (.num 7) d210))))))))))))
def d275 : Expr 5 := .mul (.num 7) (.pow d85 5)
def d276 : Expr 5 := .mul (.mul (.num 5) (.pow d85 4)) d86
def d277 : Expr 5 := .mul (.mul (.num 15) (.pow d85 4)) d86
def d278 : Expr 5 := .mul (.mul (.num 50) (.pow d85 3)) (.pow d86 2)
def d279 : Expr 5 := .mul (.mul (.num 50) (.pow d85 2)) (.pow d86 3)
def d280 : Expr 5 := .mul (.mul (.num 15) d85) (.pow d86 4)
def d281 : Expr 5 := .mul (.mul (.num 5) d85) (.pow d86 4)
def d282 : Expr 5 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d275 (.pow d205 6)) d206) (.mul (.mul (.pow d85 5) d205) (.pow d206 6))) (.mul d276 (.pow d205 7))) (.mul (.mul d277 (.pow d205 2)) (.pow d206 5))) (.mul (.mul d278 (.pow d205 3)) (.pow d206 4))) (.mul (.mul d279 (.pow d205 4)) (.pow d206 3))) (.mul (.mul d280 (.pow d205 5)) (.pow d206 2))) (.mul d281 (.pow d206 7))
def d283 : Expr 5 := .mul (.num 7) (.pow d86 5)
def d284 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add d282 (.mul (.mul (.pow d86 5) (.pow d205 6)) d206)) (.mul (.mul d283 d205) (.pow d206 6)))
def d285 : Expr 5 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d275 (.pow d83 6)) d87) (.mul (.mul (.pow d85 5) d83) (.pow d87 6))) (.mul d276 (.pow d83 7))) (.mul (.mul d277 (.pow d83 2)) (.pow d87 5))) (.mul (.mul d278 (.pow d83 3)) (.pow d87 4))) (.mul (.mul d279 (.pow d83 4)) (.pow d87 3))) (.mul (.mul d280 (.pow d83 5)) (.pow d87 2))) (.mul d281 (.pow d87 7))
def d286 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add d285 (.mul (.mul (.pow d86 5) (.pow d83 6)) d87)) (.mul (.mul d283 d83) (.pow d87 6)))
def d287 : Expr 5 := .add d286 (.mul d84 (.add d273 (.mul d84 (.add (.mul (.num 21) d258) (.mul d84 (.add (.mul (.num 35) d243) (.mul d84 (.add (.mul (.num 35) d230) (.mul d84 (.add (.mul (.num 21) d220) (.mul d84 (.add (.mul (.num 7) d209) (.mul d84 d210)))))))))))))
def d288 : Expr 5 := .mul (.num 8) (.pow d85 4)
def d289 : Expr 5 := .mul (.num 4) (.pow d85 4)
def d290 : Expr 5 := .mul (.mul (.num 4) (.pow d85 3)) d86
def d291 : Expr 5 := .mul (.mul (.num 32) (.pow d85 3)) d86
def d292 : Expr 5 := .mul (.mul (.num 60) (.pow d85 2)) (.pow d86 2)
def d293 : Expr 5 := .mul (.mul (.num 32) d85) (.pow d86 3)
def d294 : Expr 5 := .mul (.mul (.num 4) d85) (.pow d86 3)
def d295 : Expr 5 := .mul (.num 4) (.pow d86 4)
def d296 : Expr 5 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d288 (.pow d205 7)) d206) (.mul (.mul d289 (.pow d205 2)) (.pow d206 6))) (.mul d290 (.pow d205 8))) (.mul (.mul d291 (.pow d205 3)) (.pow d206 5))) (.mul (.mul d292 (.pow d205 4)) (.pow d206 4))) (.mul (.mul d293 (.pow d205 5)) (.pow d206 3))) (.mul d294 (.pow d206 8))) (.mul (.mul d295 (.pow d205 6)) (.pow d206 2))
def d297 : Expr 5 := .mul (.num 8) (.pow d86 4)
def d298 : Expr 5 := .mul (.neg (.num 144)) (.sub d296 (.mul (.mul d297 d205) (.pow d206 7)))
def d299 : Expr 5 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d288 (.pow d83 7)) d87) (.mul (.mul d289 (.pow d83 2)) (.pow d87 6))) (.mul d290 (.pow d83 8))) (.mul (.mul d291 (.pow d83 3)) (.pow d87 5))) (.mul (.mul d292 (.pow d83 4)) (.pow d87 4))) (.mul (.mul d293 (.pow d83 5)) (.pow d87 3))) (.mul d294 (.pow d87 8))) (.mul (.mul d295 (.pow d83 6)) (.pow d87 2))
def d300 : Expr 5 := .mul (.neg (.num 144)) (.sub d299 (.mul (.mul d297 d83) (.pow d87 7)))
def d301 : Expr 5 := .add d300 (.mul d84 (.add (.mul (.num 8) d286) (.mul d84 (.add (.mul (.num 4) d273) (.mul d84 (.add (.mul (.num 56) d258) (.mul d84 (.add (.mul (.num 70) d243) (.mul d84 (.add (.mul (.num 56) d230) (.mul d84 (.add (.mul (.num 28) d220) (.mul d84 (.add (.mul (.num 8) d209) (.mul d84 d210)))))))))))))))
def d302 : Expr 5 := .mul (.num 9) (.pow d85 3)
def d303 : Expr 5 := .mul (.num 12) (.pow d85 3)
def d304 : Expr 5 := .mul (.mul (.num 3) (.pow d85 2)) d86
def d305 : Expr 5 := .mul (.mul (.num 54) (.pow d85 2)) d86
def d306 : Expr 5 := .mul (.mul (.num 54) d85) (.pow d86 2)
def d307 : Expr 5 := .mul (.mul (.num 3) d85) (.pow d86 2)
def d308 : Expr 5 := .mul (.num 12) (.pow d86 3)
def d309 : Expr 5 := .mul (.num 9) (.pow d86 3)
def d310 : Expr 5 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d302 (.pow d205 8)) d206) (.mul (.mul d303 (.pow d205 3)) (.pow d206 6))) (.mul d304 (.pow d205 9))) (.mul (.mul d305 (.pow d205 4)) (.pow d206 5))) (.mul (.mul d306 (.pow d205 5)) (.pow d206 4))) (.mul d307 (.pow d206 9))) (.mul (.mul d308 (.pow d205 6)) (.pow d206 3))) (.mul (.mul d309 d205) (.pow d206 8))
def d311 : Expr 5 := .mul (.neg (.num 144)) d310
def d312 : Expr 5 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d302 (.pow d83 8)) d87) (.mul (.mul d303 (.pow d83 3)) (.pow d87 6))) (.mul d304 (.pow d83 9))) (.mul (.mul d305 (.pow d83 4)) (.pow d87 5))) (.mul (.mul d306 (.pow d83 5)) (.pow d87 4))) (.mul d307 (.pow d87 9))) (.mul (.mul d308 (.pow d83 6)) (.pow d87 3))) (.mul (.mul d309 d83) (.pow d87 8))
def d313 : Expr 5 := .mul (.neg (.num 144)) d312
def d314 : Expr 5 := .add d313 (.mul d84 (.add (.mul (.num 9) d300) (.mul d84 (.add (.mul (.num 36) d286) (.mul d84 (.add (.mul (.num 12) d273) (.mul d84 (.add (.mul (.num 126) d258) (.mul d84 (.add (.mul (.num 126) d243) (.mul d84 (.add (.mul (.num 84) d230) (.mul d84 (.add (.mul (.num 36) d220) (.mul d84 (.add (.mul (.num 9) d209) (.mul d84 d210)))))))))))))))))
def d315 : Expr 5 := .mul (.num 10) (.pow d85 2)
def d316 : Expr 5 := .mul (.num 30) (.pow d85 2)
def d317 : Expr 5 := .mul (.mul (.num 2) d85) d86
def d318 : Expr 5 := .mul (.mul (.num 72) d85) d86
def d319 : Expr 5 := .mul (.num 30) (.pow d86 2)
def d320 : Expr 5 := .mul (.num 10) (.pow d86 2)
def d321 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d315 (.pow d205 9)) d206) (.mul (.mul d316 (.pow d205 4)) (.pow d206 6))) (.mul d317 (.pow d205 10))) (.mul (.mul d318 (.pow d205 5)) (.pow d206 5))) (.mul d317 (.pow d206 10))) (.mul (.mul d319 (.pow d205 6)) (.pow d206 4))) (.mul (.mul d320 d205) (.pow d206 9)))
def d322 : Expr 5 := .add (.mul (.num 10) d313) (.mul d84 (.add (.mul (.num 45) d300) (.mul d84 (.add (.mul (.num 120) d286) (.mul d84 (.add (.mul (.num 30) d273) (.mul d84 (.add (.mul (.num 252) d258) (.mul d84 (.add (.mul (.num 210) d243) (.mul d84 (.add (.mul (.num 120) d230) (.mul d84 (.add (.mul (.num 45) d220) (.mul d84 (.add (.mul (.num 10) d209) (.mul d84 d210)))))))))))))))))
def d323 : Expr 5 := .add (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d315 (.pow d83 9)) d87) (.mul (.mul d316 (.pow d83 4)) (.pow d87 6))) (.mul d317 (.pow d83 10))) (.mul (.mul d318 (.pow d83 5)) (.pow d87 5))) (.mul d317 (.pow d87 10))) (.mul (.mul d319 (.pow d83 6)) (.pow d87 4))) (.mul (.mul d320 d83) (.pow d87 9)))) (.mul d84 d322)
def d324 : Expr 5 := .add d84 (.mul d87 d83)
def d325 : Expr 5 := .add d85 (.mul d87 d86)
def d326 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d83) (.pow d324 10)) d325) (.mul (.mul (.mul (.num 66) d83) (.pow d324 5)) (.pow d325 6))) (.mul d83 (.pow d325 11))) (.mul d86 (.pow d324 11))) (.mul (.mul (.mul (.num 66) d86) (.pow d324 6)) (.pow d325 5))) (.mul (.mul (.mul (.num 11) d86) d324) (.pow d325 10)))
def d327 : Expr 5 := .sub (.add (.mul (.mul (.mul (.num 11) d83) (.pow d84 10)) d85) (.mul (.mul (.mul (.num 66) d83) (.pow d84 5)) (.pow d85 6))) (.mul d83 (.pow d85 11))
def d328 : Expr 5 := .add (.mul (.mul d215 (.pow d84 9)) d85) (.mul (.mul d216 (.pow d84 4)) (.pow d85 6))
def d329 : Expr 5 := .mul (.mul (.num 2) d83) d86
def d330 : Expr 5 := .add (.mul (.mul d224 (.pow d84 8)) d85) (.mul (.mul d225 (.pow d84 3)) (.pow d85 6))
def d331 : Expr 5 := .sub (.add (.sub (.add (.add (.add d330 (.mul (.mul d226 d86) (.pow d84 9))) (.mul (.mul (.mul d227 d86) (.pow d84 4)) (.pow d85 5))) (.mul (.mul (.mul (.mul (.num 54) d83) (.pow d86 2)) (.pow d84 5)) (.pow d85 4))) (.mul (.mul (.mul (.num 3) d83) (.pow d86 2)) (.pow d85 9))) (.mul (.mul d308 (.pow d84 6)) (.pow d85 3))) (.mul (.mul d309 d84) (.pow d85 8))
def d332 : Expr 5 := .add (.mul (.mul d234 (.pow d84 7)) d85) (.mul (.mul d235 (.pow d84 2)) (.pow d85 6))
def d333 : Expr 5 := .add (.sub (.add (.add (.add (.add d332 (.mul (.mul d236 d86) (.pow d84 8))) (.mul (.mul (.mul d237 d86) (.pow d84 3)) (.pow d85 5))) (.mul (.mul (.mul d238 (.pow d86 2)) (.pow d84 4)) (.pow d85 4))) (.mul (.mul (.mul (.mul (.num 32) d83) (.pow d86 3)) (.pow d84 5)) (.pow d85 3))) (.mul (.mul (.mul (.num 4) d83) (.pow d86 3)) (.pow d85 8))) (.mul (.mul d295 (.pow d84 6)) (.pow d85 2))
def d334 : Expr 5 := .add (.mul (.mul d248 (.pow d84 6)) d85) (.mul (.mul (.pow d83 5) d84) (.pow d85 6))
def d335 : Expr 5 := .sub (.add (.add (.add (.add (.add d334 (.mul (.mul d249 d86) (.pow d84 7))) (.mul (.mul (.mul d250 d86) (.pow d84 2)) (.pow d85 5))) (.mul (.mul (.mul d251 (.pow d86 2)) (.pow d84 3)) (.pow d85 4))) (.mul (.mul (.mul d253 (.pow d86 3)) (.pow d84 4)) (.pow d85 3))) (.mul (.mul (.mul (.mul (.num 15) d83) (.pow d86 4)) (.pow d84 5)) (.pow d85 2))) (.mul (.mul (.mul (.num 5) d83) (.pow d86 4)) (.pow d85 7))
def d336 : Expr 5 := .add (.add (.add (.add (.add (.add (.mul (.mul d173 (.pow d83 5)) d86) (.mul (.pow d84 6) (.pow d86 6))) (.mul (.mul d174 d85) (.pow d83 6))) (.mul (.mul (.mul d175 d85) d83) (.pow d86 5))) (.mul (.mul (.mul d176 (.pow d85 2)) (.pow d83 2)) (.pow d86 4))) (.mul (.mul (.mul d177 (.pow d85 3)) (.pow d83 3)) (.pow d86 3))) (.mul (.mul (.mul d178 (.pow d85 4)) (.pow d83 4)) (.pow d86 2))
def d337 : Expr 5 := .mul d150 (.pow d83 6)
def d338 : Expr 5 := .mul (.pow d84 5) d83
def d339 : Expr 5 := .mul (.mul d151 d85) (.pow d83 7)
def d340 : Expr 5 := .mul (.mul d152 d85) (.pow d83 2)
def d341 : Expr 5 := .mul (.mul d153 (.pow d85 2)) (.pow d83 3)
def d342 : Expr 5 := .mul (.mul d155 (.pow d85 3)) (.pow d83 4)
def d343 : Expr 5 := .mul (.mul (.mul (.num 15) d84) (.pow d85 4)) (.pow d83 5)
def d344 : Expr 5 := .mul (.mul (.num 5) d84) (.pow d85 4)
def d345 : Expr 5 := .mul (.pow d85 5) (.pow d83 6)
def d346 : Expr 5 := .mul d131 (.pow d83 7)
def d347 : Expr 5 := .mul d132 (.pow d83 2)
def d348 : Expr 5 := .mul (.mul d133 d85) (.pow d83 8)
def d349 : Expr 5 := .mul (.mul d134 d85) (.pow d83 3)
def d350 : Expr 5 := .mul (.mul d135 (.pow d85 2)) (.pow d83 4)
def d351 : Expr 5 := .mul (.mul (.mul (.num 32) d84) (.pow d85 3)) (.pow d83 5)
def d352 : Expr 5 := .mul (.mul (.num 4) d84) (.pow d85 3)
def d353 : Expr 5 := .mul d289 (.pow d83 6)
def d354 : Expr 5 := .mul d115 (.pow d83 8)
def d355 : Expr 5 := .mul d116 (.pow d83 3)
def d356 : Expr 5 := .mul (.mul d117 d85) (.pow d83 9)
def d357 : Expr 5 := .mul (.mul d118 d85) (.pow d83 4)
def d358 : Expr 5 := .mul (.mul (.mul (.num 54) d84) (.pow d85 2)) (.pow d83 5)
def d359 : Expr 5 := .mul (.mul (.num 3) d84) (.pow d85 2)
def d360 : Expr 5 := .mul d303 (.pow d83 6)
def d361 : Expr 5 := .mul d101 (.pow d83 9)
def d362 : Expr 5 := .mul d102 (.pow d83 4)
def d363 : Expr 5 := .mul (.mul (.num 2) d84) d85
def d364 : Expr 5 := .mul d363 (.pow d83 10)
def d365 : Expr 5 := .mul (.mul (.mul (.num 72) d84) d85) (.pow d83 5)
def d366 : Expr 5 := .mul d316 (.pow d83 6)
def d367 : Expr 5 := .mul (.mul (.num 11) d84) (.pow d83 10)
def d368 : Expr 5 := .mul (.mul (.num 66) d84) (.pow d83 5)
def d369 : Expr 5 := .mul d85 (.pow d83 11)
def d370 : Expr 5 := .mul (.mul (.num 66) d85) (.pow d83 6)
def d371 : Expr 5 := .mul (.mul (.num 11) d85) d83
def d372 : Expr 5 := .mul (.num 11) (.pow d83 6)
def d373 : Expr 5 := .add (.mul (.num 55) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul d361 d86) (.mul d362 (.pow d86 6))) d364) (.mul d365 (.pow d86 5))) (.mul d363 (.pow d86 10))) (.mul d366 (.pow d86 4))) (.mul (.mul d315 d83) (.pow d86 9))))) (.mul d87 (.add (.mul (.num 11) (.mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul d367 d86) (.mul d368 (.pow d86 6))) d90) d369) (.mul d370 (.pow d86 5))) (.mul d371 (.pow d86 10))))) (.mul d87 (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d83 11) d86) (.mul d372 (.pow d86 6))) d208)))))
def d374 : Expr 5 := .add (.mul (.num 330) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.add (.mul d346 d86) (.mul d347 (.pow d86 6))) d348) (.mul d349 (.pow d86 5))) (.mul d350 (.pow d86 4))) (.mul d351 (.pow d86 3))) (.mul d352 (.pow d86 8))) (.mul d353 (.pow d86 2))) (.mul (.mul d288 d83) (.pow d86 7))))) (.mul d87 (.add (.mul (.num 165) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.mul d354 d86) (.mul d355 (.pow d86 6))) d356) (.mul d357 (.pow d86 5))) (.mul d358 (.pow d86 4))) (.mul d359 (.pow d86 9))) (.mul d360 (.pow d86 3))) (.mul (.mul d302 d83) (.pow d86 8))))) (.mul d87 d373)))
def d375 : Expr 5 := .add (.mul (.num 462) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.add (.add (.mul d337 d86) (.mul d338 (.pow d86 6))) d339) (.mul d340 (.pow d86 5))) (.mul d341 (.pow d86 4))) (.mul d342 (.pow d86 3))) (.mul d343 (.pow d86 2))) (.mul d344 (.pow d86 7))) (.mul d345 d86)) (.mul (.mul d275 d83) (.pow d86 6))))) (.mul d87 d374)
def d376 : Expr 5 := .add (.mul (.num 330) (.mul (.neg (.num 144)) (.sub (.add d335 (.mul (.mul (.pow d86 5) (.pow d84 6)) d85)) (.mul (.mul d283 d84) (.pow d85 6))))) (.mul d87 (.add (.mul (.num 66) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add d336 (.mul (.mul (.mul (.mul (.num 36) d84) (.pow d85 5)) (.pow d83 5)) d86)) (.mul (.mul (.mul (.num 42) d84) (.pow d85 5)) (.pow d86 6))) (.mul (.pow d85 6) (.pow d83 6))) (.mul (.mul (.mul (.num 42) (.pow d85 6)) d83) (.pow d86 5))))) (.mul d87 d375)))
def d377 : Expr 5 := .add (.mul (.num 11) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add d328 (.mul d329 (.pow d84 10))) (.mul (.mul (.mul (.mul (.num 72) d83) d86) (.pow d84 5)) (.pow d85 5))) (.mul d329 (.pow d85 10))) (.mul (.mul d319 (.pow d84 6)) (.pow d85 4))) (.mul (.mul d320 d84) (.pow d85 9))))) (.mul d87 (.add (.mul (.num 55) (.mul (.neg (.num 144)) d331)) (.mul d87 (.add (.mul (.num 165) (.mul (.neg (.num 144)) (.sub d333 (.mul (.mul d297 d84) (.pow d85 7))))) (.mul d87 d376)))))
def d378 : Expr 5 := .add (.mul (.neg (.num 144)) (.sub (.add (.add d327 (.mul d86 (.pow d84 11))) (.mul (.mul (.mul (.num 66) d86) (.pow d84 6)) (.pow d85 5))) (.mul (.mul (.mul (.num 11) d86) d84) (.pow d85 10)))) (.mul d87 d377)
def d379 : Expr 5 := .add d83 (.mul d86 d84)
def d380 : Expr 5 := .add d87 (.mul d86 d85)
def d381 : Expr 5 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d379 11) d380) (.mul (.mul (.num 11) (.pow d379 6)) (.pow d380 6))) (.mul d379 (.pow d380 11)))
def d382 : Expr 5 := .add (.add (.add (.add (.add (.add (.add (.mul (.mul d263 (.pow d84 5)) d85) (.mul (.pow d83 6) (.pow d85 6))) (.mul d264 (.pow d84 6))) (.mul (.mul d265 d84) (.pow d85 5))) (.mul (.mul d266 (.pow d84 2)) (.pow d85 4))) (.mul (.mul d267 (.pow d84 3)) (.pow d85 3))) (.mul (.mul d268 (.pow d84 4)) (.pow d85 2))) (.mul (.mul d269 (.pow d84 5)) d85)
def d383 : Expr 5 := .add (.sub (.add (.add (.add (.add (.add d334 (.mul (.mul d249 d87) (.pow d84 7))) (.mul (.mul (.mul d250 d87) (.pow d84 2)) (.pow d85 5))) (.mul (.mul d252 (.pow d84 3)) (.pow d85 4))) (.mul (.mul d254 (.pow d84 4)) (.pow d85 3))) (.mul (.mul d255 (.pow d84 5)) (.pow d85 2))) (.mul d257 (.pow d85 7))) (.mul (.mul (.pow d87 5) (.pow d84 6)) d85)
def d384 : Expr 5 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add d332 (.mul (.mul d236 d87) (.pow d84 8))) (.mul (.mul (.mul d237 d87) (.pow d84 3)) (.pow d85 5))) (.mul (.mul d239 (.pow d84 4)) (.pow d85 4))) (.mul (.mul d240 (.pow d84 5)) (.pow d85 3))) (.mul d241 (.pow d85 8))) (.mul (.mul d139 (.pow d84 6)) (.pow d85 2))) (.mul (.mul d141 d84) (.pow d85 7)))
def d385 : Expr 5 := .add (.mul (.num 12) (.mul (.neg (.num 144)) (.sub (.add (.add d327 (.mul d87 (.pow d84 11))) (.mul (.mul (.mul (.num 66) d87) (.pow d84 6)) (.pow d85 5))) (.mul (.mul (.mul (.num 11) d87) d84) (.pow d85 10))))) (.mul d86 (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d84 11) d85) (.mul (.mul (.num 11) (.pow d84 6)) (.pow d85 6))) (.mul d84 (.pow d85 11)))))
def d386 : Expr 5 := .add (.mul (.num 220) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add d330 (.mul (.mul d226 d87) (.pow d84 9))) (.mul (.mul (.mul d227 d87) (.pow d84 4)) (.pow d85 5))) (.mul (.mul d228 (.pow d84 5)) (.pow d85 4))) (.mul d229 (.pow d85 9))) (.mul (.mul d121 (.pow d84 6)) (.pow d85 3))) (.mul (.mul d123 d84) (.pow d85 8))))) (.mul d86 (.add (.mul (.num 66) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add d328 (.mul d217 (.pow d84 10))) (.mul (.mul d219 (.pow d84 5)) (.pow d85 5))) d218) (.mul (.mul d105 (.pow d84 6)) (.pow d85 4))) (.mul (.mul d107 d84) (.pow d85 9))))) (.mul d86 d385)))
def d387 : Expr 5 := .mul d86 (.add (.mul (.num 132) (.mul (.neg (.num 144)) (.sub (.add (.sub d382 (.mul d271 (.pow d85 6))) (.mul (.pow d87 6) (.pow d84 6))) (.mul (.mul d272 d84) (.pow d85 5))))) (.mul d86 (.add (.mul (.num 792) (.mul (.neg (.num 144)) (.sub d383 (.mul (.mul d161 d84) (.pow d85 6))))) (.mul d86 (.add (.mul (.num 495) d384) (.mul d86 d386))))))
def d388 : Expr 5 := .mul d86 (.add (.mul (.num 792) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.add (.add (.mul d337 d87) (.mul d338 (.pow d87 6))) d339) (.mul d340 (.pow d87 5))) (.mul d341 (.pow d87 4))) (.mul d342 (.pow d87 3))) (.mul d343 (.pow d87 2))) (.mul d344 (.pow d87 7))) (.mul d345 d87)) (.mul (.mul d275 d83) (.pow d87 6))))) d387)
def d389 : Expr 5 := .add (.mul (.num 220) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.mul d354 d87) (.mul d355 (.pow d87 6))) d356) (.mul d357 (.pow d87 5))) (.mul d358 (.pow d87 4))) (.mul d359 (.pow d87 9))) (.mul d360 (.pow d87 3))) (.mul (.mul d302 d83) (.pow d87 8))))) (.mul d86 (.add (.mul (.num 495) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.add (.add (.mul d346 d87) (.mul d347 (.pow d87 6))) d348) (.mul d349 (.pow d87 5))) (.mul d350 (.pow d87 4))) (.mul d351 (.pow d87 3))) (.mul d352 (.pow d87 8))) (.mul d353 (.pow d87 2))) (.mul (.mul d288 d83) (.pow d87 7))))) d388))
def d390 : Expr 5 := .add (.mul (.num 12) (.mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul d367 d87) (.mul d368 (.pow d87 6))) (.mul d84 (.pow d87 11))) d369) (.mul d370 (.pow d87 5))) (.mul d371 (.pow d87 10))))) (.mul d86 (.add (.mul (.num 66) (.mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul d361 d87) (.mul d362 (.pow d87 6))) d364) (.mul d365 (.pow d87 5))) (.mul d363 (.pow d87 10))) (.mul d366 (.pow d87 4))) (.mul (.mul d315 d83) (.pow d87 9))))) (.mul d86 d389)))
def d391 : Expr 5 := .add (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d83 11) d87) (.mul d372 (.pow d87 6))) (.mul d83 (.pow d87 11)))) (.mul d86 d390)
def d392 : Expr 2 := .mul (.num 144) (.sub (.add (.pow d0 11) (.mul (.mul (.num 66) (.pow d0 6)) (.pow d1 5))) (.mul (.mul (.num 11) d0) (.pow d1 10)))
def d393 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.mul (.mul (.num 11) (.pow d0 10)) d1) (.mul (.mul (.num 66) (.pow d0 5)) (.pow d1 6))) (.pow d1 11))
def d394 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d392) (.pow d0 10)) d1) (.mul (.mul (.mul (.num 66) d392) (.pow d0 5)) (.pow d1 6))) (.mul d392 (.pow d1 11))) (.mul d393 (.pow d0 11))) (.mul (.mul (.mul (.num 66) d393) (.pow d0 6)) (.pow d1 5))) (.mul (.mul (.mul (.num 11) d393) d0) (.pow d1 10)))
def d395 : Expr 2 := .mul (.mul (.num 2) d392) d393
def d396 : Expr 2 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d392 2)) (.pow d0 9)) d1) (.mul (.mul (.mul (.num 30) (.pow d392 2)) (.pow d0 4)) (.pow d1 6))) (.mul d395 (.pow d0 10))) (.mul (.mul (.mul (.mul (.num 72) d392) d393) (.pow d0 5)) (.pow d1 5))) (.mul d395 (.pow d1 10))) (.mul (.mul (.mul (.num 30) (.pow d393 2)) (.pow d0 6)) (.pow d1 4))
def d397 : Expr 2 := .mul (.neg (.num 144)) (.sub d396 (.mul (.mul (.mul (.num 10) (.pow d393 2)) d0) (.pow d1 9)))
def d398 : Expr 2 := .mul d3 d2
def d399 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) (.pow d392 3)) (.pow d0 8)) d1) (.mul (.mul (.mul (.num 12) (.pow d392 3)) (.pow d0 3)) (.pow d1 6))) (.mul (.mul (.mul (.num 3) (.pow d392 2)) d393) (.pow d0 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d392 2)) d393) (.pow d0 4)) (.pow d1 5))) (.mul (.mul (.mul (.mul (.num 54) d392) (.pow d393 2)) (.pow d0 5)) (.pow d1 4))
def d400 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub d399 (.mul (.mul (.mul (.num 3) d392) (.pow d393 2)) (.pow d1 9))) (.mul (.mul (.mul (.num 12) (.pow d393 3)) (.pow d0 6)) (.pow d1 3))) (.mul (.mul (.mul (.num 9) (.pow d393 3)) d0) (.pow d1 8)))
def d401 : Expr 2 := .mul (.num 2) (.mul d4 d2)
def d402 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d392 4)) (.pow d0 7)) d1) (.mul (.mul (.mul (.num 4) (.pow d392 4)) (.pow d0 2)) (.pow d1 6))) (.mul (.mul (.mul (.num 4) (.pow d392 3)) d393) (.pow d0 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d392 3)) d393) (.pow d0 3)) (.pow d1 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d392 2)) (.pow d393 2)) (.pow d0 4)) (.pow d1 4))
def d403 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d402 (.mul (.mul (.mul (.mul (.num 32) d392) (.pow d393 3)) (.pow d0 5)) (.pow d1 3))) (.mul (.mul (.mul (.num 4) d392) (.pow d393 3)) (.pow d1 8))) (.mul (.mul (.mul (.num 4) (.pow d393 4)) (.pow d0 6)) (.pow d1 2))) (.mul (.mul (.mul (.num 8) (.pow d393 4)) d0) (.pow d1 7)))
def d404 : Expr 2 := .neg (.mul (.num 3) (.mul (.pow d3 2) d2))
def d405 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 7) (.pow d392 5)) (.pow d0 6)) d1) (.mul (.mul (.pow d392 5) d0) (.pow d1 6))) (.mul (.mul (.mul (.num 5) (.pow d392 4)) d393) (.pow d0 7))) (.mul (.mul (.mul (.mul (.num 15) (.pow d392 4)) d393) (.pow d0 2)) (.pow d1 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow d392 3)) (.pow d393 2)) (.pow d0 3)) (.pow d1 4))
def d406 : Expr 2 := .sub (.add (.sub (.add (.add d405 (.mul (.mul (.mul (.mul (.num 50) (.pow d392 2)) (.pow d393 3)) (.pow d0 4)) (.pow d1 3))) (.mul (.mul (.mul (.mul (.num 15) d392) (.pow d393 4)) (.pow d0 5)) (.pow d1 2))) (.mul (.mul (.mul (.num 5) d392) (.pow d393 4)) (.pow d1 7))) (.mul (.mul (.pow d393 5) (.pow d0 6)) d1)) (.mul (.mul (.mul (.num 7) (.pow d393 5)) d0) (.pow d1 6))
def d407 : Expr 2 := .mul (.neg (.num 144)) d406
def d408 : Expr 2 := .neg (.mul (.num 4) (.mul (.mul d4 d3) d2))
def d409 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d392 6)) (.pow d0 5)) d1) (.mul (.pow d392 6) (.pow d1 6))) (.mul (.mul (.mul (.num 42) (.pow d392 5)) d393) (.pow d0 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d392 5)) d393) d0) (.pow d1 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d392 4)) (.pow d393 2)) (.pow d0 2)) (.pow d1 4))
def d410 : Expr 2 := .sub (.add (.add (.add d409 (.mul (.mul (.mul (.mul (.num 400) (.pow d392 3)) (.pow d393 3)) (.pow d0 3)) (.pow d1 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d392 2)) (.pow d393 4)) (.pow d0 4)) (.pow d1 2))) (.mul (.mul (.mul (.mul (.num 36) d392) (.pow d393 5)) (.pow d0 5)) d1)) (.mul (.mul (.mul (.num 42) d392) (.pow d393 5)) (.pow d1 6))
def d411 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add d410 (.mul (.pow d393 6) (.pow d0 6))) (.mul (.mul (.mul (.num 42) (.pow d393 6)) d0) (.pow d1 5)))
def d412 : Expr 2 := .add (.mul (.num 35) (.mul (.pow d3 3) d2)) (.mul (.num 80) (.pow d2 6))
def d413 : Expr 2 := .mul (.num 7) (.pow d0 5)
def d414 : Expr 2 := .mul (.mul (.num 5) (.pow d0 4)) d1
def d415 : Expr 2 := .mul (.mul (.num 15) (.pow d0 4)) d1
def d416 : Expr 2 := .mul (.mul (.num 50) (.pow d0 3)) (.pow d1 2)
def d417 : Expr 2 := .mul (.mul (.num 50) (.pow d0 2)) (.pow d1 3)
def d418 : Expr 2 := .mul (.mul (.num 15) d0) (.pow d1 4)
def d419 : Expr 2 := .mul (.mul (.num 5) d0) (.pow d1 4)
def d420 : Expr 2 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d413 (.pow d392 6)) d393) (.mul (.mul (.pow d0 5) d392) (.pow d393 6))) (.mul d414 (.pow d392 7))) (.mul (.mul d415 (.pow d392 2)) (.pow d393 5))) (.mul (.mul d416 (.pow d392 3)) (.pow d393 4))) (.mul (.mul d417 (.pow d392 4)) (.pow d393 3))) (.mul (.mul d418 (.pow d392 5)) (.pow d393 2))) (.mul d419 (.pow d393 7))
def d421 : Expr 2 := .mul (.num 7) (.pow d1 5)
def d422 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add d420 (.mul (.mul (.pow d1 5) (.pow d392 6)) d393)) (.mul (.mul d421 d392) (.pow d393 6)))
def d423 : Expr 2 := .mul (.num 6) (.mul (.mul d4 (.pow d3 2)) d2)
def d424 : Expr 2 := .mul (.num 8) (.pow d0 4)
def d425 : Expr 2 := .mul (.num 4) (.pow d0 4)
def d426 : Expr 2 := .mul (.mul (.num 4) (.pow d0 3)) d1
def d427 : Expr 2 := .mul (.mul (.num 32) (.pow d0 3)) d1
def d428 : Expr 2 := .mul (.mul (.num 60) (.pow d0 2)) (.pow d1 2)
def d429 : Expr 2 := .mul (.mul (.num 32) d0) (.pow d1 3)
def d430 : Expr 2 := .mul (.mul (.num 4) d0) (.pow d1 3)
def d431 : Expr 2 := .mul (.num 4) (.pow d1 4)
def d432 : Expr 2 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d424 (.pow d392 7)) d393) (.mul (.mul d425 (.pow d392 2)) (.pow d393 6))) (.mul d426 (.pow d392 8))) (.mul (.mul d427 (.pow d392 3)) (.pow d393 5))) (.mul (.mul d428 (.pow d392 4)) (.pow d393 4))) (.mul (.mul d429 (.pow d392 5)) (.pow d393 3))) (.mul d430 (.pow d393 8))) (.mul (.mul d431 (.pow d392 6)) (.pow d393 2))
def d433 : Expr 2 := .mul (.num 8) (.pow d1 4)
def d434 : Expr 2 := .mul (.neg (.num 144)) (.sub d432 (.mul (.mul d433 d392) (.pow d393 7)))
def d435 : Expr 2 := .add (.neg (.mul (.num 7) (.mul (.pow d3 4) d2))) (.mul (.num 128) (.mul d3 (.pow d2 6)))
def d436 : Expr 2 := .mul (.num 9) (.pow d0 3)
def d437 : Expr 2 := .mul (.num 12) (.pow d0 3)
def d438 : Expr 2 := .mul (.mul (.num 3) (.pow d0 2)) d1
def d439 : Expr 2 := .mul (.mul (.num 54) (.pow d0 2)) d1
def d440 : Expr 2 := .mul (.mul (.num 54) d0) (.pow d1 2)
def d441 : Expr 2 := .mul (.mul (.num 3) d0) (.pow d1 2)
def d442 : Expr 2 := .mul (.num 12) (.pow d1 3)
def d443 : Expr 2 := .mul (.num 9) (.pow d1 3)
def d444 : Expr 2 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d436 (.pow d392 8)) d393) (.mul (.mul d437 (.pow d392 3)) (.pow d393 6))) (.mul d438 (.pow d392 9))) (.mul (.mul d439 (.pow d392 4)) (.pow d393 5))) (.mul (.mul d440 (.pow d392 5)) (.pow d393 4))) (.mul d441 (.pow d393 9))) (.mul (.mul d442 (.pow d392 6)) (.pow d393 3))) (.mul (.mul d443 d392) (.pow d393 8))
def d445 : Expr 2 := .mul (.neg (.num 144)) d444
def d446 : Expr 2 := .add (.neg (.mul (.num 8) (.mul (.mul d4 (.pow d3 3)) d2))) (.mul (.num 640) (.mul d4 (.pow d2 6)))
def d447 : Expr 2 := .mul (.num 10) (.pow d0 2)
def d448 : Expr 2 := .mul (.num 30) (.pow d0 2)
def d449 : Expr 2 := .mul (.mul (.num 2) d0) d1
def d450 : Expr 2 := .mul (.mul (.num 72) d0) d1
def d451 : Expr 2 := .mul (.num 30) (.pow d1 2)
def d452 : Expr 2 := .mul (.num 10) (.pow d1 2)
def d453 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d447 (.pow d392 9)) d393) (.mul (.mul d448 (.pow d392 4)) (.pow d393 6))) (.mul d449 (.pow d392 10))) (.mul (.mul d450 (.pow d392 5)) (.pow d393 5))) (.mul d449 (.pow d393 10))) (.mul (.mul d451 (.pow d392 6)) (.pow d393 4))) (.mul (.mul d452 d392) (.pow d393 9)))
def d454 : Expr 2 := .sub (.mul (.num 9) (.mul (.pow d3 5) d2)) (.mul (.num 2016) (.mul (.pow d3 2) (.pow d2 6)))
def d455 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d0) (.pow d392 10)) d393) (.mul (.mul (.mul (.num 66) d0) (.pow d392 5)) (.pow d393 6))) (.mul d0 (.pow d393 11))) (.mul d1 (.pow d392 11))) (.mul (.mul (.mul (.num 66) d1) (.pow d392 6)) (.pow d393 5))) (.mul (.mul (.mul (.num 11) d1) d392) (.pow d393 10)))
def d456 : Expr 2 := .sub (.mul (.num 10) (.mul (.mul d4 (.pow d3 4)) d2)) (.mul (.num 5120) (.mul (.mul d4 d3) (.pow d2 6)))
def d457 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d392 11) d393) (.mul (.mul (.num 11) (.pow d392 6)) (.pow d393 6))) (.mul d392 (.pow d393 11)))
def d458 : Expr 2 := .add (.add (.neg (.mul (.num 11) (.mul (.pow d3 6) d2))) (.mul (.num 11264) (.mul (.pow d3 3) (.pow d2 6)))) (.mul (.num 102400) (.pow d2 11))
def d459 : Expr 2 := .mul (.num 20736) (.pow d0 4)
def d460 : Expr 2 := .mul d459 (.add (.add (.add (.mul (.neg (.num 57)) (.pow d1 15)) (.mul (.mul (.num 247) (.pow d1 10)) (.pow d0 5))) (.mul (.mul (.num 171) (.pow d1 5)) (.pow d0 10))) (.pow d0 15))
def d461 : Expr 2 := .mul (.num 20736) (.pow d1 4)
def d462 : Expr 2 := .mul d461 (.sub (.sub (.add (.neg (.pow d1 15)) (.mul (.mul (.num 171) (.pow d1 10)) (.pow d0 5))) (.mul (.mul (.num 247) (.pow d1 5)) (.pow d0 10))) (.mul (.num 57) (.pow d0 15)))
def d463 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d460) (.pow d1 10)) d0) (.mul (.mul (.mul (.num 66) d460) (.pow d1 5)) (.pow d0 6))) (.mul d460 (.pow d0 11))) (.mul d462 (.pow d1 11))) (.mul (.mul (.mul (.num 66) d462) (.pow d1 6)) (.pow d0 5))) (.mul (.mul (.mul (.num 11) d462) d1) (.pow d0 10)))
def d464 : Expr 2 := .mul (.num 2985984) (.sub (.add (.add (.add (.sub (.neg (.pow d1 30)) (.mul (.mul (.num 522) (.pow d1 25)) (.pow d0 5))) (.mul (.mul (.num 10005) (.pow d1 20)) (.pow d0 10))) (.mul (.mul (.num 10005) (.pow d1 10)) (.pow d0 20))) (.mul (.mul (.num 522) (.pow d1 5)) (.pow d0 25))) (.pow d0 30))
def d465 : Expr 2 := .neg d464
def d466 : Expr 2 := .mul (.mul (.num 2) d460) d462
def d467 : Expr 2 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d460 2)) (.pow d1 9)) d0) (.mul (.mul (.mul (.num 30) (.pow d460 2)) (.pow d1 4)) (.pow d0 6))) (.mul d466 (.pow d1 10))) (.mul (.mul (.mul (.mul (.num 72) d460) d462) (.pow d1 5)) (.pow d0 5))) (.mul d466 (.pow d0 10))) (.mul (.mul (.mul (.num 30) (.pow d462 2)) (.pow d1 6)) (.pow d0 4))
def d468 : Expr 2 := .mul (.neg (.num 144)) (.sub d467 (.mul (.mul (.mul (.num 10) (.pow d462 2)) d1) (.pow d0 9)))
def d469 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d1 11) d0) (.mul (.mul (.num 11) (.pow d1 6)) (.pow d0 6))) (.mul d1 (.pow d0 11)))
def d470 : Expr 2 := .neg (.pow d469 4)
def d471 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) (.pow d460 3)) (.pow d1 8)) d0) (.mul (.mul (.mul (.num 12) (.pow d460 3)) (.pow d1 3)) (.pow d0 6))) (.mul (.mul (.mul (.num 3) (.pow d460 2)) d462) (.pow d1 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d460 2)) d462) (.pow d1 4)) (.pow d0 5))) (.mul (.mul (.mul (.mul (.num 54) d460) (.pow d462 2)) (.pow d1 5)) (.pow d0 4))
def d472 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub d471 (.mul (.mul (.mul (.num 3) d460) (.pow d462 2)) (.pow d0 9))) (.mul (.mul (.mul (.num 12) (.pow d462 3)) (.pow d1 6)) (.pow d0 3))) (.mul (.mul (.mul (.num 9) (.pow d462 3)) d1) (.pow d0 8)))
def d473 : Expr 2 := .mul d464 (.pow d469 3)
def d474 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d460 4)) (.pow d1 7)) d0) (.mul (.mul (.mul (.num 4) (.pow d460 4)) (.pow d1 2)) (.pow d0 6))) (.mul (.mul (.mul (.num 4) (.pow d460 3)) d462) (.pow d1 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d460 3)) d462) (.pow d1 3)) (.pow d0 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d460 2)) (.pow d462 2)) (.pow d1 4)) (.pow d0 4))
def d475 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d474 (.mul (.mul (.mul (.mul (.num 32) d460) (.pow d462 3)) (.pow d1 5)) (.pow d0 3))) (.mul (.mul (.mul (.num 4) d460) (.pow d462 3)) (.pow d0 8))) (.mul (.mul (.mul (.num 4) (.pow d462 4)) (.pow d1 6)) (.pow d0 2))) (.mul (.mul (.mul (.num 8) (.pow d462 4)) d1) (.pow d0 7)))
def d476 : Expr 2 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d1 20) (.mul (.mul (.num 228) (.pow d1 15)) (.pow d0 5))) (.mul (.mul (.num 494) (.pow d1 10)) (.pow d0 10))) (.mul (.mul (.num 228) (.pow d1 5)) (.pow d0 15))) (.pow d0 20))
def d477 : Expr 2 := .add (.mul (.num 4) (.mul (.pow d476 3) (.pow d469 2))) (.pow d469 7)
def d478 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 7) (.pow d460 5)) (.pow d1 6)) d0) (.mul (.mul (.pow d460 5) d1) (.pow d0 6))) (.mul (.mul (.mul (.num 5) (.pow d460 4)) d462) (.pow d1 7))) (.mul (.mul (.mul (.mul (.num 15) (.pow d460 4)) d462) (.pow d1 2)) (.pow d0 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow d460 3)) (.pow d462 2)) (.pow d1 3)) (.pow d0 4))
def d479 : Expr 2 := .sub (.add (.sub (.add (.add d478 (.mul (.mul (.mul (.mul (.num 50) (.pow d460 2)) (.pow d462 3)) (.pow d1 4)) (.pow d0 3))) (.mul (.mul (.mul (.mul (.num 15) d460) (.pow d462 4)) (.pow d1 5)) (.pow d0 2))) (.mul (.mul (.mul (.num 5) d460) (.pow d462 4)) (.pow d0 7))) (.mul (.mul (.pow d462 5) (.pow d1 6)) d0)) (.mul (.mul (.mul (.num 7) (.pow d462 5)) d1) (.pow d0 6))
def d480 : Expr 2 := .mul (.neg (.num 144)) d479
def d481 : Expr 2 := .sub (.neg (.mul (.num 12) (.mul (.mul d464 (.pow d476 3)) d469))) (.mul d464 (.pow d469 6))
def d482 : Expr 2 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d460 6)) (.pow d1 5)) d0) (.mul (.pow d460 6) (.pow d0 6))) (.mul (.mul (.mul (.num 42) (.pow d460 5)) d462) (.pow d1 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d460 5)) d462) d1) (.pow d0 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d460 4)) (.pow d462 2)) (.pow d1 2)) (.pow d0 4))
def d483 : Expr 2 := .sub (.add (.add (.add d482 (.mul (.mul (.mul (.mul (.num 400) (.pow d460 3)) (.pow d462 3)) (.pow d1 3)) (.pow d0 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d460 2)) (.pow d462 4)) (.pow d1 4)) (.pow d0 2))) (.mul (.mul (.mul (.mul (.num 36) d460) (.pow d462 5)) (.pow d1 5)) d0)) (.mul (.mul (.mul (.num 42) d460) (.pow d462 5)) (.pow d0 6))
def d484 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add d483 (.mul (.pow d462 6) (.pow d1 6))) (.mul (.mul (.mul (.num 42) (.pow d462 6)) d1) (.pow d0 5)))
def d485 : Expr 2 := .sub (.sub (.neg (.mul (.num 144) (.pow d476 6))) (.mul (.num 196) (.mul (.pow d476 3) (.pow d469 5)))) (.mul (.num 7) (.pow d469 10))
def d486 : Expr 2 := .mul d461 (.add (.add (.add (.mul (.neg (.num 57)) (.pow d0 15)) (.mul (.mul (.num 247) (.pow d0 10)) (.pow d1 5))) (.mul (.mul (.num 171) (.pow d0 5)) (.pow d1 10))) (.pow d1 15))
def d487 : Expr 2 := .mul d459 (.sub (.sub (.add (.neg (.pow d0 15)) (.mul (.mul (.num 171) (.pow d0 10)) (.pow d1 5))) (.mul (.mul (.num 247) (.pow d0 5)) (.pow d1 10))) (.mul (.num 57) (.pow d1 15)))
def d488 : Expr 2 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d413 (.pow d486 6)) d487) (.mul (.mul (.pow d0 5) d486) (.pow d487 6))) (.mul d414 (.pow d486 7))) (.mul (.mul d415 (.pow d486 2)) (.pow d487 5))) (.mul (.mul d416 (.pow d486 3)) (.pow d487 4))) (.mul (.mul d417 (.pow d486 4)) (.pow d487 3))) (.mul (.mul d418 (.pow d486 5)) (.pow d487 2))) (.mul d419 (.pow d487 7))
def d489 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add d488 (.mul (.mul (.pow d1 5) (.pow d486 6)) d487)) (.mul (.mul d421 d486) (.pow d487 6)))
def d490 : Expr 2 := .add (.mul (.num 52) (.mul (.mul d4 (.pow d3 3)) (.pow d2 4))) (.mul d4 (.pow d2 9))
def d491 : Expr 2 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d424 (.pow d486 7)) d487) (.mul (.mul d425 (.pow d486 2)) (.pow d487 6))) (.mul d426 (.pow d486 8))) (.mul (.mul d427 (.pow d486 3)) (.pow d487 5))) (.mul (.mul d428 (.pow d486 4)) (.pow d487 4))) (.mul (.mul d429 (.pow d486 5)) (.pow d487 3))) (.mul d430 (.pow d487 8))) (.mul (.mul d431 (.pow d486 6)) (.pow d487 2))
def d492 : Expr 2 := .mul (.neg (.num 144)) (.sub d491 (.mul (.mul d433 d486) (.pow d487 7)))
def d493 : Expr 2 := .add (.add (.neg (.mul (.num 48) (.mul (.pow d3 6) (.pow d2 3)))) (.mul (.num 88) (.mul (.pow d3 3) (.pow d2 8)))) (.pow d2 13)
def d494 : Expr 2 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d436 (.pow d486 8)) d487) (.mul (.mul d437 (.pow d486 3)) (.pow d487 6))) (.mul d438 (.pow d486 9))) (.mul (.mul d439 (.pow d486 4)) (.pow d487 5))) (.mul (.mul d440 (.pow d486 5)) (.pow d487 4))) (.mul d441 (.pow d487 9))) (.mul (.mul d442 (.pow d486 6)) (.pow d487 3))) (.mul (.mul d443 d486) (.pow d487 8))
def d495 : Expr 2 := .mul (.neg (.num 144)) d494
def d496 : Expr 2 := .sub (.sub (.mul (.num 432) (.mul (.mul d4 (.pow d3 6)) (.pow d2 2))) (.mul (.num 136) (.mul (.mul d4 (.pow d3 3)) (.pow d2 7)))) (.mul d4 (.pow d2 12))
def d497 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d447 (.pow d486 9)) d487) (.mul (.mul d448 (.pow d486 4)) (.pow d487 6))) (.mul d449 (.pow d486 10))) (.mul (.mul d450 (.pow d486 5)) (.pow d487 5))) (.mul d449 (.pow d487 10))) (.mul (.mul d451 (.pow d486 6)) (.pow d487 4))) (.mul (.mul d452 d486) (.pow d487 9)))
def d498 : Expr 2 := .sub (.sub (.add (.mul (.num 3456) (.mul (.pow d3 9) d2)) (.mul (.num 1232) (.mul (.pow d3 6) (.pow d2 6)))) (.mul (.num 200) (.mul (.pow d3 3) (.pow d2 11)))) (.pow d2 16)
def d499 : Expr 2 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d0) (.pow d486 10)) d487) (.mul (.mul (.mul (.num 66) d0) (.pow d486 5)) (.pow d487 6))) (.mul d0 (.pow d487 11))) (.mul d1 (.pow d486 11))) (.mul (.mul (.mul (.num 66) d1) (.pow d486 6)) (.pow d487 5))) (.mul (.mul (.mul (.num 11) d1) d486) (.pow d487 10)))
def d500 : Expr 2 := .add (.add (.sub (.neg (.mul (.num 20736) (.mul d4 (.pow d3 9)))) (.mul (.num 3312) (.mul (.mul d4 (.pow d3 6)) (.pow d2 5)))) (.mul (.num 280) (.mul (.mul d4 (.pow d3 3)) (.pow d2 10)))) (.mul d4 (.pow d2 15))
def d501 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d460 11) d462) (.mul (.mul (.num 11) (.pow d460 6)) (.pow d462 6))) (.mul d460 (.pow d462 11)))
def d502 : Expr 2 := .add (.add (.sub (.neg (.mul (.num 98496) (.mul (.pow d476 9) (.pow d469 4)))) (.mul (.num 6992) (.mul (.pow d476 6) (.pow d469 9)))) (.mul (.num 380) (.mul (.pow d476 3) (.pow d469 14)))) (.pow d469 19)
def d503 : Expr 6 := .var ⟨4, by decide⟩
def d504 : Expr 6 := .var ⟨0, by decide⟩
def d505 : Expr 6 := .var ⟨1, by decide⟩
def d506 : Expr 6 := .var ⟨5, by decide⟩
def d507 : Expr 6 := .var ⟨2, by decide⟩
def d508 : Expr 6 := .var ⟨3, by decide⟩
def d509 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d507) (.pow d504 10)) d505) (.mul (.mul (.mul (.num 66) d507) (.pow d504 5)) (.pow d505 6))) (.mul d507 (.pow d505 11))) (.mul d508 (.pow d504 11))) (.mul (.mul (.mul (.num 66) d508) (.pow d504 6)) (.pow d505 5))) (.mul (.mul (.mul (.num 11) d508) d504) (.pow d505 10)))
def d510 : Expr 6 := .mul (.num 10) (.pow d507 2)
def d511 : Expr 6 := .mul (.num 30) (.pow d507 2)
def d512 : Expr 6 := .mul (.mul (.num 2) d507) d508
def d513 : Expr 6 := .mul (.mul (.num 72) d507) d508
def d514 : Expr 6 := .mul (.num 30) (.pow d508 2)
def d515 : Expr 6 := .mul (.num 10) (.pow d508 2)
def d516 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d510 (.pow d504 9)) d505) (.mul (.mul d511 (.pow d504 4)) (.pow d505 6))) (.mul d512 (.pow d504 10))) (.mul (.mul d513 (.pow d504 5)) (.pow d505 5))) (.mul d512 (.pow d505 10))) (.mul (.mul d514 (.pow d504 6)) (.pow d505 4))) (.mul (.mul d515 d504) (.pow d505 9)))
def d517 : Expr 6 := .mul (.num 9) (.pow d507 3)
def d518 : Expr 6 := .mul (.num 12) (.pow d507 3)
def d519 : Expr 6 := .mul (.mul (.num 3) (.pow d507 2)) d508
def d520 : Expr 6 := .mul (.mul (.num 54) (.pow d507 2)) d508
def d521 : Expr 6 := .mul (.mul (.num 54) d507) (.pow d508 2)
def d522 : Expr 6 := .mul (.mul (.num 3) d507) (.pow d508 2)
def d523 : Expr 6 := .mul (.num 12) (.pow d508 3)
def d524 : Expr 6 := .mul (.num 9) (.pow d508 3)
def d525 : Expr 6 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d517 (.pow d504 8)) d505) (.mul (.mul d518 (.pow d504 3)) (.pow d505 6))) (.mul d519 (.pow d504 9))) (.mul (.mul d520 (.pow d504 4)) (.pow d505 5))) (.mul (.mul d521 (.pow d504 5)) (.pow d505 4))) (.mul d522 (.pow d505 9))) (.mul (.mul d523 (.pow d504 6)) (.pow d505 3))) (.mul (.mul d524 d504) (.pow d505 8))
def d526 : Expr 6 := .mul (.neg (.num 144)) d525
def d527 : Expr 6 := .mul (.num 8) (.pow d507 4)
def d528 : Expr 6 := .mul (.num 4) (.pow d507 4)
def d529 : Expr 6 := .mul (.mul (.num 4) (.pow d507 3)) d508
def d530 : Expr 6 := .mul (.mul (.num 32) (.pow d507 3)) d508
def d531 : Expr 6 := .mul (.mul (.num 60) (.pow d507 2)) (.pow d508 2)
def d532 : Expr 6 := .mul (.mul (.num 32) d507) (.pow d508 3)
def d533 : Expr 6 := .mul (.mul (.num 4) d507) (.pow d508 3)
def d534 : Expr 6 := .mul (.num 4) (.pow d508 4)
def d535 : Expr 6 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d527 (.pow d504 7)) d505) (.mul (.mul d528 (.pow d504 2)) (.pow d505 6))) (.mul d529 (.pow d504 8))) (.mul (.mul d530 (.pow d504 3)) (.pow d505 5))) (.mul (.mul d531 (.pow d504 4)) (.pow d505 4))) (.mul (.mul d532 (.pow d504 5)) (.pow d505 3))) (.mul d533 (.pow d505 8))) (.mul (.mul d534 (.pow d504 6)) (.pow d505 2))
def d536 : Expr 6 := .mul (.num 8) (.pow d508 4)
def d537 : Expr 6 := .mul (.neg (.num 144)) (.sub d535 (.mul (.mul d536 d504) (.pow d505 7)))
def d538 : Expr 6 := .mul (.num 7) (.pow d507 5)
def d539 : Expr 6 := .mul (.mul (.num 5) (.pow d507 4)) d508
def d540 : Expr 6 := .mul (.mul (.num 15) (.pow d507 4)) d508
def d541 : Expr 6 := .mul (.mul (.num 50) (.pow d507 3)) (.pow d508 2)
def d542 : Expr 6 := .mul (.mul (.num 50) (.pow d507 2)) (.pow d508 3)
def d543 : Expr 6 := .mul (.mul (.num 15) d507) (.pow d508 4)
def d544 : Expr 6 := .mul (.mul (.num 5) d507) (.pow d508 4)
def d545 : Expr 6 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d538 (.pow d504 6)) d505) (.mul (.mul (.pow d507 5) d504) (.pow d505 6))) (.mul d539 (.pow d504 7))) (.mul (.mul d540 (.pow d504 2)) (.pow d505 5))) (.mul (.mul d541 (.pow d504 3)) (.pow d505 4))) (.mul (.mul d542 (.pow d504 4)) (.pow d505 3))) (.mul (.mul d543 (.pow d504 5)) (.pow d505 2))) (.mul d544 (.pow d505 7))
def d546 : Expr 6 := .mul (.num 7) (.pow d508 5)
def d547 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add d545 (.mul (.mul (.pow d508 5) (.pow d504 6)) d505)) (.mul (.mul d546 d504) (.pow d505 6)))
def d548 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d507 6)) (.pow d504 5)) d505) (.mul (.pow d507 6) (.pow d505 6))) (.mul (.mul (.mul (.num 42) (.pow d507 5)) d508) (.pow d504 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d507 5)) d508) d504) (.pow d505 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d507 4)) (.pow d508 2)) (.pow d504 2)) (.pow d505 4))
def d549 : Expr 6 := .sub (.add (.add (.add d548 (.mul (.mul (.mul (.mul (.num 400) (.pow d507 3)) (.pow d508 3)) (.pow d504 3)) (.pow d505 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d507 2)) (.pow d508 4)) (.pow d504 4)) (.pow d505 2))) (.mul (.mul (.mul (.mul (.num 36) d507) (.pow d508 5)) (.pow d504 5)) d505)) (.mul (.mul (.mul (.num 42) d507) (.pow d508 5)) (.pow d505 6))
def d550 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add d549 (.mul (.pow d508 6) (.pow d504 6))) (.mul (.mul (.mul (.num 42) (.pow d508 6)) d504) (.pow d505 5)))
def d551 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 7) (.pow d504 5)) (.pow d507 6)) d508) (.mul (.mul (.pow d504 5) d507) (.pow d508 6))) (.mul (.mul (.mul (.num 5) (.pow d504 4)) d505) (.pow d507 7))) (.mul (.mul (.mul (.mul (.num 15) (.pow d504 4)) d505) (.pow d507 2)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow d504 3)) (.pow d505 2)) (.pow d507 3)) (.pow d508 4))
def d552 : Expr 6 := .sub (.add (.sub (.add (.add d551 (.mul (.mul (.mul (.mul (.num 50) (.pow d504 2)) (.pow d505 3)) (.pow d507 4)) (.pow d508 3))) (.mul (.mul (.mul (.mul (.num 15) d504) (.pow d505 4)) (.pow d507 5)) (.pow d508 2))) (.mul (.mul (.mul (.num 5) d504) (.pow d505 4)) (.pow d508 7))) (.mul (.mul (.pow d505 5) (.pow d507 6)) d508)) (.mul (.mul (.mul (.num 7) (.pow d505 5)) d507) (.pow d508 6))
def d553 : Expr 6 := .mul (.neg (.num 144)) d552
def d554 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d504 4)) (.pow d507 7)) d508) (.mul (.mul (.mul (.num 4) (.pow d504 4)) (.pow d507 2)) (.pow d508 6))) (.mul (.mul (.mul (.num 4) (.pow d504 3)) d505) (.pow d507 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d504 3)) d505) (.pow d507 3)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d504 2)) (.pow d505 2)) (.pow d507 4)) (.pow d508 4))
def d555 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d554 (.mul (.mul (.mul (.mul (.num 32) d504) (.pow d505 3)) (.pow d507 5)) (.pow d508 3))) (.mul (.mul (.mul (.num 4) d504) (.pow d505 3)) (.pow d508 8))) (.mul (.mul (.mul (.num 4) (.pow d505 4)) (.pow d507 6)) (.pow d508 2))) (.mul (.mul (.mul (.num 8) (.pow d505 4)) d507) (.pow d508 7)))
def d556 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) (.pow d504 3)) (.pow d507 8)) d508) (.mul (.mul (.mul (.num 12) (.pow d504 3)) (.pow d507 3)) (.pow d508 6))) (.mul (.mul (.mul (.num 3) (.pow d504 2)) d505) (.pow d507 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d504 2)) d505) (.pow d507 4)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 54) d504) (.pow d505 2)) (.pow d507 5)) (.pow d508 4))
def d557 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub d556 (.mul (.mul (.mul (.num 3) d504) (.pow d505 2)) (.pow d508 9))) (.mul (.mul (.mul (.num 12) (.pow d505 3)) (.pow d507 6)) (.pow d508 3))) (.mul (.mul (.mul (.num 9) (.pow d505 3)) d507) (.pow d508 8)))
def d558 : Expr 6 := .mul (.mul (.num 2) d504) d505
def d559 : Expr 6 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d504 2)) (.pow d507 9)) d508) (.mul (.mul (.mul (.num 30) (.pow d504 2)) (.pow d507 4)) (.pow d508 6))) (.mul d558 (.pow d507 10))) (.mul (.mul (.mul (.mul (.num 72) d504) d505) (.pow d507 5)) (.pow d508 5))) (.mul d558 (.pow d508 10))) (.mul (.mul (.mul (.num 30) (.pow d505 2)) (.pow d507 6)) (.pow d508 4))
def d560 : Expr 6 := .mul (.neg (.num 144)) (.sub d559 (.mul (.mul (.mul (.num 10) (.pow d505 2)) d507) (.pow d508 9)))
def d561 : Expr 6 := .add (.mul (.pow d503 6) (.mul (.num 210) d537)) (.mul d506 (.add (.mul (.pow d503 5) (.mul (.num 252) d547)) (.mul d506 (.add (.mul (.pow d503 4) (.mul (.num 30) d550)) (.mul d506 (.add (.mul (.pow d503 3) (.mul (.num 120) d553)) (.mul d506 (.add (.mul (.pow d503 2) (.mul (.num 45) d555)) (.mul d506 (.add (.mul (.pow d503 1) (.mul (.num 10) d557)) (.mul d506 d560)))))))))))
def d562 : Expr 6 := .add (.mul (.pow d503 10) (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d504 11) d505) (.mul (.mul (.num 11) (.pow d504 6)) (.pow d505 6))) (.mul d504 (.pow d505 11))))) (.mul d506 (.add (.mul (.pow d503 9) (.mul (.num 10) d509)) (.mul d506 (.add (.mul (.pow d503 8) (.mul (.num 45) d516)) (.mul d506 (.add (.mul (.pow d503 7) (.mul (.num 120) d526)) (.mul d506 d561)))))))
def d563 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d504) (.pow d507 10)) d508) (.mul (.mul (.mul (.num 66) d504) (.pow d507 5)) (.pow d508 6))) (.mul d504 (.pow d508 11))) (.mul d505 (.pow d507 11))) (.mul (.mul (.mul (.num 66) d505) (.pow d507 6)) (.pow d508 5))) (.mul (.mul (.mul (.num 11) d505) d507) (.pow d508 10)))
def d564 : Expr 6 := .add (.mul (.pow d503 6) (.mul (.num 210) d547)) (.mul d506 (.add (.mul (.pow d503 5) (.mul (.num 36) d550)) (.mul d506 (.add (.mul (.pow d503 4) (.mul (.num 210) d553)) (.mul d506 (.add (.mul (.pow d503 3) (.mul (.num 120) d555)) (.mul d506 (.add (.mul (.pow d503 2) (.mul (.num 45) d557)) (.mul d506 (.add (.mul (.pow d503 1) (.mul (.num 10) d560)) (.mul d506 d563)))))))))))
def d565 : Expr 6 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d507 11) d508) (.mul (.mul (.num 11) (.pow d507 6)) (.pow d508 6))) (.mul d507 (.pow d508 11)))
def d566 : Expr 6 := .add (.mul (.pow d503 6) (.mul (.num 30) d550)) (.mul d506 (.add (.mul (.pow d503 5) (.mul (.num 252) d553)) (.mul d506 (.add (.mul (.pow d503 4) (.mul (.num 210) d555)) (.mul d506 (.add (.mul (.pow d503 3) (.mul (.num 120) d557)) (.mul d506 (.add (.mul (.pow d503 2) (.mul (.num 45) d560)) (.mul d506 (.add (.mul (.pow d503 1) (.mul (.num 10) d563)) (.mul d506 d565)))))))))))
def d567 : Expr 6 := .add (.add (.mul (.pow d503 2) d562) (.mul d506 (.mul (.num 2) (.mul d503 (.add (.mul (.pow d503 10) d509) (.mul d506 (.add (.mul (.pow d503 9) (.mul (.num 10) d516)) (.mul d506 (.add (.mul (.pow d503 8) (.mul (.num 45) d526)) (.mul d506 (.add (.mul (.pow d503 7) (.mul (.num 120) d537)) (.mul d506 d564)))))))))))) (.mul d506 (.mul d506 (.add (.mul (.pow d503 10) d516) (.mul d506 (.add (.mul (.pow d503 9) (.mul (.num 10) d526)) (.mul d506 (.add (.mul (.pow d503 8) (.mul (.num 45) d537)) (.mul d506 (.add (.mul (.pow d503 7) (.mul (.num 120) d547)) (.mul d506 d566))))))))))
def d568 : Expr 6 := .add (.mul d503 d504) (.mul d506 d507)
def d569 : Expr 6 := .add (.mul d503 d505) (.mul d506 d508)
def d570 : Expr 6 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d568 11) d569) (.mul (.mul (.num 11) (.pow d568 6)) (.pow d569 6))) (.mul d568 (.pow d569 11)))
def d571 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d503) (.pow d507 10)) d508) (.mul (.mul (.mul (.num 66) d503) (.pow d507 5)) (.pow d508 6))) (.mul d503 (.pow d508 11))) (.mul d506 (.pow d507 11))) (.mul (.mul (.mul (.num 66) d506) (.pow d507 6)) (.pow d508 5))) (.mul (.mul (.mul (.num 11) d506) d507) (.pow d508 10)))
def d572 : Expr 6 := .mul (.mul (.num 2) d503) d506
def d573 : Expr 6 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d503 2)) (.pow d507 9)) d508) (.mul (.mul (.mul (.num 30) (.pow d503 2)) (.pow d507 4)) (.pow d508 6))) (.mul d572 (.pow d507 10))) (.mul (.mul (.mul (.mul (.num 72) d503) d506) (.pow d507 5)) (.pow d508 5))) (.mul d572 (.pow d508 10))) (.mul (.mul (.mul (.num 30) (.pow d506 2)) (.pow d507 6)) (.pow d508 4))
def d574 : Expr 6 := .mul (.neg (.num 144)) (.sub d573 (.mul (.mul (.mul (.num 10) (.pow d506 2)) d507) (.pow d508 9)))
def d575 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 9) (.pow d503 3)) (.pow d507 8)) d508) (.mul (.mul (.mul (.num 12) (.pow d503 3)) (.pow d507 3)) (.pow d508 6))) (.mul (.mul (.mul (.num 3) (.pow d503 2)) d506) (.pow d507 9))) (.mul (.mul (.mul (.mul (.num 54) (.pow d503 2)) d506) (.pow d507 4)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 54) d503) (.pow d506 2)) (.pow d507 5)) (.pow d508 4))
def d576 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub d575 (.mul (.mul (.mul (.num 3) d503) (.pow d506 2)) (.pow d508 9))) (.mul (.mul (.mul (.num 12) (.pow d506 3)) (.pow d507 6)) (.pow d508 3))) (.mul (.mul (.mul (.num 9) (.pow d506 3)) d507) (.pow d508 8)))
def d577 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 8) (.pow d503 4)) (.pow d507 7)) d508) (.mul (.mul (.mul (.num 4) (.pow d503 4)) (.pow d507 2)) (.pow d508 6))) (.mul (.mul (.mul (.num 4) (.pow d503 3)) d506) (.pow d507 8))) (.mul (.mul (.mul (.mul (.num 32) (.pow d503 3)) d506) (.pow d507 3)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 60) (.pow d503 2)) (.pow d506 2)) (.pow d507 4)) (.pow d508 4))
def d578 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add d577 (.mul (.mul (.mul (.mul (.num 32) d503) (.pow d506 3)) (.pow d507 5)) (.pow d508 3))) (.mul (.mul (.mul (.num 4) d503) (.pow d506 3)) (.pow d508 8))) (.mul (.mul (.mul (.num 4) (.pow d506 4)) (.pow d507 6)) (.pow d508 2))) (.mul (.mul (.mul (.num 8) (.pow d506 4)) d507) (.pow d508 7)))
def d579 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 7) (.pow d503 5)) (.pow d507 6)) d508) (.mul (.mul (.pow d503 5) d507) (.pow d508 6))) (.mul (.mul (.mul (.num 5) (.pow d503 4)) d506) (.pow d507 7))) (.mul (.mul (.mul (.mul (.num 15) (.pow d503 4)) d506) (.pow d507 2)) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 50) (.pow d503 3)) (.pow d506 2)) (.pow d507 3)) (.pow d508 4))
def d580 : Expr 6 := .sub (.add (.sub (.add (.add d579 (.mul (.mul (.mul (.mul (.num 50) (.pow d503 2)) (.pow d506 3)) (.pow d507 4)) (.pow d508 3))) (.mul (.mul (.mul (.mul (.num 15) d503) (.pow d506 4)) (.pow d507 5)) (.pow d508 2))) (.mul (.mul (.mul (.num 5) d503) (.pow d506 4)) (.pow d508 7))) (.mul (.mul (.pow d506 5) (.pow d507 6)) d508)) (.mul (.mul (.mul (.num 7) (.pow d506 5)) d507) (.pow d508 6))
def d581 : Expr 6 := .mul (.neg (.num 144)) d580
def d582 : Expr 6 := .add (.add (.add (.add (.mul (.mul (.mul (.num 42) (.pow d503 6)) (.pow d507 5)) d508) (.mul (.pow d503 6) (.pow d508 6))) (.mul (.mul (.mul (.num 42) (.pow d503 5)) d506) (.pow d507 6))) (.mul (.mul (.mul (.mul (.num 36) (.pow d503 5)) d506) d507) (.pow d508 5))) (.mul (.mul (.mul (.mul (.num 225) (.pow d503 4)) (.pow d506 2)) (.pow d507 2)) (.pow d508 4))
def d583 : Expr 6 := .sub (.add (.add (.add d582 (.mul (.mul (.mul (.mul (.num 400) (.pow d503 3)) (.pow d506 3)) (.pow d507 3)) (.pow d508 3))) (.mul (.mul (.mul (.mul (.num 225) (.pow d503 2)) (.pow d506 4)) (.pow d507 4)) (.pow d508 2))) (.mul (.mul (.mul (.mul (.num 36) d503) (.pow d506 5)) (.pow d507 5)) d508)) (.mul (.mul (.mul (.num 42) d503) (.pow d506 5)) (.pow d508 6))
def d584 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add d583 (.mul (.pow d506 6) (.pow d507 6))) (.mul (.mul (.mul (.num 42) (.pow d506 6)) d507) (.pow d508 5)))
def d585 : Expr 6 := .sub (.add (.add (.add (.add (.add (.add (.mul (.mul d538 (.pow d503 6)) d506) (.mul (.mul (.pow d507 5) d503) (.pow d506 6))) (.mul d539 (.pow d503 7))) (.mul (.mul d540 (.pow d503 2)) (.pow d506 5))) (.mul (.mul d541 (.pow d503 3)) (.pow d506 4))) (.mul (.mul d542 (.pow d503 4)) (.pow d506 3))) (.mul (.mul d543 (.pow d503 5)) (.pow d506 2))) (.mul d544 (.pow d506 7))
def d586 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add d585 (.mul (.mul (.pow d508 5) (.pow d503 6)) d506)) (.mul (.mul d546 d503) (.pow d506 6)))
def d587 : Expr 6 := .add (.sub (.add (.add (.add (.add (.add (.mul (.mul d527 (.pow d503 7)) d506) (.mul (.mul d528 (.pow d503 2)) (.pow d506 6))) (.mul d529 (.pow d503 8))) (.mul (.mul d530 (.pow d503 3)) (.pow d506 5))) (.mul (.mul d531 (.pow d503 4)) (.pow d506 4))) (.mul (.mul d532 (.pow d503 5)) (.pow d506 3))) (.mul d533 (.pow d506 8))) (.mul (.mul d534 (.pow d503 6)) (.pow d506 2))
def d588 : Expr 6 := .mul (.neg (.num 144)) (.sub d587 (.mul (.mul d536 d503) (.pow d506 7)))
def d589 : Expr 6 := .sub (.add (.sub (.add (.add (.add (.add (.mul (.mul d517 (.pow d503 8)) d506) (.mul (.mul d518 (.pow d503 3)) (.pow d506 6))) (.mul d519 (.pow d503 9))) (.mul (.mul d520 (.pow d503 4)) (.pow d506 5))) (.mul (.mul d521 (.pow d503 5)) (.pow d506 4))) (.mul d522 (.pow d506 9))) (.mul (.mul d523 (.pow d503 6)) (.pow d506 3))) (.mul (.mul d524 d503) (.pow d506 8))
def d590 : Expr 6 := .mul (.neg (.num 144)) d589
def d591 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.sub (.add (.add (.add (.mul (.mul d510 (.pow d503 9)) d506) (.mul (.mul d511 (.pow d503 4)) (.pow d506 6))) (.mul d512 (.pow d503 10))) (.mul (.mul d513 (.pow d503 5)) (.pow d506 5))) (.mul d512 (.pow d506 10))) (.mul (.mul d514 (.pow d503 6)) (.pow d506 4))) (.mul (.mul d515 d503) (.pow d506 9)))
def d592 : Expr 6 := .add (.mul (.pow d504 6) (.mul (.num 210) d578)) (.mul d505 (.add (.mul (.pow d504 5) (.mul (.num 252) d581)) (.mul d505 (.add (.mul (.pow d504 4) (.mul (.num 30) d584)) (.mul d505 (.add (.mul (.pow d504 3) (.mul (.num 120) d586)) (.mul d505 (.add (.mul (.pow d504 2) (.mul (.num 45) d588)) (.mul d505 (.add (.mul (.pow d504 1) (.mul (.num 10) d590)) (.mul d505 d591)))))))))))
def d593 : Expr 6 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d507) (.pow d503 10)) d506) (.mul (.mul (.mul (.num 66) d507) (.pow d503 5)) (.pow d506 6))) (.mul d507 (.pow d506 11))) (.mul d508 (.pow d503 11))) (.mul (.mul (.mul (.num 66) d508) (.pow d503 6)) (.pow d506 5))) (.mul (.mul (.mul (.num 11) d508) d503) (.pow d506 10)))
def d594 : Expr 6 := .mul d505 (.add (.mul (.pow d504 3) (.mul (.num 120) d590)) (.mul d505 (.add (.mul (.pow d504 2) (.mul (.num 45) d591)) (.mul d505 (.add (.mul (.pow d504 1) (.mul (.num 10) d593)) (.mul d505 (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d503 11) d506) (.mul (.mul (.num 11) (.pow d503 6)) (.pow d506 6))) (.mul d503 (.pow d506 11))))))))))
def d595 : Expr 6 := .add (.mul (.pow d504 9) (.mul (.num 10) d576)) (.mul d505 (.add (.mul (.pow d504 8) (.mul (.num 45) d578)) (.mul d505 (.add (.mul (.pow d504 7) (.mul (.num 120) d581)) (.mul d505 (.add (.mul (.pow d504 6) (.mul (.num 30) d584)) (.mul d505 (.add (.mul (.pow d504 5) (.mul (.num 252) d586)) (.mul d505 (.add (.mul (.pow d504 4) (.mul (.num 210) d588)) d594))))))))))
def d596 : Expr 6 := .add (.mul (.pow d504 6) (.mul (.num 210) d581)) (.mul d505 (.add (.mul (.pow d504 5) (.mul (.num 36) d584)) (.mul d505 (.add (.mul (.pow d504 4) (.mul (.num 210) d586)) (.mul d505 (.add (.mul (.pow d504 3) (.mul (.num 120) d588)) (.mul d505 (.add (.mul (.pow d504 2) (.mul (.num 45) d590)) (.mul d505 (.add (.mul (.pow d504 1) (.mul (.num 10) d591)) (.mul d505 d593)))))))))))
def d597 : Expr 6 := .sub (.mul (.add (.mul (.pow d504 10) d565) (.mul d505 (.add (.mul (.pow d504 9) (.mul (.num 10) d571)) (.mul d505 (.add (.mul (.pow d504 8) (.mul (.num 45) d574)) (.mul d505 (.add (.mul (.pow d504 7) (.mul (.num 120) d576)) (.mul d505 d592)))))))) (.add (.mul (.pow d504 10) d574) (.mul d505 d595))) (.pow (.add (.mul (.pow d504 10) d571) (.mul d505 (.add (.mul (.pow d504 9) (.mul (.num 10) d574)) (.mul d505 (.add (.mul (.pow d504 8) (.mul (.num 45) d576)) (.mul d505 (.add (.mul (.pow d504 7) (.mul (.num 120) d578)) (.mul d505 d596)))))))) 2)
def d598 : Expr 6 := .add (.mul d504 d507) (.mul d505 d503)
def d599 : Expr 6 := .add (.mul d504 d508) (.mul d505 d506)
def d600 : Expr 6 := .mul (.mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d598 20) (.mul (.mul (.num 228) (.pow d598 15)) (.pow d599 5))) (.mul (.mul (.num 494) (.pow d598 10)) (.pow d599 10))) (.mul (.mul (.num 228) (.pow d598 5)) (.pow d599 15))) (.pow d599 20))) (.pow (.sub (.mul d507 d506) (.mul d508 d503)) 2)
def d601 : Expr 1 := .var ⟨0, by decide⟩
def d602 : Expr 1 := .mul (.pow (.neg (.num 1)) 0) d601
def d603 : Expr 0 := .num 0
def d604 : Expr 0 := .mul (.pow (.neg (.num 1)) 1) d603
def d605 : Expr 2 := .mul d0 d1
def d606 : Expr 2 := .mul (.pow (.neg (.num 1)) 2) d605
def d607 : Expr 2 := .pow (.neg (.num 1)) 3
def d608 : Expr 2 := .mul d607 (.mul (.num 2) d605)
def d609 : Expr 2 := .mul (.neg (.num 1)) d0
def d610 : Expr 2 := .mul (.num 2) (.mul d609 d1)
def d611 : Expr 2 := .pow (.neg (.num 1)) 4
def d612 : Expr 2 := .neg (.mul (.num 3) (.mul (.pow d0 2) d1))
def d613 : Expr 2 := .mul d611 d612
def d614 : Expr 3 := .pow (.neg (.num 1)) 5
def d615 : Expr 3 := .mul d614 (.neg (.mul (.num 4) (.mul (.mul d7 d8) d9)))
def d616 : Expr 3 := .mul (.neg (.num 1)) d7
def d617 : Expr 3 := .neg (.mul (.num 4) (.mul (.mul d616 d8) d9))
def d618 : Expr 2 := .pow (.neg (.num 1)) 6
def d619 : Expr 2 := .add (.mul (.num 35) (.mul (.pow d0 3) d1)) (.mul (.num 80) (.pow d1 6))
def d620 : Expr 2 := .mul d618 d619
def d621 : Expr 3 := .pow (.neg (.num 1)) 7
def d622 : Expr 3 := .mul d621 (.mul (.num 6) (.mul (.mul d7 (.pow d8 2)) d9))
def d623 : Expr 3 := .mul (.num 6) (.mul (.mul d616 (.pow d8 2)) d9)
def d624 : Expr 2 := .pow (.neg (.num 1)) 8
def d625 : Expr 2 := .add (.neg (.mul (.num 7) (.mul (.pow d0 4) d1))) (.mul (.num 128) (.mul d0 (.pow d1 6)))
def d626 : Expr 2 := .mul d624 d625
def d627 : Expr 3 := .pow (.neg (.num 1)) 9
def d628 : Expr 3 := .mul (.mul d7 (.pow d8 3)) d9
def d629 : Expr 3 := .mul d627 (.add (.neg (.mul (.num 8) d628)) (.mul (.num 640) (.mul d7 (.pow d9 6))))
def d630 : Expr 3 := .mul d616 (.pow d8 3)
def d631 : Expr 3 := .mul d616 (.pow d9 6)
def d632 : Expr 3 := .add (.neg (.mul (.num 8) (.mul d630 d9))) (.mul (.num 640) d631)
def d633 : Expr 2 := .pow (.neg (.num 1)) 10
def d634 : Expr 2 := .sub (.mul (.num 9) (.mul (.pow d0 5) d1)) (.mul (.num 2016) (.mul (.pow d0 2) (.pow d1 6)))
def d635 : Expr 2 := .mul d633 d634
def d636 : Expr 3 := .pow (.neg (.num 1)) 11
def d637 : Expr 3 := .mul d636 (.sub (.mul (.num 10) (.mul (.mul d7 (.pow d8 4)) d9)) (.mul (.num 5120) (.mul (.mul d7 d8) (.pow d9 6))))
def d638 : Expr 3 := .sub (.mul (.num 10) (.mul (.mul d616 (.pow d8 4)) d9)) (.mul (.num 5120) (.mul (.mul d616 d8) (.pow d9 6)))
def d639 : Expr 2 := .pow (.neg (.num 1)) 12
def d640 : Expr 2 := .add (.add (.neg (.mul (.num 11) (.mul (.pow d0 6) d1))) (.mul (.num 11264) (.mul (.pow d0 3) (.pow d1 6)))) (.mul (.num 102400) (.pow d1 11))
def d641 : Expr 2 := .mul d639 d640
def d642 : Expr 1 := .mul (.pow (.neg (.num 1)) 1) (.neg d601)
def d643 : Expr 1 := .neg (.mul (.neg (.num 1)) d601)
def d644 : Expr 1 := .neg (.pow d601 4)
def d645 : Expr 1 := .mul (.pow (.neg (.num 1)) 2) d644
def d646 : Expr 2 := .mul d607 (.mul d0 (.pow d1 3))
def d647 : Expr 2 := .mul d609 (.pow d1 3)
def d648 : Expr 2 := .add (.mul (.num 4) (.mul (.pow d0 3) (.pow d1 2))) (.pow d1 7)
def d649 : Expr 2 := .mul d611 d648
def d650 : Expr 3 := .mul d614 (.sub (.neg (.mul (.num 12) d628)) (.mul d7 (.pow d9 6)))
def d651 : Expr 3 := .sub (.neg (.mul (.num 12) (.mul d630 d9))) d631
def d652 : Expr 2 := .sub (.sub (.neg (.mul (.num 144) (.pow d0 6))) (.mul (.num 196) (.mul (.pow d0 3) (.pow d1 5)))) (.mul (.num 7) (.pow d1 10))
def d653 : Expr 2 := .mul d618 d652
def d654 : Expr 3 := .mul d621 (.add (.mul (.num 52) (.mul (.mul d7 (.pow d8 3)) (.pow d9 4))) (.mul d7 (.pow d9 9)))
def d655 : Expr 3 := .add (.mul (.num 52) (.mul d630 (.pow d9 4))) (.mul d616 (.pow d9 9))
def d656 : Expr 2 := .add (.add (.neg (.mul (.num 48) (.mul (.pow d0 6) (.pow d1 3)))) (.mul (.num 88) (.mul (.pow d0 3) (.pow d1 8)))) (.pow d1 13)
def d657 : Expr 2 := .mul d624 d656
def d658 : Expr 3 := .mul d627 (.sub (.sub (.mul (.num 432) (.mul (.mul d7 (.pow d8 6)) (.pow d9 2))) (.mul (.num 136) (.mul (.mul d7 (.pow d8 3)) (.pow d9 7)))) (.mul d7 (.pow d9 12)))
def d659 : Expr 3 := .mul d616 (.pow d8 6)
def d660 : Expr 3 := .sub (.sub (.mul (.num 432) (.mul d659 (.pow d9 2))) (.mul (.num 136) (.mul d630 (.pow d9 7)))) (.mul d616 (.pow d9 12))
def d661 : Expr 2 := .sub (.sub (.add (.mul (.num 3456) (.mul (.pow d0 9) d1)) (.mul (.num 1232) (.mul (.pow d0 6) (.pow d1 6)))) (.mul (.num 200) (.mul (.pow d0 3) (.pow d1 11)))) (.pow d1 16)
def d662 : Expr 2 := .mul d633 d661
def d663 : Expr 3 := .mul d636 (.add (.add (.sub (.neg (.mul (.num 20736) (.mul d7 (.pow d8 9)))) (.mul (.num 3312) (.mul (.mul d7 (.pow d8 6)) (.pow d9 5)))) (.mul (.num 280) (.mul (.mul d7 (.pow d8 3)) (.pow d9 10)))) (.mul d7 (.pow d9 15)))
def d664 : Expr 3 := .add (.add (.sub (.neg (.mul (.num 20736) (.mul d616 (.pow d8 9)))) (.mul (.num 3312) (.mul d659 (.pow d9 5)))) (.mul (.num 280) (.mul d630 (.pow d9 10)))) (.mul d616 (.pow d9 15))
def d665 : Expr 2 := .add (.add (.sub (.neg (.mul (.num 98496) (.mul (.pow d0 9) (.pow d1 4)))) (.mul (.num 6992) (.mul (.pow d0 6) (.pow d1 9)))) (.mul (.num 380) (.mul (.pow d0 3) (.pow d1 14)))) (.pow d1 19)
def d666 : Expr 2 := .mul d639 d665

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq0_0 (xs : List R) :
    d5.eval (varsOfList 2 xs) = d6.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d5 d6 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq1_0 (xs : List R) :
    d10.eval (varsOfList 3 xs) = d12.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d10 d12 (hintsOfList [some [1, 0, 0], none, some [0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq2_0 (xs : List R) :
    d13.eval (varsOfList 3 xs) = d14.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d13 d14 (hintsOfList [some [1, 0, 0], none, some [0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq3_0 (xs : List R) :
    d21.eval (varsOfList 4 xs) = d30.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d21 d30 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq4_0 (xs : List R) :
    d32.eval (varsOfList 4 xs) = d39.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d32 d39 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq5_0 (xs : List R) :
    d46.eval (varsOfList 4 xs) = d47.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d46 d47 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq6_0 (xs : List R) :
    d55.eval (varsOfList 4 xs) = d56.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d55 d56 (hintsOfList [none, some [1, 1, 0, 0], none, some [8, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq7_0 (xs : List R) :
    d57.eval (varsOfList 4 xs) = d58.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d57 d58 (hintsOfList [none, some [1, 1, 0, 0], none, some [8, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq7_1 (xs : List R) :
    d59.eval (varsOfList 4 xs) = d60.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d59 d60 (hintsOfList [none, some [1, 1, 0, 0], none, some [8, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq8_0 (xs : List R) :
    d61.eval (varsOfList 4 xs) = d62.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d61 d62 (hintsOfList [none, some [1, 1, 0, 0], none, some [8, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq8_1 (xs : List R) :
    d65.eval (varsOfList 4 xs) = d66.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d65 d66 (hintsOfList [none, some [1, 1, 0, 0], none, some [8, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq9_0 (xs : List R) :
    d67.eval (varsOfList 4 xs) = d68.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d67 d68 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq9_1 (xs : List R) :
    d67.eval (varsOfList 4 xs) = d69.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d67 d69 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq10_0 (xs : List R) :
    d71.eval (varsOfList 4 xs) = d73.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d71 d73 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq10_1 (xs : List R) :
    d74.eval (varsOfList 4 xs) = d75.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d74 d75 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq11_0 (xs : List R) :
    d78.eval (varsOfList 4 xs) = d81.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d78 d81 (hintsOfList [none, none, some [0, 1, 1, 0], some [1, 0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_0 (xs : List R) :
    d11.eval (varsOfList 3 xs) = d82.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d11 d82 (hintsOfList [some [1, 0, 0], none, some [0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_1 (xs : List R) :
    d89.eval (varsOfList 5 xs) = d95.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d89 d95 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_2 (xs : List R) :
    d100.eval (varsOfList 5 xs) = d110.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d100 d110 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_3 (xs : List R) :
    d114.eval (varsOfList 5 xs) = d126.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d114 d126 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_4 (xs : List R) :
    d130.eval (varsOfList 5 xs) = d145.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d130 d145 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_5 (xs : List R) :
    d149.eval (varsOfList 5 xs) = d164.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d149 d164 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_6 (xs : List R) :
    d172.eval (varsOfList 5 xs) = d180.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d172 d180 (hintsOfList [some [1, 0, 0, 0, 0], none, none, some [0, 0, 1, 1, 0], some [0, 1, 0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_7 (xs : List R) :
    d189.eval (varsOfList 5 xs) = d190.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d189 d190 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_8 (xs : List R) :
    d193.eval (varsOfList 5 xs) = d194.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d193 d194 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_9 (xs : List R) :
    d197.eval (varsOfList 5 xs) = d198.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d197 d198 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_10 (xs : List R) :
    d201.eval (varsOfList 5 xs) = d202.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d201 d202 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_11 (xs : List R) :
    d203.eval (varsOfList 5 xs) = d204.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d203 d204 (hintsOfList [some [1, 0, 0, 0, 0], none, some [0, 1, 1, 0, 0], none, some [0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_12 (xs : List R) :
    d10.eval (varsOfList 3 xs) = d12.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d10 d12 (hintsOfList [some [1, 0, 0], none, some [0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_0 (xs : List R) :
    d207.eval (varsOfList 5 xs) = d211.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d207 d211 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_1 (xs : List R) :
    d214.eval (varsOfList 5 xs) = d221.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d214 d221 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_2 (xs : List R) :
    d223.eval (varsOfList 5 xs) = d231.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d223 d231 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_3 (xs : List R) :
    d233.eval (varsOfList 5 xs) = d244.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d233 d244 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_4 (xs : List R) :
    d247.eval (varsOfList 5 xs) = d259.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d247 d259 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_5 (xs : List R) :
    d262.eval (varsOfList 5 xs) = d274.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d262 d274 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_6 (xs : List R) :
    d284.eval (varsOfList 5 xs) = d287.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d284 d287 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_7 (xs : List R) :
    d298.eval (varsOfList 5 xs) = d301.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d298 d301 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_8 (xs : List R) :
    d311.eval (varsOfList 5 xs) = d314.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d311 d314 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_9 (xs : List R) :
    d321.eval (varsOfList 5 xs) = d323.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d321 d323 (hintsOfList [none, none, some [1, 1, 1, 0, 0], none, some [0, -1, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_10 (xs : List R) :
    d326.eval (varsOfList 5 xs) = d378.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d326 d378 (hintsOfList [none, none, none, some [0, 1, 1, 1, 0], some [1, 0, -1, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_11 (xs : List R) :
    d381.eval (varsOfList 5 xs) = d391.eval (varsOfList 5 xs) :=
  equal_of_test (varsOfList 5 xs) d381 d391 (hintsOfList [none, none, none, some [1, 1, 1, 1, 0], some [1, 0, 1, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_0 (xs : List R) :
    d394.eval (varsOfList 2 xs) = d6.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d394 d6 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_1 (xs : List R) :
    d397.eval (varsOfList 2 xs) = d398.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d397 d398 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_2 (xs : List R) :
    d400.eval (varsOfList 2 xs) = d401.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d400 d401 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_3 (xs : List R) :
    d403.eval (varsOfList 2 xs) = d404.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d403 d404 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_4 (xs : List R) :
    d407.eval (varsOfList 2 xs) = d408.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d407 d408 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_5 (xs : List R) :
    d411.eval (varsOfList 2 xs) = d412.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d411 d412 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_6 (xs : List R) :
    d422.eval (varsOfList 2 xs) = d423.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d422 d423 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_7 (xs : List R) :
    d434.eval (varsOfList 2 xs) = d435.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d434 d435 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_8 (xs : List R) :
    d445.eval (varsOfList 2 xs) = d446.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d445 d446 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_9 (xs : List R) :
    d453.eval (varsOfList 2 xs) = d454.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d453 d454 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_10 (xs : List R) :
    d455.eval (varsOfList 2 xs) = d456.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d455 d456 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_11 (xs : List R) :
    d457.eval (varsOfList 2 xs) = d458.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d457 d458 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_0 (xs : List R) :
    d463.eval (varsOfList 2 xs) = d465.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d463 d465 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_1 (xs : List R) :
    d468.eval (varsOfList 2 xs) = d470.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d468 d470 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_2 (xs : List R) :
    d472.eval (varsOfList 2 xs) = d473.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d472 d473 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_3 (xs : List R) :
    d475.eval (varsOfList 2 xs) = d477.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d475 d477 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_4 (xs : List R) :
    d480.eval (varsOfList 2 xs) = d481.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d480 d481 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_5 (xs : List R) :
    d484.eval (varsOfList 2 xs) = d485.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d484 d485 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_6 (xs : List R) :
    d489.eval (varsOfList 2 xs) = d490.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d489 d490 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_7 (xs : List R) :
    d492.eval (varsOfList 2 xs) = d493.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d492 d493 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_8 (xs : List R) :
    d495.eval (varsOfList 2 xs) = d496.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d495 d496 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_9 (xs : List R) :
    d497.eval (varsOfList 2 xs) = d498.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d497 d498 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_10 (xs : List R) :
    d499.eval (varsOfList 2 xs) = d500.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d499 d500 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_11 (xs : List R) :
    d501.eval (varsOfList 2 xs) = d502.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d501 d502 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq16_0 (xs : List R) :
    d567.eval (varsOfList 6 xs) = d570.eval (varsOfList 6 xs) :=
  equal_of_test (varsOfList 6 xs) d567 d570 (hintsOfList [none, none, none, some [1, 1, 1, 1, 0, 0], some [-1, -1, 0, 0, 1, 0], some [1, 1, 0, 0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq16_1 (xs : List R) :
    d597.eval (varsOfList 6 xs) = d600.eval (varsOfList 6 xs) :=
  equal_of_test (varsOfList 6 xs) d597 d600 (hintsOfList [none, some [1, 1, 0, 0, 0, 0], none, some [-1, 0, 1, 1, 0, 0], none, some [1, 0, 0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_0 (xs : List R) :
    d602.eval (varsOfList 1 xs) = d601.eval (varsOfList 1 xs) :=
  equal_of_test (varsOfList 1 xs) d602 d601 (hintsOfList [some [1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_1 (xs : List R) :
    d604.eval (varsOfList 0 xs) = d603.eval (varsOfList 0 xs) :=
  equal_of_test (varsOfList 0 xs) d604 d603 (hintsOfList []) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_2 (xs : List R) :
    d606.eval (varsOfList 2 xs) = d605.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d606 d605 (hintsOfList [some [1, 0], some [0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_3 (xs : List R) :
    d608.eval (varsOfList 2 xs) = d610.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d608 d610 (hintsOfList [some [1, 0], some [0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_4 (xs : List R) :
    d613.eval (varsOfList 2 xs) = d612.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d613 d612 (hintsOfList [some [1, 0], some [0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_5 (xs : List R) :
    d615.eval (varsOfList 3 xs) = d617.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d615 d617 (hintsOfList [some [1, 0, 0], some [0, 1, 0], some [0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_6 (xs : List R) :
    d620.eval (varsOfList 2 xs) = d619.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d620 d619 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_7 (xs : List R) :
    d622.eval (varsOfList 3 xs) = d623.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d622 d623 (hintsOfList [some [1, 0, 0], some [0, 1, 0], some [0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_8 (xs : List R) :
    d626.eval (varsOfList 2 xs) = d625.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d626 d625 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_9 (xs : List R) :
    d629.eval (varsOfList 3 xs) = d632.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d629 d632 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_10 (xs : List R) :
    d635.eval (varsOfList 2 xs) = d634.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d635 d634 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_11 (xs : List R) :
    d637.eval (varsOfList 3 xs) = d638.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d637 d638 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_12 (xs : List R) :
    d641.eval (varsOfList 2 xs) = d640.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d641 d640 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_0 (xs : List R) :
    d602.eval (varsOfList 1 xs) = d601.eval (varsOfList 1 xs) :=
  equal_of_test (varsOfList 1 xs) d602 d601 (hintsOfList [some [1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_1 (xs : List R) :
    d642.eval (varsOfList 1 xs) = d643.eval (varsOfList 1 xs) :=
  equal_of_test (varsOfList 1 xs) d642 d643 (hintsOfList [some [1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_2 (xs : List R) :
    d645.eval (varsOfList 1 xs) = d644.eval (varsOfList 1 xs) :=
  equal_of_test (varsOfList 1 xs) d645 d644 (hintsOfList [some [1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_3 (xs : List R) :
    d646.eval (varsOfList 2 xs) = d647.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d646 d647 (hintsOfList [some [1, 0], some [0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_4 (xs : List R) :
    d649.eval (varsOfList 2 xs) = d648.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d649 d648 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_5 (xs : List R) :
    d650.eval (varsOfList 3 xs) = d651.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d650 d651 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_6 (xs : List R) :
    d653.eval (varsOfList 2 xs) = d652.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d653 d652 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_7 (xs : List R) :
    d654.eval (varsOfList 3 xs) = d655.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d654 d655 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_8 (xs : List R) :
    d657.eval (varsOfList 2 xs) = d656.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d657 d656 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_9 (xs : List R) :
    d658.eval (varsOfList 3 xs) = d660.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d658 d660 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_10 (xs : List R) :
    d662.eval (varsOfList 2 xs) = d661.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d662 d661 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_11 (xs : List R) :
    d663.eval (varsOfList 3 xs) = d664.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d663 d664 (hintsOfList [some [1, 0, 0], none, some [0, 5, 3]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_12 (xs : List R) :
    d666.eval (varsOfList 2 xs) = d665.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d666 d665 (hintsOfList [none, some [5, 3]]) (by decide +kernel)

end
end OAI.NumberTheory.Beal.Tactic.PackedRing.EdwardsIdentities
