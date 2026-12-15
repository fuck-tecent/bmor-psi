import Conjectures.Erdos.Oai14Beal.TacticPart01

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
namespace OAI.NumberTheory.Beal.Tactic.PackedRing.DescentIdentities
noncomputable section

def hintsOfList {n : Nat} (rows : List (Option (List Int))) : Hints n :=
  fun k => (rows.getD k none).map fun row i => row.getD i.val 0

def varsOfList {R : Type*} [CommRing R] (n : Nat) (xs : List R) : Fin n → R :=
  fun i => xs.getD i.val 0


def d0 : Expr 4 := .var ⟨0, by decide⟩
def d1 : Expr 4 := .var ⟨1, by decide⟩
def d2 : Expr 4 := .var ⟨2, by decide⟩
def d3 : Expr 4 := .var ⟨3, by decide⟩
def d4 : Expr 4 := .add (.mul d2 d2) (.mul d3 d3)
def d5 : Expr 4 := .mul (.add (.mul d0 d0) (.mul d1 d1)) d4
def d6 : Expr 4 := .add (.pow (.sub (.mul d0 d3) (.mul d1 d2)) 2) (.pow (.add (.mul d0 d2) (.mul d1 d3)) 2)
def d7 : Expr 2 := .var ⟨0, by decide⟩
def d8 : Expr 2 := .var ⟨1, by decide⟩
def d9 : Expr 2 := .sub (.pow d7 2) (.pow d8 2)
def d10 : Expr 2 := .mul (.mul d7 d8) (.add d9 (.mul d7 d8))
def d11 : Expr 2 := .add (.mul d7 d7) (.mul d8 d8)
def d12 : Expr 2 := .add (.mul (.num 19) d10) (.mul (.num 3) (.pow d11 2))
def d13 : Expr 2 := .mul (.num 12) (.sub d12 (.num 0))
def d14 : Expr 2 := .add (.pow (.add (.mul (.num 6) d9) (.mul (.num 19) (.mul d7 d8))) 2) (.mul (.num 11) (.pow (.mul d7 d8) 2))
def d15 : Expr 2 := .sub (.mul (.num 9) (.pow d11 2)) (.mul (.num 22) d10)
def d16 : Expr 2 := .mul (.num 9) (.sub d15 (.num 0))
def d17 : Expr 2 := .add (.pow (.sub (.mul (.num 9) d9) (.mul (.num 11) (.mul d7 d8))) 2) (.mul (.num 5) (.pow (.mul d7 d8) 2))
def d18 : Expr 2 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d7 11) d8) (.mul (.mul (.num 11) (.pow d7 6)) (.pow d8 6))) (.mul d7 (.pow d8 11)))
def d19 : Expr 2 := .mul (.num 320) (.pow d11 6)
def d20 : Expr 2 := .mul (.num 237) (.sub d18 (.neg d19))
def d21 : Expr 2 := .mul (.mul (.num 64) (.add (.mul (.num 137) d12) (.mul (.num 86) d15))) (.pow (.sub (.pow d11 2) (.mul (.num 3) d10)) 2)
def d22 : Expr 2 := .mul (.num 13312053) (.sub d19 d18)
def d23 : Expr 2 := .mul (.num 64) (.add (.add (.add (.mul (.num 103055) (.pow d12 3)) (.mul (.mul (.num 312090) (.pow d12 2)) d15)) (.mul (.mul (.num 154932) d12) (.pow d15 2))) (.mul (.num 1166) (.pow d15 3)))
def d24 : Expr 2 := .mul (.neg (.num 20736)) (.add (.add (.add (.sub (.pow d7 20) (.mul (.mul (.num 228) (.pow d7 15)) (.pow d8 5))) (.mul (.mul (.num 494) (.pow d7 10)) (.pow d8 10))) (.mul (.mul (.num 228) (.pow d7 5)) (.pow d8 15))) (.pow d8 20))
def d25 : Expr 2 := .mul (.num 20736) (.pow d11 10)
def d26 : Expr 2 := .mul (.num 493039) (.sub d24 (.neg d25))
def d27 : Expr 2 := .mul (.mul (.num 768) (.add (.add (.add (.mul (.num 108622) (.pow d12 3)) (.mul (.mul (.num 182493) (.pow d12 2)) d15)) (.mul (.mul (.num 174984) d12) (.pow d15 2))) (.mul (.num 99979) (.pow d15 3)))) (.pow d10 2)
def d28 : Expr 2 := .mul (.num 9231169197) (.sub d25 d24)
def d29 : Expr 2 := .mul (.num 256) (.add (.add (.add (.add (.add (.mul (.num 1508882) (.pow d12 5)) (.mul (.mul (.num 35592295) (.pow d12 4)) d15)) (.mul (.mul (.num 71581880) (.pow d12 3)) (.pow d15 2))) (.mul (.mul (.num 66103520) (.pow d12 2)) (.pow d15 3))) (.mul (.mul (.num 32494630) d12) (.pow d15 4))) (.mul (.num 4052387) (.pow d15 5)))
def d30 : Expr 2 := .mul (.num 12167) (.sub (.neg d18) (.mul (.num 256) (.pow d11 6)))
def d31 : Expr 2 := .sub (.pow d11 2) (.mul (.num 5) d10)
def d32 : Expr 2 := .mul (.num 64) (.add (.add (.add (.mul (.num 7223) (.pow (.neg d31) 3)) (.mul (.mul (.num 9300) (.pow (.neg d31) 2)) d15)) (.mul (.mul (.num 1662) (.neg d31)) (.pow d15 2))) (.mul (.num 13) (.pow d15 3)))
def d33 : Expr 2 := .mul (.num 2839714) (.sub (.neg d24) (.mul (.num 10000) (.pow d11 10)))
def d34 : Expr 2 := .add (.add (.add (.add (.add (.mul (.num 784027) (.pow d12 5)) (.mul (.mul (.num 32874625) (.pow d12 4)) d31)) (.mul (.mul (.num 309774190) (.pow d12 3)) (.pow d31 2))) (.mul (.mul (.num 1308981410) (.pow d12 2)) (.pow d31 3))) (.mul (.mul (.num 2331254375) d12) (.pow d31 4))) (.mul (.num 495307373) (.pow d31 5))
def d35 : Expr 2 := .pow (.mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) (.neg d8)) (.pow d7 10)) d8) (.mul (.mul (.mul (.num 66) (.neg d8)) (.pow d7 5)) (.pow d8 6))) (.mul (.neg d8) (.pow d8 11))) (.mul d7 (.pow d7 11))) (.mul (.mul (.mul (.num 66) d7) (.pow d7 6)) (.pow d8 5))) (.mul (.mul (.mul (.num 11) d7) d7) (.pow d8 10)))) 2
def d36 : Expr 2 := .mul (.num 38950081) (.sub (.pow (.mul (.num 144) (.pow d11 6)) 2) d35)
def d37 : Expr 2 := .mul (.mul (.num 256) (.add (.add (.add (.add (.mul (.num 1405684) (.pow d12 4)) (.mul (.mul (.num 7501264) (.pow d12 3)) d15)) (.mul (.mul (.num 27020895) (.pow d12 2)) (.pow d15 2))) (.mul (.mul (.num 22737874) d12) (.pow d15 3))) (.mul (.num 5472625) (.pow d15 4)))) (.pow d10 2)
def d38 : Expr 2 := .mul (.mul (.num 2) (.neg d8)) d7
def d39 : Expr 2 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow (.neg d8) 2)) (.pow d7 9)) d8) (.mul (.mul (.mul (.num 30) (.pow (.neg d8) 2)) (.pow d7 4)) (.pow d8 6))) (.mul d38 (.pow d7 10))) (.mul (.mul (.mul (.mul (.num 72) (.neg d8)) d7) (.pow d7 5)) (.pow d8 5))) (.mul d38 (.pow d8 10))) (.mul (.mul (.mul (.num 30) (.pow d7 2)) (.pow d7 6)) (.pow d8 4))
def d40 : Expr 2 := .mul (.num 6241) (.sub (.pow d18 2) (.pow (.mul (.num 6) (.mul (.neg (.num 144)) (.sub d39 (.mul (.mul (.mul (.num 10) (.pow d7 2)) d7) (.pow d8 9))))) 2))
def d41 : Expr 2 := .mul (.mul (.num 1658880) (.add (.add (.mul (.num 5) (.pow d12 2)) (.mul (.mul (.num 1840) d12) d15)) (.mul (.num 773) (.pow d15 2)))) (.pow d10 4)
def d42 : Expr 4 := .mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) d0) (.pow d2 10)) d3) (.mul (.mul (.mul (.num 66) d0) (.pow d2 5)) (.pow d3 6))) (.mul d0 (.pow d3 11))) (.mul d1 (.pow d2 11))) (.mul (.mul (.mul (.num 66) d1) (.pow d2 6)) (.pow d3 5))) (.mul (.mul (.mul (.num 11) d1) d2) (.pow d3 10)))
def d43 : Expr 4 := .mul d4 d42
def d44 : Expr 4 := .sub (.mul d2 d1) (.mul d3 d0)
def d45 : Expr 4 := .mul d44 (.mul (.neg (.num 144)) (.sub (.add (.add (.sub (.add (.mul (.mul (.mul (.num 11) (.neg d3)) (.pow d2 10)) d3) (.mul (.mul (.mul (.num 66) (.neg d3)) (.pow d2 5)) (.pow d3 6))) (.mul (.neg d3) (.pow d3 11))) (.mul d2 (.pow d2 11))) (.mul (.mul (.mul (.num 66) d2) (.pow d2 6)) (.pow d3 5))) (.mul (.mul (.mul (.num 11) d2) d2) (.pow d3 10))))
def d46 : Expr 4 := .add (.mul d2 d0) (.mul d3 d1)
def d47 : Expr 4 := .mul (.neg (.num 1728)) (.sub (.add (.mul (.pow d2 11) d3) (.mul (.mul (.num 11) (.pow d2 6)) (.pow d3 6))) (.mul d2 (.pow d3 11)))
def d48 : Expr 4 := .add d45 (.mul d46 d47)
def d49 : Expr 4 := .mul (.mul (.num 2) d0) d1
def d50 : Expr 4 := .sub (.add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow d0 2)) (.pow d2 9)) d3) (.mul (.mul (.mul (.num 30) (.pow d0 2)) (.pow d2 4)) (.pow d3 6))) (.mul d49 (.pow d2 10))) (.mul (.mul (.mul (.mul (.num 72) d0) d1) (.pow d2 5)) (.pow d3 5))) (.mul d49 (.pow d3 10))) (.mul (.mul (.mul (.num 30) (.pow d1 2)) (.pow d2 6)) (.pow d3 4))) (.mul (.mul (.mul (.num 10) (.pow d1 2)) d2) (.pow d3 9))
def d51 : Expr 4 := .mul (.pow d4 2) (.mul (.neg (.num 144)) d50)
def d52 : Expr 4 := .mul (.mul (.num 2) (.neg d3)) d2
def d53 : Expr 4 := .add (.sub (.add (.add (.add (.mul (.mul (.mul (.num 10) (.pow (.neg d3) 2)) (.pow d2 9)) d3) (.mul (.mul (.mul (.num 30) (.pow (.neg d3) 2)) (.pow d2 4)) (.pow d3 6))) (.mul d52 (.pow d2 10))) (.mul (.mul (.mul (.mul (.num 72) (.neg d3)) d2) (.pow d2 5)) (.pow d3 5))) (.mul d52 (.pow d3 10))) (.mul (.mul (.mul (.num 30) (.pow d2 2)) (.pow d2 6)) (.pow d3 4))
def d54 : Expr 4 := .sub (.add (.mul (.pow d44 2) (.mul (.neg (.num 144)) (.sub d53 (.mul (.mul (.mul (.num 10) (.pow d2 2)) d2) (.pow d3 9))))) (.mul (.mul (.mul (.num 2) d46) d4) d42)) (.mul (.pow d46 2) d47)
def d55 : Expr 4 := .add (.mul (.add d0 d1) (.add d0 d1)) (.mul (.add d2 d3) (.add d2 d3))
def d56 : Expr 4 := .add (.add (.mul d0 d0) (.mul d2 d2)) (.add (.mul d1 d1) (.mul d3 d3))
def d57 : Expr 4 := .mul (.num 2) (.add (.mul d0 d1) (.mul d2 d3))
def d58 : Expr 4 := .add d56 d57
def d59 : Expr 4 := .add (.mul (.neg (.num 1)) d0) d1
def d60 : Expr 4 := .add (.mul (.neg (.num 1)) d2) d3
def d61 : Expr 4 := .add (.mul d59 d59) (.mul d60 d60)
def d62 : Expr 4 := .sub d56 d57
def d63 : Expr 6 := .var ⟨0, by decide⟩
def d64 : Expr 6 := .var ⟨1, by decide⟩
def d65 : Expr 6 := .var ⟨2, by decide⟩
def d66 : Expr 6 := .var ⟨3, by decide⟩
def d67 : Expr 6 := .var ⟨4, by decide⟩
def d68 : Expr 6 := .var ⟨5, by decide⟩
def d69 : Expr 6 := .sub (.mul (.add (.mul d63 d64) (.mul d65 d66)) d67) (.mul (.add (.mul d63 d68) (.mul d65 d67)) d66)
def d70 : Expr 6 := .mul d63 (.sub (.mul d64 d67) (.mul d68 d66))
def d71 : Expr 6 := .sub (.mul d63 (.add (.mul d64 d65) (.mul d66 d67))) (.mul d65 (.add (.mul d64 d63) (.mul d66 d68)))
def d72 : Expr 6 := .mul d66 (.sub (.mul d63 d67) (.mul d65 d68))
def d73 : Expr 3 := .var ⟨1, by decide⟩
def d74 : Expr 3 := .var ⟨2, by decide⟩
def d75 : Expr 3 := .var ⟨0, by decide⟩
def d76 : Expr 3 := .mul (.mul (.neg (.num 1728)) (.sub (.add (.mul (.pow (.num 1) 11) (.mul d73 d74)) (.mul (.mul (.num 11) (.pow (.num 1) 6)) (.pow (.mul d73 d74) 6))) (.mul (.num 1) (.pow (.mul d73 d74) 11)))) d75
def d77 : Expr 3 := .mul (.mul (.num 1728) (.mul (.mul (.neg d73) d75) d74)) (.sub (.add (.num 1) (.mul (.num 11) (.pow (.mul d73 d74) 5))) (.pow (.mul d73 d74) 10))
def d78 : Expr 3 := .add (.add (.add (.sub (.neg (.pow (.mul d75 d73) 30)) (.mul (.mul (.num 522) (.pow (.mul d75 d73) 25)) (.pow (.mul d75 d74) 5))) (.mul (.mul (.num 10005) (.pow (.mul d75 d73) 20)) (.pow (.mul d75 d74) 10))) (.mul (.mul (.num 10005) (.pow (.mul d75 d73) 10)) (.pow (.mul d75 d74) 20))) (.mul (.mul (.num 522) (.pow (.mul d75 d73) 5)) (.pow (.mul d75 d74) 25))
def d79 : Expr 3 := .mul (.num 2985984) (.sub d78 (.pow (.mul d75 d74) 30))
def d80 : Expr 3 := .mul (.pow d75 30) (.mul (.num 2985984) (.sub (.add (.add (.add (.sub (.neg (.pow d73 30)) (.mul (.mul (.num 522) (.pow d73 25)) (.pow d74 5))) (.mul (.mul (.num 10005) (.pow d73 20)) (.pow d74 10))) (.mul (.mul (.num 10005) (.pow d73 10)) (.pow d74 20))) (.mul (.mul (.num 522) (.pow d73 5)) (.pow d74 25))) (.pow d74 30)))

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq0_0 (xs : List R) :
    d5.eval (varsOfList 4 xs) = d6.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d5 d6 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq1_0 (xs : List R) :
    d13.eval (varsOfList 2 xs) = d14.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d13 d14 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq2_0 (xs : List R) :
    d16.eval (varsOfList 2 xs) = d17.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d16 d17 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq3_0 (xs : List R) :
    d20.eval (varsOfList 2 xs) = d21.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d20 d21 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq4_0 (xs : List R) :
    d22.eval (varsOfList 2 xs) = d23.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d22 d23 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq5_0 (xs : List R) :
    d26.eval (varsOfList 2 xs) = d27.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d26 d27 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq6_0 (xs : List R) :
    d28.eval (varsOfList 2 xs) = d29.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d28 d29 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq7_0 (xs : List R) :
    d30.eval (varsOfList 2 xs) = d32.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d30 d32 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq8_0 (xs : List R) :
    d33.eval (varsOfList 2 xs) = d34.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d33 d34 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq9_0 (xs : List R) :
    d36.eval (varsOfList 2 xs) = d37.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d36 d37 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq10_0 (xs : List R) :
    d40.eval (varsOfList 2 xs) = d41.eval (varsOfList 2 xs) :=
  equal_of_test (varsOfList 2 xs) d40 d41 (hintsOfList [none, some [1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq11_0 (xs : List R) :
    d43.eval (varsOfList 4 xs) = d48.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d43 d48 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq12_0 (xs : List R) :
    d51.eval (varsOfList 4 xs) = d54.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d51 d54 (hintsOfList [none, some [1, 1, 0, 0], none, some [0, 0, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq13_0 (xs : List R) :
    d55.eval (varsOfList 4 xs) = d58.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d55 d58 (hintsOfList [none, none, none, some [1, 1, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq14_0 (xs : List R) :
    d61.eval (varsOfList 4 xs) = d62.eval (varsOfList 4 xs) :=
  equal_of_test (varsOfList 4 xs) d61 d62 (hintsOfList [none, none, none, some [1, 1, 1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq15_0 (xs : List R) :
    d69.eval (varsOfList 6 xs) = d70.eval (varsOfList 6 xs) :=
  equal_of_test (varsOfList 6 xs) d69 d70 (hintsOfList [none, none, some [1, 0, 1, 0, 0, 0], some [0, 1, 0, 1, 0, 0], some [1, -1, 0, 0, 1, 0], some [-1, 1, 0, 0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq16_0 (xs : List R) :
    d71.eval (varsOfList 6 xs) = d72.eval (varsOfList 6 xs) :=
  equal_of_test (varsOfList 6 xs) d71 d72 (hintsOfList [none, none, some [1, -1, 1, 0, 0, 0], some [0, 1, 0, 1, 0, 0], some [-1, 1, 0, 0, 1, 0], some [1, 0, 0, 0, 0, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq17_0 (xs : List R) :
    d76.eval (varsOfList 3 xs) = d77.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d76 d77 (hintsOfList [some [1, 0, 0], none, some [0, -1, 1]]) (by decide +kernel)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem eq18_0 (xs : List R) :
    d79.eval (varsOfList 3 xs) = d80.eval (varsOfList 3 xs) :=
  equal_of_test (varsOfList 3 xs) d79 d80 (hintsOfList [some [1, 0, 0], none, some [0, 1, 1]]) (by decide +kernel)

end
end OAI.NumberTheory.Beal.Tactic.PackedRing.DescentIdentities
