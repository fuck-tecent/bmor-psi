import Mathlib
import Conjectures.Goldbach.BealFourBox.E004

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

namespace OAI.NumberTheory.Beal.Edwards.Search
private theorem en1a6 : loop 6 (fun i => nonzeroCase (1 + i)) = true :=
  by decide +kernel
private theorem en7a6 : loop 6 (fun i => nonzeroCase (7 + i)) = true :=
  by decide +kernel
private theorem en1a12 : loop 12 (fun i => nonzeroCase (1 + i)) = true :=
  joinBlocks nonzeroCase 1 6 6 en1a6 en7a6
private theorem en13a6 : loop 6 (fun i => nonzeroCase (13 + i)) = true :=
  by decide +kernel
private theorem en19a6 : loop 6 (fun i => nonzeroCase (19 + i)) = true :=
  by decide +kernel
private theorem en13a12 : loop 12 (fun i => nonzeroCase (13 + i)) = true :=
  joinBlocks nonzeroCase 13 6 6 en13a6 en19a6
private theorem en1a24 : loop 24 (fun i => nonzeroCase (1 + i)) = true :=
  joinBlocks nonzeroCase 1 12 12 en1a12 en13a12
private theorem en25a6 : loop 6 (fun i => nonzeroCase (25 + i)) = true :=
  by decide +kernel
private theorem en31a6 : loop 6 (fun i => nonzeroCase (31 + i)) = true :=
  by decide +kernel
private theorem en25a12 : loop 12 (fun i => nonzeroCase (25 + i)) = true :=
  joinBlocks nonzeroCase 25 6 6 en25a6 en31a6
private theorem en37a6 : loop 6 (fun i => nonzeroCase (37 + i)) = true :=
  by decide +kernel
private theorem en43a6 : loop 6 (fun i => nonzeroCase (43 + i)) = true :=
  by decide +kernel
private theorem en37a12 : loop 12 (fun i => nonzeroCase (37 + i)) = true :=
  joinBlocks nonzeroCase 37 6 6 en37a6 en43a6
private theorem en25a24 : loop 24 (fun i => nonzeroCase (25 + i)) = true :=
  joinBlocks nonzeroCase 25 12 12 en25a12 en37a12
private theorem en1a48 : loop 48 (fun i => nonzeroCase (1 + i)) = true :=
  joinBlocks nonzeroCase 1 24 24 en1a24 en25a24
private theorem en49a6 : loop 6 (fun i => nonzeroCase (49 + i)) = true :=
  by decide +kernel
private theorem en55a6 : loop 6 (fun i => nonzeroCase (55 + i)) = true :=
  by decide +kernel
private theorem en49a12 : loop 12 (fun i => nonzeroCase (49 + i)) = true :=
  joinBlocks nonzeroCase 49 6 6 en49a6 en55a6
private theorem en61a6 : loop 6 (fun i => nonzeroCase (61 + i)) = true :=
  by decide +kernel
private theorem en67a6 : loop 6 (fun i => nonzeroCase (67 + i)) = true :=
  by decide +kernel
private theorem en61a12 : loop 12 (fun i => nonzeroCase (61 + i)) = true :=
  joinBlocks nonzeroCase 61 6 6 en61a6 en67a6
private theorem en49a24 : loop 24 (fun i => nonzeroCase (49 + i)) = true :=
  joinBlocks nonzeroCase 49 12 12 en49a12 en61a12
private theorem en73a6 : loop 6 (fun i => nonzeroCase (73 + i)) = true :=
  by decide +kernel
private theorem en79a6 : loop 6 (fun i => nonzeroCase (79 + i)) = true :=
  by decide +kernel
private theorem en73a12 : loop 12 (fun i => nonzeroCase (73 + i)) = true :=
  joinBlocks nonzeroCase 73 6 6 en73a6 en79a6
private theorem en85a6 : loop 6 (fun i => nonzeroCase (85 + i)) = true :=
  by decide +kernel
private theorem en91a6 : loop 6 (fun i => nonzeroCase (91 + i)) = true :=
  by decide +kernel
private theorem en85a12 : loop 12 (fun i => nonzeroCase (85 + i)) = true :=
  joinBlocks nonzeroCase 85 6 6 en85a6 en91a6
private theorem en73a24 : loop 24 (fun i => nonzeroCase (73 + i)) = true :=
  joinBlocks nonzeroCase 73 12 12 en73a12 en85a12
private theorem en49a48 : loop 48 (fun i => nonzeroCase (49 + i)) = true :=
  joinBlocks nonzeroCase 49 24 24 en49a24 en73a24
private theorem en1a96 : loop 96 (fun i => nonzeroCase (1 + i)) = true :=
  joinBlocks nonzeroCase 1 48 48 en1a48 en49a48
private theorem en97a6 : loop 6 (fun i => nonzeroCase (97 + i)) = true :=
  by decide +kernel
private theorem en103a6 : loop 6 (fun i => nonzeroCase (103 + i)) = true :=
  by decide +kernel
private theorem en97a12 : loop 12 (fun i => nonzeroCase (97 + i)) = true :=
  joinBlocks nonzeroCase 97 6 6 en97a6 en103a6
private theorem en109a6 : loop 6 (fun i => nonzeroCase (109 + i)) = true :=
  by decide +kernel
private theorem en115a6 : loop 6 (fun i => nonzeroCase (115 + i)) = true :=
  by decide +kernel
private theorem en109a12 : loop 12 (fun i => nonzeroCase (109 + i)) = true :=
  joinBlocks nonzeroCase 109 6 6 en109a6 en115a6
private theorem en97a24 : loop 24 (fun i => nonzeroCase (97 + i)) = true :=
  joinBlocks nonzeroCase 97 12 12 en97a12 en109a12
private theorem en121a6 : loop 6 (fun i => nonzeroCase (121 + i)) = true :=
  by decide +kernel
private theorem en127a6 : loop 6 (fun i => nonzeroCase (127 + i)) = true :=
  by decide +kernel
private theorem en121a12 : loop 12 (fun i => nonzeroCase (121 + i)) = true :=
  joinBlocks nonzeroCase 121 6 6 en121a6 en127a6
private theorem en133a6 : loop 6 (fun i => nonzeroCase (133 + i)) = true :=
  by decide +kernel
private theorem en139a6 : loop 6 (fun i => nonzeroCase (139 + i)) = true :=
  by decide +kernel
private theorem en133a12 : loop 12 (fun i => nonzeroCase (133 + i)) = true :=
  joinBlocks nonzeroCase 133 6 6 en133a6 en139a6
private theorem en121a24 : loop 24 (fun i => nonzeroCase (121 + i)) = true :=
  joinBlocks nonzeroCase 121 12 12 en121a12 en133a12
private theorem en97a48 : loop 48 (fun i => nonzeroCase (97 + i)) = true :=
  joinBlocks nonzeroCase 97 24 24 en97a24 en121a24
private theorem en145a6 : loop 6 (fun i => nonzeroCase (145 + i)) = true :=
  by decide +kernel
private theorem en151a6 : loop 6 (fun i => nonzeroCase (151 + i)) = true :=
  by decide +kernel
private theorem en145a12 : loop 12 (fun i => nonzeroCase (145 + i)) = true :=
  joinBlocks nonzeroCase 145 6 6 en145a6 en151a6
private theorem en157a6 : loop 6 (fun i => nonzeroCase (157 + i)) = true :=
  by decide +kernel
private theorem en163a6 : loop 6 (fun i => nonzeroCase (163 + i)) = true :=
  by decide +kernel
private theorem en157a12 : loop 12 (fun i => nonzeroCase (157 + i)) = true :=
  joinBlocks nonzeroCase 157 6 6 en157a6 en163a6
private theorem en145a24 : loop 24 (fun i => nonzeroCase (145 + i)) = true :=
  joinBlocks nonzeroCase 145 12 12 en145a12 en157a12
private theorem en169a6 : loop 6 (fun i => nonzeroCase (169 + i)) = true :=
  by decide +kernel
private theorem en175a6 : loop 6 (fun i => nonzeroCase (175 + i)) = true :=
  by decide +kernel
private theorem en169a12 : loop 12 (fun i => nonzeroCase (169 + i)) = true :=
  joinBlocks nonzeroCase 169 6 6 en169a6 en175a6
private theorem en181a6 : loop 6 (fun i => nonzeroCase (181 + i)) = true :=
  by decide +kernel
private theorem en187a6 : loop 6 (fun i => nonzeroCase (187 + i)) = true :=
  by decide +kernel
private theorem en181a12 : loop 12 (fun i => nonzeroCase (181 + i)) = true :=
  joinBlocks nonzeroCase 181 6 6 en181a6 en187a6
private theorem en169a24 : loop 24 (fun i => nonzeroCase (169 + i)) = true :=
  joinBlocks nonzeroCase 169 12 12 en169a12 en181a12
private theorem en145a48 : loop 48 (fun i => nonzeroCase (145 + i)) = true :=
  joinBlocks nonzeroCase 145 24 24 en145a24 en169a24
private theorem en97a96 : loop 96 (fun i => nonzeroCase (97 + i)) = true :=
  joinBlocks nonzeroCase 97 48 48 en97a48 en145a48
theorem en1a192 : loop 192 (fun i => nonzeroCase (1 + i)) = true :=
  joinBlocks nonzeroCase 1 96 96 en1a96 en97a96
end OAI.NumberTheory.Beal.Edwards.Search
