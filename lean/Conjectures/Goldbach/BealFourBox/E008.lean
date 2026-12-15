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
private theorem en385a6 : loop 6 (fun i => nonzeroCase (385 + i)) = true :=
  by decide +kernel
private theorem en391a6 : loop 6 (fun i => nonzeroCase (391 + i)) = true :=
  by decide +kernel
private theorem en385a12 : loop 12 (fun i => nonzeroCase (385 + i)) = true :=
  joinBlocks nonzeroCase 385 6 6 en385a6 en391a6
private theorem en397a6 : loop 6 (fun i => nonzeroCase (397 + i)) = true :=
  by decide +kernel
private theorem en403a6 : loop 6 (fun i => nonzeroCase (403 + i)) = true :=
  by decide +kernel
private theorem en397a12 : loop 12 (fun i => nonzeroCase (397 + i)) = true :=
  joinBlocks nonzeroCase 397 6 6 en397a6 en403a6
private theorem en385a24 : loop 24 (fun i => nonzeroCase (385 + i)) = true :=
  joinBlocks nonzeroCase 385 12 12 en385a12 en397a12
private theorem en409a6 : loop 6 (fun i => nonzeroCase (409 + i)) = true :=
  by decide +kernel
private theorem en415a6 : loop 6 (fun i => nonzeroCase (415 + i)) = true :=
  by decide +kernel
private theorem en409a12 : loop 12 (fun i => nonzeroCase (409 + i)) = true :=
  joinBlocks nonzeroCase 409 6 6 en409a6 en415a6
private theorem en421a6 : loop 6 (fun i => nonzeroCase (421 + i)) = true :=
  by decide +kernel
private theorem en427a6 : loop 6 (fun i => nonzeroCase (427 + i)) = true :=
  by decide +kernel
private theorem en421a12 : loop 12 (fun i => nonzeroCase (421 + i)) = true :=
  joinBlocks nonzeroCase 421 6 6 en421a6 en427a6
private theorem en409a24 : loop 24 (fun i => nonzeroCase (409 + i)) = true :=
  joinBlocks nonzeroCase 409 12 12 en409a12 en421a12
private theorem en385a48 : loop 48 (fun i => nonzeroCase (385 + i)) = true :=
  joinBlocks nonzeroCase 385 24 24 en385a24 en409a24
private theorem en433a6 : loop 6 (fun i => nonzeroCase (433 + i)) = true :=
  by decide +kernel
private theorem en439a6 : loop 6 (fun i => nonzeroCase (439 + i)) = true :=
  by decide +kernel
private theorem en433a12 : loop 12 (fun i => nonzeroCase (433 + i)) = true :=
  joinBlocks nonzeroCase 433 6 6 en433a6 en439a6
private theorem en445a6 : loop 6 (fun i => nonzeroCase (445 + i)) = true :=
  by decide +kernel
private theorem en451a6 : loop 6 (fun i => nonzeroCase (451 + i)) = true :=
  by decide +kernel
private theorem en445a12 : loop 12 (fun i => nonzeroCase (445 + i)) = true :=
  joinBlocks nonzeroCase 445 6 6 en445a6 en451a6
private theorem en433a24 : loop 24 (fun i => nonzeroCase (433 + i)) = true :=
  joinBlocks nonzeroCase 433 12 12 en433a12 en445a12
private theorem en457a6 : loop 6 (fun i => nonzeroCase (457 + i)) = true :=
  by decide +kernel
private theorem en463a6 : loop 6 (fun i => nonzeroCase (463 + i)) = true :=
  by decide +kernel
private theorem en457a12 : loop 12 (fun i => nonzeroCase (457 + i)) = true :=
  joinBlocks nonzeroCase 457 6 6 en457a6 en463a6
private theorem en469a6 : loop 6 (fun i => nonzeroCase (469 + i)) = true :=
  by decide +kernel
private theorem en475a6 : loop 6 (fun i => nonzeroCase (475 + i)) = true :=
  by decide +kernel
private theorem en469a12 : loop 12 (fun i => nonzeroCase (469 + i)) = true :=
  joinBlocks nonzeroCase 469 6 6 en469a6 en475a6
private theorem en457a24 : loop 24 (fun i => nonzeroCase (457 + i)) = true :=
  joinBlocks nonzeroCase 457 12 12 en457a12 en469a12
private theorem en433a48 : loop 48 (fun i => nonzeroCase (433 + i)) = true :=
  joinBlocks nonzeroCase 433 24 24 en433a24 en457a24
private theorem en385a96 : loop 96 (fun i => nonzeroCase (385 + i)) = true :=
  joinBlocks nonzeroCase 385 48 48 en385a48 en433a48
private theorem en481a6 : loop 6 (fun i => nonzeroCase (481 + i)) = true :=
  by decide +kernel
private theorem en487a6 : loop 6 (fun i => nonzeroCase (487 + i)) = true :=
  by decide +kernel
private theorem en481a12 : loop 12 (fun i => nonzeroCase (481 + i)) = true :=
  joinBlocks nonzeroCase 481 6 6 en481a6 en487a6
private theorem en493a6 : loop 6 (fun i => nonzeroCase (493 + i)) = true :=
  by decide +kernel
private theorem en499a6 : loop 6 (fun i => nonzeroCase (499 + i)) = true :=
  by decide +kernel
private theorem en493a12 : loop 12 (fun i => nonzeroCase (493 + i)) = true :=
  joinBlocks nonzeroCase 493 6 6 en493a6 en499a6
private theorem en481a24 : loop 24 (fun i => nonzeroCase (481 + i)) = true :=
  joinBlocks nonzeroCase 481 12 12 en481a12 en493a12
private theorem en505a6 : loop 6 (fun i => nonzeroCase (505 + i)) = true :=
  by decide +kernel
private theorem en511a6 : loop 6 (fun i => nonzeroCase (511 + i)) = true :=
  by decide +kernel
private theorem en505a12 : loop 12 (fun i => nonzeroCase (505 + i)) = true :=
  joinBlocks nonzeroCase 505 6 6 en505a6 en511a6
private theorem en517a6 : loop 6 (fun i => nonzeroCase (517 + i)) = true :=
  by decide +kernel
private theorem en523a6 : loop 6 (fun i => nonzeroCase (523 + i)) = true :=
  by decide +kernel
private theorem en517a12 : loop 12 (fun i => nonzeroCase (517 + i)) = true :=
  joinBlocks nonzeroCase 517 6 6 en517a6 en523a6
private theorem en505a24 : loop 24 (fun i => nonzeroCase (505 + i)) = true :=
  joinBlocks nonzeroCase 505 12 12 en505a12 en517a12
private theorem en481a48 : loop 48 (fun i => nonzeroCase (481 + i)) = true :=
  joinBlocks nonzeroCase 481 24 24 en481a24 en505a24
private theorem en529a6 : loop 6 (fun i => nonzeroCase (529 + i)) = true :=
  by decide +kernel
private theorem en535a6 : loop 6 (fun i => nonzeroCase (535 + i)) = true :=
  by decide +kernel
private theorem en529a12 : loop 12 (fun i => nonzeroCase (529 + i)) = true :=
  joinBlocks nonzeroCase 529 6 6 en529a6 en535a6
private theorem en541a6 : loop 6 (fun i => nonzeroCase (541 + i)) = true :=
  by decide +kernel
private theorem en547a6 : loop 6 (fun i => nonzeroCase (547 + i)) = true :=
  by decide +kernel
private theorem en541a12 : loop 12 (fun i => nonzeroCase (541 + i)) = true :=
  joinBlocks nonzeroCase 541 6 6 en541a6 en547a6
private theorem en529a24 : loop 24 (fun i => nonzeroCase (529 + i)) = true :=
  joinBlocks nonzeroCase 529 12 12 en529a12 en541a12
private theorem en553a6 : loop 6 (fun i => nonzeroCase (553 + i)) = true :=
  by decide +kernel
private theorem en559a6 : loop 6 (fun i => nonzeroCase (559 + i)) = true :=
  by decide +kernel
private theorem en553a12 : loop 12 (fun i => nonzeroCase (553 + i)) = true :=
  joinBlocks nonzeroCase 553 6 6 en553a6 en559a6
private theorem en565a6 : loop 6 (fun i => nonzeroCase (565 + i)) = true :=
  by decide +kernel
private theorem en571a6 : loop 6 (fun i => nonzeroCase (571 + i)) = true :=
  by decide +kernel
private theorem en565a12 : loop 12 (fun i => nonzeroCase (565 + i)) = true :=
  joinBlocks nonzeroCase 565 6 6 en565a6 en571a6
private theorem en553a24 : loop 24 (fun i => nonzeroCase (553 + i)) = true :=
  joinBlocks nonzeroCase 553 12 12 en553a12 en565a12
private theorem en529a48 : loop 48 (fun i => nonzeroCase (529 + i)) = true :=
  joinBlocks nonzeroCase 529 24 24 en529a24 en553a24
private theorem en481a96 : loop 96 (fun i => nonzeroCase (481 + i)) = true :=
  joinBlocks nonzeroCase 481 48 48 en481a48 en529a48
theorem en385a192 : loop 192 (fun i => nonzeroCase (385 + i)) = true :=
  joinBlocks nonzeroCase 385 96 96 en385a96 en481a96
end OAI.NumberTheory.Beal.Edwards.Search
