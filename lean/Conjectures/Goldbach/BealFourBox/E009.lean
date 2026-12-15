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
private theorem en577a6 : loop 6 (fun i => nonzeroCase (577 + i)) = true :=
  by decide +kernel
private theorem en583a6 : loop 6 (fun i => nonzeroCase (583 + i)) = true :=
  by decide +kernel
private theorem en577a12 : loop 12 (fun i => nonzeroCase (577 + i)) = true :=
  joinBlocks nonzeroCase 577 6 6 en577a6 en583a6
private theorem en589a6 : loop 6 (fun i => nonzeroCase (589 + i)) = true :=
  by decide +kernel
private theorem en595a6 : loop 6 (fun i => nonzeroCase (595 + i)) = true :=
  by decide +kernel
private theorem en589a12 : loop 12 (fun i => nonzeroCase (589 + i)) = true :=
  joinBlocks nonzeroCase 589 6 6 en589a6 en595a6
private theorem en577a24 : loop 24 (fun i => nonzeroCase (577 + i)) = true :=
  joinBlocks nonzeroCase 577 12 12 en577a12 en589a12
private theorem en601a6 : loop 6 (fun i => nonzeroCase (601 + i)) = true :=
  by decide +kernel
private theorem en607a6 : loop 6 (fun i => nonzeroCase (607 + i)) = true :=
  by decide +kernel
private theorem en601a12 : loop 12 (fun i => nonzeroCase (601 + i)) = true :=
  joinBlocks nonzeroCase 601 6 6 en601a6 en607a6
private theorem en613a6 : loop 6 (fun i => nonzeroCase (613 + i)) = true :=
  by decide +kernel
private theorem en619a6 : loop 6 (fun i => nonzeroCase (619 + i)) = true :=
  by decide +kernel
private theorem en613a12 : loop 12 (fun i => nonzeroCase (613 + i)) = true :=
  joinBlocks nonzeroCase 613 6 6 en613a6 en619a6
private theorem en601a24 : loop 24 (fun i => nonzeroCase (601 + i)) = true :=
  joinBlocks nonzeroCase 601 12 12 en601a12 en613a12
private theorem en577a48 : loop 48 (fun i => nonzeroCase (577 + i)) = true :=
  joinBlocks nonzeroCase 577 24 24 en577a24 en601a24
private theorem en625a6 : loop 6 (fun i => nonzeroCase (625 + i)) = true :=
  by decide +kernel
private theorem en631a6 : loop 6 (fun i => nonzeroCase (631 + i)) = true :=
  by decide +kernel
private theorem en625a12 : loop 12 (fun i => nonzeroCase (625 + i)) = true :=
  joinBlocks nonzeroCase 625 6 6 en625a6 en631a6
private theorem en637a6 : loop 6 (fun i => nonzeroCase (637 + i)) = true :=
  by decide +kernel
private theorem en643a6 : loop 6 (fun i => nonzeroCase (643 + i)) = true :=
  by decide +kernel
private theorem en637a12 : loop 12 (fun i => nonzeroCase (637 + i)) = true :=
  joinBlocks nonzeroCase 637 6 6 en637a6 en643a6
private theorem en625a24 : loop 24 (fun i => nonzeroCase (625 + i)) = true :=
  joinBlocks nonzeroCase 625 12 12 en625a12 en637a12
private theorem en649a6 : loop 6 (fun i => nonzeroCase (649 + i)) = true :=
  by decide +kernel
private theorem en655a6 : loop 6 (fun i => nonzeroCase (655 + i)) = true :=
  by decide +kernel
private theorem en649a12 : loop 12 (fun i => nonzeroCase (649 + i)) = true :=
  joinBlocks nonzeroCase 649 6 6 en649a6 en655a6
private theorem en661a6 : loop 6 (fun i => nonzeroCase (661 + i)) = true :=
  by decide +kernel
private theorem en667a6 : loop 6 (fun i => nonzeroCase (667 + i)) = true :=
  by decide +kernel
private theorem en661a12 : loop 12 (fun i => nonzeroCase (661 + i)) = true :=
  joinBlocks nonzeroCase 661 6 6 en661a6 en667a6
private theorem en649a24 : loop 24 (fun i => nonzeroCase (649 + i)) = true :=
  joinBlocks nonzeroCase 649 12 12 en649a12 en661a12
private theorem en625a48 : loop 48 (fun i => nonzeroCase (625 + i)) = true :=
  joinBlocks nonzeroCase 625 24 24 en625a24 en649a24
private theorem en577a96 : loop 96 (fun i => nonzeroCase (577 + i)) = true :=
  joinBlocks nonzeroCase 577 48 48 en577a48 en625a48
private theorem en673a6 : loop 6 (fun i => nonzeroCase (673 + i)) = true :=
  by decide +kernel
private theorem en679a6 : loop 6 (fun i => nonzeroCase (679 + i)) = true :=
  by decide +kernel
private theorem en673a12 : loop 12 (fun i => nonzeroCase (673 + i)) = true :=
  joinBlocks nonzeroCase 673 6 6 en673a6 en679a6
private theorem en685a6 : loop 6 (fun i => nonzeroCase (685 + i)) = true :=
  by decide +kernel
private theorem en691a6 : loop 6 (fun i => nonzeroCase (691 + i)) = true :=
  by decide +kernel
private theorem en685a12 : loop 12 (fun i => nonzeroCase (685 + i)) = true :=
  joinBlocks nonzeroCase 685 6 6 en685a6 en691a6
private theorem en673a24 : loop 24 (fun i => nonzeroCase (673 + i)) = true :=
  joinBlocks nonzeroCase 673 12 12 en673a12 en685a12
private theorem en697a6 : loop 6 (fun i => nonzeroCase (697 + i)) = true :=
  by decide +kernel
private theorem en703a6 : loop 6 (fun i => nonzeroCase (703 + i)) = true :=
  by decide +kernel
private theorem en697a12 : loop 12 (fun i => nonzeroCase (697 + i)) = true :=
  joinBlocks nonzeroCase 697 6 6 en697a6 en703a6
private theorem en709a6 : loop 6 (fun i => nonzeroCase (709 + i)) = true :=
  by decide +kernel
private theorem en715a6 : loop 6 (fun i => nonzeroCase (715 + i)) = true :=
  by decide +kernel
private theorem en709a12 : loop 12 (fun i => nonzeroCase (709 + i)) = true :=
  joinBlocks nonzeroCase 709 6 6 en709a6 en715a6
private theorem en697a24 : loop 24 (fun i => nonzeroCase (697 + i)) = true :=
  joinBlocks nonzeroCase 697 12 12 en697a12 en709a12
private theorem en673a48 : loop 48 (fun i => nonzeroCase (673 + i)) = true :=
  joinBlocks nonzeroCase 673 24 24 en673a24 en697a24
private theorem en721a6 : loop 6 (fun i => nonzeroCase (721 + i)) = true :=
  by decide +kernel
private theorem en727a6 : loop 6 (fun i => nonzeroCase (727 + i)) = true :=
  by decide +kernel
private theorem en721a12 : loop 12 (fun i => nonzeroCase (721 + i)) = true :=
  joinBlocks nonzeroCase 721 6 6 en721a6 en727a6
private theorem en733a6 : loop 6 (fun i => nonzeroCase (733 + i)) = true :=
  by decide +kernel
private theorem en739a6 : loop 6 (fun i => nonzeroCase (739 + i)) = true :=
  by decide +kernel
private theorem en733a12 : loop 12 (fun i => nonzeroCase (733 + i)) = true :=
  joinBlocks nonzeroCase 733 6 6 en733a6 en739a6
private theorem en721a24 : loop 24 (fun i => nonzeroCase (721 + i)) = true :=
  joinBlocks nonzeroCase 721 12 12 en721a12 en733a12
private theorem en745a6 : loop 6 (fun i => nonzeroCase (745 + i)) = true :=
  by decide +kernel
private theorem en751a6 : loop 6 (fun i => nonzeroCase (751 + i)) = true :=
  by decide +kernel
private theorem en745a12 : loop 12 (fun i => nonzeroCase (745 + i)) = true :=
  joinBlocks nonzeroCase 745 6 6 en745a6 en751a6
private theorem en757a6 : loop 6 (fun i => nonzeroCase (757 + i)) = true :=
  by decide +kernel
private theorem en763a6 : loop 6 (fun i => nonzeroCase (763 + i)) = true :=
  by decide +kernel
private theorem en757a12 : loop 12 (fun i => nonzeroCase (757 + i)) = true :=
  joinBlocks nonzeroCase 757 6 6 en757a6 en763a6
private theorem en745a24 : loop 24 (fun i => nonzeroCase (745 + i)) = true :=
  joinBlocks nonzeroCase 745 12 12 en745a12 en757a12
private theorem en721a48 : loop 48 (fun i => nonzeroCase (721 + i)) = true :=
  joinBlocks nonzeroCase 721 24 24 en721a24 en745a24
private theorem en673a96 : loop 96 (fun i => nonzeroCase (673 + i)) = true :=
  joinBlocks nonzeroCase 673 48 48 en673a48 en721a48
theorem en577a192 : loop 192 (fun i => nonzeroCase (577 + i)) = true :=
  joinBlocks nonzeroCase 577 96 96 en577a96 en673a96
end OAI.NumberTheory.Beal.Edwards.Search
