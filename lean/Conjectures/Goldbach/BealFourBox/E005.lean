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
private theorem ez1a9 : loop 9 (fun i => zeroCase (1 + i)) = true :=
  by decide +kernel
private theorem ez10a9 : loop 9 (fun i => zeroCase (10 + i)) = true :=
  by decide +kernel
private theorem ez1a18 : loop 18 (fun i => zeroCase (1 + i)) = true :=
  joinBlocks zeroCase 1 9 9 ez1a9 ez10a9
private theorem ez19a9 : loop 9 (fun i => zeroCase (19 + i)) = true :=
  by decide +kernel
private theorem ez28a10 : loop 10 (fun i => zeroCase (28 + i)) = true :=
  by decide +kernel
private theorem ez19a19 : loop 19 (fun i => zeroCase (19 + i)) = true :=
  joinBlocks zeroCase 19 9 10 ez19a9 ez28a10
private theorem ez1a37 : loop 37 (fun i => zeroCase (1 + i)) = true :=
  joinBlocks zeroCase 1 18 19 ez1a18 ez19a19
private theorem ez38a9 : loop 9 (fun i => zeroCase (38 + i)) = true :=
  by decide +kernel
private theorem ez47a10 : loop 10 (fun i => zeroCase (47 + i)) = true :=
  by decide +kernel
private theorem ez38a19 : loop 19 (fun i => zeroCase (38 + i)) = true :=
  joinBlocks zeroCase 38 9 10 ez38a9 ez47a10
private theorem ez57a9 : loop 9 (fun i => zeroCase (57 + i)) = true :=
  by decide +kernel
private theorem ez66a10 : loop 10 (fun i => zeroCase (66 + i)) = true :=
  by decide +kernel
private theorem ez57a19 : loop 19 (fun i => zeroCase (57 + i)) = true :=
  joinBlocks zeroCase 57 9 10 ez57a9 ez66a10
private theorem ez38a38 : loop 38 (fun i => zeroCase (38 + i)) = true :=
  joinBlocks zeroCase 38 19 19 ez38a19 ez57a19
private theorem ez1a75 : loop 75 (fun i => zeroCase (1 + i)) = true :=
  joinBlocks zeroCase 1 37 38 ez1a37 ez38a38
private theorem ez76a9 : loop 9 (fun i => zeroCase (76 + i)) = true :=
  by decide +kernel
private theorem ez85a9 : loop 9 (fun i => zeroCase (85 + i)) = true :=
  by decide +kernel
private theorem ez76a18 : loop 18 (fun i => zeroCase (76 + i)) = true :=
  joinBlocks zeroCase 76 9 9 ez76a9 ez85a9
private theorem ez94a9 : loop 9 (fun i => zeroCase (94 + i)) = true :=
  by decide +kernel
private theorem ez103a10 : loop 10 (fun i => zeroCase (103 + i)) = true :=
  by decide +kernel
private theorem ez94a19 : loop 19 (fun i => zeroCase (94 + i)) = true :=
  joinBlocks zeroCase 94 9 10 ez94a9 ez103a10
private theorem ez76a37 : loop 37 (fun i => zeroCase (76 + i)) = true :=
  joinBlocks zeroCase 76 18 19 ez76a18 ez94a19
private theorem ez113a9 : loop 9 (fun i => zeroCase (113 + i)) = true :=
  by decide +kernel
private theorem ez122a10 : loop 10 (fun i => zeroCase (122 + i)) = true :=
  by decide +kernel
private theorem ez113a19 : loop 19 (fun i => zeroCase (113 + i)) = true :=
  joinBlocks zeroCase 113 9 10 ez113a9 ez122a10
private theorem ez132a9 : loop 9 (fun i => zeroCase (132 + i)) = true :=
  by decide +kernel
private theorem ez141a10 : loop 10 (fun i => zeroCase (141 + i)) = true :=
  by decide +kernel
private theorem ez132a19 : loop 19 (fun i => zeroCase (132 + i)) = true :=
  joinBlocks zeroCase 132 9 10 ez132a9 ez141a10
private theorem ez113a38 : loop 38 (fun i => zeroCase (113 + i)) = true :=
  joinBlocks zeroCase 113 19 19 ez113a19 ez132a19
private theorem ez76a75 : loop 75 (fun i => zeroCase (76 + i)) = true :=
  joinBlocks zeroCase 76 37 38 ez76a37 ez113a38
private theorem ez1a150 : loop 150 (fun i => zeroCase (1 + i)) = true :=
  joinBlocks zeroCase 1 75 75 ez1a75 ez76a75
private theorem ez151a9 : loop 9 (fun i => zeroCase (151 + i)) = true :=
  by decide +kernel
private theorem ez160a9 : loop 9 (fun i => zeroCase (160 + i)) = true :=
  by decide +kernel
private theorem ez151a18 : loop 18 (fun i => zeroCase (151 + i)) = true :=
  joinBlocks zeroCase 151 9 9 ez151a9 ez160a9
private theorem ez169a9 : loop 9 (fun i => zeroCase (169 + i)) = true :=
  by decide +kernel
private theorem ez178a10 : loop 10 (fun i => zeroCase (178 + i)) = true :=
  by decide +kernel
private theorem ez169a19 : loop 19 (fun i => zeroCase (169 + i)) = true :=
  joinBlocks zeroCase 169 9 10 ez169a9 ez178a10
private theorem ez151a37 : loop 37 (fun i => zeroCase (151 + i)) = true :=
  joinBlocks zeroCase 151 18 19 ez151a18 ez169a19
private theorem ez188a9 : loop 9 (fun i => zeroCase (188 + i)) = true :=
  by decide +kernel
private theorem ez197a10 : loop 10 (fun i => zeroCase (197 + i)) = true :=
  by decide +kernel
private theorem ez188a19 : loop 19 (fun i => zeroCase (188 + i)) = true :=
  joinBlocks zeroCase 188 9 10 ez188a9 ez197a10
private theorem ez207a9 : loop 9 (fun i => zeroCase (207 + i)) = true :=
  by decide +kernel
private theorem ez216a10 : loop 10 (fun i => zeroCase (216 + i)) = true :=
  by decide +kernel
private theorem ez207a19 : loop 19 (fun i => zeroCase (207 + i)) = true :=
  joinBlocks zeroCase 207 9 10 ez207a9 ez216a10
private theorem ez188a38 : loop 38 (fun i => zeroCase (188 + i)) = true :=
  joinBlocks zeroCase 188 19 19 ez188a19 ez207a19
private theorem ez151a75 : loop 75 (fun i => zeroCase (151 + i)) = true :=
  joinBlocks zeroCase 151 37 38 ez151a37 ez188a38
private theorem ez226a9 : loop 9 (fun i => zeroCase (226 + i)) = true :=
  by decide +kernel
private theorem ez235a9 : loop 9 (fun i => zeroCase (235 + i)) = true :=
  by decide +kernel
private theorem ez226a18 : loop 18 (fun i => zeroCase (226 + i)) = true :=
  joinBlocks zeroCase 226 9 9 ez226a9 ez235a9
private theorem ez244a9 : loop 9 (fun i => zeroCase (244 + i)) = true :=
  by decide +kernel
private theorem ez253a10 : loop 10 (fun i => zeroCase (253 + i)) = true :=
  by decide +kernel
private theorem ez244a19 : loop 19 (fun i => zeroCase (244 + i)) = true :=
  joinBlocks zeroCase 244 9 10 ez244a9 ez253a10
private theorem ez226a37 : loop 37 (fun i => zeroCase (226 + i)) = true :=
  joinBlocks zeroCase 226 18 19 ez226a18 ez244a19
private theorem ez263a9 : loop 9 (fun i => zeroCase (263 + i)) = true :=
  by decide +kernel
private theorem ez272a10 : loop 10 (fun i => zeroCase (272 + i)) = true :=
  by decide +kernel
private theorem ez263a19 : loop 19 (fun i => zeroCase (263 + i)) = true :=
  joinBlocks zeroCase 263 9 10 ez263a9 ez272a10
private theorem ez282a9 : loop 9 (fun i => zeroCase (282 + i)) = true :=
  by decide +kernel
private theorem ez291a10 : loop 10 (fun i => zeroCase (291 + i)) = true :=
  by decide +kernel
private theorem ez282a19 : loop 19 (fun i => zeroCase (282 + i)) = true :=
  joinBlocks zeroCase 282 9 10 ez282a9 ez291a10
private theorem ez263a38 : loop 38 (fun i => zeroCase (263 + i)) = true :=
  joinBlocks zeroCase 263 19 19 ez263a19 ez282a19
private theorem ez226a75 : loop 75 (fun i => zeroCase (226 + i)) = true :=
  joinBlocks zeroCase 226 37 38 ez226a37 ez263a38
private theorem ez151a150 : loop 150 (fun i => zeroCase (151 + i)) = true :=
  joinBlocks zeroCase 151 75 75 ez151a75 ez226a75
theorem ez1a300 : loop 300 (fun i => zeroCase (1 + i)) = true :=
  joinBlocks zeroCase 1 150 150 ez1a150 ez151a150
end OAI.NumberTheory.Beal.Edwards.Search
