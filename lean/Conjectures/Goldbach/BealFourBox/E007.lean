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
private theorem en193a6 : loop 6 (fun i => nonzeroCase (193 + i)) = true :=
  by decide +kernel
private theorem en199a6 : loop 6 (fun i => nonzeroCase (199 + i)) = true :=
  by decide +kernel
private theorem en193a12 : loop 12 (fun i => nonzeroCase (193 + i)) = true :=
  joinBlocks nonzeroCase 193 6 6 en193a6 en199a6
private theorem en205a6 : loop 6 (fun i => nonzeroCase (205 + i)) = true :=
  by decide +kernel
private theorem en211a6 : loop 6 (fun i => nonzeroCase (211 + i)) = true :=
  by decide +kernel
private theorem en205a12 : loop 12 (fun i => nonzeroCase (205 + i)) = true :=
  joinBlocks nonzeroCase 205 6 6 en205a6 en211a6
private theorem en193a24 : loop 24 (fun i => nonzeroCase (193 + i)) = true :=
  joinBlocks nonzeroCase 193 12 12 en193a12 en205a12
private theorem en217a6 : loop 6 (fun i => nonzeroCase (217 + i)) = true :=
  by decide +kernel
private theorem en223a6 : loop 6 (fun i => nonzeroCase (223 + i)) = true :=
  by decide +kernel
private theorem en217a12 : loop 12 (fun i => nonzeroCase (217 + i)) = true :=
  joinBlocks nonzeroCase 217 6 6 en217a6 en223a6
private theorem en229a6 : loop 6 (fun i => nonzeroCase (229 + i)) = true :=
  by decide +kernel
private theorem en235a6 : loop 6 (fun i => nonzeroCase (235 + i)) = true :=
  by decide +kernel
private theorem en229a12 : loop 12 (fun i => nonzeroCase (229 + i)) = true :=
  joinBlocks nonzeroCase 229 6 6 en229a6 en235a6
private theorem en217a24 : loop 24 (fun i => nonzeroCase (217 + i)) = true :=
  joinBlocks nonzeroCase 217 12 12 en217a12 en229a12
private theorem en193a48 : loop 48 (fun i => nonzeroCase (193 + i)) = true :=
  joinBlocks nonzeroCase 193 24 24 en193a24 en217a24
private theorem en241a6 : loop 6 (fun i => nonzeroCase (241 + i)) = true :=
  by decide +kernel
private theorem en247a6 : loop 6 (fun i => nonzeroCase (247 + i)) = true :=
  by decide +kernel
private theorem en241a12 : loop 12 (fun i => nonzeroCase (241 + i)) = true :=
  joinBlocks nonzeroCase 241 6 6 en241a6 en247a6
private theorem en253a6 : loop 6 (fun i => nonzeroCase (253 + i)) = true :=
  by decide +kernel
private theorem en259a6 : loop 6 (fun i => nonzeroCase (259 + i)) = true :=
  by decide +kernel
private theorem en253a12 : loop 12 (fun i => nonzeroCase (253 + i)) = true :=
  joinBlocks nonzeroCase 253 6 6 en253a6 en259a6
private theorem en241a24 : loop 24 (fun i => nonzeroCase (241 + i)) = true :=
  joinBlocks nonzeroCase 241 12 12 en241a12 en253a12
private theorem en265a6 : loop 6 (fun i => nonzeroCase (265 + i)) = true :=
  by decide +kernel
private theorem en271a6 : loop 6 (fun i => nonzeroCase (271 + i)) = true :=
  by decide +kernel
private theorem en265a12 : loop 12 (fun i => nonzeroCase (265 + i)) = true :=
  joinBlocks nonzeroCase 265 6 6 en265a6 en271a6
private theorem en277a6 : loop 6 (fun i => nonzeroCase (277 + i)) = true :=
  by decide +kernel
private theorem en283a6 : loop 6 (fun i => nonzeroCase (283 + i)) = true :=
  by decide +kernel
private theorem en277a12 : loop 12 (fun i => nonzeroCase (277 + i)) = true :=
  joinBlocks nonzeroCase 277 6 6 en277a6 en283a6
private theorem en265a24 : loop 24 (fun i => nonzeroCase (265 + i)) = true :=
  joinBlocks nonzeroCase 265 12 12 en265a12 en277a12
private theorem en241a48 : loop 48 (fun i => nonzeroCase (241 + i)) = true :=
  joinBlocks nonzeroCase 241 24 24 en241a24 en265a24
private theorem en193a96 : loop 96 (fun i => nonzeroCase (193 + i)) = true :=
  joinBlocks nonzeroCase 193 48 48 en193a48 en241a48
private theorem en289a6 : loop 6 (fun i => nonzeroCase (289 + i)) = true :=
  by decide +kernel
private theorem en295a6 : loop 6 (fun i => nonzeroCase (295 + i)) = true :=
  by decide +kernel
private theorem en289a12 : loop 12 (fun i => nonzeroCase (289 + i)) = true :=
  joinBlocks nonzeroCase 289 6 6 en289a6 en295a6
private theorem en301a6 : loop 6 (fun i => nonzeroCase (301 + i)) = true :=
  by decide +kernel
private theorem en307a6 : loop 6 (fun i => nonzeroCase (307 + i)) = true :=
  by decide +kernel
private theorem en301a12 : loop 12 (fun i => nonzeroCase (301 + i)) = true :=
  joinBlocks nonzeroCase 301 6 6 en301a6 en307a6
private theorem en289a24 : loop 24 (fun i => nonzeroCase (289 + i)) = true :=
  joinBlocks nonzeroCase 289 12 12 en289a12 en301a12
private theorem en313a6 : loop 6 (fun i => nonzeroCase (313 + i)) = true :=
  by decide +kernel
private theorem en319a6 : loop 6 (fun i => nonzeroCase (319 + i)) = true :=
  by decide +kernel
private theorem en313a12 : loop 12 (fun i => nonzeroCase (313 + i)) = true :=
  joinBlocks nonzeroCase 313 6 6 en313a6 en319a6
private theorem en325a6 : loop 6 (fun i => nonzeroCase (325 + i)) = true :=
  by decide +kernel
private theorem en331a6 : loop 6 (fun i => nonzeroCase (331 + i)) = true :=
  by decide +kernel
private theorem en325a12 : loop 12 (fun i => nonzeroCase (325 + i)) = true :=
  joinBlocks nonzeroCase 325 6 6 en325a6 en331a6
private theorem en313a24 : loop 24 (fun i => nonzeroCase (313 + i)) = true :=
  joinBlocks nonzeroCase 313 12 12 en313a12 en325a12
private theorem en289a48 : loop 48 (fun i => nonzeroCase (289 + i)) = true :=
  joinBlocks nonzeroCase 289 24 24 en289a24 en313a24
private theorem en337a6 : loop 6 (fun i => nonzeroCase (337 + i)) = true :=
  by decide +kernel
private theorem en343a6 : loop 6 (fun i => nonzeroCase (343 + i)) = true :=
  by decide +kernel
private theorem en337a12 : loop 12 (fun i => nonzeroCase (337 + i)) = true :=
  joinBlocks nonzeroCase 337 6 6 en337a6 en343a6
private theorem en349a6 : loop 6 (fun i => nonzeroCase (349 + i)) = true :=
  by decide +kernel
private theorem en355a6 : loop 6 (fun i => nonzeroCase (355 + i)) = true :=
  by decide +kernel
private theorem en349a12 : loop 12 (fun i => nonzeroCase (349 + i)) = true :=
  joinBlocks nonzeroCase 349 6 6 en349a6 en355a6
private theorem en337a24 : loop 24 (fun i => nonzeroCase (337 + i)) = true :=
  joinBlocks nonzeroCase 337 12 12 en337a12 en349a12
private theorem en361a6 : loop 6 (fun i => nonzeroCase (361 + i)) = true :=
  by decide +kernel
private theorem en367a6 : loop 6 (fun i => nonzeroCase (367 + i)) = true :=
  by decide +kernel
private theorem en361a12 : loop 12 (fun i => nonzeroCase (361 + i)) = true :=
  joinBlocks nonzeroCase 361 6 6 en361a6 en367a6
private theorem en373a6 : loop 6 (fun i => nonzeroCase (373 + i)) = true :=
  by decide +kernel
private theorem en379a6 : loop 6 (fun i => nonzeroCase (379 + i)) = true :=
  by decide +kernel
private theorem en373a12 : loop 12 (fun i => nonzeroCase (373 + i)) = true :=
  joinBlocks nonzeroCase 373 6 6 en373a6 en379a6
private theorem en361a24 : loop 24 (fun i => nonzeroCase (361 + i)) = true :=
  joinBlocks nonzeroCase 361 12 12 en361a12 en373a12
private theorem en337a48 : loop 48 (fun i => nonzeroCase (337 + i)) = true :=
  joinBlocks nonzeroCase 337 24 24 en337a24 en361a24
private theorem en289a96 : loop 96 (fun i => nonzeroCase (289 + i)) = true :=
  joinBlocks nonzeroCase 289 48 48 en289a48 en337a48
theorem en193a192 : loop 192 (fun i => nonzeroCase (193 + i)) = true :=
  joinBlocks nonzeroCase 193 96 96 en193a96 en289a96
end OAI.NumberTheory.Beal.Edwards.Search
