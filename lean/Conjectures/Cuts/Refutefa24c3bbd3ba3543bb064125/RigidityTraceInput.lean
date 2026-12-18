import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityTrace
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityKernelData
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityGramData0
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityGramData1
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.RigidityGramData2

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.RigidityCertificate.TraceInput

open RigidityWords RigidityTrace

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def word (j : ℕ) : Word := KernelData.words[j]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dTerms : Polynomial :=
  [(⟨-2, 4⟩, []), (⟨14, -2⟩, [0]), (⟨5, 3⟩, [1]),
    (⟨14, -2⟩, [2]), (⟨5, 3⟩, [3])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def localizer1 : Polynomial := [(351, [])] ++
  dTerms.flatMap fun u => dTerms.map fun v => (-(star u.1 * v.1), u.2 ++ v.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def localizer2 : Polynomial := [(351, [])] ++
  dTerms.flatMap fun u => dTerms.map fun v => (-(u.1 * star v.1), u.2 ++ v.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row0 (i : Fin 61) : Polynomial :=
  (List.finRange 61).map fun j =>
    (GramData0.gram i j * 169, (word j.val).reverse ++ word i.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row1 (i : Fin 29) : Polynomial :=
  (List.finRange 29).flatMap fun j => localizer1.map fun t =>
    (GramData1.gram i j * t.1, (word j.val).reverse ++ t.2 ++ word i.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def row2 (i : Fin 29) : Polynomial :=
  (List.finRange 29).flatMap fun j => localizer2.map fun t =>
    (GramData2.gram i j * t.1, (word j.val).reverse ++ t.2 ++ word i.val)

end AimeOrbitProof.RigidityCertificate.TraceInput
