import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data031
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data032

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data067 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0265Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12254, 12470, 14594, 14810, 15984, 16288], 24⟩, [⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 6], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 3, 7, 6], ![0, 1, 8, 12, 11, 6], ![0, 1, 8, 12, 7, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 3, 7, 6], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 3, 7, 6], ![0, 13, 14, 15, 6, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 14, 17, 7, 6], ![0, 13, 14, 17, 15, 6], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 18, 4, 5], ![0, 13, 14, 18, 16, 5], ![0, 19, 8, 9, 4, 5], ![0, 19, 8, 9, 10, 5], ![0, 19, 8, 3, 4, 5], ![0, 19, 14, 3, 4, 5], ![0, 19, 14, 18, 4, 5], ![0, 19, 14, 18, 16, 5], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 5], ![0, 19, 20, 21, 10, 5], ![0, 19, 20, 21, 16, 5], ![0, 19, 20, 18, 4, 5], ![0, 19, 20, 18, 16, 5], ![0, 19, 8, 11, 6, 5], ![0, 19, 8, 11, 10, 5], ![0, 19, 8, 3, 6, 5], ![0, 19, 8, 3, 7, 6], ![0, 19, 8, 12, 11, 6], ![0, 19, 8, 12, 7, 6], ![0, 19, 22, 11, 6, 5], ![0, 19, 22, 11, 10, 5], ![0, 19, 22, 15, 6, 5], ![0, 19, 22, 15, 16, 5], ![0, 19, 22, 21, 10, 5], ![0, 19, 22, 21, 16, 5], ![0, 19, 14, 3, 6, 5], ![0, 19, 14, 3, 7, 6], ![0, 19, 14, 15, 6, 5], ![0, 19, 14, 15, 16, 5], ![0, 19, 14, 17, 7, 6], ![0, 19, 14, 17, 15, 6], ![0, 19, 23, 12, 11, 6], ![0, 19, 23, 12, 7, 6], ![0, 19, 23, 22, 11, 6], ![0, 19, 23, 22, 15, 6], ![0, 19, 23, 17, 7, 6], ![0, 19, 23, 17, 15, 6]], [
      ⟨⟨![⟨24, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨66384, 0⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 14⟩], ⟨0, 6960⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨7428, 0⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [6, 7, 8, 9, 10, 11, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 20760⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨1, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨26784, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [3, 24, 30], [4, 25, 31]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨28, 0⟩], ⟨64140, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨43, 0⟩], ⟨125340, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 6⟩, ⟨0, 129⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 208740⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [6, 7, 10, 32, 33, 36, 37, 40, 42, 43, 44, 45, 46, 47, 54, 56, 57], [8, 9, 11, 34, 35, 38, 39, 41, 48, 49, 50, 51, 52, 53, 55, 58, 59]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 1⟩, ⟨43, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨46140, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨135, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨43, 0⟩], ⟨326100, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 14256⟩⟩, [12, 13, 14], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 7416⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨1, 0⟩, ⟨45, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨47052, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [15, 16, 19, 22, 28, 34, 48, 49, 52, 58], [17, 18, 20, 23, 29, 35, 50, 51, 53, 59]⟩,
      ⟨⟨![⟨137, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨135, 0⟩, ⟨135, 0⟩], ⟨295452, 0⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 126252⟩⟩, [15, 16, 17, 18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨105948, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 45⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 45252⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 4⟩, ⟨26, 0⟩], ⟨58356, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨0, 32616⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 49776⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨111396, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 41196⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨4, 0⟩, ⟨0, 26⟩], ⟨0, 58356⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [30, 31, 36, 37, 38, 39, 40, 41, 54, 55], [32, 33, 42, 43, 44, 45, 46, 47, 56, 57]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [30, 31], [34, 35]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [32, 36, 37, 38, 39, 40, 41, 42, 43, 46, 54, 55, 56], [33, 44, 45, 47, 48, 49, 50, 51, 52, 53, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨6, 0⟩, ⟨0, 117⟩, ⟨18, 0⟩, ⟨0, 76⟩], ⟨0, 166908⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨36276, 0⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨78, 0⟩], ⟨276372, 0⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 5⟩, ⟨39, 0⟩, ⟨0, 9⟩, ⟨0, 5⟩], ⟨32196, 0⟩⟩, [38, 48], [39, 49]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨123, 0⟩, ⟨117, 0⟩, ⟨111, 0⟩, ⟨31, 0⟩], ⟨284268, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 6⟩, ⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 195348⟩⟩, [42], [43]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 78⟩, ⟨41, 0⟩, ⟨0, 4⟩], ⟨0, 47412⟩⟩, [42, 43], [46, 47]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45756, 0⟩⟩, [42, 43, 44, 45, 46, 47], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨112644, 0⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 6⟩, ⟨0, 117⟩, ⟨6, 0⟩, ⟨0, 80⟩], ⟨0, 183228⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨131, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨129, 0⟩, ⟨133, 0⟩], ⟨280596, 0⟩⟩, [48, 49], [52, 53]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩], ⟨98796, 0⟩⟩, [48, 49, 50, 51, 52, 53], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩, ⟨94, 0⟩, ⟨90, 0⟩], ⟨120804, 0⟩⟩, [50], [51]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨37596, 0⟩⟩, [50, 51], [52, 53]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [15, 15, 15, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [18, 19, 19, 20, 20, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [19, 19, 20, 20, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [22, 23, 23, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [23, 23, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [19, 21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [21, 21, 21, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [7, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [26, 26, 26, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [29, 29, 30, 30, 30, 30, 30, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [19, 30, 30, 30, 30, 30, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [30, 30, 30, 30, 30, 30, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [7, 31, 31, 32, 32, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [31, 31, 32, 32, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [33, 11, 11, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [11, 11, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [19, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [34, 11, 11, 35, 35, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [11, 11, 35, 35, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [37, 38, 38, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [38, 38, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [11, 31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [31, 31, 31, 31, 31, 31, 33, 33, 33, 33, 33, 33, 36, 36, 36, 36, 36, 36], [39, 33, 33, 40, 40, 11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [33, 33, 40, 40, 11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [42, 43, 43, 11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [43, 43, 11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [33, 11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [11, 11, 11, 11, 11, 11, 41, 41, 41, 41, 41, 41], [37, 19, 19, 44, 44, 45, 45, 45, 45, 45, 45], [19, 19, 44, 44, 45, 45, 45, 45, 45, 45], [46, 47, 47, 45, 45, 45, 45, 45, 45], [47, 47, 45, 45, 45, 45, 45, 45], [19, 45, 45, 45, 45, 45, 45], [45, 45, 45, 45, 45, 45], [11, 31, 31, 33, 33], [31, 31, 33, 33], [33, 11, 11], [11, 11], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0426 w150MassD6Chunk0426_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0427 w150MassD6Chunk0427_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0428 w150MassD6Chunk0428_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0429 w150MassD6Chunk0429_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0430 w150MassD6Chunk0430_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781510391199460555659350506935417777289600857800704⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0266Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8264, 8296, 9624, 9912, 10656, 10848], 16⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 3, 7, 8], ![0, 9, 6, 3, 8, 5], ![0, 9, 10, 3, 7, 8], ![0, 9, 10, 3, 8, 5], ![0, 9, 10, 11, 7, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 12, 8, 5], ![0, 9, 10, 12, 13, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 14, 4, 5], ![0, 9, 10, 14, 13, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 14, 4, 5], ![0, 15, 10, 14, 13, 5]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 79128⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [2, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 48396⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 26⟩], ⟨28596, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [7, 8, 9, 14, 18], [10, 11, 12, 15, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 48396⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 6⟩, ⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 86⟩], ⟨0, 194028⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 65556⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7], [9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7], [10, 12, 12, 11, 11, 11, 7, 7, 7, 7], [12, 12, 11, 11, 11, 7, 7, 7, 7], [13, 11, 11, 11, 7, 7, 7, 7], [11, 11, 11, 7, 7, 7, 7], [14, 14, 7, 7, 7, 7], [10, 7, 7, 7, 7], [7, 7, 7, 7], [1, 1, 1], [15, 15], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781509677575614202679568434117461581217219754328064⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_misc : w150D6Packet0266Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices01 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices02 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices03 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices04 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices_all : sliceLedger w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_vertices01, w150D6Packet0266_vertices02, w150D6Packet0266_vertices03, w150D6Packet0266_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_vertices_all_standard : sliceLedger w150D6Packet0266Packet.geometry.vertices (w150D6Packet0266Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0266_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes01 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes02 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes03 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes04 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes05 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes06 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_planes_all : sliceLedger w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_planes01, w150D6Packet0266_planes02, w150D6Packet0266_planes03, w150D6Packet0266_planes04, w150D6Packet0266_planes05, w150D6Packet0266_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs01 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs02 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs03 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs04 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs05 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_pairs_all : sliceLedger (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_pairs01, w150D6Packet0266_pairs02, w150D6Packet0266_pairs03, w150D6Packet0266_pairs04, w150D6Packet0266_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes01 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes02 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes03 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes04 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes05 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes06 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes07 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volumes_all : sliceLedger (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_volumes01, w150D6Packet0266_volumes02, w150D6Packet0266_volumes03, w150D6Packet0266_volumes04, w150D6Packet0266_volumes05, w150D6Packet0266_volumes06, w150D6Packet0266_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0266 : List (ChamberPacket 5) := [w150D6Packet0266Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_checked : w150D6Packet0266.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0266_misc w150D6Packet0266_vertices_all_standard w150D6Packet0266_planes_all w150D6Packet0266_pairs_all w150D6Packet0266_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0266_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0266) 32651735040000000000000 4478976000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0267Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13352, 13464, 15798, 15910, 17316, 17760], 26⟩, [⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 3, 4, 5], ![0, 7, 4, 9, 10, 11], ![0, 7, 4, 9, 12, 11], ![0, 7, 4, 9, 13, 14], ![0, 7, 4, 9, 12, 14], ![0, 7, 4, 5, 12, 11], ![0, 7, 4, 5, 12, 14], ![0, 7, 15, 9, 10, 11], ![0, 7, 15, 9, 12, 11], ![0, 7, 15, 16, 10, 11], ![0, 7, 15, 16, 17, 10], ![0, 7, 15, 18, 12, 11], ![0, 7, 15, 18, 16, 11], ![0, 7, 15, 9, 13, 14], ![0, 7, 15, 9, 12, 14], ![0, 7, 15, 19, 13, 14], ![0, 7, 15, 19, 20, 14], ![0, 7, 15, 18, 12, 14], ![0, 7, 15, 18, 20, 14], ![0, 7, 8, 4, 9, 10], ![0, 7, 8, 4, 9, 13], ![0, 7, 8, 15, 9, 10], ![0, 7, 8, 15, 17, 10], ![0, 7, 8, 15, 9, 13], ![0, 7, 8, 15, 19, 13], ![0, 21, 2, 3, 4, 5], ![0, 21, 4, 9, 10, 11], ![0, 21, 4, 9, 12, 11], ![0, 21, 4, 9, 13, 14], ![0, 21, 4, 9, 12, 14], ![0, 21, 4, 5, 12, 11], ![0, 21, 4, 5, 12, 14], ![0, 21, 22, 2, 4, 5], ![0, 21, 22, 4, 10, 11], ![0, 21, 22, 4, 5, 11], ![0, 21, 23, 3, 4, 5], ![0, 21, 23, 4, 13, 14], ![0, 21, 23, 4, 5, 14], ![0, 24, 1, 7, 4, 5], ![0, 24, 1, 7, 8, 4], ![0, 24, 1, 2, 4, 5], ![0, 24, 22, 2, 4, 5], ![0, 24, 22, 4, 10, 11], ![0, 24, 22, 4, 5, 11], ![0, 24, 7, 4, 10, 11], ![0, 24, 7, 4, 5, 11], ![0, 24, 7, 16, 10, 11], ![0, 24, 7, 16, 17, 10], ![0, 24, 7, 8, 4, 10], ![0, 24, 7, 8, 17, 10], ![0, 25, 6, 7, 4, 5], ![0, 25, 6, 7, 8, 4], ![0, 25, 6, 3, 4, 5], ![0, 25, 23, 3, 4, 5], ![0, 25, 23, 4, 13, 14], ![0, 25, 23, 4, 5, 14], ![0, 25, 7, 4, 13, 14], ![0, 25, 7, 4, 5, 14], ![0, 25, 7, 19, 13, 14], ![0, 25, 7, 19, 20, 14], ![0, 25, 7, 8, 4, 13], ![0, 25, 7, 8, 19, 13]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨1, 0⟩, ⟨0, 44⟩], ⟨0, 78660⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨84600, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨11880, 0⟩⟩, [0, 1, 2, 3, 53, 54, 55], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 56, 57, 58]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨127620, 0⟩⟩, [0, 1, 2, 3], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨0, 43020⟩⟩, [0, 1, 2, 3], [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1, 41, 53, 59, 60], [2, 42, 54, 63, 64]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [1, 2, 41, 42, 53, 54], [3, 43, 55]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 327⟩, ⟨0, 138⟩, ⟨0, 233⟩, ⟨0, 141⟩], ⟨0, 514920⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 57⟩, ⟨0, 48⟩, ⟨0, 53⟩, ⟨0, 51⟩], ⟨0, 149880⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 12828⟩⟩, [4, 5, 47], [8, 9, 48]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨12828, 0⟩⟩, [4, 5, 6, 7, 8, 9, 22, 23, 47, 48, 51], [10, 11, 12, 13, 14, 15, 24, 25, 49, 50, 52]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨13, 0⟩], ⟨55368, 0⟩⟩, [4, 5, 6, 7, 8, 9], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [4, 5, 6, 7, 8, 9, 47, 48], [22, 23, 24, 25, 26, 27, 51, 52]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 75168⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨0, 39⟩, ⟨16, 0⟩, ⟨0, 11⟩, ⟨19, 0⟩], ⟨20088, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 71⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 13⟩], ⟨0, 55368⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 137052⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨231, 0⟩, ⟨231, 0⟩, ⟨141, 0⟩, ⟨325, 0⟩, ⟨231, 0⟩], ⟨678084, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨135, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨43, 0⟩], ⟨326100, 0⟩⟩, [10, 11, 24], [12, 13, 25]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨8, 0⟩], ⟨25656, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 39⟩], ⟨0, 111396⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [10, 11, 12, 13, 14, 15, 49, 50], [22, 23, 24, 25, 26, 27, 51, 52]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 258⟩, ⟨0, 301⟩], ⟨0, 479388⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨86, 0⟩, ⟨86, 0⟩], ⟨150336, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨9, 0⟩], ⟨91596, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨69, 0⟩, ⟨39, 0⟩], ⟨116676, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 65⟩], ⟨0, 128556⟩⟩, [16, 17, 20], [18, 19, 21]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨86, 0⟩, ⟨26, 0⟩], ⟨110736, 0⟩⟩, [16, 17], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [16, 17, 18, 19, 20, 21, 61, 62], [22, 23, 24, 25, 26, 27, 63, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨0, 5940⟩⟩, [18, 61], [19, 62]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨9432, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 51⟩, ⟨0, 46⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 141768⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨15, 0⟩], ⟨63480, 0⟩⟩, [22, 23], [26, 27]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 75⟩], ⟨0, 148740⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨96, 0⟩, ⟨1, 0⟩, ⟨97, 0⟩, ⟨48, 0⟩], ⟨141672, 0⟩⟩, [28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨24, 0⟩], ⟨68856, 0⟩⟩, [28], [35, 36, 37]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨0, 0⟩, ⟨0, 91⟩, ⟨5, 0⟩, ⟨0, 48⟩], ⟨0, 133752⟩⟩, [28], [38, 39, 40]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 25548⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 69⟩, ⟨23, 0⟩, ⟨0, 24⟩], ⟨0, 68856⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 12⟩], ⟨0, 34428⟩⟩, [29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [29, 30, 36, 45], [33, 34, 37, 46]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 91⟩, ⟨0, 0⟩, ⟨0, 92⟩, ⟨0, 45⟩], ⟨0, 132900⟩⟩, [29, 30, 31, 32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [29, 30, 31, 32, 33, 34], [38, 39, 40]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [31, 32, 39, 57], [33, 34, 40, 58]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 45⟩], ⟨0, 128940⟩⟩, [33], [34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [35, 44], [36, 37, 45, 46]⟩,
      ⟨⟨![⟨0, 97⟩, ⟨0, 5⟩, ⟨0, 92⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 142524⟩⟩, [35, 36, 37], [38, 39, 40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [38, 56], [39, 40, 57, 58]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [41, 42, 43], [44, 45, 46]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [41, 42, 43], [47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52], [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [44, 45, 46], [47, 48, 49, 50, 51, 52]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [49], [50]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨13860, 0⟩⟩, [53, 54, 55], [59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [56, 57, 58], [59, 60, 61, 62, 63, 64]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 45⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨5940, 0⟩⟩, [59], [60]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨0, 5940⟩⟩, [59, 60], [61, 62]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 15⟩], ⟨0, 7260⟩⟩, [63], [64]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [8, 8, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 17, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 17, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [19, 20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [24, 25, 25, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [25, 25, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [26, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [22, 22, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [27, 28, 28, 29, 29, 30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [28, 28, 29, 29, 30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [31, 32, 32, 30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [32, 32, 30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [28, 30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [30, 30, 30, 30, 30, 30, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [33, 10, 10, 34, 34, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [10, 10, 34, 34, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [20, 35, 35, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [35, 35, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [36, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [37, 37, 37, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [42, 43, 43, 44, 44, 45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [43, 43, 44, 44, 45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [47, 48, 48, 45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [48, 48, 45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [49, 45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [45, 45, 45, 46, 46, 46, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [50, 50, 51, 51, 51, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [44, 51, 51, 51, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [51, 51, 51, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [52, 52, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [48, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41], [5, 6, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [6, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [50, 50, 56, 56, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [44, 56, 56, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [56, 56, 56, 56, 56, 56, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [9, 10, 10, 12, 12, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [10, 10, 12, 12, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [57, 23, 23, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [23, 23, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [10, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55], [5, 6, 2, 2, 2, 58, 58, 58, 58, 58, 58], [6, 2, 2, 2, 58, 58, 58, 58, 58, 58], [2, 2, 2, 58, 58, 58, 58, 58, 58], [52, 52, 59, 59, 59, 59, 59, 59], [48, 59, 59, 59, 59, 59, 59], [59, 59, 59, 59, 59, 59], [60, 61, 61, 5, 5], [61, 61, 5, 5], [31, 30, 30], [30, 30], [62], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0434 w150MassD6Chunk0434_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0435 w150MassD6Chunk0435_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0436 w150MassD6Chunk0436_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0437 w150MassD6Chunk0437_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0438 w150MassD6Chunk0438_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0439 w150MassD6Chunk0439_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0439 w150MassD6Chunk0439_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0439 w150MassD6Chunk0439_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0439 w150MassD6Chunk0439_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0439 w150MassD6Chunk0439_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781510435800950952718061488806397863783330463350784⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0268 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5544, 5580, 5634, 5670, 6660, 6912], 10⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781510435975175523932544874782792209222083746463744⟩,
  ⟨⟨⟨![5506, 5670, 5686, 5702, 6660, 6776], 10⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨14, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962129837016465540836080994738146132378115321937002496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0268_fast : w150D6Packet0268.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0268_checked : w150D6Packet0268.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0268_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0268_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0268) 32651735040000000000000 923097600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0269Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8880, 9008, 9040, 9168, 10656, 10848], 16⟩, [⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4692⟩⟩, [0, 4, 5, 6, 7], [1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4032⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [2, 9, 11, 13, 14], [3, 10, 12, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 8, 8, 8, 8, 8, 8, 9, 9, 9], [4, 8, 8, 8, 8, 8, 8, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9], [4, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [7, 4, 4, 12, 12, 12], [4, 4, 12, 12, 12], [10, 12, 12, 12], [12, 12, 12], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760019740202641917402069125938716486500211490816⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_misc : w150D6Packet0269Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices01 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices02 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices03 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices04 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices_all : sliceLedger w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_vertices01, w150D6Packet0269_vertices02, w150D6Packet0269_vertices03, w150D6Packet0269_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_vertices_all_standard : sliceLedger w150D6Packet0269Packet.geometry.vertices (w150D6Packet0269Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0269_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes01 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes02 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes03 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes04 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes05 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_planes_all : sliceLedger w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_planes01, w150D6Packet0269_planes02, w150D6Packet0269_planes03, w150D6Packet0269_planes04, w150D6Packet0269_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs01 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs02 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs03 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs04 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs05 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_pairs_all : sliceLedger (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_pairs01, w150D6Packet0269_pairs02, w150D6Packet0269_pairs03, w150D6Packet0269_pairs04, w150D6Packet0269_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes01 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes02 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes03 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes04 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes05 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes06 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes07 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volumes_all : sliceLedger (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_volumes01, w150D6Packet0269_volumes02, w150D6Packet0269_volumes03, w150D6Packet0269_volumes04, w150D6Packet0269_volumes05, w150D6Packet0269_volumes06, w150D6Packet0269_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0269 : List (ChamberPacket 5) := [w150D6Packet0269Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_checked : w150D6Packet0269.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0269_misc w150D6Packet0269_vertices_all_standard w150D6Packet0269_planes_all w150D6Packet0269_pairs_all w150D6Packet0269_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0269_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0269) 32651735040000000000000 331776000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0270 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5580, 5596, 5612, 5776, 6660, 6776], 10⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132759306116356288937619996307982520414119108018176⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0270_fast : w150D6Packet0270.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0270_checked : w150D6Packet0270.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0270_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0270_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0270) 32651735040000000000000 55296000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0271Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10030, 10106, 10192, 10268, 11988, 12216], 18⟩, [⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 9, 6, 4], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 6, 4], ![0, 10, 11, 12, 6, 4], ![0, 10, 11, 12, 13, 6], ![0, 10, 11, 14, 2, 6], ![0, 10, 11, 14, 13, 6], ![0, 10, 8, 2, 3, 4], ![0, 10, 8, 2, 6, 4], ![0, 10, 8, 9, 6, 4], ![0, 10, 15, 12, 6, 4], ![0, 10, 15, 12, 13, 6], ![0, 10, 15, 9, 6, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 6, 7, 5], ![0, 11, 2, 6, 4, 5], ![0, 11, 12, 6, 7, 5], ![0, 11, 12, 6, 4, 5], ![0, 11, 12, 16, 7, 5], ![0, 11, 12, 16, 17, 7], ![0, 11, 12, 13, 6, 7], ![0, 11, 12, 13, 17, 7], ![0, 11, 14, 2, 6, 7], ![0, 11, 14, 13, 6, 7], ![0, 11, 14, 13, 17, 7]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 12], [4, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3, 4, 12, 13], [5, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [6, 7, 10, 12, 13, 14], [8, 9, 11, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 18, 19, 20], [10, 11, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [8, 15], [9, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9432, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [18], [19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [18, 19, 20, 27], [21, 22, 23, 24, 25, 26, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 10⟩], ⟨0, 27024⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 9480⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨9480, 0⟩⟩, [21, 22, 25, 28], [23, 24, 26, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [21, 22], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6540⟩⟩, [23, 24], [25, 26]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [14, 14, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [10, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [8, 8, 8, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 16, 17, 17, 17, 17, 17, 17, 9, 9, 9], [18, 17, 17, 17, 17, 17, 17, 9, 9, 9], [17, 17, 17, 17, 17, 17, 9, 9, 9], [19, 20, 20, 21, 21, 22, 22, 22], [20, 20, 21, 21, 22, 22, 22], [23, 24, 24, 22, 22, 22], [24, 24, 22, 22, 22], [20, 22, 22, 22], [22, 22, 22], [17, 17], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨40, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760064341693038976113050996918802980229817040896⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_misc : w150D6Packet0271Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices01 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices02 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices03 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices04 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices05 : sliceAll w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices_all : sliceLedger w150D6Packet0271Packet.geometry.vertices (fastVertexTest w150D6Packet0271Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_vertices01, w150D6Packet0271_vertices02, w150D6Packet0271_vertices03, w150D6Packet0271_vertices04, w150D6Packet0271_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_vertices_all_standard : sliceLedger w150D6Packet0271Packet.geometry.vertices (w150D6Packet0271Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0271_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes01 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes02 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes03 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes04 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes05 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes06 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes07 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes08 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes09 : sliceAll w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_planes_all : sliceLedger w150D6Packet0271Packet.geometry.planes (fun G => G.check w150D6Packet0271Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_planes01, w150D6Packet0271_planes02, w150D6Packet0271_planes03, w150D6Packet0271_planes04, w150D6Packet0271_planes05, w150D6Packet0271_planes06, w150D6Packet0271_planes07, w150D6Packet0271_planes08, w150D6Packet0271_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs01 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs02 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs03 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs04 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs05 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs06 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs07 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs08 : sliceAll (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_pairs_all : sliceLedger (List.range w150D6Packet0271Packet.geometry.faces.length) w150D6Packet0271Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_pairs01, w150D6Packet0271_pairs02, w150D6Packet0271_pairs03, w150D6Packet0271_pairs04, w150D6Packet0271_pairs05, w150D6Packet0271_pairs06, w150D6Packet0271_pairs07, w150D6Packet0271_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes01 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes02 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes03 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes04 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes05 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes06 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes07 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes08 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes09 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes10 : sliceAll (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volumes_all : sliceLedger (List.finRange w150D6Packet0271Packet.masses.length) (w150D6Packet0271Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0271_volumes01, w150D6Packet0271_volumes02, w150D6Packet0271_volumes03, w150D6Packet0271_volumes04, w150D6Packet0271_volumes05, w150D6Packet0271_volumes06, w150D6Packet0271_volumes07, w150D6Packet0271_volumes08, w150D6Packet0271_volumes09, w150D6Packet0271_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0271 : List (ChamberPacket 5) := [w150D6Packet0271Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_checked : w150D6Packet0271.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0271_misc w150D6Packet0271_vertices_all_standard w150D6Packet0271_planes_all w150D6Packet0271_pairs_all w150D6Packet0271_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0271_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0271) 32651735040000000000000 456192000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0272Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8937, 8993, 9021, 9077, 10656, 10916], 16⟩, [⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 8, 9, 10, 3], ![0, 1, 11, 2, 3, 5], ![0, 1, 11, 2, 7, 5], ![0, 1, 11, 9, 3, 5], ![0, 1, 11, 9, 10, 3], ![0, 1, 11, 12, 2, 3], ![0, 1, 11, 12, 10, 3], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 3, 5], ![0, 15, 8, 9, 10, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1, 14], [2, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 17], [4, 5, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [4, 8, 18], [5, 9, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9432, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [0, 1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [8, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [1, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 11, 12, 12, 12, 12], [13, 13, 12, 12, 12, 12], [5, 12, 12, 12, 12], [12, 12, 12, 12], [14, 14, 14], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨60, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760064515917610190596436973313148418983100153856⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_misc : w150D6Packet0272Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices01 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices02 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices03 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices04 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices_all : sliceLedger w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_vertices01, w150D6Packet0272_vertices02, w150D6Packet0272_vertices03, w150D6Packet0272_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_vertices_all_standard : sliceLedger w150D6Packet0272Packet.geometry.vertices (w150D6Packet0272Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0272_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes01 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes02 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes03 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes04 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes05 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_planes_all : sliceLedger w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_planes01, w150D6Packet0272_planes02, w150D6Packet0272_planes03, w150D6Packet0272_planes04, w150D6Packet0272_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs01 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs02 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs03 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs04 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs05 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_pairs_all : sliceLedger (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_pairs01, w150D6Packet0272_pairs02, w150D6Packet0272_pairs03, w150D6Packet0272_pairs04, w150D6Packet0272_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes01 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes02 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes03 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes04 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes05 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes06 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes07 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volumes_all : sliceLedger (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_volumes01, w150D6Packet0272_volumes02, w150D6Packet0272_volumes03, w150D6Packet0272_volumes04, w150D6Packet0272_volumes05, w150D6Packet0272_volumes06, w150D6Packet0272_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0272 : List (ChamberPacket 5) := [w150D6Packet0272Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_checked : w150D6Packet0272.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0272_misc w150D6Packet0272_vertices_all_standard w150D6Packet0272_planes_all w150D6Packet0272_pairs_all w150D6Packet0272_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0272_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0272) 32651735040000000000000 808876800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0273 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6100, 6524, 6800, 7352, 8640, 11384], 13⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 4, 5, 7, 8], ![0, 9, 1, 2, 3, 6], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 4, 5, 7], ![0, 10, 9, 2, 3, 6], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 3, 4, 6], ![0, 10, 11, 12, 4, 6], ![0, 10, 11, 12, 9, 6], ![0, 10, 11, 9, 3, 6]], [
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨39516, 0⟩⟩, [0, 5, 9], [1, 6, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 1, 5, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2244, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7, 9, 10], [4, 8, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 1788⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 15⟩], ⟨0, 5364⟩⟩, [8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9852, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨5364, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 3, 6, 6, 6, 6, 6], [1, 3, 6, 6, 6, 6, 6], [3, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7], [0, 8, 8, 3], [8, 8, 3], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0442 w150MassD6Chunk0442_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0443 w150MassD6Chunk0443_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725558298746729536634943639729549898094793411003805922838446080⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0273_fast : w150D6Packet0273.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0273_checked : w150D6Packet0273.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0273_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0273_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0273) 32651735040000000000000 1252561190400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0274 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4837, 4961, 5147, 5519, 6660, 8876], 10⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 8], ![0, 1, 6, 7, 2, 3], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨1560, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0444 w150MassD6Chunk0444_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725583407153671083357998982887242728760457820421080179349127168⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0274_fast : w150D6Packet0274.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0274_checked : w150D6Packet0274.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0274_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0274_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0274) 32651735040000000000000 457245907200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0275 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6658, 6886, 7366, 8098, 9300, 12092], 14⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 6, 8], ![0, 1, 9, 2, 7, 8], ![0, 1, 10, 2, 4, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 3, 6], ![0, 11, 2, 7, 6, 8], ![0, 11, 12, 7, 3, 6], ![0, 11, 12, 7, 6, 8], ![0, 11, 12, 6, 8, 13], ![0, 10, 11, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨6936, 0⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12336, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 17⟩], ⟨0, 64872⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 2⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3816, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 31⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [8, 10], [9, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [6, 2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [2, 3, 4, 4, 4, 4, 4, 4, 4, 5], [7, 4, 4, 4, 4, 4, 4, 4, 5], [4, 4, 4, 4, 4, 4, 4, 5], [8, 9, 9, 10, 10, 10, 11], [9, 9, 10, 10, 10, 11], [12, 10, 10, 10, 11], [10, 10, 10, 11], [12, 13, 11], [13, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0445 w150MassD6Chunk0445_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0446 w150MassD6Chunk0446_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751617725156564235664789066058149206464607444162860255641699606331392⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0275_fast : w150D6Packet0275.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0275_checked : w150D6Packet0275.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0275_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0275_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0275) 32651735040000000000000 972005443200 = true := by decide +kernel

end Goldbach.DS7.Finite
