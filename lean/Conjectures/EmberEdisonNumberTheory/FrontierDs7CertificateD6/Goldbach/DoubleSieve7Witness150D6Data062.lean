import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data029

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data062 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0228Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11670, 11834, 11902, 12066, 13968, 14160], 21⟩, [⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 6, 3, 5], ![0, 1, 11, 6, 5, 7], ![0, 1, 11, 5, 10, 7], ![0, 1, 11, 5, 12, 10], ![0, 1, 11, 9, 6, 7], ![0, 1, 11, 9, 10, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 5], ![0, 13, 2, 6, 5, 7], ![0, 13, 14, 6, 3, 5], ![0, 13, 14, 6, 5, 7], ![0, 13, 14, 15, 5, 7], ![0, 16, 8, 2, 6, 7], ![0, 16, 8, 9, 6, 7], ![0, 16, 8, 9, 10, 7], ![0, 16, 13, 2, 6, 7], ![0, 16, 13, 14, 6, 7], ![0, 16, 13, 14, 15, 7], ![0, 16, 17, 9, 6, 7], ![0, 16, 17, 9, 10, 7], ![0, 16, 17, 14, 6, 7], ![0, 16, 17, 14, 15, 7], ![0, 16, 17, 18, 10, 7], ![0, 16, 17, 18, 15, 7], ![0, 19, 11, 6, 3, 5], ![0, 19, 11, 6, 5, 7], ![0, 19, 11, 5, 10, 7], ![0, 19, 11, 5, 12, 10], ![0, 19, 11, 9, 6, 7], ![0, 19, 11, 9, 10, 7], ![0, 19, 14, 6, 3, 5], ![0, 19, 14, 6, 5, 7], ![0, 19, 14, 15, 5, 7], ![0, 19, 20, 5, 10, 7], ![0, 19, 20, 5, 12, 10], ![0, 19, 20, 15, 5, 7], ![0, 19, 20, 18, 10, 7], ![0, 19, 20, 18, 15, 7], ![0, 19, 17, 9, 6, 7], ![0, 19, 17, 9, 10, 7], ![0, 19, 17, 14, 6, 7], ![0, 19, 17, 14, 15, 7], ![0, 19, 17, 18, 10, 7], ![0, 19, 17, 18, 15, 7]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [0, 1, 2, 6, 7, 12, 13, 14, 15, 16, 17, 30, 31, 36, 37, 38, 41], [3, 4, 5, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [12, 13, 14, 15, 16, 17, 36, 37, 38, 41]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 10572⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 39, 40], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [1, 6, 13, 15, 30, 36], [2, 7, 14, 16, 31, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [3, 18, 21, 22, 23], [4, 5, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨7656, 0⟩⟩, [3, 4, 5, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [6, 7, 8, 9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [4, 10, 19, 24, 26, 27, 34, 44, 46, 47], [5, 11, 20, 25, 28, 29, 35, 45, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [6, 7, 30, 31, 36, 37, 38], [8, 9, 32, 33, 39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6996, 0⟩⟩, [8, 32], [9, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [8, 9, 32, 33, 39, 40, 41, 42, 43], [10, 11, 34, 35, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [15, 16, 36, 37], [17, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [18, 19, 20, 24, 25, 28, 42, 44, 45, 48], [21, 22, 23, 26, 27, 29, 43, 46, 47, 49]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [22, 26, 46], [23, 27, 47]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [24, 25, 44, 45], [28, 29, 48, 49]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [30, 31, 32, 33, 34, 35], [39, 40, 41, 42, 43]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9912, 0⟩⟩, [39], [40]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 10, 10, 1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 1, 1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 13, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [6, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [7, 7, 15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 15, 16, 16, 16, 16, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 17, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 15, 15, 19, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 19, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 10, 10, 1, 1, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [10, 10, 1, 1, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [11, 12, 12, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [9, 3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [3, 3, 3, 20, 20, 20, 20, 20, 4, 4, 4, 4, 4, 4], [6, 14, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [14, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1], [21, 3, 4, 4, 12, 12, 12, 12, 12, 12], [3, 4, 4, 12, 12, 12, 12, 12, 12], [1, 1, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [9, 15, 15, 19, 19], [15, 15, 19, 19], [18, 9, 9], [9, 9], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨48, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430586734059832381152374744202812898679216668672⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_misc : w150D6Packet0228Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices01 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices02 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices03 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices04 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices05 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices06 : sliceAll w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices_all : sliceLedger w150D6Packet0228Packet.geometry.vertices (fastVertexTest w150D6Packet0228Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_vertices01, w150D6Packet0228_vertices02, w150D6Packet0228_vertices03, w150D6Packet0228_vertices04, w150D6Packet0228_vertices05, w150D6Packet0228_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_vertices_all_standard : sliceLedger w150D6Packet0228Packet.geometry.vertices (w150D6Packet0228Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0228_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes01 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes02 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes03 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes04 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes05 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes06 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes07 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes08 : sliceAll w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 21 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_planes_all : sliceLedger w150D6Packet0228Packet.geometry.planes (fun G => G.check w150D6Packet0228Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_planes01, w150D6Packet0228_planes02, w150D6Packet0228_planes03, w150D6Packet0228_planes04, w150D6Packet0228_planes05, w150D6Packet0228_planes06, w150D6Packet0228_planes07, w150D6Packet0228_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs01 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs02 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs03 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs04 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs05 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs06 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs07 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs08 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs09 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs10 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs11 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs12 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs13 : sliceAll (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_pairs_all : sliceLedger (List.range w150D6Packet0228Packet.geometry.faces.length) w150D6Packet0228Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_pairs01, w150D6Packet0228_pairs02, w150D6Packet0228_pairs03, w150D6Packet0228_pairs04, w150D6Packet0228_pairs05, w150D6Packet0228_pairs06, w150D6Packet0228_pairs07, w150D6Packet0228_pairs08, w150D6Packet0228_pairs09, w150D6Packet0228_pairs10, w150D6Packet0228_pairs11, w150D6Packet0228_pairs12, w150D6Packet0228_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes01 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes02 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes03 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes04 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes05 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes06 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes07 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes08 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes09 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes10 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes11 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes12 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes13 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes14 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes15 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes16 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes17 : sliceAll (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volumes_all : sliceLedger (List.finRange w150D6Packet0228Packet.masses.length) (w150D6Packet0228Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0228_volumes01, w150D6Packet0228_volumes02, w150D6Packet0228_volumes03, w150D6Packet0228_volumes04, w150D6Packet0228_volumes05, w150D6Packet0228_volumes06, w150D6Packet0228_volumes07, w150D6Packet0228_volumes08, w150D6Packet0228_volumes09, w150D6Packet0228_volumes10, w150D6Packet0228_volumes11, w150D6Packet0228_volumes12, w150D6Packet0228_volumes13, w150D6Packet0228_volumes14, w150D6Packet0228_volumes15, w150D6Packet0228_volumes16, w150D6Packet0228_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0228 : List (ChamberPacket 5) := [w150D6Packet0228Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_checked : w150D6Packet0228.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0228_misc w150D6Packet0228_vertices_all_standard w150D6Packet0228_planes_all w150D6Packet0228_pairs_all w150D6Packet0228_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0228_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0228) 32651735040000000000000 508032000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0229Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 8968, 9008, 9256, 10656, 10784], 16⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 6, 5, 8], ![0, 1, 2, 6, 9, 8], ![0, 1, 6, 10, 5, 8], ![0, 1, 6, 10, 11, 8], ![0, 1, 6, 9, 11, 8], ![0, 1, 3, 12, 10, 5], ![0, 1, 3, 12, 4, 5], ![0, 1, 3, 6, 10, 5], ![0, 13, 14, 9, 11, 8], ![0, 13, 6, 10, 5, 8], ![0, 13, 6, 10, 11, 8], ![0, 13, 6, 9, 11, 8], ![0, 15, 13, 6, 10, 5], ![0, 15, 3, 12, 10, 5], ![0, 15, 3, 12, 4, 5], ![0, 15, 3, 6, 10, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3486⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [4, 6, 13], [5, 7, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4692, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [9, 17], [10, 18]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6996⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨19572, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [2, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [8, 9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [10, 11, 5, 5, 5, 5, 6, 6, 6, 6], [11, 5, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 5, 6, 6, 6, 6], [12, 12, 12, 9, 9, 9, 9], [7, 13, 9, 9, 9, 9], [13, 9, 9, 9, 9], [9, 9, 9, 9], [14, 14, 14], [10, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨68, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718429873110213479401370301926246616826298113196032⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_misc : w150D6Packet0229Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices01 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices02 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices03 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices04 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices_all : sliceLedger w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_vertices01, w150D6Packet0229_vertices02, w150D6Packet0229_vertices03, w150D6Packet0229_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_vertices_all_standard : sliceLedger w150D6Packet0229Packet.geometry.vertices (w150D6Packet0229Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0229_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes01 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes02 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes03 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes04 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes05 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes06 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_planes_all : sliceLedger w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_planes01, w150D6Packet0229_planes02, w150D6Packet0229_planes03, w150D6Packet0229_planes04, w150D6Packet0229_planes05, w150D6Packet0229_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs01 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs02 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs03 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs04 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs05 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_pairs_all : sliceLedger (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_pairs01, w150D6Packet0229_pairs02, w150D6Packet0229_pairs03, w150D6Packet0229_pairs04, w150D6Packet0229_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes01 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes02 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes03 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes04 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes05 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes06 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes07 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volumes_all : sliceLedger (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_volumes01, w150D6Packet0229_volumes02, w150D6Packet0229_volumes03, w150D6Packet0229_volumes04, w150D6Packet0229_volumes05, w150D6Packet0229_volumes06, w150D6Packet0229_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0229 : List (ChamberPacket 5) := [w150D6Packet0229Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_checked : w150D6Packet0229.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0229_misc w150D6Packet0229_vertices_all_standard w150D6Packet0229_planes_all w150D6Packet0229_pairs_all w150D6Packet0229_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0229_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0229) 32651735040000000000000 224640000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0230Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11176, 11240, 11368, 11432, 13296, 13488], 20⟩, [⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 568, 568, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 3, 4, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 11, 9, 10], ![0, 1, 3, 11, 12, 9], ![0, 1, 3, 6, 4, 9], ![0, 1, 3, 6, 12, 9], ![0, 1, 7, 13, 11, 12], ![0, 1, 7, 13, 14, 12], ![0, 1, 7, 3, 11, 12], ![0, 1, 7, 3, 6, 12], ![0, 1, 7, 8, 14, 12], ![0, 1, 7, 8, 6, 12], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 4, 9, 10], ![0, 15, 1, 4, 5, 10], ![0, 15, 16, 2, 4, 5], ![0, 17, 3, 4, 9, 10], ![0, 17, 3, 4, 5, 10], ![0, 17, 3, 11, 9, 10], ![0, 17, 3, 11, 12, 9], ![0, 17, 3, 6, 4, 9], ![0, 17, 3, 6, 12, 9], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 4], ![0, 17, 18, 16, 4, 5], ![0, 17, 15, 4, 9, 10], ![0, 17, 15, 4, 5, 10], ![0, 17, 15, 16, 4, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 4], ![0, 19, 2, 7, 3, 6], ![0, 19, 2, 7, 8, 6], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 3, 6, 4], ![0, 19, 18, 16, 4, 5], ![0, 19, 16, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 4, 5, 6, 32], [1, 7, 8, 9, 33]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1, 4, 5, 6, 7, 8, 9, 32, 33], [2, 3, 10, 11, 12, 13, 14, 15, 34, 35]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [16, 17, 18, 19, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 32, 33, 34, 35], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 36, 37, 38]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [2, 10, 12, 13, 34], [3, 11, 14, 15, 35]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩], ⟨0, 2508⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨2508, 0⟩⟩, [4, 5, 8], [6, 7, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [6, 7, 22, 23], [8, 9, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 10596⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 9480⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 8328⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2472⟩⟩, [16, 17, 18, 19], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [17, 29], [18, 30]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 9⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨7356, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 7356⟩⟩, [20, 21, 24], [22, 23, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [20, 21, 22, 26, 36], [23, 24, 25, 27, 37]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 36, 37], [28, 29, 30, 31, 38]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 2028⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [29, 30], [31]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9444, 0⟩⟩, [36, 37, 38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 0, 0, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [0, 10, 10, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [9, 1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 1, 1, 1, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 11, 11, 12, 12, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 12, 12, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [13, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [11, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [14, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [18, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [21, 10, 10, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [10, 10, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [20, 22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [22, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24], [21, 23, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [23, 25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [25, 25, 25, 24, 24, 24, 24, 24, 24, 24, 24], [18, 26, 24, 24, 24, 24, 24, 24, 24, 24], [26, 24, 24, 24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24, 24, 24], [0, 1, 1, 5, 5, 5, 4], [1, 1, 5, 5, 5, 4], [7, 5, 5, 5, 4], [5, 5, 5, 4], [21, 23, 27], [23, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨19, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430631335550229439863356615182899392408822218752⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_misc : w150D6Packet0230Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices01 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices02 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices03 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices04 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices05 : sliceAll w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices_all : sliceLedger w150D6Packet0230Packet.geometry.vertices (fastVertexTest w150D6Packet0230Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_vertices01, w150D6Packet0230_vertices02, w150D6Packet0230_vertices03, w150D6Packet0230_vertices04, w150D6Packet0230_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_vertices_all_standard : sliceLedger w150D6Packet0230Packet.geometry.vertices (w150D6Packet0230Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0230_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes01 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes02 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes03 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes04 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes05 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes06 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes07 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes08 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes09 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes10 : sliceAll w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_planes_all : sliceLedger w150D6Packet0230Packet.geometry.planes (fun G => G.check w150D6Packet0230Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_planes01, w150D6Packet0230_planes02, w150D6Packet0230_planes03, w150D6Packet0230_planes04, w150D6Packet0230_planes05, w150D6Packet0230_planes06, w150D6Packet0230_planes07, w150D6Packet0230_planes08, w150D6Packet0230_planes09, w150D6Packet0230_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs01 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs02 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs03 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs04 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs05 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs06 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs07 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs08 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs09 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs10 : sliceAll (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_pairs_all : sliceLedger (List.range w150D6Packet0230Packet.geometry.faces.length) w150D6Packet0230Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_pairs01, w150D6Packet0230_pairs02, w150D6Packet0230_pairs03, w150D6Packet0230_pairs04, w150D6Packet0230_pairs05, w150D6Packet0230_pairs06, w150D6Packet0230_pairs07, w150D6Packet0230_pairs08, w150D6Packet0230_pairs09, w150D6Packet0230_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes01 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes02 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes03 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes04 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes05 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes06 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes07 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes08 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes09 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes10 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes11 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes12 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes13 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes14 : sliceAll (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volumes_all : sliceLedger (List.finRange w150D6Packet0230Packet.masses.length) (w150D6Packet0230Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0230_volumes01, w150D6Packet0230_volumes02, w150D6Packet0230_volumes03, w150D6Packet0230_volumes04, w150D6Packet0230_volumes05, w150D6Packet0230_volumes06, w150D6Packet0230_volumes07, w150D6Packet0230_volumes08, w150D6Packet0230_volumes09, w150D6Packet0230_volumes10, w150D6Packet0230_volumes11, w150D6Packet0230_volumes12, w150D6Packet0230_volumes13, w150D6Packet0230_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0230 : List (ChamberPacket 5) := [w150D6Packet0230Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_checked : w150D6Packet0230.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0230_misc w150D6Packet0230_vertices_all_standard w150D6Packet0230_planes_all w150D6Packet0230_pairs_all w150D6Packet0230_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0230_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0230) 32651735040000000000000 243648000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0231 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7308, 7340, 7356, 7388, 8640, 8768], 13⟩, [⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 3, 5], ![0, 12, 2, 6, 7, 3], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718430631509774800654346742591577244831162105331712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0231_fast : w150D6Packet0231.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0231_checked : w150D6Packet0231.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0231_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0231_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0231) 32651735040000000000000 44928000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0232 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5144, 5240, 5288, 5840, 6660, 7828], 10⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨35, by decide⟩],
    161390602950985728260060282036149901347981691429725775185849785906700882246714869503891862076035551000701750147161260032⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0232_fast : w150D6Packet0232.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0232_checked : w150D6Packet0232.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0232_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0232_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0232) 32651735040000000000000 5116802400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0233Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9356, 9620, 9752, 10136, 11988, 13948], 18⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1320, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨9900, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 11, 11, 12, 12, 13, 13, 13], [11, 11, 12, 12, 13, 13, 13], [8, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [11, 13, 13, 13], [13, 13, 13], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725768445863119119040933579961097748984193666749445365558629871275474944⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_misc : w150D6Packet0233Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices01 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices02 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices03 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices04 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices_all : sliceLedger w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_vertices01, w150D6Packet0233_vertices02, w150D6Packet0233_vertices03, w150D6Packet0233_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_vertices_all_standard : sliceLedger w150D6Packet0233Packet.geometry.vertices (w150D6Packet0233Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0233_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes01 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes02 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes03 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes04 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes05 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_planes_all : sliceLedger w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_planes01, w150D6Packet0233_planes02, w150D6Packet0233_planes03, w150D6Packet0233_planes04, w150D6Packet0233_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs01 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs02 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs03 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs04 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs05 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_pairs_all : sliceLedger (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_pairs01, w150D6Packet0233_pairs02, w150D6Packet0233_pairs03, w150D6Packet0233_pairs04, w150D6Packet0233_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes01 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes02 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes03 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes04 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes05 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes06 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes07 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volumes_all : sliceLedger (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_volumes01, w150D6Packet0233_volumes02, w150D6Packet0233_volumes03, w150D6Packet0233_volumes04, w150D6Packet0233_volumes05, w150D6Packet0233_volumes06, w150D6Packet0233_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0233 : List (ChamberPacket 5) := [w150D6Packet0233Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_checked : w150D6Packet0233.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0233_misc w150D6Packet0233_vertices_all_standard w150D6Packet0233_planes_all w150D6Packet0233_pairs_all w150D6Packet0233_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0233_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0233) 32651735040000000000000 164630264400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0234 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4644, 4812, 6012, 6180, 6660, 7692], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 615, 615, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 2448⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨13, by decide⟩],
    161390602950985728260060282036149901347981691429725775185939774437179385702145045156491752698390817974008146693143396352⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0234_fast : w150D6Packet0234.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0234_checked : w150D6Packet0234.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0234_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0234_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0234) 32651735040000000000000 339494133600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0235Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7744, 8044, 9130, 9662, 10656, 12364], 16⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨10308, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 11, 11, 12, 12, 13, 13, 13], [11, 11, 12, 12, 13, 13, 13], [8, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [11, 13, 13, 13], [13, 13, 13], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0332 w150MassD6Chunk0332_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347981691429725775185836930402346810324510359582581918291829396982406049051195736064⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_misc : w150D6Packet0235Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices01 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices02 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices03 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices04 : sliceAll w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices_all : sliceLedger w150D6Packet0235Packet.geometry.vertices (fastVertexTest w150D6Packet0235Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_vertices01, w150D6Packet0235_vertices02, w150D6Packet0235_vertices03, w150D6Packet0235_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_vertices_all_standard : sliceLedger w150D6Packet0235Packet.geometry.vertices (w150D6Packet0235Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0235_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes01 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes02 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes03 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes04 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes05 : sliceAll w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_planes_all : sliceLedger w150D6Packet0235Packet.geometry.planes (fun G => G.check w150D6Packet0235Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_planes01, w150D6Packet0235_planes02, w150D6Packet0235_planes03, w150D6Packet0235_planes04, w150D6Packet0235_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs01 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs02 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs03 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs04 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs05 : sliceAll (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_pairs_all : sliceLedger (List.range w150D6Packet0235Packet.geometry.faces.length) w150D6Packet0235Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_pairs01, w150D6Packet0235_pairs02, w150D6Packet0235_pairs03, w150D6Packet0235_pairs04, w150D6Packet0235_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes01 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes02 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes03 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes04 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes05 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes06 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes07 : sliceAll (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volumes_all : sliceLedger (List.finRange w150D6Packet0235Packet.masses.length) (w150D6Packet0235Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0235_volumes01, w150D6Packet0235_volumes02, w150D6Packet0235_volumes03, w150D6Packet0235_volumes04, w150D6Packet0235_volumes05, w150D6Packet0235_volumes06, w150D6Packet0235_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0235 : List (ChamberPacket 5) := [w150D6Packet0235Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_checked : w150D6Packet0235.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0235_misc w150D6Packet0235_vertices_all_standard w150D6Packet0235_planes_all w150D6Packet0235_pairs_all w150D6Packet0235_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0235_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0235) 32651735040000000000000 633463092000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0236Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8108, 8336, 8594, 9406, 10656, 12500], 16⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 12, 15], [4, 5, 6, 7, 13, 14, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 13956⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 9, 9, 9, 9, 9, 9, 1, 1, 1], [9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 1, 1, 10, 10, 11, 11, 11], [1, 1, 10, 10, 11, 11, 11], [8, 12, 12, 11, 11, 11], [12, 12, 11, 11, 11], [1, 11, 11, 11], [11, 11, 11], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725775185836930402346810324510533807153132775215373376751487804478849024⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_misc : w150D6Packet0236Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices01 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices02 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices03 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices04 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices_all : sliceLedger w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_vertices01, w150D6Packet0236_vertices02, w150D6Packet0236_vertices03, w150D6Packet0236_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_vertices_all_standard : sliceLedger w150D6Packet0236Packet.geometry.vertices (w150D6Packet0236Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0236_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes01 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes02 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes03 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes04 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes05 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_planes_all : sliceLedger w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_planes01, w150D6Packet0236_planes02, w150D6Packet0236_planes03, w150D6Packet0236_planes04, w150D6Packet0236_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs01 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs02 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs03 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs04 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs05 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_pairs_all : sliceLedger (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_pairs01, w150D6Packet0236_pairs02, w150D6Packet0236_pairs03, w150D6Packet0236_pairs04, w150D6Packet0236_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes01 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes02 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes03 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes04 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes05 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes06 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes07 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volumes_all : sliceLedger (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_volumes01, w150D6Packet0236_volumes02, w150D6Packet0236_volumes03, w150D6Packet0236_volumes04, w150D6Packet0236_volumes05, w150D6Packet0236_volumes06, w150D6Packet0236_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0236 : List (ChamberPacket 5) := [w150D6Packet0236Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_checked : w150D6Packet0236.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0236_misc w150D6Packet0236_vertices_all_standard w150D6Packet0236_planes_all w150D6Packet0236_pairs_all w150D6Packet0236_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0236_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0236) 32651735040000000000000 30174768000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0237Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8860, 9328, 10330, 10526, 11988, 13768], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 1, 12, 11, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 8, 3, 4, 5], ![0, 16, 8, 3, 6, 5], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 6, 5], ![0, 16, 8, 11, 10, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 9, 4, 5], ![0, 16, 17, 9, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 3, 12, 15, 18, 24], [1, 4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17], [3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨11880, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [3, 4, 18, 19, 24, 25, 26], [5, 6, 20, 21, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 4, 5, 18, 19, 20, 27], [6, 7, 8, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [5, 6, 20, 21], [7, 8, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [7, 10, 22], [8, 11, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 51624⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 51624⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2484⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 9, 9, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 6, 6, 7, 7, 14, 14, 14, 15, 15, 15], [6, 6, 7, 7, 14, 14, 14, 15, 15, 15], [7, 9, 9, 14, 14, 14, 15, 15, 15], [9, 9, 14, 14, 14, 15, 15, 15], [10, 14, 14, 14, 15, 15, 15], [14, 14, 14, 15, 15, 15], [0, 13, 6, 6, 6], [13, 6, 6, 6], [6, 6, 6], [7, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429725768445850263614686861657756587827674249882543291347262928775309950976⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_misc : w150D6Packet0237Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices01 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices02 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices03 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices04 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices05 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices_all : sliceLedger w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_vertices01, w150D6Packet0237_vertices02, w150D6Packet0237_vertices03, w150D6Packet0237_vertices04, w150D6Packet0237_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_vertices_all_standard : sliceLedger w150D6Packet0237Packet.geometry.vertices (w150D6Packet0237Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0237_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes01 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes02 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes03 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes04 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes05 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes06 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_planes_all : sliceLedger w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_planes01, w150D6Packet0237_planes02, w150D6Packet0237_planes03, w150D6Packet0237_planes04, w150D6Packet0237_planes05, w150D6Packet0237_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs01 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs02 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs03 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs04 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs05 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs06 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs07 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs08 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_pairs_all : sliceLedger (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_pairs01, w150D6Packet0237_pairs02, w150D6Packet0237_pairs03, w150D6Packet0237_pairs04, w150D6Packet0237_pairs05, w150D6Packet0237_pairs06, w150D6Packet0237_pairs07, w150D6Packet0237_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes01 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes02 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes03 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes04 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes05 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes06 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes07 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes08 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes09 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes10 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volumes_all : sliceLedger (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_volumes01, w150D6Packet0237_volumes02, w150D6Packet0237_volumes03, w150D6Packet0237_volumes04, w150D6Packet0237_volumes05, w150D6Packet0237_volumes06, w150D6Packet0237_volumes07, w150D6Packet0237_volumes08, w150D6Packet0237_volumes09, w150D6Packet0237_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0237 : List (ChamberPacket 5) := [w150D6Packet0237Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_checked : w150D6Packet0237.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0237_misc w150D6Packet0237_vertices_all_standard w150D6Packet0237_planes_all w150D6Packet0237_pairs_all w150D6Packet0237_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0237_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0237) 32651735040000000000000 667677686400 = true := by decide +kernel

end Goldbach.DS7.Finite
