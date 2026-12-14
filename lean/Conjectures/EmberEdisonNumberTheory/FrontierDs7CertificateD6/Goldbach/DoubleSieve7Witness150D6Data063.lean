import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data029
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data030

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data063 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0238Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12200, 12764, 13262, 13738, 15984, 18452], 24⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 17, 6, 4, 5], ![0, 13, 17, 6, 7, 5], ![0, 13, 17, 15, 4, 5], ![0, 13, 17, 15, 16, 5], ![0, 13, 17, 18, 7, 5], ![0, 13, 17, 18, 16, 5], ![0, 19, 12, 3, 4, 5], ![0, 19, 12, 9, 4, 5], ![0, 19, 12, 9, 10, 5], ![0, 19, 14, 3, 4, 5], ![0, 19, 14, 15, 4, 5], ![0, 19, 14, 15, 16, 5], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 5], ![0, 19, 20, 15, 4, 5], ![0, 19, 20, 15, 16, 5], ![0, 19, 20, 21, 10, 5], ![0, 19, 20, 21, 16, 5], ![0, 22, 8, 6, 4, 5], ![0, 22, 8, 6, 7, 5], ![0, 22, 8, 9, 4, 5], ![0, 22, 8, 9, 10, 5], ![0, 22, 8, 11, 7, 5], ![0, 22, 8, 11, 10, 5], ![0, 22, 17, 6, 4, 5], ![0, 22, 17, 6, 7, 5], ![0, 22, 17, 15, 4, 5], ![0, 22, 17, 15, 16, 5], ![0, 22, 17, 18, 7, 5], ![0, 22, 17, 18, 16, 5], ![0, 22, 20, 9, 4, 5], ![0, 22, 20, 9, 10, 5], ![0, 22, 20, 15, 4, 5], ![0, 22, 20, 15, 16, 5], ![0, 22, 20, 21, 10, 5], ![0, 22, 20, 21, 16, 5], ![0, 22, 23, 11, 7, 5], ![0, 22, 23, 11, 10, 5], ![0, 22, 23, 18, 7, 5], ![0, 22, 23, 18, 16, 5], ![0, 22, 23, 21, 10, 5], ![0, 22, 23, 21, 16, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 40, 42, 43, 44, 45, 46, 47, 54, 56, 57], [5, 6, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 41, 48, 49, 50, 51, 52, 53, 55, 58, 59]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨36888, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27402⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [1, 3, 13, 18, 36, 42], [2, 4, 14, 19, 37, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [3, 4, 36, 37], [7, 8, 40, 41]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [5, 10, 25, 30, 38, 48], [6, 11, 26, 31, 39, 49]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 13956⟩⟩, [5, 6, 38, 39], [7, 8, 40, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [9, 24], [10, 11, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨15024, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [15, 27], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [15, 16, 17, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [16, 20, 28, 32, 44, 50], [17, 21, 29, 33, 45, 51]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [18, 19, 22, 42, 43, 46, 56], [20, 21, 23, 44, 45, 47, 57]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [18, 19, 42, 43], [22, 23, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [20, 21, 44, 45, 48, 49, 50, 51, 52, 53], [22, 23, 46, 47, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨22320, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [24, 25, 26], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [30, 31, 34, 36, 37, 38, 39, 40, 41, 48, 49, 52, 54, 55, 58], [32, 33, 35, 42, 43, 44, 45, 46, 47, 50, 51, 53, 56, 57, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12834⟩⟩, [30, 31, 48, 49], [34, 35, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [32, 33, 50, 51], [34, 35, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [36, 37, 38, 39, 40, 41, 54, 55], [48, 49, 50, 51, 52, 53, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27402⟩⟩, [36, 37, 38, 39, 40, 41], [54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [42, 43, 44, 45, 46, 47], [54, 55, 56, 57, 58, 59]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 12, 12, 12, 13, 13, 13, 13, 13, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 12, 12, 12, 13, 13, 13, 13, 13, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 12, 12, 13, 13, 13, 13, 13, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 16, 16, 16, 16, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 16, 16, 16, 16, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 16, 16, 16, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 18, 18, 19, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 18, 19, 19, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [17, 20, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [20, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [11, 11, 21, 21, 21, 22, 22, 22, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [9, 21, 21, 21, 22, 22, 22, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [21, 21, 21, 22, 22, 22, 22, 22, 22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 23, 23, 23, 23, 23, 23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 23, 23, 23, 23, 23, 23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [23, 23, 23, 23, 23, 23, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [9, 24, 24, 25, 25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [24, 24, 25, 25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 26, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [26, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [24, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [6, 2, 2, 7, 7, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [2, 2, 7, 7, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [9, 10, 10, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [10, 10, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [2, 24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [24, 24, 24, 24, 24, 24, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28], [6, 18, 18, 19, 19, 2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [18, 18, 19, 19, 2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [17, 20, 20, 2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [20, 20, 2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [18, 2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [2, 2, 2, 2, 2, 2, 29, 29, 29, 29, 29, 29], [9, 24, 24, 25, 25, 20, 20, 20, 20, 20, 20], [24, 24, 25, 25, 20, 20, 20, 20, 20, 20], [17, 26, 26, 20, 20, 20, 20, 20, 20], [26, 26, 20, 20, 20, 20, 20, 20], [24, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20], [2, 24, 24, 27, 27], [24, 24, 27, 27], [18, 2, 2], [2, 2], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0338 w150MassD6Chunk0338_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0339 w150MassD6Chunk0339_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0340 w150MassD6Chunk0340_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347981691429725768445850263614686861657756762052245464365929267741608367528593063936⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0239 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6580, 7252, 7756, 8876, 9324, 10612], 14⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 8, 3, 6, 4, 5], ![0, 8, 3, 6, 7, 5], ![0, 8, 9, 10, 4, 5], ![0, 8, 9, 10, 11, 5], ![0, 8, 9, 12, 11, 5], ![0, 8, 9, 12, 7, 5], ![0, 8, 9, 6, 4, 5], ![0, 8, 9, 6, 7, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 10, 4, 5], ![0, 13, 8, 10, 11, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1, 3, 5, 6, 9], [2, 4, 7, 8, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [5, 13], [6, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨9, 0⟩], ⟨0, 6984⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨15528, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 10764⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8532⟩⟩, [12], [13, 14]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 3, 3, 7, 7, 5, 5, 5, 5], [3, 3, 7, 7, 5, 5, 5, 5], [8, 9, 9, 5, 5, 5, 5], [9, 9, 5, 5, 5, 5], [3, 5, 5, 5, 5], [5, 5, 5, 5], [10, 10, 10], [11, 11], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0341 w150MassD6Chunk0341_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240155819727070158570882054271052395594892967936⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0239_fast : w150D6Packet0239.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0239_checked : w150D6Packet0239.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0239_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0239_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0239) 32651735040000000000000 1471141245600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0240Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10490, 11138, 12470, 13594, 14652, 16856], 22⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 8, 9, 10, 3], ![0, 1, 8, 11, 2, 3], ![0, 1, 8, 11, 10, 3], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 3, 5], ![0, 1, 12, 9, 10, 3], ![0, 2, 3, 4, 5, 13], ![0, 2, 3, 4, 14, 13], ![0, 2, 6, 7, 5, 13], ![0, 2, 6, 7, 15, 13], ![0, 2, 6, 4, 5, 13], ![0, 2, 6, 4, 14, 13], ![0, 2, 6, 16, 15, 13], ![0, 2, 6, 16, 14, 13], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 9, 3, 5], ![0, 17, 12, 9, 10, 3], ![0, 17, 3, 4, 5, 13], ![0, 17, 3, 4, 14, 13], ![0, 17, 18, 9, 3, 5], ![0, 17, 18, 9, 10, 3], ![0, 17, 18, 3, 5, 13], ![0, 17, 18, 19, 10, 3], ![0, 20, 8, 2, 3, 5], ![0, 20, 8, 2, 7, 5], ![0, 20, 8, 9, 3, 5], ![0, 20, 8, 9, 10, 3], ![0, 20, 8, 11, 2, 3], ![0, 20, 8, 11, 10, 3], ![0, 20, 2, 3, 5, 13], ![0, 20, 2, 7, 5, 13], ![0, 20, 2, 7, 15, 13], ![0, 20, 18, 9, 3, 5], ![0, 20, 18, 9, 10, 3], ![0, 20, 18, 3, 5, 13], ![0, 20, 18, 19, 10, 3], ![0, 20, 21, 11, 2, 3], ![0, 20, 21, 11, 10, 3], ![0, 20, 21, 19, 10, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 3, 12, 13, 29, 35], [1, 2, 4, 14, 15, 16, 17, 18, 19, 30, 36, 37]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 7, 12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 33, 35, 36, 37, 42], [5, 6, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 38, 39, 40, 41, 43]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨0, 2328⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [3, 4, 29, 30], [7, 8, 33, 34]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨0, 3840⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [5, 10, 21, 25, 31, 38], [6, 11, 22, 26, 32, 39]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [5, 6, 31, 32], [7, 8, 33, 34]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [9, 20], [10, 11, 21, 22]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15288, 0⟩⟩, [12, 14, 15, 16], [13, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 39⟩], ⟨0, 1800⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨5, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨39, 0⟩], ⟨23832, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨6744, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨4272, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨22776, 0⟩⟩, [20, 21, 22], [23, 24]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [20, 21, 22], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [20, 21, 22, 23, 24, 25, 26, 27, 28], [29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨11520, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [23, 24], [25, 26, 27, 28]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17604, 0⟩⟩, [25, 26, 38, 39], [27, 40]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 24900⟩⟩, [25, 26, 38, 39], [28, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [27, 40], [28, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27456, 0⟩⟩, [29, 30, 31, 32, 33, 34], [35, 36, 37]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨10308, 0⟩⟩, [29, 30, 31, 32, 33, 34], [38, 39, 40, 41]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34296⟩⟩, [29, 30, 31, 32, 33, 34], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [35, 36, 37], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨7656, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [38, 39, 40, 41], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [42, 43], [44]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 16, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [9, 18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [18, 18, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [21, 22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [9, 23, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [23, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [25, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], [0, 2, 2, 7, 7, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [2, 2, 7, 7, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [9, 10, 10, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [10, 10, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [2, 26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [26, 26, 26, 27, 27, 27, 27, 28, 28, 28], [0, 0, 2, 2, 2, 2, 29, 29, 29], [30, 2, 2, 2, 2, 29, 29, 29], [2, 2, 2, 2, 29, 29, 29], [9, 23, 24, 31, 31, 31], [23, 24, 31, 31, 31], [25, 31, 31, 31], [31, 31, 31], [2, 32], [32], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0342 w150MassD6Chunk0342_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0343 w150MassD6Chunk0343_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0344 w150MassD6Chunk0344_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0345 w150MassD6Chunk0345_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0346 w150MassD6Chunk0346_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0347 w150MassD6Chunk0347_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0348 w150MassD6Chunk0348_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240200421217467217281863925251138889324498518016⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_misc : w150D6Packet0240Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices01 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices02 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices03 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices04 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices05 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices06 : sliceAll w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices_all : sliceLedger w150D6Packet0240Packet.geometry.vertices (fastVertexTest w150D6Packet0240Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_vertices01, w150D6Packet0240_vertices02, w150D6Packet0240_vertices03, w150D6Packet0240_vertices04, w150D6Packet0240_vertices05, w150D6Packet0240_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_vertices_all_standard : sliceLedger w150D6Packet0240Packet.geometry.vertices (w150D6Packet0240Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0240_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes01 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes02 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes03 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes04 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes05 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes06 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes07 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes08 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes09 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes10 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes11 : sliceAll w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_planes_all : sliceLedger w150D6Packet0240Packet.geometry.planes (fun G => G.check w150D6Packet0240Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_planes01, w150D6Packet0240_planes02, w150D6Packet0240_planes03, w150D6Packet0240_planes04, w150D6Packet0240_planes05, w150D6Packet0240_planes06, w150D6Packet0240_planes07, w150D6Packet0240_planes08, w150D6Packet0240_planes09, w150D6Packet0240_planes10, w150D6Packet0240_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs01 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs02 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs03 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs04 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs05 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs06 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs07 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs08 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs09 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs10 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs11 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs12 : sliceAll (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_pairs_all : sliceLedger (List.range w150D6Packet0240Packet.geometry.faces.length) w150D6Packet0240Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_pairs01, w150D6Packet0240_pairs02, w150D6Packet0240_pairs03, w150D6Packet0240_pairs04, w150D6Packet0240_pairs05, w150D6Packet0240_pairs06, w150D6Packet0240_pairs07, w150D6Packet0240_pairs08, w150D6Packet0240_pairs09, w150D6Packet0240_pairs10, w150D6Packet0240_pairs11, w150D6Packet0240_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes01 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes02 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes03 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes04 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes05 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes06 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes07 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes08 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes09 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes10 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes11 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes12 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes13 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes14 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes15 : sliceAll (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volumes_all : sliceLedger (List.finRange w150D6Packet0240Packet.masses.length) (w150D6Packet0240Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0240_volumes01, w150D6Packet0240_volumes02, w150D6Packet0240_volumes03, w150D6Packet0240_volumes04, w150D6Packet0240_volumes05, w150D6Packet0240_volumes06, w150D6Packet0240_volumes07, w150D6Packet0240_volumes08, w150D6Packet0240_volumes09, w150D6Packet0240_volumes10, w150D6Packet0240_volumes11, w150D6Packet0240_volumes12, w150D6Packet0240_volumes13, w150D6Packet0240_volumes14, w150D6Packet0240_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0240 : List (ChamberPacket 5) := [w150D6Packet0240Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_checked : w150D6Packet0240.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0240_misc w150D6Packet0240_vertices_all_standard w150D6Packet0240_planes_all w150D6Packet0240_pairs_all w150D6Packet0240_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0240_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0240) 32651735040000000000000 995354438400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0241Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8994, 9498, 9606, 10698, 11988, 14016], 18⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 13, 14, 2, 4, 5], ![0, 13, 14, 2, 7, 4], ![0, 13, 14, 15, 2, 5], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 2, 7, 4], ![0, 16, 1, 9, 4, 5], ![0, 16, 1, 9, 10, 5], ![0, 16, 1, 12, 7, 4], ![0, 16, 1, 12, 9, 4], ![0, 16, 17, 1, 2, 5], ![0, 16, 17, 1, 10, 5], ![0, 16, 17, 15, 2, 5], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 7, 4], ![0, 16, 14, 15, 2, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30192, 0⟩⟩, [0, 18], [1, 2, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 6, 7, 10, 18, 19, 22, 24], [3, 4, 5, 8, 9, 11, 20, 21, 23, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 1, 2, 18, 19], [6, 7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13, 14, 15, 16, 17, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨0, 7⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨16884, 0⟩⟩, [1, 6, 13], [2, 7, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 14⟩], ⟨0, 2364⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [3, 4, 5, 20, 21], [6, 7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 36132⟩⟩, [4, 20], [5, 21]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨0, 9⟩], ⟨6984, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 7⟩], ⟨8304, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨21, 0⟩, ⟨3, 0⟩, ⟨12, 0⟩, ⟨0, 5⟩], ⟨22548, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [12, 15, 27], [13, 14, 16, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [5, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 1, 1, 2, 2, 16, 16, 16, 3, 3, 3], [1, 1, 2, 2, 16, 16, 16, 3, 3, 3], [8, 7, 7, 16, 16, 16, 3, 3, 3], [7, 7, 16, 16, 16, 3, 3, 3], [1, 16, 16, 16, 3, 3, 3], [16, 16, 16, 3, 3, 3], [1, 3, 17, 17, 17], [3, 17, 17, 17], [17, 17, 17], [12, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240200595442038431765249901645484328077781630976⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_misc : w150D6Packet0241Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices01 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices02 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices03 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices04 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices05 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices_all : sliceLedger w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_vertices01, w150D6Packet0241_vertices02, w150D6Packet0241_vertices03, w150D6Packet0241_vertices04, w150D6Packet0241_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_vertices_all_standard : sliceLedger w150D6Packet0241Packet.geometry.vertices (w150D6Packet0241Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0241_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes01 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes02 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes03 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes04 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes05 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes06 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_planes_all : sliceLedger w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_planes01, w150D6Packet0241_planes02, w150D6Packet0241_planes03, w150D6Packet0241_planes04, w150D6Packet0241_planes05, w150D6Packet0241_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs01 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs02 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs03 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs04 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs05 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs06 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs07 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs08 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_pairs_all : sliceLedger (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_pairs01, w150D6Packet0241_pairs02, w150D6Packet0241_pairs03, w150D6Packet0241_pairs04, w150D6Packet0241_pairs05, w150D6Packet0241_pairs06, w150D6Packet0241_pairs07, w150D6Packet0241_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes01 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes02 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes03 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes04 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes05 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes06 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes07 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes08 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes09 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes10 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volumes_all : sliceLedger (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_volumes01, w150D6Packet0241_volumes02, w150D6Packet0241_volumes03, w150D6Packet0241_volumes04, w150D6Packet0241_volumes05, w150D6Packet0241_volumes06, w150D6Packet0241_volumes07, w150D6Packet0241_volumes08, w150D6Packet0241_volumes09, w150D6Packet0241_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0241 : List (ChamberPacket 5) := [w150D6Packet0241Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_checked : w150D6Packet0241.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0241_misc w150D6Packet0241_vertices_all_standard w150D6Packet0241_planes_all w150D6Packet0241_pairs_all w150D6Packet0241_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0241_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0241) 32651735040000000000000 37464768000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0242 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4840, 5356, 5692, 6152, 6660, 7300], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10104⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 13248⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9900, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573402047972162490161595948635909275319007182848⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0242_fast : w150D6Packet0242.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0242_checked : w150D6Packet0242.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0242_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0242_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0242) 32651735040000000000000 905317689600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0243Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9764, 10544, 11504, 11920, 13320, 14948], 20⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 12, 2], ![0, 9, 13, 2, 3, 4], ![0, 9, 13, 14, 2, 4], ![0, 9, 13, 14, 12, 2], ![0, 9, 13, 11, 12, 2], ![0, 15, 10, 11, 12, 2], ![0, 15, 16, 11, 12, 2], ![0, 15, 16, 17, 1, 2], ![0, 15, 16, 17, 12, 2], ![0, 18, 1, 2, 3, 4], ![0, 18, 1, 6, 3, 4], ![0, 18, 1, 6, 7, 4], ![0, 18, 19, 1, 2, 4], ![0, 18, 19, 1, 7, 4], ![0, 18, 19, 14, 2, 4], ![0, 18, 19, 14, 12, 2], ![0, 18, 19, 17, 1, 2], ![0, 18, 19, 17, 12, 2], ![0, 18, 13, 2, 3, 4], ![0, 18, 13, 14, 2, 4], ![0, 18, 13, 14, 12, 2], ![0, 18, 13, 11, 12, 2], ![0, 18, 16, 11, 12, 2], ![0, 18, 16, 17, 1, 2], ![0, 18, 16, 17, 12, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 14, 17], [1, 2, 3, 15, 16, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 12, 14, 15, 16, 17, 18, 21, 28], [4, 5, 6, 7, 8, 9, 13, 19, 20, 22, 23, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 14, 15, 16], [10, 11, 12, 13, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨4104, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [4, 6, 23], [5, 9, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [4, 5, 6, 7, 8, 9, 23, 24, 25, 26], [10, 11, 12, 13, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [4, 5, 6, 7, 8, 9], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨51624, 0⟩⟩, [5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [6, 23], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [7, 19, 24], [8, 20, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [7, 8, 24, 25], [9, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [11, 27], [12, 13, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4416⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨15024, 0⟩⟩, [17, 18, 19, 20, 21, 22], [23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [17, 18, 19, 20, 21, 22], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [19, 20], [21, 22]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 10, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 6, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [0, 0, 17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [18, 17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [0, 1, 1, 19, 19, 20, 20, 20, 20, 21, 21, 21], [1, 1, 19, 19, 20, 20, 20, 20, 21, 21, 21], [12, 22, 22, 20, 20, 20, 20, 21, 21, 21], [22, 22, 20, 20, 20, 20, 21, 21, 21], [1, 20, 20, 20, 20, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21], [11, 11, 6, 8, 8, 8], [12, 13, 8, 8, 8], [13, 8, 8, 8], [8, 8, 8], [16, 16], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573446649462559548872577819615995769048612732928⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_misc : w150D6Packet0243Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices01 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices02 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices03 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices04 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices05 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices_all : sliceLedger w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_vertices01, w150D6Packet0243_vertices02, w150D6Packet0243_vertices03, w150D6Packet0243_vertices04, w150D6Packet0243_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_vertices_all_standard : sliceLedger w150D6Packet0243Packet.geometry.vertices (w150D6Packet0243Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0243_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes01 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes02 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes03 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes04 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes05 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes06 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes07 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes08 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 21 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_planes_all : sliceLedger w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_planes01, w150D6Packet0243_planes02, w150D6Packet0243_planes03, w150D6Packet0243_planes04, w150D6Packet0243_planes05, w150D6Packet0243_planes06, w150D6Packet0243_planes07, w150D6Packet0243_planes08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs01 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs02 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs03 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs04 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs05 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs06 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs07 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs08 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_pairs_all : sliceLedger (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_pairs01, w150D6Packet0243_pairs02, w150D6Packet0243_pairs03, w150D6Packet0243_pairs04, w150D6Packet0243_pairs05, w150D6Packet0243_pairs06, w150D6Packet0243_pairs07, w150D6Packet0243_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes01 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes02 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes03 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes04 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes05 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes06 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes07 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes08 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes09 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes10 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volumes_all : sliceLedger (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_volumes01, w150D6Packet0243_volumes02, w150D6Packet0243_volumes03, w150D6Packet0243_volumes04, w150D6Packet0243_volumes05, w150D6Packet0243_volumes06, w150D6Packet0243_volumes07, w150D6Packet0243_volumes08, w150D6Packet0243_volumes09, w150D6Packet0243_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0243 : List (ChamberPacket 5) := [w150D6Packet0243Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_checked : w150D6Packet0243.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0243_misc w150D6Packet0243_vertices_all_standard w150D6Packet0243_planes_all w150D6Packet0243_pairs_all w150D6Packet0243_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0243_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0243) 32651735040000000000000 887089190400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0244Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11124, 11964, 12108, 12696, 14652, 16656], 22⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 3, 6], ![0, 1, 10, 11, 12, 6], ![0, 1, 13, 2, 3, 6], ![0, 1, 13, 2, 9, 6], ![0, 1, 13, 11, 3, 6], ![0, 1, 13, 11, 12, 6], ![0, 1, 13, 14, 9, 6], ![0, 1, 13, 14, 12, 6], ![0, 15, 1, 9, 6, 5], ![0, 15, 1, 9, 8, 5], ![0, 15, 1, 10, 6, 5], ![0, 15, 1, 10, 12, 6], ![0, 15, 1, 14, 9, 6], ![0, 15, 1, 14, 12, 6], ![0, 15, 16, 10, 6, 5], ![0, 15, 16, 10, 12, 6], ![0, 15, 16, 17, 10, 5], ![0, 15, 18, 1, 8, 5], ![0, 15, 18, 1, 10, 5], ![0, 15, 18, 17, 10, 5], ![0, 19, 10, 3, 4, 5], ![0, 19, 10, 3, 6, 5], ![0, 19, 10, 11, 3, 6], ![0, 19, 10, 11, 12, 6], ![0, 19, 20, 10, 4, 5], ![0, 19, 20, 17, 10, 5], ![0, 19, 16, 10, 6, 5], ![0, 19, 16, 10, 12, 6], ![0, 19, 16, 17, 10, 5], ![0, 21, 1, 7, 4, 5], ![0, 21, 1, 7, 8, 5], ![0, 21, 1, 10, 4, 5], ![0, 21, 20, 10, 4, 5], ![0, 21, 20, 17, 10, 5], ![0, 21, 18, 1, 8, 5], ![0, 21, 18, 1, 10, 5], ![0, 21, 18, 17, 10, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 30⟩], ⟨0, 43236⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 46788⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [0, 1, 2, 3, 4, 5, 10, 11, 14, 16, 17, 20, 25, 37, 38, 42], [6, 7, 8, 9, 12, 13, 15, 18, 19, 21, 26, 39, 43]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 2, 3, 4, 5, 16, 17], [10, 11, 12, 13, 14, 15, 20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 37, 38, 39, 42, 43], [22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 40, 41, 44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2, 37], [3, 38]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 36132⟩⟩, [4, 16], [5, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨1176, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30192, 0⟩⟩, [6, 7, 18], [8, 9, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [6, 7, 8, 9, 18, 19], [10, 11, 12, 13, 14, 15, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3348⟩⟩, [8, 12, 30], [9, 13, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 13908⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17916⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 13248⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [16, 17, 18, 19, 20, 21], [25, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27402⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [22, 28, 29, 34], [23, 30, 31, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 23, 34, 35], [24, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 13956⟩⟩, [22, 23, 24], [25, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [28, 29, 30, 31], [32, 33]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [28, 29, 30, 31], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [28, 29, 30, 31, 32, 33, 34, 35, 36], [37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [32, 37, 38, 39, 40], [33, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 102⟩⟩, [40, 41], [42, 43, 44]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [9, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 13, 13, 13, 13, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [15, 3, 3, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 16, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [14, 17, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [17, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [10, 3, 3, 4, 4, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 3, 4, 4, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [12, 13, 13, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [13, 13, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [6, 6, 6, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [21, 22, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [22, 23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [23, 23, 23, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [3, 6, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [6, 19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [19, 19, 19, 19, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20], [24, 21, 21, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [21, 21, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [14, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27], [28, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27], [21, 22, 27, 27, 27, 27, 27, 27, 27, 27], [22, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27], [8, 3, 6, 6, 28, 28, 28], [3, 6, 6, 28, 28, 28], [6, 6, 28, 28, 28], [28, 30, 30, 30], [30, 30, 30], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0357 w150MassD6Chunk0357_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0358 w150MassD6Chunk0358_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0359 w150MassD6Chunk0359_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573446823687130763355963796010341207801895845888⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_misc : w150D6Packet0244Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices01 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices02 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices03 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices04 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices05 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices06 : sliceAll w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices_all : sliceLedger w150D6Packet0244Packet.geometry.vertices (fastVertexTest w150D6Packet0244Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_vertices01, w150D6Packet0244_vertices02, w150D6Packet0244_vertices03, w150D6Packet0244_vertices04, w150D6Packet0244_vertices05, w150D6Packet0244_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_vertices_all_standard : sliceLedger w150D6Packet0244Packet.geometry.vertices (w150D6Packet0244Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0244_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes01 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes02 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes03 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes04 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes05 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes06 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes07 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes08 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes09 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes10 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes11 : sliceAll w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_planes_all : sliceLedger w150D6Packet0244Packet.geometry.planes (fun G => G.check w150D6Packet0244Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_planes01, w150D6Packet0244_planes02, w150D6Packet0244_planes03, w150D6Packet0244_planes04, w150D6Packet0244_planes05, w150D6Packet0244_planes06, w150D6Packet0244_planes07, w150D6Packet0244_planes08, w150D6Packet0244_planes09, w150D6Packet0244_planes10, w150D6Packet0244_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs01 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs02 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs03 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs04 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs05 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs06 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs07 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs08 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs09 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs10 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs11 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs12 : sliceAll (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 44 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_pairs_all : sliceLedger (List.range w150D6Packet0244Packet.geometry.faces.length) w150D6Packet0244Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_pairs01, w150D6Packet0244_pairs02, w150D6Packet0244_pairs03, w150D6Packet0244_pairs04, w150D6Packet0244_pairs05, w150D6Packet0244_pairs06, w150D6Packet0244_pairs07, w150D6Packet0244_pairs08, w150D6Packet0244_pairs09, w150D6Packet0244_pairs10, w150D6Packet0244_pairs11, w150D6Packet0244_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes01 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes02 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes03 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes04 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes05 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes06 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes07 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes08 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes09 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes10 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes11 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes12 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes13 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes14 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes15 : sliceAll (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volumes_all : sliceLedger (List.finRange w150D6Packet0244Packet.masses.length) (w150D6Packet0244Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0244_volumes01, w150D6Packet0244_volumes02, w150D6Packet0244_volumes03, w150D6Packet0244_volumes04, w150D6Packet0244_volumes05, w150D6Packet0244_volumes06, w150D6Packet0244_volumes07, w150D6Packet0244_volumes08, w150D6Packet0244_volumes09, w150D6Packet0244_volumes10, w150D6Packet0244_volumes11, w150D6Packet0244_volumes12, w150D6Packet0244_volumes13, w150D6Packet0244_volumes14, w150D6Packet0244_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0244 : List (ChamberPacket 5) := [w150D6Packet0244Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_checked : w150D6Packet0244.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0244_misc w150D6Packet0244_vertices_all_standard w150D6Packet0244_planes_all w150D6Packet0244_pairs_all w150D6Packet0244_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0244_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0244) 32651735040000000000000 149028595200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0245 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6408, 7840, 8528, 8872, 9264, 9488], 14⟩, [⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 2, 7, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 1, 8, 3, 6], ![0, 10, 11, 1, 4, 5]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 113796⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 113796⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 2, 5], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0360 w150MassD6Chunk0360_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985904740722618540916549481732418241776756300289173583036416000⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0245_fast : w150D6Packet0245.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0245_checked : w150D6Packet0245.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0245_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0245_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0245) 32651735040000000000000 11367628800 = true := by decide +kernel

end Goldbach.DS7.Finite
