import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data032
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data033

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data069 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0283Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11745, 12699, 13392, 13608, 15984, 18972], 24⟩, [⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 4], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 9, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 16, 5], ![0, 13, 17, 6, 4, 5], ![0, 13, 17, 6, 7, 5], ![0, 13, 17, 15, 4, 5], ![0, 13, 17, 15, 16, 5], ![0, 13, 17, 18, 7, 5], ![0, 13, 17, 18, 16, 5], ![0, 19, 11, 6, 4, 5], ![0, 19, 11, 6, 7, 5], ![0, 19, 11, 9, 4, 5], ![0, 19, 11, 9, 10, 4], ![0, 19, 11, 12, 7, 5], ![0, 19, 11, 12, 9, 5], ![0, 19, 20, 9, 4, 5], ![0, 19, 20, 9, 10, 4], ![0, 19, 20, 15, 4, 5], ![0, 19, 20, 15, 16, 5], ![0, 19, 20, 21, 10, 4], ![0, 19, 20, 21, 15, 4], ![0, 19, 17, 6, 4, 5], ![0, 19, 17, 6, 7, 5], ![0, 19, 17, 15, 4, 5], ![0, 19, 17, 15, 16, 5], ![0, 19, 17, 18, 7, 5], ![0, 19, 17, 18, 16, 5], ![0, 19, 22, 12, 7, 5], ![0, 19, 22, 12, 9, 5], ![0, 19, 22, 20, 9, 5], ![0, 19, 22, 20, 16, 5], ![0, 19, 22, 18, 7, 5], ![0, 19, 22, 18, 16, 5], ![0, 23, 8, 3, 4, 5], ![0, 23, 8, 9, 4, 5], ![0, 23, 8, 9, 10, 4], ![0, 23, 14, 3, 4, 5], ![0, 23, 14, 15, 4, 5], ![0, 23, 14, 15, 16, 5], ![0, 23, 20, 9, 4, 5], ![0, 23, 20, 9, 10, 4], ![0, 23, 20, 15, 4, 5], ![0, 23, 20, 15, 16, 5], ![0, 23, 20, 21, 10, 4], ![0, 23, 20, 21, 15, 4]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 45⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 85584⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [3, 4, 5, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0, 1, 2, 3, 48], [4, 5, 6, 7, 8, 9, 10, 11, 49, 50]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 27, 28, 29, 30, 31, 34, 42, 43, 44, 48, 49, 50, 54, 55, 58], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 32, 33, 35, 36, 37, 38, 39, 40, 41, 45, 46, 47, 51, 52, 53, 56, 57, 59]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 48, 49, 50, 51], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [1, 6, 13, 18, 24, 36], [2, 7, 14, 19, 25, 37]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 64272⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [4, 49, 54], [5, 50, 55]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [6, 7, 24, 25], [8, 9, 26, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [6, 7, 24, 25], [10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 30048⟩⟩, [8, 26], [9, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [8, 9, 26, 27], [10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [10, 28, 42], [11, 29, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 15576⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 51, 52, 53], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 35004⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [16, 18, 19, 20, 24, 25, 26, 27, 28, 29, 36, 37, 38, 52], [17, 21, 22, 23, 39, 40, 41, 42, 43, 44, 45, 46, 47, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [18, 19, 36, 37], [20, 21, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨12834, 0⟩⟩, [20, 21, 38, 39], [22, 23, 40, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 40, 46], [23, 41, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨20436, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 8⟩, ⟨0, 34⟩, ⟨0, 51⟩], ⟨0, 66024⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 25⟩, ⟨0, 51⟩, ⟨0, 34⟩], ⟨0, 73776⟩⟩, [30, 31], [34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14568, 0⟩⟩, [30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27402, 0⟩⟩, [30, 31, 32, 33, 34, 35], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨19650, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 68⟩], ⟨0, 58272⟩⟩, [32, 33], [34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 102⟩⟩, [36, 37, 38, 39, 40, 41], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [42, 43], [44, 45]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [44, 45], [46, 47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6744⟩⟩, [54, 55], [58, 59]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2358, 0⟩⟩, [56], [57]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 5832⟩⟩, [56, 57], [58, 59]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 9, 9, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 14, 14, 14, 4, 4, 4, 4, 4, 4, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 14, 14, 14, 4, 4, 4, 4, 4, 4, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 14, 14, 4, 4, 4, 4, 4, 4, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 4, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [17, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 18, 18, 17, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [18, 18, 17, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [17, 19, 19, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [19, 19, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [20, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 9, 9, 10, 10, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [9, 9, 10, 10, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [11, 12, 12, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [12, 12, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [13, 21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [21, 21, 21, 21, 21, 21, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [23, 3, 3, 24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 3, 24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [27, 28, 28, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [28, 28, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [6, 18, 18, 17, 17, 29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 18, 17, 17, 29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [17, 19, 19, 29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [19, 19, 29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [29, 29, 29, 29, 29, 29, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [13, 30, 30, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [30, 30, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [3, 31, 31, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [31, 31, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4, 4], [4, 4, 15, 15, 15, 15, 15, 15], [17, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [8, 3, 3, 32, 32], [3, 3, 32, 32], [33, 34, 34], [34, 34], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0467 w150MassD6Chunk0467_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨14, by decide⟩],
    161390602950985728260060282036149901347744549230967744877622790237389068822473265123650232490776458609560161439090475008⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0284 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4644, 5076, 5244, 6348, 6660, 8028], 10⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 13704⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0468 w150MassD6Chunk0468_checked ⟨19, by decide⟩],
    161390602950985728260060282036149901347744549230967751614318447910406605404872322798474926695729245139004189505390379008⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0284_fast : w150D6Packet0284.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0284_checked : w150D6Packet0284.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0284_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0284_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0284) 32651735040000000000000 339494133600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0285Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9342, 10140, 10764, 12324, 13320, 16110], 20⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 1, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 13, 12, 8], ![0, 9, 14, 13, 12, 8], ![0, 15, 1, 2, 3, 6], ![0, 15, 1, 2, 7, 6], ![0, 15, 1, 8, 7, 6], ![0, 15, 16, 1, 2, 3], ![0, 15, 16, 10, 11, 1], ![0, 15, 16, 17, 1, 3], ![0, 15, 16, 17, 11, 1], ![0, 15, 10, 11, 1, 8], ![0, 15, 10, 11, 12, 8], ![0, 15, 10, 13, 12, 8], ![0, 15, 17, 1, 3, 6], ![0, 15, 17, 1, 8, 6], ![0, 15, 17, 11, 1, 8], ![0, 15, 17, 11, 12, 8], ![0, 15, 17, 18, 8, 6], ![0, 15, 17, 18, 12, 8], ![0, 19, 8, 7, 6, 5], ![0, 19, 14, 13, 12, 8], ![0, 19, 15, 8, 7, 6], ![0, 19, 15, 13, 12, 8], ![0, 19, 15, 18, 8, 6], ![0, 19, 15, 18, 12, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨9, 0⟩], ⟨0, 18000⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨9, 0⟩], ⟨0, 21648⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10392⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4], [5, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4716, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨5592, 0⟩⟩, [4, 5, 6, 7], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨255, 0⟩, ⟨60, 0⟩, ⟨315, 0⟩, ⟨570, 0⟩], ⟨704292, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 8⟩, ⟨247, 0⟩], ⟨157368, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32628⟩⟩, [8, 9, 10], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32172⟩⟩, [8, 9, 10], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 16236⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [11], [13, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨285, 0⟩], ⟨229644, 0⟩⟩, [11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16848, 0⟩⟩, [11, 12, 13, 14], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨23076, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 255⟩, ⟨30, 0⟩, ⟨0, 259⟩, ⟨285, 0⟩], ⟨0, 73908⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 255⟩, ⟨0, 255⟩, ⟨30, 0⟩, ⟨0, 259⟩, ⟨285, 0⟩], ⟨0, 197940⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨39924, 0⟩⟩, [15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 195⟩, ⟨26, 0⟩, ⟨0, 263⟩, ⟨247, 0⟩], ⟨0, 103500⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 35820⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨0, 2124⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨60, 0⟩, ⟨26, 0⟩, ⟨94, 0⟩, ⟨247, 0⟩], ⟨294912, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [22, 28], [23, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [24], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 65148⟩⟩, [25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [26], [28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨24900, 0⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [11, 12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [12, 12, 12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [20, 20, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [21, 18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [18, 18, 18, 19, 19, 19, 19, 19, 19, 15, 15, 15, 15, 15, 15], [22, 23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [23, 24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [24, 24, 24, 24, 24, 24, 15, 15, 15, 15, 15, 15], [25, 26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [26, 26, 27, 27, 15, 15, 15, 15, 15, 15], [27, 28, 28, 15, 15, 15, 15, 15, 15], [28, 28, 15, 15, 15, 15, 15, 15], [29, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [30, 31, 31, 31, 31], [32, 32, 32, 32], [33, 34, 34], [35, 35], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0469 w150MassD6Chunk0469_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0470 w150MassD6Chunk0470_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0471 w150MassD6Chunk0471_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751614318447910406605404916924288871985406711116119090683234995929088⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_misc : w150D6Packet0285Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices01 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices02 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices03 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices04 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices05 : sliceAll w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices_all : sliceLedger w150D6Packet0285Packet.geometry.vertices (fastVertexTest w150D6Packet0285Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_vertices01, w150D6Packet0285_vertices02, w150D6Packet0285_vertices03, w150D6Packet0285_vertices04, w150D6Packet0285_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_vertices_all_standard : sliceLedger w150D6Packet0285Packet.geometry.vertices (w150D6Packet0285Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0285_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes01 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes02 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes03 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes04 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes05 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes06 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes07 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes08 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes09 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes10 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes11 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes12 : sliceAll w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_planes_all : sliceLedger w150D6Packet0285Packet.geometry.planes (fun G => G.check w150D6Packet0285Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_planes01, w150D6Packet0285_planes02, w150D6Packet0285_planes03, w150D6Packet0285_planes04, w150D6Packet0285_planes05, w150D6Packet0285_planes06, w150D6Packet0285_planes07, w150D6Packet0285_planes08, w150D6Packet0285_planes09, w150D6Packet0285_planes10, w150D6Packet0285_planes11, w150D6Packet0285_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs01 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs02 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs03 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs04 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs05 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs06 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs07 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs08 : sliceAll (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_pairs_all : sliceLedger (List.range w150D6Packet0285Packet.geometry.faces.length) w150D6Packet0285Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_pairs01, w150D6Packet0285_pairs02, w150D6Packet0285_pairs03, w150D6Packet0285_pairs04, w150D6Packet0285_pairs05, w150D6Packet0285_pairs06, w150D6Packet0285_pairs07, w150D6Packet0285_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes01 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes02 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes03 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes04 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes05 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes06 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes07 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes08 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes09 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes10 : sliceAll (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volumes_all : sliceLedger (List.finRange w150D6Packet0285Packet.masses.length) (w150D6Packet0285Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0285_volumes01, w150D6Packet0285_volumes02, w150D6Packet0285_volumes03, w150D6Packet0285_volumes04, w150D6Packet0285_volumes05, w150D6Packet0285_volumes06, w150D6Packet0285_volumes07, w150D6Packet0285_volumes08, w150D6Packet0285_volumes09, w150D6Packet0285_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0285 : List (ChamberPacket 5) := [w150D6Packet0285Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_checked : w150D6Packet0285.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0285_misc w150D6Packet0285_vertices_all_standard w150D6Packet0285_planes_all w150D6Packet0285_pairs_all w150D6Packet0285_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0285_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0285) 32651735040000000000000 780559545600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0286Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11820, 12732, 12888, 15282, 16632, 20646], 25⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 3, 9, 4, 5], ![0, 1, 3, 9, 10, 5], ![0, 1, 3, 11, 9, 10], ![0, 1, 3, 11, 12, 10], ![0, 1, 3, 12, 10, 5], ![0, 1, 3, 12, 6, 5], ![0, 1, 13, 7, 3, 6], ![0, 1, 13, 7, 8, 6], ![0, 1, 13, 3, 11, 12], ![0, 1, 13, 3, 12, 6], ![0, 1, 13, 14, 8, 6], ![0, 1, 13, 14, 12, 6], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 9, 4, 5], ![0, 15, 1, 9, 10, 5], ![0, 15, 16, 2, 4, 5], ![0, 15, 16, 17, 2, 5], ![0, 15, 18, 1, 2, 5], ![0, 15, 18, 1, 10, 5], ![0, 15, 18, 17, 2, 5], ![0, 19, 16, 2, 4, 5], ![0, 19, 16, 17, 2, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 3, 6, 5], ![0, 19, 2, 7, 3, 6], ![0, 19, 2, 7, 8, 6], ![0, 19, 20, 17, 2, 5], ![0, 19, 20, 2, 6, 5], ![0, 19, 20, 2, 8, 6], ![0, 21, 18, 1, 2, 5], ![0, 21, 18, 1, 10, 5], ![0, 21, 18, 17, 2, 5], ![0, 21, 1, 2, 6, 5], ![0, 21, 1, 2, 8, 6], ![0, 21, 1, 12, 10, 5], ![0, 21, 1, 12, 6, 5], ![0, 21, 1, 14, 8, 6], ![0, 21, 1, 14, 12, 6], ![0, 21, 20, 17, 2, 5], ![0, 21, 20, 2, 6, 5], ![0, 21, 20, 2, 8, 6], ![0, 19, 3, 9, 4, 5], ![0, 19, 3, 9, 10, 5], ![0, 19, 3, 11, 9, 10], ![0, 19, 3, 11, 12, 10], ![0, 19, 3, 12, 10, 5], ![0, 19, 3, 12, 6, 5], ![0, 19, 15, 9, 4, 5], ![0, 19, 15, 9, 10, 5], ![0, 19, 15, 16, 4, 5], ![0, 19, 15, 16, 17, 5], ![0, 19, 15, 18, 10, 5], ![0, 19, 15, 18, 17, 5], ![0, 19, 22, 15, 9, 10], ![0, 19, 22, 15, 18, 10], ![0, 19, 22, 11, 9, 10], ![0, 19, 22, 11, 12, 10], ![0, 19, 22, 21, 18, 10], ![0, 19, 22, 21, 12, 10], ![0, 19, 22, 21, 15, 18], ![0, 19, 22, 21, 23, 24], ![0, 19, 22, 21, 24, 15], ![0, 19, 21, 18, 10, 5], ![0, 19, 21, 18, 17, 5], ![0, 19, 21, 12, 10, 5], ![0, 19, 21, 12, 6, 5], ![0, 19, 21, 20, 17, 5], ![0, 19, 21, 20, 6, 5]], [
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 19⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨74772, 0⟩⟩, [0, 4, 5], [1, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨45, 0⟩, ⟨0, 19⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨56988, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 3, 10, 11, 14, 16, 21, 33, 36, 37, 40], [4, 5, 6, 7, 8, 9, 12, 13, 15, 17, 18, 22, 34, 38, 39, 41]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨32, 0⟩, ⟨0, 13⟩], ⟨27288, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 29⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 52884⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1584⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 25758⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1824, 0⟩⟩, [2, 10, 28], [3, 11, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 3⟩, ⟨29, 0⟩, ⟨32, 0⟩, ⟨0, 16⟩], ⟨43092, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨29, 0⟩, ⟨32, 0⟩, ⟨0, 16⟩], ⟨21204, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨64, 0⟩, ⟨13, 0⟩], ⟨80316, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨64, 0⟩, ⟨13, 0⟩], ⟨92628, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 32⟩, ⟨0, 32⟩, ⟨19, 0⟩], ⟨0, 17856⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨360, 0⟩, ⟨819, 0⟩, ⟨0, 611⟩, ⟨256, 0⟩, ⟨715, 0⟩], ⟨901116, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 8076⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨14868, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 7572⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 32⟩, ⟨32, 0⟩], ⟨0, 16164⟩⟩, [16, 17, 18, 21, 22], [19, 20, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [16, 17, 18, 19, 24, 51, 52, 53], [20, 21, 22, 23, 25, 54, 55, 56]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨9180, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨60180, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23], [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 204⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨0, 32⟩], ⟨23460, 0⟩⟩, [19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨32, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨45288, 0⟩⟩, [24, 25], [26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨53040, 0⟩⟩, [24, 25], [30, 31, 32]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩], ⟨0, 7140⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32], [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨59880, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨48024, 0⟩⟩, [26, 27, 31], [28, 29, 32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 15⟩], ⟨0, 44376⟩⟩, [26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨26, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨48024, 0⟩⟩, [30], [31, 32]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 20⟩, ⟨18, 0⟩], ⟨0, 11478⟩⟩, [33, 34, 36, 37, 38, 39, 40, 41], [35, 42, 43, 44]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨89, 0⟩, ⟨184, 0⟩, ⟨336, 0⟩, ⟨336, 0⟩], ⟨610230, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40, 41]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨118, 0⟩, ⟨213, 0⟩], ⟨276420, 0⟩⟩, [33, 34, 35], [42, 43, 44]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩, ⟨0, 20⟩, ⟨0, 1⟩], ⟨0, 24018⟩⟩, [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44], [45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨583, 0⟩, ⟨0, 310⟩, ⟨336, 0⟩, ⟨336, 0⟩], ⟨610230, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨13, 0⟩, ⟨260, 0⟩, ⟨336, 0⟩, ⟨0, 234⟩], ⟨234030, 0⟩⟩, [36, 37], [40, 41]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨260, 0⟩, ⟨13, 0⟩, ⟨336, 0⟩, ⟨507, 0⟩], ⟨723090, 0⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨260, 0⟩, ⟨13, 0⟩, ⟨336, 0⟩, ⟨13, 0⟩], ⟨397050, 0⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨262, 0⟩, ⟨338, 0⟩, ⟨15, 0⟩], ⟨402678, 0⟩⟩, [42], [43, 44]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨300, 0⟩, ⟨15, 0⟩, ⟨338, 0⟩, ⟨15, 0⟩], ⟨402678, 0⟩⟩, [43], [44]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 35400⟩⟩, [45], [46]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 42696⟩⟩, [45, 46], [47, 48]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩, ⟨17, 0⟩], ⟨57528, 0⟩⟩, [45, 46], [49, 50]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 36⟩, ⟨0, 17⟩], ⟨0, 50232⟩⟩, [45, 46, 47, 48, 49, 50], [51, 52, 53, 54, 55, 56]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 2⟩], ⟨0, 5808⟩⟩, [45, 46, 47, 48, 49, 50], [57, 58, 59, 60, 61, 62, 63, 64, 65]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 36⟩, ⟨0, 17⟩], ⟨0, 49776⟩⟩, [45, 46, 47, 48, 49, 50, 59, 60], [61, 62, 66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨8568, 0⟩⟩, [47, 59], [48, 60]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩], ⟨48960, 0⟩⟩, [47, 48], [49, 50]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨442, 0⟩, ⟨0, 0⟩, ⟨450, 0⟩, ⟨221, 0⟩], ⟨674424, 0⟩⟩, [49], [50]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 40752⟩⟩, [51], [52]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨50, 0⟩, ⟨0, 16⟩, ⟨32, 0⟩, ⟨17, 0⟩], ⟨48504, 0⟩⟩, [51, 52, 55], [53, 54, 56]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 48504⟩⟩, [51, 52, 53, 54, 55, 56], [57, 58, 59, 60, 61, 62, 63, 64, 65]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨53, 0⟩, ⟨15, 0⟩, ⟨72, 0⟩, ⟨34, 0⟩], ⟨108216, 0⟩⟩, [51, 52, 53, 54, 55, 56], [66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 83⟩, ⟨15, 0⟩, ⟨0, 64⟩, ⟨0, 34⟩], ⟨0, 89256⟩⟩, [53, 54], [55, 56]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 41208⟩⟩, [57], [58]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨44424, 0⟩⟩, [57, 58], [59, 60]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩, ⟨13, 0⟩], ⟨47640, 0⟩⟩, [57, 58], [61, 62]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 48504⟩⟩, [57, 58], [63, 64, 65]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨40, 0⟩, ⟨2, 0⟩, ⟨40, 0⟩, ⟨21, 0⟩], ⟨60576, 0⟩⟩, [57, 58, 59, 60, 61, 62, 63, 64, 65], [66, 67, 68, 69, 70, 71]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [59, 60], [63, 64, 65]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨189, 0⟩, ⟨189, 0⟩, ⟨436, 0⟩, ⟨189, 0⟩], ⟨630000, 0⟩⟩, [61], [62]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 40⟩, ⟨0, 21⟩], ⟨0, 60576⟩⟩, [61, 62], [63, 64, 65]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 651⟩, ⟨0, 651⟩, ⟨0, 1221⟩, ⟨0, 651⟩], ⟨0, 1856652⟩⟩, [63], [64]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 672⟩, ⟨0, 357⟩], ⟨0, 1020864⟩⟩, [63], [65]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨39372, 0⟩⟩, [64], [65]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨59, 0⟩, ⟨0, 17⟩, ⟨40, 0⟩, ⟨21, 0⟩], ⟨60576, 0⟩⟩, [66, 68, 69], [67, 70, 71]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨509, 0⟩, ⟨205, 0⟩, ⟨756, 0⟩, ⟨357, 0⟩], ⟨1114608, 0⟩⟩, [66, 67], [68, 69]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨402, 0⟩, ⟨60, 0⟩, ⟨478, 0⟩, ⟨231, 0⟩], ⟨708744, 0⟩⟩, [66, 67], [70, 71]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨520, 0⟩, ⟨26, 0⟩, ⟨558, 0⟩, ⟨273, 0⟩], ⟨829896, 0⟩⟩, [68], [69]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [70], [71]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 0, 0, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 0, 0, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 13, 13, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 11, 11, 11, 11, 11, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 2, 2, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 2, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [16, 17, 17, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [17, 17, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [2, 2, 18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [23, 18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 18, 19, 19, 19, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [19, 24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [24, 24, 24, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [2, 18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [18, 20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [20, 20, 20, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22], [19, 25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [25, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [29, 30, 30, 31, 31, 31, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [30, 30, 31, 31, 31, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [8, 31, 31, 31, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [31, 31, 31, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [32, 32, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28], [2, 33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [33, 34, 34, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [34, 34, 34, 34, 34, 34, 35, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [37, 2, 2, 38, 38, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [2, 2, 38, 38, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [39, 40, 40, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [40, 40, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [2, 33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [33, 33, 33, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [41, 41, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [42, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [43, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [49, 50, 50, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [50, 50, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [51, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 48, 48], [52, 53, 53, 19, 19, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [53, 53, 19, 19, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [19, 56, 56, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [56, 56, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [53, 54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [54, 54, 54, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55], [57, 58, 58, 59, 59, 60, 60, 60, 61, 61, 61, 61, 61, 61], [58, 58, 59, 59, 60, 60, 60, 61, 61, 61, 61, 61, 61], [49, 48, 48, 62, 62, 62, 61, 61, 61, 61, 61, 61], [48, 48, 62, 62, 62, 61, 61, 61, 61, 61, 61], [63, 64, 64, 64, 61, 61, 61, 61, 61, 61], [64, 64, 64, 61, 61, 61, 61, 61, 61], [65, 66, 61, 61, 61, 61, 61, 61], [67, 61, 61, 61, 61, 61, 61], [61, 61, 61, 61, 61, 61], [68, 69, 69, 70, 70], [69, 69, 70, 70], [71, 68, 68], [68, 68], [72], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0472 w150MassD6Chunk0472_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0473 w150MassD6Chunk0473_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0474 w150MassD6Chunk0474_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0475 w150MassD6Chunk0475_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0476 w150MassD6Chunk0476_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0477 w150MassD6Chunk0477_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0478 w150MassD6Chunk0478_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0479 w150MassD6Chunk0479_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751614318447910406605404917098513443199890097092513436121988279042048⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0287 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4614, 5472, 5652, 5724, 6660, 7878], 10⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347744549230967744874331781122746656738163152533964316997425010483947562959110144000⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0287_fast : w150D6Packet0287.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0287_checked : w150D6Packet0287.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0287_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0287_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0287) 32651735040000000000000 867801600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0288 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6546, 7704, 7812, 7956, 9324, 11058], 14⟩, [⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 7, 10], [1, 2, 3, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 7, 8, 9, 10, 11], [4, 5, 6, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3372⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 1, 1], [4, 6, 6, 6, 1, 1], [6, 6, 6, 1, 1], [0, 1, 7, 7], [1, 7, 7], [7, 7], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨25, by decide⟩],
    161390602950985728260060282036149901347744549230967744874331781122746656738163326758535531480810986878293001712393256960⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0288_fast : w150D6Packet0288.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0288_checked : w150D6Packet0288.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0288_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0288_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0288) 32651735040000000000000 6074611200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0289 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4578, 5508, 5670, 5706, 6660, 7878], 10⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨30, by decide⟩],
    161390602950985728260060282036149901347744549230967529194758443917628299402042456376918927900269630159367714130228150272⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0289_fast : w150D6Packet0289.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0289_checked : w150D6Packet0289.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0289_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0289_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0289) 32651735040000000000000 433900800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0290 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6438, 7788, 7878, 7914, 9324, 11058], 14⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 564, 564, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 562, 562, 562, 672, 786], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 11, 2, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 1, 7, 8, 5], ![0, 12, 1, 7, 4, 5], ![0, 12, 13, 1, 2, 5], ![0, 12, 13, 1, 8, 5], ![0, 12, 13, 11, 2, 5], ![0, 12, 10, 2, 4, 5], ![0, 12, 10, 11, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [5, 7, 8, 9, 13], [6, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨6948, 0⟩⟩, [10, 11, 12], [13, 14]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 5, 5, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 6, 6, 6, 8, 8], [4, 6, 6, 6, 8, 8], [6, 6, 6, 8, 8], [7, 8, 9, 9], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0480 w150MassD6Chunk0480_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347744549230967529194758443917628299402042630601490142383655606553713152883511263232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0290_fast : w150D6Packet0290.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0290_checked : w150D6Packet0290.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0290_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0290_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0290) 32651735040000000000000 1880236800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0291Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7590, 7884, 8184, 10410, 10656, 12876], 16⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 13, 6, 3, 4], ![0, 10, 13, 6, 7, 4], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 4], ![0, 10, 13, 14, 7, 4], ![0, 10, 13, 14, 12, 4], ![0, 10, 15, 1, 6, 7], ![0, 10, 15, 13, 6, 7], ![0, 10, 15, 13, 14, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 5⟩], ⟨15360, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 14508⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨0, 25⟩, ⟨0, 34⟩], ⟨0, 49020⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 94⟩, ⟨26, 0⟩, ⟨0, 289⟩, ⟨0, 289⟩], ⟨0, 493836⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46380⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 10⟩, ⟨2, 0⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 46380⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 56⟩, ⟨4, 0⟩, ⟨0, 26⟩, ⟨0, 221⟩], ⟨0, 201864⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨0, 1212⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 94⟩, ⟨26, 0⟩, ⟨0, 169⟩, ⟨0, 289⟩], ⟨0, 414636⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 15528⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 13296⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0481 w150MassD6Chunk0481_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055913308956639710536281697438729633878234890240⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_misc : w150D6Packet0291Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices01 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices02 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices03 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices04 : sliceAll w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices_all : sliceLedger w150D6Packet0291Packet.geometry.vertices (fastVertexTest w150D6Packet0291Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_vertices01, w150D6Packet0291_vertices02, w150D6Packet0291_vertices03, w150D6Packet0291_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_vertices_all_standard : sliceLedger w150D6Packet0291Packet.geometry.vertices (w150D6Packet0291Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0291_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes01 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes02 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes03 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes04 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes05 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes06 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes07 : sliceAll w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_planes_all : sliceLedger w150D6Packet0291Packet.geometry.planes (fun G => G.check w150D6Packet0291Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_planes01, w150D6Packet0291_planes02, w150D6Packet0291_planes03, w150D6Packet0291_planes04, w150D6Packet0291_planes05, w150D6Packet0291_planes06, w150D6Packet0291_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs01 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs02 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs03 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs04 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs05 : sliceAll (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_pairs_all : sliceLedger (List.range w150D6Packet0291Packet.geometry.faces.length) w150D6Packet0291Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_pairs01, w150D6Packet0291_pairs02, w150D6Packet0291_pairs03, w150D6Packet0291_pairs04, w150D6Packet0291_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes01 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes02 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes03 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes04 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes05 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes06 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes07 : sliceAll (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volumes_all : sliceLedger (List.finRange w150D6Packet0291Packet.masses.length) (w150D6Packet0291Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0291_volumes01, w150D6Packet0291_volumes02, w150D6Packet0291_volumes03, w150D6Packet0291_volumes04, w150D6Packet0291_volumes05, w150D6Packet0291_volumes06, w150D6Packet0291_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0291 : List (ChamberPacket 5) := [w150D6Packet0291Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_checked : w150D6Packet0291.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0291_misc w150D6Packet0291_vertices_all_standard w150D6Packet0291_planes_all w150D6Packet0291_pairs_all w150D6Packet0291_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0291_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0291) 32651735040000000000000 202918608000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0292 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4850, 4916, 5048, 6534, 6660, 7992], 10⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 5616⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 11220⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨11, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055199685110286730754208879482533561497131417600⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0292_fast : w150D6Packet0292.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0292_checked : w150D6Packet0292.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0292_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0292_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0292) 32651735040000000000000 45525175200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0293Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8568, 8676, 9288, 11628, 11988, 14652], 18⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 6, 8, 5], ![0, 1, 2, 6, 9, 8], ![0, 1, 10, 7, 4, 5], ![0, 1, 10, 7, 8, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 12, 2, 7, 8], ![0, 1, 12, 2, 9, 8], ![0, 1, 12, 10, 7, 8], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 3, 6, 5], ![0, 13, 1, 11, 4, 5], ![0, 13, 3, 4, 14, 15], ![0, 13, 3, 4, 5, 15], ![0, 13, 3, 6, 5, 15], ![0, 2, 3, 4, 14, 15], ![0, 2, 3, 4, 5, 15], ![0, 2, 3, 6, 5, 15], ![0, 2, 7, 4, 14, 15], ![0, 2, 7, 4, 5, 15], ![0, 2, 7, 16, 14, 15], ![0, 2, 7, 16, 17, 15], ![0, 2, 7, 8, 5, 15], ![0, 2, 7, 8, 17, 15], ![0, 2, 6, 8, 5, 15], ![0, 2, 6, 8, 17, 15], ![0, 2, 6, 9, 8, 17]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 255⟩, ⟨0, 52⟩, ⟨0, 341⟩, ⟨0, 494⟩], ⟨0, 682140⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 32172⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 38⟩], ⟨0, 49020⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨37800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩, ⟨38, 0⟩], ⟨54300, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 221⟩, ⟨0, 0⟩, ⟨0, 52⟩, ⟨0, 137⟩, ⟨0, 494⟩], ⟨0, 547500⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 16848⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩], ⟨0, 2124⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 16848⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨22776, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 20136⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [18, 21], [19, 22]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 32520⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 5⟩], ⟨15360, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩], ⟨20640, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 21300⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 4⟩], ⟨0, 26580⟩⟩, [23, 24], [25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 9⟩], ⟨18000, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 13⟩], ⟨0, 3300⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 34⟩], ⟨0, 41100⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [19, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [21, 21, 21, 21, 21, 21, 22, 22, 22], [19, 23, 23, 22, 22, 24, 24, 24], [23, 23, 22, 22, 24, 24, 24], [22, 25, 25, 24, 24, 24], [25, 25, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 28], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0482 w150MassD6Chunk0482_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0483 w150MassD6Chunk0483_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0484 w150MassD6Chunk0484_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055957910447036769247263568418816127607840440320⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_misc : w150D6Packet0293Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices01 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices02 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices03 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices04 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices05 : sliceAll w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices_all : sliceLedger w150D6Packet0293Packet.geometry.vertices (fastVertexTest w150D6Packet0293Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_vertices01, w150D6Packet0293_vertices02, w150D6Packet0293_vertices03, w150D6Packet0293_vertices04, w150D6Packet0293_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_vertices_all_standard : sliceLedger w150D6Packet0293Packet.geometry.vertices (w150D6Packet0293Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0293_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes01 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes02 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes03 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes04 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes05 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes06 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes07 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes08 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes09 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes10 : sliceAll w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_planes_all : sliceLedger w150D6Packet0293Packet.geometry.planes (fun G => G.check w150D6Packet0293Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_planes01, w150D6Packet0293_planes02, w150D6Packet0293_planes03, w150D6Packet0293_planes04, w150D6Packet0293_planes05, w150D6Packet0293_planes06, w150D6Packet0293_planes07, w150D6Packet0293_planes08, w150D6Packet0293_planes09, w150D6Packet0293_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs01 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs02 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs03 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs04 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs05 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs06 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs07 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs08 : sliceAll (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_pairs_all : sliceLedger (List.range w150D6Packet0293Packet.geometry.faces.length) w150D6Packet0293Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_pairs01, w150D6Packet0293_pairs02, w150D6Packet0293_pairs03, w150D6Packet0293_pairs04, w150D6Packet0293_pairs05, w150D6Packet0293_pairs06, w150D6Packet0293_pairs07, w150D6Packet0293_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes01 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes02 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes03 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes04 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes05 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes06 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes07 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes08 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes09 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes10 : sliceAll (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volumes_all : sliceLedger (List.finRange w150D6Packet0293Packet.masses.length) (w150D6Packet0293Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0293_volumes01, w150D6Packet0293_volumes02, w150D6Packet0293_volumes03, w150D6Packet0293_volumes04, w150D6Packet0293_volumes05, w150D6Packet0293_volumes06, w150D6Packet0293_volumes07, w150D6Packet0293_volumes08, w150D6Packet0293_volumes09, w150D6Packet0293_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0293 : List (ChamberPacket 5) := [w150D6Packet0293Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_checked : w150D6Packet0293.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0293_misc w150D6Packet0293_vertices_all_standard w150D6Packet0293_planes_all w150D6Packet0293_pairs_all w150D6Packet0293_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0293_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0293) 32651735040000000000000 188228966400 = true := by decide +kernel

end Goldbach.DS7.Finite
