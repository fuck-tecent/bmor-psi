import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data023

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data051 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0072Packet : ChamberPacket 5 :=
  ⟨⟨⟨![14150, 15068, 15509, 16726, 17762, 21585], 28⟩, [⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 8, 4], ![0, 1, 9, 2, 3, 5], ![0, 1, 9, 2, 7, 3], ![0, 1, 9, 10, 2, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 11, 4, 5], ![0, 1, 9, 11, 10, 5], ![0, 2, 12, 3, 4, 5], ![0, 2, 12, 13, 14, 15], ![0, 2, 12, 14, 4, 5], ![0, 2, 12, 14, 15, 4], ![0, 2, 12, 14, 16, 5], ![0, 2, 17, 6, 3, 4], ![0, 2, 17, 6, 7, 3], ![0, 2, 17, 6, 8, 4], ![0, 2, 17, 12, 3, 4], ![0, 2, 17, 12, 13, 15], ![0, 2, 17, 12, 15, 4], ![0, 2, 17, 18, 7, 3], ![0, 2, 17, 18, 12, 3], ![0, 2, 17, 15, 8, 4], ![0, 19, 9, 2, 3, 5], ![0, 19, 9, 2, 7, 3], ![0, 19, 9, 10, 2, 5], ![0, 19, 2, 12, 3, 5], ![0, 19, 2, 12, 16, 5], ![0, 19, 2, 18, 7, 3], ![0, 19, 2, 18, 12, 3], ![0, 19, 20, 10, 2, 5], ![0, 19, 20, 2, 16, 5], ![0, 19, 9, 3, 4, 5], ![0, 19, 9, 11, 4, 5], ![0, 19, 9, 11, 10, 5], ![0, 19, 12, 3, 4, 5], ![0, 19, 12, 13, 14, 15], ![0, 19, 12, 14, 4, 5], ![0, 19, 12, 14, 15, 4], ![0, 19, 12, 14, 16, 5], ![0, 19, 21, 11, 4, 5], ![0, 19, 21, 11, 10, 5], ![0, 19, 21, 14, 4, 5], ![0, 19, 21, 14, 15, 4], ![0, 19, 21, 14, 16, 5], ![0, 19, 21, 20, 10, 5], ![0, 19, 21, 20, 16, 5], ![0, 19, 21, 22, 14, 15], ![0, 19, 22, 13, 14, 15]], [
      ⟨⟨![⟨29, 0⟩, ⟨38, 0⟩, ⟨54, 0⟩, ⟨46, 0⟩, ⟨29, 0⟩], ⟨110472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4512⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 38⟩, ⟨0, 54⟩, ⟨0, 42⟩, ⟨0, 29⟩], ⟨0, 106008⟩⟩, [0, 1, 2, 3], [7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17], [21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 8220⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2232, 0⟩⟩, [1, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1, 15], [3, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [2, 16], [3, 17]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨29, 0⟩], ⟨90096, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨0, 29⟩, ⟨0, 39⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 90096⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 26⟩, ⟨0, 29⟩], ⟨0, 81168⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 473⟩, ⟨0, 538⟩, ⟨0, 618⟩, ⟨0, 558⟩, ⟨0, 493⟩], ⟨0, 1509312⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [8, 34, 41], [9, 35, 42]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2256, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1626, 0⟩⟩, [10], [12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩], ⟨26172, 0⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21708⟩⟩, [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 27702⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨151, 0⟩, ⟨151, 0⟩, ⟨255, 0⟩, ⟨34, 0⟩], ⟨354870, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 13194⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 4⟩], ⟨0, 36432⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨8, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨44640, 0⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [15, 16, 17, 31, 41, 42, 46], [23, 32, 43, 44, 45, 47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨10602, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 16⟩, ⟨239, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨86490, 0⟩⟩, [18], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨2232, 0⟩⟩, [18, 19, 20], [21, 22]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 32922⟩⟩, [18, 19, 20], [23]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 40⟩, ⟨0, 85⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨0, 63054⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [21, 29], [22, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1674⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨21612, 0⟩⟩, [24, 27, 28], [25, 29, 30]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 21612⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨28308, 0⟩⟩, [24, 25, 26], [27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 18822⟩⟩, [24, 25, 26], [31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32], [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 11568⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 26076⟩⟩, [27, 28, 29, 30], [31, 32]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 36⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 309372⟩⟩, [33], [34, 35]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨185, 0⟩, ⟨84, 0⟩, ⟨237, 0⟩, ⟨68, 0⟩], ⟨336156, 0⟩⟩, [33, 34, 35], [36, 37, 38, 39, 40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 16⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 298212⟩⟩, [33, 34, 35], [41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 12684⟩⟩, [33, 34, 35, 36], [37, 49]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨36, 0⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 269196⟩⟩, [36], [38, 39, 40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 185⟩, ⟨0, 68⟩, ⟨0, 237⟩, ⟨0, 68⟩], ⟨0, 327228⟩⟩, [36, 37, 38, 39, 40], [41, 42, 43, 44, 45, 46, 47, 48]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 221⟩, ⟨0, 68⟩, ⟨0, 289⟩, ⟨0, 84⟩], ⟨0, 386892⟩⟩, [36, 37, 38, 39, 40], [49]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨49, 0⟩, ⟨0, 68⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨60588, 0⟩⟩, [37], [38, 39, 40]⟩,
      ⟨⟨![⟨272, 0⟩, ⟨0, 1665⟩, ⟨324, 0⟩, ⟨0, 1717⟩, ⟨0, 612⟩], ⟨0, 1958508⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨153, 0⟩, ⟨36, 0⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨176652, 0⟩⟩, [38], [40]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨117, 0⟩, ⟨0, 0⟩, ⟨101, 0⟩, ⟨36, 0⟩], ⟨136476, 0⟩⟩, [39], [40]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 1674⟩⟩, [41, 42], [46, 47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨20646, 0⟩⟩, [41, 42], [48]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨33330, 0⟩⟩, [41, 42, 43, 44, 45, 46, 47, 48], [49]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨9486, 0⟩⟩, [43], [44]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [43], [45]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [43, 44, 45], [46, 47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨18414, 0⟩⟩, [43, 44, 45], [48]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨81, 0⟩, ⟨0, 153⟩, ⟨0, 104⟩, ⟨0, 0⟩], ⟨0, 156240⟩⟩, [44], [45]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨16182, 0⟩⟩, [46, 47], [48]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 19, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 21, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [6, 7, 23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [8, 23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 23, 23, 4, 4, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [25, 26, 27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [29, 27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [27, 27, 28, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [30, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [32, 33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [37, 32, 32, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [32, 32, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [30, 38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [38, 38, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [24, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36, 36], [39, 39, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [13, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 41, 41, 41, 42], [42, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 45], [46, 46, 46, 44, 44, 44, 44, 44, 44, 44, 44, 45], [47, 48, 44, 44, 44, 44, 44, 44, 44, 44, 45], [49, 44, 44, 44, 44, 44, 44, 44, 44, 45], [44, 44, 44, 44, 44, 44, 44, 44, 45], [13, 24, 24, 24, 50, 50, 51, 52], [24, 24, 24, 50, 50, 51, 52], [53, 54, 55, 55, 56, 52], [57, 55, 55, 56, 52], [55, 55, 56, 52], [24, 58, 52], [58, 52], [52], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0089 w150MassD6Chunk0089_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0090 w150MassD6Chunk0090_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0091 w150MassD6Chunk0091_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960748884194963142745006120425958812073964077056⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_misc : w150D6Packet0072Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices01 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices02 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices03 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices04 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices05 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices06 : sliceAll w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 20 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices_all : sliceLedger w150D6Packet0072Packet.geometry.vertices (fastVertexTest w150D6Packet0072Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_vertices01, w150D6Packet0072_vertices02, w150D6Packet0072_vertices03, w150D6Packet0072_vertices04, w150D6Packet0072_vertices05, w150D6Packet0072_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_vertices_all_standard : sliceLedger w150D6Packet0072Packet.geometry.vertices (w150D6Packet0072Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0072_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes01 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes02 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes03 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes04 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes05 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes06 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes07 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes08 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes09 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes10 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes11 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes12 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes13 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes14 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes15 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes16 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes17 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 48 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes18 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 51 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes19 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 54 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes20 : sliceAll w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 57 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_planes_all : sliceLedger w150D6Packet0072Packet.geometry.planes (fun G => G.check w150D6Packet0072Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_planes01, w150D6Packet0072_planes02, w150D6Packet0072_planes03, w150D6Packet0072_planes04, w150D6Packet0072_planes05, w150D6Packet0072_planes06, w150D6Packet0072_planes07, w150D6Packet0072_planes08, w150D6Packet0072_planes09, w150D6Packet0072_planes10, w150D6Packet0072_planes11, w150D6Packet0072_planes12, w150D6Packet0072_planes13, w150D6Packet0072_planes14, w150D6Packet0072_planes15, w150D6Packet0072_planes16, w150D6Packet0072_planes17, w150D6Packet0072_planes18, w150D6Packet0072_planes19, w150D6Packet0072_planes20] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs01 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs02 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs03 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs04 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs05 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs06 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs07 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs08 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs09 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs10 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs11 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs12 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs13 : sliceAll (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_pairs_all : sliceLedger (List.range w150D6Packet0072Packet.geometry.faces.length) w150D6Packet0072Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_pairs01, w150D6Packet0072_pairs02, w150D6Packet0072_pairs03, w150D6Packet0072_pairs04, w150D6Packet0072_pairs05, w150D6Packet0072_pairs06, w150D6Packet0072_pairs07, w150D6Packet0072_pairs08, w150D6Packet0072_pairs09, w150D6Packet0072_pairs10, w150D6Packet0072_pairs11, w150D6Packet0072_pairs12, w150D6Packet0072_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes01 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes02 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes03 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes04 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes05 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes06 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes07 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes08 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes09 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes10 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes11 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes12 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes13 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes14 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes15 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes16 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes17 : sliceAll (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volumes_all : sliceLedger (List.finRange w150D6Packet0072Packet.masses.length) (w150D6Packet0072Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0072_volumes01, w150D6Packet0072_volumes02, w150D6Packet0072_volumes03, w150D6Packet0072_volumes04, w150D6Packet0072_volumes05, w150D6Packet0072_volumes06, w150D6Packet0072_volumes07, w150D6Packet0072_volumes08, w150D6Packet0072_volumes09, w150D6Packet0072_volumes10, w150D6Packet0072_volumes11, w150D6Packet0072_volumes12, w150D6Packet0072_volumes13, w150D6Packet0072_volumes14, w150D6Packet0072_volumes15, w150D6Packet0072_volumes16, w150D6Packet0072_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0072 : List (ChamberPacket 5) := [w150D6Packet0072Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_checked : w150D6Packet0072.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0072_misc w150D6Packet0072_vertices_all_standard w150D6Packet0072_planes_all w150D6Packet0072_pairs_all w150D6Packet0072_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0072_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0072) 32651735040000000000000 1767655473480 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0073 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7612, 9198, 9706, 9960, 10276, 10848], 16⟩, [⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 3, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 4, 5, 8], ![0, 9, 10, 1, 2, 5], ![0, 9, 10, 1, 5, 8], ![0, 9, 10, 11, 1, 8]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [0, 4], [1, 2, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨42540, 0⟩⟩, [0, 1, 2, 4, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨84096, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28032, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0092 w150MassD6Chunk0092_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748697808255476928218609989564797630819080715906777855104647168⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0073_fast : w150D6Packet0073.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0073_checked : w150D6Packet0073.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0073_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0073_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0073) 32651735040000000000000 77888512000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0074 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5336, 6234, 6570, 6738, 7148, 7574], 11⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 3], ![0, 1, 6, 7, 2, 8], ![0, 9, 1, 6, 7, 8], ![0, 9, 10, 1, 6, 7]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 39⟩], ⟨0, 120924⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 72936⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 0, 1, 2], [3, 3, 1, 2], [4, 1, 2], [1, 2], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0093 w150MassD6Chunk0093_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458947701580137661143644046151912920608659583918931968⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0074_fast : w150D6Packet0074.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0074_checked : w150D6Packet0074.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0074_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0074_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0074) 32651735040000000000000 1583343417600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0075 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4827, 5502, 5838, 6165, 6501, 7167], 10⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0094 w150MassD6Chunk0094_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624583412322949480453482892726947030762193420288⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0075_fast : w150D6Packet0075.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0075_checked : w150D6Packet0075.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0075_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0075_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0075) 32651735040000000000000 2243711534400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0076 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7293, 8064, 8844, 8979, 9717, 11103], 15⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 2, 5, 6], ![0, 1, 8, 10, 11, 2], ![0, 1, 8, 9, 2, 6], ![0, 1, 8, 9, 10, 2], ![0, 2, 3, 4, 12, 13], ![0, 2, 3, 4, 5, 13], ![0, 2, 3, 5, 6, 13], ![0, 2, 7, 3, 4, 12], ![0, 14, 1, 10, 11, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 38⟩], ⟨0, 61200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩], ⟨56736, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [0, 1, 2], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 21⟩], ⟨0, 32832⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 21⟩], ⟨0, 32832⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 49164⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 51804⟩⟩, [6], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨32004, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 37944⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [10, 11, 12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5], [6, 7, 8, 8, 8, 8, 4, 4, 4, 4, 5], [7, 8, 8, 8, 8, 4, 4, 4, 4, 5], [8, 8, 8, 8, 4, 4, 4, 4, 5], [9, 10, 10, 4, 4, 4, 4, 5], [11, 11, 4, 4, 4, 4, 5], [12, 4, 4, 4, 4, 5], [4, 4, 4, 4, 5], [13, 14, 15, 16], [14, 15, 16], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0095 w150MassD6Chunk0095_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0096 w150MassD6Chunk0096_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624628013813346539164464763707033524491798970368⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0076_fast : w150D6Packet0076.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0076_checked : w150D6Packet0076.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0076_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0076_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0076) 32651735040000000000000 2598009033600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0077Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9139, 10012, 10252, 10387, 11369, 13641], 18⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 4, 7, 9], ![0, 1, 8, 4, 9, 10], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 4, 7], ![0, 1, 8, 11, 9, 10], ![0, 12, 1, 4, 5, 6], ![0, 12, 1, 4, 7, 6], ![0, 12, 1, 4, 7, 9], ![0, 12, 1, 4, 9, 10], ![0, 12, 13, 1, 9, 10], ![0, 12, 13, 14, 1, 10], ![0, 12, 13, 15, 1, 9], ![0, 12, 13, 15, 16, 1], ![0, 12, 15, 1, 7, 6], ![0, 12, 15, 1, 7, 9], ![0, 12, 15, 16, 1, 6], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 4, 5, 6], ![0, 17, 2, 4, 7, 6], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 4, 5, 6], ![0, 17, 12, 4, 7, 6], ![0, 17, 12, 13, 15, 16], ![0, 17, 12, 15, 7, 6], ![0, 17, 12, 15, 16, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 17⟩], ⟨0, 28200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨30, 0⟩, ⟨47, 0⟩], ⟨80136, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 80136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 4464⟩⟩, [1, 5, 20], [2, 6, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨15336, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 9396⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [3, 4], [7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 42⟩], ⟨0, 89100⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [8, 9, 16], [10, 11, 17]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 34⟩, ⟨0, 42⟩], ⟨0, 89100⟩⟩, [8, 9, 10, 11], [16, 17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨18, 0⟩], ⟨0, 49500⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨33330, 0⟩⟩, [12, 13, 14, 15, 25], [16, 17, 18, 26, 27]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨85, 0⟩, ⟨0, 357⟩, ⟨0, 136⟩, ⟨0, 168⟩], ⟨0, 356400⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 4⟩], ⟨0, 4464⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨4, 0⟩], ⟨0, 46476⟩⟩, [19, 20, 21], [22]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 80244⟩⟩, [19, 20, 21], [23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 66660⟩⟩, [22], [23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 987⟩, ⟨0, 883⟩, ⟨0, 272⟩, ⟨0, 168⟩], ⟨0, 1399860⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 136⟩, ⟨0, 695⟩, ⟨0, 799⟩, ⟨0, 240⟩, ⟨0, 136⟩], ⟨0, 1133220⟩⟩, [23, 24], [25]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 867⟩, ⟨0, 1003⟩, ⟨0, 272⟩, ⟨0, 168⟩], ⟨0, 1399860⟩⟩, [23, 24], [26, 27]⟩,
      ⟨⟨![⟨0, 84⟩, ⟨0, 357⟩, ⟨0, 578⟩, ⟨0, 136⟩, ⟨0, 84⟩], ⟨0, 699930⟩⟩, [26], [27]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [18, 18, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [10, 20, 13, 13, 13, 13, 13, 13, 13, 13, 13], [20, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13], [21, 21, 22, 23, 23, 23, 23, 23], [4, 22, 23, 23, 23, 23, 23], [22, 23, 23, 23, 23, 23], [24, 24, 24, 24, 24], [25, 26, 27, 27], [26, 27, 27], [17, 17], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624628188037917753647850740101378963245082083328⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_misc : w150D6Packet0077Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices01 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices02 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices03 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices04 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices05 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices_all : sliceLedger w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_vertices01, w150D6Packet0077_vertices02, w150D6Packet0077_vertices03, w150D6Packet0077_vertices04, w150D6Packet0077_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_vertices_all_standard : sliceLedger w150D6Packet0077Packet.geometry.vertices (w150D6Packet0077Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0077_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes01 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes02 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes03 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes04 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes05 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes06 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes07 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes08 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes09 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes10 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 27 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_planes_all : sliceLedger w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_planes01, w150D6Packet0077_planes02, w150D6Packet0077_planes03, w150D6Packet0077_planes04, w150D6Packet0077_planes05, w150D6Packet0077_planes06, w150D6Packet0077_planes07, w150D6Packet0077_planes08, w150D6Packet0077_planes09, w150D6Packet0077_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs01 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs02 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs03 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs04 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs05 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs06 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs07 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_pairs_all : sliceLedger (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_pairs01, w150D6Packet0077_pairs02, w150D6Packet0077_pairs03, w150D6Packet0077_pairs04, w150D6Packet0077_pairs05, w150D6Packet0077_pairs06, w150D6Packet0077_pairs07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes01 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes02 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes03 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes04 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes05 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes06 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes07 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes08 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes09 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes10 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volumes_all : sliceLedger (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_volumes01, w150D6Packet0077_volumes02, w150D6Packet0077_volumes03, w150D6Packet0077_volumes04, w150D6Packet0077_volumes05, w150D6Packet0077_volumes06, w150D6Packet0077_volumes07, w150D6Packet0077_volumes08, w150D6Packet0077_volumes09, w150D6Packet0077_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0077 : List (ChamberPacket 5) := [w150D6Packet0077Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_checked : w150D6Packet0077.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0077_misc w150D6Packet0077_vertices_all_standard w150D6Packet0077_planes_all w150D6Packet0077_pairs_all w150D6Packet0077_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0077) 32651735040000000000000 1509267556800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0078Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10234, 10914, 11334, 13467, 13629, 16022], 21⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 2, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 1, 6, 2, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 6, 2, 4], ![0, 13, 14, 11, 2, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 2, 4], ![0, 13, 10, 11, 12, 4]], [
      ⟨⟨![⟨81, 0⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨185, 0⟩, ⟨49, 0⟩], ⟨154008, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨81, 0⟩, ⟨16, 0⟩, ⟨0, 88⟩, ⟨185, 0⟩, ⟨185, 0⟩], ⟨243768, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 81⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨0, 185⟩, ⟨0, 185⟩], ⟨0, 243768⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 35⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨35, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨61908, 0⟩⟩, [9, 11], [10, 12]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨67, 0⟩, ⟨25, 0⟩, ⟨12, 0⟩, ⟨46, 0⟩], ⟨91500, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 21300⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5172, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4512⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩], ⟨0, 3252⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [17, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278498866393067321800476830986395444239805710336⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_misc : w150D6Packet0078Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices01 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices02 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices03 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices04 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices_all : sliceLedger w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_vertices01, w150D6Packet0078_vertices02, w150D6Packet0078_vertices03, w150D6Packet0078_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_vertices_all_standard : sliceLedger w150D6Packet0078Packet.geometry.vertices (w150D6Packet0078Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0078_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes01 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes02 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes03 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes04 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes05 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes06 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_planes_all : sliceLedger w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_planes01, w150D6Packet0078_planes02, w150D6Packet0078_planes03, w150D6Packet0078_planes04, w150D6Packet0078_planes05, w150D6Packet0078_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs01 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs02 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs03 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs04 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs05 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_pairs_all : sliceLedger (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_pairs01, w150D6Packet0078_pairs02, w150D6Packet0078_pairs03, w150D6Packet0078_pairs04, w150D6Packet0078_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes01 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes02 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes03 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes04 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes05 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes06 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes07 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volumes_all : sliceLedger (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_volumes01, w150D6Packet0078_volumes02, w150D6Packet0078_volumes03, w150D6Packet0078_volumes04, w150D6Packet0078_volumes05, w150D6Packet0078_volumes06, w150D6Packet0078_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0078 : List (ChamberPacket 5) := [w150D6Packet0078Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_checked : w150D6Packet0078.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0078_misc w150D6Packet0078_vertices_all_standard w150D6Packet0078_planes_all w150D6Packet0078_pairs_all w150D6Packet0078_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0078) 32651735040000000000000 789555643740 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0079 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5511, 5604, 5790, 7140, 7211, 8344], 11⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 28116⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 30954⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨61908, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663277785242546714342018404013030199371858702237696⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0079_fast : w150D6Packet0079.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0079_checked : w150D6Packet0079.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0079_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0079_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0079) 32651735040000000000000 162673004700 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0080Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12301, 12747, 13773, 15828, 16125, 19226], 25⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 5, 9], ![0, 1, 8, 3, 10, 9], ![0, 1, 8, 3, 4, 5], ![0, 1, 11, 12, 7, 5], ![0, 1, 11, 12, 5, 9], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 8, 5, 9], ![0, 1, 11, 8, 4, 5], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 2, 6, 4], ![0, 13, 1, 8, 3, 10], ![0, 13, 1, 8, 3, 4], ![0, 13, 1, 11, 6, 4], ![0, 13, 1, 11, 8, 4], ![0, 13, 14, 11, 6, 4], ![0, 13, 14, 11, 8, 4], ![0, 13, 14, 15, 6, 4], ![0, 13, 14, 8, 3, 10], ![0, 13, 14, 8, 3, 4], ![0, 13, 14, 16, 3, 10], ![0, 13, 14, 16, 3, 4], ![0, 13, 14, 16, 15, 4], ![0, 13, 14, 16, 17, 15], ![0, 18, 8, 3, 5, 9], ![0, 18, 8, 3, 10, 9], ![0, 18, 8, 3, 4, 5], ![0, 18, 19, 14, 17, 15], ![0, 18, 14, 8, 3, 10], ![0, 18, 14, 8, 3, 4], ![0, 18, 14, 16, 3, 10], ![0, 18, 14, 16, 3, 4], ![0, 18, 14, 16, 15, 4], ![0, 18, 14, 16, 17, 15]], [
      ⟨⟨![⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨12648, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 18⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 26⟩], ⟨0, 15252⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 8⟩], ⟨10044, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨550, 0⟩, ⟨0, 685⟩, ⟨108, 0⟩, ⟨0, 555⟩, ⟨0, 147⟩], ⟨0, 462024⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨198, 0⟩, ⟨0, 88⟩, ⟨99, 0⟩, ⟨0, 105⟩], ⟨0, 90288⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨81, 0⟩, ⟨0, 36⟩, ⟨185, 0⟩, ⟨49, 0⟩], ⟨154008, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11256, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 81⟩, ⟨36, 0⟩, ⟨0, 185⟩, ⟨0, 185⟩], ⟨0, 243768⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨236, 0⟩, ⟨0, 225⟩, ⟨100, 0⟩, ⟨0, 257⟩, ⟨0, 257⟩], ⟨0, 276024⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 5⟩], ⟨22548, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 29⟩], ⟨0, 27756⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26], [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨11, 0⟩, ⟨0, 132⟩, ⟨0, 132⟩, ⟨0, 336⟩], ⟨0, 506088⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 35⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨33, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨129444, 0⟩⟩, [16, 18], [17, 19]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 68⟩, ⟨0, 16⟩, ⟨0, 341⟩, ⟨0, 116⟩], ⟨0, 473724⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨22, 0⟩], ⟨50124, 0⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 73⟩, ⟨5, 0⟩, ⟨0, 60⟩, ⟨0, 8⟩, ⟨0, 44⟩], ⟨0, 100248⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨0, 13⟩, ⟨156, 0⟩, ⟨0, 65⟩, ⟨88, 0⟩], ⟨147468, 0⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 4⟩, ⟨48, 0⟩, ⟨0, 173⟩, ⟨0, 20⟩], ⟨0, 156444⟩⟩, [21, 22], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [23, 33], [24, 25, 26, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 299⟩, ⟨0, 92⟩], ⟨0, 394404⟩⟩, [24, 34], [25, 35]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨0, 68⟩], ⟨0, 291516⟩⟩, [24, 34], [26, 36]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 8⟩], ⟨0, 34296⟩⟩, [25, 35], [26, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [27, 28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [27, 28, 29], [30]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [27, 28, 29], [31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [30], [31, 32, 33, 34, 35, 36]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨0, 0⟩⟩, [31], [32]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 169⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨34, 0⟩], ⟨0, 188628⟩⟩, [31, 32], [33]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 323⟩, ⟨0, 68⟩], ⟨0, 394404⟩⟩, [31, 32], [34, 35, 36]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [14, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [21, 21, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [22, 23, 24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [23, 24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [24, 24, 24, 24, 24, 24, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [25, 26, 27, 27, 27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [26, 27, 27, 27, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [28, 28, 28, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [29, 30, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [31, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [32, 33, 34, 35, 35, 35, 35, 35, 35], [33, 34, 35, 35, 35, 35, 35, 35], [34, 35, 35, 35, 35, 35, 35], [36, 36, 36, 36, 36, 36], [37, 38, 39, 39, 39], [38, 39, 39, 39], [28, 28, 28], [29, 30], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0102 w150MassD6Chunk0102_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0103 w150MassD6Chunk0103_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0104 w150MassD6Chunk0104_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278543467883464380511458701966481937969411260416⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_misc : w150D6Packet0080Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices01 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices02 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices03 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices04 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices05 : sliceAll w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices_all : sliceLedger w150D6Packet0080Packet.geometry.vertices (fastVertexTest w150D6Packet0080Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_vertices01, w150D6Packet0080_vertices02, w150D6Packet0080_vertices03, w150D6Packet0080_vertices04, w150D6Packet0080_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_vertices_all_standard : sliceLedger w150D6Packet0080Packet.geometry.vertices (w150D6Packet0080Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0080_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes01 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes02 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes03 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes04 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes05 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes06 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes07 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes08 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes09 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes10 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes11 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes12 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes13 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes14 : sliceAll w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_planes_all : sliceLedger w150D6Packet0080Packet.geometry.planes (fun G => G.check w150D6Packet0080Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_planes01, w150D6Packet0080_planes02, w150D6Packet0080_planes03, w150D6Packet0080_planes04, w150D6Packet0080_planes05, w150D6Packet0080_planes06, w150D6Packet0080_planes07, w150D6Packet0080_planes08, w150D6Packet0080_planes09, w150D6Packet0080_planes10, w150D6Packet0080_planes11, w150D6Packet0080_planes12, w150D6Packet0080_planes13, w150D6Packet0080_planes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs01 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs02 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs03 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs04 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs05 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs06 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs07 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs08 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs09 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs10 : sliceAll (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_pairs_all : sliceLedger (List.range w150D6Packet0080Packet.geometry.faces.length) w150D6Packet0080Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_pairs01, w150D6Packet0080_pairs02, w150D6Packet0080_pairs03, w150D6Packet0080_pairs04, w150D6Packet0080_pairs05, w150D6Packet0080_pairs06, w150D6Packet0080_pairs07, w150D6Packet0080_pairs08, w150D6Packet0080_pairs09, w150D6Packet0080_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes01 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes02 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes03 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes04 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes05 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes06 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes07 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes08 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes09 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes10 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes11 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes12 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes13 : sliceAll (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volumes_all : sliceLedger (List.finRange w150D6Packet0080Packet.masses.length) (w150D6Packet0080Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0080_volumes01, w150D6Packet0080_volumes02, w150D6Packet0080_volumes03, w150D6Packet0080_volumes04, w150D6Packet0080_volumes05, w150D6Packet0080_volumes06, w150D6Packet0080_volumes07, w150D6Packet0080_volumes08, w150D6Packet0080_volumes09, w150D6Packet0080_volumes10, w150D6Packet0080_volumes11, w150D6Packet0080_volumes12, w150D6Packet0080_volumes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0080 : List (ChamberPacket 5) := [w150D6Packet0080Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_checked : w150D6Packet0080.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0080_misc w150D6Packet0080_vertices_all_standard w150D6Packet0080_planes_all w150D6Packet0080_pairs_all w150D6Packet0080_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0080_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0080) 32651735040000000000000 855212144220 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0081Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12103, 12588, 12777, 14891, 15377, 18664], 24⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 6, 8, 9, 10], ![0, 1, 6, 7, 11, 5], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 11, 5], ![0, 1, 6, 8, 9, 4], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 8, 4, 5], ![0, 1, 12, 8, 11, 5], ![0, 1, 12, 8, 9, 4], ![0, 1, 12, 13, 3, 4], ![0, 1, 12, 13, 9, 4], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 6, 7, 5], ![0, 14, 2, 6, 4, 5], ![0, 14, 15, 3, 4, 5], ![0, 14, 6, 8, 9, 10], ![0, 14, 6, 7, 11, 5], ![0, 14, 6, 8, 4, 5], ![0, 14, 6, 8, 11, 5], ![0, 14, 6, 8, 9, 4], ![0, 14, 16, 8, 9, 10], ![0, 14, 16, 8, 4, 5], ![0, 14, 16, 8, 11, 5], ![0, 14, 16, 8, 9, 4], ![0, 14, 16, 15, 4, 5], ![0, 14, 16, 17, 11, 5], ![0, 14, 16, 17, 15, 5]], [
      ⟨⟨![⟨59, 0⟩, ⟨25, 0⟩, ⟨54, 0⟩, ⟨46, 0⟩, ⟨46, 0⟩], ⟨129444, 0⟩⟩, [0, 14], [1, 2, 15, 16]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨48, 0⟩, ⟨22, 0⟩, ⟨56, 0⟩], ⟨84348, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 15, 28], [2, 16, 29]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 28⟩], ⟨0, 42174⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 88⟩, ⟨0, 33⟩, ⟨0, 132⟩, ⟨0, 336⟩], ⟨0, 506088⟩⟩, [3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩, ⟨28, 0⟩], ⟨42174, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨961, 0⟩, ⟨0, 1929⟩, ⟨0, 88⟩, ⟨0, 352⟩, ⟨0, 896⟩], ⟨0, 1349568⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨103, 0⟩, ⟨11, 0⟩, ⟨44, 0⟩, ⟨112, 0⟩], ⟨168696, 0⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨129, 0⟩, ⟨11, 0⟩, ⟨44, 0⟩, ⟨112, 0⟩], ⟨168696, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨22, 0⟩], ⟨79140, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [8], [12, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 5280⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨15180, 0⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [9, 10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 714⟩, ⟨0, 0⟩, ⟨0, 609⟩, ⟨0, 1091⟩, ⟨0, 841⟩], ⟨0, 1893024⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨33012, 0⟩⟩, [14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 422⟩, ⟨0, 422⟩, ⟨0, 227⟩, ⟨85, 0⟩, ⟨0, 85⟩], ⟨0, 561204⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 191⟩, ⟨0, 136⟩, ⟨0, 51⟩, ⟨30, 0⟩, ⟨0, 30⟩], ⟨0, 198072⟩⟩, [18], [20, 21, 22]⟩,
      ⟨⟨![⟨312, 0⟩, ⟨312, 0⟩, ⟨117, 0⟩, ⟨0, 195⟩, ⟨0, 25⟩], ⟨251664, 0⟩⟩, [18, 19, 20, 21, 22], [23]⟩,
      ⟨⟨![⟨62, 0⟩, ⟨232, 0⟩, ⟨87, 0⟩, ⟨0, 315⟩, ⟨0, 145⟩], ⟨0, 86016⟩⟩, [18, 19, 20, 21, 22], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨292, 0⟩, ⟨462, 0⟩, ⟨317, 0⟩, ⟨0, 85⟩, ⟨85, 0⟩], ⟨561204, 0⟩⟩, [19], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 861⟩, ⟨0, 136⟩, ⟨80, 0⟩, ⟨0, 80⟩], ⟨0, 528192⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨67, 0⟩, ⟨17, 0⟩, ⟨0, 10⟩, ⟨10, 0⟩], ⟨66024, 0⟩⟩, [20], [22]⟩,
      ⟨⟨![⟨584, 0⟩, ⟨1269, 0⟩, ⟨289, 0⟩, ⟨0, 170⟩, ⟨170, 0⟩], ⟨1122408, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 62664⟩⟩, [23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 377⟩, ⟨0, 0⟩, ⟨0, 312⟩, ⟨0, 232⟩], ⟨0, 501312⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨520, 0⟩, ⟨377, 0⟩, ⟨0, 0⟩, ⟨897, 0⟩, ⟨667, 0⟩], ⟨1441272, 0⟩⟩, [24], [26]⟩,
      ⟨⟨![⟨0, 520⟩, ⟨58, 0⟩, ⟨0, 435⟩, ⟨0, 897⟩, ⟨0, 667⟩], ⟨0, 1441272⟩⟩, [24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 286⟩, ⟨0, 116⟩, ⟨0, 261⟩, ⟨0, 663⟩, ⟨0, 493⟩], ⟨0, 1065288⟩⟩, [24, 25, 26], [28, 29]⟩,
      ⟨⟨![⟨286, 0⟩, ⟨377, 0⟩, ⟨0, 0⟩, ⟨663, 0⟩, ⟨493, 0⟩], ⟨1065288, 0⟩⟩, [25], [26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 62664⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 9, 9, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 13, 13, 14, 14, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [15, 16, 17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [18, 17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [17, 17, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [19, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [5, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 23, 23, 23, 24, 25, 25, 25, 25, 25, 25], [26, 26, 26, 24, 25, 25, 25, 25, 25, 25], [27, 28, 24, 25, 25, 25, 25, 25, 25], [29, 24, 25, 25, 25, 25, 25, 25], [24, 25, 25, 25, 25, 25, 25], [30, 30, 30, 30, 30, 30], [31, 32, 33, 34, 34], [35, 33, 34, 34], [33, 34, 34], [36, 36], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0105 w150MassD6Chunk0105_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0106 w150MassD6Chunk0106_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278543642108035594994844678360827376722694373376⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_misc : w150D6Packet0081Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices01 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices02 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices03 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices04 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices05 : sliceAll w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices_all : sliceLedger w150D6Packet0081Packet.geometry.vertices (fastVertexTest w150D6Packet0081Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_vertices01, w150D6Packet0081_vertices02, w150D6Packet0081_vertices03, w150D6Packet0081_vertices04, w150D6Packet0081_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_vertices_all_standard : sliceLedger w150D6Packet0081Packet.geometry.vertices (w150D6Packet0081Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0081_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes01 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes02 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes03 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes04 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes05 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes06 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes07 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes08 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes09 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes10 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes11 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes12 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes13 : sliceAll w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_planes_all : sliceLedger w150D6Packet0081Packet.geometry.planes (fun G => G.check w150D6Packet0081Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_planes01, w150D6Packet0081_planes02, w150D6Packet0081_planes03, w150D6Packet0081_planes04, w150D6Packet0081_planes05, w150D6Packet0081_planes06, w150D6Packet0081_planes07, w150D6Packet0081_planes08, w150D6Packet0081_planes09, w150D6Packet0081_planes10, w150D6Packet0081_planes11, w150D6Packet0081_planes12, w150D6Packet0081_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs01 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs02 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs03 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs04 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs05 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs06 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs07 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs08 : sliceAll (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_pairs_all : sliceLedger (List.range w150D6Packet0081Packet.geometry.faces.length) w150D6Packet0081Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_pairs01, w150D6Packet0081_pairs02, w150D6Packet0081_pairs03, w150D6Packet0081_pairs04, w150D6Packet0081_pairs05, w150D6Packet0081_pairs06, w150D6Packet0081_pairs07, w150D6Packet0081_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes01 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes02 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes03 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes04 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes05 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes06 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes07 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes08 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes09 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes10 : sliceAll (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volumes_all : sliceLedger (List.finRange w150D6Packet0081Packet.masses.length) (w150D6Packet0081Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0081_volumes01, w150D6Packet0081_volumes02, w150D6Packet0081_volumes03, w150D6Packet0081_volumes04, w150D6Packet0081_volumes05, w150D6Packet0081_volumes06, w150D6Packet0081_volumes07, w150D6Packet0081_volumes08, w150D6Packet0081_volumes09, w150D6Packet0081_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0081 : List (ChamberPacket 5) := [w150D6Packet0081Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_checked : w150D6Packet0081.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0081_misc w150D6Packet0081_vertices_all_standard w150D6Packet0081_planes_all w150D6Packet0081_pairs_all w150D6Packet0081_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0081_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0081) 32651735040000000000000 111991137840 = true := by decide +kernel

end Goldbach.DS7.Finite
