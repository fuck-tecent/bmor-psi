import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data030
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data031

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data065 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0252Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11676, 11820, 13476, 15252, 15984, 18192], 24⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 4], ![0, 1, 2, 9, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 10, 11, 12, 5], ![0, 1, 10, 13, 6, 5], ![0, 1, 10, 13, 12, 5], ![0, 1, 14, 7, 4, 5], ![0, 1, 14, 7, 8, 4], ![0, 1, 14, 11, 4, 5], ![0, 1, 14, 11, 12, 5], ![0, 1, 14, 15, 8, 4], ![0, 1, 14, 15, 11, 4], ![0, 1, 16, 9, 3, 4], ![0, 1, 16, 9, 8, 4], ![0, 1, 16, 10, 3, 4], ![0, 1, 16, 10, 11, 4], ![0, 1, 16, 15, 8, 4], ![0, 1, 16, 15, 11, 4], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 4, 5], ![0, 17, 2, 7, 8, 4], ![0, 17, 2, 9, 3, 4], ![0, 17, 2, 9, 8, 4], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 5], ![0, 17, 18, 19, 3, 6], ![0, 17, 20, 2, 3, 6], ![0, 17, 20, 2, 9, 3], ![0, 17, 20, 19, 3, 6], ![0, 21, 10, 3, 4, 5], ![0, 21, 10, 3, 6, 5], ![0, 21, 10, 11, 4, 5], ![0, 21, 10, 11, 12, 5], ![0, 21, 10, 13, 6, 5], ![0, 21, 10, 13, 12, 5], ![0, 21, 18, 3, 4, 5], ![0, 21, 18, 3, 6, 5], ![0, 21, 18, 19, 3, 6], ![0, 21, 22, 10, 3, 6], ![0, 21, 22, 10, 13, 6], ![0, 21, 22, 19, 3, 6], ![0, 23, 1, 2, 3, 6], ![0, 23, 1, 2, 9, 3], ![0, 23, 1, 10, 3, 6], ![0, 23, 1, 10, 13, 6], ![0, 23, 1, 16, 9, 3], ![0, 23, 1, 16, 10, 3], ![0, 23, 20, 2, 3, 6], ![0, 23, 20, 2, 9, 3], ![0, 23, 20, 19, 3, 6], ![0, 23, 22, 10, 3, 6], ![0, 23, 22, 10, 13, 6], ![0, 23, 22, 19, 3, 6]], [
      ⟨⟨![⟨392, 0⟩, ⟨0, 423⟩, ⟨52, 0⟩, ⟨0, 203⟩, ⟨0, 203⟩], ⟨0, 251832⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨83, 0⟩, ⟨0, 52⟩, ⟨203, 0⟩, ⟨203, 0⟩], ⟨251832, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨35, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨9, 0⟩], ⟨4032, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 43⟩], ⟨0, 26472⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨9384, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 48, 49], [16, 17, 18, 19, 20, 21, 22, 23, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 45, 46, 48, 49, 50, 51, 52, 53, 57, 58], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 42, 43, 44, 47, 54, 55, 56, 59]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [2, 12, 26], [3, 13, 27]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26544⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15288, 0⟩⟩, [4, 18, 20, 21], [5, 19, 22, 23]⟩,
      ⟨⟨![⟨1400, 0⟩, ⟨0, 1297⟩, ⟨380, 0⟩, ⟨0, 861⟩, ⟨0, 1813⟩], ⟨0, 1496712⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨217, 0⟩, ⟨100, 0⟩, ⟨321, 0⟩, ⟨0, 767⟩], ⟨0, 91608⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 18⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 43⟩], ⟨0, 26472⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨81, 0⟩, ⟨0, 36⟩, ⟨185, 0⟩, ⟨117, 0⟩], ⟨198888, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨18, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨26, 0⟩], ⟨15252, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨550, 0⟩, ⟨0, 685⟩, ⟨108, 0⟩, ⟨0, 555⟩, ⟨0, 351⟩], ⟨0, 596664⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 35⟩], ⟨840, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [12, 13, 16, 22], [14, 15, 17, 23]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15324⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 26⟩], ⟨0, 8544⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨13, 0⟩], ⟨0, 36⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 5⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨0, 39⟩], ⟨0, 23832⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨6744, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 39⟩], ⟨0, 1800⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨196, 0⟩, ⟨0, 339⟩, ⟨26, 0⟩, ⟨0, 229⟩, ⟨26, 0⟩], ⟨0, 184056⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨169, 0⟩, ⟨0, 26⟩, ⟨229, 0⟩, ⟨0, 26⟩], ⟨184056, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨26, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 4⟩], ⟨5892, 0⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [24, 25, 26, 27, 28, 29], [33, 34, 35]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩], ⟨0, 15024⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨11520, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [30, 42], [31, 43]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [30, 31, 42, 43], [32, 44]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 65148⟩⟩, [30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [33, 48, 54], [34, 49, 55]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [33, 34, 54, 55], [35, 56]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 17⟩], ⟨3792, 0⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 13⟩], ⟨9888, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [36, 37, 38, 45, 57], [39, 40, 41, 46, 58]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [36, 37, 38, 39, 40, 41], [45, 46, 47]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [38, 39], [40, 41]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩], ⟨8976, 0⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 10308⟩⟩, [42, 43, 44], [45, 46, 47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [48, 49], [50, 51]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [48, 49, 50, 51, 52, 53], [57, 58, 59]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 22⟩], ⟨11328, 0⟩⟩, [50], [51]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [50, 51], [52, 53]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨2328, 0⟩⟩, [52], [53]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [54, 55, 56], [57, 58, 59]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 17, 17, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 17, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 19, 19, 5, 5, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [19, 19, 5, 5, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [21, 22, 22, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [22, 22, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [19, 20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [20, 20, 20, 20, 20, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 23, 23, 24, 24, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 23, 24, 24, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [19, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [26, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [9, 33, 33, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [33, 33, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [34, 29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [29, 29, 29, 30, 30, 30, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [35, 36, 37, 37, 37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [36, 37, 37, 37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [37, 37, 37, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [38, 39, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [39, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32], [40, 41, 41, 42, 42, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [41, 41, 42, 42, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [42, 45, 45, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [45, 45, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [46, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [35, 36, 47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [36, 47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [42, 6, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [6, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [38, 48, 48, 5, 5, 6, 6, 6, 49, 49, 49], [48, 48, 5, 5, 6, 6, 6, 49, 49, 49], [50, 51, 51, 6, 6, 6, 49, 49, 49], [51, 51, 6, 6, 6, 49, 49, 49], [52, 6, 6, 6, 49, 49, 49], [6, 6, 6, 49, 49, 49], [38, 39, 53, 53, 53], [39, 53, 53, 53], [53, 53, 53], [42, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0386 w150MassD6Chunk0386_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0387 w150MassD6Chunk0387_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0388 w150MassD6Chunk0388_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0389 w150MassD6Chunk0389_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0390 w150MassD6Chunk0390_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0391 w150MassD6Chunk0391_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804891241407375632001122416377550864333697343029248⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0253Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8212, 8284, 8356, 9716, 10656, 12376], 16⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 8, 9, 4, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 16884⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨25, 0⟩, ⟨3, 0⟩, ⟨12, 0⟩, ⟨0, 22⟩], ⟨11328, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨22, 0⟩], ⟨0, 11328⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 7⟩], ⟨8304, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨2328, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨11, 0⟩, ⟨0, 6⟩], ⟨2088, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [0, 0, 14, 14, 14, 14], [5, 14, 14, 14, 14], [14, 14, 14, 14], [15, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨21, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804891241581600203215605802353945209772450626142208⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_misc : w150D6Packet0253Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices01 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices02 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices03 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices04 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices_all : sliceLedger w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_vertices01, w150D6Packet0253_vertices02, w150D6Packet0253_vertices03, w150D6Packet0253_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_vertices_all_standard : sliceLedger w150D6Packet0253Packet.geometry.vertices (w150D6Packet0253Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0253_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes01 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes02 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes03 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes04 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes05 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes06 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_planes_all : sliceLedger w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_planes01, w150D6Packet0253_planes02, w150D6Packet0253_planes03, w150D6Packet0253_planes04, w150D6Packet0253_planes05, w150D6Packet0253_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs01 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs02 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs03 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs04 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs05 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_pairs_all : sliceLedger (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_pairs01, w150D6Packet0253_pairs02, w150D6Packet0253_pairs03, w150D6Packet0253_pairs04, w150D6Packet0253_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes01 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes02 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes03 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes04 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes05 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes06 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes07 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volumes_all : sliceLedger (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_volumes01, w150D6Packet0253_volumes02, w150D6Packet0253_volumes03, w150D6Packet0253_volumes04, w150D6Packet0253_volumes05, w150D6Packet0253_volumes06, w150D6Packet0253_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0253 : List (ChamberPacket 5) := [w150D6Packet0253Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_checked : w150D6Packet0253.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0253_misc w150D6Packet0253_vertices_all_standard w150D6Packet0253_planes_all w150D6Packet0253_pairs_all w150D6Packet0253_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0253_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0253) 32651735040000000000000 8426073600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0254Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9884, 10514, 11486, 12652, 13320, 14144], 20⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 1, 10, 11, 4, 5], ![0, 1, 12, 7, 4, 5], ![0, 1, 12, 7, 8, 5], ![0, 1, 12, 11, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 3, 6, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 14, 10, 3, 4], ![0, 13, 14, 10, 11, 4], ![0, 13, 14, 15, 3, 4], ![0, 13, 14, 16, 11, 4], ![0, 13, 14, 16, 15, 4], ![0, 17, 1, 2, 3, 4], ![0, 17, 1, 2, 7, 4], ![0, 17, 1, 10, 3, 4], ![0, 17, 1, 10, 11, 4], ![0, 17, 1, 12, 7, 4], ![0, 17, 1, 12, 11, 4], ![0, 17, 18, 2, 3, 4], ![0, 17, 18, 2, 7, 4], ![0, 17, 18, 15, 3, 4], ![0, 17, 14, 10, 3, 4], ![0, 17, 14, 10, 11, 4], ![0, 17, 14, 15, 3, 4], ![0, 17, 14, 16, 11, 4], ![0, 17, 14, 16, 15, 4], ![0, 17, 19, 12, 7, 4], ![0, 17, 19, 12, 11, 4], ![0, 17, 19, 16, 11, 4], ![0, 17, 19, 16, 15, 4], ![0, 17, 19, 18, 7, 4], ![0, 17, 19, 18, 15, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61848, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [0, 1, 4, 20, 26], [2, 3, 5, 21, 27]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨8568, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 8568⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 31656⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35, 38], [12, 13, 14, 15, 16, 17, 18, 19, 28, 29, 30, 31, 32, 33, 36, 37, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 11⟩], ⟨12120, 0⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨31656, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨11, 0⟩], ⟨0, 12120⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34800, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 22, 29], [16, 23, 30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16, 29, 30], [17, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [15, 16, 29, 30], [18, 19, 32, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [17, 26, 27, 28, 31], [18, 19, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [18, 32, 36], [19, 33, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11016, 0⟩⟩, [20, 21, 26, 27, 28], [22, 23, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 1056⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [20, 21, 22, 23, 24, 25], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨9240, 0⟩⟩, [24, 34], [25, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 15480⟩⟩, [29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 17⟩], ⟨0, 23496⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 8784⟩⟩, [36, 37], [38, 39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 11, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 18, 18, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 18, 18, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [19, 19, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [20, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 21, 21, 22, 22, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [16, 25, 25, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [25, 25, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [26, 23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [23, 23, 23, 5, 5, 5, 5, 5, 24, 24, 24, 24, 24, 24], [1, 5, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [5, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 19], [16, 17, 18, 18, 27, 27, 27, 27, 27, 27], [17, 18, 18, 27, 27, 27, 27, 27, 27], [19, 19, 27, 27, 27, 27, 27, 27], [20, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27], [26, 5, 5, 28, 28], [5, 5, 28, 28], [20, 29, 29], [29, 29], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0393 w150MassD6Chunk0393_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0394 w150MassD6Chunk0394_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0395 w150MassD6Chunk0395_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856224443034130327274002148400935634719691851694080⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_misc : w150D6Packet0254Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices01 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices02 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices03 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices04 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices05 : sliceAll w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices_all : sliceLedger w150D6Packet0254Packet.geometry.vertices (fastVertexTest w150D6Packet0254Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_vertices01, w150D6Packet0254_vertices02, w150D6Packet0254_vertices03, w150D6Packet0254_vertices04, w150D6Packet0254_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_vertices_all_standard : sliceLedger w150D6Packet0254Packet.geometry.vertices (w150D6Packet0254Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0254_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes01 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes02 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes03 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes04 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes05 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes06 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes07 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes08 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes09 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes10 : sliceAll w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_planes_all : sliceLedger w150D6Packet0254Packet.geometry.planes (fun G => G.check w150D6Packet0254Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_planes01, w150D6Packet0254_planes02, w150D6Packet0254_planes03, w150D6Packet0254_planes04, w150D6Packet0254_planes05, w150D6Packet0254_planes06, w150D6Packet0254_planes07, w150D6Packet0254_planes08, w150D6Packet0254_planes09, w150D6Packet0254_planes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs01 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs02 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs03 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs04 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs05 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs06 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs07 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs08 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs09 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs10 : sliceAll (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_pairs_all : sliceLedger (List.range w150D6Packet0254Packet.geometry.faces.length) w150D6Packet0254Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_pairs01, w150D6Packet0254_pairs02, w150D6Packet0254_pairs03, w150D6Packet0254_pairs04, w150D6Packet0254_pairs05, w150D6Packet0254_pairs06, w150D6Packet0254_pairs07, w150D6Packet0254_pairs08, w150D6Packet0254_pairs09, w150D6Packet0254_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes01 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes02 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes03 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes04 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes05 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes06 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes07 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes08 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes09 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes10 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes11 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes12 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes13 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes14 : sliceAll (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volumes_all : sliceLedger (List.finRange w150D6Packet0254Packet.masses.length) (w150D6Packet0254Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0254_volumes01, w150D6Packet0254_volumes02, w150D6Packet0254_volumes03, w150D6Packet0254_volumes04, w150D6Packet0254_volumes05, w150D6Packet0254_volumes06, w150D6Packet0254_volumes07, w150D6Packet0254_volumes08, w150D6Packet0254_volumes09, w150D6Packet0254_volumes10, w150D6Packet0254_volumes11, w150D6Packet0254_volumes12, w150D6Packet0254_volumes13, w150D6Packet0254_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0254 : List (ChamberPacket 5) := [w150D6Packet0254Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_checked : w150D6Packet0254.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0254_misc w150D6Packet0254_vertices_all_standard w150D6Packet0254_planes_all w150D6Packet0254_pairs_all w150D6Packet0254_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0254_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0254) 32651735040000000000000 983825740800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0255Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13244, 13714, 14654, 16740, 17316, 17932], 26⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 13, 6, 4, 5], ![0, 9, 13, 6, 7, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 9, 13, 14, 7, 5], ![0, 9, 13, 14, 12, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 17, 11, 12], ![0, 15, 16, 17, 18, 12], ![0, 19, 9, 10, 11, 12], ![0, 19, 9, 13, 11, 12], ![0, 19, 9, 13, 14, 12], ![0, 19, 16, 10, 11, 12], ![0, 19, 16, 17, 11, 12], ![0, 19, 16, 17, 18, 12], ![0, 19, 20, 13, 11, 12], ![0, 19, 20, 13, 14, 12], ![0, 19, 20, 17, 11, 12], ![0, 19, 20, 17, 18, 12], ![0, 19, 20, 21, 14, 12], ![0, 19, 20, 21, 18, 12]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9240⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨10092, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0, 1, 2, 3], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [1, 5, 10], [2, 6, 11]⟩,
      ⟨⟨![⟨187, 0⟩, ⟨82, 0⟩, ⟨82, 0⟩, ⟨105, 0⟩, ⟨802, 0⟩], ⟨786288, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨385, 0⟩, ⟨0, 312⟩], ⟨736296, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨50, 0⟩], ⟨43752, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨408, 0⟩, ⟨615, 0⟩, ⟨615, 0⟩, ⟨490, 0⟩, ⟨490, 0⟩], ⟨1522584, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 650⟩], ⟨0, 514656⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨328, 0⟩, ⟨287, 0⟩, ⟨245, 0⟩, ⟨245, 0⟩], ⟨761292, 0⟩⟩, [8, 12], [9, 13]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨76, 0⟩], ⟨135816, 0⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨385, 0⟩, ⟨0, 312⟩], ⟨736296, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 35⟩, ⟨0, 650⟩], ⟨0, 514656⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 15⟩, ⟨42, 0⟩], ⟨85188, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨115464, 0⟩⟩, [16], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨480, 0⟩, ⟨705, 0⟩, ⟨705, 0⟩, ⟨574, 0⟩, ⟨630, 0⟩], ⟨1805160, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨287, 0⟩, ⟨315, 0⟩], ⟨902580, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [20, 26], [21, 22, 27, 28]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 27, 31], [22, 28, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [23, 24, 25, 29, 30, 33], [26, 27, 28, 31, 32, 34]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨111396, 0⟩⟩, [23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [24, 29], [25, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 9516⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨111396, 0⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 9516⟩⟩, [31, 32], [33, 34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [24, 24, 25, 25, 25, 26, 26, 26, 26, 26, 26], [27, 25, 25, 25, 26, 26, 26, 26, 26, 26], [25, 25, 25, 26, 26, 26, 26, 26, 26], [22, 22, 28, 28, 28, 28, 28, 28], [23, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28], [27, 25, 25, 29, 29], [25, 25, 29, 29], [23, 30, 30], [30, 30], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856223729410283974294220075582979438647310748221440⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_misc : w150D6Packet0255Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices01 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices02 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices03 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices04 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices05 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices06 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices_all : sliceLedger w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_vertices01, w150D6Packet0255_vertices02, w150D6Packet0255_vertices03, w150D6Packet0255_vertices04, w150D6Packet0255_vertices05, w150D6Packet0255_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_vertices_all_standard : sliceLedger w150D6Packet0255Packet.geometry.vertices (w150D6Packet0255Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0255_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes01 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes02 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes03 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes04 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes05 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes06 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes07 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes08 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes09 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes10 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes11 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 30 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_planes_all : sliceLedger w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_planes01, w150D6Packet0255_planes02, w150D6Packet0255_planes03, w150D6Packet0255_planes04, w150D6Packet0255_planes05, w150D6Packet0255_planes06, w150D6Packet0255_planes07, w150D6Packet0255_planes08, w150D6Packet0255_planes09, w150D6Packet0255_planes10, w150D6Packet0255_planes11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs01 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs02 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs03 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs04 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs05 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs06 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs07 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs08 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs09 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_pairs_all : sliceLedger (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_pairs01, w150D6Packet0255_pairs02, w150D6Packet0255_pairs03, w150D6Packet0255_pairs04, w150D6Packet0255_pairs05, w150D6Packet0255_pairs06, w150D6Packet0255_pairs07, w150D6Packet0255_pairs08, w150D6Packet0255_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes01 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes02 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes03 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes04 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes05 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes06 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes07 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes08 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes09 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes10 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes11 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes12 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volumes_all : sliceLedger (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_volumes01, w150D6Packet0255_volumes02, w150D6Packet0255_volumes03, w150D6Packet0255_volumes04, w150D6Packet0255_volumes05, w150D6Packet0255_volumes06, w150D6Packet0255_volumes07, w150D6Packet0255_volumes08, w150D6Packet0255_volumes09, w150D6Packet0255_volumes10, w150D6Packet0255_volumes11, w150D6Packet0255_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0255 : List (ChamberPacket 5) := [w150D6Packet0255Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_checked : w150D6Packet0255.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0255_misc w150D6Packet0255_vertices_all_standard w150D6Packet0255_planes_all w150D6Packet0255_pairs_all w150D6Packet0255_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0255_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0255) 32651735040000000000000 1326667046400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0256Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10122, 10230, 11682, 12342, 13320, 14304], 20⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 9, 2, 6, 7], ![0, 1, 9, 2, 7, 8], ![0, 1, 9, 10, 7, 8], ![0, 11, 12, 2, 6, 7], ![0, 11, 12, 2, 7, 8], ![0, 11, 12, 13, 7, 8], ![0, 11, 12, 13, 14, 8], ![0, 11, 12, 15, 6, 7], ![0, 11, 12, 15, 13, 7], ![0, 11, 9, 2, 6, 7], ![0, 11, 9, 2, 7, 8], ![0, 11, 9, 10, 7, 8], ![0, 11, 16, 13, 7, 8], ![0, 11, 16, 13, 14, 8], ![0, 11, 16, 10, 7, 8], ![0, 12, 17, 3, 4, 5], ![0, 12, 17, 18, 4, 5], ![0, 12, 17, 18, 19, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 7, 4], ![0, 12, 2, 7, 4, 5], ![0, 12, 2, 7, 8, 5], ![0, 12, 13, 18, 4, 5], ![0, 12, 13, 18, 19, 5], ![0, 12, 13, 7, 4, 5], ![0, 12, 13, 7, 8, 5], ![0, 12, 13, 14, 19, 5], ![0, 12, 13, 14, 8, 5], ![0, 12, 15, 6, 7, 4], ![0, 12, 15, 13, 18, 4], ![0, 12, 15, 13, 7, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨15828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨0, 100⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [4, 7, 13], [5, 8, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [4, 5, 13, 14], [6, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [7, 8, 22, 23, 24, 25], [11, 12, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [7, 8, 9, 10, 11, 12, 16, 17], [13, 14, 15, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [7, 8, 9, 10, 11, 12], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 29136⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17916, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4416⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 8568⟩⟩, [19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 31656⟩⟩, [19, 20, 21], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [19, 20, 21], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [22], [24, 25]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 21⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨23904, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨140, 0⟩, ⟨0, 183⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61848⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1464, 0⟩⟩, [26, 28, 29], [27, 30, 31]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 247⟩, ⟨0, 26⟩, ⟨0, 323⟩, ⟨221, 0⟩], ⟨0, 208968⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨0, 299⟩, ⟨0, 78⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 189936⟩⟩, [26, 27], [30, 31]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12684⟩⟩, [26, 27, 28, 29, 30, 31], [32, 33, 34]⟩,
      ⟨⟨![⟨364, 0⟩, ⟨0, 367⟩, ⟨0, 146⟩, ⟨187, 0⟩, ⟨0, 289⟩], ⟨0, 165048⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨11, 0⟩], ⟨0, 12120⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨4104, 0⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [33], [34]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 15, 15, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 15, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [16, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [7, 8, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [8, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [18, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 19, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [23, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22], [24, 25, 25, 26, 26, 26, 26, 26, 26, 10, 10, 10], [27, 27, 26, 26, 26, 26, 26, 26, 10, 10, 10], [28, 26, 26, 26, 26, 26, 26, 10, 10, 10], [26, 26, 26, 26, 26, 26, 10, 10, 10], [29, 30, 30, 31, 31, 32, 32, 32], [30, 30, 31, 31, 32, 32, 32], [33, 29, 29, 32, 32, 32], [29, 29, 32, 32, 32], [34, 32, 32, 32], [32, 32, 32], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0400 w150MassD6Chunk0400_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0401 w150MassD6Chunk0401_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0402 w150MassD6Chunk0402_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0403 w150MassD6Chunk0403_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0404 w150MassD6Chunk0404_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0405 w150MassD6Chunk0405_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856224487635620724332713130271915721213421457244160⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_misc : w150D6Packet0256Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices01 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices02 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices03 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices04 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices05 : sliceAll w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices_all : sliceLedger w150D6Packet0256Packet.geometry.vertices (fastVertexTest w150D6Packet0256Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_vertices01, w150D6Packet0256_vertices02, w150D6Packet0256_vertices03, w150D6Packet0256_vertices04, w150D6Packet0256_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_vertices_all_standard : sliceLedger w150D6Packet0256Packet.geometry.vertices (w150D6Packet0256Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0256_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes01 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes02 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes03 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes04 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes05 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes06 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes07 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes08 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes09 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes10 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes11 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes12 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes13 : sliceAll w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_planes_all : sliceLedger w150D6Packet0256Packet.geometry.planes (fun G => G.check w150D6Packet0256Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_planes01, w150D6Packet0256_planes02, w150D6Packet0256_planes03, w150D6Packet0256_planes04, w150D6Packet0256_planes05, w150D6Packet0256_planes06, w150D6Packet0256_planes07, w150D6Packet0256_planes08, w150D6Packet0256_planes09, w150D6Packet0256_planes10, w150D6Packet0256_planes11, w150D6Packet0256_planes12, w150D6Packet0256_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs01 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs02 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs03 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs04 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs05 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs06 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs07 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs08 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs09 : sliceAll (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_pairs_all : sliceLedger (List.range w150D6Packet0256Packet.geometry.faces.length) w150D6Packet0256Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_pairs01, w150D6Packet0256_pairs02, w150D6Packet0256_pairs03, w150D6Packet0256_pairs04, w150D6Packet0256_pairs05, w150D6Packet0256_pairs06, w150D6Packet0256_pairs07, w150D6Packet0256_pairs08, w150D6Packet0256_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes01 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes02 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes03 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes04 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes05 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes06 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes07 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes08 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes09 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes10 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes11 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes12 : sliceAll (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volumes_all : sliceLedger (List.finRange w150D6Packet0256Packet.masses.length) (w150D6Packet0256Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0256_volumes01, w150D6Packet0256_volumes02, w150D6Packet0256_volumes03, w150D6Packet0256_volumes04, w150D6Packet0256_volumes05, w150D6Packet0256_volumes06, w150D6Packet0256_volumes07, w150D6Packet0256_volumes08, w150D6Packet0256_volumes09, w150D6Packet0256_volumes10, w150D6Packet0256_volumes11, w150D6Packet0256_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0256 : List (ChamberPacket 5) := [w150D6Packet0256Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_checked : w150D6Packet0256.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0256_misc w150D6Packet0256_vertices_all_standard w150D6Packet0256_planes_all w150D6Packet0256_pairs_all w150D6Packet0256_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0256_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0256) 32651735040000000000000 306735206400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0257Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8566, 8638, 8710, 9362, 10656, 11668], 16⟩, [⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 8, 9, 4, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14568⟩⟩, [0, 1, 2, 12, 13, 14, 15], [3, 4, 5, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 29136⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17916, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨29136, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 13908⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17916, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4416⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨22320, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1], [5, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨20, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856224487809845295547196516248310066652174740357120⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_misc : w150D6Packet0257Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices01 : sliceAll w150D6Packet0257Packet.geometry.vertices (fastVertexTest w150D6Packet0257Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices02 : sliceAll w150D6Packet0257Packet.geometry.vertices (fastVertexTest w150D6Packet0257Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices03 : sliceAll w150D6Packet0257Packet.geometry.vertices (fastVertexTest w150D6Packet0257Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices04 : sliceAll w150D6Packet0257Packet.geometry.vertices (fastVertexTest w150D6Packet0257Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices_all : sliceLedger w150D6Packet0257Packet.geometry.vertices (fastVertexTest w150D6Packet0257Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0257_vertices01, w150D6Packet0257_vertices02, w150D6Packet0257_vertices03, w150D6Packet0257_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_vertices_all_standard : sliceLedger w150D6Packet0257Packet.geometry.vertices (w150D6Packet0257Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0257_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes01 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes02 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes03 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes04 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes05 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes06 : sliceAll w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_planes_all : sliceLedger w150D6Packet0257Packet.geometry.planes (fun G => G.check w150D6Packet0257Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0257_planes01, w150D6Packet0257_planes02, w150D6Packet0257_planes03, w150D6Packet0257_planes04, w150D6Packet0257_planes05, w150D6Packet0257_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs01 : sliceAll (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs02 : sliceAll (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs03 : sliceAll (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs04 : sliceAll (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs05 : sliceAll (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_pairs_all : sliceLedger (List.range w150D6Packet0257Packet.geometry.faces.length) w150D6Packet0257Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0257_pairs01, w150D6Packet0257_pairs02, w150D6Packet0257_pairs03, w150D6Packet0257_pairs04, w150D6Packet0257_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes01 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes02 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes03 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes04 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes05 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes06 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes07 : sliceAll (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volumes_all : sliceLedger (List.finRange w150D6Packet0257Packet.masses.length) (w150D6Packet0257Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0257_volumes01, w150D6Packet0257_volumes02, w150D6Packet0257_volumes03, w150D6Packet0257_volumes04, w150D6Packet0257_volumes05, w150D6Packet0257_volumes06, w150D6Packet0257_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0257 : List (ChamberPacket 5) := [w150D6Packet0257Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_checked : w150D6Packet0257.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0257_misc w150D6Packet0257_vertices_all_standard w150D6Packet0257_planes_all w150D6Packet0257_pairs_all w150D6Packet0257_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0257_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0257) 32651735040000000000000 22058956800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0258 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4592, 5290, 6142, 6584, 6616, 6776], 10⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨45, 0⟩], ⟨85824, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111564⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0406 w150MassD6Chunk0406_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0407 w150MassD6Chunk0407_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329758906444025191957535639897202082329208600014617955880927232⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0258_fast : w150D6Packet0258.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0258_checked : w150D6Packet0258.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0258_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0258_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0258) 32651735040000000000000 785203200 = true := by decide +kernel

end Goldbach.DS7.Finite
