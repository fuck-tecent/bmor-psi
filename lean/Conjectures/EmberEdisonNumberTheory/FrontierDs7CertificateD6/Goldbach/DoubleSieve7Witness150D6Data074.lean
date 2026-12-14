import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data035

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data074 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0335Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13748, 13844, 15596, 17580, 18880, 21152], 28⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 4], ![0, 1, 2, 9, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 3, 10, 4, 5], ![0, 1, 3, 10, 11, 5], ![0, 1, 3, 12, 10, 11], ![0, 1, 3, 12, 13, 11], ![0, 1, 3, 6, 11, 5], ![0, 1, 3, 6, 13, 11], ![0, 1, 14, 9, 3, 4], ![0, 1, 14, 9, 8, 4], ![0, 1, 14, 3, 10, 4], ![0, 1, 14, 3, 12, 10], ![0, 1, 14, 15, 8, 4], ![0, 1, 14, 15, 10, 4], ![0, 1, 16, 7, 4, 5], ![0, 1, 16, 7, 8, 4], ![0, 1, 16, 10, 4, 5], ![0, 1, 16, 10, 11, 5], ![0, 1, 16, 15, 8, 4], ![0, 1, 16, 15, 10, 4], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 4, 5], ![0, 17, 2, 7, 8, 4], ![0, 17, 2, 9, 3, 4], ![0, 17, 2, 9, 8, 4], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 3, 6, 5], ![0, 17, 18, 19, 3, 6], ![0, 17, 20, 2, 3, 6], ![0, 17, 20, 2, 9, 3], ![0, 17, 20, 19, 3, 6], ![0, 21, 3, 10, 4, 5], ![0, 21, 3, 10, 11, 5], ![0, 21, 3, 12, 10, 11], ![0, 21, 3, 12, 13, 11], ![0, 21, 3, 6, 11, 5], ![0, 21, 3, 6, 13, 11], ![0, 21, 18, 3, 4, 5], ![0, 21, 18, 3, 6, 5], ![0, 21, 18, 19, 3, 6], ![0, 21, 19, 3, 12, 13], ![0, 21, 19, 3, 6, 13], ![0, 21, 19, 22, 12, 13], ![0, 23, 1, 2, 3, 6], ![0, 23, 1, 2, 9, 3], ![0, 23, 1, 3, 12, 13], ![0, 23, 1, 3, 6, 13], ![0, 23, 1, 14, 9, 3], ![0, 23, 1, 14, 3, 12], ![0, 23, 20, 2, 3, 6], ![0, 23, 20, 2, 9, 3], ![0, 23, 20, 19, 3, 6], ![0, 23, 19, 3, 12, 13], ![0, 23, 19, 3, 6, 13], ![0, 23, 19, 22, 12, 13]], [
      ⟨⟨![⟨885, 0⟩, ⟨0, 1324⟩, ⟨86, 0⟩, ⟨0, 713⟩, ⟨0, 713⟩], ⟨0, 1100880⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 86⟩, ⟨525, 0⟩, ⟨0, 86⟩, ⟨713, 0⟩, ⟨713, 0⟩], ⟨1100880, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨69, 0⟩, ⟨0, 8⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨34632, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 64⟩], ⟨0, 51588⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19, 48, 49], [12, 13, 14, 15, 16, 17, 22, 23, 52, 53]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 37, 38, 39, 40, 41, 48, 49, 50, 51, 52, 53], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 42, 43, 44, 54, 55, 56]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 11256⟩⟩, [2, 18, 26], [3, 19, 27]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 57144⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨22944, 0⟩⟩, [4, 12, 14, 15], [5, 13, 16, 17]⟩,
      ⟨⟨![⟨1065, 0⟩, ⟨0, 1729⟩, ⟨266, 0⟩, ⟨0, 1298⟩, ⟨0, 3593⟩], ⟨0, 3422340⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨0, 507⟩, ⟨78, 0⟩, ⟨0, 687⟩, ⟨0, 2183⟩], ⟨0, 2071560⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨877, 0⟩, ⟨0, 1306⟩, ⟨78, 0⟩, ⟨0, 687⟩, ⟨0, 585⟩], ⟨0, 997704⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨26, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨30, 0⟩], ⟨28740, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨169, 0⟩, ⟨0, 26⟩, ⟨229, 0⟩, ⟨195, 0⟩], ⟨332568, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨588, 0⟩, ⟨0, 1017⟩, ⟨78, 0⟩, ⟨0, 687⟩, ⟨0, 1163⟩], ⟨0, 1386120⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [8, 9, 38, 39, 50], [10, 11, 40, 41, 51]⟩,
      ⟨⟨![⟨112, 0⟩, ⟨0, 541⟩, ⟨78, 0⟩, ⟨0, 687⟩, ⟨0, 2115⟩], ⟨0, 2025864⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 11⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 60⟩], ⟨0, 48900⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 3012⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17148, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 39⟩, ⟨6, 0⟩, ⟨0, 45⟩, ⟨0, 139⟩], ⟨0, 132000⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [16, 18, 19, 22], [17, 20, 21, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨5796, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨1770, 0⟩, ⟨0, 3447⟩, ⟨172, 0⟩, ⟨0, 2225⟩, ⟨172, 0⟩], ⟨0, 2019588⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 172⟩, ⟨1849, 0⟩, ⟨0, 172⟩, ⟨2225, 0⟩, ⟨0, 172⟩], ⟨2019588, 0⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨86, 0⟩, ⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 8⟩], ⟨30756, 0⟩⟩, [24, 25], [28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 43836⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [24, 25, 26, 27, 28, 29], [33, 34, 35]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨42012, 0⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3960⟩⟩, [30, 36, 37, 42], [31, 40, 41, 43]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 54180⟩⟩, [30, 31, 42, 43], [32, 44]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 199248⟩⟩, [30, 31, 32], [33, 34, 35]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨35, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [33, 48, 54], [34, 49, 55]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 35⟩, ⟨12, 0⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [33, 34, 54, 55], [35, 56]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 94⟩], ⟨0, 14676⟩⟩, [36], [37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 47⟩], ⟨0, 33564⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29028⟩⟩, [36, 37, 38, 39, 40, 41], [45, 46, 47]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 53724⟩⟩, [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 17⟩], ⟨0, 13404⟩⟩, [38], [39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 45⟩], ⟨0, 32220⟩⟩, [40], [41]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 32676⟩⟩, [42, 43, 44], [45, 46, 47]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨50532, 0⟩⟩, [45], [46]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 50532⟩⟩, [45, 46], [47]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [48, 49], [50, 51]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [48, 49, 50, 51, 52, 53], [57, 58, 59]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨9, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨11, 0⟩], ⟨0, 5460⟩⟩, [50, 51], [52, 53]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [52], [53]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [54, 55, 56], [57, 58, 59]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨11, 0⟩, ⟨37, 0⟩], ⟨30984, 0⟩⟩, [57], [58]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨0, 37⟩], ⟨0, 30984⟩⟩, [57, 58], [59]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 13, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 13, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [17, 18, 18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [18, 18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [20, 20, 21, 21, 22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [23, 11, 11, 22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [22, 22, 22, 22, 22, 22, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 24, 24, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 24, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [25, 26, 26, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [26, 26, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [24, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [27, 28, 28, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [28, 28, 29, 29, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [9, 34, 34, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [34, 34, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [35, 30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [30, 30, 30, 31, 31, 31, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [36, 37, 38, 38, 38, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [37, 38, 38, 38, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [38, 38, 38, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [39, 40, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [40, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33], [41, 42, 42, 36, 36, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [42, 42, 36, 36, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [45, 18, 18, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [18, 18, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [46, 6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [6, 6, 6, 43, 43, 43, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [36, 37, 47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [37, 47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [47, 47, 47, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [48, 49, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [49, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44], [39, 50, 50, 4, 4, 6, 6, 6, 51, 51, 51], [50, 50, 4, 4, 6, 6, 6, 51, 51, 51], [18, 52, 52, 6, 6, 6, 51, 51, 51], [52, 52, 6, 6, 6, 51, 51, 51], [53, 6, 6, 6, 51, 51, 51], [6, 6, 6, 51, 51, 51], [39, 40, 54, 54, 54], [40, 54, 54, 54], [54, 54, 54], [55, 56], [56], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0577 w150MassD6Chunk0577_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0578 w150MassD6Chunk0578_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0579 w150MassD6Chunk0579_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0580 w150MassD6Chunk0580_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0581 w150MassD6Chunk0581_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0582 w150MassD6Chunk0582_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨2, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375697590377121715811427895215343055531561308913664⟩

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0336Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10308, 10364, 10420, 12052, 13488, 15368], 20⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 9, 10], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 3, 8, 9], ![0, 1, 11, 3, 4, 9], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 4, 9], ![0, 13, 3, 8, 9, 10], ![0, 13, 3, 4, 5, 10], ![0, 13, 3, 4, 9, 10], ![0, 13, 14, 8, 9, 10], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 4], ![0, 15, 13, 3, 4, 5]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [0, 16], [1, 2, 17, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨35, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [1, 6, 17], [2, 7, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 6⟩, ⟨11, 0⟩], ⟨0, 5460⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨9, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨37, 0⟩], ⟨12012, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨9, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨11, 0⟩], ⟨0, 5460⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 4⟩, ⟨11, 0⟩, ⟨33, 0⟩], ⟨28296, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨16020, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [2, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 8, 8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 14, 15, 15, 15, 15], [16, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [15, 15, 15, 15], [0, 0, 17], [5, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨22, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375697590551346287025911281191737400970314592026624⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_misc : w150D6Packet0336Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices01 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices02 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices03 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices04 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices_all : sliceLedger w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_vertices01, w150D6Packet0336_vertices02, w150D6Packet0336_vertices03, w150D6Packet0336_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_vertices_all_standard : sliceLedger w150D6Packet0336Packet.geometry.vertices (w150D6Packet0336Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0336_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes01 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes02 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes03 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes04 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes05 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes06 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_planes_all : sliceLedger w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_planes01, w150D6Packet0336_planes02, w150D6Packet0336_planes03, w150D6Packet0336_planes04, w150D6Packet0336_planes05, w150D6Packet0336_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs01 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs02 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs03 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs04 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs05 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_pairs_all : sliceLedger (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_pairs01, w150D6Packet0336_pairs02, w150D6Packet0336_pairs03, w150D6Packet0336_pairs04, w150D6Packet0336_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes01 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes02 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes03 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes04 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes05 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes06 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes07 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volumes_all : sliceLedger (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_volumes01, w150D6Packet0336_volumes02, w150D6Packet0336_volumes03, w150D6Packet0336_volumes04, w150D6Packet0336_volumes05, w150D6Packet0336_volumes06, w150D6Packet0336_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0336 : List (ChamberPacket 5) := [w150D6Packet0336Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_checked : w150D6Packet0336.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0336_misc w150D6Packet0336_vertices_all_standard w150D6Packet0336_planes_all w150D6Packet0336_pairs_all w150D6Packet0336_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0336_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0336) 32651735040000000000000 539251200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0337Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10884, 11522, 12606, 13788, 14832, 15568], 22⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 8, 9, 6], ![0, 1, 2, 8, 5, 6], ![0, 1, 10, 2, 3, 6], ![0, 1, 10, 2, 9, 6], ![0, 1, 10, 11, 3, 6], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 5, 6], ![0, 1, 12, 11, 3, 6], ![0, 13, 10, 2, 3, 6], ![0, 13, 10, 2, 9, 6], ![0, 13, 10, 11, 3, 6], ![0, 13, 14, 10, 2, 3], ![0, 13, 14, 10, 11, 3], ![0, 13, 14, 15, 2, 3], ![0, 13, 14, 16, 11, 3], ![0, 13, 14, 16, 15, 3], ![0, 17, 1, 2, 3, 4], ![0, 17, 1, 2, 7, 4], ![0, 17, 1, 10, 2, 3], ![0, 17, 1, 10, 11, 3], ![0, 17, 1, 12, 3, 4], ![0, 17, 1, 12, 11, 3], ![0, 17, 15, 2, 3, 4], ![0, 17, 15, 2, 7, 4], ![0, 17, 15, 18, 7, 4], ![0, 17, 14, 10, 2, 3], ![0, 17, 14, 10, 11, 3], ![0, 17, 14, 15, 2, 3], ![0, 17, 14, 16, 11, 3], ![0, 17, 14, 16, 15, 3], ![0, 17, 19, 12, 3, 4], ![0, 17, 19, 12, 11, 3], ![0, 17, 19, 16, 11, 3], ![0, 17, 19, 16, 15, 3], ![0, 17, 19, 15, 3, 4], ![0, 17, 19, 15, 18, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 1974⟩], ⟨0, 1226880⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨141, 0⟩], ⟨202860, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨752, 0⟩, ⟨658, 0⟩, ⟨765, 0⟩, ⟨0, 0⟩], ⟨1613160, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 141⟩], ⟨0, 150408⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 34, 35], [12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 31, 32, 33, 36, 37]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨142020, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨13680, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨123048, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 123048⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨153, 0⟩], ⟨154056, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨0, 28392⟩⟩, [9, 24, 34], [10, 25, 35]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 135⟩], ⟨0, 148584⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34800, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27984, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 22, 29], [16, 23, 30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16, 29, 30], [17, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [15, 16, 29, 30], [18, 19, 32, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [17, 26, 27, 28, 31], [18, 19, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [18, 32, 36], [19, 33, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨111060, 0⟩⟩, [20, 26], [21, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 29304⟩⟩, [20, 21, 26, 27, 28], [22, 23, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨0, 15744⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [20, 21, 22, 23, 24, 25], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24840, 0⟩⟩, [29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨45, 0⟩], ⟨31536, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨90, 0⟩], ⟨10620, 0⟩⟩, [38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 21, 21, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 21, 21, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [24, 25, 25, 26, 26, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [25, 25, 26, 26, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [19, 29, 29, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [29, 29, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [13, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [24, 30, 25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [30, 25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [19, 20, 21, 21, 31, 31, 31, 31, 31, 31], [20, 21, 21, 31, 31, 31, 31, 31, 31], [22, 22, 31, 31, 31, 31, 31, 31], [23, 31, 31, 31, 31, 31, 31], [31, 31, 31, 31, 31, 31], [13, 5, 5, 32, 32], [5, 5, 32, 32], [23, 33, 33], [33, 33], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨2, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030792003876411084307627238727825917555817578496⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_misc : w150D6Packet0337Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices01 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices02 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices03 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices04 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices05 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices_all : sliceLedger w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_vertices01, w150D6Packet0337_vertices02, w150D6Packet0337_vertices03, w150D6Packet0337_vertices04, w150D6Packet0337_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_vertices_all_standard : sliceLedger w150D6Packet0337Packet.geometry.vertices (w150D6Packet0337Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0337_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes01 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes02 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes03 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes04 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes05 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes06 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes07 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes08 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes09 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes10 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes11 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes12 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_planes_all : sliceLedger w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_planes01, w150D6Packet0337_planes02, w150D6Packet0337_planes03, w150D6Packet0337_planes04, w150D6Packet0337_planes05, w150D6Packet0337_planes06, w150D6Packet0337_planes07, w150D6Packet0337_planes08, w150D6Packet0337_planes09, w150D6Packet0337_planes10, w150D6Packet0337_planes11, w150D6Packet0337_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs01 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs02 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs03 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs04 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs05 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs06 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs07 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs08 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs09 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs10 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_pairs_all : sliceLedger (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_pairs01, w150D6Packet0337_pairs02, w150D6Packet0337_pairs03, w150D6Packet0337_pairs04, w150D6Packet0337_pairs05, w150D6Packet0337_pairs06, w150D6Packet0337_pairs07, w150D6Packet0337_pairs08, w150D6Packet0337_pairs09, w150D6Packet0337_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes01 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes02 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes03 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes04 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes05 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes06 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes07 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes08 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes09 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes10 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes11 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes12 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes13 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes14 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volumes_all : sliceLedger (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_volumes01, w150D6Packet0337_volumes02, w150D6Packet0337_volumes03, w150D6Packet0337_volumes04, w150D6Packet0337_volumes05, w150D6Packet0337_volumes06, w150D6Packet0337_volumes07, w150D6Packet0337_volumes08, w150D6Packet0337_volumes09, w150D6Packet0337_volumes10, w150D6Packet0337_volumes11, w150D6Packet0337_volumes12, w150D6Packet0337_volumes13, w150D6Packet0337_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0337 : List (ChamberPacket 5) := [w150D6Packet0337Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_checked : w150D6Packet0337.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0337_misc w150D6Packet0337_vertices_all_standard w150D6Packet0337_planes_all w150D6Packet0337_pairs_all w150D6Packet0337_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0337_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0337) 32651735040000000000000 215738649600 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0338Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13132, 13658, 14710, 16692, 17524, 17884], 26⟩, [⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 4, 6, 5], ![0, 9, 2, 4, 7, 6], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 11, 4, 6, 5], ![0, 9, 11, 4, 7, 6], ![0, 9, 11, 13, 6, 5], ![0, 9, 11, 13, 12, 5], ![0, 9, 11, 14, 7, 6], ![0, 9, 11, 14, 13, 6], ![0, 15, 8, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 17, 11, 12], ![0, 15, 16, 17, 18, 12], ![0, 19, 9, 10, 11, 12], ![0, 19, 9, 11, 13, 12], ![0, 19, 9, 11, 14, 13], ![0, 19, 16, 10, 11, 12], ![0, 19, 16, 17, 11, 12], ![0, 19, 16, 17, 18, 12], ![0, 19, 20, 11, 13, 12], ![0, 19, 20, 11, 14, 13], ![0, 19, 20, 17, 11, 12], ![0, 19, 20, 17, 18, 12], ![0, 19, 20, 21, 13, 12], ![0, 19, 20, 21, 18, 12]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨28392, 0⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 42⟩], ⟨0, 26412⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨55428, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 1116⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80988, 0⟩⟩, [0, 1, 2, 3], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨28392, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨227, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨129, 0⟩, ⟨0, 2370⟩], ⟨0, 1293072⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 46⟩], ⟨0, 27528⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨105, 0⟩, ⟨105, 0⟩, ⟨86, 0⟩, ⟨86, 0⟩], ⟨264168, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 141⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨2162, 0⟩], ⟨1358496, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨56, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1739⟩, ⟨0, 4606⟩, ⟨0, 0⟩, ⟨0, 1935⟩, ⟨97290, 0⟩], ⟨61132320, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨26085, 0⟩, ⟨36848, 0⟩, ⟨32242, 0⟩, ⟨29025, 0⟩, ⟨0, 8460⟩], ⟨63816840, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨6345, 0⟩], ⟨8924940, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨645, 0⟩, ⟨784, 0⟩, ⟨686, 0⟩, ⟨645, 0⟩, ⟨0, 1560⟩], ⟨490680, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [12, 13, 24], [14, 15, 25]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2401, 0⟩, ⟨2205, 0⟩, ⟨1935, 0⟩, ⟨1935, 0⟩], ⟨5943780, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 15⟩, ⟨42, 0⟩], ⟨85188, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨115464, 0⟩⟩, [16], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨32244, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨480, 0⟩, ⟨705, 0⟩, ⟨705, 0⟩, ⟨574, 0⟩, ⟨630, 0⟩], ⟨1805160, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨287, 0⟩, ⟨315, 0⟩], ⟨902580, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [20, 26], [21, 22, 27, 28]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 27, 31], [22, 28, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [23, 24, 25, 29, 30, 33], [26, 27, 28, 31, 32, 34]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨33564, 0⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 73884⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨33564, 0⟩⟩, [31, 32], [33, 34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 17, 17, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [18, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 19, 19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [17, 28, 28, 28, 29, 29, 29, 29, 29, 29], [28, 28, 28, 29, 29, 29, 29, 29, 29], [25, 25, 30, 30, 30, 30, 30, 30], [26, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30], [31, 28, 28, 32, 32], [28, 28, 32, 32], [26, 33, 33], [33, 33], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030078380030058104525554420771629845174714105856⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_misc : w150D6Packet0338Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices01 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices02 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices03 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices04 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices05 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices06 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices_all : sliceLedger w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_vertices01, w150D6Packet0338_vertices02, w150D6Packet0338_vertices03, w150D6Packet0338_vertices04, w150D6Packet0338_vertices05, w150D6Packet0338_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_vertices_all_standard : sliceLedger w150D6Packet0338Packet.geometry.vertices (w150D6Packet0338Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0338_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes01 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes02 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes03 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes04 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes05 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes06 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes07 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes08 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes09 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes10 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes11 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes12 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 33 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_planes_all : sliceLedger w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_planes01, w150D6Packet0338_planes02, w150D6Packet0338_planes03, w150D6Packet0338_planes04, w150D6Packet0338_planes05, w150D6Packet0338_planes06, w150D6Packet0338_planes07, w150D6Packet0338_planes08, w150D6Packet0338_planes09, w150D6Packet0338_planes10, w150D6Packet0338_planes11, w150D6Packet0338_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs01 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs02 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs03 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs04 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs05 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs06 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs07 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs08 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs09 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_pairs_all : sliceLedger (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_pairs01, w150D6Packet0338_pairs02, w150D6Packet0338_pairs03, w150D6Packet0338_pairs04, w150D6Packet0338_pairs05, w150D6Packet0338_pairs06, w150D6Packet0338_pairs07, w150D6Packet0338_pairs08, w150D6Packet0338_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes01 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes02 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes03 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes04 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes05 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes06 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes07 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes08 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes09 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes10 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes11 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes12 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volumes_all : sliceLedger (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_volumes01, w150D6Packet0338_volumes02, w150D6Packet0338_volumes03, w150D6Packet0338_volumes04, w150D6Packet0338_volumes05, w150D6Packet0338_volumes06, w150D6Packet0338_volumes07, w150D6Packet0338_volumes08, w150D6Packet0338_volumes09, w150D6Packet0338_volumes10, w150D6Packet0338_volumes11, w150D6Packet0338_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0338 : List (ChamberPacket 5) := [w150D6Packet0338Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_checked : w150D6Packet0338.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0338_misc w150D6Packet0338_vertices_all_standard w150D6Packet0338_planes_all w150D6Packet0338_pairs_all w150D6Packet0338_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0338_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0338) 32651735040000000000000 532256524800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0339Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12210, 12286, 13834, 14654, 16184, 17232], 24⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 9, 4, 5], ![0, 1, 2, 9, 7, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 5, 6], ![0, 1, 10, 11, 5, 6], ![0, 1, 12, 7, 5, 6], ![0, 1, 12, 7, 8, 6], ![0, 1, 12, 11, 5, 6], ![0, 13, 1, 2, 9, 7], ![0, 13, 1, 2, 7, 8], ![0, 13, 1, 12, 7, 8], ![0, 13, 2, 14, 15, 16], ![0, 13, 2, 7, 15, 16], ![0, 13, 2, 7, 8, 16], ![0, 13, 2, 9, 7, 15], ![0, 2, 17, 18, 15, 16], ![0, 2, 17, 18, 19, 16], ![0, 2, 17, 14, 15, 16], ![0, 2, 3, 17, 18, 19], ![0, 2, 3, 4, 5, 18], ![0, 2, 3, 5, 18, 19], ![0, 2, 3, 5, 6, 19], ![0, 2, 7, 18, 15, 16], ![0, 2, 7, 18, 19, 16], ![0, 2, 7, 5, 18, 19], ![0, 2, 7, 5, 6, 19], ![0, 2, 7, 8, 19, 16], ![0, 2, 7, 8, 6, 19], ![0, 2, 9, 4, 5, 18], ![0, 2, 9, 7, 18, 15], ![0, 2, 9, 7, 5, 18]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 16⟩, ⟨0, 31⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨528648, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 52104⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 848⟩, ⟨0, 113⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1600008⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨376, 0⟩, ⟨0, 424⟩, ⟨0, 31⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨528648, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 752⟩, ⟨848, 0⟩, ⟨113, 0⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨689352, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 11⟩, ⟨5, 0⟩, ⟨245, 0⟩], ⟨153384, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨29784, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨52104, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [15, 19, 20, 21], [16, 17, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [15, 19, 20, 21], [18, 32, 33, 34]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 893⟩, ⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 215088⟩⟩, [16, 26, 27], [17, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 50628⟩⟩, [16, 17, 26, 27, 28, 29, 30, 31], [18, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 94⟩], ⟨0, 118260⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩], ⟨118260, 0⟩⟩, [19, 20], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46224⟩⟩, [22], [24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [22, 23, 24, 25], [32, 33, 34]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27252, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨0, 100⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46224⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 94⟩, ⟨0, 94⟩, ⟨697, 0⟩, ⟨0, 1598⟩], ⟨0, 397260⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 153⟩, ⟨0, 2397⟩], ⟨0, 1785648⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨658, 0⟩, ⟨0, 872⟩, ⟨0, 107⟩, ⟨0, 153⟩, ⟨0, 867⟩], ⟨0, 851808⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨62256, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 45⟩], ⟨0, 33792⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨30672, 0⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [33], [34]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 17, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [19, 20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [21, 22, 23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [22, 23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [24, 25, 25, 26, 26, 26, 26, 26, 26, 27, 27, 27], [28, 28, 26, 26, 26, 26, 26, 26, 27, 27, 27], [29, 26, 26, 26, 26, 26, 26, 27, 27, 27], [26, 26, 26, 26, 26, 26, 27, 27, 27], [30, 31, 31, 19, 19, 20, 20, 20], [31, 31, 19, 19, 20, 20, 20], [32, 33, 33, 20, 20, 20], [33, 33, 20, 20, 20], [34, 20, 20, 20], [20, 20, 20], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030836605366808143018609109707912411285423128576⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_misc : w150D6Packet0339Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices01 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices02 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices03 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices04 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices05 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices_all : sliceLedger w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_vertices01, w150D6Packet0339_vertices02, w150D6Packet0339_vertices03, w150D6Packet0339_vertices04, w150D6Packet0339_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_vertices_all_standard : sliceLedger w150D6Packet0339Packet.geometry.vertices (w150D6Packet0339Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0339_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes01 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes02 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes03 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes04 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes05 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes06 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes07 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes08 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes09 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes10 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes11 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes12 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes13 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 36 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_planes_all : sliceLedger w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_planes01, w150D6Packet0339_planes02, w150D6Packet0339_planes03, w150D6Packet0339_planes04, w150D6Packet0339_planes05, w150D6Packet0339_planes06, w150D6Packet0339_planes07, w150D6Packet0339_planes08, w150D6Packet0339_planes09, w150D6Packet0339_planes10, w150D6Packet0339_planes11, w150D6Packet0339_planes12, w150D6Packet0339_planes13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs01 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs02 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs03 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs04 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs05 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs06 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs07 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs08 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs09 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_pairs_all : sliceLedger (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_pairs01, w150D6Packet0339_pairs02, w150D6Packet0339_pairs03, w150D6Packet0339_pairs04, w150D6Packet0339_pairs05, w150D6Packet0339_pairs06, w150D6Packet0339_pairs07, w150D6Packet0339_pairs08, w150D6Packet0339_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes01 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes02 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes03 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes04 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes05 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes06 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes07 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes08 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes09 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes10 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes11 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes12 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volumes_all : sliceLedger (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_volumes01, w150D6Packet0339_volumes02, w150D6Packet0339_volumes03, w150D6Packet0339_volumes04, w150D6Packet0339_volumes05, w150D6Packet0339_volumes06, w150D6Packet0339_volumes07, w150D6Packet0339_volumes08, w150D6Packet0339_volumes09, w150D6Packet0339_volumes10, w150D6Packet0339_volumes11, w150D6Packet0339_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0339 : List (ChamberPacket 5) := [w150D6Packet0339Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_checked : w150D6Packet0339.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0339_misc w150D6Packet0339_vertices_all_standard w150D6Packet0339_planes_all w150D6Packet0339_pairs_all w150D6Packet0339_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0339_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0339) 32651735040000000000000 34151116800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0340Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10686, 10742, 10798, 11674, 13488, 14612], 20⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 8, 9, 4, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [0, 1, 2, 12, 13, 14, 15], [3, 4, 5, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨62256, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨41172, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 62256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨29100, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨41172, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9024, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨22320, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1], [5, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030836779591379357501995086102257850038706241536⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_misc : w150D6Packet0340Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices01 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices02 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices03 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices04 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices_all : sliceLedger w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_vertices01, w150D6Packet0340_vertices02, w150D6Packet0340_vertices03, w150D6Packet0340_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_vertices_all_standard : sliceLedger w150D6Packet0340Packet.geometry.vertices (w150D6Packet0340Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0340_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes01 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes02 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes03 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes04 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes05 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes06 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 15 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_planes_all : sliceLedger w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_planes01, w150D6Packet0340_planes02, w150D6Packet0340_planes03, w150D6Packet0340_planes04, w150D6Packet0340_planes05, w150D6Packet0340_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs01 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs02 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs03 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs04 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs05 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_pairs_all : sliceLedger (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_pairs01, w150D6Packet0340_pairs02, w150D6Packet0340_pairs03, w150D6Packet0340_pairs04, w150D6Packet0340_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes01 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes02 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes03 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes04 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes05 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes06 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes07 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volumes_all : sliceLedger (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_volumes01, w150D6Packet0340_volumes02, w150D6Packet0340_volumes03, w150D6Packet0340_volumes04, w150D6Packet0340_volumes05, w150D6Packet0340_volumes06, w150D6Packet0340_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0340 : List (ChamberPacket 5) := [w150D6Packet0340Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_checked : w150D6Packet0340.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0340_misc w150D6Packet0340_vertices_all_standard w150D6Packet0340_planes_all w150D6Packet0340_pairs_all w150D6Packet0340_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0340_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0340) 32651735040000000000000 1224345600 = true := by decide +kernel

end Goldbach.DS7.Finite
