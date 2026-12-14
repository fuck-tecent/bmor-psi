import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data026

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data057 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0147Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11790, 12005, 12275, 15162, 15430, 19738], 24⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 3, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 10, 13, 14, 12], ![0, 9, 15, 3, 4, 5], ![0, 9, 15, 13, 3, 5], ![0, 9, 15, 13, 12, 5], ![0, 9, 15, 13, 14, 12], ![0, 9, 15, 16, 14, 12], ![0, 17, 6, 3, 4, 5], ![0, 17, 6, 7, 4, 5], ![0, 17, 6, 7, 8, 5], ![0, 17, 15, 3, 4, 5], ![0, 17, 15, 13, 3, 5], ![0, 17, 15, 13, 12, 5], ![0, 17, 15, 13, 14, 12], ![0, 17, 15, 16, 14, 12], ![0, 17, 18, 6, 7, 8], ![0, 17, 18, 16, 14, 12], ![0, 17, 18, 19, 6, 8], ![0, 17, 18, 19, 14, 12], ![0, 17, 18, 19, 8, 12], ![0, 17, 18, 19, 6, 7], ![0, 17, 18, 19, 20, 7], ![0, 17, 18, 19, 20, 21], ![0, 17, 19, 6, 3, 5], ![0, 17, 19, 6, 8, 5], ![0, 17, 19, 13, 3, 5], ![0, 17, 19, 13, 12, 5], ![0, 17, 19, 13, 14, 12], ![0, 17, 19, 8, 12, 5], ![0, 19, 1, 2, 3, 5], ![0, 19, 1, 6, 3, 5], ![0, 19, 1, 6, 8, 5], ![0, 19, 10, 2, 3, 5], ![0, 19, 10, 11, 2, 5], ![0, 19, 10, 11, 12, 5], ![0, 19, 10, 13, 3, 5], ![0, 19, 10, 13, 12, 5], ![0, 19, 10, 13, 14, 12], ![0, 19, 1, 11, 2, 5], ![0, 19, 1, 11, 12, 5], ![0, 19, 1, 8, 12, 5]], [
      ⟨⟨![⟨0, 507⟩, ⟨37, 0⟩, ⟨0, 427⟩, ⟨0, 1008⟩, ⟨0, 464⟩], ⟨0, 1384140⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨43, 0⟩, ⟨48, 0⟩, ⟨48, 0⟩], ⟨78540, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨32, 0⟩, ⟨32, 0⟩], ⟨60180, 0⟩⟩, [0, 1, 2, 3, 16, 17, 18, 24], [26, 27, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 507⟩, ⟨37, 0⟩, ⟨0, 427⟩, ⟨0, 736⟩, ⟨0, 736⟩], ⟨0, 1384140⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 6, 39, 42, 47], [3, 7, 40, 43, 48]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 22440⟩⟩, [4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨15180, 0⟩⟩, [4], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 74460⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [5, 41], [6, 7, 42, 43]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [5, 41], [8, 9, 10, 44, 45, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨16500, 0⟩⟩, [6, 7, 42, 43], [8, 9, 10, 44, 45, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨5280, 0⟩⟩, [8, 12, 20, 34, 44], [9, 13, 21, 35, 45]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [8, 12, 20, 34, 44], [10, 14, 22, 36, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨16500, 0⟩⟩, [9, 13, 21, 35, 45], [10, 14, 22, 36, 46]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩], ⟨5280, 0⟩⟩, [11, 19], [12, 13, 14, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩], ⟨15180, 0⟩⟩, [11, 19], [15, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [12, 13, 14, 20, 21, 22], [15, 23]⟩,
      ⟨⟨![⟨0, 899⟩, ⟨29, 0⟩, ⟨0, 435⟩, ⟨0, 1120⟩, ⟨0, 736⟩], ⟨0, 1825260⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨48, 0⟩, ⟨16, 0⟩], ⟨62940, 0⟩⟩, [16, 17, 18], [19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨15, 0⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [16, 17, 18], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨59, 0⟩, ⟨2, 0⟩], ⟨69240, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37], [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 75⟩, ⟨41, 0⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 55⟩, ⟨0, 17⟩], ⟨0, 70980⟩⟩, [19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨48, 0⟩, ⟨32, 0⟩], ⟨70740, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 48⟩, ⟨0, 0⟩], ⟨0, 55140⟩⟩, [24], [29, 30, 31]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 17⟩, ⟨21, 0⟩, ⟨59, 0⟩, ⟨2, 0⟩], ⟨69240, 0⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 32⟩], ⟨0, 72720⟩⟩, [25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [25], [29, 30, 31]⟩,
      ⟨⟨![⟨273, 0⟩, ⟨273, 0⟩, ⟨273, 0⟩, ⟨767, 0⟩, ⟨672, 0⟩], ⟨1326480, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨273, 0⟩, ⟨273, 0⟩, ⟨273, 0⟩, ⟨767, 0⟩, ⟨577, 0⟩], ⟨1263780, 0⟩⟩, [26, 32, 33, 38, 39, 40], [28, 37, 47, 48, 49]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 2⟩], ⟨0, 69240⟩⟩, [26, 27, 28], [29, 30, 31]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨0, 273⟩, ⟨0, 273⟩, ⟨0, 767⟩, ⟨0, 976⟩], ⟨0, 1527120⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 357⟩, ⟨0, 1003⟩, ⟨0, 5⟩], ⟨0, 1157940⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨0, 651⟩, ⟨0, 651⟩, ⟨0, 651⟩, ⟨0, 1829⟩, ⟨0, 5⟩], ⟨0, 2108820⟩⟩, [29], [31]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨17, 0⟩], ⟨0, 56700⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 719⟩, ⟨383, 0⟩, ⟨0, 168⟩, ⟨0, 472⟩, ⟨0, 16⟩], ⟨0, 553920⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨284, 0⟩, ⟨94, 0⟩, ⟨189, 0⟩, ⟨531, 0⟩, ⟨341, 0⟩], ⟨836340, 0⟩⟩, [32, 33], [34, 35, 36]⟩,
      ⟨⟨![⟨0, 756⟩, ⟨42, 0⟩, ⟨0, 357⟩, ⟨0, 1003⟩, ⟨0, 509⟩], ⟨0, 1490580⟩⟩, [34, 35, 36], [37]⟩,
      ⟨⟨![⟨0, 5876⟩, ⟨0, 2646⟩, ⟨0, 5401⟩, ⟨0, 13039⟩, ⟨0, 9809⟩], ⟨0, 21484260⟩⟩, [38], [39, 40]⟩,
      ⟨⟨![⟨262, 0⟩, ⟨262, 0⟩, ⟨547, 0⟩, ⟨1003, 0⟩, ⟨1003, 0⟩], ⟨1816620, 0⟩⟩, [38, 39, 40], [41, 42, 43, 44, 45, 46]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨70, 0⟩, ⟨0, 329⟩, ⟨0, 177⟩, ⟨0, 481⟩], ⟨0, 521220⟩⟩, [41, 42, 43, 44, 45, 46], [47, 48, 49]⟩,
      ⟨⟨![⟨0, 12012⟩, ⟨1554, 0⟩, ⟨0, 10017⟩, ⟨0, 19175⟩, ⟨0, 14425⟩], ⟨0, 31594500⟩⟩, [47, 48], [49]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 13, 13, 13, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 13, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 15, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 17, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 15, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [20, 20, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [24, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 22, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [17, 17, 17, 18, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [14, 15, 19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [16, 19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [19, 25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [25, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [27, 3, 3, 3, 28, 28, 28, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [30, 30, 30, 31, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [32, 33, 34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [35, 34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [34, 34, 34, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [36, 37, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [38, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [39, 40, 40, 40, 33, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [40, 40, 40, 33, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [14, 15, 41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [16, 41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [41, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], [42, 42, 43, 43, 43, 43, 43, 43, 33, 33, 33], [5, 43, 43, 43, 43, 43, 43, 33, 33, 33], [43, 43, 43, 43, 43, 43, 33, 33, 33], [10, 10, 11, 11, 11, 44, 44, 44], [5, 13, 13, 13, 44, 44, 44], [13, 13, 13, 44, 44, 44], [14, 15, 44, 44, 44], [16, 44, 44, 44], [44, 44, 44], [5, 45], [45], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0213 w150MassD6Chunk0213_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0214 w150MassD6Chunk0214_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0215 w150MassD6Chunk0215_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0216 w150MassD6Chunk0216_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722005001921163640489425095143660870443260145179440363119691869228779170633191784448⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_misc : w150D6Packet0147Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices01 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices02 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices03 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices04 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices05 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices06 : sliceAll w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices_all : sliceLedger w150D6Packet0147Packet.geometry.vertices (fastVertexTest w150D6Packet0147Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_vertices01, w150D6Packet0147_vertices02, w150D6Packet0147_vertices03, w150D6Packet0147_vertices04, w150D6Packet0147_vertices05, w150D6Packet0147_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_vertices_all_standard : sliceLedger w150D6Packet0147Packet.geometry.vertices (w150D6Packet0147Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0147_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes01 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes02 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes03 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes04 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes05 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes06 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes07 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes08 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes09 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes10 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes11 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes12 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes13 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes14 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes15 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes16 : sliceAll w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 45 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_planes_all : sliceLedger w150D6Packet0147Packet.geometry.planes (fun G => G.check w150D6Packet0147Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_planes01, w150D6Packet0147_planes02, w150D6Packet0147_planes03, w150D6Packet0147_planes04, w150D6Packet0147_planes05, w150D6Packet0147_planes06, w150D6Packet0147_planes07, w150D6Packet0147_planes08, w150D6Packet0147_planes09, w150D6Packet0147_planes10, w150D6Packet0147_planes11, w150D6Packet0147_planes12, w150D6Packet0147_planes13, w150D6Packet0147_planes14, w150D6Packet0147_planes15, w150D6Packet0147_planes16] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs01 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs02 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs03 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs04 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs05 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs06 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs07 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs08 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs09 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs10 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs11 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs12 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs13 : sliceAll (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_pairs_all : sliceLedger (List.range w150D6Packet0147Packet.geometry.faces.length) w150D6Packet0147Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_pairs01, w150D6Packet0147_pairs02, w150D6Packet0147_pairs03, w150D6Packet0147_pairs04, w150D6Packet0147_pairs05, w150D6Packet0147_pairs06, w150D6Packet0147_pairs07, w150D6Packet0147_pairs08, w150D6Packet0147_pairs09, w150D6Packet0147_pairs10, w150D6Packet0147_pairs11, w150D6Packet0147_pairs12, w150D6Packet0147_pairs13] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes01 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes02 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes03 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes04 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes05 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes06 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes07 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes08 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes09 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes10 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes11 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes12 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes13 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes14 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes15 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes16 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes17 : sliceAll (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 48 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volumes_all : sliceLedger (List.finRange w150D6Packet0147Packet.masses.length) (w150D6Packet0147Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0147_volumes01, w150D6Packet0147_volumes02, w150D6Packet0147_volumes03, w150D6Packet0147_volumes04, w150D6Packet0147_volumes05, w150D6Packet0147_volumes06, w150D6Packet0147_volumes07, w150D6Packet0147_volumes08, w150D6Packet0147_volumes09, w150D6Packet0147_volumes10, w150D6Packet0147_volumes11, w150D6Packet0147_volumes12, w150D6Packet0147_volumes13, w150D6Packet0147_volumes14, w150D6Packet0147_volumes15, w150D6Packet0147_volumes16, w150D6Packet0147_volumes17] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0147 : List (ChamberPacket 5) := [w150D6Packet0147Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_checked : w150D6Packet0147.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0147_misc w150D6Packet0147_vertices_all_standard w150D6Packet0147_planes_all w150D6Packet0147_pairs_all w150D6Packet0147_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0147_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0147) 32651735040000000000000 508141026000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0148 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3012, 3036, 3408, 3696, 3720, 4728], 6⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722005001921163633749438428356000921776506199199961480227019787199290611604022886400⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0148_fast : w150D6Packet0148.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0148_checked : w150D6Packet0148.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0148_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0148_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0148) 32651735040000000000000 447897600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0149 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7821, 7956, 8289, 8972, 9078, 11884], 15⟩, [⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![524, 524, 524, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![524, 524, 524, 592, 592, 844], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 10, 6, 3, 4, 5], ![0, 10, 6, 7, 4, 5], ![0, 10, 6, 7, 8, 5], ![0, 10, 9, 3, 4, 5], ![0, 10, 11, 7, 4, 5], ![0, 10, 11, 7, 8, 5], ![0, 10, 11, 9, 4, 5], ![0, 10, 11, 12, 8, 5], ![0, 10, 11, 12, 9, 5], ![0, 10, 11, 12, 13, 8]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 63⟩, ⟨0, 29⟩], ⟨0, 129444⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 15828⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 25⟩, ⟨0, 54⟩, ⟨0, 46⟩, ⟨0, 46⟩], ⟨0, 129444⟩⟩, [1, 5], [2, 3, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 6, 9], [3, 7, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22572⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 31656⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 45144⟩⟩, [8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16182, 0⟩⟩, [9, 10], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨13950, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 8928⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨32364, 0⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨51, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨27900, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 1, 6, 6, 6, 6, 6, 6], [4, 1, 6, 6, 6, 6, 6, 6], [1, 6, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7, 7], [4, 8, 9, 9, 9], [8, 9, 9, 9], [10, 10, 10], [11, 12], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0217 w150MassD6Chunk0217_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558722005001921163633749438428356000921776506373424532694710405763593636050357305999360⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0149_fast : w150D6Packet0149.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0149_checked : w150D6Packet0149.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0149_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0149_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0149) 32651735040000000000000 162109228500 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0150 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3292, 3332, 3380, 3416, 3440, 4740], 6⟩, [⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722005001921163418069865091150882564440385677267487305613250383269056201528424005632⟩,
  ⟨⟨⟨![3316, 3332, 3388, 3400, 3424, 4740], 6⟩, [⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558722005001921159967196691695868988847062454538754761080058764298075778620266312105984⟩,
  ⟨⟨⟨![5596, 5612, 5620, 5632, 5656, 7884], 10⟩, [⟨![2814, 2814, 2814, 2814, 2814, 3930], 5⟩, ⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![558, 558, 558, 558, 558, 810], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722005001920276543664302503704197198312083079496847338110326488596717817165665796096⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0150_fast : w150D6Packet0150.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0150_checked : w150D6Packet0150.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0150_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0150_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0150) 32651735040000000000000 1672151040 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0151 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7276, 7468, 7564, 7628, 7756, 12708], 14⟩, [⟨![540, 540, 540, 540, 540, 900], 1⟩, ⟨![2688, 2688, 2688, 2688, 2688, 4560], 5⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 5, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨9180, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 23⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0218 w150MassD6Chunk0218_checked ⟨20, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133656308012723148015736872314242738113871307261746348032⟩,
  ⟨⟨⟨![4961, 5147, 5240, 5734, 5858, 9060], 10⟩, [⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 10⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 22164⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368921316256633804993604053824529663692726630583173384241152⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0151_fast : w150D6Packet0151.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0151_checked : w150D6Packet0151.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0151_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0151_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0151) 32651735040000000000000 279982033920 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0152 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6074, 6350, 6488, 6628, 6812, 10848], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![524, 524, 524, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![528, 528, 528, 558, 558, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨7860, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 10⟩], ⟨0, 11160⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨23580, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨11, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩], ⟨23580, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0219 w150MassD6Chunk0219_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133656307967051221849146156120377587091487462897498456064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0152_fast : w150D6Packet0152.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0152_checked : w150D6Packet0152.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0152_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0152_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0152) 32651735040000000000000 28172448000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0153 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4830, 5010, 5340, 5700, 6060, 9060], 10⟩, [⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 42756⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 42756⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 39408⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 39408⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0220 w150MassD6Chunk0220_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212956145838856086425488787177789687710770608425465483886592⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0153_fast : w150D6Packet0153.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0153_checked : w150D6Packet0153.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0153_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0153_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0153) 32651735040000000000000 611522524800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0154 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5876, 6140, 6320, 6896, 7120, 10848], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 7, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨17, 0⟩], ⟨22320, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0221 w150MassD6Chunk0221_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368921313263478451739914877343383126289779006327823536226304⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0154_fast : w150D6Packet0154.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0154_checked : w150D6Packet0154.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0154_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0154_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0154) 32651735040000000000000 148692672000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0155 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5993, 6347, 6560, 6596, 6868, 10836], 12⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨2232, 0⟩⟩, [0, 5, 7], [1, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5], [0, 5, 5, 5], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0222 w150MassD6Chunk0222_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702133653314811697968159969674973840184143863207547650441216⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0155_fast : w150D6Packet0155.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0155_checked : w150D6Packet0155.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0155_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0155_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0155) 32651735040000000000000 10171008000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0156 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4659, 4857, 5478, 5874, 6072, 9060], 10⟩, [⟨![456, 456, 596, 596, 596, 900], 1⟩, ⟨![456, 456, 592, 592, 592, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨19, 0⟩], ⟨47724, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47724, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47724⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0223 w150MassD6Chunk0223_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451815712176708119305460297661166752005285723051940380672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0156_fast : w150D6Packet0156.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0156_checked : w150D6Packet0156.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0156_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0156_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0156) 32651735040000000000000 866124316800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0157 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5658, 5934, 6444, 6996, 7320, 10848], 12⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 2, 3], ![0, 10, 11, 3, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 13⟩], ⟨0, 23580⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨28044, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨41436, 0⟩⟩, [7], [8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [6, 6], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0224 w150MassD6Chunk0224_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0225 w150MassD6Chunk0225_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451791766933882089792048448488867533146658163122801475584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0157_fast : w150D6Packet0157.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0157_checked : w150D6Packet0157.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0157_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0157_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0157) 32651735040000000000000 254601792000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0158 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5724, 6084, 6336, 7092, 7128, 10836], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 6, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩], ⟨41436, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨4464, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0226 w150MassD6Chunk0226_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513416959191556247404218138614082306112155056065480853815296⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0158_fast : w150D6Packet0158.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0158_checked : w150D6Packet0158.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0158_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0158_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0158) 32651735040000000000000 31562784000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0159 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4857, 5307, 5580, 5604, 5628, 9024], 10⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![513, 513, 558, 558, 558, 900], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![504, 504, 564, 564, 564, 900], 1⟩, ⟨![510, 510, 552, 564, 564, 900], 1⟩, ⟨![507, 507, 558, 558, 570, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 31⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨14, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 4464⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721886430821784622021271846629299242889493632463230945673020006519912945204968030208⟩,
  ⟨⟨⟨![4688, 5068, 5260, 5644, 6280, 9060], 10⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 7, 3, 5], ![0, 1, 8, 2, 4, 6], ![0, 9, 1, 7, 3, 5]], [
      ⟨⟨![⟨20, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47268, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 45036⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 15012⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0227 w150MassD6Chunk0227_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374614689890655833222366550131089566763186729547220127624200192⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0159_fast : w150D6Packet0159.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0159_checked : w150D6Packet0159.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0159_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0159_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0159) 32651735040000000000000 1028231366400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0160 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5700, 6018, 6336, 6876, 7422, 10848], 12⟩, [⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 7, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 9, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 4, 6], ![0, 10, 2, 7, 3, 5], ![0, 10, 11, 2, 4, 6]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨16740, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨2, 0⟩], ⟨29160, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨22320, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0228 w150MassD6Chunk0228_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0229 w150MassD6Chunk0229_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212955379591085653481059608004276112556178799055904392085504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0160_fast : w150D6Packet0160.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0160_checked : w150D6Packet0160.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0160_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0160_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0160) 32651735040000000000000 317727360000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0161 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5780, 6170, 6206, 6950, 7258, 10836], 12⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 3, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 4, 5, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 4], ![0, 10, 2, 3, 7, 5], ![0, 10, 11, 3, 7, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨30, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 42552⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 15⟩], ⟨0, 40320⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2232⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5580, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0230 w150MassD6Chunk0230_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0231 w150MassD6Chunk0231_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368920547015708018795485698169869551135187196958262444425216⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0161_fast : w150D6Packet0161.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0161_checked : w150D6Packet0161.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0161_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0161_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0161) 32651735040000000000000 40684032000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0162 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4928, 5396, 5420, 5444, 5788, 9024], 10⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 8, 4, 5], ![0, 6, 2, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 8976⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 17⟩], ⟨0, 18972⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702132887067041265023730790501460265029552053837986558640128⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0162_fast : w150D6Packet0162.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0162_checked : w150D6Packet0162.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0162_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0162_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0162) 32651735040000000000000 1381017600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0163 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5910, 6348, 7080, 7518, 10836], 12⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 11, 5, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 37740⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨21000, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 16740⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨24900, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0232 w150MassD6Chunk0232_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0233 w150MassD6Chunk0233_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357451025519163449145362869274975292378554848793561709674496⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0163_fast : w150D6Packet0163.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0163_checked : w150D6Packet0163.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0163_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0163_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0163) 32651735040000000000000 65225088000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0164 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4608, 5082, 5130, 6054, 6102, 9024], 10⟩, [⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 23580⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 41436⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 58176⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 12276⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513416192943785814459788959440568730957563246695919762014208⟩,
  ⟨⟨⟨![2772, 3324, 3348, 3360, 3384, 5412], 6⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721886430821784622021271846628532995119060688034051772159444851928103575643876229120⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0164_fast : w150D6Packet0164.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0164_checked : w150D6Packet0164.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0164_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0164_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0164) 32651735040000000000000 4255027200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0165 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4584, 5088, 5112, 6084, 6108, 9024], 10⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 37284⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨8616, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨2232, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721886430821784628757967504301550531701504521423844739558765485831979536193064796160⟩,
  ⟨⟨⟨![2760, 3336, 3348, 3366, 3378, 5412], 6⟩, [⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![468, 552, 552, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558721886430821784622017980837513890583034750749668937071149479380196836415917179011072⟩,
  ⟨⟨⟨![2748, 3345, 3357, 3363, 3375, 5412], 6⟩, [⟨![456, 561, 561, 561, 561, 900], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩, ⟨![468, 558, 558, 558, 558, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0234 w150MassD6Chunk0234_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558721886430821784406338407500308772225698630053511891682052323999872256567088297017344⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0165_fast : w150D6Packet0165.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0165_checked : w150D6Packet0165.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0165_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0165_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0165) 32651735040000000000000 2225491200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0166 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5704, 5936, 6212, 6764, 7736, 10848], 12⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 5, 6, 7, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 5, 6, 7], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 5, 6], ![0, 9, 10, 11, 4, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨17604, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨9432, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0235 w150MassD6Chunk0235_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374614677630691506295255683264313349560713260597307150155382784⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0166_fast : w150D6Packet0166.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0166_checked : w150D6Packet0166.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0166_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0166_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0166) 32651735040000000000000 225379584000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0167 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4837, 4961, 5147, 5519, 6476, 9060], 10⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 8, 2], ![0, 1, 6, 7, 2, 3], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 20⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩], ⟨0, 21960⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0236 w150MassD6Chunk0236_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374639786037633053018311026422006180226377670014581406666063872⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0167_fast : w150D6Packet0167.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0167_checked : w150D6Packet0167.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0167_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0167_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0167) 32651735040000000000000 457245907200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0168 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6704, 6740, 7232, 8120, 8968, 12636], 14⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 4, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 4, 7], ![0, 1, 8, 4, 7, 9], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 4, 7], ![0, 10, 11, 12, 2, 6], ![0, 10, 11, 2, 6, 7], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 6, 5], ![0, 13, 1, 8, 6, 5], ![0, 13, 10, 2, 3, 5], ![0, 13, 10, 2, 6, 5], ![0, 13, 10, 12, 2, 6]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [6, 14], [7, 8, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨13, 0⟩, ⟨240, 0⟩, ⟨253, 0⟩, ⟨0, 0⟩], ⟨377196, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨256, 0⟩, ⟨16, 0⟩, ⟨240, 0⟩, ⟨256, 0⟩, ⟨45, 0⟩], ⟨432132, 0⟩⟩, [6, 7, 8], [10]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 18312⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [7, 14, 15], [8, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨13, 0⟩], ⟨0, 9276⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3], [6, 6, 7, 8, 9, 9, 9, 9, 9, 9], [10, 7, 8, 9, 9, 9, 9, 9, 9], [7, 8, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [6, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0237 w150MassD6Chunk0237_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0238 w150MassD6Chunk0238_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721886430821784628761374212943119626758726370192741228058910082709849142926923268096⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0168_fast : w150D6Packet0168.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0168_checked : w150D6Packet0168.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0168_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0168_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0168) 32651735040000000000000 42755558400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0169 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5848, 5872, 5902, 7174, 7580, 10824], 12⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 9, 7], ![0, 1, 6, 3, 5, 8], ![0, 10, 2, 3, 4, 5], ![0, 11, 1, 2, 4, 5], ![0, 11, 1, 6, 4, 5], ![0, 11, 1, 6, 5, 8], ![0, 11, 10, 2, 4, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨1, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩], ⟨50304, 0⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨16, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨17, 0⟩], ⟨0, 4404⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 3⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 17⟩], ⟨4404, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 31⟩], ⟨0, 36168⟩⟩, [5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩], ⟨42552, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨16, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 2, 2, 2, 2], [3, 3, 3, 1, 2, 2, 2, 2], [4, 5, 1, 2, 2, 2, 2], [6, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0239 w150MassD6Chunk0239_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721886430821784628761271368908287051381091684618831393652348661718247045284975607808⟩,
  ⟨⟨⟨![3136, 3148, 3160, 3172, 3572, 5412], 6⟩, [⟨![528, 528, 528, 528, 588, 900], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 604, 900], 1⟩, ⟨![516, 528, 528, 528, 600, 900], 1⟩, ⟨![524, 524, 524, 536, 592, 900], 1⟩, ⟨![520, 520, 532, 532, 596, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721886430821784622021284702120627102714337912863923725243062556083103925009089822720⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0169_fast : w150D6Packet0169.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0169_checked : w150D6Packet0169.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0169_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0169_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0169) 32651735040000000000000 2846016000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0170 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4596, 4620, 5136, 6048, 6576, 9024], 10⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨24900, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8580⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558721886430821784628761361357438765554836522034496002498758089905085898880584240857088⟩,
  ⟨⟨⟨![3228, 3240, 3270, 4554, 4596, 6312], 7⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0240 w150MassD6Chunk0240_checked ⟨14, by decide⟩],
    161390602950985728260060282036213558721886430821784628761258513403932979458887348922092664351528484094296782942293196800⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0170_fast : w150D6Packet0170.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0170_checked : w150D6Packet0170.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0170_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0170_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0170) 32651735040000000000000 2211494400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0171 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2754, 2772, 2784, 3930, 3948, 5412], 6⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721886430821784628757967504289290567374577410556977963341563012363029623215595978752⟩,
  ⟨⟨⟨![2758, 2764, 2776, 3942, 3948, 5412], 6⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 648, 648, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721886430821784628705311358455011974025618396715142747182115464662755067588440489984⟩,
  ⟨⟨⟨![4206, 4682, 4784, 4835, 4937, 8956], 9⟩, [⟨![912, 1065, 1065, 1065, 1065, 2028], 2⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487376217682986833226461910120238458998702922006528⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0171_fast : w150D6Packet0171.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0171_checked : w150D6Packet0171.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0171_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0171_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0171) 32651735040000000000000 345062575800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0172 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3345, 3566, 3668, 3719, 3872, 7030], 7⟩, [⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428922940738329990919292575784647876272959432687616⟩,
  ⟨⟨⟨![3447, 3532, 3634, 3736, 3787, 7064], 7⟩, [⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434768947287653602592107295772699894517516367560704⟩,
  ⟨⟨⟨![2855, 3076, 3178, 3280, 3348, 5863], 6⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359487374790435294127266660079996783273841160083210240⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0172_fast : w150D6Packet0172.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0172_checked : w150D6Packet0172.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0172_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0172_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0172) 32651735040000000000000 448532826300 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0173 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5390, 5509, 5611, 5917, 6240, 10933], 11⟩, [⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766428921513490637284959490745661192691115416593891328⟩,
  ⟨⟨⟨![6438, 6489, 6591, 7016, 7271, 12995], 13⟩, [⟨![490, 490, 490, 558, 558, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0241 w150MassD6Chunk0241_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434767520039960896632305465649244709359973528764416⟩,
  ⟨⟨⟨![3498, 3532, 3651, 3702, 3753, 7064], 7⟩, [⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434769036490634396713332211315344755709465688276992⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0173_fast : w150D6Packet0173.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0173_checked : w150D6Packet0173.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0173_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0173_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0173) 32651735040000000000000 377227607760 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0174 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4883, 5053, 5359, 5410, 5682, 9613], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346359393838685646116340501624251911866980197809575165952⟩,
  ⟨⟨⟨![7908, 7976, 8316, 8571, 9166, 15663], 16⟩, [⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766335385408701459498194454917576276397472066085847040⟩,
  ⟨⟨⟨![4934, 5036, 5393, 5444, 5648, 9545], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611848329091116760625817416333601281316232033586343051264⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0174_fast : w150D6Packet0174.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0174_checked : w150D6Packet0174.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0174_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0174_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0174) 32651735040000000000000 607244441760 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0175 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5628, 5662, 5679, 5730, 5781, 11120], 11⟩, [⟨![2586, 2586, 2586, 2586, 2586, 5070], 5⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![507, 507, 524, 524, 524, 1014], 1⟩, ⟨![1014, 1014, 1014, 1065, 1065, 2028], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454766434769036839083540115854644243413626936440316231680⟩,
  ⟨⟨⟨![4951, 5121, 5325, 5376, 5716, 9511], 10⟩, [⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317746346335448595859616602928652451952693008352637880436260864⟩,
  ⟨⟨⟨![8483, 8551, 8789, 9044, 9809, 16524], 17⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![490, 490, 524, 524, 592, 980], 1⟩, ⟨![2484, 2484, 2484, 2688, 2892, 4968], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 3, 4, 5], ![0, 6, 7, 1, 4, 5], ![0, 6, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0242 w150MassD6Chunk0242_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771454742390142582671946086345282618357417769912136946941952⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0175_fast : w150D6Packet0175.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0175_checked : w150D6Packet0175.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0175_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0175_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0175) 32651735040000000000000 333524409300 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0176 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5002, 5104, 5359, 5410, 5682, 9443], 10⟩, [⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩, ⟨![2484, 2484, 2688, 2688, 2892, 4764], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317344611824383848290731112405567161302062457604473657204146176⟩,
  ⟨⟨⟨![3042, 3144, 3195, 3280, 3348, 5591], 6⟩, [⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩, ⟨![507, 507, 507, 558, 558, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869214500576991808470656045538495732754740641466002376015256485888⟩,
  ⟨⟨⟨![5223, 5325, 5376, 5410, 5478, 9188], 10⟩, [⟨![2688, 2688, 2688, 2688, 2688, 4560], 5⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 558, 558, 558, 558, 912], 1⟩, ⟨![507, 507, 558, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 558, 558, 912], 1⟩, ⟨![524, 524, 524, 524, 524, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558721827145272095116129227833789331859803902273783588064345454535830859255739370700800⟩,
  ⟨⟨⟨![2787, 3025, 3127, 3178, 3433, 6050], 6⟩, [⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩, ⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0243 w150MassD6Chunk0243_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771847085287384608286069727758243054935653985257862283132928⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0176_fast : w150D6Packet0176.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0176_checked : w150D6Packet0176.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0176_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0176_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0176) 32651735040000000000000 345025251000 = true := by decide +kernel

end Goldbach.DS7.Finite
