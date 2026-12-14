import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data041

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data084 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0476Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9890, 9950, 13624, 13950, 14030, 14156], 21⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![468, 468, 648, 672, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 6, 8, 7], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 10, 3, 6], ![0, 1, 9, 10, 11, 6], ![0, 1, 9, 6, 5, 7], ![0, 1, 9, 6, 8, 7], ![0, 1, 9, 11, 6, 8], ![0, 1, 9, 11, 12, 8], ![0, 1, 9, 13, 8, 7], ![0, 1, 9, 13, 12, 8], ![0, 14, 2, 3, 4, 5], ![0, 14, 2, 3, 6, 5], ![0, 14, 2, 6, 5, 7], ![0, 14, 2, 6, 8, 7], ![0, 14, 15, 6, 5, 7], ![0, 14, 15, 6, 8, 7], ![0, 14, 15, 16, 5, 7], ![0, 14, 15, 2, 8, 7], ![0, 14, 15, 17, 2, 7], ![0, 14, 15, 17, 16, 7], ![0, 18, 9, 6, 5, 7], ![0, 18, 9, 6, 8, 7], ![0, 18, 9, 11, 6, 8], ![0, 18, 9, 11, 12, 8], ![0, 18, 9, 13, 8, 7], ![0, 18, 9, 13, 12, 8], ![0, 18, 19, 11, 6, 8], ![0, 18, 19, 11, 12, 8], ![0, 18, 19, 15, 6, 8], ![0, 18, 15, 6, 5, 7], ![0, 18, 15, 6, 8, 7], ![0, 18, 15, 16, 5, 7], ![0, 20, 1, 2, 8, 7], ![0, 20, 1, 13, 8, 7], ![0, 20, 1, 13, 12, 8], ![0, 20, 15, 2, 8, 7], ![0, 20, 15, 17, 2, 7], ![0, 20, 15, 17, 16, 7], ![0, 20, 18, 13, 8, 7], ![0, 20, 18, 13, 12, 8], ![0, 20, 18, 19, 12, 8], ![0, 20, 18, 19, 15, 8], ![0, 20, 18, 15, 8, 7], ![0, 20, 18, 15, 16, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [0, 14], [1, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [0, 1, 14, 15], [2, 3, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [0, 1, 2, 3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 36, 39, 40, 41], [8, 9, 10, 11, 12, 13, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [21, 22, 23, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨708, 0⟩⟩, [2, 16], [3, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1596, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨5172, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨10, 0⟩], ⟨25044, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [8, 9, 12, 24, 25, 28, 37, 42], [10, 11, 13, 26, 27, 29, 38, 43]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨8796, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨684, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6540, 0⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨3396, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨3396, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨3396, 0⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [22, 40], [23, 41]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨16224, 0⟩⟩, [24, 33], [25, 34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [24, 25, 26, 30], [27, 28, 29, 31]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2940, 0⟩⟩, [24, 25, 26, 27, 28, 29], [30, 31, 32]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 13284⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [30, 31, 32, 44, 45], [33, 34, 35, 46, 47]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 9⟩, ⟨0, 8⟩], ⟨0, 37164⟩⟩, [33, 34], [35]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [36, 37, 38, 42, 43, 44], [39, 40, 41, 45, 46, 47]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2256, 0⟩⟩, [36, 37, 38], [42, 43, 44, 45, 46, 47]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [39, 46], [40, 41, 47]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2256, 0⟩⟩, [42, 43], [44, 45]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 9, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 10, 10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 13, 14, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 13, 14, 14, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 15, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 1, 1, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 6, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 19, 20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 20, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [23, 13, 13, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [13, 13, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [24, 28, 28, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [28, 28, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [13, 25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [25, 25, 25, 26, 26, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [24, 26, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [26, 29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [29, 29, 29, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [23, 30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [30, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27], [3, 3, 31, 31, 31, 32, 32, 32, 32, 32, 32], [13, 31, 31, 31, 32, 32, 32, 32, 32, 32], [31, 31, 31, 32, 32, 32, 32, 32, 32], [33, 33, 3, 3, 3, 3, 3, 3], [22, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [13, 34, 34, 31, 31], [34, 34, 31, 31], [31, 29, 29], [29, 29], [33], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨72, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827010527474622429785321099013955085127606436672569344⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_misc : w150D6Packet0476Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices01 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices02 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices03 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices04 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices05 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices06 : sliceAll w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 20 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices_all : sliceLedger w150D6Packet0476Packet.geometry.vertices (fastVertexTest w150D6Packet0476Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_vertices01, w150D6Packet0476_vertices02, w150D6Packet0476_vertices03, w150D6Packet0476_vertices04, w150D6Packet0476_vertices05, w150D6Packet0476_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_vertices_all_standard : sliceLedger w150D6Packet0476Packet.geometry.vertices (w150D6Packet0476Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0476_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes01 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes02 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes03 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes04 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes05 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes06 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes07 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes08 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes09 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes10 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes11 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes12 : sliceAll w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_planes_all : sliceLedger w150D6Packet0476Packet.geometry.planes (fun G => G.check w150D6Packet0476Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_planes01, w150D6Packet0476_planes02, w150D6Packet0476_planes03, w150D6Packet0476_planes04, w150D6Packet0476_planes05, w150D6Packet0476_planes06, w150D6Packet0476_planes07, w150D6Packet0476_planes08, w150D6Packet0476_planes09, w150D6Packet0476_planes10, w150D6Packet0476_planes11, w150D6Packet0476_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs01 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs02 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs03 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs04 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs05 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs06 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs07 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs08 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs09 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs10 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs11 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 40 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs12 : sliceAll (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 44 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_pairs_all : sliceLedger (List.range w150D6Packet0476Packet.geometry.faces.length) w150D6Packet0476Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_pairs01, w150D6Packet0476_pairs02, w150D6Packet0476_pairs03, w150D6Packet0476_pairs04, w150D6Packet0476_pairs05, w150D6Packet0476_pairs06, w150D6Packet0476_pairs07, w150D6Packet0476_pairs08, w150D6Packet0476_pairs09, w150D6Packet0476_pairs10, w150D6Packet0476_pairs11, w150D6Packet0476_pairs12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes01 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes02 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes03 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes04 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes05 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes06 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes07 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes08 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes09 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes10 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes11 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes12 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes13 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes14 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes15 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes16 : sliceAll (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 45 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volumes_all : sliceLedger (List.finRange w150D6Packet0476Packet.masses.length) (w150D6Packet0476Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0476_volumes01, w150D6Packet0476_volumes02, w150D6Packet0476_volumes03, w150D6Packet0476_volumes04, w150D6Packet0476_volumes05, w150D6Packet0476_volumes06, w150D6Packet0476_volumes07, w150D6Packet0476_volumes08, w150D6Packet0476_volumes09, w150D6Packet0476_volumes10, w150D6Packet0476_volumes11, w150D6Packet0476_volumes12, w150D6Packet0476_volumes13, w150D6Packet0476_volumes14, w150D6Packet0476_volumes15, w150D6Packet0476_volumes16] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0476 : List (ChamberPacket 5) := [w150D6Packet0476Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_checked : w150D6Packet0476.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0476_misc w150D6Packet0476_vertices_all_standard w150D6Packet0476_planes_all w150D6Packet0476_pairs_all w150D6Packet0476_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0476_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0476) 32651735040000000000000 763660800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0477 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6100, 6132, 8548, 8598, 8654, 8768], 13⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 4, 5], ![0, 12, 2, 6, 7, 5], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨12372, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨10392, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11052, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1980⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0805 w150MassD6Chunk0805_checked ⟨83, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827010528232847766535359592068644021410172547381592064⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0477_fast : w150D6Packet0477.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0477_checked : w150D6Packet0477.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0477_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0477_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0477) 32651735040000000000000 89740800 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0478Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9264, 10029, 11271, 13248, 13344, 14844], 20⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 4, 5, 9], ![0, 1, 8, 4, 10, 9], ![0, 1, 6, 7, 5, 9], ![0, 1, 6, 7, 11, 9], ![0, 1, 6, 4, 5, 9], ![0, 1, 6, 4, 10, 9], ![0, 1, 6, 12, 11, 9], ![0, 1, 6, 12, 10, 9], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 8, 3, 5], ![0, 13, 1, 8, 5, 9], ![0, 13, 1, 7, 5, 9], ![0, 13, 1, 7, 11, 9], ![0, 13, 14, 2, 3, 5], ![0, 13, 14, 2, 7, 5], ![0, 13, 14, 15, 3, 5], ![0, 13, 16, 8, 3, 5], ![0, 13, 16, 8, 5, 9], ![0, 13, 16, 15, 3, 5], ![0, 17, 8, 3, 4, 5], ![0, 17, 8, 4, 5, 9], ![0, 17, 8, 4, 10, 9], ![0, 17, 16, 8, 3, 5], ![0, 17, 16, 8, 5, 9], ![0, 17, 16, 15, 3, 5], ![0, 17, 18, 3, 4, 5], ![0, 17, 18, 15, 3, 5], ![0, 19, 2, 3, 4, 5], ![0, 19, 2, 6, 7, 5], ![0, 19, 2, 6, 4, 5], ![0, 19, 14, 2, 3, 5], ![0, 19, 14, 2, 7, 5], ![0, 19, 14, 15, 3, 5], ![0, 19, 18, 3, 4, 5], ![0, 19, 18, 15, 3, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨13, 0⟩], ⟨0, 5328⟩⟩, [0, 3, 4, 5, 32], [1, 2, 6, 7, 8, 9, 10, 11, 33, 34]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 12, 13, 18, 19, 20], [3, 4, 5, 14, 15, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26, 30, 32, 33, 34, 38], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 35, 36, 37, 39]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 32, 33, 34], [24, 25, 26, 27, 28, 29, 30, 31, 38, 39]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨5628, 0⟩⟩, [1, 6, 7, 10, 33], [2, 8, 9, 11, 34]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨5016, 0⟩⟩, [3, 24], [4, 5, 25, 26]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 11⟩], ⟨5016, 0⟩⟩, [4, 25], [5, 26]⟩,
      ⟨⟨![⟨83, 0⟩, ⟨8, 0⟩, ⟨0, 112⟩, ⟨0, 307⟩, ⟨203, 0⟩], ⟨0, 84768⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩], ⟨4104, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 35⟩], ⟨15360, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨81, 0⟩, ⟨16, 0⟩, ⟨0, 88⟩, ⟨0, 189⟩, ⟨117, 0⟩], ⟨0, 47952⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨1212, 0⟩⟩, [12, 14, 15, 18, 35], [13, 16, 17, 19, 36]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 12432⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 35, 36], [20, 21, 22, 23, 37]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 35, 36, 37], [24, 25, 26, 27, 28, 29, 30, 31, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [14, 21, 27], [15, 22, 28]⟩,
      ⟨⟨![⟨169, 0⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨15756, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17604⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [24, 25, 26], [30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [24, 25, 26, 27, 28, 29, 30, 31], [32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 10764⟩⟩, [27, 28, 29], [30, 31]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [9, 6, 6, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [13, 1, 1, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [1, 1, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [19, 13, 13, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [13, 13, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [20, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [13, 16, 1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [16, 1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [1, 1, 1, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [19, 21, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [21, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18], [7, 7, 3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [8, 3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [3, 3, 3, 22, 22, 23, 23, 23, 23, 23, 23, 23, 23], [19, 21, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [21, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [24, 24, 23, 23, 23, 23, 23, 23, 23, 23], [3, 23, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23, 23], [0, 0, 3, 3, 3, 4, 4], [6, 3, 3, 3, 4, 4], [3, 3, 3, 4, 4], [13, 16, 17, 17], [16, 17, 17], [17, 17], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0806 w150MassD6Chunk0806_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0807 w150MassD6Chunk0807_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0808 w150MassD6Chunk0808_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨5, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448238426858843627120191708725930227817005650542592⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_misc : w150D6Packet0478Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices01 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices02 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices03 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices04 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices05 : sliceAll w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices_all : sliceLedger w150D6Packet0478Packet.geometry.vertices (fastVertexTest w150D6Packet0478Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_vertices01, w150D6Packet0478_vertices02, w150D6Packet0478_vertices03, w150D6Packet0478_vertices04, w150D6Packet0478_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_vertices_all_standard : sliceLedger w150D6Packet0478Packet.geometry.vertices (w150D6Packet0478Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0478_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes01 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes02 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes03 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes04 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes05 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes06 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes07 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes08 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes09 : sliceAll w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_planes_all : sliceLedger w150D6Packet0478Packet.geometry.planes (fun G => G.check w150D6Packet0478Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_planes01, w150D6Packet0478_planes02, w150D6Packet0478_planes03, w150D6Packet0478_planes04, w150D6Packet0478_planes05, w150D6Packet0478_planes06, w150D6Packet0478_planes07, w150D6Packet0478_planes08, w150D6Packet0478_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs01 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs02 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs03 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs04 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs05 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs06 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs07 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs08 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs09 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs10 : sliceAll (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_pairs_all : sliceLedger (List.range w150D6Packet0478Packet.geometry.faces.length) w150D6Packet0478Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_pairs01, w150D6Packet0478_pairs02, w150D6Packet0478_pairs03, w150D6Packet0478_pairs04, w150D6Packet0478_pairs05, w150D6Packet0478_pairs06, w150D6Packet0478_pairs07, w150D6Packet0478_pairs08, w150D6Packet0478_pairs09, w150D6Packet0478_pairs10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes01 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes02 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes03 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes04 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes05 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes06 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes07 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes08 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes09 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes10 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes11 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes12 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes13 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes14 : sliceAll (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volumes_all : sliceLedger (List.finRange w150D6Packet0478Packet.masses.length) (w150D6Packet0478Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0478_volumes01, w150D6Packet0478_volumes02, w150D6Packet0478_volumes03, w150D6Packet0478_volumes04, w150D6Packet0478_volumes05, w150D6Packet0478_volumes06, w150D6Packet0478_volumes07, w150D6Packet0478_volumes08, w150D6Packet0478_volumes09, w150D6Packet0478_volumes10, w150D6Packet0478_volumes11, w150D6Packet0478_volumes12, w150D6Packet0478_volumes13, w150D6Packet0478_volumes14] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0478 : List (ChamberPacket 5) := [w150D6Packet0478Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_checked : w150D6Packet0478.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0478_misc w150D6Packet0478_vertices_all_standard w150D6Packet0478_planes_all w150D6Packet0478_pairs_all w150D6Packet0478_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0478_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0478) 32651735040000000000000 257541120000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0479Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8670, 9039, 9777, 11952, 12024, 13338], 18⟩, [⟨![498, 498, 498, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![494, 494, 494, 660, 672, 786], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 1, 3, 11, 9, 8], ![0, 1, 3, 11, 10, 8], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 6, 5, 8], ![0, 1, 12, 6, 10, 8], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 5], ![0, 13, 1, 4, 5, 8], ![0, 13, 1, 4, 9, 8], ![0, 13, 1, 12, 7, 5], ![0, 13, 1, 12, 5, 8], ![0, 13, 14, 4, 5, 8], ![0, 13, 14, 4, 9, 8], ![0, 13, 14, 15, 5, 8], ![0, 13, 16, 12, 7, 5], ![0, 13, 16, 12, 5, 8], ![0, 13, 16, 15, 5, 8], ![0, 17, 12, 7, 6, 5], ![0, 17, 12, 6, 5, 8], ![0, 17, 12, 6, 10, 8], ![0, 17, 16, 12, 7, 5], ![0, 17, 16, 12, 5, 8], ![0, 17, 16, 15, 5, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨5628, 0⟩⟩, [0, 3, 4, 7, 12, 14, 15, 18, 19, 20], [1, 5, 6, 8, 13, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨77, 0⟩, ⟨26, 0⟩], ⟨89892, 0⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8], [2, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨9, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨5616, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 311⟩, ⟨0, 56⟩], ⟨0, 325884⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 15⟩], ⟨0, 16848⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 28⟩], ⟨0, 11220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 96⟩, ⟨8, 0⟩, ⟨0, 44⟩, ⟨0, 231⟩, ⟨0, 78⟩], ⟨0, 269676⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 64⟩, ⟨0, 13⟩], ⟨0, 61776⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 22⟩, ⟨0, 55⟩], ⟨0, 61776⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5628, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨15, 0⟩], ⟨5628, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨5628, 0⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨4, 0⟩, ⟨0, 56⟩, ⟨0, 221⟩, ⟨169, 0⟩], ⟨0, 73164⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [16, 21, 27], [17, 22, 28]⟩,
      ⟨⟨![⟨0, 29⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 39396⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨58, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨78792, 0⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨0, 11220⟩⟩, [25], [26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 7, 7, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 7, 7, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 9, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [10, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 0, 0, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [0, 0, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [18, 14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [19, 20, 0, 0, 0, 16, 16, 16, 16, 16, 16], [20, 0, 0, 0, 16, 16, 16, 16, 16, 16], [0, 0, 0, 16, 16, 16, 16, 16, 16], [18, 21, 16, 16, 16, 16, 16, 16], [21, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [22, 22, 23, 23, 23], [24, 23, 23, 23], [23, 23, 23], [18, 21], [21], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0809 w150MassD6Chunk0809_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0810 w150MassD6Chunk0810_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0811 w150MassD6Chunk0811_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0812 w150MassD6Chunk0812_checked ⟨7, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448237713234997274140409635907974031744624547069952⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_misc : w150D6Packet0479Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices01 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices02 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices03 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices04 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices05 : sliceAll w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices_all : sliceLedger w150D6Packet0479Packet.geometry.vertices (fastVertexTest w150D6Packet0479Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_vertices01, w150D6Packet0479_vertices02, w150D6Packet0479_vertices03, w150D6Packet0479_vertices04, w150D6Packet0479_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_vertices_all_standard : sliceLedger w150D6Packet0479Packet.geometry.vertices (w150D6Packet0479Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0479_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes01 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes02 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes03 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes04 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes05 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes06 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes07 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes08 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes09 : sliceAll w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 24 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_planes_all : sliceLedger w150D6Packet0479Packet.geometry.planes (fun G => G.check w150D6Packet0479Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_planes01, w150D6Packet0479_planes02, w150D6Packet0479_planes03, w150D6Packet0479_planes04, w150D6Packet0479_planes05, w150D6Packet0479_planes06, w150D6Packet0479_planes07, w150D6Packet0479_planes08, w150D6Packet0479_planes09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs01 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs02 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs03 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs04 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs05 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs06 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs07 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs08 : sliceAll (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_pairs_all : sliceLedger (List.range w150D6Packet0479Packet.geometry.faces.length) w150D6Packet0479Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_pairs01, w150D6Packet0479_pairs02, w150D6Packet0479_pairs03, w150D6Packet0479_pairs04, w150D6Packet0479_pairs05, w150D6Packet0479_pairs06, w150D6Packet0479_pairs07, w150D6Packet0479_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes01 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes02 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes03 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes04 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes05 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes06 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes07 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes08 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes09 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes10 : sliceAll (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volumes_all : sliceLedger (List.finRange w150D6Packet0479Packet.masses.length) (w150D6Packet0479Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0479_volumes01, w150D6Packet0479_volumes02, w150D6Packet0479_volumes03, w150D6Packet0479_volumes04, w150D6Packet0479_volumes05, w150D6Packet0479_volumes06, w150D6Packet0479_volumes07, w150D6Packet0479_volumes08, w150D6Packet0479_volumes09, w150D6Packet0479_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0479 : List (ChamberPacket 5) := [w150D6Packet0479Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_checked : w150D6Packet0479.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0479_misc w150D6Packet0479_vertices_all_standard w150D6Packet0479_planes_all w150D6Packet0479_pairs_all w150D6Packet0479_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0479_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0479) 32651735040000000000000 470175840000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0480 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6456, 6528, 8418, 9264, 9336, 10398], 14⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 4], ![0, 1, 2, 9, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 6, 5], ![0, 11, 12, 10, 4, 5], ![0, 11, 1, 7, 4, 5], ![0, 11, 1, 7, 8, 4], ![0, 11, 1, 10, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 3, 6, 5], ![0, 13, 12, 10, 4, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨34, 0⟩, ⟨0, 26⟩], ⟨11256, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 5628⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨13, 0⟩], ⟨0, 11256⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨21, 0⟩, ⟨0, 13⟩], ⟨5328, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [2, 9], [3, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [6, 12], [7, 13]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨12432, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 1212⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5], [1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 5], [6, 7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5], [7, 7, 3, 3, 4, 4, 4, 4, 5, 5, 5], [1, 3, 3, 4, 4, 4, 4, 5, 5, 5], [3, 3, 4, 4, 4, 4, 5, 5, 5], [8, 4, 4, 4, 4, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5], [9, 9, 9, 10, 10, 10], [6, 11, 10, 10, 10], [11, 10, 10, 10], [10, 10, 10], [8, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980437899296408019605577775172748903448238471460334024178902690596910314310735256092672⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0480_fast : w150D6Packet0480.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0480_checked : w150D6Packet0480.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0480_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0480_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0480) 32651735040000000000000 28273536000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0481 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6528, 7188, 8364, 9264, 9336, 9720], 14⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 3, 4, 7, 8], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 9, 7, 8], ![0, 1, 3, 9, 10, 8], ![0, 1, 3, 6, 5, 8], ![0, 1, 3, 6, 10, 8], ![0, 11, 12, 2, 6, 5], ![0, 11, 1, 2, 6, 5], ![0, 11, 1, 6, 5, 8], ![0, 11, 1, 6, 10, 8], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 12, 2, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [0, 2, 3, 4, 12], [1, 5, 6, 7, 13]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨8160, 0⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 12, 13], [8, 9, 10, 11, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩], ⟨0, 8160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨15, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨20436, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩], ⟨0, 5928⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩], ⟨39408, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨19176, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7956, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨23580, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 0, 0, 2, 2, 2, 2, 3, 3, 3], [5, 5, 0, 0, 2, 2, 2, 2, 3, 3, 3], [0, 6, 6, 2, 2, 2, 2, 3, 3, 3], [6, 6, 2, 2, 2, 2, 3, 3, 3], [7, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3], [8, 8, 8, 9, 9, 9], [10, 10, 9, 9, 9], [11, 9, 9, 9], [9, 9, 9], [0, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0813 w150MassD6Chunk0813_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨10, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499571673087088719451782422620295084696729764757504⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0481_fast : w150D6Packet0481.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0481_checked : w150D6Packet0481.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0481_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0481_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0481) 32651735040000000000000 27433728000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0482Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13908, 14574, 15906, 18576, 18696, 19140], 28⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 2, 3, 10, 4, 5], ![0, 2, 3, 10, 11, 5], ![0, 2, 10, 4, 6, 7], ![0, 2, 10, 4, 5, 7], ![0, 2, 10, 12, 6, 7], ![0, 2, 10, 12, 13, 7], ![0, 2, 10, 11, 5, 7], ![0, 2, 10, 11, 13, 7], ![0, 14, 8, 2, 3, 5], ![0, 14, 8, 2, 5, 7], ![0, 14, 8, 9, 5, 7], ![0, 14, 2, 3, 11, 5], ![0, 14, 2, 11, 5, 7], ![0, 14, 2, 11, 13, 7], ![0, 14, 15, 9, 5, 7], ![0, 14, 15, 11, 5, 7], ![0, 14, 15, 11, 13, 7], ![0, 14, 15, 16, 11, 13], ![0, 14, 15, 16, 17, 13], ![0, 14, 18, 2, 3, 11], ![0, 14, 18, 2, 11, 13], ![0, 14, 18, 16, 11, 13], ![0, 14, 18, 16, 17, 13], ![0, 14, 18, 19, 2, 13], ![0, 14, 18, 19, 17, 13], ![0, 20, 2, 3, 10, 11], ![0, 20, 2, 10, 12, 13], ![0, 20, 2, 10, 11, 13], ![0, 20, 18, 2, 3, 11], ![0, 20, 18, 2, 11, 13], ![0, 20, 18, 16, 11, 13], ![0, 20, 18, 16, 17, 13], ![0, 20, 18, 19, 2, 13], ![0, 20, 18, 19, 17, 13], ![0, 20, 21, 2, 12, 13], ![0, 20, 21, 19, 2, 13], ![0, 20, 21, 19, 17, 13]], [
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 6, 7, 31], [1, 2, 8, 9, 10, 11, 12, 13, 32, 33]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨10092, 0⟩⟩, [0, 1, 2, 3, 4, 5], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0, 1, 2, 3, 4, 5], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [3, 14], [4, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [3, 4, 14, 15], [5, 16]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 6⟩, ⟨76, 0⟩], ⟨108756, 0⟩⟩, [6, 8, 9, 10], [7, 11, 12, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨50, 0⟩], ⟨43752, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨0, 312⟩, ⟨0, 312⟩], ⟨276276, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨117, 0⟩, ⟨650, 0⟩], ⟨568776, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨408, 0⟩, ⟨656, 0⟩, ⟨574, 0⟩, ⟨0, 207⟩, ⟨490, 0⟩], ⟨1062564, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 6⟩, ⟨108, 0⟩], ⟨149124, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨8, 0⟩], ⟨8772, 0⟩⟩, [14, 15, 16], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨149124, 0⟩⟩, [14, 15, 16], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], [31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨106, 0⟩, ⟨0, 0⟩, ⟨0, 748⟩, ⟨850, 0⟩], ⟨149124, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩, ⟨50, 0⟩], ⟨8772, 0⟩⟩, [17, 18, 19], [20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨149124, 0⟩⟩, [17, 18, 19], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨848, 0⟩, ⟨742, 0⟩, ⟨0, 90⟩, ⟨1620, 0⟩], ⟨2236860, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨122808, 0⟩⟩, [20], [21, 22]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨149124, 0⟩⟩, [20], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨47, 0⟩, ⟨0, 35⟩], ⟨17544, 0⟩⟩, [20, 21, 22, 23, 24], [25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨315, 0⟩, ⟨315, 0⟩], ⟨921060, 0⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 22], [23, 24]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [23, 27, 36], [24, 28, 37]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨17, 0⟩, ⟨85, 0⟩], ⟨149124, 0⟩⟩, [25, 34], [26, 35]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨8772, 0⟩⟩, [25, 26, 29, 34, 35, 38, 41], [27, 28, 30, 36, 37, 39, 42]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨55, 0⟩], ⟨149124, 0⟩⟩, [25, 26, 34, 35], [29, 30, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨47, 0⟩, ⟨0, 35⟩], ⟨17544, 0⟩⟩, [27, 28, 36, 37], [29, 30, 38, 39]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [31, 32, 33, 40], [34, 35, 36, 37, 38, 39, 41, 42]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [31, 32, 33], [40, 41, 42]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [34, 35, 36, 37, 38, 39], [40, 41, 42]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [5, 11, 11, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [8, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [6, 7, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [21, 19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 19, 19, 19, 19, 20, 20, 20, 20, 20, 20, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [22, 22, 23, 23, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [25, 26, 26, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [26, 26, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [27, 24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [24, 24, 24, 24, 24, 24, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [28, 29, 29, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [29, 29, 30, 30, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [27, 31, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [31, 31, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [29, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [0, 0, 32, 32, 32, 32, 32, 32, 33, 33, 33], [34, 32, 32, 32, 32, 32, 32, 33, 33, 33], [32, 32, 32, 32, 32, 32, 33, 33, 33], [28, 29, 29, 30, 30, 35, 35, 35], [29, 29, 30, 30, 35, 35, 35], [27, 31, 31, 35, 35, 35], [31, 31, 35, 35, 35], [29, 35, 35, 35], [35, 35, 35], [32, 32], [29], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0814 w150MassD6Chunk0814_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0815 w150MassD6Chunk0815_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0816 w150MassD6Chunk0816_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0817 w150MassD6Chunk0817_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨7, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499570959463242366472000349802338888624348661284864⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_misc : w150D6Packet0482Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices01 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices02 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices03 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices04 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices05 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices06 : sliceAll w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 20 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices_all : sliceLedger w150D6Packet0482Packet.geometry.vertices (fastVertexTest w150D6Packet0482Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_vertices01, w150D6Packet0482_vertices02, w150D6Packet0482_vertices03, w150D6Packet0482_vertices04, w150D6Packet0482_vertices05, w150D6Packet0482_vertices06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_vertices_all_standard : sliceLedger w150D6Packet0482Packet.geometry.vertices (w150D6Packet0482Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0482_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes01 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes02 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes03 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes04 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes05 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes06 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes07 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes08 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes09 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes10 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes11 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes12 : sliceAll w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_planes_all : sliceLedger w150D6Packet0482Packet.geometry.planes (fun G => G.check w150D6Packet0482Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_planes01, w150D6Packet0482_planes02, w150D6Packet0482_planes03, w150D6Packet0482_planes04, w150D6Packet0482_planes05, w150D6Packet0482_planes06, w150D6Packet0482_planes07, w150D6Packet0482_planes08, w150D6Packet0482_planes09, w150D6Packet0482_planes10, w150D6Packet0482_planes11, w150D6Packet0482_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs01 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs02 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs03 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs04 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs05 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs06 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs07 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs08 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs09 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 32 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs10 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 36 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs11 : sliceAll (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 40 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_pairs_all : sliceLedger (List.range w150D6Packet0482Packet.geometry.faces.length) w150D6Packet0482Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_pairs01, w150D6Packet0482_pairs02, w150D6Packet0482_pairs03, w150D6Packet0482_pairs04, w150D6Packet0482_pairs05, w150D6Packet0482_pairs06, w150D6Packet0482_pairs07, w150D6Packet0482_pairs08, w150D6Packet0482_pairs09, w150D6Packet0482_pairs10, w150D6Packet0482_pairs11] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes01 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes02 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes03 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes04 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes05 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes06 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes07 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes08 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes09 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes10 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes11 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes12 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes13 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes14 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes15 : sliceAll (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 42 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volumes_all : sliceLedger (List.finRange w150D6Packet0482Packet.masses.length) (w150D6Packet0482Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0482_volumes01, w150D6Packet0482_volumes02, w150D6Packet0482_volumes03, w150D6Packet0482_volumes04, w150D6Packet0482_volumes05, w150D6Packet0482_volumes06, w150D6Packet0482_volumes07, w150D6Packet0482_volumes08, w150D6Packet0482_volumes09, w150D6Packet0482_volumes10, w150D6Packet0482_volumes11, w150D6Packet0482_volumes12, w150D6Packet0482_volumes13, w150D6Packet0482_volumes14, w150D6Packet0482_volumes15] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0482 : List (ChamberPacket 5) := [w150D6Packet0482Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_checked : w150D6Packet0482.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0482_misc w150D6Packet0482_vertices_all_standard w150D6Packet0482_planes_all w150D6Packet0482_pairs_all w150D6Packet0482_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0482_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0482) 32651735040000000000000 188587008000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0483 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4176, 4212, 5796, 5952, 6000, 6264], 9⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 1, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1116, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨11, by decide⟩],
    161390602950985728260058146049113980437899296408019598837788505961243499571717688579116510493404491275171190459370307584⟩,
  ⟨⟨⟨![4576, 5258, 6142, 6616, 6632, 6776], 10⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 90⟩, ⟨0, 0⟩], ⟨0, 112884⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 112884⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨16, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215156201921668539187588598289379862603427959464594993793990656⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0483_fast : w150D6Packet0483.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0483_checked : w150D6Packet0483.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0483_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0483_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0483) 32651735040000000000000 2494310400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0484Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7328, 8344, 9800, 10592, 10688, 10848], 16⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 1, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 4, 7], ![0, 10, 1, 8, 2, 7], ![0, 10, 13, 2, 3, 4], ![0, 10, 13, 2, 4, 7], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 4], ![0, 10, 13, 12, 4, 7], ![0, 10, 13, 12, 14, 7], ![0, 10, 15, 8, 2, 7], ![0, 10, 15, 13, 2, 7], ![0, 10, 15, 13, 14, 7]], [
      ⟨⟨![⟨0, 4⟩, ⟨92, 0⟩, ⟨88, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨130116, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 112884⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 43632⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [5, 8, 9, 10, 17], [6, 7, 11, 12, 13, 14, 15, 16, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [6, 11, 12, 13, 18], [7, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 46⟩], ⟨0, 118284⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 46⟩], ⟨0, 136980⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 43200⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 48⟩, ⟨0, 48⟩], ⟨0, 121656⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨71, 0⟩], ⟨124560, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 70176⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 23⟩], ⟨0, 59472⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 69⟩, ⟨0, 75⟩, ⟨0, 72⟩, ⟨0, 28⟩], ⟨0, 150864⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 6, 6, 6, 6, 6, 6, 10, 10, 10], [9, 6, 6, 6, 6, 6, 6, 10, 10, 10], [6, 6, 6, 6, 6, 6, 10, 10, 10], [11, 12, 12, 7, 7, 13, 13, 13], [12, 12, 7, 7, 13, 13, 13], [7, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [15, 13, 13, 13], [13, 13, 13], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨4, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215168756125139312549116269868226277936260164166476722608275456⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_misc : w150D6Packet0484Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices01 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices02 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices03 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices04 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices_all : sliceLedger w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_vertices01, w150D6Packet0484_vertices02, w150D6Packet0484_vertices03, w150D6Packet0484_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_vertices_all_standard : sliceLedger w150D6Packet0484Packet.geometry.vertices (w150D6Packet0484Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0484_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes01 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes02 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes03 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes04 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes05 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes06 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_planes_all : sliceLedger w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_planes01, w150D6Packet0484_planes02, w150D6Packet0484_planes03, w150D6Packet0484_planes04, w150D6Packet0484_planes05, w150D6Packet0484_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs01 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs02 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs03 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs04 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs05 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_pairs_all : sliceLedger (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_pairs01, w150D6Packet0484_pairs02, w150D6Packet0484_pairs03, w150D6Packet0484_pairs04, w150D6Packet0484_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes01 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes02 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes03 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes04 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes05 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes06 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes07 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volumes_all : sliceLedger (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_volumes01, w150D6Packet0484_volumes02, w150D6Packet0484_volumes03, w150D6Packet0484_volumes04, w150D6Packet0484_volumes05, w150D6Packet0484_volumes06, w150D6Packet0484_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0484 : List (ChamberPacket 5) := [w150D6Packet0484Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_checked : w150D6Packet0484.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0484_misc w150D6Packet0484_vertices_all_standard w150D6Packet0484_planes_all w150D6Packet0484_pairs_all w150D6Packet0484_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0484_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0484) 32651735040000000000000 3347251200 = true := by decide +kernel

end Goldbach.DS7.Finite
