import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry
import Conjectures.EmberEdisonNumberTheory.FrontierDs7CertificateD6.Goldbach.DoubleSieve7Witness150D6Data033

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Witness150D6Data070 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0294Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9118, 9196, 9280, 12162, 12636, 16008], 19⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 9, 5], ![0, 1, 6, 7, 9, 5], ![0, 1, 6, 7, 10, 9], ![0, 1, 6, 11, 8, 9], ![0, 1, 6, 11, 10, 9], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 8, 4, 5], ![0, 1, 12, 8, 9, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 8, 4, 5], ![0, 15, 12, 8, 9, 5], ![0, 15, 14, 3, 4, 5], ![0, 13, 6, 8, 4, 5], ![0, 13, 6, 8, 9, 5], ![0, 13, 6, 7, 9, 5], ![0, 13, 6, 7, 10, 9], ![0, 13, 6, 11, 8, 9], ![0, 13, 6, 11, 10, 9], ![0, 13, 15, 8, 4, 5], ![0, 13, 15, 8, 9, 5], ![0, 13, 15, 14, 4, 5], ![0, 13, 16, 11, 8, 9], ![0, 13, 16, 11, 10, 9], ![0, 13, 16, 15, 8, 9], ![0, 13, 16, 17, 10, 9], ![0, 13, 16, 17, 15, 9], ![0, 13, 16, 17, 15, 18]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 12], [1, 2, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 9, 16], [3, 4, 5, 6, 7, 8, 10, 11, 17, 18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨2, 0⟩], ⟨0, 2040⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 74460⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 1⟩], ⟨0, 7380⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 5940⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨17, 0⟩], ⟨16500, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 5940⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 17⟩], ⟨0, 16500⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 13⟩], ⟨0, 3300⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5280, 0⟩⟩, [7, 24, 29], [8, 25, 30]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [10, 17], [11, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩], ⟨0, 7140⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4020⟩⟩, [12, 13, 14, 15], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 59⟩, ⟨55, 0⟩], ⟨0, 31620⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 2⟩], ⟨0, 69240⟩⟩, [16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 66⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 65700⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨17, 0⟩], ⟨70980, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 65700⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 55⟩, ⟨0, 17⟩], ⟨0, 70980⟩⟩, [20, 21, 22, 23, 24, 25, 29, 30], [26, 27, 28, 31]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [20, 21, 22, 23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 13⟩], ⟨0, 49620⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨17, 0⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨59, 0⟩, ⟨21, 0⟩], ⟨81780, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 2⟩], ⟨0, 8040⟩⟩, [29, 30], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [31], [32, 33, 34]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 51⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [32], [33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4020⟩⟩, [32], [34]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 59⟩, ⟨0, 21⟩], ⟨0, 81780⟩⟩, [33], [34]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [6, 15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [1, 1, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [14, 18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [18, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19], [20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 24, 24, 24], [25, 26, 26, 23, 23, 23, 24, 24, 24, 24, 24, 24], [26, 26, 23, 23, 23, 24, 24, 24, 24, 24, 24], [13, 23, 23, 23, 24, 24, 24, 24, 24, 24], [23, 23, 23, 24, 24, 24, 24, 24, 24], [27, 28, 29, 29, 29, 29, 29, 29], [28, 29, 29, 29, 29, 29, 29], [29, 29, 29, 29, 29, 29], [13, 23, 30, 30, 30], [23, 30, 30, 30], [31, 31, 31], [32, 33], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0485 w150MassD6Chunk0485_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0486 w150MassD6Chunk0486_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0487 w150MassD6Chunk0487_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347744549230967751561662302076128012055958084671607983730649544813161566361123553280⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_misc : w150D6Packet0294Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices01 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices02 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices03 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices04 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices05 : sliceAll w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 16 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices_all : sliceLedger w150D6Packet0294Packet.geometry.vertices (fastVertexTest w150D6Packet0294Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_vertices01, w150D6Packet0294_vertices02, w150D6Packet0294_vertices03, w150D6Packet0294_vertices04, w150D6Packet0294_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_vertices_all_standard : sliceLedger w150D6Packet0294Packet.geometry.vertices (w150D6Packet0294Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0294_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes01 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes02 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes03 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes04 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes05 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes06 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes07 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes08 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes09 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes10 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes11 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes12 : sliceAll w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_planes_all : sliceLedger w150D6Packet0294Packet.geometry.planes (fun G => G.check w150D6Packet0294Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_planes01, w150D6Packet0294_planes02, w150D6Packet0294_planes03, w150D6Packet0294_planes04, w150D6Packet0294_planes05, w150D6Packet0294_planes06, w150D6Packet0294_planes07, w150D6Packet0294_planes08, w150D6Packet0294_planes09, w150D6Packet0294_planes10, w150D6Packet0294_planes11, w150D6Packet0294_planes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs01 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs02 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs03 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs04 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs05 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs06 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs07 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs08 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 28 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs09 : sliceAll (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 32 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_pairs_all : sliceLedger (List.range w150D6Packet0294Packet.geometry.faces.length) w150D6Packet0294Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_pairs01, w150D6Packet0294_pairs02, w150D6Packet0294_pairs03, w150D6Packet0294_pairs04, w150D6Packet0294_pairs05, w150D6Packet0294_pairs06, w150D6Packet0294_pairs07, w150D6Packet0294_pairs08, w150D6Packet0294_pairs09] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes01 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes02 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes03 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes04 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes05 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes06 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes07 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes08 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes09 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes10 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes11 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes12 : sliceAll (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volumes_all : sliceLedger (List.finRange w150D6Packet0294Packet.masses.length) (w150D6Packet0294Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0294_volumes01, w150D6Packet0294_volumes02, w150D6Packet0294_volumes03, w150D6Packet0294_volumes04, w150D6Packet0294_volumes05, w150D6Packet0294_volumes06, w150D6Packet0294_volumes07, w150D6Packet0294_volumes08, w150D6Packet0294_volumes09, w150D6Packet0294_volumes10, w150D6Packet0294_volumes11, w150D6Packet0294_volumes12] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0294 : List (ChamberPacket 5) := [w150D6Packet0294Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_checked : w150D6Packet0294.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0294_misc w150D6Packet0294_vertices_all_standard w150D6Packet0294_planes_all w150D6Packet0294_pairs_all w150D6Packet0294_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0294_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0294) 32651735040000000000000 32211302400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0295 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5796, 6174, 6930, 7956, 10836], 12⟩, [⟨![456, 528, 528, 528, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 6, 5, 7], ![0, 9, 10, 5, 7, 11]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩], ⟨28296, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 9432⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 39516⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6384, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [0, 0, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0488 w150MassD6Chunk0488_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨4, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611821610097833118993195175431933960518388844979702878087151616⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0295_fast : w150D6Packet0295.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0295_checked : w150D6Packet0295.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0295_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0295_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0295) 32651735040000000000000 46357401600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0296 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5664, 5856, 6144, 6720, 7968, 10848], 12⟩, [⟨![510, 510, 510, 510, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![468, 524, 524, 524, 660, 900], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 5, 7, 9], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 6, 4], ![0, 10, 1, 8, 6, 4], ![0, 10, 11, 8, 6, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 17340⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34680, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34680, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 45900⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 6, 7], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0489 w150MassD6Chunk0489_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0490 w150MassD6Chunk0490_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611846718504774665716250518589626791184053254396977134597832704⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0296_fast : w150D6Packet0296.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0296_checked : w150D6Packet0296.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0296_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0296_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0296) 32651735040000000000000 192213388800 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0297 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4596, 4620, 5100, 6036, 6624, 9024], 10⟩, [⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![468, 468, 552, 552, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 50304⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 61524⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611419875586768371424309684908848669867758294231538654855036928⟩,
  ⟨⟨⟨![2760, 2772, 2778, 3906, 3972, 5412], 6⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347625978131588739833508575840754192993789624110999014263306337302629441012907376640⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0297_fast : w150D6Packet0297.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0297_checked : w150D6Packet0297.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0297_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0297_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0297) 32651735040000000000000 2211494400 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0298 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5622, 5822, 6122, 6722, 8016, 10896], 12⟩, [⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 10, 11, 6, 3], ![0, 9, 10, 1, 2, 3], ![0, 9, 10, 1, 6, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [0, 4], [1, 2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [1, 5], [2, 3, 6]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 32448⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34272, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11424, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [0, 0, 4, 4, 4], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0491 w150MassD6Chunk0491_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0492 w150MassD6Chunk0492_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨2, by decide⟩],
    161390602950985728260060282036149901347625978131588739833611847110823633127383798258326465741663204260505962037448278016⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0298_fast : w150D6Packet0298.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0298_checked : w150D6Packet0298.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0298_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0298_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0298) 32651735040000000000000 216129254400 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0299 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4572, 4596, 5112, 6072, 6624, 9024], 10⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![462, 462, 558, 558, 660, 900], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10500⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 32220⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨13680, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨7, by decide⟩],
    161390602950985728260060282036149901347625978131588739833598564371232696449219973988170119369047580670281276312172625920⟩,
  ⟨⟨⟨![2748, 2760, 2778, 3930, 3972, 5412], 6⟩, [⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347625978131588739833495720336400121071585288414260284962486159678679178670224965632⟩,
  ⟨⟨⟨![2742, 2760, 2772, 3942, 3972, 5412], 6⟩, [⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347625978131588739830204711221757708987275350049145583952520687947412018943527747584⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0299_fast : w150D6Packet0299.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0299_checked : w150D6Packet0299.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0299_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0299_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0299) 32651735040000000000000 2295475200 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0300 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2746, 2752, 2764, 3954, 3972, 5412], 6⟩, [⟨![460, 460, 460, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 462, 462, 660, 660, 900], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347625978131588739777548565387479115638316336207310367793073140247137463316372258816⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0300_fast : w150D6Packet0300.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0300_checked : w150D6Packet0300.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0300_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0300_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0300) 32651735040000000000000 9331200 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0301Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8403, 8599, 8893, 9481, 11988, 17436], 18⟩, [⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩, ⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨16596, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3300⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨71328, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 11424⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨66, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨71328, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨22, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨13440, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 11424⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3348, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨13248, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 11, 11, 2, 2], [11, 11, 2, 2], [2, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0493 w150MassD6Chunk0493_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0494 w150MassD6Chunk0494_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0495 w150MassD6Chunk0495_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0496 w150MassD6Chunk0496_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347566692581899233941554978766499184918562924026177657772875001977493910515072630784⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_misc : w150D6Packet0301Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices01 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices02 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices03 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices04 : sliceAll w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices_all : sliceLedger w150D6Packet0301Packet.geometry.vertices (fastVertexTest w150D6Packet0301Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_vertices01, w150D6Packet0301_vertices02, w150D6Packet0301_vertices03, w150D6Packet0301_vertices04] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_vertices_all_standard : sliceLedger w150D6Packet0301Packet.geometry.vertices (w150D6Packet0301Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0301_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes01 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes02 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes03 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes04 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes05 : sliceAll w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 12 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_planes_all : sliceLedger w150D6Packet0301Packet.geometry.planes (fun G => G.check w150D6Packet0301Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_planes01, w150D6Packet0301_planes02, w150D6Packet0301_planes03, w150D6Packet0301_planes04, w150D6Packet0301_planes05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs01 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs02 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs03 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs04 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs05 : sliceAll (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_pairs_all : sliceLedger (List.range w150D6Packet0301Packet.geometry.faces.length) w150D6Packet0301Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_pairs01, w150D6Packet0301_pairs02, w150D6Packet0301_pairs03, w150D6Packet0301_pairs04, w150D6Packet0301_pairs05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes01 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes02 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes03 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes04 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes05 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes06 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes07 : sliceAll (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volumes_all : sliceLedger (List.finRange w150D6Packet0301Packet.masses.length) (w150D6Packet0301Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0301_volumes01, w150D6Packet0301_volumes02, w150D6Packet0301_volumes03, w150D6Packet0301_volumes04, w150D6Packet0301_volumes05, w150D6Packet0301_volumes06, w150D6Packet0301_volumes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0301 : List (ChamberPacket 5) := [w150D6Packet0301Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_checked : w150D6Packet0301.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0301_misc w150D6Packet0301_vertices_all_standard w150D6Packet0301_planes_all w150D6Packet0301_pairs_all w150D6Packet0301_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0301_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0301) 32651735040000000000000 1635950358000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0302 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5568, 5632, 5728, 5920, 7992, 12360], 12⟩, [⟨![456, 456, 456, 456, 660, 1116], 1⟩, ⟨![456, 456, 456, 456, 672, 1104], 1⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3300⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0497 w150MassD6Chunk0497_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347537049807054480995526544594336960814152486910103253788480900835987884753884807168⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0302_fast : w150D6Packet0302.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0302_checked : w150D6Packet0302.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0302_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0302_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0302) 32651735040000000000000 96298275600 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0303 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7572, 9024, 9576, 9852, 10776, 10800], 16⟩, [⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 11, 9, 7, 5]], [
      ⟨⟨![⟨0, 48⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩], ⟨0, 134928⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 45⟩], ⟨0, 134928⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 44976⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 83256⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 92⟩], ⟨0, 166512⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 48⟩, ⟨0, 92⟩], ⟨0, 166512⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0498 w150MassD6Chunk0498_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072661325749482143655435559467515755245791194040756585538712894044561278665354821763072⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0303_fast : w150D6Packet0303.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0303_checked : w150D6Packet0303.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0303_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0303_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0303) 32651735040000000000000 37385856000 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0304 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8242, 8488, 8980, 10314, 10776, 10800], 16⟩, [⟨![532, 532, 532, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 11, 9, 4, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 9, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨147600, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨118704, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 118704⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39128⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 41⟩, ⟨0, 82⟩], ⟨0, 147600⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨39, 0⟩, ⟨82, 0⟩], ⟨146280, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0499 w150MassD6Chunk0499_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072661325749482143871062476658886595012700645373887248568275860039035726257353719283712⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0304_fast : w150D6Packet0304.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0304_checked : w150D6Packet0304.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0304_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0304_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0304) 32651735040000000000000 26497152000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0305Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8830, 9644, 10720, 11342, 12120, 12144], 18⟩, [⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 12, 13, 3], ![0, 10, 11, 12, 3, 4], ![0, 10, 11, 3, 4, 5], ![0, 10, 14, 15, 2, 3], ![0, 10, 14, 15, 13, 3], ![0, 10, 14, 2, 3, 4], ![0, 10, 14, 2, 6, 4], ![0, 10, 14, 12, 13, 3], ![0, 10, 14, 12, 3, 4], ![0, 16, 17, 1, 2, 3], ![0, 16, 17, 15, 2, 3], ![0, 16, 17, 15, 13, 3], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 6, 4], ![0, 16, 1, 8, 6, 4], ![0, 16, 14, 15, 2, 3], ![0, 16, 14, 15, 13, 3], ![0, 16, 14, 2, 3, 4], ![0, 16, 14, 2, 6, 4], ![0, 16, 14, 12, 13, 3], ![0, 16, 14, 12, 3, 4]], [
      ⟨⟨![⟨42, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨44, 0⟩, ⟨73, 0⟩], ⟨129168, 0⟩⟩, [0, 21], [1, 2, 22]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨14, 0⟩], ⟨49464, 0⟩⟩, [0, 1, 2, 21, 22], [3, 4, 5, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 18, 21, 22, 23], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 44⟩, ⟨0, 73⟩], ⟨0, 129168⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 44⟩, ⟨0, 28⟩], ⟨0, 98928⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨90, 0⟩, ⟨90, 0⟩, ⟨139, 0⟩, ⟨180, 0⟩], ⟨376860, 0⟩⟩, [6, 14, 26], [7, 8, 15, 27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8, 12, 14, 15, 19, 24, 26, 27], [9, 10, 11, 13, 16, 17, 20, 25, 28, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 60060⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133812, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 92⟩, ⟨0, 88⟩, ⟨0, 139⟩, ⟨0, 180⟩], ⟨0, 376860⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨12936, 0⟩⟩, [9, 16, 28], [10, 17, 29]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨25872, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨165396, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨60060, 0⟩⟩, [12, 13, 24, 25], [14, 15, 26, 27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 92⟩], ⟨0, 165396⟩⟩, [12, 13, 24, 25], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 133812⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [2, 2, 16, 16, 16, 17, 17, 17, 17, 17, 17], [7, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [0, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [7, 14, 14, 15, 15], [14, 14, 15, 15], [6, 7, 7], [7, 7], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476652442235026914750322553446496861004109727666274304⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_misc : w150D6Packet0305Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices01 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices02 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices03 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices04 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices05 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices_all : sliceLedger w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_vertices01, w150D6Packet0305_vertices02, w150D6Packet0305_vertices03, w150D6Packet0305_vertices04, w150D6Packet0305_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_vertices_all_standard : sliceLedger w150D6Packet0305Packet.geometry.vertices (w150D6Packet0305Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0305_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes01 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes02 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes03 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes04 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes05 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes06 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_planes_all : sliceLedger w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_planes01, w150D6Packet0305_planes02, w150D6Packet0305_planes03, w150D6Packet0305_planes04, w150D6Packet0305_planes05, w150D6Packet0305_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs01 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs02 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs03 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs04 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs05 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs06 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs07 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs08 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_pairs_all : sliceLedger (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_pairs01, w150D6Packet0305_pairs02, w150D6Packet0305_pairs03, w150D6Packet0305_pairs04, w150D6Packet0305_pairs05, w150D6Packet0305_pairs06, w150D6Packet0305_pairs07, w150D6Packet0305_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes01 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes02 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes03 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes04 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes05 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes06 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes07 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes08 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes09 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes10 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volumes_all : sliceLedger (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_volumes01, w150D6Packet0305_volumes02, w150D6Packet0305_volumes03, w150D6Packet0305_volumes04, w150D6Packet0305_volumes05, w150D6Packet0305_volumes06, w150D6Packet0305_volumes07, w150D6Packet0305_volumes08, w150D6Packet0305_volumes09, w150D6Packet0305_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0305 : List (ChamberPacket 5) := [w150D6Packet0305Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_checked : w150D6Packet0305.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0305_misc w150D6Packet0305_vertices_all_standard w150D6Packet0305_planes_all w150D6Packet0305_pairs_all w150D6Packet0305_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0305_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0305) 32651735040000000000000 16180416000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0306 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5940, 6408, 7104, 7572, 8076, 8100], 12⟩, [⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 11, 7, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5]], [
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨38484, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨44, 0⟩, ⟨0, 1⟩], ⟨46728, 0⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨1, 0⟩], ⟨0, 46728⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨0, 43⟩], ⟨0, 76080⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 44⟩, ⟨0, 44⟩], ⟨0, 76968⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨76080, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476655365238301576556158960777476667342480905940762624⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0306_fast : w150D6Packet0306.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0306_checked : w150D6Packet0306.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0306_fast

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0306_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0306) 32651735040000000000000 2180160000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0307Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8990, 9580, 10592, 11374, 12120, 12144], 18⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 11, 6, 7, 5], ![0, 10, 11, 6, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 14, 7, 5], ![0, 10, 11, 14, 13, 5], ![0, 10, 15, 9, 7, 5], ![0, 10, 15, 14, 7, 5], ![0, 10, 15, 14, 13, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 6, 7, 5], ![0, 16, 2, 6, 4, 5], ![0, 16, 17, 3, 4, 5], ![0, 16, 17, 12, 4, 5], ![0, 16, 17, 12, 13, 5], ![0, 16, 11, 6, 7, 5], ![0, 16, 11, 6, 4, 5], ![0, 16, 11, 12, 4, 5], ![0, 16, 11, 12, 13, 5], ![0, 16, 11, 14, 7, 5], ![0, 16, 11, 14, 13, 5]], [
      ⟨⟨![⟨41, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨152568, 0⟩⟩, [0, 18], [1, 2, 19, 20]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩], ⟨122328, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15], [9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 86⟩], ⟨0, 152568⟩⟩, [1, 4, 7, 9, 19, 24], [2, 5, 8, 10, 20, 25]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩], ⟨0, 122328⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 115356⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [9, 10, 13, 16, 18, 19, 20, 24, 25, 28], [11, 12, 14, 17, 21, 22, 23, 26, 27, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [9, 10, 24, 25], [13, 14, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨115356, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [11, 22, 26], [12, 23, 27]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [11, 12, 26, 27], [13, 14, 28, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 8, 8, 8, 13, 13, 13, 13, 13, 13], [4, 8, 8, 8, 13, 13, 13, 13, 13, 13], [8, 8, 8, 13, 13, 13, 13, 13, 13], [14, 14, 15, 15, 15, 15, 15, 15], [11, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [4, 8, 8, 9, 9], [8, 8, 9, 9], [11, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476655364524677730203179178704658711146408524837289984⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_misc : w150D6Packet0307Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices01 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices02 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices03 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices04 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices05 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices_all : sliceLedger w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_vertices01, w150D6Packet0307_vertices02, w150D6Packet0307_vertices03, w150D6Packet0307_vertices04, w150D6Packet0307_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_vertices_all_standard : sliceLedger w150D6Packet0307Packet.geometry.vertices (w150D6Packet0307Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0307_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes01 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes02 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes03 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes04 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes05 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes06 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 15 1 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_planes_all : sliceLedger w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_planes01, w150D6Packet0307_planes02, w150D6Packet0307_planes03, w150D6Packet0307_planes04, w150D6Packet0307_planes05, w150D6Packet0307_planes06] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs01 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs02 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs03 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs04 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs05 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs06 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs07 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs08 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_pairs_all : sliceLedger (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_pairs01, w150D6Packet0307_pairs02, w150D6Packet0307_pairs03, w150D6Packet0307_pairs04, w150D6Packet0307_pairs05, w150D6Packet0307_pairs06, w150D6Packet0307_pairs07, w150D6Packet0307_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes01 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes02 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes03 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes04 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes05 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes06 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes07 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes08 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes09 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes10 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volumes_all : sliceLedger (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_volumes01, w150D6Packet0307_volumes02, w150D6Packet0307_volumes03, w150D6Packet0307_volumes04, w150D6Packet0307_volumes05, w150D6Packet0307_volumes06, w150D6Packet0307_volumes07, w150D6Packet0307_volumes08, w150D6Packet0307_volumes09, w150D6Packet0307_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0307 : List (ChamberPacket 5) := [w150D6Packet0307Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_checked : w150D6Packet0307.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0307_misc w150D6Packet0307_vertices_all_standard w150D6Packet0307_planes_all w150D6Packet0307_pairs_all w150D6Packet0307_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0307_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0307) 32651735040000000000000 14305536000 = true := by decide +kernel

end Goldbach.DS7.Finite

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0308Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9134, 9326, 11010, 11066, 12120, 12144], 18⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 7, 8, 5, 10], ![0, 1, 7, 4, 5, 10], ![0, 1, 7, 4, 11, 10], ![0, 1, 12, 9, 6, 4], ![0, 1, 12, 9, 7, 4], ![0, 1, 12, 7, 4, 11], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 3, 6, 4], ![0, 13, 1, 4, 5, 10], ![0, 13, 1, 4, 11, 10], ![0, 13, 1, 12, 6, 4], ![0, 13, 1, 12, 4, 11], ![0, 13, 14, 1, 11, 10], ![0, 13, 14, 1, 12, 11], ![0, 13, 14, 15, 12, 11], ![0, 13, 16, 12, 6, 4], ![0, 13, 16, 12, 4, 11], ![0, 13, 16, 15, 12, 11], ![0, 17, 12, 9, 6, 4], ![0, 17, 12, 9, 7, 4], ![0, 17, 12, 7, 4, 11], ![0, 17, 16, 12, 6, 4], ![0, 17, 16, 12, 4, 11], ![0, 17, 16, 15, 12, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [0, 12], [1, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 4, 9, 24], [2, 3, 5, 10, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10, 12, 13, 16, 21, 24, 25, 27], [6, 7, 8, 11, 14, 15, 17, 22, 26, 28]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 30⟩, ⟨0, 31⟩, ⟨0, 46⟩, ⟨0, 77⟩], ⟨0, 137484⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25, 26], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨28116, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 8⟩, ⟨14, 0⟩], ⟨8748, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 12744⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 22⟩, ⟨0, 14⟩], ⟨0, 49464⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨16, 0⟩, ⟨38, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨53784, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 44⟩, ⟨0, 73⟩], ⟨0, 129168⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 141⟩, ⟨0, 94⟩, ⟨0, 96⟩, ⟨0, 143⟩, ⟨0, 188⟩], ⟨0, 393492⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [12, 13, 14, 15, 16, 17, 21, 22, 27, 28], [18, 19, 20, 23, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 62292⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨132696, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 139⟩, ⟨0, 180⟩], ⟨0, 376860⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨42, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 10956⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 24⟩, ⟨0, 0⟩], ⟨0, 26988⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨164280, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [11, 10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [1, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6], [0, 3, 3, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [3, 3, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 17, 17, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [17, 17, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [3, 13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [13, 13, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15], [18, 19, 20, 20, 20, 15, 15, 15, 15, 15, 15], [19, 20, 20, 20, 15, 15, 15, 15, 15, 15], [20, 20, 20, 15, 15, 15, 15, 15, 15], [3, 13, 15, 15, 15, 15, 15, 15], [13, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [1, 3, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 13], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0507 w150MassD6Chunk0507_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0508 w150MassD6Chunk0508_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨5, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582935064303888402024096998960411667726528465554374656⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_misc : w150D6Packet0308Packet.miscTest witness150Geometry = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices01 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices02 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices03 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices04 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices05 : sliceAll w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 16 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices_all : sliceLedger w150D6Packet0308Packet.geometry.vertices (fastVertexTest w150D6Packet0308Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_vertices01, w150D6Packet0308_vertices02, w150D6Packet0308_vertices03, w150D6Packet0308_vertices04, w150D6Packet0308_vertices05] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_vertices_all_standard : sliceLedger w150D6Packet0308Packet.geometry.vertices (w150D6Packet0308Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0308_vertices_all

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes01 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes02 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes03 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes04 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes05 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes06 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes07 : sliceAll w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_planes_all : sliceLedger w150D6Packet0308Packet.geometry.planes (fun G => G.check w150D6Packet0308Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_planes01, w150D6Packet0308_planes02, w150D6Packet0308_planes03, w150D6Packet0308_planes04, w150D6Packet0308_planes05, w150D6Packet0308_planes06, w150D6Packet0308_planes07] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs01 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 0 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs02 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 4 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs03 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 8 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs04 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 12 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs05 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 16 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs06 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 20 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs07 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 24 4 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs08 : sliceAll (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 28 2 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_pairs_all : sliceLedger (List.range w150D6Packet0308Packet.geometry.faces.length) w150D6Packet0308Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_pairs01, w150D6Packet0308_pairs02, w150D6Packet0308_pairs03, w150D6Packet0308_pairs04, w150D6Packet0308_pairs05, w150D6Packet0308_pairs06, w150D6Packet0308_pairs07, w150D6Packet0308_pairs08] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes01 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes02 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes03 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes04 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes05 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes06 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes07 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes08 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes09 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes10 : sliceAll (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volumes_all : sliceLedger (List.finRange w150D6Packet0308Packet.masses.length) (w150D6Packet0308Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0308_volumes01, w150D6Packet0308_volumes02, w150D6Packet0308_volumes03, w150D6Packet0308_volumes04, w150D6Packet0308_volumes05, w150D6Packet0308_volumes06, w150D6Packet0308_volumes07, w150D6Packet0308_volumes08, w150D6Packet0308_volumes09, w150D6Packet0308_volumes10] <;> decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
def w150D6Packet0308 : List (ChamberPacket 5) := [w150D6Packet0308Packet]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_checked : w150D6Packet0308.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0308_misc w150D6Packet0308_vertices_all_standard w150D6Packet0308_planes_all w150D6Packet0308_pairs_all w150D6Packet0308_volumes_all, rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem w150D6Packet0308_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0308) 32651735040000000000000 1715788800 = true := by decide +kernel

end Goldbach.DS7.Finite
