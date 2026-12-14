import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6MassRuleCompute
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6ChambersPacket
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateGeometry.Goldbach.DoubleSieve6Data225Tables
import Conjectures.EmberEdisonNumberTheory.FrontierDs6CertificateD6.Goldbach.DoubleSieve6CompactD6DataBlock5

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve6CompactD6DataBlock14 (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S3Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0], [2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0], [2, 2, 1, 1, 0, 0], [2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 0, 0], [3, 2, 1, 0, 0, 0], [3, 3, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0], [4, 2, 0, 0, 0, 0], [5, 1, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 0], [2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 0], [3, 2, 1, 1, 0, 0], [3, 2, 2, 0, 0, 0], [3, 3, 1, 0, 0, 0], [4, 1, 1, 1, 0, 0], [4, 2, 1, 0, 0, 0], [4, 3, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0], [5, 2, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S3Chunk001_checked :
    ((massRule 6 3).denCheck 120 && momentsD6S3Chunk001.all ((massRule 6 3).checkMoment 120)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S3Chunk002 : List (List ℕ) :=
  [[6, 1, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S3Chunk002_checked :
    ((massRule 6 3).denCheck 120 && momentsD6S3Chunk002.all ((massRule 6 3).checkMoment 120)) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0], [2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk001_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk001.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk002 : List (List ℕ) :=
  [[4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0], [2, 2, 1, 1, 0, 0], [2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 0, 0], [3, 2, 1, 0, 0, 0], [3, 3, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0], [4, 2, 0, 0, 0, 0], [5, 1, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 0], [2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk002_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk002.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk003 : List (List ℕ) :=
  [[3, 2, 1, 1, 0, 0], [3, 2, 2, 0, 0, 0], [3, 3, 1, 0, 0, 0], [4, 1, 1, 1, 0, 0], [4, 2, 1, 0, 0, 0], [4, 3, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0], [5, 2, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1, 0], [2, 2, 2, 2, 0, 0], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 0], [3, 2, 2, 1, 0, 0], [3, 3, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk003_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk003.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk004 : List (List ℕ) :=
  [[3, 3, 2, 0, 0, 0], [4, 1, 1, 1, 1, 0], [4, 2, 1, 1, 0, 0], [4, 2, 2, 0, 0, 0], [4, 3, 1, 0, 0, 0], [4, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0], [5, 2, 1, 0, 0, 0], [5, 3, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0], [6, 2, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1, 0], [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk004_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk004.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk005 : List (List ℕ) :=
  [[3, 2, 2, 2, 0, 0], [3, 3, 1, 1, 1, 0], [3, 3, 2, 1, 0, 0], [3, 3, 3, 0, 0, 0], [4, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 0], [4, 2, 2, 1, 0, 0], [4, 3, 1, 1, 0, 0], [4, 3, 2, 0, 0, 0], [4, 4, 1, 0, 0, 0], [5, 1, 1, 1, 1, 0], [5, 2, 1, 1, 0, 0], [5, 2, 2, 0, 0, 0], [5, 3, 1, 0, 0, 0], [5, 4, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0], [6, 2, 1, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk005_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk005.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S4Chunk006 : List (List ℕ) :=
  [[6, 3, 0, 0, 0, 0], [7, 1, 1, 0, 0, 0], [7, 2, 0, 0, 0, 0], [8, 1, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S4Chunk006_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk006.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk001_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk001.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk002 : List (List ℕ) :=
  [[1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk002_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk002.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk003 : List (List ℕ) :=
  [[2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk003_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk003.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk004 : List (List ℕ) :=
  [[2, 2, 1, 1, 0, 0], [2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 0, 0], [3, 2, 1, 0, 0, 0], [3, 3, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0], [4, 2, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk004_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk004.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk005 : List (List ℕ) :=
  [[5, 1, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 0], [2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 0], [3, 2, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk005_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk005.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk006 : List (List ℕ) :=
  [[3, 2, 2, 0, 0, 0], [3, 3, 1, 0, 0, 0], [4, 1, 1, 1, 0, 0], [4, 2, 1, 0, 0, 0], [4, 3, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0], [5, 2, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk006_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk006.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk007 : List (List ℕ) :=
  [[6, 1, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1, 0], [2, 2, 2, 2, 0, 0], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk007_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk007.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk008 : List (List ℕ) :=
  [[3, 2, 2, 1, 0, 0], [3, 3, 1, 1, 0, 0], [3, 3, 2, 0, 0, 0], [4, 1, 1, 1, 1, 0], [4, 2, 1, 1, 0, 0], [4, 2, 2, 0, 0, 0], [4, 3, 1, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk008_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk008.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk009 : List (List ℕ) :=
  [[4, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0], [5, 2, 1, 0, 0, 0], [5, 3, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0], [6, 2, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk009_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk009.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk010 : List (List ℕ) :=
  [[8, 0, 0, 0, 0, 0], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1, 0], [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1, 0], [3, 2, 2, 2, 0, 0], [3, 3, 1, 1, 1, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk010_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk010.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk011 : List (List ℕ) :=
  [[3, 3, 2, 1, 0, 0], [3, 3, 3, 0, 0, 0], [4, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 0], [4, 2, 2, 1, 0, 0], [4, 3, 1, 1, 0, 0], [4, 3, 2, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk011_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk011.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk012 : List (List ℕ) :=
  [[4, 4, 1, 0, 0, 0], [5, 1, 1, 1, 1, 0], [5, 2, 1, 1, 0, 0], [5, 2, 2, 0, 0, 0], [5, 3, 1, 0, 0, 0], [5, 4, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk012_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk012.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk013 : List (List ℕ) :=
  [[6, 2, 1, 0, 0, 0], [6, 3, 0, 0, 0, 0], [7, 1, 1, 0, 0, 0], [7, 2, 0, 0, 0, 0], [8, 1, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0], [2, 2, 2, 2, 1, 1]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk013_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk013.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk014 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 0], [3, 2, 2, 1, 1, 1], [3, 2, 2, 2, 1, 0], [3, 3, 1, 1, 1, 1], [3, 3, 2, 1, 1, 0], [3, 3, 2, 2, 0, 0], [3, 3, 3, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk014_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk014.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk015 : List (List ℕ) :=
  [[4, 2, 1, 1, 1, 1], [4, 2, 2, 1, 1, 0], [4, 2, 2, 2, 0, 0], [4, 3, 1, 1, 1, 0], [4, 3, 2, 1, 0, 0], [4, 3, 3, 0, 0, 0], [4, 4, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk015_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk015.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk016 : List (List ℕ) :=
  [[4, 4, 2, 0, 0, 0], [5, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1, 0], [5, 2, 2, 1, 0, 0], [5, 3, 1, 1, 0, 0], [5, 3, 2, 0, 0, 0], [5, 4, 1, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk016_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk016.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk017 : List (List ℕ) :=
  [[5, 5, 0, 0, 0, 0], [6, 1, 1, 1, 1, 0], [6, 2, 1, 1, 0, 0], [6, 2, 2, 0, 0, 0], [6, 3, 1, 0, 0, 0], [6, 4, 0, 0, 0, 0], [7, 1, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk017_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk017.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk018 : List (List ℕ) :=
  [[7, 2, 1, 0, 0, 0], [7, 3, 0, 0, 0, 0], [8, 1, 1, 0, 0, 0], [8, 2, 0, 0, 0, 0], [9, 1, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 1]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk018_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk018.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk019 : List (List ℕ) :=
  [[3, 2, 2, 2, 1, 1], [3, 2, 2, 2, 2, 0], [3, 3, 2, 1, 1, 1], [3, 3, 2, 2, 1, 0], [3, 3, 3, 1, 1, 0], [3, 3, 3, 2, 0, 0], [4, 2, 2, 1, 1, 1]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk019_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk019.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk020 : List (List ℕ) :=
  [[4, 2, 2, 2, 1, 0], [4, 3, 1, 1, 1, 1], [4, 3, 2, 1, 1, 0], [4, 3, 2, 2, 0, 0], [4, 3, 3, 1, 0, 0], [4, 4, 1, 1, 1, 0], [4, 4, 2, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk020_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk020.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk021 : List (List ℕ) :=
  [[4, 4, 3, 0, 0, 0], [5, 2, 1, 1, 1, 1], [5, 2, 2, 1, 1, 0], [5, 2, 2, 2, 0, 0], [5, 3, 1, 1, 1, 0], [5, 3, 2, 1, 0, 0], [5, 3, 3, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk021_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk021.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk022 : List (List ℕ) :=
  [[5, 4, 1, 1, 0, 0], [5, 4, 2, 0, 0, 0], [5, 5, 1, 0, 0, 0], [6, 1, 1, 1, 1, 1], [6, 2, 1, 1, 1, 0], [6, 2, 2, 1, 0, 0], [6, 3, 1, 1, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk022_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk022.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk023 : List (List ℕ) :=
  [[6, 3, 2, 0, 0, 0], [6, 4, 1, 0, 0, 0], [6, 5, 0, 0, 0, 0], [7, 1, 1, 1, 1, 0], [7, 2, 1, 1, 0, 0], [7, 2, 2, 0, 0, 0], [7, 3, 1, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk023_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk023.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk024 : List (List ℕ) :=
  [[7, 4, 0, 0, 0, 0], [8, 1, 1, 1, 0, 0], [8, 2, 1, 0, 0, 0], [8, 3, 0, 0, 0, 0], [9, 1, 1, 0, 0, 0], [9, 2, 0, 0, 0, 0], [10, 1, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk024_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk024.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
def momentsD6S5Chunk025 : List (List ℕ) :=
  [[11, 0, 0, 0, 0, 0]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem momentsD6S5Chunk025_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk025.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk001 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9930, 10064, 10131, 10265, 10512, 17498], 19⟩, [⟨![2672, 2672, 2672, 2672, 2672, 4640], 5⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 1, 6, 2, 4, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨9, 0⟩], ⟨0, 37408⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 37408⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨37408, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨37408, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨4, by decide⟩],
    95361243009703930347547161948966123088151305428034308783304912715921107369748571719991296⟩,
  ⟨⟨⟨![10195, 10449, 10576, 11110, 11250, 18420], 20⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 2, 3, 4, 9, 5], ![0, 2, 3, 4, 10, 9], ![0, 2, 3, 11, 10, 9], ![0, 2, 6, 3, 9, 5], ![0, 2, 6, 3, 11, 9], ![0, 2, 6, 9, 7, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 65⟩], ⟨11648, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨0, 11648⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨11648, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨61456, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩], ⟨49808, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨14, by decide⟩],
    95361243009703930347553901935632910748099926509879897100257128136875720129024483357884416⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk001_checked :
    geometryD6Chunk001.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk002 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9318, 9498, 9588, 9936, 10104, 16356], 18⟩, [⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 4, 9, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 2, 7], ![0, 10, 11, 8, 2, 7]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [0, 1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 3440⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 1720⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 1720⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [1, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨24, by decide⟩],
    95361243009703930347547161948966123088151259756108142192588718850770084985904207472099328⟩,
  ⟨⟨⟨![4895, 5237, 5464, 5520, 5632, 9252], 10⟩, [⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨30, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨88, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨116032, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨22, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨35356, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨22, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨22, 0⟩], ⟨47808, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨29, by decide⟩],
    95361243009703930347553902038476945577682148791311781833610388160893764106866775457529856⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk002_checked :
    geometryD6Chunk002.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk003 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4937, 5251, 5436, 5548, 5632, 9196], 10⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11836, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨24288, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨34, by decide⟩],
    95361243009703930347553901935632910745106771156626207923775981599472772504769133509869568⟩,
  ⟨⟨⟨![6138, 6378, 6540, 6624, 6750, 10770], 12⟩, [⟨![538, 538, 552, 552, 566, 854], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 3, 8, 4, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 11, 2, 3], ![0, 9, 1, 2, 7, 5], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 3, 8, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨88, 0⟩], ⟨75200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 25392⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 22144⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 24904⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 9448⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨60, 0⟩], ⟨18896, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨60, 0⟩], ⟨18896, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [3, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨44, by decide⟩],
    95361243009703930347547161948966123085158104402854453016107572313367137361648857624084480⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk003_checked :
    geometryD6Chunk003.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk004 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4818, 5174, 5548, 5604, 5632, 9224], 10⟩, [⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 1, 2, 3, 6]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 111⟩], ⟨0, 98864⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨74, 0⟩], ⟨0, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 49056⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨3, by decide⟩],
    95361243009703930347553902025621441247555469413005598506730259639934998784164361914023936⟩,
  ⟨⟨⟨![4853, 5223, 5520, 5576, 5632, 9196], 10⟩, [⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨60, 0⟩], ⟨0, 21952⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨30, 0⟩], ⟨0, 10976⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨8, by decide⟩],
    95361243009703930347553902025621441223610226586976085094881087340716140156604432775118848⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk004_checked :
    geometryD6Chunk004.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk005 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4895, 5237, 5492, 5604, 5632, 9140], 10⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 4724⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨7728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨13, by decide⟩],
    95361243009703930347553901922777406391034848952290511185046680779295148554506790827458560⟩,
  ⟨⟨⟨![6096, 6364, 6624, 6708, 6750, 10658], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 11, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨30912, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨7728, 0⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨24904, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 9448⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨44, 0⟩], ⟨15456, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨23, by decide⟩],
    95361243009703930347547161936110618731086182198518756277378271493189513411386514941673472⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk005_checked :
    geometryD6Chunk005.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk006 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3740, 4360, 4374, 4402, 4514, 7410], 8⟩, [⟨![1392, 1642, 1642, 1642, 1698, 2784], 3⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨24, by decide⟩],
    95361243009703930347553902038878679322499125927252843177522165236369723045661437597843456⟩,
  ⟨⟨⟨![2826, 3256, 3284, 3312, 3382, 5540], 6⟩, [⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨25, by decide⟩],
    95361243009703930347553902038476944811434378358367352654436874585739172297497214365728768⟩,
  ⟨⟨⟨![2854, 3256, 3270, 3326, 3382, 5512], 6⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨26, by decide⟩],
    95361243009703930347553901935632909978859000723681778744602468024318180695399572418068480⟩,
  ⟨⟨⟨![5094, 5436, 5464, 5520, 5632, 8854], 10⟩, [⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨47344, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 74⟩], ⟨0, 34352⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 17176⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨7728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨31, by decide⟩],
    95361243009703930347547161948966122318910333969910023836934058738212545552279296532283392⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk006_checked :
    geometryD6Chunk006.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk007 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2798, 3256, 3312, 3340, 3382, 5512], 6⟩, [⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨32, by decide⟩],
    95361243009703930347553902025621440457362456154031655915707573765561548347234871683317760⟩,
  ⟨⟨⟨![2826, 3256, 3298, 3354, 3382, 5484], 6⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨33, by decide⟩],
    95361243009703930347553901922777405624787078519346082005873167204140556745137229735657472⟩,
  ⟨⟨⟨![5066, 5436, 5520, 5576, 5632, 8770], 10⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 100592⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 37⟩], ⟨0, 50296⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩], ⟨0, 25392⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨38, by decide⟩],
    95361243009703930347547161936110617964838411765574327098204757918034921602016953849872384⟩,
  ⟨⟨⟨![2812, 3270, 3298, 3368, 3382, 5470], 6⟩, [⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨39, by decide⟩],
    95361243009703930347553898631768290982374994209407716891172157238668825477977503038439424⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk007_checked :
    geometryD6Chunk007.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk008 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5052, 5464, 5520, 5604, 5632, 8728], 10⟩, [⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 29872⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 34352⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨88, 0⟩], ⟨15456, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨44, 0⟩], ⟨7728, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨44, by decide⟩],
    95361243009703930347547158645101503322426327455635961983503747952563190334857227152654336⟩,
  ⟨⟨⟨![5024, 5520, 5576, 5604, 5632, 8644], 10⟩, [⟨![464, 566, 566, 566, 566, 872], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 3, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6496, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 74⟩], ⟨6496, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩, ⟨74, 0⟩], ⟨0, 6496⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨49, by decide⟩],
    95361243009703930347331479071764298204068991334939804938114650797182865755008398270660608⟩,
  ⟨⟨⟨![3256, 3270, 3284, 3312, 3382, 5096], 6⟩, [⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨50, by decide⟩],
    95361243009703930347547161948966110058946007042799156970157841535739076602366319063465984⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk008_checked :
    geometryD6Chunk008.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk009 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3256, 3270, 3312, 3340, 3382, 5040], 6⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨51, by decide⟩],
    95361243009703930347547161936110605704874084838463460231428540715561452652103976381054976⟩,
  ⟨⟨⟨![3256, 3284, 3312, 3354, 3382, 5012], 6⟩, [⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨52, by decide⟩],
    95361243009703930347547158645101491062462000528525095116727530750089721384944249683836928⟩,
  ⟨⟨⟨![3256, 3312, 3340, 3354, 3382, 4956], 6⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk002 massD6Chunk002_checked ⟨53, by decide⟩],
    95361243009703930347331479071764285944104664407828938071338433594709396805095420801843200⟩,
  ⟨⟨⟨![3270, 3284, 3312, 3368, 3382, 4984], 6⟩, [⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨0, by decide⟩],
    95361243009703930347547105988955656783868651569511253281511371302542021110388622528348160⟩,
  ⟨⟨⟨![3270, 3312, 3340, 3368, 3382, 4928], 6⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 552, 552, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨1, by decide⟩],
    95361243009703930347331426415618451665511315448815096236122274147161696530539793646354432⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk009_checked :
    geometryD6Chunk009.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk010 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3284, 3312, 3354, 3368, 3382, 4900], 6⟩, [⟨![552, 552, 566, 566, 566, 798], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨2, by decide⟩],
    95361243009703930343880553242223169771793937517676583509896719661076503252958531534454784⟩,
  ⟨⟨⟨![3312, 3340, 3354, 3368, 3382, 4844], 6⟩, [⟨![566, 566, 566, 566, 566, 770], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![552, 552, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 552, 566, 566, 812], 1⟩, ⟨![552, 552, 552, 552, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨3, by decide⟩],
    95361243009703929460457020853031004980145187146217325596154771223267024192155430888144896⟩,
  ⟨⟨⟨![8574, 9341, 9475, 9542, 9886, 17982], 18⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1392, 1568, 1568, 1568, 1698, 3006], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨79968, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨88, 0⟩], ⟨79968, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 79968⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨8, by decide⟩],
    95361243009696693341976569776664706929215834749202682654425426636253048870491040700694528⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk010_checked :
    geometryD6Chunk010.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk011 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8641, 9274, 9408, 9475, 9886, 18116], 18⟩, [⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1392, 1568, 1568, 1568, 1698, 3006], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨23, 0⟩], ⟨79968, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨93, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 79⟩, ⟨0, 65⟩, ⟨0, 88⟩], ⟨0, 181888⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨13, by decide⟩],
    95361243009696693341976569776689815336157381472258025812118257301917458287765297211375616⟩,
  ⟨⟨⟨![6892, 7112, 7200, 7420, 7464, 14312], 14⟩, [⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨14, by decide⟩],
    95361243009696693341976569776689815336163227478807349423791072021905510306009854146248704⟩,
  ⟨⟨⟨![6785, 7228, 7362, 7496, 7738, 13791], 14⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 8, 9], ![0, 6, 7, 2, 5, 8], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩], ⟨0, 23428⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 21952⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨19, by decide⟩],
    95361243009696693341976569776664706929215833321954989948465624806129593685333497861898240⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk011_checked :
    geometryD6Chunk011.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk012 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8838, 9156, 9308, 9572, 10002, 17924], 18⟩, [⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 7, 2, 3, 4], ![0, 1, 7, 8, 3, 4], ![0, 1, 7, 8, 9, 3], ![0, 7, 8, 10, 11, 4], ![0, 7, 8, 10, 3, 4], ![0, 7, 8, 9, 10, 3], ![0, 7, 10, 2, 3, 4], ![0, 7, 10, 11, 2, 4], ![0, 7, 10, 11, 2, 12], ![0, 10, 2, 3, 4, 5], ![0, 10, 11, 2, 4, 5], ![0, 10, 11, 2, 5, 13], ![0, 10, 11, 2, 13, 12]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 60⟩], ⟨0, 137984⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨30, 0⟩], ⟨31400, 0⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩], ⟨66976, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨23, 0⟩], ⟨79968, 0⟩⟩, [0, 1, 2, 3, 4], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨60, 0⟩], ⟨81088, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨2952, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨1476, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 79⟩], ⟨0, 110880⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨9, 0⟩], ⟨0, 61072⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩], ⟨61072, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨464, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨79, 0⟩], ⟨110880, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩, ⟨79, 0⟩], ⟨110880, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩], ⟨123872, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩], ⟨123872, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩], ⟨23428, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 4, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [7, 8, 9, 9, 9, 10, 10, 10, 10], [8, 9, 9, 9, 10, 10, 10, 10], [9, 9, 9, 10, 10, 10, 10], [11, 11, 10, 10, 10, 10], [12, 10, 10, 10, 10], [10, 10, 10, 10], [13, 13, 13], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨34, by decide⟩],
    95361243009696693341976569776689815336157380045010333106158455471794003102607754372579328⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk012_checked :
    geometryD6Chunk012.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk013 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9972, 10025, 10131, 10741, 10934, 20197], 20⟩, [⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 7, 2, 3, 4, 5], ![0, 7, 8, 11, 2, 4], ![0, 7, 8, 9, 2, 4], ![0, 7, 8, 9, 2, 10], ![0, 7, 11, 2, 4, 5]], [
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨65, 0⟩], ⟨57832, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3136, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨8024, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨59136, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨46, 0⟩], ⟨116032, 0⟩⟩, [2], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨0, 8024⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩], ⟨0, 20424⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨0, 8024⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk003 massD6Chunk003_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨0, by decide⟩],
    95361243009696693341976569776689815336163226051559656717831270191782055120852311307452416⟩,
  ⟨⟨⟨![7908, 8084, 8260, 8436, 8480, 16432], 16⟩, [⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨1, by decide⟩],
    95361243009696693341976569776689815336163227568010330217912296937448155167201803466964992⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk013_checked :
    geometryD6Chunk013.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk014 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8344, 8710, 9011, 9087, 9450, 16598], 17⟩, [⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 10, 8, 9, 3, 4], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 5, 6], ![0, 10, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩], ⟨12452, 0⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨51, 0⟩, ⟨88, 0⟩], ⟨85872, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩], ⟨0, 14112⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨14, 0⟩, ⟨5, 0⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨43904, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [4, 4, 5], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨11, by decide⟩],
    95361243009696693341976569776664706929122297217165812161700588978044677391690147353853952⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk014_checked :
    geometryD6Chunk014.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk015Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10392, 10606, 10971, 11140, 11714, 20777], 21⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 6, 7], ![0, 1, 8, 4, 5, 6], ![0, 1, 8, 4, 6, 7], ![0, 1, 8, 9, 4, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 4, 5, 6], ![0, 10, 2, 4, 6, 7], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 4, 7], ![0, 10, 11, 12, 2, 3], ![0, 10, 13, 3, 4, 5], ![0, 10, 13, 14, 3, 5], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 3], ![0, 15, 8, 4, 5, 6], ![0, 15, 8, 4, 6, 7], ![0, 15, 8, 9, 4, 7], ![0, 15, 11, 9, 4, 7], ![0, 15, 10, 4, 5, 6], ![0, 15, 10, 4, 6, 7], ![0, 15, 10, 11, 4, 7], ![0, 15, 10, 13, 14, 5], ![0, 15, 10, 13, 4, 5], ![0, 15, 10, 13, 11, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨7, 0⟩], ⟨0, 25088⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩], ⟨12452, 0⟩⟩, [1, 3, 7, 16, 20], [2, 4, 8, 17, 21]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [3, 4, 16, 17], [5, 18]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2032⟩⟩, [6, 7, 8, 20, 21], [9, 10, 11, 22]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 56⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 87808⟩⟩, [6, 7, 8], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨30, 0⟩], ⟨47040, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨124992, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 51⟩, ⟨0, 19⟩, ⟨0, 65⟩, ⟨0, 28⟩], ⟨0, 87808⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨7, 0⟩, ⟨0, 9⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨6312, 0⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 22136⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨44, 0⟩], ⟨15760, 0⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 21⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 90944⟩⟩, [16, 17, 18], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 62496⟩⟩, [19], [20, 21, 22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 181888⟩⟩, [20, 21], [23, 24, 25]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 124992⟩⟩, [22], [23, 24, 25]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨181888, 0⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨124992, 0⟩⟩, [23], [25]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨22, 0⟩], ⟨26676, 0⟩⟩, [24], [25]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [4, 5, 17, 18, 18, 18, 18, 18, 18], [5, 17, 18, 18, 18, 18, 18, 18], [17, 18, 18, 18, 18, 18, 18], [19, 19, 19, 19, 19, 19], [4, 7, 20, 20, 20], [7, 20, 20, 20], [21, 21, 21], [22, 23], [24], []],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨37, by decide⟩],
    95361243009696693341976569776689815336063843940221155319393419643709086808964403864535040⟩

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk016 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6500, 6606, 6942, 6995, 7172, 12585], 13⟩, [⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 23428⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨0, by decide⟩],
    95361243009696693341976569776262972418057549648280321638615298327414126643525924121739264⟩,
  ⟨⟨⟨![7952, 8128, 8216, 8392, 8436, 16476], 16⟩, [⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨1, by decide⟩],
    95361243009696693341976569776689815336163227568358779361314819370376224038428778094919680⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk016_checked :
    geometryD6Chunk016.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk017 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9499, 9883, 10004, 10103, 10596, 18315], 19⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 6, 4]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨107824, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨71760, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨11, by decide⟩],
    95361243009696693341976569776664706905177054391136298749851416678825818764130218214948864⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk017_checked :
    geometryD6Chunk017.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk018 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10593, 10779, 10886, 11050, 11728, 20564], 21⟩, [⟨![508, 508, 508, 508, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 11, 1, 4, 5], ![0, 10, 11, 8, 4, 5], ![0, 10, 11, 8, 9, 5], ![0, 10, 11, 12, 1, 4], ![0, 10, 11, 12, 8, 4], ![0, 10, 11, 12, 13, 1], ![0, 10, 7, 3, 4, 5], ![0, 10, 7, 8, 4, 5], ![0, 10, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 768⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 31248⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 49808⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 29⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 45472⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 12], [3, 4, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 18796⟩⟩, [5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2032, 0⟩⟩, [5, 6], [7, 8, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 83⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨33020, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨139, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨132080, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 139⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 132080⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨18288, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 132080⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 6, 6, 6, 7, 7, 7], [7, 7, 8, 8, 8, 9, 9, 9], [10, 11, 11, 11, 9, 9, 9], [11, 11, 11, 9, 9, 9], [12, 13, 9, 9, 9], [14, 9, 9, 9], [9, 9, 9], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨26, by decide⟩],
    95361243009696693341976569776689815312118601114191641907544247344490228181404474725629952⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk018_checked :
    geometryD6Chunk018.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk019 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8634, 8786, 9011, 9087, 9450, 16232], 17⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 14112⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨57648, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨23, 0⟩], ⟨0, 7840⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨63920, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨57648, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨36, by decide⟩],
    95361243009696693341976569776262972394112306822250808226766126028195268015965994982834176⟩,
  ⟨⟨⟨![9274, 9408, 9475, 9676, 9974, 16993], 18⟩, [⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 44⟩], ⟨0, 57832⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨44, 0⟩], ⟨57832, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 14⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 43904⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨41, by decide⟩],
    95361243009696693341976569673418937561536929187565234316931719466774276413868353035173888⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk019_checked :
    geometryD6Chunk019.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk020 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11976, 12110, 12177, 12311, 12660, 21566], 23⟩, [⟨![2672, 2672, 2672, 2672, 2672, 4640], 5⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 107⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 173680⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨88, 0⟩], ⟨173680, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 42⟩, ⟨0, 88⟩], ⟨0, 173680⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨46, by decide⟩],
    95361243009696693341969829686752149901588262433793479409263310180668641270748077149388800⟩,
  ⟨⟨⟨![7528, 8105, 8313, 8417, 8884, 16353], 16⟩, [⟨![1392, 1568, 1568, 1568, 1698, 3006], 3⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 9, 6, 5], ![0, 10, 11, 9, 6, 5]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 15700⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨137984, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 137984⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩], ⟨0, 137984⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨6, by decide⟩],
    95361243009696693341976569776690207655015843139805765548957207781068464396750200061820928⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk020_checked :
    geometryD6Chunk020.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk021 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8683, 8977, 9139, 9470, 9858, 18673], 18⟩, [⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 37⟩, ⟨79, 0⟩], ⟨48688, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨72, 0⟩], ⟨75304, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨7, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩], ⟨53352, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨11, by decide⟩],
    95361243009696693341976569776690207655021689146355089160630022501056516414994756996694016⟩,
  ⟨⟨⟨![5765, 5962, 6188, 6385, 6750, 12150], 12⟩, [⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 3, 9, 6, 4, 5], ![0, 3, 9, 6, 7, 5], ![0, 3, 9, 10, 7, 5], ![0, 3, 8, 9, 10, 7], ![0, 3, 8, 9, 6, 7], ![0, 3, 8, 9, 10, 11]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨45024, 0⟩⟩, [1, 2, 4, 5, 6], [3, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨4784, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨45024, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 3, 3, 3], [4, 3, 3, 3], [3, 3, 3], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨21, by decide⟩],
    95361243009696693341976569776690207655015841712558072842997405950945009211592657223024640⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk021_checked :
    geometryD6Chunk021.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk022 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11756, 11846, 12026, 12814, 13342, 24616], 24⟩, [⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 7, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 12, 13, 1, 8, 9], ![0, 12, 11, 7, 6, 5], ![0, 12, 1, 8, 7, 6], ![0, 12, 1, 8, 7, 9], ![0, 12, 1, 7, 6, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨59136, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨59136, 0⟩⟩, [3, 4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩], ⟨53352, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨79, 0⟩, ⟨42, 0⟩], ⟨141040, 0⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 58⟩], ⟨0, 53352⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 130⟩], ⟨0, 190848⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨0, 46⟩], ⟨0, 59136⟩⟩, [10], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3136, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩, ⟨0, 46⟩], ⟨0, 59136⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4], [6, 6, 6, 7, 7, 7, 7, 7], [8, 9, 7, 7, 7, 7, 7], [9, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7], [10, 11, 11, 11], [12, 12, 12], [5, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨36, by decide⟩],
    95361243009696693341976569776690207655021687719107396454670220670933061229837214157897728⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk022_checked :
    geometryD6Chunk022.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk023 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10200, 10413, 10700, 10950, 11440, 21897], 21⟩, [⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨93, 0⟩, ⟨0, 37⟩, ⟨93, 0⟩, ⟨130, 0⟩], ⟨128656, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 65⟩], ⟨0, 64328⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 93⟩, ⟨0, 130⟩], ⟨0, 128656⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨41, by decide⟩],
    95361243009696693341976569776690207655021689235558069954751247416599161276186706317410304⟩,
  ⟨⟨⟨![4860, 4916, 5216, 5272, 5632, 10104], 10⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 3, 9]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 60⟩], ⟨0, 18896⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨46, by decide⟩],
    95361243009696693341976569776690207654922305607768895056232370122860092917949306714980352⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk023_checked :
    geometryD6Chunk023.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk024 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11246, 11459, 11584, 11834, 12528, 24149], 23⟩, [⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩], ⟨106704, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 102⟩, ⟨79, 0⟩, ⟨79, 0⟩, ⟨116, 0⟩], ⟨106704, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 130⟩, ⟨51, 0⟩, ⟨79, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨79, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨3, by decide⟩],
    95361243009696693341976569776690207655021689235906519098153769849527230147413680945364992⟩,
  ⟨⟨⟨![3006, 3034, 3048, 3076, 3382, 6054], 6⟩, [⟨![508, 508, 508, 508, 566, 1002], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨4, by decide⟩],
    95361243009696693341976569776690207630977062781739381644383197823641234290389377576075264⟩,
  ⟨⟨⟨![8602, 8896, 9058, 9551, 9858, 18835], 18⟩, [⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 23⟩], ⟨52112, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨36656, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨0, 8208⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨0, 8208⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨9, by decide⟩],
    95361243009696693341976569776690207655021780490207422342062408993418521897303210593353728⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk024_checked :
    geometryD6Chunk024.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk025 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9692, 9773, 9935, 10752, 11078, 20770], 20⟩, [⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 65⟩], ⟨0, 57832⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 65⟩], ⟨0, 57832⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 58⟩], ⟨0, 43608⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨21, 0⟩, ⟨65, 0⟩], ⟨57832, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨14, by decide⟩],
    95361243009696693341976569776690207655021779062959729636102607163295066712145667754557440⟩,
  ⟨⟨⟨![10119, 10332, 10619, 11031, 11440, 22059], 21⟩, [⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨21, 0⟩], ⟨77016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 7⟩, ⟨58, 0⟩, ⟨14, 0⟩], ⟨66040, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨72, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩, ⟨21, 0⟩], ⟨80264, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨19, by decide⟩],
    95361243009696693341976569776690207655021780579410403136183633908961166758495159914070016⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk025_checked :
    geometryD6Chunk025.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk026 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11165, 11378, 11503, 11915, 12528, 24311], 23⟩, [⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨33020, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨65, 0⟩, ⟨58, 0⟩, ⟨21, 0⟩], ⟨80264, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨0, 51⟩, ⟨130, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨24, by decide⟩],
    95361243009696693341976569776690207655021780579758852279586156341889235629722134542024704⟩,
  ⟨⟨⟨![5672, 6096, 6304, 6624, 6736, 11768], 12⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 4, 5, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 15700⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 9448⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨21952, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨9, by decide⟩],
    95361243009696693341976569776664706929215787650028823357749430940978571301489133614006272⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk026_checked :
    geometryD6Chunk026.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk027 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5765, 5962, 6188, 6582, 6750, 11953], 12⟩, [⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 4, 5, 9], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 10, 1, 8, 3, 6], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 11, 1, 2, 7]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 120816⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 120816⟩⟩, [0, 1, 7], [2, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 71008⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 71008⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨19, by decide⟩],
    95361243009696693341976569776689815336157334373084166515442261606642980718763390124687360⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk027_checked :
    geometryD6Chunk027.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk028 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7794, 7884, 8064, 8860, 8972, 16026], 16⟩, [⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 7], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 4, 7], ![0, 1, 8, 2, 5, 9], ![0, 10, 11, 2, 5, 9], ![0, 10, 8, 2, 4, 5], ![0, 10, 8, 2, 4, 7], ![0, 10, 8, 2, 5, 9]], [
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨56896, 0⟩⟩, [0, 3, 7], [1, 2, 4, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨9, 0⟩], ⟨0, 56896⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨56896, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨29, by decide⟩],
    95361243009696693341976569776689815336163180379633490127115076326631032737007947059560448⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk028_checked :
    geometryD6Chunk028.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk029 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5765, 6075, 6385, 6582, 6750, 11643], 12⟩, [⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 11, 4, 5, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 4, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨43904, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 14⟩, ⟨0, 5⟩, ⟨0, 14⟩, ⟨9, 0⟩], ⟨0, 7840⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨1528, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩], ⟨0, 14112⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨39, by decide⟩],
    95361243009696693341976569776664706929122251545239645570984395112893655007845783105961984⟩,
  ⟨⟨⟨![5352, 5408, 5768, 6002, 6198, 10872], 11⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 7, 8, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 6, 7, 8]], [
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨7, 0⟩], ⟨0, 25088⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 37⟩, ⟨0, 97⟩], ⟨0, 134928⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩, ⟨60, 0⟩], ⟨94080, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 85120⟩⟩, [5, 6, 7], [8]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [5, 5, 5, 5], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨2, by decide⟩],
    95361243009696693341976569776689815336063798268294988728677225778558064425120039616643072⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk029_checked :
    geometryD6Chunk029.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk030 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5860, 6040, 6422, 6624, 6736, 11518], 12⟩, [⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 37⟩], ⟨0, 30912⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩], ⟨30912, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 37⟩], ⟨3056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨51, 0⟩], ⟨52864, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨12, by decide⟩],
    95361243009696693341976569776262972418057503976354155047899104462263104259681559873847296⟩,
  ⟨⟨⟨![4888, 5216, 5272, 5464, 5632, 9528], 10⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩], ⟨0, 18896⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨17, by decide⟩],
    95361243009696693341976569776664706905177008719210132159135222813674796380285853967056896⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk030_checked :
    geometryD6Chunk030.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk031 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3013, 3041, 3069, 3270, 3382, 5825], 6⟩, [⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨18, by decide⟩],
    95361243009696693341976569776689815312118555442265475316828053479339205797560110477737984⟩,
  ⟨⟨⟨![5962, 6188, 6385, 6582, 6750, 11333], 12⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨16800, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨60, 0⟩], ⟨33008, 0⟩⟩, [1, 2, 7, 8], [3, 9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨16800, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨60, 0⟩], ⟨33008, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨28, by decide⟩],
    95361243009696693341976569776262972394112261150324641636049932163044245632121630734942208⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk031_checked :
    geometryD6Chunk031.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk032 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9144, 9352, 9456, 9936, 10104, 16808], 18⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 3, 4], ![0, 10, 11, 2, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨12452, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 15⟩], ⟨6252, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 56⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩], ⟨0, 25008⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨25008, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨37, 0⟩], ⟨0, 25008⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨38, by decide⟩],
    95361243009696693341976569673418937561536883515639067726215525601623254030023988787281920⟩,
  ⟨⟨⟨![4696, 4902, 5202, 5464, 5632, 10104], 10⟩, [⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4176, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨43, by decide⟩],
    95361243009696693341976569776690207655015796040631906252281212085793986827748292975132672⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk032_checked :
    geometryD6Chunk032.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk033 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8678, 8805, 9059, 9894, 10118, 18246], 18⟩, [⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 10, 11, 3, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 5, 7]], [
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [0, 7], [1, 2, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨0, 9328⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨18288, 0⟩⟩, [1, 3, 8], [2, 4, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨18288, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 0], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨6, by decide⟩],
    95361243009696693341976569776690207655021642047181229863954026805782038845992849910005760⟩,
  ⟨⟨⟨![2826, 2854, 3214, 3270, 3382, 6054], 6⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨7, by decide⟩],
    95361243009696693341976569776690207654922259935842728465516176257709070534104942467088384⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk033_checked :
    geometryD6Chunk033.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk034 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8588, 8706, 8942, 9936, 10104, 18524], 18⟩, [⟨![464, 464, 464, 566, 566, 1076], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 4, 5, 6], ![0, 1, 8, 4, 7, 6], ![0, 1, 8, 9, 5, 6], ![0, 10, 8, 4, 5, 6], ![0, 10, 8, 4, 7, 6], ![0, 10, 8, 9, 5, 6], ![0, 10, 11, 9, 5, 6]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 51⟩], ⟨0, 49808⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 51⟩], ⟨0, 69296⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩], ⟨0, 69296⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨19488, 0⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 19488⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 19488⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [4, 5, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [4, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨17, by decide⟩],
    95361243009696693341976569776690207655021733391033563045386413298144044328301303506665472⟩,
  ⟨⟨⟨![8013, 8226, 8726, 8888, 9204, 18143], 17⟩, [⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 501, 501, 566, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1392, 1392, 1568, 1568, 1568, 3312], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 51⟩], ⟨0, 35880⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 37⟩], ⟨60320, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨60320, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨60320, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨22, by decide⟩],
    95361243009696693341976569776690207655021780580804199711010668216892542468839893503049728⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk034_checked :
    geometryD6Chunk034.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk035 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9059, 9272, 9610, 9772, 10292, 20395], 19⟩, [⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![464, 464, 501, 501, 566, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1392, 1392, 1568, 1568, 1568, 3312], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨33020, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨181, 0⟩, ⟨93, 0⟩], ⟨264160, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨130, 0⟩, ⟨167, 0⟩, ⟨93, 0⟩], ⟨264160, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨130, 0⟩, ⟨0, 0⟩, ⟨130, 0⟩, ⟨167, 0⟩, ⟨93, 0⟩], ⟨264160, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨27, by decide⟩],
    95361243009696693341976569776690207655021780581152648854413190649820611340066868131004416⟩,
  ⟨⟨⟨![4696, 5052, 5436, 5492, 5632, 9692], 10⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩], ⟨0, 23680⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨26128, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨26128, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨32, by decide⟩],
    95361243009696693341976569776664706926129096191985956394503248575490707383590433257947136⟩,
  ⟨⟨⟨![2826, 2854, 3256, 3284, 3382, 5998], 6⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨33, by decide⟩],
    95361243009696693341976569776689815333070642915041299552196079241155116800864689768628224⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk035_checked :
    geometryD6Chunk035.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk036 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5779, 6033, 6540, 6624, 6750, 11474], 12⟩, [⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 7, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 3, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 14⟩], ⟨0, 21952⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨7, 0⟩], ⟨6008, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 9936⟩⟩, [1, 3, 7], [2, 4, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨14, 0⟩], ⟨12016, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 88⟩], ⟨0, 59744⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨44, 0⟩], ⟨29872, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨3, by decide⟩],
    95361243009696693341976569776262972415064348623100465871417957924860156635426210025832448⟩,
  ⟨⟨⟨![2840, 3214, 3256, 3284, 3382, 5624], 6⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨4, by decide⟩],
    95361243009696693341976569776664706902183853365956442982654076276271848756030504119042048⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk036_checked :
    geometryD6Chunk036.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk037 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4902, 5202, 5436, 5492, 5632, 9336], 10⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 46⟩, ⟨28, 0⟩, ⟨0, 97⟩], ⟨0, 73856⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 46⟩, ⟨28, 0⟩, ⟨0, 9⟩], ⟨0, 24048⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 24048⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨9, by decide⟩],
    95361243009696693341976569776262972391119105797070952459568785625641298007866280886927360⟩,
  ⟨⟨⟨![2798, 2826, 3256, 3284, 3382, 6054], 6⟩, [⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![478, 478, 538, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨10, by decide⟩],
    95361243009696693341976569776690207651929104582589039289035029720306122909849592619073536⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk037_checked :
    geometryD6Chunk037.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk038 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5709, 5991, 6624, 6708, 6750, 11418], 12⟩, [⟨![464, 464, 566, 566, 566, 974], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 6, 7, 5], ![0, 10, 1, 8, 7, 5], ![0, 10, 1, 8, 9, 5], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨6496, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨7, 0⟩], ⟨31400, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨24904, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨62800, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨14, 0⟩], ⟨49808, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [2, 2, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨20, by decide⟩],
    95361243009696693341976569763407468060992426418764769132688657104682532685163867343421440⟩,
  ⟨⟨⟨![8470, 8801, 9014, 9176, 9798, 19541], 18⟩, [⟨![464, 508, 508, 508, 508, 1104], 1⟩, ⟨![1392, 1466, 1466, 1466, 1698, 3312], 3⟩, ⟨![464, 464, 501, 501, 566, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1392, 1392, 1568, 1568, 1568, 3312], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨29, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨46476, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨116, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨28, 0⟩], ⟨185904, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 116⟩, ⟨0, 28⟩], ⟨0, 185904⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨28, 0⟩], ⟨132080, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨25, by decide⟩],
    95361243009696693341976569776690207655021780581158093351514738231096714819663791105507328⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk038_checked :
    geometryD6Chunk038.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk039 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3740, 4346, 4360, 4388, 4514, 7452], 8⟩, [⟨![1392, 1642, 1642, 1642, 1698, 2784], 3⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨26, by decide⟩],
    95361243009696693341976569776664706135936082933012013803480562701117256946660943027240960⟩,
  ⟨⟨⟨![10075, 10193, 10406, 10568, 11292, 23066], 21⟩, [⟨![2496, 2496, 2496, 2496, 2496, 5520], 5⟩, ⟨![965, 965, 965, 965, 1132, 2208], 2⟩, ⟨![464, 464, 501, 501, 566, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![1392, 1466, 1466, 1466, 1698, 3312], 3⟩, ⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 3312], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![464, 508, 508, 508, 508, 1104], 1⟩, ⟨![508, 508, 508, 508, 508, 1060], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨167, 0⟩, ⟨167, 0⟩, ⟨167, 0⟩, ⟨79, 0⟩], ⟨289536, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨232, 0⟩, ⟨102, 0⟩, ⟨167, 0⟩, ⟨79, 0⟩], ⟨289536, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨232, 0⟩, ⟨116, 0⟩, ⟨153, 0⟩, ⟨79, 0⟩], ⟨289536, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨116, 0⟩, ⟨116, 0⟩, ⟨116, 0⟩, ⟨153, 0⟩, ⟨79, 0⟩], ⟨289536, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨31, by decide⟩],
    95361243009696693341976569776690207655021780581158433301574660223331209968319457803632640⟩,
  ⟨⟨⟨![9029, 9147, 9360, 9522, 10116, 21226], 19⟩, [⟨![464, 464, 464, 464, 464, 1280], 1⟩, ⟨![464, 464, 464, 464, 566, 1178], 1⟩, ⟨![464, 464, 501, 501, 566, 1104], 1⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![965, 965, 965, 965, 1132, 2208], 2⟩, ⟨![1392, 1466, 1466, 1466, 1698, 3312], 3⟩, ⟨![1392, 1392, 1568, 1568, 1568, 3312], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![2496, 2496, 2496, 2496, 2496, 5520], 5⟩, ⟨![464, 508, 508, 508, 508, 1104], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩], ⟨77488, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨116, 0⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 37⟩], ⟨77488, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨116, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨77488, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨116, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨0, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk011 massD6Chunk011_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨0, by decide⟩],
    95361243009693074839187903645583221061740259084038007980729892676377993688362728275574784⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk039_checked :
    geometryD6Chunk039.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
def geometryD6Chunk040 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5734, 5780, 5803, 5849, 6272, 10162], 11⟩, [⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨1, by decide⟩],
    95361242991177196069576570681194765486761240171511111236802422469607893928482470977601536⟩,
  ⟨⟨⟨![11292, 11458, 11541, 12182, 12581, 20146], 22⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 3, 8, 4, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 6, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 2, 6, 5], ![0, 9, 1, 8, 4, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩], ⟨49808, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨0, 11648⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 61456⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 48438⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨23, 0⟩], ⟨48438, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨61456, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨11, by decide⟩],
    95361242991177196069583310667861553146709861253356699553754637890562506687758382615494656⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem geometryD6Chunk040_checked :
    geometryD6Chunk040.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
