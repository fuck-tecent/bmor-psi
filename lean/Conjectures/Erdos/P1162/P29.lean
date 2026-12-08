import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P13
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Conjectures.Erdos.P1162.P21
import Conjectures.Erdos.P1162.P22
import Conjectures.Erdos.P1162.P25
import Conjectures.Erdos.P1162.P26
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M233
namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead0 : HeadCertificate 47 := .low []


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead1 : HeadCertificate 47 := .low []


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead2 : HeadCertificate 47 := .low [(1, 105)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead3 : HeadCertificate 47 := .low [(1, 102)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead4 : HeadCertificate 47 := .low [(1, 90)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead5 : HeadCertificate 47 := .low [(1, 85)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead6 : HeadCertificate 47 := .low [(2, 60)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead7 : HeadCertificate 47 := .low [(2, 51)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_0 :
    (regularHead0.check regularRows 0 = true) ∧
    (regularHead1.check regularRows 1 = true) ∧
    (regularHead2.check regularRows 2 = true) ∧
    (regularHead3.check regularRows 3 = true) ∧
    (regularHead4.check regularRows 4 = true) ∧
    (regularHead5.check regularRows 5 = true) ∧
    (regularHead6.check regularRows 6 = true) ∧
    (regularHead7.check regularRows 7 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead0_checked : regularHead0.check regularRows 0 = true := dk_b233_0.1
abbrev regularHead1_checked : regularHead1.check regularRows 1 = true := dk_b233_0.2.1
abbrev regularHead2_checked : regularHead2.check regularRows 2 = true := dk_b233_0.2.2.1
abbrev regularHead3_checked : regularHead3.check regularRows 3 = true := dk_b233_0.2.2.2.1
abbrev regularHead4_checked : regularHead4.check regularRows 4 = true := dk_b233_0.2.2.2.2.1
abbrev regularHead5_checked : regularHead5.check regularRows 5 = true := dk_b233_0.2.2.2.2.2.1
abbrev regularHead6_checked : regularHead6.check regularRows 6 = true := dk_b233_0.2.2.2.2.2.2.1
abbrev regularHead7_checked : regularHead7.check regularRows 7 = true := dk_b233_0.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead8 : HeadCertificate 47 := .low [(4, 15)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead9 : HeadCertificate 47 := .low [(1, 90)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead10 : HeadCertificate 47 := .low [(1, 85)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead11 : HeadCertificate 47 := .low [(1, 90)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead12 : HeadCertificate 47 := .low [(1, 85)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead13 : HeadCertificate 47 := .low [(1, 102)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead14 : HeadCertificate 47 := .low [(1, 85)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead15 : HeadCertificate 47 := .low [(2, 51)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_1 :
    (regularHead8.check regularRows 8 = true) ∧
    (regularHead9.check regularRows 9 = true) ∧
    (regularHead10.check regularRows 10 = true) ∧
    (regularHead11.check regularRows 11 = true) ∧
    (regularHead12.check regularRows 12 = true) ∧
    (regularHead13.check regularRows 13 = true) ∧
    (regularHead14.check regularRows 14 = true) ∧
    (regularHead15.check regularRows 15 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead8_checked : regularHead8.check regularRows 8 = true := dk_b233_1.1
abbrev regularHead9_checked : regularHead9.check regularRows 9 = true := dk_b233_1.2.1
abbrev regularHead10_checked : regularHead10.check regularRows 10 = true := dk_b233_1.2.2.1
abbrev regularHead11_checked : regularHead11.check regularRows 11 = true := dk_b233_1.2.2.2.1
abbrev regularHead12_checked : regularHead12.check regularRows 12 = true := dk_b233_1.2.2.2.2.1
abbrev regularHead13_checked : regularHead13.check regularRows 13 = true := dk_b233_1.2.2.2.2.2.1
abbrev regularHead14_checked : regularHead14.check regularRows 14 = true := dk_b233_1.2.2.2.2.2.2.1
abbrev regularHead15_checked : regularHead15.check regularRows 15 = true := dk_b233_1.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead16 : HeadCertificate 47 := .low [(1, 30), (1, 75), (2, 30)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead17 : HeadCertificate 47 := .low [(1, 29), (1, 71), (2, 29)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead18 : HeadCertificate 47 := .low [(1, 27), (1, 78), (2, 27)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead19 : HeadCertificate 47 := .low [(1, 24), (1, 66), (2, 24)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead20 : HeadCertificate 47 := .low [(1, 23), (1, 77), (2, 23)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead21 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 20)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead22 : HeadCertificate 47 := .low [(1, 18), (1, 72), (2, 18)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead23 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 17)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_2 :
    (regularHead16.check regularRows 16 = true) ∧
    (regularHead17.check regularRows 17 = true) ∧
    (regularHead18.check regularRows 18 = true) ∧
    (regularHead19.check regularRows 19 = true) ∧
    (regularHead20.check regularRows 20 = true) ∧
    (regularHead21.check regularRows 21 = true) ∧
    (regularHead22.check regularRows 22 = true) ∧
    (regularHead23.check regularRows 23 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead16_checked : regularHead16.check regularRows 16 = true := dk_b233_2.1
abbrev regularHead17_checked : regularHead17.check regularRows 17 = true := dk_b233_2.2.1
abbrev regularHead18_checked : regularHead18.check regularRows 18 = true := dk_b233_2.2.2.1
abbrev regularHead19_checked : regularHead19.check regularRows 19 = true := dk_b233_2.2.2.2.1
abbrev regularHead20_checked : regularHead20.check regularRows 20 = true := dk_b233_2.2.2.2.2.1
abbrev regularHead21_checked : regularHead21.check regularRows 21 = true := dk_b233_2.2.2.2.2.2.1
abbrev regularHead22_checked : regularHead22.check regularRows 22 = true := dk_b233_2.2.2.2.2.2.2.1
abbrev regularHead23_checked : regularHead23.check regularRows 23 = true := dk_b233_2.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead24 : HeadCertificate 47 := .low [(1, 54), (1, 85), (4, 54)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead25 : HeadCertificate 47 := .low [(1, 53), (1, 83), (4, 53)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead26 : HeadCertificate 47 := .low [(1, 86), (2, 86), (4, 86)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead27 : HeadCertificate 47 := .high [3, 5, 17] [
  ⟨31, [0, 7], [⟨1, 23, 5⟩, ⟨2, 23, 3⟩, ⟨3, 23, 3⟩, ⟨4, 23, 3⟩, ⟨5, 23, 3⟩, ⟨6, 23, 5⟩]⟩,
  ⟨32, [0, 6], [⟨1, 20, 5⟩, ⟨2, 20, 3⟩, ⟨3, 20, 3⟩, ⟨4, 20, 3⟩, ⟨5, 20, 3⟩, ⟨7, 20, 5⟩]⟩,
  ⟨33, [0, 5], [⟨1, 18, 5⟩, ⟨2, 18, 3⟩, ⟨3, 18, 3⟩, ⟨4, 18, 5⟩, ⟨6, 18, 3⟩, ⟨7, 18, 3⟩]⟩,
  ⟨34, [0, 4], [⟨1, 17, 5⟩, ⟨2, 17, 3⟩, ⟨3, 17, 3⟩, ⟨5, 17, 5⟩, ⟨6, 17, 3⟩, ⟨7, 17, 3⟩]⟩,
  ⟨35, [0, 3], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨36, [0, 2], [⟨1, 5, 17⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨37, [0, 1], [⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨38, [0], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨3, 18, 3⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨39, [0], [⟨1, 6, 17⟩, ⟨2, 6, 17⟩, ⟨3, 17, 3⟩, ⟨4, 6, 3⟩, ⟨5, 6, 3⟩, ⟨6, 6, 3⟩, ⟨7, 6, 3⟩]⟩,
  ⟨40, [0], [⟨1, 5, 17⟩, ⟨2, 18, 3⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨41, [0], [⟨1, 5, 17⟩, ⟨2, 17, 3⟩, ⟨3, 5, 17⟩, ⟨4, 5, 3⟩, ⟨5, 5, 3⟩, ⟨6, 5, 3⟩, ⟨7, 5, 3⟩]⟩,
  ⟨42, [0], [⟨1, 20, 5⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨43, [0], [⟨1, 17, 5⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨44, [0], [⟨1, 5, 17⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨45, [0], [⟨1, 5, 17⟩, ⟨2, 3, 17⟩, ⟨3, 3, 17⟩, ⟨4, 3, 5⟩, ⟨5, 3, 5⟩, ⟨6, 3, 5⟩, ⟨7, 3, 5⟩]⟩,
  ⟨46, [0], [⟨1, 1, 5⟩, ⟨2, 1, 3⟩, ⟨3, 1, 3⟩, ⟨4, 1, 3⟩, ⟨5, 1, 3⟩, ⟨6, 1, 3⟩, ⟨7, 1, 3⟩]⟩]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead28 : HeadCertificate 47 := .low [(1, 6), (1, 96), (4, 6)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead29 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 5)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead30 : HeadCertificate 47 := .low [(2, 3), (2, 48), (4, 3)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead31 : HeadCertificate 47 := .low [(1, 23), (1, 66), (2, 23)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_3 :
    (regularHead24.check regularRows 24 = true) ∧
    (regularHead25.check regularRows 25 = true) ∧
    (regularHead26.check regularRows 26 = true) ∧
    (regularHead27.check regularRows 27 = true) ∧
    (regularHead28.check regularRows 28 = true) ∧
    (regularHead29.check regularRows 29 = true) ∧
    (regularHead30.check regularRows 30 = true) ∧
    (regularHead31.check regularRows 31 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead24_checked : regularHead24.check regularRows 24 = true := dk_b233_3.1
abbrev regularHead25_checked : regularHead25.check regularRows 25 = true := dk_b233_3.2.1
abbrev regularHead26_checked : regularHead26.check regularRows 26 = true := dk_b233_3.2.2.1
abbrev regularHead27_checked : regularHead27.check regularRows 27 = true := dk_b233_3.2.2.2.1
abbrev regularHead28_checked : regularHead28.check regularRows 28 = true := dk_b233_3.2.2.2.2.1
abbrev regularHead29_checked : regularHead29.check regularRows 29 = true := dk_b233_3.2.2.2.2.2.1
abbrev regularHead30_checked : regularHead30.check regularRows 30 = true := dk_b233_3.2.2.2.2.2.2.1
abbrev regularHead31_checked : regularHead31.check regularRows 31 = true := dk_b233_3.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead32 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 20)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead33 : HeadCertificate 47 := .low [(1, 18), (1, 71), (2, 18)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead34 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 17)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead35 : HeadCertificate 47 := .low [(1, 6), (1, 83), (4, 6)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead36 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 5)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead37 : HeadCertificate 47 := .low [(1, 85), (2, 3), (4, 3)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead38 : HeadCertificate 47 := .low [(1, 6), (1, 18), (1, 65), (2, 18)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead39 : HeadCertificate 47 := .low [(1, 6), (1, 17), (1, 66), (2, 17)]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_4 :
    (regularHead32.check regularRows 32 = true) ∧
    (regularHead33.check regularRows 33 = true) ∧
    (regularHead34.check regularRows 34 = true) ∧
    (regularHead35.check regularRows 35 = true) ∧
    (regularHead36.check regularRows 36 = true) ∧
    (regularHead37.check regularRows 37 = true) ∧
    (regularHead38.check regularRows 38 = true) ∧
    (regularHead39.check regularRows 39 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead32_checked : regularHead32.check regularRows 32 = true := dk_b233_4.1
abbrev regularHead33_checked : regularHead33.check regularRows 33 = true := dk_b233_4.2.1
abbrev regularHead34_checked : regularHead34.check regularRows 34 = true := dk_b233_4.2.2.1
abbrev regularHead35_checked : regularHead35.check regularRows 35 = true := dk_b233_4.2.2.2.1
abbrev regularHead36_checked : regularHead36.check regularRows 36 = true := dk_b233_4.2.2.2.2.1
abbrev regularHead37_checked : regularHead37.check regularRows 37 = true := dk_b233_4.2.2.2.2.2.1
abbrev regularHead38_checked : regularHead38.check regularRows 38 = true := dk_b233_4.2.2.2.2.2.2.1
abbrev regularHead39_checked : regularHead39.check regularRows 39 = true := dk_b233_4.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead40 : HeadCertificate 47 := .low [(1, 5), (1, 18), (1, 66), (2, 18)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead41 : HeadCertificate 47 := .low [(1, 5), (1, 17), (1, 65), (2, 17)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead42 : HeadCertificate 47 := .low [(1, 20), (1, 65), (2, 3), (2, 20)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead43 : HeadCertificate 47 := .low [(1, 17), (1, 68), (2, 3), (2, 17)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead44 : HeadCertificate 47 := .low [(1, 5), (1, 80), (4, 3), (4, 5)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead45 : HeadCertificate 47 := .high [15, 51, 85] [
  ⟨46, [0], [⟨1, 1, 85⟩, ⟨2, 1, 51⟩, ⟨3, 1, 51⟩, ⟨4, 1, 15⟩, ⟨5, 1, 15⟩, ⟨6, 1, 15⟩, ⟨7, 1, 15⟩]⟩]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHead46 : HeadCertificate 47 := .low [(1, 1), (1, 4), (1, 16), (1, 64), (2, 1), (2, 16), (4, 1)]


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularHeads : Fin 47 → HeadCertificate 47 := ![
  regularHead0,
  regularHead1,
  regularHead2,
  regularHead3,
  regularHead4,
  regularHead5,
  regularHead6,
  regularHead7,
  regularHead8,
  regularHead9,
  regularHead10,
  regularHead11,
  regularHead12,
  regularHead13,
  regularHead14,
  regularHead15,
  regularHead16,
  regularHead17,
  regularHead18,
  regularHead19,
  regularHead20,
  regularHead21,
  regularHead22,
  regularHead23,
  regularHead24,
  regularHead25,
  regularHead26,
  regularHead27,
  regularHead28,
  regularHead29,
  regularHead30,
  regularHead31,
  regularHead32,
  regularHead33,
  regularHead34,
  regularHead35,
  regularHead36,
  regularHead37,
  regularHead38,
  regularHead39,
  regularHead40,
  regularHead41,
  regularHead42,
  regularHead43,
  regularHead44,
  regularHead45,
  regularHead46]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b233_5 :
    (regularHead40.check regularRows 40 = true) ∧
    (regularHead41.check regularRows 41 = true) ∧
    (regularHead42.check regularRows 42 = true) ∧
    (regularHead43.check regularRows 43 = true) ∧
    (regularHead44.check regularRows 44 = true) ∧
    (regularHead45.check regularRows 45 = true) ∧
    (regularHead46.check regularRows 46 = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularHead40_checked : regularHead40.check regularRows 40 = true := dk_b233_5.1
abbrev regularHead41_checked : regularHead41.check regularRows 41 = true := dk_b233_5.2.1
abbrev regularHead42_checked : regularHead42.check regularRows 42 = true := dk_b233_5.2.2.1
abbrev regularHead43_checked : regularHead43.check regularRows 43 = true := dk_b233_5.2.2.2.1
abbrev regularHead44_checked : regularHead44.check regularRows 44 = true := dk_b233_5.2.2.2.2.1
abbrev regularHead45_checked : regularHead45.check regularRows 45 = true := dk_b233_5.2.2.2.2.2.1
abbrev regularHead46_checked : regularHead46.check regularRows 46 = true := dk_b233_5.2.2.2.2.2.2

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem regularHeads_checked : ∀ i, (regularHeads i).check regularRows i = true := by
  intro i
  fin_cases i
  · exact regularHead0_checked
  · exact regularHead1_checked
  · exact regularHead2_checked
  · exact regularHead3_checked
  · exact regularHead4_checked
  · exact regularHead5_checked
  · exact regularHead6_checked
  · exact regularHead7_checked
  · exact regularHead8_checked
  · exact regularHead9_checked
  · exact regularHead10_checked
  · exact regularHead11_checked
  · exact regularHead12_checked
  · exact regularHead13_checked
  · exact regularHead14_checked
  · exact regularHead15_checked
  · exact regularHead16_checked
  · exact regularHead17_checked
  · exact regularHead18_checked
  · exact regularHead19_checked
  · exact regularHead20_checked
  · exact regularHead21_checked
  · exact regularHead22_checked
  · exact regularHead23_checked
  · exact regularHead24_checked
  · exact regularHead25_checked
  · exact regularHead26_checked
  · exact regularHead27_checked
  · exact regularHead28_checked
  · exact regularHead29_checked
  · exact regularHead30_checked
  · exact regularHead31_checked
  · exact regularHead32_checked
  · exact regularHead33_checked
  · exact regularHead34_checked
  · exact regularHead35_checked
  · exact regularHead36_checked
  · exact regularHead37_checked
  · exact regularHead38_checked
  · exact regularHead39_checked
  · exact regularHead40_checked
  · exact regularHead41_checked
  · exact regularHead42_checked
  · exact regularHead43_checked
  · exact regularHead44_checked
  · exact regularHead45_checked
  · exact regularHead46_checked

end Erdos1162.ElementaryEightModule
end M233

section M279
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

theorem choose_middle_succ_le_two_mul (k : ℕ) :
    (k+1).choose ((k+1)/2) ≤ 2 * k.choose (k/2) := by
  have hpos := Nat.choose_pos (Nat.div_le_self k 2)
  rcases Nat.eq_zero_or_pos ((k+1)/2) with h | h
  · rw [h, Nat.choose_zero_right]
    omega
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hr, Nat.choose_succ_succ', two_mul]
    exact Nat.add_le_add (Nat.choose_le_middle r k) (Nat.choose_le_middle (r+1) k)

theorem choose_middle_add_le_two_pow_pred {k : ℕ} (hk : 5 ≤ k) :
    k.choose (k/2) + k ≤ 2^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hs := choose_middle_succ_le_two_mul k
    have hp : 2^(k+1-1) = 2 * 2^(k-1) := by
      rw [Nat.add_sub_cancel, ← pow_succ', Nat.sub_add_cancel (by omega)]
    omega

theorem choose_middle_add_le_two_pow_pred_add_two {k : ℕ} (hk : 3 ≤ k) :
    k.choose (k/2) + k ≤ 2^(k-1) + 2 := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | h
  · decide
  · decide
  · exact (choose_middle_add_le_two_pow_pred h).trans (Nat.le_add_right _ 2)

theorem binary_transitive_card_eq_two_pow {G X : Type} [Group G] [Finite G]
    [Finite X] [Nonempty X] [MulAction G X] [IsPretransitive G X] (hG : IsPGroup 2 G) :
    ∃ k : ℕ, Nat.card X = 2^k := by
  let x : X := Classical.choice inferInstance
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  have hd := (stabilizer G x).index_dvd_card
  rw [index_stabilizer_of_transitive G x, hn] at hd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨k, hk⟩

theorem normalGen_le_subgroup_rank {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    [Finite N] : normalGenerationNumber N ≤ Group.rank N := by
  obtain ⟨s, hcard, hgen⟩ := Group.rank_spec N
  let e : N ↪ G := ⟨N.subtype, N.subtype_injective⟩
  let t := s.map e
  have hclosure : Subgroup.normalClosure (t : Set G) = N := by
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    · have htop : (⊤ : Subgroup N) ≤
          (Subgroup.normalClosure (t : Set G)).comap N.subtype := by
        rw [← hgen, Subgroup.closure_le]
        intro x hx
        exact Subgroup.subset_normalClosure (Finset.mem_map_of_mem e hx)
      intro x hx
      exact htop (Subgroup.mem_top (x := ⟨x, hx⟩))
  exact (normalGenerationNumber_le_card hclosure).trans_eq ((Finset.card_map e).trans hcard)

theorem normalGen_proper_le_log_of_card {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hproper : N ≠ ⊤) {k : ℕ} (hk : 0 < k)
    (hcard : Nat.card G = 2^k) : normalGenerationNumber N ≤ k-1 := by
  have hindex : 2 ≤ N.index := N.one_lt_index_of_ne_top hproper
  have hpow : 2^(k-1) * 2 = 2^k := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hsize : Nat.card N ≤ 2^(k-1) := by
    have hmul := (Nat.mul_le_mul_left (Nat.card N) hindex).trans_eq N.card_mul_index
    rw [hcard, ← hpow] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (by decide)
  exact (normalGen_le_subgroup_rank N).trans ((rank_le_natLog_card N).trans
    ((Nat.log_mono_right hsize).trans_eq (Nat.log_pow one_lt_two (k-1))))

theorem CyclicBlockCoordinates.card_top_range_of_elementary
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (i : I) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1) : Nat.card F.blockPerm.range = Nat.card I := by
  have horder (a : F.blockPerm.range) : orderOf a ∣ 2 := by
    obtain ⟨u, hu⟩ := a.property
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    change (a : Perm I)^2 = 1
    rw [← hu]
    exact hpow u
  let : SMulCommClass F.blockPerm.range F.blockPerm.range I :=
    ⟨fun a b j => by rw [← mul_smul, ← mul_smul, (Commute.of_orderOf_dvd_two horder a b).eq]⟩
  have hstab : stabilizer F.blockPerm.range i = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    apply eq_of_smul_eq_smul (α := I)
    intro j
    rw [one_smul, ← mem_stabilizer_iff]
    obtain ⟨b, rfl⟩ := exists_smul_eq F.blockPerm.range i j
    exact le_stabilizer_smul_right b i ha
  simpa only [hstab, Subgroup.index_bot] using
    index_stabilizer_of_transitive F.blockPerm.range i

theorem CyclicBlockCoordinates.normalGen_image_le_log_of_elementary_top
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (i : I) (hpow : ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (k : ℕ) (hcard : Nat.card I = 2^k) :
    normalGenerationNumber (N.map F.blockPerm.rangeRestrict) ≤ k := by
  let f := F.blockPerm.rangeRestrict
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f F.blockPerm.rangeRestrict_surjective
  have htcard : Nat.card F.blockPerm.range = 2^k := (F.card_top_range_of_elementary i hpow).trans hcard
  apply (normalGen_le_subgroup_rank (N.map f)).trans
  apply (rank_le_natLog_card (N.map f)).trans
  exact ((Nat.log_mono_right (N.map f).card_le_card_group).trans_eq
    (htcard ▸ Nat.log_pow (by decide : 1 < (2:ℕ)) k))

end Erdos1162
end M279

section M285
open Equiv

namespace Erdos1162.TreeSylowEight

def largeTopMasks : List Mask := [
  259512229402444357352478392854987422915,
  260215927645423530883757052741940396995,
  338953159128644469015403805423079260415,
  340282366920938463463374607431768211455]

private theorem fastMasks4_card_le_thirtyTwo :
    ∀ m ∈ fastMasks4, (maskRow m).card ≤ 32 := by
  apply all_decide_sound
  decide +kernel

private theorem fastMasks5_card_le_thirtyTwo :
    ∀ m ∈ fastMasks5, (maskRow m).card ≤ 32 := by
  apply all_decide_sound
  decide +kernel

private theorem large_top_in_last_layers {m : Mask} (hm : m ∈ fastMasks)
    (hcard : 32 < (maskRow m).card) : m ∈ fastMasks6 ++ fastMasks7 := by
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_lt_of_ge ((fastMasks0_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks1_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks2_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks3_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge (fastMasks4_card_le_thirtyTwo m hml) hcard).elim
  · exact (not_lt_of_ge (fastMasks5_card_le_thirtyTwo m hml) hcard).elim
  · exact List.mem_append_left _ hml
  · exact List.mem_append_right _ hml

private structure QuarterCertificate where
  ambient : Mask
  low : Mask
  high : Mask
  witness : Element

private def quarterCertificate (i : Fin 3) : QuarterCertificate :=
  ![⟨113870524904410819303781803146819054165,
      886138528195996298647201339125967360, 52715614913667252161630699520, ⟨9⟩⟩,
    ⟨140116268732151132014330720707198675305,
      53377626183676621719745036459885209640, 128106302840823892127388087503724503136, ⟨3⟩⟩,
    ⟨140350834813144189858090274002849666665,
      53846758345662737407264143051187192360, 128356506617735299190909627748722970720, ⟨3⟩⟩] i

private def QuarterCertificate.value (r : QuarterCertificate) (g : Element) :
    Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd ((if maskHas r.low g then 1 else 0) + if maskHas r.high g then 2 else 0)

private def QuarterCertificate.checked (r : QuarterCertificate) : Prop :=
  r.value 1 = 1 ∧
    (∀ g h : Element, maskHas r.ambient g → maskHas r.ambient h →
      r.value (g * h) = r.value g * r.value h) ∧
    maskHas r.ambient r.witness ∧ r.value r.witness ^ 2 ≠ 1

private instance (r : QuarterCertificate) : Decidable r.checked := by
  unfold QuarterCertificate.checked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem quarterCertificates_valid : ∀ i : Fin 3, (quarterCertificate i).checked := by
  decide +kernel

private theorem no_quarter_certificate {H : Subgroup Element} (r : QuarterCertificate)
    (hr : r.checked) (hm : IndexTwoCensus.members H = maskRow r.ambient)
    (habel : ∀ a : Group.Abelianization H, a ^ 2 = 1) : False := by
  have hmem (g : Element) : g ∈ H ↔ maskHas r.ambient g := by
    rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
  let f : H →* Multiplicative (ZMod 4) :=
    { toFun g := r.value g.val
      map_one' := hr.1
      map_mul' g h := hr.2.1 g.val h.val ((hmem _).mp g.property) ((hmem _).mp h.property) }
  let w : H := ⟨r.witness, (hmem _).mpr hr.2.2.1⟩
  have hw := congrArg (Group.Abelianization.lift f) (habel (Group.Abelianization.of w))
  rw [map_pow, Group.Abelianization.lift_apply_of, map_one] at hw
  exact hr.2.2.2 hw

private theorem large_layers_checked :
    ∀ m ∈ fastMasks6 ++ fastMasks7,
      m ∈ largeTopMasks ∨ ¬ TransitiveMask m ∨ ∃ i : Fin 3, (quarterCertificate i).ambient = m := by
  apply all_decide_sound
  decide +kernel

private theorem extraspecial_mask_contained :
    ∀ m ∈ largeTopMasks, m &&& exceptionalSectionMask = exceptionalSectionMask := by
  apply all_decide_sound
  decide +kernel

private theorem extraspecial_le_large_top {H : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members H = maskRow m) (hlarge : m ∈ largeTopMasks) :
    ExtraspecialBlock.finBlock ≤ H.map elementPermutation := by
  intro p hp
  obtain ⟨w,hw,rfl⟩ := ExtraspecialBlock.mem_finBlock_iff_exists_masked_word.mp hp
  let x : Element := ⟨w⟩
  have hmask : maskHas exceptionalSectionMask x := by
    change (BitVec.ofNat 128 259199474627786946894132321794119434435).getLsbD w.val = true
    rw [BitVec.getLsbD_ofNat]
    simpa only [w.isLt, decide_true, Bool.true_and, ExtraspecialBlock.blockWordMask] using hw
  have hg : maskHas (m &&& exceptionalSectionMask) x :=
    (extraspecial_mask_contained _ hlarge).symm ▸ hmask
  have hx : x ∈ H := by
    rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
    have hh : maskHas m x ∧ maskHas exceptionalSectionMask x := by
      simpa only [maskHas, BitVec.getLsbD_and, Bool.and_eq_true] using hg
    exact hh.1
  exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩

theorem large_top_mask_dispatch (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (hcard : 32 < Nat.card K)
    (habel : ∀ a : Group.Abelianization K, a ^ 2 = 1) :
    ∃ (p : Perm (Fin 8)) (H : Subgroup Element) (m : Mask),
      K.map (MulAut.conj p).toMonoidHom = H.map elementPermutation ∧
      IndexTwoCensus.members H = maskRow m ∧ m ∈ largeTopMasks ∧
      ExtraspecialBlock.finBlock ≤ H.map elementPermutation := by
  classical
  obtain ⟨p,H,e,he,htrans⟩ := transport_ambient K hK
  obtain ⟨m,hm,hmask⟩ := fast_census_complete H
  have hcardH : (maskRow m).card = Nat.card H := by
    rw [← hmask, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
      (fun _ => IndexTwoCensus.mem_members)).symm
  have hml : m ∈ fastMasks6 ++ fastMasks7 := by
    apply large_top_in_last_layers hm
    rwa [hcardH, ← Nat.card_congr e.toEquiv]
  have hok : m ∈ largeTopMasks := by
    rcases large_layers_checked m hml with h | h | ⟨i,hi⟩
    · exact h
    · exact (h (transitiveMask_of_reachesAllLeaves hmask.symm htrans)).elim
    · have habelH (a : Group.Abelianization H) : a ^ 2 = 1 := by
        obtain ⟨b,rfl⟩ := e.abelianizationCongr.surjective a
        rw [← map_pow, habel, map_one]
      exact (no_quarter_certificate _ (quarterCertificates_valid i) (hi.symm ▸ hmask)
        habelH).elim
  exact ⟨p,H,m,(map_eq_conj_of_transport e he).symm,hmask,hok,
    extraspecial_le_large_top hmask hok⟩

end Erdos1162.TreeSylowEight
end M285

section M295
namespace Erdos1162.TreeSylowEight

open Equiv

private def noninvolutionMask : Mask := 54409727243677721824032987131839180328

private def twoFourCyclesMask : Mask := 53169133300465233702117542901690925096

private theorem noninvolutionMask_spec :
    ∀ g : Element, maskHas noninvolutionMask g ↔ g * g ≠ 1 := by
  decide +kernel

private def iterateLeaf (g : Fin 128) : ℕ → Fin 8 → Fin 8
  | 0, x => x
  | n + 1, x => bitAction g (iterateLeaf g n x)

private theorem iterateLeaf_eq_pow (g : Element) (n : ℕ) (x : Fin 8) :
    iterateLeaf g.val n x = (elementPermutation g ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateLeaf, pow_succ', Equiv.Perm.mul_apply, ih, elementPermutation_apply]

set_option maxRecDepth 10000 in
private theorem twoFourCyclesMask_spec :
    ∀ g : Element, maskHas twoFourCyclesMask g ↔
      (∀ x, iterateLeaf g.val 4 x = x) ∧
      ∃ y : Fin 8, ∀ x : Fin 8, ∃ n : Fin 4,
        iterateLeaf g.val n.val 0 = x ∨ iterateLeaf g.val n.val y = x := by
  decide +kernel

private def twoFourCyclesCheck (m : Mask) : Bool :=
  !(decide (TransitiveMask m)) || (m &&& noninvolutionMask == 0) || (m &&& twoFourCyclesMask != 0)

set_option maxRecDepth 10000 in
private theorem twoFourCyclesCheck_layers :
    fastMasks0.all twoFourCyclesCheck = true ∧
    fastMasks1.all twoFourCyclesCheck = true ∧
    fastMasks2.all twoFourCyclesCheck = true ∧
    fastMasks3.all twoFourCyclesCheck = true ∧
    fastMasks4.all twoFourCyclesCheck = true ∧
    fastMasks5.all twoFourCyclesCheck = true ∧
    fastMasks6.all twoFourCyclesCheck = true ∧
    fastMasks7.all twoFourCyclesCheck = true := by
  decide +kernel

private theorem transitive_masks_meet_twoFourCyclesMask {m : Mask} (hm : m ∈ fastMasks)
    (htrans : TransitiveMask m) (hnon : m &&& noninvolutionMask ≠ 0) :
    m &&& twoFourCyclesMask ≠ 0 := by
  obtain ⟨layer, hlayer, hm⟩ := List.mem_flatten.mp hm
  have hcheck : layer.all twoFourCyclesCheck = true := by
    simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hlayer
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := twoFourCyclesCheck_layers
    rcases hlayer with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5, h6, h7]
  have h := List.all_eq_true.mp hcheck m hm
  have h' : m &&& noninvolutionMask = 0 ∨ m &&& twoFourCyclesMask ≠ 0 := by
    simpa [twoFourCyclesCheck, htrans] using h
  exact h'.resolve_left hnon

private theorem and_ne_zero_iff {m n : Mask} :
    m &&& n ≠ 0 ↔ ∃ g : Element, maskHas m g ∧ maskHas n g := by
  constructor
  · intro h
    by_contra! hnone
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    specialize hnone ⟨⟨i, hi⟩⟩
    by_cases hm : m.getLsbD i
    · have hn := Bool.eq_false_iff.mpr (hnone hm)
      simp [hm, show n.getLsbD i = false from hn]
    · simp [Bool.eq_false_iff.mpr hm]
  · rintro ⟨g, hm, hn⟩ he
    have hh := congrArg (fun m : Mask => maskHas m g) he
    change (m &&& n).getLsbD g.val.val = (0 : Mask).getLsbD g.val.val at hh
    rw [BitVec.getLsbD_and, show m.getLsbD g.val.val = true from hm,
      show n.getLsbD g.val.val = true from hn] at hh
    simp at hh

theorem exists_two_four_cycles (P : Subgroup (Perm (Fin 8))) (hP : IsPGroup 2 P)
    [MulAction.IsPretransitive P (Fin 8)] (hnon : ∃ g : P, g * g ≠ 1) :
    ∃ g : P, g.val ^ 4 = 1 ∧ ∃ i j : Fin 8, ∀ x : Fin 8, ∃ n : Fin 4,
      (g.val ^ n.val) i = x ∨ (g.val ^ n.val) j = x := by
  obtain ⟨p, G, e, he, hG⟩ := transport_ambient P hP
  obtain ⟨m, hm, hmG⟩ := fast_census_complete G
  have hmem (g : Element) : maskHas m g ↔ g ∈ G := by
    rw [← mem_maskRow, ← hmG, IndexTwoCensus.mem_members]
  have hmtrans := transitiveMask_of_reachesAllLeaves hmG.symm hG
  obtain ⟨g, hg⟩ := hnon
  have hgn : (e g).val * (e g).val ≠ 1 := by
    intro h
    apply hg (e.injective _)
    rw [map_mul, map_one]
    exact Subtype.ext h
  have hmn := and_ne_zero_iff.mpr ⟨(e g).val, (hmem _).mpr (e g).property,
    noninvolutionMask_spec _ |>.mpr hgn⟩
  obtain ⟨t, ht, htcycle⟩ :=
    and_ne_zero_iff.mp (transitive_masks_meet_twoFourCyclesMask hm hmtrans hmn)
  obtain ⟨k, hk⟩ := e.surjective ⟨t, (hmem t).mp ht⟩
  have htconj : elementPermutation t = MulAut.conj p k.val :=
    (congrArg (fun a : G => elementPermutation a.val) hk).symm.trans (he k)
  have hiterate (n : ℕ) (x : Fin 8) :
      iterateLeaf t.val n x = p ((k.val ^ n) (p.symm x)) := by
    rw [iterateLeaf_eq_pow, htconj, ← map_pow, MulAut.conj_apply]
    rfl
  obtain ⟨hfour, j, hj⟩ := (twoFourCyclesMask_spec t).mp htcycle
  refine ⟨k, Equiv.ext (fun x => ?_), p.symm 0, p.symm j, fun x => ?_⟩
  · change (k.val ^ 4) x = x
    apply p.injective
    simpa only [hiterate, p.symm_apply_apply] using hfour (p x)
  · obtain ⟨n, hn⟩ := hj (p x)
    refine ⟨n, hn.imp (fun h => p.injective ?_) (fun h => p.injective ?_)⟩
    · exact (hiterate _ _).symm.trans h
    · exact (hiterate _ _).symm.trans h

end Erdos1162.TreeSylowEight
end M295

section M328
namespace Erdos1162.InnerOrderThirtyTwo

open TreeSylowEight

set_option maxRecDepth 10000 in
def canonicalMask : Mask := 112984386376317983100976908038895042645

def axisBasis (i : Fin 19) : List (BitVec 8) :=
  (#[
    [],
    [255],
    [15, 240],
    [15, 101, 149],
    [15, 86, 166],
    [15, 51, 195],
    [15, 54, 83, 149],
    [15, 53, 86, 147],
    [15, 51, 86, 149],
    [15, 51, 85, 150],
    [6, 9, 80, 160],
    [5, 10, 96, 144],
    [3, 12, 48, 192],
    [6, 9, 51, 80, 147],
    [5, 10, 51, 83, 144],
    [3, 12, 48, 85, 149],
    [3, 5, 9, 48, 80, 144],
    [3, 5, 9, 17, 33, 65, 129],
    [1, 2, 4, 8, 16, 32, 64, 128]
  ])[i.val]'(by exact i.isLt)

set_option maxRecDepth 10000 in
def orbitBasis (i : Fin 256) : Fin 19 × List (Fin 128) :=
  (#[
    (0, []), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (12, [0, 2, 41, 45]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (11, [0, 24, 41, 73]), (10, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (10, [0, 2, 41, 45]), (11, [0, 24, 41, 73]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (12, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (2, [0, 41]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 77]), (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 45, 73]), (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (12, [0, 4, 41, 43]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (5, [0, 2, 4]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (7, [0, 4, 24, 41]), (6, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (6, [0, 2, 4, 41]), (7, [0, 4, 24, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (5, [0, 2, 4]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (12, [0, 4, 41, 43]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 77]), (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (10, [0, 41, 49, 96]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (6, [0, 2, 41, 45]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (9, [0, 24, 41, 73]), (4, [0, 2, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (4, [0, 2, 41]), (9, [0, 24, 41, 73]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (6, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (10, [0, 41, 49, 96]),
    (11, [0, 4, 41, 43]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (7, [0, 2, 4, 41]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (3, [0, 4, 24]), (9, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (9, [0, 2, 4, 41]), (3, [0, 4, 24]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (7, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (11, [0, 4, 41, 43]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 45, 73]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 77]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 77]), (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 45, 73]), (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 45]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (11, [0, 4, 41, 43]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (7, [0, 2, 4, 41]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (3, [0, 4, 24]), (9, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (9, [0, 2, 4, 41]), (3, [0, 4, 24]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (7, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (11, [0, 4, 41, 43]),
    (10, [0, 41, 49, 96]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (6, [0, 2, 41, 45]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (9, [0, 24, 41, 73]), (4, [0, 2, 41]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (4, [0, 2, 45]), (9, [0, 24, 41, 73]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (6, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (10, [0, 41, 49, 96]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 77]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 45, 73]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 45, 73]), (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (12, [0, 4, 41, 43]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (5, [0, 2, 4]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (7, [0, 4, 24, 41]), (6, [0, 2, 4, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (18, [0, 2, 4, 24, 26, 41, 45, 73]), (6, [0, 2, 4, 41]), (7, [0, 4, 24, 41]), (18, [0, 2, 4, 24, 26, 41, 45, 73]),
    (5, [0, 2, 4]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (18, [0, 2, 4, 24, 26, 41, 45, 73]), (12, [0, 4, 41, 43]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 45, 73]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 41, 77]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 77]), (17, [0, 2, 4, 24, 26, 45, 73]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (18, [0, 4, 41, 43, 49, 51, 96, 100]), (17, [0, 2, 4, 24, 26, 41, 45]), (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 41, 77]),
    (17, [0, 2, 4, 24, 26, 41, 45]), (18, [0, 2, 4, 41, 43, 45, 49, 96]), (18, [0, 4, 24, 41, 43, 49, 73, 96]), (17, [0, 2, 4, 24, 26, 45, 73]),
    (18, [0, 2, 4, 41, 43, 45, 49, 96]), (17, [0, 2, 4, 24, 26, 45, 73]), (17, [0, 2, 4, 24, 26, 41, 77]), (18, [0, 4, 41, 43, 49, 51, 96, 100]),
    (2, [0, 41]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (12, [0, 2, 41, 45]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (11, [0, 24, 41, 73]), (10, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (18, [0, 2, 24, 26, 41, 45, 73, 77]), (10, [0, 2, 41, 45]), (11, [0, 24, 41, 73]), (18, [0, 2, 24, 26, 41, 45, 73, 77]),
    (12, [0, 2, 41, 45]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (18, [0, 2, 24, 26, 41, 45, 73, 77]), (1, [0])
  ])[i.val]'(by exact i.isLt)

set_option maxRecDepth 10000 in
def joinBasis (i : Fin 361) : Fin 19 × List (BitVec 8 × BitVec 8) :=
  (#[
    (0, []), (1, [(0, 255)]),
    (2, [(0, 15), (0, 240)]), (3, [(0, 15), (0, 101), (0, 149)]),
    (4, [(0, 15), (0, 86), (0, 166)]), (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 54), (0, 83), (0, 149)]), (7, [(0, 15), (0, 53), (0, 86), (0, 147)]),
    (8, [(0, 15), (0, 51), (0, 86), (0, 149)]), (9, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (10, [(0, 6), (0, 9), (0, 80), (0, 160)]), (11, [(0, 5), (0, 10), (0, 96), (0, 144)]),
    (12, [(0, 3), (0, 12), (0, 48), (0, 192)]), (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (1, [(255, 0)]),
    (1, [(0, 255)]), (2, [(0, 15), (0, 240)]),
    (3, [(0, 15), (0, 101), (0, 149)]), (4, [(0, 15), (0, 86), (0, 166)]),
    (5, [(0, 15), (0, 51), (0, 195)]), (6, [(0, 15), (0, 54), (0, 83), (0, 149)]),
    (7, [(0, 15), (0, 53), (0, 86), (0, 147)]), (8, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (9, [(0, 15), (0, 51), (0, 85), (0, 150)]), (10, [(0, 6), (0, 9), (0, 80), (0, 160)]),
    (11, [(0, 5), (0, 10), (0, 96), (0, 144)]), (12, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]), (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (2, [(15, 0), (240, 0)]), (2, [(15, 0), (15, 255)]),
    (2, [(0, 15), (0, 240)]), (3, [(0, 15), (0, 101), (0, 149)]),
    (4, [(0, 15), (0, 86), (0, 166)]), (5, [(0, 15), (0, 51), (0, 195)]),
    (6, [(0, 15), (0, 54), (0, 83), (0, 149)]), (7, [(0, 15), (0, 53), (0, 86), (0, 147)]),
    (8, [(0, 15), (0, 51), (0, 86), (0, 149)]), (9, [(0, 15), (0, 51), (0, 85), (0, 150)]),
    (10, [(0, 6), (0, 9), (0, 80), (0, 160)]), (11, [(0, 5), (0, 10), (0, 96), (0, 144)]),
    (12, [(0, 3), (0, 12), (0, 48), (0, 192)]), (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (3, [(15, 0), (101, 0), (149, 0)]),
    (3, [(15, 0), (101, 0), (106, 255)]), (3, [(0, 15), (101, 0), (101, 240)]),
    (3, [(0, 15), (0, 101), (0, 149)]), (8, [(0, 15), (101, 86), (0, 86), (101, 240)]),
    (8, [(0, 15), (0, 51), (101, 51), (101, 240)]), (6, [(0, 15), (0, 54), (0, 83), (0, 149)]),
    (13, [(101, 99), (101, 108), (101, 86), (101, 53), (0, 147)]), (8, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (15, [(101, 102), (101, 105), (101, 85), (0, 85), (101, 240)]), (13, [(0, 6), (0, 9), (101, 86), (0, 80), (101, 246)]),
    (11, [(0, 5), (0, 10), (0, 96), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (101, 48), (101, 240)]),
    (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]), (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (4, [(15, 0), (86, 0), (166, 0)]), (4, [(15, 0), (86, 0), (89, 255)]),
    (4, [(0, 15), (86, 0), (86, 240)]), (8, [(0, 15), (86, 101), (86, 0), (0, 149)]),
    (4, [(0, 15), (0, 86), (0, 166)]), (8, [(0, 15), (0, 51), (86, 0), (86, 195)]),
    (14, [(86, 83), (86, 92), (86, 101), (0, 83), (86, 198)]), (7, [(0, 15), (0, 53), (0, 86), (0, 147)]),
    (8, [(0, 15), (0, 51), (0, 86), (0, 149)]), (15, [(86, 85), (86, 90), (86, 102), (0, 85), (86, 195)]),
    (10, [(0, 6), (0, 9), (0, 80), (0, 160)]), (14, [(0, 5), (0, 10), (86, 101), (86, 5), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (86, 3), (86, 195)]), (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (5, [(15, 0), (51, 0), (195, 0)]),
    (5, [(15, 0), (51, 0), (60, 255)]), (5, [(0, 15), (51, 0), (51, 240)]),
    (8, [(0, 15), (51, 0), (51, 101), (0, 149)]), (8, [(0, 15), (51, 0), (0, 86), (51, 166)]),
    (5, [(0, 15), (0, 51), (0, 195)]), (14, [(51, 54), (51, 57), (51, 0), (0, 83), (51, 163)]),
    (13, [(51, 53), (51, 58), (51, 0), (51, 99), (0, 147)]), (8, [(0, 15), (0, 51), (0, 86), (0, 149)]),
    (9, [(0, 15), (0, 51), (0, 85), (0, 150)]), (13, [(0, 6), (0, 9), (51, 0), (0, 80), (51, 160)]),
    (14, [(0, 5), (0, 10), (51, 0), (51, 96), (0, 144)]), (12, [(0, 3), (0, 12), (0, 48), (0, 192)]),
    (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]), (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (6, [(15, 0), (54, 0), (83, 0), (149, 0)]), (6, [(15, 0), (54, 0), (83, 0), (106, 255)]),
    (6, [(0, 15), (54, 0), (83, 0), (101, 240)]), (6, [(0, 15), (54, 0), (54, 101), (0, 149)]),
    (14, [(83, 86), (83, 89), (101, 86), (83, 0), (54, 166)]), (14, [(54, 51), (54, 60), (0, 51), (83, 0), (83, 195)]),
    (6, [(0, 15), (0, 54), (0, 83), (0, 149)]), (16, [(54, 53), (83, 86), (101, 108), (83, 99), (101, 53), (54, 166)]),
    (14, [(54, 51), (54, 60), (0, 51), (54, 101), (54, 166)]), (16, [(101, 102), (54, 51), (83, 90), (101, 85), (54, 102), (83, 195)]),
    (16, [(83, 80), (83, 86), (0, 9), (54, 6), (0, 80), (54, 166)]), (14, [(0, 5), (0, 10), (54, 5), (54, 101), (0, 144)]),
    (16, [(0, 3), (54, 51), (54, 63), (0, 48), (83, 3), (83, 195)]), (16, [(54, 53), (54, 51), (0, 9), (54, 6), (0, 80), (54, 166)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (16, [(0, 3), (54, 51), (54, 63), (0, 48), (54, 102), (54, 166)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (7, [(15, 0), (53, 0), (86, 0), (147, 0)]),
    (7, [(15, 0), (53, 0), (86, 0), (108, 255)]), (7, [(0, 15), (53, 0), (86, 0), (99, 240)]),
    (13, [(99, 101), (99, 106), (86, 101), (53, 101), (99, 240)]), (7, [(0, 15), (53, 0), (0, 86), (53, 166)]),
    (13, [(53, 51), (53, 60), (0, 51), (99, 51), (99, 240)]), (16, [(53, 54), (86, 83), (99, 106), (99, 83), (53, 101), (86, 198)]),
    (7, [(0, 15), (0, 53), (0, 86), (0, 147)]), (13, [(53, 51), (53, 60), (0, 51), (53, 101), (53, 166)]),
    (16, [(86, 85), (99, 102), (53, 60), (86, 102), (99, 51), (53, 165)]), (13, [(0, 6), (0, 9), (53, 6), (0, 80), (53, 166)]),
    (16, [(99, 96), (0, 5), (99, 106), (53, 5), (53, 101), (0, 144)]), (16, [(0, 3), (53, 48), (53, 60), (0, 48), (99, 51), (99, 243)]),
    (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]), (16, [(53, 54), (0, 5), (53, 60), (53, 5), (53, 101), (0, 144)]),
    (16, [(0, 3), (53, 48), (53, 60), (0, 48), (53, 101), (53, 165)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (8, [(15, 0), (51, 0), (86, 0), (149, 0)]), (8, [(15, 0), (51, 0), (86, 0), (106, 255)]),
    (8, [(0, 15), (51, 0), (86, 0), (101, 240)]), (8, [(0, 15), (51, 0), (51, 101), (0, 149)]),
    (8, [(0, 15), (51, 0), (0, 86), (51, 166)]), (8, [(0, 15), (0, 51), (86, 0), (86, 195)]),
    (14, [(51, 54), (51, 57), (51, 0), (0, 83), (51, 163)]), (13, [(51, 53), (51, 58), (51, 0), (51, 99), (0, 147)]),
    (8, [(0, 15), (0, 51), (0, 86), (0, 149)]), (15, [(86, 85), (86, 90), (86, 102), (0, 85), (86, 195)]),
    (13, [(0, 6), (0, 9), (51, 0), (0, 80), (51, 160)]), (14, [(0, 5), (0, 10), (51, 0), (51, 96), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (86, 3), (86, 195)]), (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (9, [(15, 0), (51, 0), (85, 0), (150, 0)]),
    (9, [(15, 0), (51, 0), (85, 0), (105, 255)]), (9, [(0, 15), (51, 0), (85, 0), (102, 240)]),
    (15, [(102, 101), (102, 106), (85, 101), (85, 0), (0, 149)]), (15, [(85, 86), (85, 89), (102, 86), (85, 0), (51, 166)]),
    (9, [(0, 15), (0, 51), (85, 0), (85, 195)]), (16, [(102, 101), (51, 54), (85, 92), (85, 101), (102, 54), (51, 163)]),
    (16, [(85, 86), (102, 99), (51, 58), (102, 86), (51, 99), (85, 197)]), (15, [(85, 86), (85, 89), (85, 101), (85, 0), (0, 149)]),
    (9, [(0, 15), (0, 51), (0, 85), (0, 150)]), (16, [(85, 86), (85, 80), (0, 9), (102, 86), (0, 80), (102, 246)]),
    (16, [(102, 101), (0, 5), (102, 111), (85, 101), (85, 5), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (85, 0), (85, 192)]),
    (16, [(85, 86), (85, 80), (0, 9), (85, 101), (0, 80), (85, 197)]), (16, [(85, 86), (0, 5), (85, 92), (85, 101), (85, 5), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (10, [(6, 0), (9, 0), (80, 0), (160, 0)]), (10, [(6, 0), (9, 0), (80, 0), (95, 255)]),
    (10, [(6, 0), (6, 15), (80, 0), (80, 240)]), (13, [(6, 0), (6, 15), (86, 101), (80, 0), (6, 149)]),
    (10, [(6, 0), (6, 15), (6, 86), (6, 166)]), (13, [(6, 0), (6, 15), (0, 51), (80, 0), (80, 195)]),
    (16, [(80, 83), (86, 83), (6, 15), (6, 54), (80, 0), (86, 198)]), (13, [(6, 0), (6, 15), (6, 53), (6, 86), (0, 147)]),
    (13, [(6, 0), (6, 15), (0, 51), (6, 86), (6, 149)]), (16, [(86, 85), (80, 85), (6, 15), (86, 102), (80, 0), (6, 150)]),
    (10, [(0, 6), (0, 9), (0, 80), (0, 160)]), (16, [(6, 5), (0, 5), (6, 15), (80, 96), (80, 0), (0, 144)]),
    (16, [(0, 3), (6, 3), (6, 15), (0, 48), (80, 0), (80, 192)]), (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]),
    (16, [(6, 5), (0, 5), (6, 15), (6, 54), (6, 86), (0, 144)]), (16, [(0, 3), (6, 3), (6, 15), (0, 48), (6, 86), (6, 150)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (11, [(5, 0), (10, 0), (96, 0), (144, 0)]),
    (11, [(5, 0), (10, 0), (96, 0), (111, 255)]), (11, [(5, 0), (5, 15), (96, 0), (96, 240)]),
    (11, [(5, 0), (5, 15), (5, 101), (5, 149)]), (14, [(5, 0), (5, 15), (101, 86), (5, 86), (96, 240)]),
    (14, [(5, 0), (5, 15), (0, 51), (96, 51), (96, 240)]), (14, [(5, 0), (5, 15), (5, 54), (0, 83), (5, 149)]),
    (16, [(96, 99), (5, 0), (101, 108), (5, 53), (101, 53), (96, 240)]), (14, [(5, 0), (5, 15), (0, 51), (5, 86), (5, 149)]),
    (16, [(101, 102), (5, 0), (96, 105), (101, 85), (5, 85), (96, 240)]), (16, [(5, 6), (5, 0), (0, 9), (96, 80), (0, 80), (96, 240)]),
    (11, [(0, 5), (0, 10), (0, 96), (0, 144)]), (16, [(0, 3), (5, 0), (5, 12), (0, 48), (96, 48), (96, 240)]),
    (16, [(5, 6), (5, 0), (0, 9), (5, 53), (0, 80), (5, 149)]), (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]),
    (16, [(0, 3), (5, 0), (5, 12), (0, 48), (5, 85), (5, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (12, [(3, 0), (12, 0), (48, 0), (192, 0)]), (12, [(3, 0), (12, 0), (48, 0), (63, 255)]),
    (12, [(3, 0), (3, 15), (48, 0), (48, 240)]), (15, [(3, 0), (3, 15), (48, 0), (48, 101), (0, 149)]),
    (15, [(3, 0), (3, 15), (48, 0), (3, 86), (51, 166)]), (12, [(3, 0), (3, 15), (3, 51), (3, 195)]),
    (16, [(3, 0), (51, 54), (48, 57), (48, 0), (3, 83), (51, 163)]), (16, [(3, 0), (48, 53), (51, 58), (48, 0), (51, 99), (3, 147)]),
    (15, [(3, 0), (3, 15), (3, 51), (3, 86), (0, 149)]), (15, [(3, 0), (3, 15), (3, 51), (0, 85), (3, 150)]),
    (16, [(3, 0), (3, 6), (0, 9), (48, 0), (0, 80), (48, 160)]), (16, [(3, 0), (0, 5), (3, 10), (48, 0), (48, 96), (0, 144)]),
    (12, [(0, 3), (0, 12), (0, 48), (0, 192)]), (16, [(3, 0), (3, 6), (0, 9), (3, 51), (0, 80), (3, 147)]),
    (16, [(3, 0), (0, 5), (3, 10), (3, 51), (3, 83), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (13, [(6, 0), (9, 0), (51, 0), (80, 0), (147, 0)]),
    (13, [(6, 0), (9, 0), (51, 0), (80, 0), (108, 255)]), (13, [(6, 0), (6, 15), (51, 0), (80, 0), (99, 240)]),
    (13, [(6, 0), (6, 15), (51, 0), (53, 101), (6, 149)]), (13, [(6, 0), (6, 15), (51, 0), (6, 86), (53, 166)]),
    (13, [(6, 0), (6, 15), (0, 51), (80, 0), (80, 195)]), (16, [(53, 54), (51, 54), (6, 15), (6, 54), (53, 101), (51, 163)]),
    (13, [(6, 0), (6, 15), (6, 53), (6, 86), (0, 147)]), (13, [(6, 0), (6, 15), (0, 51), (6, 86), (6, 149)]),
    (16, [(86, 85), (80, 85), (6, 15), (86, 102), (80, 0), (6, 150)]), (13, [(0, 6), (0, 9), (51, 0), (0, 80), (51, 160)]),
    (16, [(6, 5), (0, 5), (6, 15), (53, 5), (53, 101), (0, 144)]), (16, [(0, 3), (6, 3), (6, 15), (0, 48), (80, 0), (80, 192)]),
    (13, [(0, 6), (0, 9), (0, 51), (0, 80), (0, 147)]), (16, [(6, 5), (0, 5), (6, 15), (6, 54), (6, 86), (0, 144)]),
    (16, [(0, 3), (6, 3), (6, 15), (0, 48), (6, 86), (6, 150)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (14, [(5, 0), (10, 0), (51, 0), (83, 0), (144, 0)]), (14, [(5, 0), (10, 0), (51, 0), (83, 0), (111, 255)]),
    (14, [(5, 0), (5, 15), (51, 0), (83, 0), (96, 240)]), (14, [(5, 0), (5, 15), (51, 0), (54, 101), (5, 149)]),
    (14, [(5, 0), (5, 15), (51, 0), (5, 86), (54, 166)]), (14, [(5, 0), (5, 15), (0, 51), (83, 0), (83, 195)]),
    (14, [(5, 0), (5, 15), (5, 54), (0, 83), (5, 149)]), (16, [(54, 53), (5, 0), (51, 58), (5, 53), (51, 99), (54, 166)]),
    (14, [(5, 0), (5, 15), (0, 51), (5, 86), (5, 149)]), (16, [(86, 85), (5, 0), (83, 90), (86, 102), (5, 85), (83, 195)]),
    (16, [(5, 6), (5, 0), (0, 9), (54, 6), (0, 80), (54, 166)]), (14, [(0, 5), (0, 10), (51, 0), (51, 96), (0, 144)]),
    (16, [(0, 3), (5, 0), (5, 12), (0, 48), (83, 3), (83, 195)]), (16, [(5, 6), (5, 0), (0, 9), (5, 53), (0, 80), (5, 149)]),
    (14, [(0, 5), (0, 10), (0, 51), (0, 83), (0, 144)]), (16, [(0, 3), (5, 0), (5, 12), (0, 48), (5, 85), (5, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (15, [(3, 0), (12, 0), (48, 0), (85, 0), (149, 0)]),
    (15, [(3, 0), (12, 0), (48, 0), (85, 0), (106, 255)]), (15, [(3, 0), (3, 15), (48, 0), (85, 0), (101, 240)]),
    (15, [(3, 0), (3, 15), (48, 0), (48, 101), (0, 149)]), (15, [(3, 0), (3, 15), (48, 0), (3, 86), (51, 166)]),
    (15, [(3, 0), (3, 15), (3, 51), (85, 0), (86, 195)]), (16, [(3, 0), (51, 54), (48, 57), (48, 0), (3, 83), (51, 163)]),
    (16, [(3, 0), (48, 53), (51, 58), (48, 0), (51, 99), (3, 147)]), (15, [(3, 0), (3, 15), (3, 51), (3, 86), (0, 149)]),
    (15, [(3, 0), (3, 15), (3, 51), (0, 85), (3, 150)]), (16, [(3, 0), (3, 6), (0, 9), (48, 0), (0, 80), (48, 160)]),
    (16, [(3, 0), (0, 5), (3, 10), (48, 0), (48, 96), (0, 144)]), (15, [(0, 3), (0, 12), (0, 48), (85, 0), (85, 192)]),
    (16, [(3, 0), (3, 6), (0, 9), (3, 51), (0, 80), (3, 147)]), (16, [(3, 0), (0, 5), (3, 10), (3, 51), (3, 83), (0, 144)]),
    (15, [(0, 3), (0, 12), (0, 48), (0, 85), (0, 149)]), (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (16, [(3, 0), (5, 0), (9, 0), (48, 0), (80, 0), (144, 0)]), (16, [(3, 0), (5, 0), (9, 0), (48, 0), (80, 0), (111, 255)]),
    (16, [(3, 0), (5, 0), (6, 15), (48, 0), (80, 0), (96, 240)]), (16, [(3, 0), (5, 0), (6, 15), (48, 0), (53, 101), (5, 149)]),
    (16, [(3, 0), (5, 0), (6, 15), (48, 0), (6, 86), (54, 166)]), (16, [(3, 0), (5, 0), (6, 15), (3, 51), (80, 0), (83, 195)]),
    (16, [(3, 0), (5, 0), (6, 15), (6, 54), (3, 83), (5, 149)]), (16, [(3, 0), (5, 0), (6, 15), (5, 53), (6, 86), (3, 147)]),
    (16, [(3, 0), (5, 0), (6, 15), (3, 51), (6, 86), (5, 149)]), (16, [(3, 0), (5, 0), (6, 15), (3, 51), (5, 85), (6, 150)]),
    (16, [(3, 0), (3, 6), (0, 9), (48, 0), (0, 80), (48, 160)]), (16, [(3, 0), (0, 5), (3, 10), (48, 0), (48, 96), (0, 144)]),
    (16, [(0, 3), (5, 0), (5, 12), (0, 48), (80, 0), (80, 192)]), (16, [(3, 0), (3, 6), (0, 9), (3, 51), (0, 80), (3, 147)]),
    (16, [(3, 0), (0, 5), (3, 10), (3, 51), (3, 83), (0, 144)]), (16, [(0, 3), (5, 0), (5, 12), (0, 48), (5, 85), (5, 149)]),
    (16, [(0, 3), (0, 5), (0, 9), (0, 48), (0, 80), (0, 144)]), (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]), (17, [(3, 0), (5, 0), (9, 0), (17, 0), (33, 0), (65, 0), (129, 0)]),
    (17, [(3, 0), (5, 0), (9, 0), (17, 0), (33, 0), (65, 0), (126, 255)]), (17, [(3, 0), (5, 0), (6, 15), (17, 0), (33, 0), (65, 0), (113, 240)]),
    (17, [(3, 0), (5, 0), (6, 15), (17, 0), (33, 0), (36, 101), (20, 149)]), (17, [(3, 0), (5, 0), (6, 15), (17, 0), (33, 0), (23, 86), (39, 166)]),
    (17, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (65, 0), (66, 195)]), (17, [(3, 0), (5, 0), (6, 15), (17, 0), (23, 54), (18, 83), (20, 149)]),
    (17, [(3, 0), (5, 0), (6, 15), (17, 0), (20, 53), (23, 86), (18, 147)]), (17, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (23, 86), (20, 149)]),
    (17, [(3, 0), (5, 0), (6, 15), (17, 0), (18, 51), (20, 85), (23, 150)]), (17, [(3, 0), (3, 6), (0, 9), (17, 0), (33, 0), (17, 80), (33, 160)]),
    (17, [(3, 0), (0, 5), (3, 10), (17, 0), (33, 0), (33, 96), (17, 144)]), (17, [(0, 3), (5, 0), (5, 12), (17, 0), (17, 48), (65, 0), (65, 192)]),
    (17, [(3, 0), (3, 6), (0, 9), (17, 0), (18, 51), (17, 80), (18, 147)]), (17, [(3, 0), (0, 5), (3, 10), (17, 0), (18, 51), (18, 83), (17, 144)]),
    (17, [(0, 3), (5, 0), (5, 12), (17, 0), (17, 48), (20, 85), (20, 149)]), (17, [(0, 3), (0, 5), (0, 9), (17, 0), (17, 48), (17, 80), (17, 144)]),
    (17, [(0, 3), (0, 5), (0, 9), (0, 17), (0, 33), (0, 65), (0, 129)]), (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)]),
    (18, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (128, 0)]), (18, [(1, 0), (2, 0), (4, 0), (8, 0), (16, 0), (32, 0), (64, 0), (127, 255)]),
    (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (32, 0), (64, 0), (112, 240)]), (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (32, 0), (37, 101), (21, 149)]),
    (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (32, 0), (22, 86), (38, 166)]), (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (64, 0), (67, 195)]),
    (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (22, 54), (19, 83), (21, 149)]), (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (21, 53), (22, 86), (19, 147)]),
    (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (22, 86), (21, 149)]), (18, [(1, 0), (2, 0), (4, 0), (7, 15), (16, 0), (19, 51), (21, 85), (22, 150)]),
    (18, [(1, 0), (2, 0), (2, 6), (1, 9), (16, 0), (32, 0), (16, 80), (32, 160)]), (18, [(1, 0), (2, 0), (1, 5), (2, 10), (16, 0), (32, 0), (32, 96), (16, 144)]),
    (18, [(1, 0), (1, 3), (4, 0), (4, 12), (16, 0), (16, 48), (64, 0), (64, 192)]), (18, [(1, 0), (2, 0), (2, 6), (1, 9), (16, 0), (19, 51), (16, 80), (19, 147)]),
    (18, [(1, 0), (2, 0), (1, 5), (2, 10), (16, 0), (19, 51), (19, 83), (16, 144)]), (18, [(1, 0), (1, 3), (4, 0), (4, 12), (16, 0), (16, 48), (21, 85), (21, 149)]),
    (18, [(1, 0), (1, 3), (1, 5), (1, 9), (16, 0), (16, 48), (16, 80), (16, 144)]), (18, [(1, 0), (1, 3), (1, 5), (1, 9), (1, 17), (1, 33), (1, 65), (1, 129)]),
    (18, [(0, 1), (0, 2), (0, 4), (0, 8), (0, 16), (0, 32), (0, 64), (0, 128)])
  ])[i.val]'(by exact i.isLt)

set_option maxRecDepth 10000 in
def augmentationWitnesses (i : Fin 19) : List (Fin 128 × BitVec 8) :=
  (#[
    [],
    [],
    [(41, 15)],
    [(4, 101), (24, 101)],
    [(2, 86), (41, 15)],
    [(2, 51), (4, 51)],
    [(2, 54), (4, 54), (41, 54)],
    [(2, 86), (4, 53), (41, 53)],
    [(2, 51), (4, 51)],
    [(2, 51), (4, 51), (41, 85)],
    [(2, 6), (41, 6), (41, 9)],
    [(4, 96), (24, 5), (41, 5)],
    [(2, 3), (4, 48), (41, 3)],
    [(2, 6), (4, 51), (41, 6)],
    [(2, 51), (4, 51), (41, 5)],
    [(2, 3), (4, 48), (41, 3)],
    [(2, 3), (4, 48), (41, 3), (41, 5)],
    [(2, 3), (2, 17), (4, 17), (4, 33), (24, 17), (41, 3)],
    [(2, 1), (2, 2), (4, 16), (4, 32), (24, 1), (41, 1), (41, 2)]
  ])[i.val]'(by exact i.isLt)

end Erdos1162.InnerOrderThirtyTwo
end M328

section M331
open Equiv MulAction

namespace Erdos1162.InnerOrderThirtyTwo

open TreeSylowEight

private structure GeneratorRow where
  mask : Mask
  seeds : List Element

private def generatorPairs : List GeneratorRow := [
  ⟨4050235191345198725203904916502612995, [⟨1⟩, ⟨10⟩]⟩,
  ⟨4988499503946589572771001576225554435, [⟨1⟩, ⟨14⟩]⟩,
  ⟨86608328059033922603608154638618470465, [⟨6⟩, ⟨11⟩]⟩,
  ⟨87077460221020038291127261229920453185, [⟨6⟩, ⟨9⟩]⟩,
  ⟨139568947876500663712225096350679695465, [⟨3⟩, ⟨40⟩]⟩,
  ⟨139568947876555277880612199649551319145, [⟨3⟩, ⟨41⟩]⟩,
  ⟨171658074537847838659917626931157410945, [⟨7⟩, ⟨10⟩]⟩,
  ⟨171814451928966824064914367969218413185, [⟨7⟩, ⟨9⟩]⟩,
  ⟨259199474627623104388971011897504563395, [⟨1⟩, ⟨42⟩]⟩]

private def standardRow : Mask := 112984386376317983100976908038895042645

private def generatorTriples : List GeneratorRow := [
  ⟨4237888033856722959720982217782996995, [⟨1⟩, ⟨12⟩, ⟨20⟩]⟩,
  ⟨171595523590343997248411934497397282945, [⟨7⟩, ⟨11⟩, ⟨19⟩]⟩,
  ⟨standardRow, [⟨2⟩, ⟨4⟩, ⟨41⟩]⟩]

private def GeneratorRow.reachable (r : GeneratorRow) : ℕ → List Element
  | 0 => [1]
  | n + 1 =>
    let ws := r.reachable n
    (ws ++ ws.flatMap (fun w => r.seeds.map (w * ·))).eraseDups

private def GeneratorRow.checked (r : GeneratorRow) (n : ℕ) : Prop :=
  r.seeds.length ≤ n ∧ (r.seeds.all (fun g => maskHas r.mask g)) = true ∧
    32 ≤ (r.reachable 8).toFinset.card

private instance (r : GeneratorRow) (n : ℕ) : Decidable (r.checked n) := by
  unfold GeneratorRow.checked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem generatorPairs_checked : ∀ r ∈ generatorPairs, r.checked 2 := by
  apply all_decide_sound
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem generatorTriples_checked : ∀ r ∈ generatorTriples, r.checked 3 := by
  apply all_decide_sound
  decide +kernel

private theorem GeneratorRow.reachable_subset_closure (r : GeneratorRow) (n : ℕ) :
    ∀ x ∈ r.reachable n, x ∈ Subgroup.closure (r.seeds.toFinset : Set Element) := by
  let C := Subgroup.closure (r.seeds.toFinset : Set Element)
  induction n with
  | zero =>
    intro x hx
    have he : x = 1 := by simpa [GeneratorRow.reachable] using hx
    rw [he]
    exact C.one_mem
  | succ n ih =>
    intro x hx
    simp only [GeneratorRow.reachable,List.mem_eraseDups,List.mem_append,List.mem_flatMap,
      List.mem_map] at hx
    rcases hx with hx | ⟨y,hy,g,hg,rfl⟩
    · exact ih x hx
    · exact C.mul_mem (ih y hy) (Subgroup.subset_closure (List.mem_toFinset.mpr hg))

private theorem card_mask_eq_card_group {H : Subgroup Element} {m : Mask}
    (h : IndexTwoCensus.members H = maskRow m) :
    (maskRow m).card = Nat.card H := by
  let : Fintype H := Fintype.ofFinite H
  rw [← h, Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
    (fun _ => IndexTwoCensus.mem_members)).symm

private theorem mem_group_iff_mem_mask {H : Subgroup Element} {m : Mask}
    (h : IndexTwoCensus.members H = maskRow m) (g : Element) :
    g ∈ H ↔ maskHas m g := by
  rw [← IndexTwoCensus.mem_members,h,mem_maskRow]

private theorem GeneratorRow.rank_le (r : GeneratorRow) {n : ℕ} (hr : r.checked n)
    (H : Subgroup Element) (hH : IndexTwoCensus.members H = maskRow r.mask)
    (hcard : Nat.card H = 32) : Group.rank H ≤ n := by
  classical
  let S : Finset Element := r.seeds.toFinset
  let C := Subgroup.closure (S : Set Element)
  have hCH : C ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro x hx
    exact (mem_group_iff_mem_mask hH _).mpr
      (List.all_eq_true.mp hr.2.1 _ (List.mem_toFinset.mp hx))
  let found := (r.reachable 8).toFinset
  let lift (x : found) : C := ⟨x.val,r.reachable_subset_closure 8 x.val
    (List.mem_toFinset.mp x.property)⟩
  have hle := Nat.card_le_card_of_injective lift
    (fun x y h => Subtype.ext (congrArg (fun z : C => z.val) h))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hle
  change (r.reachable 8).toFinset.card ≤ Nat.card C at hle
  have heq : C = H := Subgroup.eq_of_le_of_card_ge hCH (by rw [hcard]; exact hr.2.2.trans hle)
  have hrank := Subgroup.rank_closure_finset_le_card S
  change Group.rank C ≤ S.card at hrank
  exact (Group.rank_congr (MulEquiv.subgroupCongr heq)).ge.trans
    (hrank.trans ((List.toFinset_card_le _).trans hr.1))

private theorem triples_rank_le_three {H : Subgroup Element} (m : Mask)
    (hm : m ∈ generatorTriples.map GeneratorRow.mask)
    (hH : IndexTwoCensus.members H = maskRow m) (hcard : Nat.card H = 32) :
    Group.rank H ≤ 3 := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact r.rank_le (generatorTriples_checked r hr) H hH hcard

theorem canonical_rank_le_three {H : Subgroup Element}
    (hH : IndexTwoCensus.members H = maskRow (112984386376317983100976908038895042645 : Mask)) :
    Group.rank (H.map elementPermutation) ≤ 3 := by
  change IndexTwoCensus.members H = maskRow standardRow at hH
  have hcard : Nat.card H = 32 := (card_mask_eq_card_group hH).symm.trans (by decide +kernel)
  have h := triples_rank_le_three standardRow (by decide +kernel) hH hcard
  exact (Group.rank_congr (H.equivMapOfInjective elementPermutation elementPermutation_injective)).ge.trans h

private def cycleWords : List (Mask × Element) := [
  (4237888033856722959720982217782996995, ⟨13⟩),
  (171595523590343997248411934497397282945, ⟨11⟩)]

private def cycleWordChecked (r : Mask × Element) : Prop :=
  maskHas r.1 r.2 ∧ ∀ x y : Fin 8, ∃ n : Fin 8, bitAction (r.2^n.val).val x = y

private instance (r : Mask × Element) : Decidable (cycleWordChecked r) := by
  unfold cycleWordChecked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem cycleWords_checked : ∀ r ∈ cycleWords, cycleWordChecked r := by
  apply all_decide_sound
  decide +kernel

private theorem exists_transitive_cyclic_subgroup
    {T : Subgroup (Perm (Fin 8))} {H : Subgroup Element} {p : Perm (Fin 8)}
    (e : T ≃* H) (he : ∀ t : T, elementPermutation (e t).val = MulAut.conj p t.val)
    (r : Mask × Element) (hr : cycleWordChecked r)
    (hH : IndexTwoCensus.members H = maskRow r.1) :
    ∃ g : T, IsPretransitive (Subgroup.zpowers g) (Fin 8) := by
  let g := e.symm ⟨r.2,(mem_group_iff_mem_mask hH _).mpr hr.1⟩
  have hval : (e g).val = r.2 := congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨g,⟨fun x y => ?_⟩⟩
  obtain ⟨n,hn⟩ := hr.2 (p x) (p y)
  refine ⟨⟨g^n.val,Subgroup.npow_mem_zpowers _ _⟩,?_⟩
  have hh := congrArg (fun q : Perm (Fin 8) => q (p x)) (he (g^n.val))
  rw [elementPermutation_apply,map_pow,Subgroup.coe_pow,hval,hn,MulAut.conj_apply] at hh
  change p y = p ((g^n.val).val (p.symm (p x))) at hh
  rw [p.symm_apply_apply] at hh
  exact p.injective hh.symm

private def relabeledRow : Mask := 338953159128334988727876886729473392895

private def lastSwap : Element := ⟨64⟩

private theorem lastSwap_checked (g : Element) :
    maskHas standardRow g ↔ maskHas relabeledRow (lastSwap⁻¹ * g * lastSwap) := by
  revert g
  decide +kernel

private theorem relabel_row (H : Subgroup Element)
    (hH : IndexTwoCensus.members H = maskRow relabeledRow) :
    IndexTwoCensus.members (H.map (MulAut.conj lastSwap).toMonoidHom) = maskRow standardRow := by
  ext g
  rw [IndexTwoCensus.mem_members,mem_maskRow,lastSwap_checked,
    ← mem_group_iff_mem_mask hH]
  constructor
  · rintro ⟨x,hx,he⟩
    change lastSwap * x * lastSwap⁻¹ = g at he
    rw [← he]
    simpa [← mul_assoc, mul_assoc lastSwap⁻¹ lastSwap] using hx
  · intro hg
    refine ⟨lastSwap⁻¹ * g * lastSwap,hg,?_⟩
    change lastSwap * (lastSwap⁻¹ * g * lastSwap) * lastSwap⁻¹ = g
    group

private theorem transport_relabeled_row
    {T : Subgroup (Perm (Fin 8))} {H : Subgroup Element} (p : Perm (Fin 8))
    (hT : T.map (MulAut.conj p).toMonoidHom = H.map elementPermutation)
    (hH : IndexTwoCensus.members H = maskRow relabeledRow) :
    ∃ (q : Perm (Fin 8)) (J : Subgroup Element),
      T.map (MulAut.conj q).toMonoidHom = J.map elementPermutation ∧
        IndexTwoCensus.members J = maskRow standardRow := by
  refine ⟨elementPermutation lastSwap * p,H.map (MulAut.conj lastSwap).toMonoidHom,?_,relabel_row H hH⟩
  have hcomp₁ : (MulAut.conj (elementPermutation lastSwap * p)).toMonoidHom =
      (MulAut.conj (elementPermutation lastSwap)).toMonoidHom.comp (MulAut.conj p).toMonoidHom := by
    ext y
    simp [MulAut.conj_apply,mul_assoc]
  have hcomp₂ : (MulAut.conj (elementPermutation lastSwap)).toMonoidHom.comp elementPermutation =
      elementPermutation.comp (MulAut.conj lastSwap).toMonoidHom := by
    ext g
    simp [MulAut.conj_apply]
  rw [hcomp₁,← Subgroup.map_map,hT,Subgroup.map_map,hcomp₂,← Subgroup.map_map]

private def groupsCovered (m : Mask) : Prop :=
  m ∈ generatorPairs.map GeneratorRow.mask ∨ m ∈ cycleWords.map Prod.fst ∨
    m = exceptionalSectionMask ∨ m = standardRow ∨ m = relabeledRow

private instance (m : Mask) : Decidable (groupsCovered m) := by
  unfold groupsCovered
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem order32_groups_covered :
    ∀ m ∈ transitiveSectionMasks, (maskRow m).card = 32 → groupsCovered m := by
  apply all_decide_sound
  decide +kernel

theorem inner_order_thirty_two_dispatch (T : Subgroup (Perm (Fin 8))) (hT : IsPGroup 2 T)
    [IsPretransitive T (Fin 8)] (hcard : Nat.card T = 32) :
    Group.rank T ≤ 2 ∨
      (Group.rank T ≤ 3 ∧ ∃ g : T, IsPretransitive (Subgroup.zpowers g) (Fin 8)) ∨
      (∃ p : Perm (Fin 8), T.map (MulAut.conj p).toMonoidHom = ExtraspecialBlock.finBlock) ∨
      (∃ (p : Perm (Fin 8)) (H : Subgroup Element),
        T.map (MulAut.conj p).toMonoidHom = H.map elementPermutation ∧
          IndexTwoCensus.members H = maskRow (112984386376317983100976908038895042645 : Mask)) := by
  obtain ⟨p,H,e,he,htrans⟩ := transport_ambient T hT
  obtain ⟨m,hm,hH⟩ := fast_census_complete H
  have hHcard := (Nat.card_congr e.toEquiv).symm.trans hcard
  have hmaskCard := (card_mask_eq_card_group hH).trans hHcard
  have htransMask := transitiveMask_of_reachesAllLeaves hH.symm htrans
  have hCover := order32_groups_covered m (fastMasks_transitive_covered m hm htransMask) hmaskCard
  rcases hCover with h | h | rfl | rfl | rfl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact Or.inl ((Group.rank_congr e).le.trans (r.rank_le (generatorPairs_checked r hr) H hH hHcard))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have htriples : r.1 ∈ generatorTriples.map GeneratorRow.mask := by
      have hc : ∀ q ∈ cycleWords, q.1 ∈ generatorTriples.map GeneratorRow.mask := by
        apply all_decide_sound
        decide +kernel
      exact hc r hr
    exact Or.inr (Or.inl ⟨(Group.rank_congr e).le.trans (triples_rank_le_three r.1 htriples hH hHcard),
      exists_transitive_cyclic_subgroup e he r (cycleWords_checked r hr) hH⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p,(map_eq_conj_of_transport e he).symm.trans
      (finBlock_of_exceptional_mask hH.symm)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p,H,(map_eq_conj_of_transport e he).symm,hH⟩))
  · exact Or.inr (Or.inr (Or.inr (transport_relabeled_row p (map_eq_conj_of_transport e he).symm hH)))

end Erdos1162.InnerOrderThirtyTwo
end M331

section M341
namespace Erdos1162.ExtraspecialBinaryModule

def k14Masks : BitVec 256 × BitVec 256 := headTwoMasks[0]'(by decide)

theorem k14Masks_eq_headTwoMasks_zero : k14Masks = headTwoMasks[0]'(by decide) := rfl

private abbrev p341_Vector := Fin 8 → ZMod 2
private abbrev p341_Offsets := Fin 4 → p341_Vector
private abbrev p341_Constraint := p341_Offsets →ₗ[ZMod 2] ZMod 2

private def p341_kernelRows : List (BitVec 8) := [3,149,85,48,12]
private def p341_augmentationRows : List (BitVec 8) := [3,129,65,33,17,9,5]

private def p341_rowFunctional (r : BitVec 8) : p341_Vector →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ j, vector r j * v j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def p341_annihilatedBy (rows : List (BitVec 8)) (v : p341_Vector) : Bool :=
  rows.all fun r => decide (p341_rowFunctional r v = 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem masks_checked : ∀ a : Fin 256,
    let v := BitVec.ofFin a
    (inMask k14Masks.1 v = p341_annihilatedBy p341_kernelRows (vector v)) ∧
      (inMask k14Masks.2 v = p341_annihilatedBy p341_augmentationRows (vector v)) := by
  decide +kernel

private theorem mem_iff_annihilated {m : BitVec 256} (rows : List (BitVec 8))
    (hm : ∀ a, inMask m a = p341_annihilatedBy rows (vector a)) (v : p341_Vector) :
    carryMaskMem m v ↔ ∀ r ∈ rows, p341_rowFunctional r v = 0 := by
  let M : Submodule (ZMod 2) p341_Vector := ⨅ r : {r // r ∈ rows}, (p341_rowFunctional r.val).ker
  have hM (y : p341_Vector) : y ∈ M ↔ ∀ r ∈ rows, p341_rowFunctional r y = 0 := by
    simp [M,Submodule.mem_iInf,LinearMap.mem_ker]
  apply (carryMaskMem_iff (M := M) ?_).trans (hM v)
  intro a
  rw [hM,hm]
  simp [p341_annihilatedBy,List.all_eq_true]

private def p341_squareConstraint (j : Fin 4) (r : BitVec 8) : p341_Constraint :=
  (p341_rowFunctional r).comp (carryOffsets (squareLetters j))

private def p341_relatorConstraint (j : Fin 11) (r : BitVec 8) : p341_Constraint :=
  (p341_rowFunctional r).comp (carryOffsets (carryRelator j))

private def constraints : List p341_Constraint :=
  ((List.finRange 4).flatMap fun j => p341_kernelRows.map (p341_squareConstraint j)) ++
    (List.finRange 11).flatMap fun j => p341_augmentationRows.map (p341_relatorConstraint j)

private def orientationRows : Fin 8 → BitVec 32 := ![0,0,0,3,0,768,0,918]

private def orientation : p341_Offsets →ₗ[ZMod 2] p341_Vector where
  toFun x p := ∑ i : Fin 4, ∑ q : Fin 8,
    (if (orientationRows p).getLsbD (8 * i.val + q.val) then 1 else 0) * x i q
  map_add' a b := by
    funext p
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    funext p
    simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

private def correction (i : Fin 4) : p341_Offsets →ₗ[ZMod 2] p341_Vector :=
  LinearMap.proj i + (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (TreeSylowEight.bitAction (carryGenerator i))).comp orientation - orientation

private def p341_witnesses : Fin 20 → BitVec 97 := ![
  0, 0, 24758800785707605497982484480, 25107878116121329672178892800,
  64721959373253498468950867968, 0, 49536944384529045062760267776,
  84179922671405858693140447232, 30078981086376684838570688512, 69673719530395019568547364864,
  59842273675085674694311936, 54798189551491911231081545728, 55128831208760673840910041088,
  104299470774798581084381511680, 104357499214140083284767408128, 371745132829816992554811392,
  69675835593301202938632339456, 133716867204085317097880551424, 576460752303423488,
  104357499211834240275553714176]

private def p341_terms (mask : BitVec 97) : List p341_Constraint :=
  constraints.zipIdx.filterMap fun (f,n) => if mask.getLsbD n then some f else none

private theorem terms_subset_constraints (mask : BitVec 97) {f : p341_Constraint}
    (hf : f ∈ p341_terms mask) : f ∈ constraints := by
  obtain ⟨⟨g,n⟩,hg,hf⟩ := List.mem_filterMap.mp hf
  cases h : mask.getLsbD n
  · simp [h] at hf
  · have he : g = f := by simpa [h] using hf
    obtain ⟨hn,hg'⟩ := List.mem_zipIdx' hg
    rw [← he,hg']
    exact List.getElem_mem hn

private def witnessSum (i : Fin 4) (j : Fin 5) : p341_Constraint :=
  (p341_terms (p341_witnesses ⟨5 * i.val + j.val,by omega⟩)).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem witnesses_checked : ∀ (i : Fin 4) (j : Fin 5) (u : Fin 4) (v : Fin 8),
    (p341_rowFunctional (p341_kernelRows.get j)).comp (correction i) (Pi.single u (Pi.single v 1)) =
      witnessSum i j (Pi.single u (Pi.single v 1)) := by
  decide +kernel

private theorem p341_constraint_eq_of_basis {f g : p341_Constraint}
    (h : ∀ (i : Fin 4) (j : Fin 8), f (Pi.single i (Pi.single j 1)) = g (Pi.single i (Pi.single j 1))) :
    f = g := by
  apply LinearMap.pi_ext'
  intro i
  apply LinearMap.pi_ext
  intro j c
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide +kernel
  rcases h01 c with rfl | rfl
  · simp
  · exact h i j

private theorem sum_eq_zero (x : p341_Offsets) (l : List p341_Constraint) (h : ∀ f ∈ l, f x = 0) :
    l.sum x = 0 := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [List.sum_cons,LinearMap.add_apply,h f List.mem_cons_self,zero_add]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem k14_exists_source_orientation (x : Fin 4 → Fin 8 → ZMod 2)
    (hsq : ∀ j, carryMaskMem k14Masks.1 (carryOffsets (squareLetters j) x))
    (hrel : ∀ j, carryMaskMem k14Masks.2 (carryOffsets (carryRelator j) x)) :
    ∃ a : Fin 8 → ZMod 2, ∀ i, carryMaskMem k14Masks.1
      (x i + (fun j => a (TreeSylowEight.bitAction (carryGenerator i) j)) - a) := by
  let hK := mem_iff_annihilated p341_kernelRows (m := k14Masks.1)
    (fun a => by simpa using (masks_checked a.toFin).1)
  let hA := mem_iff_annihilated p341_augmentationRows (m := k14Masks.2)
    (fun a => by simpa using (masks_checked a.toFin).2)
  have hc (f : p341_Constraint) (hf : f ∈ constraints) : f x = 0 := by
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hK _).mp (hsq j) r hr
    · obtain ⟨j,_,hf⟩ := List.mem_flatMap.mp hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact (hA _).mp (hrel j) r hr
  refine ⟨orientation x,fun i => (hK _).mpr ?_⟩
  intro r hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  change (p341_rowFunctional (p341_kernelRows.get j)).comp (correction i) x = 0
  rw [p341_constraint_eq_of_basis (witnesses_checked i j)]
  exact sum_eq_zero x _ (fun f hf => hc f (terms_subset_constraints _ hf))

end Erdos1162.ExtraspecialBinaryModule
end M341

noncomputable section M398
namespace Erdos1162.BinaryParityGraphCommonShears

open AlgebraicNormalForm (monomialFunction digitSet commonShearFamily)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def commonShearRow (b : Fin 16) : Fin 16 → ZMod 2 :=
  Fin.append (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j, 0)))
    (fun j : Fin 8 => monomialFunction (digitSet b) (binaryCommonCoordinate (j, 0)) +
      monomialFunction (digitSet b) (binaryCommonCoordinate (j, 1)))

namespace Regular

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def sumBasis : Fin 1 → Fin 8 → ZMod 2 := RegularPairConfiguration.pairSumBasis

set_option maxRecDepth 10000 in
theorem exists_form_mask : ∀ phi : Fin 1 → ZMod 2,
    ∃ p : Fin 2, digitVector 1 p.val = phi := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem columns_eq : ∀ (p : Fin 2) (j : Fin 8),
    BinaryParityGraph.columns sumBasis (digitVector 1 p.val) j = digitVector 16 (RegularPairConfiguration.columnCode p j) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem matrix_eq (p : Fin 2) :
    BinaryParityGraph.matrix sumBasis (digitVector 1 p.val) = RegularPairConfiguration.columnInclusion p := by
  apply BinaryParityGraph.matrix_eq_of_columns
  intro j
  simpa only [RegularPairConfiguration.columnInclusion, linearMapOfCodes_single] using (columns_eq p j).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def cCoords : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
  linearMapOfCodes 8 ![0, 128, 64, 32, 16, 8, 4, 2, 0, 0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem zero_shear_eq : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
    RegularPairConfiguration.columnInclusion 0 (cCoords (commonShearRow b)) = commonShearRow b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem zero_shear_mem (b : Fin 16) (hb : digitSet b ∈ commonShearFamily) :
    commonShearRow b ∈ (RegularPairConfiguration.columnInclusion 0).range :=
  ⟨cCoords (commonShearRow b), zero_shear_eq b hb⟩

end Regular

namespace Extraspecial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def sumBasis : Fin 3 → Fin 8 → ZMod 2 := ExtraspecialPairConfiguration.pairSumBasis

set_option maxRecDepth 10000 in
theorem exists_form_mask : ∀ phi : Fin 3 → ZMod 2,
    ∃ p : Fin 8, digitVector 3 p.val = phi := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem columns_eq : ∀ (p : Fin 8) (j : Fin 10),
    BinaryParityGraph.columns sumBasis (digitVector 3 p.val) j = digitVector 16 (ExtraspecialPairConfiguration.columnCode p j) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem matrix_eq (p : Fin 8) :
    BinaryParityGraph.matrix sumBasis (digitVector 3 p.val) = ExtraspecialPairConfiguration.columnInclusion p := by
  apply BinaryParityGraph.matrix_eq_of_columns
  intro j
  simpa only [ExtraspecialPairConfiguration.columnInclusion, linearMapOfCodes_single] using (columns_eq p j).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def cCoords : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 10 → ZMod 2) :=
  linearMapOfCodes 10 ![0, 512, 256, 128, 64, 32, 16, 8, 7, 2, 0, 4, 0, 0, 0, 0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem zero_shear_eq : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
    ExtraspecialPairConfiguration.columnInclusion 0 (cCoords (commonShearRow b)) = commonShearRow b := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem zero_shear_mem (b : Fin 16) (hb : digitSet b ∈ commonShearFamily) :
    commonShearRow b ∈ (ExtraspecialPairConfiguration.columnInclusion 0).range :=
  ⟨cCoords (commonShearRow b), zero_shear_eq b hb⟩

end Extraspecial

end Erdos1162.BinaryParityGraphCommonShears
end M398

section M470
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

def CanonicalBinaryFixedWordBound (C : ℕ) (A : ℝ) : Prop :=
  ∀ {t : ℕ} (n : Fin t → ℕ) (U : ∀ i, Subgroup (Perm (Fin (n i)))) {b : ℕ},
    1 ≤ b → (∑ i, n i) = b → (∀ i, 0 < n i) → (∀ i, n i ≤ C) →
    (∀ i, IsPGroup 2 (U i)) → (∀ i x y, ∃ g : U i, g.val x = y) →
    (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
      (2:ℝ)^((b:ℝ)^2/16 + A*b*Real.logb 2 ((b:ℝ)+2) + 4)

theorem subdirect_card_le_of_factor_equiv {ι : Type*}
    {F K : ι → Type*} [∀ i, Group (F i)] [∀ i, Group (K i)] [Finite (SubdirectFamily K)]
    (e : ∀ i, F i ≃* K i) : Nat.card (SubdirectFamily F) ≤ Nat.card (SubdirectFamily K) := by
  let E := MulEquiv.piCongrRight e
  let f (S : SubdirectFamily F) : SubdirectFamily K := by
    refine ⟨S.val.map E.toMonoidHom, fun i y => ?_⟩
    obtain ⟨x,hx⟩ := S.property i ((e i).symm y)
    refine ⟨⟨E x.val,⟨x.val,x.property,rfl⟩⟩,?_⟩
    change x.val i = (e i).symm y at hx
    change e i (x.val i) = y
    rw [hx,MulEquiv.apply_symm_apply]
  apply Nat.card_le_card_of_injective f
  intro S T hST
  exact Subtype.ext (Subgroup.map_injective E.injective (congrArg Subtype.val hST))

theorem BinaryFixedWordBound.of_canonical {C : ℕ} {A : ℝ}
    (h : CanonicalBinaryFixedWordBound C A) : BinaryFixedWordBound C A := by
  intro t X _ U b hb hsum hne hC hbinary htrans
  let n (i : Fin t) := Nat.card (X i)
  let e (i : Fin t) : X i ≃ Fin (n i) := Finite.equivFin (X i)
  let V (i : Fin t) : Subgroup (Perm (Fin (n i))) := (U i).map (e i).permCongrHom.toMonoidHom
  let eG (i : Fin t) : U i ≃* V i := (e i).permCongrHom.subgroupMap (U i)
  have hn (i : Fin t) : 0 < n i :=
    let := hne i
    Nat.card_pos
  have hV (i : Fin t) : IsPGroup 2 (V i) := (hbinary i).of_equiv (eG i)
  have ht (i : Fin t) (x y : Fin (n i)) : ∃ g : V i, g.val x = y := by
    let := htrans i
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (U i) ((e i).symm x) ((e i).symm y)
    refine ⟨eG i g,?_⟩
    change g.val ((e i).symm x) = (e i).symm y at hg
    change e i (g.val ((e i).symm x)) = y
    rw [hg,Equiv.apply_symm_apply]
  have hcard := subdirect_card_le_of_factor_equiv eG
  exact (show (Nat.card (SubdirectFamily (fun i => ↥(U i))) : ℝ) ≤
    Nat.card (SubdirectFamily (fun i => ↥(V i))) by exact_mod_cast hcard).trans
      (h n V hb hsum hn hC hV ht)

end Erdos1162
end M470

section M485
open scoped BigOperators

namespace Erdos1162.SubdirectNormalGenQuarter

section FiniteOrder

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

private theorem normalGen_prefix_succ (H : SubdirectFamily F) (i : Fin t) :
    normalGenerationNumber (supportFiltration H.val (i.val + 1)) ≤
      normalGenerationNumber (supportFiltration H.val i.val) + normalGenerationNumber (leadingImage H.val i) := by
  let f := coordinateProjection H.val i
  have hker : supportFiltration H.val (i.val + 1) ⊓ f.ker = supportFiltration H.val i.val :=
    supportFiltration_succ_inf_ker H.val i
  apply normalGenerationNumber_le_add_of_le f (H.property i)
    (supportFiltration H.val (i.val + 1)) ?_ le_rfl
  rw [hker]

theorem normalGen_top_le_sum_diagonal (H : SubdirectFamily F) :
    normalGenerationNumber (⊤ : Subgroup H.val) ≤ ∑ i, normalGenerationNumber (leadingImage H.val i) := by
  classical
  have hprefix (m : ℕ) (hm : m ≤ t) :
      normalGenerationNumber (supportFiltration H.val m) ≤ ∑ j ∈ Finset.range m,
        if hj : j < t then normalGenerationNumber (leadingImage H.val ⟨j, hj⟩) else 0 := by
    induction m with
    | zero => simp [supportFiltration_zero, normalGenerationNumber_bot]
    | succ m ih =>
      have hmt : m < t := Nat.lt_of_succ_le hm
      rw [Finset.sum_range_succ, dite_eq_left hmt]
      exact (normalGen_prefix_succ F H ⟨m, hmt⟩).trans
        (Nat.add_le_add_right (ih hmt.le) _)
  rw [← supportFiltration_eq_top_of_le H.val le_rfl, Finset.sum_fin_eq_sum_range]
  exact hprefix t le_rfl

private theorem normalGen_top_le_quarter_fin (H : SubdirectFamily F) (weight : Fin t → ℕ)
    (hquarter : ∀ i (N : Subgroup (F i)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (normalGenerationNumber (⊤ : Subgroup H.val) : ℝ) ≤ (∑ i, (weight i : ℝ)) / 4 := by
  have h := normalGen_top_le_sum_diagonal F H
  calc
    _ ≤ ∑ i, (normalGenerationNumber (leadingImage H.val i) : ℝ) := by exact_mod_cast h
    _ ≤ ∑ i, (weight i : ℝ) / 4 :=
      Finset.sum_le_sum fun i _ =>
        hquarter i _ (IsSubdirect.normal_leadingImage H.property i)
    _ = _ := (Finset.sum_div _ _ _).symm

end FiniteOrder

theorem normalGen_top_le_quarter {I : Type} [Fintype I]
    (F : I → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (H : SubdirectFamily F) (weight : I → ℕ)
    (hquarter : ∀ i (N : Subgroup (F i)), N.Normal →
      (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (normalGenerationNumber (⊤ : Subgroup H.val) : ℝ) ≤ (∑ i, (weight i : ℝ)) / 4 := by
  classical
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let F' (i : Fin (Fintype.card I)) := F (e i)
  let E : (∀ i, F i) ≃* (∀ i, F' i) := reordering F e
  let H' : SubdirectFamily F' := ⟨H.val.map E.toMonoidHom, by
    intro i y
    obtain ⟨x, hx⟩ := H.property (e i) y
    exact ⟨⟨E x.val, Subgroup.mem_map_of_mem E.toMonoidHom x.property⟩, hx⟩⟩
  let eH : H.val ≃* H'.val := E.subgroupMap H.val
  have hgen := normalGenerationNumber_map_equiv eH (⊤ : Subgroup H.val)
  rw [Subgroup.map_top_of_surjective (eH : H.val →* H'.val) eH.surjective] at hgen
  have h := normalGen_top_le_quarter_fin F' H' (fun i => weight (e i))
    (fun i => hquarter (e i))
  rw [hgen] at h
  have hsum : (∑ i : Fin (Fintype.card I), (weight (e i) : ℝ)) =
      ∑ i : I, (weight i : ℝ) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rwa [hsum] at h

end Erdos1162.SubdirectNormalGenQuarter
end M485

section M492
open scoped commutatorElement

namespace Erdos1162.TreeSylowEight

def packetElements (m : Mask) : List Element :=
  ((List.finRange 128).map Element.mk).filter (maskHas m)

@[simp] theorem mem_packetElements (m : Mask) (x : Element) : x ∈ packetElements m ↔ maskHas m x := by
  constructor
  · intro h
    exact (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_,h⟩
    exact List.mem_map.mpr ⟨x.val,List.mem_finRange _,rfl⟩

abbrev Matches (m : Mask) (H : Subgroup Element) := ∀ x, maskHas m x ↔ x ∈ H

theorem matches_members {m : Mask} {G : Subgroup Element} (h : IndexTwoCensus.members G = maskRow m) :
    Matches m G := by
  intro x
  rw [← mem_maskRow,← h,IndexTwoCensus.mem_members]

theorem matches_card {m : Mask} {G : Subgroup Element} (h : Matches m G) :
    (maskRow m).card = Nat.card G := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (maskRow m) (fun x => mem_maskRow.trans (h x))).symm

def maskSubgroupCheck (m : Mask) : Bool :=
  maskHas m 1 && (packetElements m).all fun a =>
    (packetElements m).all fun b => maskHas m (a*b⁻¹)

def maskSubgroup (m : Mask) (h : maskSubgroupCheck m = true) : Subgroup Element := by
  simp only [maskSubgroupCheck,Bool.and_eq_true] at h
  exact Subgroup.ofDiv {x | maskHas m x} ⟨1,h.1⟩ (by
    intro a ha b hb
    exact List.all_eq_true.mp (List.all_eq_true.mp h.2 a
      ((mem_packetElements m a).mpr ha)) b ((mem_packetElements m b).mpr hb))

theorem maskSubgroup_matches (m : Mask) (h : maskSubgroupCheck m = true) :
    Matches m (maskSubgroup m h) := fun _ => Iff.rfl

def packetNormalCheck (g h : Mask) : Bool :=
  (packetElements g).all fun x => (packetElements h).all fun y => maskHas h (x*y*x⁻¹)

theorem packetNormalCheck_sound {g h : Mask} {G H : Subgroup Element}
    (hg : Matches g G) (hh : Matches h H) (hc : packetNormalCheck g h = true) :
    (H.comap G.subtype).Normal := by
  constructor
  intro a ha b
  exact (hh _).mp (List.all_eq_true.mp (List.all_eq_true.mp hc (b : Element)
    ((mem_packetElements _ _).mpr ((hg _).mpr b.property))) (a : Element)
    ((mem_packetElements _ _).mpr ((hh _).mpr ha)))

def packetSubproducts : List Element → List Element
  | [] => [1]
  | g :: gs => packetSubproducts gs ++ (packetSubproducts gs).map (g * ·)

private theorem subproducts_mem {H : Subgroup Element} {gs : List Element}
    (h : ∀ g ∈ gs, g ∈ H) : ∀ x ∈ packetSubproducts gs, x ∈ H := by
  induction gs with
  | nil => simp [packetSubproducts]
  | cons g gs ih =>
    have hs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    intro x hx
    simp only [packetSubproducts,List.mem_append,List.mem_map] at hx
    rcases hx with hx | ⟨y,hy,rfl⟩
    · exact hs x hx
    · exact H.mul_mem (h g (by simp)) (hs y hy)

def packetGenerationCheck (m : Mask) (gs : List Element) : Bool :=
  gs.all (maskHas m) && (packetElements m).all fun a => (packetSubproducts gs).contains a

theorem packetGenerator_mem {m : Mask} {gs : List Element}
    (h : packetGenerationCheck m gs = true) {g : Element} (hg : g ∈ gs) : maskHas m g := by
  simp only [packetGenerationCheck,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 g hg

theorem packetGenerationCheck_sound {m : Mask} {gs : List Element} {G H : Subgroup Element}
    (hm : Matches m H) (hHG : H ≤ G) (hcheck : packetGenerationCheck m gs = true) (K : Subgroup G)
    (hgen : ∀ x : G, (x : Element) ∈ gs → x ∈ K) : H.comap G.subtype ≤ K := by
  intro x hx
  have hm' := (hm _).mpr hx
  have hxword : (x : Element) ∈ packetSubproducts gs := by
    have hc := hcheck
    simp only [packetGenerationCheck,Bool.and_eq_true] at hc
    have h := List.all_eq_true.mp hc.2 (x : Element)
      ((mem_packetElements m (x : Element)).mpr hm')
    simpa using h
  have hK : (x : Element) ∈ K.map G.subtype := subproducts_mem (fun y hy => by
    have hyH := (hm y).mp (packetGenerator_mem hcheck hy)
    exact ⟨⟨y,hHG hyH⟩,hgen _ hy,rfl⟩) _ hxword
  exact (Subgroup.mem_map_iff_mem G.subtype_injective).mp hK

def packetGenComms (fs gs : List Element) (d : Mask) : Bool :=
  fs.all fun f => gs.all fun g => maskHas d ⁅f,g⁆

theorem packet_mixed_le {gm fm dm : Mask} {gs fs : List Element} {G F D : Subgroup Element}
    (hg : Matches gm G) (hf : Matches fm F) (hd : Matches dm D) (hFG : F ≤ G)
    (hggen : packetGenerationCheck gm gs = true) (hfgen : packetGenerationCheck fm fs = true)
    (hn : packetNormalCheck gm dm = true) (hcheck : packetGenComms fs gs dm = true) :
    ⁅F.comap G.subtype, (⊤ : Subgroup G)⁆ ≤ D.comap G.subtype := by
  let B := D.comap G.subtype
  let : B.Normal := packetNormalCheck_sound hg hd hn
  let q := QuotientGroup.mk' B
  have onGenerators (a b : G) (ha : (a : Element) ∈ fs) (hb : (b : Element) ∈ gs) :
      Commute (q a) (q b) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    change ((⁅a,b⁆ : G) : G ⧸ B) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact (hd _).mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck _ ha) _ hb)
  have generatedTop (a : G) (ha : (a : Element) ∈ fs) (b : G) : Commute (q b) (q a) := by
    let K := (Subgroup.centralizer ({q a} : Set (G ⧸ B))).comap q
    have htop := packetGenerationCheck_sound hg (le_refl G) hggen K (fun x hx =>
      Subgroup.mem_centralizer_singleton_iff.mpr (onGenerators a x ha hx).symm.eq)
    exact Subgroup.mem_centralizer_singleton_iff.mp
      (htop (show b ∈ G.comap G.subtype from b.property))
  apply Subgroup.commutator_le.mpr
  intro a ha b _
  let K := (Subgroup.centralizer ({q b} : Set (G ⧸ B))).comap q
  have hall := packetGenerationCheck_sound hf hFG hfgen K (fun x hx =>
    Subgroup.mem_centralizer_singleton_iff.mpr (generatedTop x hx b).symm.eq)
  change ⁅a,b⁆ ∈ B
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅a,b⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp (hall ha))

end Erdos1162.TreeSylowEight
end M492

noncomputable section M511
open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]

def isolated (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) : Subgroup (F i) :=
  imageOver H.val i {j | j ∉ S ∨ j = i}

theorem mem_isolated (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) (x : F i) :
    x ∈ isolated F H S i ↔
      ∃ h : H.val, h.val i = x ∧ ∀ j ∈ S, j ≠ i → h.val j = 1 := by
  rw [isolated,mem_imageOver]
  constructor
  · rintro ⟨h,hh,rfl,hU⟩
    exact ⟨⟨h,hh⟩,rfl,fun j hj hji => hU j (by simp [hj,hji])⟩
  · rintro ⟨h,rfl,hh⟩
    refine ⟨h.val,h.property,rfl,fun j hj => ?_⟩
    simp only [Set.mem_ofPred_eq,not_or,not_not] at hj
    exact hh j hj.1 hj.2

theorem isolated_normal (H : SubdirectFamily F) (S : Finset (Fin t)) (i : Fin t) :
    (isolated F H S i).Normal :=
  imageOver_normal (H.property i) _

theorem isolated_antitone (H : SubdirectFamily F) (i : Fin t) :
    Antitone (fun S => isolated F H S i) := by
  intro S T hST
  apply imageOver_mono
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj ⊢
  exact hj.imp (fun hn hS => hn (hST hS)) id

def laterLabels (e : Equiv.Perm (Fin t)) (m : ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun i => m ≤ ((e⁻¹ i : Fin t) : ℕ)

@[simp]
theorem mem_laterLabels (e : Equiv.Perm (Fin t)) (m : ℕ) (i : Fin t) :
    i ∈ laterLabels e m ↔ m ≤ ((e⁻¹ i : Fin t) : ℕ) := by
  simp [laterLabels]

theorem laterLabels_antitone (e : Equiv.Perm (Fin t)) : Antitone (laterLabels e) := by
  intro m n hmn i hi
  exact (mem_laterLabels e m i).mpr (hmn.trans ((mem_laterLabels e n i).mp hi))

def historyChainSystem (H : SubdirectFamily F) (e : Equiv.Perm (Fin t)) : ChainSystem F where
  chain i m := isolated F H (laterLabels e m) i
  monotone_chain i _ _ hmn := isolated_antitone F H i (laterLabels_antitone e (Fin.le_def.mp hmn))

@[simp]
theorem historyChainSystem_chain (H : SubdirectFamily F) (e : Equiv.Perm (Fin t)) (i m : Fin t) :
    (historyChainSystem F H e).chain i m = isolated F H (laterLabels e m) i :=
  rfl

theorem historyChainSystem_chain_normal (H : SubdirectFamily F) (e : Equiv.Perm (Fin t))
    (i m : Fin t) : ((historyChainSystem F H e).chain i m).Normal :=
  isolated_normal F H _ i

variable [∀ i, Finite (F i)]

abbrev Key := Equiv.Perm (Fin t) × ChainSystem F

theorem card_le_of_history_fibres (key : SubdirectFamily F → Key F) (K : ℕ) (B : ℝ)
    (hB₀ : 0 ≤ B)
    (hK : ∀ i, Nat.card (F i) ≤ K)
    (hB : ∀ q, (Nat.card {H : SubdirectFamily F // key H = q} : ℝ) ≤ B) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial*(t+1)^((2^K)*t) : ℕ)*B := by
  classical
  let : ∀ q, Fintype {H : SubdirectFamily F // key H = q} := fun _ => Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv key),Nat.card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _q : Key F, B := Finset.sum_le_sum (fun q _ => hB q)
    _ = (Fintype.card (Key F) : ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      rw [← Nat.card_eq_fintype_card]
      exact_mod_cast card_perm_prod_chainSystem_le F hK) hB₀

end Erdos1162.ActualNormalWordHistory
end M511

noncomputable section M520
open scoped Classical BigOperators

namespace Erdos1162.QuarterTableauSubdirectCount

private theorem menuFamily_card_le_quarter {t : ℕ} (G : Fin t → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (w : Fin t → ℕ) (S : OddSubdirectFamily G) (β : ℝ)
    (hwpos : ∀ i, 0 < w i)
    (hlogw : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ (w i : ℝ))
    (hβ : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ β)
    (hgen : ∀ i (N : Subgroup (G i)), N.Normal → (normalGenerationNumber N : ℝ) ≤ (w i : ℝ) / 4) :
    (Nat.card ((signature S.1 w).2.tableauFamily (signature S.1 w).1) : ℝ) ≤
      (2 : ℝ) ^ ((∑ i, (w i : ℝ)) ^ 2 / 16 + (t : ℝ) * β ^ 2) := by
  let σ := (signature S.1 w).1
  let C := (signature S.1 w).2
  let γ := densitySequence S.1 w σ
  let ν : Fin t → ℝ := fun j => (w (σ j) : ℝ)
  let d : Fin t → ℝ := fun k => (normalGenerationNumber (C.chain (σ k) k) : ℝ)
  have hlogw' : ∀ i, Real.logb 2 (Nat.card (G i)) ≤ 1 * w i := fun i => by
    rw [one_mul]
    exact hlogw i
  have hγ0 : ∀ k, 0 ≤ γ k := densitySequence_nonneg S.1 w σ
  have hγ1 : ∀ k, γ k ≤ 1 := densitySequence_le S.1 hwpos hlogw' σ
  have hγmono : Monotone γ := (isDensityOrder_densityOrder S.1 w).monotone_densitySequence hwpos

  have hd : ∀ k, d k ≤ ν k / 4 := fun k =>
    hgen (σ k) (C.chain (σ k) k) (signature_chain_normal (H := S.1) S.2.1 w (σ k) k)
  have hentropy := card_tableauFamily_le_two_rpow (fun k => C.chain (σ k) k)
    (fun k j => C.chain (σ j) k) γ ν
    (fun _ _ hjk => logb_card_signature_chain_le_densitySequence_mul S.1 hwpos hjk)
    (logb_card_signature_chain_eq_densitySequence_mul S.1 hwpos)
  have hcost : ∑ k, 1 * γ k * ν k * d k ≤ (t : ℝ) * β ^ 2 := by
    have h := sum_logb_card_mul_normalGenerationNumber_le (fun k => C.chain (σ k) k)
      (fun k => hβ (σ k))
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) h
    rw [one_mul]
    exact congrArg (· * d k) (logb_card_signature_chain_eq_densitySequence_mul S.1 hwpos k).symm
  have hsum := sum_le_mul_add_of_tableauEnergy_le zero_le_one hcost
    (tableauEnergy_le_sq_div_sixteen hγ0 hγ1 (fun j => Nat.cast_nonneg _) hγmono hd)
  simp only [one_mul] at hsum
  have hperm : ∑ j, ν j = ∑ i : Fin t, (w i : ℝ) := Equiv.sum_comp σ (fun i => (w i : ℝ))
  rw [hperm] at hsum
  exact hentropy.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hsum)

theorem card_subdirectFamily_le_quarter {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)]
    [∀ i, Finite (F i)] (weight : Fin t → ℕ) [∀ i, Group.IsNilpotent (F i)] (B : ℝ) (K : ℕ)
    (hpos : ∀ i, 0 < weight i) (hcard : ∀ i, Nat.card (F i) ≤ 2 ^ weight i)
    (hB : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ B) (hK : ∀ i, Nat.card (F i) ≤ K)
    (hgen : ∀ i (N : Subgroup (F i)), N.Normal → (normalGenerationNumber N : ℝ) ≤ (weight i : ℝ) / 4) :
    (Nat.card (SubdirectFamily F) : ℝ) ≤ (t.factorial * (t + 1) ^ ((2 ^ K) * t) : ℕ) *
      (2 : ℝ) ^ ((∑ i, (weight i : ℝ)) ^ 2 / 16 + (t : ℝ) * B ^ 2) := by
  have hlogw : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ (weight i : ℝ) := by
    intro i
    have hpos' : (0 : ℝ) < Nat.card (F i) := by exact_mod_cast Nat.card_pos
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos', Real.rpow_natCast]
    exact_mod_cast hcard i
  have hbound0 : 0 ≤ (2 : ℝ) ^ ((∑ i, (weight i : ℝ)) ^ 2 / 16 + (t : ℝ) * B ^ 2) := by
    positivity

  have hinj : Nat.card (SubdirectFamily F) ≤ Nat.card (OddSubdirectFamily F) :=
    Nat.card_le_card_of_injective (fun S => ⟨S.val, S.property, inferInstance⟩)
      (fun S T h => by
        have hval := congrArg (fun x : OddSubdirectFamily F => x.val) h
        exact Subtype.ext hval)
  have hcount := card_oddSubdirectFamily_le_of_card_tableauFamily_le hK weight hbound0
    (fun S => menuFamily_card_le_quarter F weight S B hpos hlogw hB hgen)
  exact_mod_cast (Nat.cast_le.mpr hinj).trans hcount

end Erdos1162.QuarterTableauSubdirectCount
end M520

noncomputable section M543
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open AlgebraicNormalForm (digitSDiff)
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem generated_of_triangular_leading_shears {k : ℕ}
    (T : TriangularCoordinates F.blockPerm.range I 4)
    (A : Finset (Finset (Fin 4))) (chain : Fin 32 → Fin k)
    (hchain : ∀ a b : TwoLayerMonomial, TwoLayerMonomial.positionEquiv b ≤ TwoLayerMonomial.positionEquiv a →
      chain (TwoLayerMonomial.positionEquiv a) = chain (TwoLayerMonomial.positionEquiv b) → RaisingRelation A a b)
    (hshears : ∀ c : Fin 16, digitSet c ∈ A →
      ∃ u : F.blockKernel, IsLeadingPosition
        (ungradedCoordinates T.labelEquiv (F.displacement u)) c)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M k := by
  let e := T.labelEquiv
  let C := (F.twoLayerCoordinateVector e).toLinearMap
  apply generated_of_leading_chains U M hM C (F.twoLayerCoordinateVector e).injective chain
  intro v _ a b hba hsame hv
  obtain ⟨⟨l, a⟩, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective a
  obtain ⟨⟨r, b⟩, rfl⟩ := TwoLayerMonomial.positionEquiv.surjective b
  have hr := hchain (l, a) (r, b) hba hsame
  have hvspan := mem_translateSpan_self U v
  cases l
  · cases r
    · change digitSet b ⊆ digitSet a at hr
      exact F.exists_translate_hasLeading_of_support_subset T v v hvspan .lower a b hr hv
    · exact (not_raisingRelation_lower_upper hr).elim
  · cases r
    · change digitSet b \ digitSet a ∈ A at hr
      let c := digitSDiff b a
      have hc : digitSet c = digitSet b \ digitSet a := digitSet_digitSDiff b a
      obtain ⟨u, hu⟩ := hshears c (hc.symm ▸ hr)
      have hdisj : Disjoint (digitSet c) (digitSet a) := by
        rw [hc]
        exact Finset.sdiff_disjoint
      have hlead : IsLeadingCoordinate C (shift (u.val⁻¹) v - v) (TwoLayerMonomial.positionEquiv (.lower, digitUnion c a)) :=
        F.hasLeading_stackedPairCoordinates_shift_sub_of_ker e u v c a hu hdisj hv
      have hb : digitSet b ⊆ digitSet (digitUnion c a) := by
        rw [digitSet_digitUnion, hc]
        intro j hj
        by_cases hja : j ∈ digitSet a
        · exact Finset.mem_union_right _ hja
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hja⟩)
      exact F.exists_translate_hasLeading_of_support_subset T v _ (shift_sub_mem_translateSpan U v _ hvspan)
        .lower (digitUnion c a) b hb hlead
    · change digitSet b ⊆ digitSet a at hr
      exact F.exists_translate_hasLeading_of_support_subset T v v hvspan .upper a b hr hv

end Erdos1162.CyclicBlockCoordinates
end M543

noncomputable section M555
namespace Erdos1162.CyclicBlockCoordinates

open AlgebraicNormalForm BinaryMaximalLeadingWidth
open BinaryPermutationGeneration

variable {X I : Type} {U : Subgroup (Equiv.Perm X)} (F : CyclicBlockCoordinates U 2 I)

theorem top_hasLeading_shift_sub_extra
    (e : I ≃ Fin 16) (u : U)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (w : I → ZMod 2) (a : Fin 16)
    (hw : IsLeadingCoordinate (ungradedCoordinates e) w a)
    (hodd : a.val % 2 = 1) (hsmall : a.val < 8) :
    let : MulAction U I := MulAction.compHom I F.blockPerm
    IsLeadingCoordinate (ungradedCoordinates e) (shift u w - w)
      (shearTarget a) := by
  let : MulAction U I := MulAction.compHom I F.blockPerm
  let z : Fin 16 → ZMod 2 := fun j => w (e.symm j)
  have hrow : (fun j => (shift u w - w) (e.symm j)) = (fun j => z (shear j)) - z := by
    funext j
    change w (F.blockPerm u⁻¹ (e.symm j)) - w (e.symm j) = _
    rw [hu]
    rfl
  have he : ungradedCoordinates e (shift u w - w) =
      pullbackDifference shear (ungradedCoordinates e w) := by
    change moebiusTransform (fun j => (shift u w - w) (e.symm j)) =
      moebiusTransform ((fun j => moebiusTransform (moebiusTransform z) (shear j)) - moebiusTransform (moebiusTransform z))
    rw [hrow, moebiusTransform_involutive]
  change IsLeadingPosition
    (ungradedCoordinates e (shift u w - w)) (shearTarget a)
  rw [he]
  have hdigits := zero_mem_digitSet_and_three_notMem_digitSet_iff.mpr ⟨hodd, hsmall⟩
  exact isLeadingPosition_pullbackDifference_shear hw hdigits.1 hdigits.2

theorem pair_hasLeading_shift_sub_extra
    (e : I ≃ Fin 16) (u : U)
    (hu : ∀ j, F.blockPerm u⁻¹ (e.symm j) = e.symm (shear j))
    (w : X → ZMod 2) (a : Fin 16) (layer : Bool)
    (hw : IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap w
      (if layer then Fin.natAdd 16 a else Fin.castAdd 16 a))
    (hodd : a.val % 2 = 1) (hsmall : a.val < 8) :
    IsLeadingCoordinate (F.twoLayerCoordinateVector e).toLinearMap
      (shift u w - w)
      (if layer then Fin.natAdd 16 (shearTarget a) else Fin.castAdd 16 (shearTarget a)) := by
  obtain ⟨A, hcoord⟩ := F.pairPolynomialCoordinates_shift_sub_eq_pullbackDifference e u shear hu w
  let z := (F.pairPolynomialCoordinates e w).1
  let s := (F.pairPolynomialCoordinates e w).2
  let D := pullbackDifference shear
  have hdigits := zero_mem_digitSet_and_three_notMem_digitSet_iff.mpr ⟨hodd, hsmall⟩
  change IsLeadingPosition (stackingEquiv
    (F.pairPolynomialCoordinates e (shift u w - w))) _
  rw [hcoord]
  cases layer
  · change IsLeadingPosition (Fin.append (D z + A s) (D s))
      (Fin.castAdd 16 (shearTarget a))
    have hz : IsLeadingPosition (Fin.append z s) (Fin.castAdd 16 a) := hw
    obtain ⟨hz, hs⟩ := isLeadingPosition_append_castAdd_iff.mp hz
    rw [hs, map_zero, map_zero, add_zero]
    exact isLeadingPosition_append_castAdd_iff.mpr
      ⟨isLeadingPosition_pullbackDifference_shear hz hdigits.1 hdigits.2, rfl⟩
  · change IsLeadingPosition (Fin.append (D z + A s) (D s))
      (Fin.natAdd 16 (shearTarget a))
    have hs : IsLeadingPosition (Fin.append z s) (Fin.natAdd 16 a) := hw
    exact isLeadingPosition_append_natAdd_iff.mpr
      (isLeadingPosition_pullbackDifference_shear (isLeadingPosition_append_natAdd_iff.mp hs) hdigits.1 hdigits.2)

end Erdos1162.CyclicBlockCoordinates
end M555

section M558
namespace Erdos1162.BinaryHeadFourChainCertificate

def translateOp : BinaryHeadThreeTopPaths.HeadMove → Op 3
  | .deletion i => .derivative i
  | .target => .extra
  | .shear k => .shear k

theorem shearLabelStep_translateOp (c : Fin 36) (op : BinaryHeadThreeTopPaths.HeadMove)
    (a : AlgebraicNormalForm.TwoLayerMonomial) :
    shearLabelStep (AlgebraicNormalForm.unrelatedTriple c) (translateOp op) a =
      AlgebraicNormalForm.labelStep (AlgebraicNormalForm.unrelatedTriple c) op a := by
  obtain ⟨ℓ,a⟩ := a
  cases op with
  | deletion i =>
    rw [translateOp,shearLabelStep_derivative,AlgebraicNormalForm.labelStep_deletion]
  | target =>
    rw [translateOp,shearLabelStep_extra,AlgebraicNormalForm.labelStep_target]
  | shear k =>
    rw [translateOp,shearLabelStep_shear,AlgebraicNormalForm.labelStep_shear,
      AlgebraicNormalForm.digitUnion_comm]

private theorem step_translateOp (c : Fin 36) (op : BinaryHeadThreeTopPaths.HeadMove) (a : Fin 32) :
    step (AlgebraicNormalForm.unrelatedTriple c) (translateOp op) a =
      AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c) op a := by
  rw [step,AlgebraicNormalForm.labelPositionStep,shearLabelStep_translateOp,
    AlgebraicNormalForm.TwoLayerMonomial.coe_positionEquiv]

theorem runSteps_translateOp (c : Fin 36) (ops : List BinaryHeadThreeTopPaths.HeadMove) (a : Fin 32) :
    runSteps (step (AlgebraicNormalForm.unrelatedTriple c)) (ops.map translateOp) a =
      BinaryHeadThreeTopPaths.runMoves
        (AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c)) ops a := by
  induction ops generalizing a with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons,runSteps,BinaryHeadThreeTopPaths.runMoves,step_translateOp]
    cases h : AlgebraicNormalForm.labelPositionStep (AlgebraicNormalForm.unrelatedTriple c) op a with
    | none => rfl
    | some b => exact ih b

theorem exists_generic_pair_path_of_same_colour_rank_le (c : Fin 36) (a b : Fin 32)
    (hcolour : AlgebraicNormalForm.chainColour c a = AlgebraicNormalForm.chainColour c b)
    (hrank : AlgebraicNormalForm.chainRank c a ≤ AlgebraicNormalForm.chainRank c b) :
    ∃ ops : List (Op 3), runSteps (step (AlgebraicNormalForm.unrelatedTriple c)) ops a = some b := by
  obtain ⟨ops,hops⟩ :=
    AlgebraicNormalForm.exists_runMoves_eq_of_chainColour_eq hcolour hrank
  exact ⟨ops.map translateOp,(runSteps_translateOp c ops a).trans hops⟩

end Erdos1162.BinaryHeadFourChainCertificate
end M558
