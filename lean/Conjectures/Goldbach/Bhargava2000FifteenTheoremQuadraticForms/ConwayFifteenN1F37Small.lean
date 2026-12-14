import Mathlib

/- Copyright 2026 Kenta Kitamura. Apache License, Version 2.0.
Adapted from KitaKen1/lean-eval-conway-schneeberger-fifteen for this task. -/

namespace LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1

/-! A compact kernel-checked certificate for the finite part of `F3_7`.
Only the 328 values not handled by the affine shift carry direct witnesses. -/

def qF37Small {R : Type*} [CommRing R] (x y z w : R) : R :=
  x ^ 2 + 2 * y ^ 2 + 2 * y * z + 4 * z ^ 2 + 4 * z * w + 7 * w ^ 2

def ValidF37Nat (N T : ℕ) : Prop :=
  ((Nat.mod T 8 = 0 ∨ Nat.mod T 8 = 4) ∧ (Nat.mod N 8 = 6 ∨ Nat.mod N 8 = 7)) ∨
  ((Nat.mod T 8 = 1 ∨ Nat.mod T 8 = 3 ∨ Nat.mod T 8 = 5 ∨ Nat.mod T 8 = 7) ∧
    (Nat.mod N 8 = 0 ∨ Nat.mod N 8 = 1 ∨ Nat.mod N 8 = 2 ∨ Nat.mod N 8 = 4 ∨ Nat.mod N 8 = 5)) ∨
  ((Nat.mod T 8 = 2 ∨ Nat.mod T 8 = 6) ∧
    (Nat.mod N 8 = 0 ∨ Nat.mod N 8 = 2 ∨ Nat.mod N 8 = 3 ∨ Nat.mod N 8 = 5 ∨
      Nat.mod N 8 = 6 ∨ Nat.mod N 8 = 7))

def RegularF37Nat (N T : ℕ) : Prop :=
  ValidF37Nat N T ∧ 0 < N - 123 * T ^ 2 ∧
    Nat.mod (N - 123 * T ^ 2) 9 ≠ 0 ∧ Nat.mod (N - 123 * T ^ 2) 9 ≠ 6

def SixF37Nat (N T : ℕ) : Prop :=
  ValidF37Nat N T ∧ 0 < N - 123 * T ^ 2 ∧
    9 ∣ N - 123 * T ^ 2 ∧
    Nat.mod (N - 123 * T ^ 2) 81 ≠ 0 ∧ Nat.mod (N - 123 * T ^ 2) 81 ≠ 54

private instance (N T : ℕ) : Decidable (ValidF37Nat N T) := by
  unfold ValidF37Nat
  infer_instance

private instance (N T : ℕ) : Decidable (RegularF37Nat N T) := by
  unfold RegularF37Nat
  infer_instance

private instance (N T : ℕ) : Decidable (SixF37Nat N T) := by
  unfold SixF37Nat
  infer_instance

def smallDirectF37 (n : Fin 12301) : Option (ℤ × ℤ × ℤ × ℤ) :=
  match n.val with
  | 1 => some (1, 0, 0, 0)
  | 2 => some (0, 1, 0, 0)
  | 3 => some (1, 1, 0, 0)
  | 4 => some (2, 0, 0, 0)
  | 5 => some (1, 1, (-1), 0)
  | 6 => some (2, 1, 0, 0)
  | 8 => some (2, 1, (-1), 0)
  | 10 => some (1, 1, 0, 1)
  | 11 => some (3, 1, 0, 0)
  | 12 => some (2, 2, 0, 0)
  | 13 => some (3, 1, (-1), 0)
  | 15 => some (2, 2, (-1), 1)
  | 16 => some (4, 0, 0, 0)
  | 17 => some (3, 2, 0, 0)
  | 19 => some (2, 2, 0, 1)
  | 20 => some (4, 1, (-1), 0)
  | 21 => some (0, 3, (-2), 1)
  | 24 => some (4, 2, 0, 0)
  | 25 => some (4, 1, 0, 1)
  | 26 => some (2, 3, (-2), 0)
  | 28 => some (3, 3, (-1), 1)
  | 29 => some (4, 1, (-2), 1)
  | 32 => some (4, 3, (-1), 0)
  | 33 => some (3, 1, (-1), 2)
  | 34 => some (4, 3, 0, 0)
  | 35 => some (4, 3, (-1), 1)
  | 37 => some (4, 3, (-2), 1)
  | 40 => some (4, 1, (-1), 2)
  | 41 => some (4, 3, 0, 1)
  | 42 => some (4, 1, (-2), 2)
  | 43 => some (4, 3, (-1), (-1))
  | 44 => some (4, 4, (-1), 0)
  | 48 => some (4, 4, 0, 0)
  | 49 => some (3, 3, (-3), 2)
  | 50 => some (4, 3, (-2), 2)
  | 51 => some (2, 5, (-1), 1)
  | 52 => some (4, 3, (-1), 2)
  | 53 => some (4, 3, (-2), (-1))
  | 56 => some (4, 3, (-3), 2)
  | 57 => some (3, 4, (-1), 2)
  | 58 => some (3, 3, (-4), 1)
  | 59 => some (3, 5, 0, 0)
  | 60 => some (4, 5, (-1), 0)
  | 61 => some (4, 5, (-2), 1)
  | 64 => some (4, 4, (-1), 2)
  | 65 => some (4, 3, (-4), 1)
  | 66 => some (4, 5, 0, 0)
  | 67 => some (4, 5, (-3), 1)
  | 68 => some (4, 3, (-1), (-2))
  | 69 => some (4, 1, (-2), 3)
  | 73 => some (4, 5, 0, 1)
  | 74 => some (4, 5, (-2), 2)
  | 75 => some (4, 2, (-1), 3)
  | 76 => some (4, 5, (-3), 2)
  | 77 => some (4, 5, (-2), (-1))
  | 78 => some (2, 5, (-4), 0)
  | 80 => some (4, 6, (-1), 0)
  | 82 => some (4, 3, (-2), (-2))
  | 83 => some (4, 6, (-1), 1)
  | 84 => some (3, 6, (-1), (-1))
  | 85 => some (3, 6, (-2), 2)
  | 87 => some (4, 4, (-2), 3)
  | 88 => some (4, 6, 0, 0)
  | 89 => some (4, 3, (-4), 3)
  | 91 => some (4, 6, (-1), (-1))
  | 92 => some (4, 6, (-2), 2)
  | 93 => some (3, 6, (-1), 2)
  | 96 => some (4, 5, (-1), (-2))
  | 97 => some (4, 3, 0, 3)
  | 98 => some (3, 5, (-4), 3)
  | 100 => some (4, 6, (-1), 2)
  | 101 => some (4, 7, (-2), 1)
  | 104 => some (4, 7, (-1), 0)
  | 105 => some (4, 5, (-4), 3)
  | 106 => some (4, 5, (-2), (-2))
  | 107 => some (4, 7, (-1), 1)
  | 109 => some (3, 6, 0, 2)
  | 112 => some (4, 7, (-3), 2)
  | 113 => some (4, 7, (-4), 1)
  | 114 => some (4, 7, 0, 0)
  | 115 => some (4, 7, (-1), (-1))
  | 116 => some (4, 6, 0, 2)
  | 120 => some (4, 2, (-1), 4)
  | 121 => some (4, 7, 0, 1)
  | 122 => some (4, 7, (-4), 0)
  | 123 => some (3, 5, (-6), 2)
  | 129 => some (4, 5, 0, 3)
  | 131 => some (4, 7, (-5), 1)
  | 138 => some (4, 5, (-4), 4)
  | 139 => some (3, 7, (-2), (-2))
  | 147 => some (4, 7, (-5), 3)
  | 150 => some (4, 5, (-4), (-2))
  | 155 => some (4, 9, (-3), 1)
  | 156 => some (4, 5, (-1), 4)
  | 159 => some (4, 8, (-3), 3)
  | 163 => some (4, 2, (-3), 5)
  | 165 => some (4, 7, (-6), 3)
  | 177 => some (4, 7, 0, 3)
  | 179 => some (4, 9, (-3), (-1))
  | 187 => some (4, 10, (-3), 1)
  | 192 => some (4, 10, (-2), 0)
  | 195 => some (3, 9, (-2), (-2))
  | 201 => some (4, 5, (-4), (-3))
  | 203 => some (4, 10, (-1), 1)
  | 204 => some (4, 10, (-2), 2)
  | 210 => some (3, 7, (-4), 5)
  | 211 => some (4, 10, (-1), (-1))
  | 219 => some (4, 10, (-3), 3)
  | 222 => some (4, 7, (-8), 2)
  | 227 => some (4, 9, (-7), 3)
  | 228 => some (4, 11, (-3), 0)
  | 231 => some (4, 10, (-2), 3)
  | 235 => some (4, 11, (-5), 1)
  | 237 => some (4, 7, (-2), 5)
  | 251 => some (4, 11, (-1), (-1))
  | 258 => some (4, 11, 0, 0)
  | 259 => some (4, 9, (-3), (-3))
  | 264 => some (3, 12, (-2), 1)
  | 267 => some (4, 7, (-5), (-3))
  | 273 => some (4, 7, (-8), 5)
  | 275 => some (4, 11, (-5), (-1))
  | 282 => some (4, 11, (-4), 4)
  | 283 => some (4, 9, (-7), 5)
  | 285 => some (4, 5, (-6), (-3))
  | 291 => some (4, 11, (-1), 3)
  | 294 => some (4, 11, (-4), (-2))
  | 299 => some (4, 7, (-1), (-5))
  | 300 => some (4, 11, (-7), 4)
  | 303 => some (4, 2, (-4), 7)
  | 307 => some (4, 13, (-3), 1)
  | 309 => some (4, 7, (-6), (-3))
  | 323 => some (4, 11, (-5), 5)
  | 331 => some (4, 13, (-3), (-1))
  | 336 => some (4, 11, (-1), 4)
  | 339 => some (4, 13, (-3), 3)
  | 345 => some (4, 11, (-4), (-3))
  | 347 => some (4, 13, (-7), 3)
  | 354 => some (4, 13, 0, 0)
  | 355 => some (4, 14, (-3), 1)
  | 363 => some (3, 11, 0, 4)
  | 366 => some (4, 13, (-8), 2)
  | 371 => some (4, 14, (-5), 3)
  | 372 => some (4, 10, (-3), 6)
  | 375 => some (4, 14, (-4), 3)
  | 379 => some (4, 14, (-3), (-1))
  | 381 => some (4, 11, (-10), 3)
  | 395 => some (4, 14, (-1), (-1))
  | 403 => some (4, 15, (-5), 1)
  | 408 => some (4, 14, 0, 0)
  | 411 => some (4, 13, (-3), (-3))
  | 417 => some (4, 13, 0, 3)
  | 419 => some (4, 15, (-5), 3)
  | 420 => some (4, 14, (-1), (-2))
  | 426 => some (3, 15, (-4), (-1))
  | 427 => some (4, 13, (-3), 5)
  | 435 => some (4, 14, (-1), 3)
  | 438 => some (4, 11, (-10), 0)
  | 443 => some (4, 15, (-1), 1)
  | 444 => some (4, 13, (-9), 0)
  | 447 => some (4, 13, (-5), (-3))
  | 451 => some (4, 15, (-1), (-1))
  | 453 => some (4, 13, (-2), 5)
  | 467 => some (3, 5, (-10), (-2))
  | 475 => some (4, 15, (-9), 3)
  | 480 => some (4, 16, (-2), 0)
  | 483 => some (4, 13, (-11), 3)
  | 489 => some (4, 11, (-4), (-5))
  | 491 => some (4, 15, (-1), 3)
  | 498 => some (4, 7, (-8), (-4))
  | 507 => some (4, 13, (-11), 5)
  | 516 => some (4, 14, (-4), 6)
  | 525 => some (4, 17, (-6), 3)
  | 552 => some (4, 17, (-7), 4)
  | 561 => some (4, 13, (-8), (-3))
  | 570 => some (4, 17, (-4), 4)
  | 579 => some (4, 14, (-1), (-5))
  | 588 => some (4, 16, (-6), 6)
  | 597 => some (4, 17, (-10), 3)
  | 609 => some (3, 18, (-5), 4)
  | 624 => some (4, 16, (-2), (-4))
  | 627 => some (4, 17, (-3), (-3))
  | 633 => some (4, 17, (-4), (-3))
  | 642 => some (4, 17, (-6), 6)
  | 651 => some (4, 19, (-5), 3)
  | 654 => some (4, 19, (-6), 0)
  | 660 => some (4, 19, (-3), 0)
  | 669 => some (4, 17, (-6), (-3))
  | 696 => some (4, 13, (-5), (-6))
  | 705 => some (4, 19, (-8), 5)
  | 714 => some (3, 17, (-12), 1)
  | 723 => some (4, 19, (-5), 5)
  | 732 => some (4, 20, (-3), 0)
  | 735 => some (4, 20, (-4), 3)
  | 741 => some (4, 7, (-2), (-9))
  | 768 => some (4, 20, (-4), 4)
  | 777 => some (4, 19, (-12), 3)
  | 786 => some (4, 11, (-16), 4)
  | 795 => some (3, 21, (-8), 4)
  | 804 => some (4, 19, (-11), 0)
  | 813 => some (4, 19, (-2), 5)
  | 825 => some (4, 13, (-12), (-3))
  | 840 => some (4, 19, (-3), 6)
  | 849 => some (4, 19, (-8), (-3))
  | 852 => some (4, 22, (-5), 2)
  | 858 => some (4, 19, (-12), 0)
  | 867 => some (4, 22, (-5), 3)
  | 870 => some (4, 17, (-4), (-6))
  | 876 => some (4, 20, (-1), 4)
  | 885 => some (4, 19, (-14), 5)
  | 912 => some (4, 22, (-2), 0)
  | 921 => some (4, 13, 0, 9)
  | 930 => some (4, 19, (-8), (-4))
  | 939 => some (4, 23, (-9), 3)
  | 948 => some (4, 23, (-7), 4)
  | 951 => some (4, 22, (-2), 3)
  | 957 => some (4, 23, (-10), 3)
  | 984 => some (4, 23, (-9), 0)
  | 993 => some (4, 19, (-12), 9)
  | 1002 => some (4, 23, (-4), 4)
  | 1011 => some (4, 17, (-15), 9)
  | 1020 => some (4, 23, (-9), 6)
  | 1029 => some (4, 17, (-10), (-5))
  | 1056 => some (4, 23, (-13), 4)
  | 1059 => some (4, 23, (-13), 3)
  | 1065 => some (4, 23, (-4), (-3))
  | 1068 => some (4, 23, (-1), (-2))
  | 1074 => some (4, 23, 0, 0)
  | 1083 => some (4, 23, (-1), 3)
  | 1092 => some (4, 23, (-13), 6)
  | 1101 => some (4, 25, (-6), 3)
  | 1155 => some (4, 25, (-11), 5)
  | 1227 => some (4, 23, (-1), (-5))
  | 1257 => some (4, 23, (-16), 7)
  | 1275 => some (4, 26, (-3), 3)
  | 1299 => some (4, 25, (-15), 3)
  | 1302 => some (4, 23, (-4), (-6))
  | 1371 => some (4, 26, (-1), 3)
  | 1383 => some (4, 28, (-6), 3)
  | 1443 => some (4, 25, (-15), 9)
  | 1473 => some (4, 13, (-12), 15)
  | 1500 => some (4, 29, (-9), 0)
  | 1515 => some (4, 26, (-1), (-5))
  | 1518 => some (4, 29, (-10), 0)
  | 1587 => some (4, 29, (-3), 3)
  | 1599 => some (4, 29, (-13), 7)
  | 1659 => some (4, 31, (-9), 3)
  | 1707 => some (4, 26, (-3), 9)
  | 1716 => some (4, 31, (-5), 2)
  | 1731 => some (4, 31, (-5), 3)
  | 1803 => some (4, 31, (-5), 5)
  | 1875 => some (4, 31, (-9), (-3))
  | 1905 => some (4, 31, (-12), 9)
  | 1923 => some (4, 29, (-19), 9)
  | 1947 => some (4, 31, (-9), 9)
  | 1950 => some (4, 29, 0, 6)
  | 2019 => some (4, 34, (-11), 5)
  | 2091 => some (4, 34, (-5), 3)
  | 2121 => some (4, 35, (-12), 3)
  | 2148 => some (4, 31, (-21), 6)
  | 2163 => some (4, 34, (-5), 5)
  | 2235 => some (4, 34, (-11), 9)
  | 2307 => some (4, 31, (-17), (-3))
  | 2355 => some (4, 37, (-11), 3)
  | 2364 => some (4, 37, (-11), 2)
  | 2379 => some (4, 37, (-11), 5)
  | 2451 => some (4, 35, (-1), 3)
  | 2523 => some (4, 25, (-15), (-9))
  | 2553 => some (4, 31, (-8), (-9))
  | 2571 => some (4, 38, (-13), 7)
  | 2595 => some (4, 37, (-3), 3)
  | 2667 => some (4, 37, (-3), (-3))
  | 2739 => some (4, 38, (-3), 3)
  | 2769 => some (4, 31, (-12), (-9))
  | 2796 => some (4, 40, (-8), 2)
  | 2811 => some (4, 38, (-3), (-3))
  | 2883 => some (4, 38, (-1), 3)
  | 2955 => some (4, 37, (-23), 3)
  | 3003 => some (4, 37, (-23), 11)
  | 3012 => some (4, 40, (-3), 0)
  | 3027 => some (4, 38, (-1), (-5))
  | 3099 => some (4, 41, (-19), 3)
  | 3171 => some (4, 38, (-3), 9)
  | 3219 => some (4, 43, (-9), 3)
  | 3243 => some (4, 43, (-17), 5)
  | 3315 => some (4, 41, (-7), 9)
  | 3387 => some (4, 43, (-5), 3)
  | 3459 => some (4, 43, (-5), 5)
  | 3531 => some (4, 35, (-1), 13)
  | 3603 => some (4, 31, (-5), (-15))
  | 3651 => some (4, 46, (-11), 3)
  | 3675 => some (4, 46, (-11), 5)
  | 3747 => some (3, 43, (-4), 8)
  | 3819 => some (4, 41, (-7), 13)
  | 3867 => some (4, 47, (-9), 3)
  | 3891 => some (4, 46, (-5), 3)
  | 3963 => some (4, 46, (-5), 5)
  | 4035 => some (4, 47, (-21), 9)
  | 4107 => some (4, 47, (-13), (-3))
  | 4179 => some (4, 49, (-11), 5)
  | 4251 => some (4, 47, (-25), 9)
  | 4299 => some (4, 50, (-13), 3)
  | 4323 => some (4, 47, (-13), (-5))
  | 4395 => some (4, 50, (-9), 3)
  | 4515 => some (4, 49, (-23), 11)
  | 4947 => some (4, 53, (-19), 9)
  | 5163 => some (4, 46, (-5), 15)
  | 5595 => some (4, 49, (-35), 11)
  | 5811 => some (4, 55, (-29), 11)
  | 6243 => some (4, 55, (-5), 11)
  | 6459 => some (4, 58, (-3), 3)
  | 6891 => some (4, 59, (-25), (-3))
  | 7107 => some (4, 61, (-23), (-3))
  | 7539 => some (4, 59, (-13), (-11))
  | 7755 => some (4, 67, (-21), 9)
  | 8187 => some (4, 67, (-29), 3)
  | 8403 => some (4, 59, (-25), 25)
  | 8835 => some (4, 71, (-13), 3)
  | 9051 => some (4, 70, (-9), (-3))
  | 9483 => some (4, 74, (-19), 9)
  | 9699 => some (4, 74, (-13), 7)
  | 10131 => some (4, 74, (-9), (-3))
  | 10347 => some (4, 77, (-15), 3)
  | 10779 => some (4, 67, (-21), 27)
  | 10995 => some (4, 79, (-29), 3)
  | 11427 => some (4, 77, (-31), 21)
  | 11643 => some (4, 82, (-23), 11)
  | 12075 => some (4, 82, (-11), 3)
  | 12291 => some (4, 83, (-13), 7)
  | _ => none

def DirectOrShiftF37 (n : Fin 12301) : Prop :=
  match smallDirectF37 n with
  | some v => qF37Small v.1 v.2.1 v.2.2.1 v.2.2.2 = (n.val : ℤ)
  | none =>
      n.val = 0 ∨ 9 ∣ n.val ∨
      (Nat.mod n.val 9 ≠ 6 ∧ ∃ t : Fin 7, RegularF37Nat n.val t.val) ∨
      (Nat.mod n.val 9 = 6 ∧ ∃ t : Fin 7, SixF37Nat n.val t.val)

private instance (n : Fin 12301) : Decidable (DirectOrShiftF37 n) :=
  match h : smallDirectF37 n with
  | some _ => by
      rw [DirectOrShiftF37, h]
      infer_instance
  | none => by
      rw [DirectOrShiftF37, h]
      infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_00 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨0 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_01 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨256 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_02 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨512 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_03 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨768 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_04 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨1024 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_05 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨1280 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_06 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨1536 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_07 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨1792 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_08 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨2048 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_09 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨2304 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_10 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨2560 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_11 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨2816 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_12 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨3072 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_13 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨3328 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_14 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨3584 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_15 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨3840 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_16 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨4096 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_17 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨4352 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_18 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨4608 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_19 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨4864 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_20 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨5120 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_21 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨5376 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_22 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨5632 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_23 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨5888 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_24 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨6144 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_25 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨6400 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_26 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨6656 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_27 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨6912 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_28 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨7168 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_29 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨7424 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_30 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨7680 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_31 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨7936 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_32 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨8192 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_33 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨8448 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_34 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨8704 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_35 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨8960 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_36 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨9216 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_37 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨9472 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_38 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨9728 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_39 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨9984 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_40 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨10240 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_41 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨10496 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_42 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨10752 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_43 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨11008 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_44 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨11264 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_45 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨11520 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_46 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨11776 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_47 : ∀ i : Fin 256,
    DirectOrShiftF37
      ⟨12032 + i.val, by omega⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallChoiceF37_block_48 : ∀ i : Fin 13,
    DirectOrShiftF37
      ⟨12288 + i.val, by omega⟩ := by
  decide +kernel

theorem smallChoiceF37 (n : Fin 12301) : DirectOrShiftF37 n := by
  have useBlock (start len : ℕ) (hend : start + len ≤ 12301)
      (hlo : start ≤ n.val) (hhi : n.val < start + len)
      (hb : ∀ i : Fin len, DirectOrShiftF37
        ⟨start + i.val, by omega⟩) : DirectOrShiftF37 n := by
    let i : Fin len := ⟨n.val - start, by omega⟩
    have h := hb i
    have heq : (⟨start + i.val, by omega⟩ : Fin 12301) = n := by
      apply Fin.ext
      dsimp [i]
      omega
    exact heq ▸ h
  have hk : n.val / 256 ≤ 48 := by omega
  interval_cases hq : n.val / 256
  · exact useBlock 0 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_00
  · exact useBlock 256 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_01
  · exact useBlock 512 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_02
  · exact useBlock 768 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_03
  · exact useBlock 1024 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_04
  · exact useBlock 1280 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_05
  · exact useBlock 1536 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_06
  · exact useBlock 1792 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_07
  · exact useBlock 2048 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_08
  · exact useBlock 2304 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_09
  · exact useBlock 2560 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_10
  · exact useBlock 2816 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_11
  · exact useBlock 3072 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_12
  · exact useBlock 3328 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_13
  · exact useBlock 3584 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_14
  · exact useBlock 3840 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_15
  · exact useBlock 4096 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_16
  · exact useBlock 4352 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_17
  · exact useBlock 4608 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_18
  · exact useBlock 4864 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_19
  · exact useBlock 5120 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_20
  · exact useBlock 5376 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_21
  · exact useBlock 5632 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_22
  · exact useBlock 5888 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_23
  · exact useBlock 6144 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_24
  · exact useBlock 6400 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_25
  · exact useBlock 6656 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_26
  · exact useBlock 6912 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_27
  · exact useBlock 7168 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_28
  · exact useBlock 7424 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_29
  · exact useBlock 7680 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_30
  · exact useBlock 7936 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_31
  · exact useBlock 8192 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_32
  · exact useBlock 8448 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_33
  · exact useBlock 8704 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_34
  · exact useBlock 8960 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_35
  · exact useBlock 9216 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_36
  · exact useBlock 9472 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_37
  · exact useBlock 9728 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_38
  · exact useBlock 9984 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_39
  · exact useBlock 10240 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_40
  · exact useBlock 10496 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_41
  · exact useBlock 10752 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_42
  · exact useBlock 11008 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_43
  · exact useBlock 11264 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_44
  · exact useBlock 11520 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_45
  · exact useBlock 11776 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_46
  · exact useBlock 12032 256 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_47
  · exact useBlock 12288 13 (by norm_num) (by omega) (by omega)
      smallChoiceF37_block_48

theorem smallChoiceF37_elim {P : Prop} (n : Fin 12301)
    (hdirect : ∀ v, smallDirectF37 n = some v →
      qF37Small v.1 v.2.1 v.2.2.1 v.2.2.2 = (n.val : ℤ) → P)
    (hzero : n.val = 0 → P) (hnine : 9 ∣ n.val → P)
    (hregular : Nat.mod n.val 9 ≠ 6 → ∀ t : Fin 7, RegularF37Nat n.val t.val → P)
    (hsix : Nat.mod n.val 9 = 6 → ∀ t : Fin 7, SixF37Nat n.val t.val → P) : P := by
  have hc := smallChoiceF37 n
  unfold DirectOrShiftF37 at hc
  cases hd : smallDirectF37 n with
  | some v =>
      rw [hd] at hc
      exact hdirect v hd hc
  | none =>
      rw [hd] at hc
      rcases hc with hz | h9 | ⟨h6, t, ht⟩ | ⟨h6, t, ht⟩
      · exact hzero hz
      · exact hnine h9
      · exact hregular h6 t ht
      · exact hsix h6 t ht

end LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem.Fifteen.NodeN1
