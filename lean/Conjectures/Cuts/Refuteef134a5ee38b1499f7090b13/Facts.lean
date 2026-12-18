import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof00
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof01
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof02
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof03
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof04
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof05
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof06
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof07
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof08
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof09
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof10
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof11
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof12
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof13
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof14
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof15
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof16
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof17
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof18
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof19
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof20
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof21
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof22
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof23
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof24
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof25
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof26
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof27
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof28
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof29
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof30
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof31
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof32
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof33
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof34
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof35
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof36
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof37
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof38
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof39
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof40
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof41
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof42
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof43
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof44
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof45
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof46
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof47
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof48
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof49
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof50
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof51
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof52
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof53
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof54
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof55
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof56
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof57
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof58
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Proof59
import Mathlib.Tactic
namespace Rev23
lemma in_batch {f : ℕ → Bool} {n : ℕ} (h : batch f n = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.2
    · exact ih h.1 _ lt

set_option maxHeartbeats 3000000 in
theorem rows (i : ℕ) (hi : i ≤ 46) : rowOK i = true := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46

theorem entries {i j : ℕ} (hi : i ≤ 46) (hj : j ≤ 46) :
    tab i j = pc (A i &&& B j) :=
  of_decide_eq_true (in_batch (f:=fun t => decide (tab i t = pc (A i &&& B t)))
    (n:=47) (rows i hi) j (by omega))

lemma all4 (c : ℕ) (hl : 1 ≤ c) (hu : c < 4) : check 4 c = true := by
  interval_cases c
  · exact cell4x1
  · exact cell4x2
  · exact cell4x3

lemma all5 (c : ℕ) (hl : 1 ≤ c) (hu : c < 5) : check 5 c = true := by
  interval_cases c
  · exact cell5x1
  · exact cell5x2
  · exact cell5x3
  · exact cell5x4

lemma all6 (c : ℕ) (hl : 1 ≤ c) (hu : c < 6) : check 6 c = true := by
  interval_cases c
  · exact cell6x1
  · exact cell6x2
  · exact cell6x3
  · exact cell6x4
  · exact cell6x5

lemma all7 (c : ℕ) (hl : 1 ≤ c) (hu : c < 7) : check 7 c = true := by
  interval_cases c
  · exact cell7x1
  · exact cell7x2
  · exact cell7x3
  · exact cell7x4
  · exact cell7x5
  · exact cell7x6

lemma all8 (c : ℕ) (hl : 1 ≤ c) (hu : c < 8) : check 8 c = true := by
  interval_cases c
  · exact cell8x1
  · exact cell8x2
  · exact cell8x3
  · exact cell8x4
  · exact cell8x5
  · exact cell8x6
  · exact cell8x7

lemma all9 (c : ℕ) (hl : 1 ≤ c) (hu : c < 9) : check 9 c = true := by
  interval_cases c
  · exact cell9x1
  · exact cell9x2
  · exact cell9x3
  · exact cell9x4
  · exact cell9x5
  · exact cell9x6
  · exact cell9x7
  · exact cell9x8

lemma all10 (c : ℕ) (hl : 1 ≤ c) (hu : c < 10) : check 10 c = true := by
  interval_cases c
  · exact cell10x1
  · exact cell10x2
  · exact cell10x3
  · exact cell10x4
  · exact cell10x5
  · exact cell10x6
  · exact cell10x7
  · exact cell10x8
  · exact cell10x9

lemma all11 (c : ℕ) (hl : 1 ≤ c) (hu : c < 11) : check 11 c = true := by
  interval_cases c
  · exact cell11x1
  · exact cell11x2
  · exact cell11x3
  · exact cell11x4
  · exact cell11x5
  · exact cell11x6
  · exact cell11x7
  · exact cell11x8
  · exact cell11x9
  · exact cell11x10

lemma all12 (c : ℕ) (hl : 1 ≤ c) (hu : c < 12) : check 12 c = true := by
  interval_cases c
  · exact cell12x1
  · exact cell12x2
  · exact cell12x3
  · exact cell12x4
  · exact cell12x5
  · exact cell12x6
  · exact cell12x7
  · exact cell12x8
  · exact cell12x9
  · exact cell12x10
  · exact cell12x11

lemma all13 (c : ℕ) (hl : 1 ≤ c) (hu : c < 13) : check 13 c = true := by
  interval_cases c
  · exact cell13x1
  · exact cell13x2
  · exact cell13x3
  · exact cell13x4
  · exact cell13x5
  · exact cell13x6
  · exact cell13x7
  · exact cell13x8
  · exact cell13x9
  · exact cell13x10
  · exact cell13x11
  · exact cell13x12

lemma all14 (c : ℕ) (hl : 1 ≤ c) (hu : c < 14) : check 14 c = true := by
  interval_cases c
  · exact cell14x1
  · exact cell14x2
  · exact cell14x3
  · exact cell14x4
  · exact cell14x5
  · exact cell14x6
  · exact cell14x7
  · exact cell14x8
  · exact cell14x9
  · exact cell14x10
  · exact cell14x11
  · exact cell14x12
  · exact cell14x13

lemma all15 (c : ℕ) (hl : 1 ≤ c) (hu : c < 15) : check 15 c = true := by
  interval_cases c
  · exact cell15x1
  · exact cell15x2
  · exact cell15x3
  · exact cell15x4
  · exact cell15x5
  · exact cell15x6
  · exact cell15x7
  · exact cell15x8
  · exact cell15x9
  · exact cell15x10
  · exact cell15x11
  · exact cell15x12
  · exact cell15x13
  · exact cell15x14

lemma all16 (c : ℕ) (hl : 1 ≤ c) (hu : c < 16) : check 16 c = true := by
  interval_cases c
  · exact cell16x1
  · exact cell16x2
  · exact cell16x3
  · exact cell16x4
  · exact cell16x5
  · exact cell16x6
  · exact cell16x7
  · exact cell16x8
  · exact cell16x9
  · exact cell16x10
  · exact cell16x11
  · exact cell16x12
  · exact cell16x13
  · exact cell16x14
  · exact cell16x15

lemma all17 (c : ℕ) (hl : 1 ≤ c) (hu : c < 17) : check 17 c = true := by
  interval_cases c
  · exact cell17x1
  · exact cell17x2
  · exact cell17x3
  · exact cell17x4
  · exact cell17x5
  · exact cell17x6
  · exact cell17x7
  · exact cell17x8
  · exact cell17x9
  · exact cell17x10
  · exact cell17x11
  · exact cell17x12
  · exact cell17x13
  · exact cell17x14
  · exact cell17x15
  · exact cell17x16

lemma all18 (c : ℕ) (hl : 1 ≤ c) (hu : c < 18) : check 18 c = true := by
  interval_cases c
  · exact cell18x1
  · exact cell18x2
  · exact cell18x3
  · exact cell18x4
  · exact cell18x5
  · exact cell18x6
  · exact cell18x7
  · exact cell18x8
  · exact cell18x9
  · exact cell18x10
  · exact cell18x11
  · exact cell18x12
  · exact cell18x13
  · exact cell18x14
  · exact cell18x15
  · exact cell18x16
  · exact cell18x17

lemma all19 (c : ℕ) (hl : 1 ≤ c) (hu : c < 19) : check 19 c = true := by
  interval_cases c
  · exact cell19x1
  · exact cell19x2
  · exact cell19x3
  · exact cell19x4
  · exact cell19x5
  · exact cell19x6
  · exact cell19x7
  · exact cell19x8
  · exact cell19x9
  · exact cell19x10
  · exact cell19x11
  · exact cell19x12
  · exact cell19x13
  · exact cell19x14
  · exact cell19x15
  · exact cell19x16
  · exact cell19x17
  · exact cell19x18

lemma all20 (c : ℕ) (hl : 1 ≤ c) (hu : c < 20) : check 20 c = true := by
  interval_cases c
  · exact cell20x1
  · exact cell20x2
  · exact cell20x3
  · exact cell20x4
  · exact cell20x5
  · exact cell20x6
  · exact cell20x7
  · exact cell20x8
  · exact cell20x9
  · exact cell20x10
  · exact cell20x11
  · exact cell20x12
  · exact cell20x13
  · exact cell20x14
  · exact cell20x15
  · exact cell20x16
  · exact cell20x17
  · exact cell20x18
  · exact cell20x19

lemma all21 (c : ℕ) (hl : 1 ≤ c) (hu : c < 21) : check 21 c = true := by
  interval_cases c
  · exact cell21x1
  · exact cell21x2
  · exact cell21x3
  · exact cell21x4
  · exact cell21x5
  · exact cell21x6
  · exact cell21x7
  · exact cell21x8
  · exact cell21x9
  · exact cell21x10
  · exact cell21x11
  · exact cell21x12
  · exact cell21x13
  · exact cell21x14
  · exact cell21x15
  · exact cell21x16
  · exact cell21x17
  · exact cell21x18
  · exact cell21x19
  · exact cell21x20

lemma all22 (c : ℕ) (hl : 1 ≤ c) (hu : c < 22) : check 22 c = true := by
  interval_cases c
  · exact cell22x1
  · exact cell22x2
  · exact cell22x3
  · exact cell22x4
  · exact cell22x5
  · exact cell22x6
  · exact cell22x7
  · exact cell22x8
  · exact cell22x9
  · exact cell22x10
  · exact cell22x11
  · exact cell22x12
  · exact cell22x13
  · exact cell22x14
  · exact cell22x15
  · exact cell22x16
  · exact cell22x17
  · exact cell22x18
  · exact cell22x19
  · exact cell22x20
  · exact cell22x21

lemma all23 (c : ℕ) (hl : 1 ≤ c) (hu : c < 23) : check 23 c = true := by
  interval_cases c
  · exact cell23x1
  · exact cell23x2
  · exact cell23x3
  · exact cell23x4
  · exact cell23x5
  · exact cell23x6
  · exact cell23x7
  · exact cell23x8
  · exact cell23x9
  · exact cell23x10
  · exact cell23x11
  · exact cell23x12
  · exact cell23x13
  · exact cell23x14
  · exact cell23x15
  · exact cell23x16
  · exact cell23x17
  · exact cell23x18
  · exact cell23x19
  · exact cell23x20
  · exact cell23x21
  · exact cell23x22

theorem all_checks {m c : ℕ} (hm : 4 ≤ m) (hu : m ≤ 23) (hc : 0 < c) (hl : c < m) :
    check m c = true := by
  interval_cases m
  · exact all4 c hc hl
  · exact all5 c hc hl
  · exact all6 c hc hl
  · exact all7 c hc hl
  · exact all8 c hc hl
  · exact all9 c hc hl
  · exact all10 c hc hl
  · exact all11 c hc hl
  · exact all12 c hc hl
  · exact all13 c hc hl
  · exact all14 c hc hl
  · exact all15 c hc hl
  · exact all16 c hc hl
  · exact all17 c hc hl
  · exact all18 c hc hl
  · exact all19 c hc hl
  · exact all20 c hc hl
  · exact all21 c hc hl
  · exact all22 c hc hl
  · exact all23 c hc hl

theorem ok {m c i j : ℕ} (hm : 4 ≤ m) (hu : m ≤ 23) (hc : 0 < c) (hl : c < m)
    (hi : 1 ≤ i) (ha : i ≤ 46) (hj : 1 ≤ j) (hb : j ≤ 46) :
    test m c i j = true := by
  have h := all_checks hm hu hc hl
  unfold check at h
  have b := in_batch (in_batch h (i-1) (by omega)) (j-1) (by omega)
  simpa only [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using b
end Rev23
