import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Algebra
namespace Rev23
open Finset

def other (m c : ℕ) := points.filter (fun p => c ≤ p % m)

lemma partition_card (m c : ℕ) :
    (half m c).card + (other m c).card = points.card := by
  simpa only [half,other,not_lt] using
    card_filter_add_card_filter_not (s:=points) (fun p => p % m < c)

lemma partition_filter (m c : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((half m c).filter f).card + ((other m c).filter f).card =
      (points.filter f).card := by
  have h := card_filter_add_card_filter_not (s:=points.filter f) (fun p => p % m < c)
  simpa only [half,other,filter_filter,not_lt,and_comm] using h

def score (S : Finset ℕ) (i j : ℕ) := delta S.card (left S i) (right S j) (both S i j)

theorem no_flip {m c i j : ℕ} (hm : 4 ≤ m) (hu : m ≤ 23) (hc : 0 < c) (hl : c < m)
    (hi : 1 ≤ i) (ha : i ≤ 46) (hj : 1 ≤ j) (hb : j ≤ 46)
    (t : 0 < score points i j)
    (p : score (half m c) i j < 0)
    (q : score (other m c) i j < 0) : False := by
  have h := ok hm hu hc hl hi ha hj hb
  change gate (tab 0 0) (tab i 0) (tab 0 j) (tab i j) (pc (U m c))
    (pc (U m c &&& A i)) (pc (U m c &&& B j))
    (pc (U m c &&& A i &&& B j)) = true at h
  rw [tab_card, tab_left ha, tab_right hb, tab_both ha hb, half_card hm, half_left hm c ha,
      half_right hm c hb, half_both hm c ha hb] at h
  exact forbid (partition_card m c) (partition_filter m c (rowA i))
    (partition_filter m c (rowB j)) (partition_filter m c (fun p => rowA i p ∧ rowB j p))
    h t p q

def observed (S : Finset ℕ) (i j : ℕ) : ℤ :=
  let A := S.filter (fun p => Nat.Prime (p+6*i))
  let B := S.filter (fun p => Nat.Prime (8408400-p+6*j))
  (S.card : ℤ) * (A ∩ B).card - (A.card : ℤ) * B.card

theorem actual (S : Finset ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    score S i j = observed S i j := by
  have ha : S.filter (rowA i) = S.filter (fun p => Nat.Prime (p+6*i)) := by
    ext p
    simp [rowA,show i≠0 by omega]
  have hb : S.filter (rowB j) = S.filter (fun p => Nat.Prime (8408400-p+6*j)) := by
    ext p
    simp [rowB,show j≠0 by omega]
  have hz : S.filter (fun p => rowA i p ∧ rowB j p) = S.filter (rowA i) ∩ S.filter (rowB j) := by
    ext p
    simp only [mem_filter,mem_inter]
    tauto
  unfold score both left right
  rw [hz,ha,hb]
  rfl
end Rev23
