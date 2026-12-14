import Conjectures.Erdos.P838.BandCuts

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def PathWidth (P S : Finset Pt) (u w : ℝ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |pathX P b u - pathX P a u| ≤ w

def OnBand (P : Finset Pt) (u v : ℝ) (a b : Pt) : Prop :=
  x a < x b ∧ u ≤ coordSum P a (time true a b) ∧ coordSum P a (time true a b) < v

theorem PathWidth.y {P S : Finset Pt} {u w : ℝ} (hW : PathWidth P S u w)
    {a b : Pt} (ha : a ∈ S) (hb : b ∈ S) : |pathY P b u - pathY P a u| ≤ w := by
  rw [show pathY P b u - pathY P a u = -(pathX P b u - pathX P a u) by unfold pathY; ring, abs_neg]
  exact hW a ha b hb

theorem onBand_right {P S : Finset Pt} {u v w : ℝ} {a b : Pt} (hSP : S ⊆ P)
    (hu : PathWidth P S u w) (hv : PathWidth P S v w)
    (ha : a ∈ S) (hb : b ∈ S) (h : OnBand P u v a b)
    (hc : w < gap true P a b) (hd : w < gap false P a b) :
    u ≤ coordSum P b (time true a b) ∧ coordSum P b (time true a b) < v := by
  refine ⟨le_of_not_gt fun ht => h.2.1.not_gt ?_, ?_⟩
  · exact (coords_agree (hSP ha) (hSP hb) u (hu a ha b hb) hc hd).mpr ht
  · exact (coords_agree (hSP ha) (hSP hb) v (hv a ha b hb) hc hd).mp h.2.2

def capBudget (P : Finset Pt) (p : Pt) (u v w : ℝ) : ℝ :=
  pathX P p v - pathX P p u + 2 * w

def cupBudget (P : Finset Pt) (p : Pt) (u v w : ℝ) : ℝ :=
  pathY P p v - pathY P p u + 2 * w

theorem capBudget_nonneg {P : Finset Pt} {p : Pt} (hp : p ∈ P)
    {u v w : ℝ} (huv : u ≤ v) (hw : 0 ≤ w) : 0 ≤ capBudget P p u v w := by
  unfold capBudget
  linarith [pathX_mono hp huv]

theorem cupBudget_nonneg {P : Finset Pt} {p : Pt} (hp : p ∈ P)
    {u v w : ℝ} (huv : u ≤ v) (hw : 0 ≤ w) : 0 ≤ cupBudget P p u v w := by
  unfold cupBudget
  linarith [pathY_mono hp huv]

theorem sum_band_budget (P : Finset Pt) (p : Pt) (u v w : ℝ) :
    capBudget P p u v w + cupBudget P p u v w = v - u + 4 * w := by
  unfold capBudget cupBudget pathY
  ring

theorem event_coords_window {P S : Finset Pt} (hSP : S ⊆ P) {u v w : ℝ}
    (hu : PathWidth P S u w) (hv : PathWidth P S v w)
    {p a : Pt} (hp : p ∈ S) (ha : a ∈ S) {t : ℝ}
    (hut : u ≤ coordSum P a t) (htv : coordSum P a t < v) :
    (pathX P p u - w ≤ capCoord P a t ∧ capCoord P a t ≤ pathX P p v + w) ∧
    (pathY P p u - w ≤ cupCoord P a t ∧ cupCoord P a t ≤ pathY P p v + w) := by
  obtain ⟨hloX, hloY⟩ := coords_after (hSP ha) hut
  obtain ⟨hhiX, hhiY⟩ := coords_before (hSP ha) htv.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [(abs_le.mp (hu p hp a ha)).1]
  · linarith [(abs_le.mp (hv p hp a ha)).2]
  · linarith [(abs_le.mp (hu.y hp ha)).1]
  · linarith [(abs_le.mp (hv.y hp ha)).2]

theorem sum_consecutive_diff_le (n : ℕ) (lo hi : ℝ) (A B : ℕ → ℝ) (hlohi : lo ≤ hi)
    (hA : ∀ i < n, lo ≤ A i) (hB : ∀ i < n, B i ≤ hi)
    (hMono : ∀ i, i + 1 < n → B i ≤ A (i + 1)) :
    ∑ i ∈ range n, (B i - A i) ≤ hi - lo := by
  have aux (m : ℕ) (hm : m < n) :
      ∑ i ∈ range (m+1), (B i - A i) ≤ B m - lo := by
    induction m with
    | zero => simp; linarith [hA 0 hm]
    | succ m ih =>
      rw [sum_range_succ]
      linarith [ih (Nat.lt_of_succ_lt hm), hMono m hm]
  cases n with
  | zero => simp; linarith
  | succ n => exact (aux n (Nat.lt_succ_self n)).trans (sub_le_sub_right (hB n (Nat.lt_succ_self n)) _)

theorem cap_run_le {P S : Finset Pt} (hSP : S ⊆ P) {u v w : ℝ} (huv : u ≤ v) (hw : 0 ≤ w)
    (hu : PathWidth P S u w) (hv : PathWidth P S v w)
    {p : Pt} (hp : p ∈ S) (n : ℕ) (f : ℕ → Pt)
    (hmem : ∀ i ≤ n, f i ∈ S) (hEdge : ∀ i < n, OnBand P u v (f i) (f (i+1)))
    (hc : ∀ i < n, w < gap true P (f i) (f (i+1)))
    (hd : ∀ i < n, w < gap false P (f i) (f (i+1)))
    (hMono : ∀ i, i+1 < n → time true (f i) (f (i+1)) ≤ time true (f (i+1)) (f (i+2))) :
    ∑ i ∈ range n, gap true P (f i) (f (i + 1)) ≤ capBudget P p u v w := by
  let t := fun i => time true (f i) (f (i+1))
  let A := fun i => capCoord P (f i) (t i)
  let B := fun i => capCoord P (f (i+1)) (t i)
  let lo := pathX P p u - w
  let hi := pathX P p v + w
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]; linarith [pathX_mono (hSP hp) huv]
  have HA : ∀ i < n, lo ≤ A i := by
    intro i hi
    exact (event_coords_window hSP hu hv hp (hmem i hi.le) (hEdge i hi).2.1 (hEdge i hi).2.2).1.1
  have HB : ∀ i < n, B i ≤ hi := by
    intro i hi
    have hm := hmem (i+1) hi
    obtain ⟨h₁, h₂⟩ := onBand_right hSP hu hv (hmem i hi.le) hm (hEdge i hi) (hc i hi) (hd i hi)
    exact (event_coords_window hSP hu hv hp hm h₁ h₂).1.2
  have H := sum_consecutive_diff_le n lo hi A B hlohi HA HB
    (fun i hi => capCoord_mono (hSP (hmem (i+1) hi.le)) (hMono i hi))
  calc
    _ = ∑ i ∈ range n, (B i - A i) := by
      refine sum_congr rfl (fun i _ => ?_)
      exact cap_gap_eq_coord (f i) (f (i+1))
    _ ≤ hi - lo := H
    _ = _ := by unfold hi lo capBudget; ring

theorem cup_run_le {P S : Finset Pt} (hSP : S ⊆ P) {u v w : ℝ} (huv : u ≤ v) (hw : 0 ≤ w)
    (hu : PathWidth P S u w) (hv : PathWidth P S v w)
    {p : Pt} (hp : p ∈ S) (n : ℕ) (f : ℕ → Pt)
    (hmem : ∀ i ≤ n, f i ∈ S) (hEdge : ∀ i < n, OnBand P u v (f i) (f (i+1)))
    (hc : ∀ i < n, w < gap true P (f i) (f (i+1)))
    (hd : ∀ i < n, w < gap false P (f i) (f (i+1)))
    (hMono : ∀ i, i+1 < n → time false (f i) (f (i+1)) ≤ time false (f (i+1)) (f (i+2))) :
    ∑ i ∈ range n, gap false P (f i) (f (i + 1)) ≤ cupBudget P p u v w := by
  let t := fun i => time true (f i) (f (i+1))
  let A := fun i => -cupCoord P (f i) (t i)
  let B := fun i => -cupCoord P (f (i+1)) (t i)
  let lo := -(pathY P p v + w)
  let hi := -(pathY P p u - w)
  have hlohi : lo ≤ hi := by
    dsimp [lo, hi]; linarith [pathY_mono (hSP hp) huv]
  have HA : ∀ i < n, lo ≤ A i := by
    intro i hi
    exact neg_le_neg (event_coords_window hSP hu hv hp (hmem i hi.le) (hEdge i hi).2.1 (hEdge i hi).2.2).2.2
  have HB : ∀ i < n, B i ≤ hi := by
    intro i hi
    have hm := hmem (i+1) hi
    obtain ⟨h₁, h₂⟩ := onBand_right hSP hu hv (hmem i hi.le) hm (hEdge i hi) (hc i hi) (hd i hi)
    exact neg_le_neg (event_coords_window hSP hu hv hp hm h₁ h₂).2.1
  have HM : ∀ i, i+1 < n → B i ≤ A (i+1) := by
    intro i hi
    have hh := hMono i hi
    simp only [time_false_eq_neg_true, neg_le_neg_iff] at hh
    exact neg_le_neg (cupCoord_mono (hSP (hmem (i+1) hi.le)) hh)
  have H := sum_consecutive_diff_le n lo hi A B hlohi HA HB HM
  calc
    _ = ∑ i ∈ range n, (B i - A i) := by
      refine sum_congr rfl (fun i _ => ?_)
      rw [cup_gap_eq_coord]
      dsimp [A, B, t]
      ring
    _ ≤ hi - lo := H
    _ = _ := by unfold hi lo cupBudget; ring

end Erdos838
