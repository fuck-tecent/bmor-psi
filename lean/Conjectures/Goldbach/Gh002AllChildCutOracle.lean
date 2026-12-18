import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Function.Iterate

namespace GHOracle
open Finset Function

abbrev Shore := Finset ℕ

variable {V : Shore} {c : Shore → ℕ} {q r : ℕ → ℕ} {s t a b i j : ℕ} {A X Y : Shore}

def Best (V : Shore) (c : Shore → ℕ) (a b : ℕ) (A : Shore) : Prop :=
  A ⊆ V ∧ a ∈ A ∧ b ∉ A ∧ ∀ Y ⊆ V, a ∈ Y → b ∉ Y → c A ≤ c Y

structure Laws (V : Shore) (c : Shore → ℕ) : Prop where
  symm : ∀ A ⊆ V, c A = c (V \ A)
  sub : ∀ A ⊆ V, ∀ B ⊆ V, c (A ∩ B) + c (A ∪ B) ≤ c A + c B

theorem Best.flip (h : Best V c a b A) (L : Laws V c) (hb : b ∈ V) :
    Best V c b a (V \ A) := by
  refine ⟨sdiff_subset, mem_sdiff.mpr ⟨hb, h.2.2.1⟩,
    fun e => (mem_sdiff.mp e).2 h.2.1, ?_⟩
  intro Z hz bz az
  rw [← L.symm A h.1, L.symm Z hz]
  exact h.2.2.2 _ sdiff_subset (mem_sdiff.mpr ⟨h.1 h.2.1, az⟩)
    (fun e => (mem_sdiff.mp e).2 bz)

theorem Best.move (L : Laws V c) (h : Best V c a t A) (g : Best V c s t X)
    (hs : s ∉ A) (ha : a ∈ X) : Best V c a s A := by
  refine ⟨h.1, h.2.1, hs, ?_⟩
  intro Z hz az sz
  by_cases tz : t ∈ Z
  · have := h.2.2.2 X g.1 ha g.2.2.1
    have l := g.2.2.2 (V \ Z) sdiff_subset (mem_sdiff.mpr ⟨g.1 g.2.1, sz⟩)
      (fun e => (mem_sdiff.mp e).2 tz)
    exact this.trans (l.trans_eq (L.symm Z hz).symm)
  · exact h.2.2.2 Z hz az tz

theorem enlarge (L : Laws V c) (g : Best V c s t X) (h : Best V c a t A)
    (ha : a ∈ X) : Best V c s t (X ∪ A) := by
  have le := h.2.2.2 (X ∩ A) (inter_subset_left.trans g.1)
    (mem_inter.mpr ⟨ha, h.2.1⟩) (fun e => h.2.2.1 (mem_inter.mp e).2)
  have sub := L.sub X g.1 A h.1
  refine ⟨union_subset g.1 h.1, mem_union.mpr (.inl g.2.1),
    fun e => (mem_union.mp e).elim g.2.2.1 h.2.2.1, ?_⟩
  intro Z hz sz tz
  exact le_trans (by omega : c (X ∪ A) ≤ c X) (g.2.2.2 Z hz sz tz)

theorem shrink (ht : t ∈ V) (L : Laws V c) (g : Best V c s t X) (h : Best V c a t A)
    (ha : a ∉ X) (hs : s ∉ A) : Best V c s t (X \ A) := by
  have hh := h.flip L ht
  have le := hh.2.2.2 (X ∪ (V \ A)) (union_subset g.1 hh.1)
    (mem_union.mpr (.inr hh.2.1)) (fun e => (mem_union.mp e).elim ha hh.2.2.1)
  have sub := L.sub X g.1 (V \ A) hh.1
  have eq : X ∩ (V \ A) = X \ A := by
    ext z
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, g.1 e.1, e.2⟩⟩
  rw [eq] at sub
  refine ⟨sdiff_subset.trans g.1, mem_sdiff.mpr ⟨g.2.1, hs⟩,
    fun e => g.2.2.1 (mem_sdiff.mp e).1, ?_⟩
  intro Z hz sz tz
  exact le_trans (by omega : c (X \ A) ≤ c X) (g.2.2.2 Z hz sz tz)

def Flat (V : Shore) (q : ℕ → ℕ) (a : ℕ) (A : Shore) : Prop :=
  ∀ i ∈ V, i ≠ a → (i ∈ A ↔ q i ∈ A)

structure Good (V : Shore) (c : Shore → ℕ) (s : ℕ) (q : ℕ → ℕ) : Prop where
  zero : 0 ∈ V
  root : q 0 = 0
  parent : ∀ i ∈ V, q i ∈ V
  bound : ∀ i ∈ V, q i ≤ s
  edge : ∀ a ∈ V, a ≠ 0 → a ≤ s → ∃ A, Best V c a (q a) A ∧ Flat V q a A

theorem Good.sep (H : Good V c s q) (ha : a ∈ V) (an : a ≠ 0) :
    ∃ A : Shore, a ∈ A ∧ q a ∉ A ∧ Flat V q a A := by
  by_cases h : a ≤ s
  · obtain ⟨B, hb, f⟩ := H.edge a ha an h
    exact ⟨B, hb.2.1, hb.2.2.1, f⟩
  refine ⟨{a}, mem_singleton_self _, ?_, ?_⟩
  · simpa only [mem_singleton] using (ne_of_lt (lt_of_le_of_lt (H.bound a ha) (lt_of_not_ge h)))
  intro i hi ne
  have qn := ne_of_lt (lt_of_le_of_lt (H.bound i hi) (lt_of_not_ge h))
  simp only [mem_singleton, ne, qn]

theorem Good.reachAux (H : Good V c s q) (k : ℕ) (S : Shore)
    (hk : S.card ≤ k) (sub : S ⊆ V) (cl : ∀ z ∈ S, q z ∈ S)
    (hi : i ∈ S) : q^[k] i = 0 := by
  induction k generalizing S i with
  | zero => have := card_pos.mpr ⟨i, hi⟩; omega
  | succ k ih =>
    by_cases e : i = 0
    · rw [e]; exact iterate_fixed H.root _
    obtain ⟨B, bi, bq, f⟩ := H.sep (sub hi) e
    have lt := card_lt_card ((ssubset_iff_of_subset (sdiff_subset : S \ B ⊆ S)).mpr
      ⟨i, hi, fun h => (mem_sdiff.mp h).2 bi⟩)
    rw [iterate_succ_apply]
    apply ih (S \ B) (by omega) (sdiff_subset.trans sub) _ (mem_sdiff.mpr ⟨cl i hi, bq⟩)
    intro z hz
    obtain ⟨zs, zn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨cl z zs, fun h => zn ((f z (sub zs) (by rintro rfl; contradiction)).mpr h)⟩

theorem Good.reach (H : Good V c s q) (hi : i ∈ V) : q^[V.card] i = 0 :=
  H.reachAux _ V le_rfl (fun _ h => h) H.parent hi

theorem Good.outside (H : Good V c s q) (f : Flat V q a A) (aa : a ∈ A)
    (hi : i ∈ V) (ni : i ∉ A) (k : ℕ) : q^[k] i ∉ A := by
  induction k generalizing i with
  | zero => exact ni
  | succ k ih =>
    rw [iterate_succ_apply]
    exact ih (H.parent i hi) (fun h => ni ((f i hi (by rintro rfl; contradiction)).mpr h))

theorem Good.rootOut (H : Good V c s q) (f : Flat V q a A) (h : Best V c a (q a) A) :
    0 ∉ A := by
  have out := H.outside f h.2.1 (H.parent a (h.1 h.2.1)) h.2.2.1 V.card
  rw [H.reach (H.parent a (h.1 h.2.1))] at out
  exact out

def Near (q : ℕ → ℕ) (t z : ℕ) := q z = t ∨ z = q t

def Away (q : ℕ → ℕ) (t z : ℕ) := z ≠ t ∧ q z ≠ t

structure Branch (V : Shore) (c : Shore → ℕ) (q : ℕ → ℕ) (t w : ℕ) (B : Shore) : Prop where
  near : Near q t w
  best : Best V c w t B
  alone : ∀ z ∈ V, Near q t z → z ∈ B → z = w
  flat : ∀ z ∈ V, Away q t z → (z ∈ B ↔ q z ∈ B)

theorem Good.cover (H : Good V c s q) (L : Laws V c) (ht : t ∈ V) (ts : t ≤ s)
    (hi : i ∈ V) (is : i ≤ s) (it : i ≠ t) :
    ∃ w B, Branch V c q t w B ∧ w ≤ s ∧ i ∈ B := by
  suffices ∀ k : ℕ, ∀ z ∈ V, z ≤ s → z ≠ t → q^[k] z = 0 →
      ∃ w B, Branch V c q t w B ∧ w ≤ s ∧ z ∈ B from
    this V.card i hi is it (H.reach hi)
  intro k
  induction k with
  | zero =>
    intro z hz _ zt e
    change z = 0 at e
    subst z
    obtain ⟨B, h, f⟩ := H.edge t ht (Ne.symm zt) ts
    refine ⟨q t, V \ B, ⟨.inr rfl, h.flip L (H.parent t ht), ?_, ?_⟩,
      H.bound t ht, mem_sdiff.mpr ⟨hz, H.rootOut f h⟩⟩
    · intro u hu n ub
      rcases n with n | n
      · have un : u ≠ t := fun e => (mem_sdiff.mp ub).2 (e.symm ▸ h.2.1)
        exact False.elim ((mem_sdiff.mp ub).2 ((f u hu un).mpr (n.symm ▸ h.2.1)))
      · exact n
    · intro u hu d
      simp only [mem_sdiff, hu, H.parent u hu, true_and, f u hu d.1]
  | succ k ih =>
    intro z hz zs zt e
    by_cases p : q z = t
    · have zn : z ≠ 0 := by
        intro ez
        rw [ez, H.root] at p
        exact zt (ez.trans p)
      obtain ⟨B, h, f⟩ := H.edge z hz zn zs
      rw [p] at h
      refine ⟨z, B, ⟨.inl p, h, ?_, ?_⟩, zs, h.2.1⟩
      · intro u hu n ub
        by_contra un
        rcases n with n | n
        · exact h.2.2.1 (n ▸ (f u hu un).mp ub)
        · exact h.2.2.1 ((f t ht zt.symm).mpr (n ▸ ub))
      · intro u hu d
        exact f u hu (fun e => d.2 (e.symm ▸ p))
    · rw [iterate_succ_apply] at e
      obtain ⟨w, B, b, ws, qb⟩ := ih (q z) (H.parent z hz) (H.bound z hz) p e
      exact ⟨w, B, b, ws, (b.flat z hz ⟨zt, p⟩).mpr qb⟩

def Agrees (V : Shore) (q : ℕ → ℕ) (t : ℕ) (X Y : Shore) :=
  ∀ z ∈ V, Near q t z → (z ∈ Y ↔ z ∈ X)

theorem Good.smooth (H : Good V c s q) (L : Laws V c) (ha : a ∈ V)
    (as' : s < a) (pa : q a = t) (g : Best V c a t X) :
    ∃ Y, Best V c a t Y ∧ Agrees V q t X Y ∧
      ∀ z ∈ V, Away q t z → (z ∈ Y ↔ q z ∈ Y) := by
  have ht : t ∈ V := pa ▸ H.parent a ha
  have ts : t ≤ s := pa ▸ H.bound a ha
  suffices ∀ S : Shore, ∃ Y, Best V c a t Y ∧ Agrees V q t X Y ∧
      ∀ z ∈ S, z ∈ V → Away q t z → (z ∈ Y ↔ q z ∈ Y) by
    obtain ⟨Y, y, ag, ok⟩ := this V
    exact ⟨Y, y, ag, fun z hz => ok z hz hz⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨X, g, fun _ _ _ => Iff.rfl, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨Y, y, ag, ok⟩ := ih
    by_cases d : i ∈ V ∧ Away q t i
    · obtain ⟨w, B, b, ws, qb⟩ := H.cover L ht ts (H.parent i d.1) (H.bound i d.1) d.2.2
      have ib := (b.flat i d.1 d.2).mpr qb
      have ab : a ∉ B := fun e => (ne_of_gt (lt_of_le_of_lt ws as'))
        (b.alone a ha (.inl pa) e)
      by_cases wy : w ∈ Y
      · refine ⟨Y ∪ B, enlarge L y b.best wy, ?_, ?_⟩
        · intro z hz n
          rw [mem_union, ← ag z hz n]
          exact or_iff_left_of_imp (fun zb => (b.alone z hz n zb).symm ▸ wy)
        · intro z hz zv zd
          rcases mem_insert.mp hz with rfl | zs
          · exact iff_of_true (mem_union.mpr (.inr ib)) (mem_union.mpr (.inr qb))
          · simp only [mem_union, ok z zs zv zd, b.flat z zv zd]
      · refine ⟨Y \ B, shrink ht L y b.best wy ab, ?_, ?_⟩
        · intro z hz n
          rw [mem_sdiff, ← ag z hz n]
          exact and_iff_left_of_imp (fun zy zb => wy (b.alone z hz n zb ▸ zy))
        · intro z hz zv zd
          rcases mem_insert.mp hz with rfl | zs
          · simp only [mem_sdiff, ib, qb, not_true_eq_false, and_false]
          · simp only [mem_sdiff, ok z zs zv zd, b.flat z zv zd]
    · refine ⟨Y, y, ag, ?_⟩
      intro z hz zv zd
      rcases mem_insert.mp hz with rfl | zs
      · exact False.elim (d ⟨zv, zd⟩)
      · exact ok z zs zv zd

structure Change (V : Shore) (c : Shore → ℕ) (q r : ℕ → ℕ) (s t : ℕ) (X : Shore) : Prop where
  vs : s ∈ V
  vt : t ∈ V
  st : s ≠ t
  p : q s = t
  cut : Best V c s t X
  rs : r s = if q t ∈ X then q t else t
  rt : r t = if q t ∈ X then s else q t
  other : ∀ z ∈ V, z ≠ s → z ≠ t → r z = if q z = t ∧ z ∈ X then s else q z

variable {m : ℕ}

theorem Change.keep (U : Change V c q r s t X) (f : Flat V q a A)
    (sa : s ≠ a) (ta : t ≠ a) : Flat V r a A := by
  have fs := f s U.vs sa
  rw [U.p] at fs
  have ft := f t U.vt ta
  intro z hz za
  by_cases zs : z = s
  · subst z
    rw [U.rs]
    split
    · exact fs.trans ft
    · exact fs
  by_cases zt : z = t
  · subst z
    rw [U.rt]
    split
    · exact fs.symm
    · exact ft
  rw [U.other z hz zs zt]
  split
  · rename_i h
    rw [f z hz za, h.1]
    exact fs.symm
  · exact f z hz za

theorem Change.keepTop (U : Change V c q r s t X) (f : Flat V q t A)
    (h : q t ∉ X) : Flat V r t A := by
  have fs := f s U.vs U.st
  rw [U.p] at fs
  intro z hz zt
  by_cases zs : z = s
  · subst z
    rw [U.rs, ite_eq_right h]
    exact fs
  rw [U.other z hz zs zt]
  split
  · rename_i e
    rw [f z hz zt, e.1]
    exact fs.symm
  · exact f z hz zt

theorem Change.swapTop (U : Change V c q r s t X) (f : Flat V q t A)
    (h : q t ∈ X) : Flat V r s A := by
  have fs := f s U.vs U.st
  rw [U.p] at fs
  intro z hz zs
  by_cases zt : z = t
  · subst z
    rw [U.rt, ite_eq_left h]
    exact fs.symm
  rw [U.other z hz zs zt]
  split
  · rename_i e
    rw [f z hz zt, e.1]
    exact fs.symm
  · exact f z hz zt

theorem Change.newFlat (U : Change V c q r s t X) (y : Best V c s t Y)
    (ag : Agrees V q t X Y) (ok : ∀ z ∈ V, Away q t z → (z ∈ Y ↔ q z ∈ Y))
    (z : ℕ) (hz : z ∈ V) (zs : z ≠ s) (zt : z ≠ t) :
    z ∈ Y ↔ r z ∈ Y := by
  rw [U.other z hz zs zt]
  by_cases p : q z = t
  · have e := ag z hz (.inl p)
    by_cases x : z ∈ X
    · rw [ite_eq_left ⟨p, x⟩]
      exact iff_of_true (e.mpr x) y.2.1
    · rw [ite_eq_right (fun h => x h.2), p]
      exact iff_of_false (fun h => x (e.mp h)) y.2.2.1
  · rw [ite_eq_right (fun h => p h.1)]
    exact ok z hz ⟨zt, p⟩

theorem Change.basic (H : Good V c m q) (U : Change V c q r s t X) (ms : m < s) :
    r 0 = 0 ∧ (∀ z ∈ V, r z ∈ V ∧ r z ≤ s) := by
  have tm : t ≤ m := U.p ▸ H.bound s U.vs
  have old : ∀ z ∈ V, q z ∈ V ∧ q z ≤ s :=
    fun z hz => ⟨H.parent z hz, (H.bound z hz).trans ms.le⟩
  constructor
  · by_cases e : 0 = t
    · subst t
      rw [U.rt, H.root, ite_eq_right U.cut.2.2.1]
    rw [U.other 0 H.zero (by omega) e, H.root, ite_eq_right (fun h => e h.1)]
  intro z hz
  by_cases zs : z = s
  · subst z
    rw [U.rs]
    split
    · exact old t U.vt
    · exact ⟨U.vt, by omega⟩
  by_cases zt : z = t
  · subst z
    rw [U.rt]
    split
    · exact ⟨U.vs, le_rfl⟩
    · exact old t hz
  rw [U.other z hz zs zt]
  split
  · exact ⟨U.vs, le_rfl⟩
  · exact old z hz

theorem Change.ordinary (H : Good V c m q) (L : Laws V c)
    (U : Change V c q r s t X) (ha : a ∈ V) (an : a ≠ 0) (am : a ≤ m)
    (sa : s ≠ a) (ta : t ≠ a) :
    ∃ A, Best V c a (r a) A ∧ Flat V r a A := by
  obtain ⟨B, h, f⟩ := H.edge a ha an am
  refine ⟨B, ?_, U.keep f sa ta⟩
  rw [U.other a ha sa.symm ta.symm]
  split
  · rename_i e
    rw [e.1] at h
    have fs := f s U.vs sa
    rw [U.p] at fs
    exact h.move L U.cut (fun sb => h.2.2.1 (fs.mp sb)) e.2
  · exact h

theorem Change.special (H : Good V c m q) (L : Laws V c)
    (U : Change V c q r s t X) (ms : m < s) :
    (∃ A, Best V c s (r s) A ∧ Flat V r s A) ∧
    (t ≠ 0 → ∃ A, Best V c t (r t) A ∧ Flat V r t A) := by
  obtain ⟨B, y, ag, ok⟩ := H.smooth L U.vs ms U.p U.cut
  have tm : t ≤ m := U.p ▸ H.bound s U.vs
  have flat := U.newFlat y ag ok
  have w := ag (q t) (H.parent t U.vt) (.inr rfl)
  by_cases h : q t ∈ X
  · have tn : t ≠ 0 := by
      intro e
      have eq : q t = t := by rw [e, H.root]
      exact U.cut.2.2.1 (eq ▸ h)
    obtain ⟨A, top, f⟩ := H.edge t U.vt tn tm
    constructor
    · refine ⟨A, ?_, U.swapTop f h⟩
      rw [U.rs, ite_eq_left h]
      have fs := f s U.vs U.st
      rw [U.p] at fs
      have ns : s ∉ V \ A := fun e => (mem_sdiff.mp e).2 (fs.mpr top.2.1)
      have moved := (top.flip L (H.parent t U.vt)).move L U.cut ns h
      have res := moved.flip L U.vs
      rwa [Finset.sdiff_sdiff_eq_self top.1] at res
    intro _
    refine ⟨V \ B, ?_, ?_⟩
    · rw [U.rt, ite_eq_left h]
      exact y.flip L U.vt
    intro z hz zt
    have rv := (U.basic H ms).2 z hz |>.1
    simp only [mem_sdiff, hz, rv, true_and]
    apply not_congr
    by_cases zs : z = s
    · subst z
      rw [U.rs, ite_eq_left h]
      exact iff_of_true y.2.1 (w.mpr h)
    exact flat z hz zs zt
  constructor
  · refine ⟨B, ?_, ?_⟩
    · rw [U.rs, ite_eq_right h]
      exact y
    intro z hz zs
    by_cases zt : z = t
    · subst z
      rw [U.rt, ite_eq_right h]
      exact iff_of_false y.2.2.1 (fun e => h (w.mp e))
    exact flat z hz zs zt
  intro tn
  obtain ⟨A, top, f⟩ := H.edge t U.vt tn tm
  refine ⟨A, ?_, U.keepTop f h⟩
  rw [U.rt, ite_eq_right h]
  exact top

theorem Change.next (H : Good V c m q) (L : Laws V c)
    (U : Change V c q r (m+1) t X) : Good V c (m+1) r := by
  obtain ⟨root, basic⟩ := U.basic H (Nat.lt_succ_self _)
  obtain ⟨hs, ht⟩ := U.special H L (Nat.lt_succ_self _)
  refine ⟨H.zero, root, fun z hz => (basic z hz).1, fun z hz => (basic z hz).2, ?_⟩
  intro a ha an am
  by_cases sa : m+1 = a
  · subst a; exact hs
  by_cases ta : t = a
  · subst a; exact ht an
  exact U.ordinary H L ha an (by omega) sa ta

theorem advance (H : Good V c m q) (L : Laws V c) (hs : m+1 ∈ V)
    (h : Best V c (m+1) (q (m+1)) X)
    (update : ∀ z ∈ V, r z =
      if z = m+1 then (if q (q (m+1)) ∈ X then q (q (m+1)) else q (m+1))
      else if z = q (m+1) ∧ q (q (m+1)) ∈ X then m+1
      else if q z = q (m+1) ∧ z ∈ X then m+1 else q z) :
    Good V c (m+1) r := by
  have ht := H.parent _ hs
  have ne := ne_of_lt (Nat.lt_succ_of_le (H.bound _ hs))
  apply Change.next H L (t := q (m+1)) (X := X)
  refine ⟨hs, ht, ne.symm, rfl, h, ?_, ?_, ?_⟩
  · rw [update _ hs, ite_eq_left rfl]
  · rw [update _ ht, ite_eq_right ne, ite_eq_right (show ¬(q (q (m+1)) = q (m+1) ∧
      q (m+1) ∈ X) from fun e => h.2.2.1 e.2)]
    simp only [true_and]
  · intro z hz zs zt
    rw [update z hz, ite_eq_right zs, ite_eq_right (fun e => zt e.1)]

def Desc (V : Shore) (q : ℕ → ℕ) (a : ℕ) : Shore :=
  V.filter (fun z => ∃ k ≤ V.card, q^[k] z = a)

theorem Good.hit (H : Good V c m q) (h : Best V c a (q a) A) (f : Flat V q a A)
    (hi : i ∈ V) (ia : i ∈ A) (k : ℕ) (e : q^[k] i = 0) :
    ∃ l ≤ k, q^[l] i = a := by
  induction k generalizing i with
  | zero =>
    change i = 0 at e
    exact False.elim (H.rootOut f h (e ▸ ia))
  | succ k ih =>
    by_cases eq : i = a
    · exact ⟨0, Nat.zero_le _, eq⟩
    rw [iterate_succ_apply] at e
    obtain ⟨l, le, hl⟩ := ih (H.parent i hi) ((f i hi eq).mp ia) e
    exact ⟨l+1, Nat.succ_le_succ le, by rw [iterate_succ_apply, hl]⟩

theorem Good.desc (H : Good V c m q) (h : Best V c a (q a) A) (f : Flat V q a A) :
    Desc V q a = A := by
  ext z
  rw [Desc, mem_filter]
  constructor
  · rintro ⟨hz, k, _, e⟩
    by_contra zn
    exact H.outside f h.2.1 hz zn k (e.symm ▸ h.2.1)
  · intro hz
    exact ⟨h.1 hz, H.hit h f (h.1 hz) hz _ (H.reach (h.1 hz))⟩

def Witness (V : Shore) (c : Shore → ℕ) (q : ℕ → ℕ) (i j d : ℕ) : Prop :=
  ∃ a ∈ V, a ≠ 0 ∧ ∃ A, Best V c a (q a) A ∧ Flat V q a A ∧
    i ∈ A ∧ j ∉ A ∧ c A ≤ d

variable {d : ℕ}

theorem Witness.left (h : Witness V c q (q i) j d) (hi : i ∈ V) :
    Witness V c q i j d := by
  obtain ⟨a, ha, an, B, b, f, qi, jn, le⟩ := h
  have ia : i ≠ a := by
    rintro rfl
    exact b.2.2.1 qi
  exact ⟨a, ha, an, B, b, f, (f i hi ia).mpr qi, jn, le⟩

theorem Witness.right (h : Witness V c q j (q i) d) (hi : i ∈ V)
    (b : Best V c i (q i) A) (f : Flat V q i A) (jn : j ∉ A)
    (H : Good V c m q) : Witness V c q j i d := by
  obtain ⟨a, ha, an, B, g, u, jb, qi, le⟩ := h
  have ia : i ≠ a := by
    rintro rfl
    have eq := (H.desc g u).symm.trans (H.desc b f)
    exact jn (eq ▸ jb)
  exact ⟨a, ha, an, B, g, u, jb, fun ib => qi ((u i hi ia).mp ib), le⟩

theorem path (H : Good V c m q) (all : ∀ z ∈ V, z ≤ m)
    (hy : Y ⊆ V) (hi : i ∈ V) (iy : i ∈ Y) (jy : j ∉ Y)
    (k : ℕ) (e : q^[k] i = j) : Witness V c q i j (c Y) := by
  induction k generalizing i with
  | zero =>
    change i = j at e
    exact False.elim (jy (e ▸ iy))
  | succ k ih =>
    have ni : i ≠ 0 := by
      intro eq
      subst i
      rw [iterate_fixed H.root] at e
      exact jy (e ▸ iy)
    rw [iterate_succ_apply] at e
    by_cases qy : q i ∈ Y
    · exact (ih (H.parent i hi) qy e).left hi
    obtain ⟨B, b, f⟩ := H.edge i hi ni (all i hi)
    have out := H.outside f b.2.1 (H.parent i hi) b.2.2.1 k
    rw [e] at out
    exact ⟨i, hi, ni, B, b, f, b.2.1, out, b.2.2.2 Y hy iy qy⟩

theorem pair (H : Good V c m q) (L : Laws V c) (all : ∀ z ∈ V, z ≤ m)
    (hy : Y ⊆ V) (hi : i ∈ V) (hj : j ∈ V) (iy : i ∈ Y) (jy : j ∉ Y) :
    Witness V c q i j (c Y) ∨ Witness V c q j i (c Y) := by
  have rev : ∀ z ∈ Y, ∀ l : ℕ, q^[l] j = z → Witness V c q j z (c Y) := by
    intro z zy l e
    rw [L.symm Y hy]
    exact path H all sdiff_subset hj (mem_sdiff.mpr ⟨hj, jy⟩)
      (fun h => (mem_sdiff.mp h).2 zy) l e
  suffices ∀ k : ℕ, ∀ z ∈ V, z ∈ Y → q^[k] z = 0 →
      Witness V c q z j (c Y) ∨ Witness V c q j z (c Y) from
    this _ i hi iy (H.reach hi)
  intro k
  induction k with
  | zero =>
    intro z _ zy e
    change z = 0 at e
    subst z
    exact .inr (rev 0 zy _ (H.reach hj))
  | succ k ih =>
    intro z hz zy e
    by_cases zn : z = 0
    · subst z
      exact .inr (rev 0 zy _ (H.reach hj))
    obtain ⟨B, b, f⟩ := H.edge z hz zn (all z hz)
    by_cases jb : j ∈ B
    · obtain ⟨l, _, jl⟩ := H.hit b f hj jb _ (H.reach hj)
      exact .inr (rev z zy l jl)
    by_cases qy : q z ∈ Y
    · rw [iterate_succ_apply] at e
      rcases ih (q z) (H.parent z hz) qy e with w | w
      · exact .inl (w.left hz)
      · exact .inr (w.right hz b f jb H)
    exact .inl ⟨z, hz, zn, B, b, f, b.2.1, jb, b.2.2.2 Y hy zy qy⟩

theorem minCut (V : Shore) (c : Shore → ℕ) (hi : i ∈ V) (ij : i ≠ j) :
    ∃ Y, Best V c i j Y := by
  let S := V.powerset.filter (fun A => i ∈ A ∧ j ∉ A)
  have s : {i} ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
    mem_singleton_self _, fun h => ij (mem_singleton.mp h).symm⟩
  obtain ⟨Y, y, m⟩ := exists_min_image S c ⟨{i}, s⟩
  obtain ⟨sub, iy, jy⟩ := mem_filter.mp y
  exact ⟨Y, mem_powerset.mp sub, iy, jy, fun Z hz iz jz =>
    m Z (mem_filter.mpr ⟨mem_powerset.mpr hz, iz, jz⟩)⟩

theorem answer (H : Good V c m q) (L : Laws V c) (all : ∀ z ∈ V, z ≤ m)
    (hi : i ∈ V) (hj : j ∈ V) (ij : i ≠ j) :
    ∃ a ∈ V, a ≠ 0 ∧ (Best V c i j (Desc V q a) ∨ Best V c i j (V \ Desc V q a)) := by
  obtain ⟨Y, y⟩ := minCut V c hi ij
  rcases pair H L all y.1 hi hj y.2.1 y.2.2.1 with w | w
  · obtain ⟨a, ha, an, A, b, f, ia, ja, le⟩ := w
    refine ⟨a, ha, an, .inl ?_⟩
    rw [H.desc b f]
    exact ⟨b.1, ia, ja, fun Z hz iz jz => le.trans (y.2.2.2 Z hz iz jz)⟩
  · obtain ⟨a, ha, an, A, b, f, ja, ia, le⟩ := w
    refine ⟨a, ha, an, .inr ?_⟩
    rw [H.desc b f]
    refine ⟨sdiff_subset, mem_sdiff.mpr ⟨hi, ia⟩, fun e => (mem_sdiff.mp e).2 ja, ?_⟩
    intro Z hz iz jz
    rw [← L.symm A b.1]
    exact le.trans (y.2.2.2 Z hz iz jz)

end GHOracle

open GHOracle

theorem Conjectures.Goldbach.Gh002AllChildCutOracle : (by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      let V := Finset.range n
      ∀ c : Finset ℕ → ℕ, c ∅ = 0 →
        (∀ A ⊆ V, c A = c (V \ A)) →
        (∀ A ⊆ V, ∀ B ⊆ V, c (A ∩ B) + c (A ∪ B) ≤ c A + c B) →
        let opt := fun (a b : ℕ) (X : Finset ℕ) =>
          X ⊆ V ∧ a ∈ X ∧ b ∉ X ∧ ∀ Y ⊆ V, a ∈ Y → b ∉ Y → c X ≤ c Y
        ∀ (p : ℕ → ℕ → ℕ) (C : ℕ → Finset ℕ),
          (∀ i ∈ V, p 0 i = 0) →
          (∀ s ∈ V, 0 < s →
            let q := p (s-1)
            let t := q s
            let X := C s
            opt s t X ∧ ∀ i ∈ V, p s i =
              if i = s then (if q t ∈ X then q t else t)
              else if i = t ∧ q t ∈ X then s
              else if q i = t ∧ i ∈ X then s else q i) →
          let f := p (n-1)
          let D := fun a : ℕ => V.filter (fun i => ∃ k ≤ n, f^[k] i = a)
          (∀ i ∈ V, f i ∈ V ∧ f^[n] i = 0) ∧
          ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
            ∃ a ∈ V, a ≠ 0 ∧ (opt i j (D a) ∨ opt i j (V \ D a))) := by
  classical
  intro n hn V c _ sym sub opt p C init step f D
  have L : Laws V c := ⟨sym, sub⟩
  have hv : 0 ∈ V := Finset.mem_range.mpr hn
  have run : ∀ k : ℕ, k < n → Good V c k (p k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨hv, init 0 hv, ?_, ?_, ?_⟩
      · intro z hz
        rw [init z hz]
        exact hv
      · intro z hz
        exact (init z hz).le
      · intro a _ an am
        omega
    | succ k ih =>
      intro lt
      have hs : k+1 ∈ V := Finset.mem_range.mpr lt
      have h := step (k+1) hs (Nat.succ_pos _)
      exact advance (ih (by omega)) L hs (X := C (k+1)) h.1 h.2
  have H : Good V c (n-1) f := run _ (by omega)
  have card : V.card = n := Finset.card_range _
  constructor
  · intro i hi
    refine ⟨H.parent i hi, ?_⟩
    exact card ▸ H.reach hi
  intro i hi j hj ij
  have all : ∀ z ∈ V, z ≤ n-1 := by
    intro z hz
    have := Finset.mem_range.mp hz
    omega
  have eq : D = Desc V f := by
    funext a
    unfold Desc
    rw [card]
  rw [eq]
  exact answer H L all hi hj ij
