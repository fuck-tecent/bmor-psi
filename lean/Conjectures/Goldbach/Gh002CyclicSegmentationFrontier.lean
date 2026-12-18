import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Group.Abs

open Finset

namespace CycExchange

abbrev V (w : ℕ → ℤ) (X : Finset ℕ) := ∑ i ∈ X, w i
abbrev nxt (n i : ℕ) := (i+1) % n
abbrev cuts (n : ℕ) (X : Finset ℕ) :=
  (range n).filter (fun i => ¬ (i ∈ X ↔ nxt n i ∈ X))
abbrev T (n : ℕ) (X : Finset ℕ) := (cuts n X).card
def R (n : ℕ) (X B : Finset ℕ) : Prop :=
  ∃ a ∈ range n, ∃ l ∈ Ico 1 n,
    B = (range l).image (fun i => (a+i) % n) ∧
    (∀ j ∈ B, (j ∈ X ↔ a ∈ X)) ∧
    (a ∈ X ↔ (a+n-1) % n ∉ X) ∧ (a ∈ X ↔ (a+l) % n ∉ X)
def flipSet (X B : Finset ℕ) := (X \ B) ∪ (B \ X)
def G (n : ℕ) (w : ℕ → ℤ) (X Y : Finset ℕ) : Prop :=
  ∃ B, R n X B ∧ Y = flipSet X B ∧ (∀ C, R n X C → |V w B| ≤ |V w C|)
def Best (n : ℕ) (w : ℕ → ℤ) (X : Finset ℕ) : Prop :=
  X ⊆ range n ∧ ∀ Z ⊆ range n, T n Z ≤ T n X → V w Z ≤ V w X

variable {n : ℕ} {w : ℕ → ℤ} {X B Y Z : Finset ℕ}

lemma nxt_inj {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : nxt n i = nxt n j) : i = j := by
  unfold nxt at he
  rcases Nat.eq_or_lt_of_le (show i + 1 ≤ n by omega) with h|h <;>
    rcases Nat.eq_or_lt_of_le (show j + 1 ≤ n by omega) with k|k
  · omega
  · rw [h, Nat.mod_self, Nat.mod_eq_of_lt k] at he
    omega
  · rw [k, Nat.mod_self, Nat.mod_eq_of_lt h] at he
    omega
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt k] at he
    omega

lemma nxt_prev {a : ℕ} (ha : a < n) : nxt n ((a+n-1) % n) = a := by
  unfold nxt
  rw [Nat.mod_add_mod, show a+n-1+1 = a+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma nxt_shift (n a i : ℕ) : nxt n ((a+i) % n) = (a+(i+1)) % n := by
  rw [nxt, Nat.mod_add_mod, Nat.add_assoc]

lemma getRun {i : ℕ} (hi : i < n) (hc : ¬ (i ∈ X ↔ nxt n i ∈ X)) :
    ∃ l ∈ Ico 1 n, R n X ((range l).image (fun k => (nxt n i+k) % n)) ∧
      ∀ k < l, ((nxt n i+k) % n ∈ X ↔ nxt n i ∈ X) := by
  classical
  let a := nxt n i
  have hn : 0 < n := by omega
  have ha : a < n := Nat.mod_lt _ hn
  have hp : (a+n-1) % n = i :=
    nxt_inj (Nat.mod_lt _ hn) hi (nxt_prev ha)
  have hp' : (a+(n-1)) % n = i := by rw [show a+(n-1) = a+n-1 by omega, hp]
  have hex : ∃ k, ¬ ((a+k) % n ∈ X ↔ a ∈ X) := by
    refine ⟨n-1, ?_⟩
    rw [hp']
    exact hc
  let l := Nat.find hex
  have hl : ¬ ((a+l) % n ∈ X ↔ a ∈ X) := Nat.find_spec hex
  have h0 : 1 ≤ l := by
    by_contra h
    have hz : l = 0 := by omega
    simp [hz, Nat.mod_eq_of_lt ha] at hl
  have hlt : l < n := by
    have hle : l ≤ n-1 := Nat.find_min' hex (by rw [hp']; exact hc)
    omega
  have hL := mem_Ico.mpr (And.intro h0 hlt)
  have same : ∀ k < l, ((a+k) % n ∈ X ↔ a ∈ X) :=
    fun _ hk => Classical.byContradiction (Nat.find_min hex hk)
  refine ⟨l, hL, ⟨a, mem_range.mpr ha, l, hL, rfl, ?_, ?_, ?_⟩, same⟩
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact same k (mem_range.mp hk)
  · rw [hp]
    change ¬ (i ∈ X ↔ a ∈ X) at hc
    tauto
  · tauto

lemma inside (hr : R n X B) : B ⊆ range n := by
  obtain ⟨a,ha,l,_,rfl,_⟩ := hr
  intro j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.mod_lt _ (Nat.zero_le a |>.trans_lt (mem_range.mp ha)))

lemma continuation (w : ℕ → ℤ) (ht : 0 < T n X) : ∃ Y, G n w X Y := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp ht
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨l,_,hr,_⟩ := getRun (mem_range.mp hi) hc
  let F := (range n).powerset.filter (R n X)
  have he : F.Nonempty := ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (inside hr), hr⟩⟩
  obtain ⟨B,hB,hm⟩ := exists_min_image F (fun C => |V w C|) he
  exact ⟨flipSet X B, B, (mem_filter.mp hB).2, rfl,
    fun C h => hm C (mem_filter.mpr ⟨mem_powerset.mpr (inside h), h⟩)⟩

lemma boundary (hr : R n X B) : cuts n B ⊆ cuts n X ∧ T n B = 2 := by
  obtain ⟨a,ha,l,hl,hB,hs,hp,he⟩ := hr
  have ha' := mem_range.mp ha
  have hn : 0 < n := by omega
  obtain ⟨h1,h2⟩ := mem_Ico.mp hl
  let p := (a+n-1) % n
  let q := (a+(l-1)) % n
  have pp : p < n := Nat.mod_lt _ hn
  have qq : q < n := Nat.mod_lt _ hn
  have ps : nxt n p = a := nxt_prev ha'
  have qs : nxt n q = (a+l) % n := by
    unfold q
    rw [nxt_shift, Nat.sub_add_cancel h1]
  have mem : ∀ k < l, (a+k) % n ∈ B := by
    intro k hk
    rw [hB]
    exact mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩
  have am : a ∈ B := by simpa [Nat.mod_eq_of_lt ha'] using mem 0 h1
  have qm : q ∈ B := mem (l-1) (by omega)
  have pm : p ∉ B := by
    intro h
    have := hs p h
    change a ∈ X ↔ p ∉ X at hp
    tauto
  have em : (a+l) % n ∉ B := by
    intro h
    have := hs _ h
    tauto
  have pq : p ≠ q := fun h => pm (h.symm ▸ qm)
  have eq : cuts n B = {p,q} := by
    ext i
    simp only [cuts, mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi,hc⟩
      by_cases h : i ∈ B
      · right
        have hh : nxt n i ∉ B := fun hh => hc (iff_of_true h hh)
        rw [hB] at h
        obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        rw [nxt_shift] at hh
        have hk' := mem_range.mp hk
        have : k+1 ≥ l := Nat.le_of_not_gt (fun hk => hh (mem _ hk))
        rw [show k = l-1 by omega]
      · left
        have hh : nxt n i ∈ B := Classical.byContradiction fun hh => hc (iff_of_false h hh)
        rw [hB] at hh
        obtain ⟨k,hk,hk'⟩ := mem_image.mp hh
        cases k with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_eq_of_lt ha'] at hk'
          exact nxt_inj hi pp (hk'.symm.trans ps.symm)
        | succ k =>
          rw [← nxt_shift] at hk'
          have hi' := nxt_inj (Nat.mod_lt _ hn) hi hk'
          exact (h (hi' ▸ mem k (Nat.lt_of_succ_lt (mem_range.mp hk)))).elim
    · rintro (rfl|rfl)
      · exact ⟨pp, fun h => pm (h.mpr (ps.symm ▸ am))⟩
      · exact ⟨qq, fun h => em (qs ▸ h.mp qm)⟩
  unfold T
  rw [eq]
  refine ⟨?_,card_pair pq⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  simp only [cuts,mem_filter,mem_range]
  rcases hi with rfl|rfl
  · rw [ps]
    change a ∈ X ↔ p ∉ X at hp
    exact ⟨pp, by tauto⟩
  · rw [qs,hs q qm]
    exact ⟨qq, by tauto⟩

lemma flipCut {i : ℕ} :
    i ∈ cuts n (flipSet X B) ↔
    (i ∈ cuts n X ∧ i ∉ cuts n B) ∨ (i ∈ cuts n B ∧ i ∉ cuts n X) := by
  simp only [cuts, mem_filter, flipSet, mem_union, mem_sdiff]
  by_cases h : i ∈ X <;> by_cases k : nxt n i ∈ X <;>
    by_cases p : i ∈ B <;> by_cases q : nxt n i ∈ B <;> simp [h,k,p,q]

lemma dropTwo (hr : R n X B) : T n (flipSet X B) + 2 = T n X := by
  obtain ⟨hs,hc⟩ := boundary hr
  have eq : cuts n (flipSet X B) = cuts n X \ cuts n B := by
    ext i
    rw [flipCut,mem_sdiff]
    exact ⟨fun h => h.elim id (fun h => (h.2 (hs h.1)).elim), Or.inl⟩
  unfold T at *
  rw [eq,← hc]
  exact card_sdiff_add_card_eq_card hs

lemma addTwo (Z : Finset ℕ) (hr : R n X B) : T n (flipSet Z B) ≤ T n Z + 2 := by
  have hs : cuts n (flipSet Z B) ⊆ cuts n Z ∪ cuts n B := by
    intro i hi
    rw [flipCut] at hi
    exact mem_union.mpr (hi.imp And.left And.left)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  change T n (flipSet Z B) ≤ T n Z + T n B at ht
  rw [(boundary hr).2] at ht
  exact ht

def Agrees (X Z : Finset ℕ) (i : ℕ) := (i ∈ X ↔ i ∈ Z)

def Ahead (n : ℕ) (X Z : Finset ℕ) (i : ℕ) : Prop :=
  ∃ k : ℕ, (∀ d ≤ k, ((i+d) % n ∈ X ↔ i ∈ X)) ∧ Agrees X Z ((i+k) % n)

lemma ahead_step {i : ℕ} (hi : i < n) (hm : ¬ Agrees X Z i) (hp : Ahead n X Z i) :
    (i ∈ X ↔ nxt n i ∈ X) ∧ Ahead n X Z (nxt n i) := by
  obtain ⟨k,hs,hk⟩ := hp
  cases k with
  | zero =>
    simp only [Nat.add_zero, Nat.mod_eq_of_lt hi] at hk
    exact (hm hk).elim
  | succ k =>
    have h : nxt n i ∈ X ↔ i ∈ X := hs 1 (by omega)
    have eq : ∀ d, (nxt n i+d) % n = (i+(d+1)) % n := by
      intro d
      unfold nxt
      rw [Nat.mod_add_mod, show i+1+d = i+(d+1) by omega]
    refine ⟨h.symm,k,?_,by rw [eq]; exact hk⟩
    intro d hd
    rw [eq]
    exact (hs _ (by omega)).trans h.symm

open Classical in
noncomputable def score (n : ℕ) (X Z : Finset ℕ) (i : ℕ) : ℕ :=
  if Agrees X Z i then 1 else if Ahead n X Z i then 2 else 0

def cost (n : ℕ) (X : Finset ℕ) (i : ℕ) : ℕ :=
  if ¬ (i ∈ X ↔ nxt n i ∈ X) then 1 else 0

lemma cost_sum : ∑ i ∈ range n, cost n X i = T n X := by
  unfold cost
  rw [← sum_filter]
  simp [T,cuts]

lemma shift_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f (nxt n i) = ∑ i ∈ range n, f i := by
  let g := fun i => f (i % n)
  have he : (∑ i ∈ range n, g i) = ∑ i ∈ range n, f i :=
    sum_congr rfl fun i hi => by simp [g,Nat.mod_eq_of_lt (mem_range.mp hi)]
  have h := sum_range_succ' g n
  rw [sum_range_succ, show g n = g 0 by simp [g], he] at h
  exact (Nat.add_right_cancel h).symm

lemma score_bound (n : ℕ) (X Z : Finset ℕ) (i : ℕ) : score n X Z i ≤ 2 := by
  unfold score
  split
  · omega
  · split <;> omega

lemma score_step {i : ℕ} (hi : i < n)
    (hnext : ¬ (i ∈ X ↔ nxt n i ∈ X) → Ahead n X Z (nxt n i)) :
    cost n X i + score n X Z i ≤ cost n Z i + score n X Z (nxt n i) := by
  classical
  have hin := ahead_step (Z := Z) (X := X) hi
  by_cases hx : (i ∈ X ↔ nxt n i ∈ X)
  · by_cases hz : (i ∈ Z ↔ nxt n i ∈ Z)
    · have eq : Agrees X Z i ↔ Agrees X Z (nxt n i) := by
        unfold Agrees
        rw [hx,hz]
      by_cases hm : Agrees X Z i
      · simp [cost,hx,hz,score,hm,eq.mp hm]
      · by_cases hp : Ahead n X Z i
        · simp [cost,hx,hz,score,hm,mt eq.mpr hm,hp,(hin hm hp).2]
        · simp [cost,hx,hz,score,hm,hp]
    · by_cases hm : Agrees X Z i
      · simp [cost,hx,hz,score,hm]
      · have hm' : Agrees X Z (nxt n i) := by
          unfold Agrees at *
          tauto
        have hb := score_bound n X Z i
        rw [show score n X Z (nxt n i) = 1 by simp [score,hm']]
        simp [cost,hx,hz,hb]
  · have hn := hnext hx
    by_cases hm : Agrees X Z i
    · by_cases hz : (i ∈ Z ↔ nxt n i ∈ Z)
      · have hm' : ¬ Agrees X Z (nxt n i) := by
          unfold Agrees at *
          tauto
        simp [cost,hx,hz,score,hm,hm',hn]
      · by_cases hm' : Agrees X Z (nxt n i) <;> simp [cost,hx,hz,score,hm,hm',hn]
    · have hp : ¬ Ahead n X Z i := fun h => hx (hin hm h).1
      by_cases hm' : Agrees X Z (nxt n i) <;> by_cases hz : (i ∈ Z ↔ nxt n i ∈ Z) <;>
        simp [cost,hx,hz,score,hm,hm',hn,hp]

lemma opposite (ht : T n Z < T n X) :
    ∃ B, R n X B ∧ ∀ i ∈ B, ¬ Agrees X Z i := by
  classical
  by_contra h
  have hnext : ∀ i < n, ¬ (i ∈ X ↔ nxt n i ∈ X) → Ahead n X Z (nxt n i) := by
    intro i hi hc
    obtain ⟨l,_,hr,hs⟩ := getRun hi hc
    by_contra hno
    apply h
    refine ⟨_,hr,?_⟩
    intro j hj hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact hno ⟨k,fun d hd => hs d (hd.trans_lt (mem_range.mp hk)),hm⟩
  have hsum := sum_le_sum (s := range n)
    (fun i hi => score_step (mem_range.mp hi) (hnext i (mem_range.mp hi)))
  rw [sum_add_distrib, sum_add_distrib, cost_sum, cost_sum, shift_sum] at hsum
  exact (Nat.not_le_of_gt ht) (Nat.le_of_add_le_add_right hsum)

lemma flipInside (hx : X ⊆ range n) (hr : R n Y B) : flipSet X B ⊆ range n :=
  union_subset (Subset.trans sdiff_subset hx) (Subset.trans sdiff_subset (inside hr))

lemma val_in (w : ℕ → ℤ) (h : B ⊆ X) :
    V w (flipSet X B) + V w B = V w X := by
  rw [flipSet,sdiff_eq_empty_iff_subset.mpr h,union_empty]
  exact sum_sdiff h

lemma val_out (w : ℕ → ℤ) (h : Disjoint B X) :
    V w (flipSet X B) = V w X + V w B := by
  rw [flipSet,sdiff_eq_self_of_disjoint h.symm,sdiff_eq_self_of_disjoint h]
  exact sum_union h.symm

lemma monoRun (hr : R n X B) : B ⊆ X ∨ Disjoint B X := by
  obtain ⟨a,_,_,_,_,hs,_⟩ := hr
  by_cases h : a ∈ X
  · exact Or.inl fun i hi => (hs i hi).mpr h
  · exact Or.inr (disjoint_left.mpr fun i hi hx => h ((hs i hi).mp hx))

lemma loss (hb : Best n w X) (hr : R n X B) :
    V w X - V w (flipSet X B) = |V w B| := by
  have ht := dropTwo hr
  have h := hb.2 _ (flipInside hb.1 hr) (by omega)
  rcases monoRun hr with hi|ho
  · have := val_in w hi
    rw [abs_of_nonneg (show 0 ≤ V w B by omega)]
    omega
  · have := val_out w ho
    rw [abs_of_nonpos (show V w B ≤ 0 by omega)]
    omega

lemma gain (hb : Best n w X) (hr : R n X B) (ha : ∀ i ∈ B, ¬ Agrees X Z i) :
    V w (flipSet Z B) - V w Z = |V w B| := by
  rw [← loss hb hr]
  rcases monoRun hr with hi|ho
  · have hd : Disjoint B Z :=
      disjoint_left.mpr fun i h hz => ha i h (iff_of_true (hi h) hz)
    have hh := val_in w hi
    rw [val_out w hd]
    omega
  · have hs : B ⊆ Z := by
      intro i h
      exact Classical.byContradiction fun hz =>
        ha i h (iff_of_false (disjoint_left.mp ho h) hz)
    have hh := val_in w hs
    rw [val_out w ho]
    omega

lemma exchange (hb : Best n w X) (hg : G n w X Y) (hz : Z ⊆ range n)
    (ht : T n Z < T n X) :
    ∃ W ⊆ range n, T n W ≤ T n Z + 2 ∧ V w X - V w Y ≤ V w W - V w Z := by
  obtain ⟨B,hr,rfl,hm⟩ := hg
  obtain ⟨C,hc,ha⟩ := opposite ht
  refine ⟨_,flipInside hz hc,addTwo Z hc,?_⟩
  rw [loss hb hr,gain hb hc ha]
  exact hm C hc

lemma stepCount (hg : G n w X Y) : T n Y + 2 = T n X := by
  obtain ⟨_,hr,rfl,_⟩ := hg
  exact dropTwo hr

lemma stepBest (hb : Best n w X) (hg : G n w X Y) : Best n w Y := by
  constructor
  · obtain ⟨_,hr,rfl,_⟩ := hg
    exact flipInside hb.1 hr
  intro Z hz ht
  have he := stepCount hg
  obtain ⟨W,hw,htw,hv⟩ := exchange hb hg hz (by omega)
  have := hb.2 W hw (by omega)
  omega

lemma concave (hb : Best n w X) (hg : G n w X Y) (hg' : G n w Y Z) :
    2*V w Y ≥ V w X + V w Z := by
  have he := stepCount hg
  have he' := stepCount hg'
  have hy := stepBest hb hg
  have hz := stepBest hy hg'
  obtain ⟨W,hw,htw,hv⟩ := exchange hb hg hz.1 (by omega)
  have := hy.2 W hw (by omega)
  omega

lemma initial (n : ℕ) (w : ℕ → ℤ) :
    Best n w ((range n).filter fun i => 0 < w i) := by
  let S := (range n).filter fun i => 0 < w i
  refine ⟨filter_subset _ _,?_⟩
  intro Z hz _
  have h1 : V w (Z ∩ S) ≤ V w S := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro i hi _
    exact le_of_lt (mem_filter.mp hi).2
  have h2 : V w (Z \ (Z ∩ S)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun h => hn (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨hz hi,h⟩⟩)
  have h3 : V w (Z \ (Z ∩ S)) + V w (Z ∩ S) = V w Z :=
    sum_sdiff inter_subset_left
  change V w Z ≤ V w S
  omega

lemma trajectory (f : ℕ → Finset ℕ) {j : ℕ} (h0 : Best n w (f 0))
    (hg : ∀ i < j, G n w (f i) (f (i+1))) :
    T n (f j) + 2*j = T n (f 0) ∧ Best n w (f j) := by
  induction j with
  | zero => exact ⟨by simp,h0⟩
  | succ j ih =>
    obtain ⟨hc,hb⟩ := ih fun i hi => hg i (by omega)
    have hs := hg j (by omega)
    have := stepCount hs
    exact ⟨by omega,stepBest hb hs⟩

end CycExchange

open CycExchange

theorem Conjectures.Goldbach.Gh002CyclicSegmentationFrontier : (by
  classical
  exact
    ∀ n : ℕ, 2 ≤ n → ∀ w : ℕ → ℤ,
      let I := Finset.range n
      let S := I.filter (fun i => 0 < w i)
      let V := fun X : Finset ℕ => ∑ i ∈ X, w i
      let T := fun X : Finset ℕ => (I.filter (fun i => ¬ (i ∈ X ↔ (i+1) % n ∈ X))).card
      let R := fun X B : Finset ℕ => ∃ a ∈ I, ∃ l ∈ Finset.Ico 1 n,
        B = (Finset.range l).image (fun i => (a+i) % n) ∧
        (∀ j ∈ B, (j ∈ X ↔ a ∈ X)) ∧
        (a ∈ X ↔ (a+n-1) % n ∉ X) ∧ (a ∈ X ↔ (a+l) % n ∉ X)
      let G := fun X Y : Finset ℕ => ∃ B : Finset ℕ, R X B ∧
        Y = (X \ B) ∪ (B \ X) ∧ (∀ C : Finset ℕ, R X C → |V B| ≤ |V C|)
      (∀ i ∈ I, w i ≠ 0) →
      ∀ f : ℕ → Finset ℕ, ∀ j : ℕ, f 0 = S → (∀ i < j, G (f i) (f (i+1))) →
        T (f j) + 2*j = T S ∧
        (0 < T (f j) → ∃ Y : Finset ℕ, G (f j) Y) ∧
        (∀ X ⊆ I, T X ≤ T (f j) → V X ≤ V (f j)) ∧
        (∀ i : ℕ, i+2 ≤ j → 2*V (f (i+1)) ≥ V (f i)+V (f (i+2)))) := by
  intro n _ w I S value count runs greedy _ f j hf hg
  change ∀ i < j, G n w (f i) (f (i+1)) at hg
  have h0 : Best n w (f 0) := by rw [hf]; exact initial n w
  obtain ⟨hc,hb⟩ := trajectory f h0 hg
  rw [hf] at hc
  refine ⟨hc,fun ht => continuation w ht,hb.2,?_⟩
  intro i hi
  have hbi := (trajectory f (j := i) h0 (fun k hk => hg k (by omega))).2
  exact concave hbi (hg i (by omega)) (hg (i+1) (by omega))
