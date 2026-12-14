import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackPolicy
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackCost

/-!
SPDX-License-Identifier: Apache-2.0

The signed Buchstab expansion. A list records the mesh labels already
chosen, in decreasing order. Odd lengths are negative nodes, even
lengths positive. We apply the first obstruction policy before the
next expansion, and charge the change once.
-/
noncomputable section
namespace WuChen.Tree
open Finset Mesh Pack
open scoped Classical

def left (n : ℕ) (xs : List ℕ) : ℝ := D - mass (top n) xs

def cut (n : ℕ) (xs : List ℕ) : ℝ :=
  min b ((xs.getLast?.map (bot n)).getD b)

def bound (n : ℕ) (xs : List ℕ) : ℝ :=
  if xs = [] then a else if Even xs.length then min (cut n xs) (left n xs/3) else cut n xs

def next (n : ℕ) (xs : List ℕ) : Finset ℕ := cells n h (bound n xs)

def openStep (n : ℕ) (xs : List ℕ) (i : ℕ) : Prop :=
  ¬ Drop (top n) D xs i ∧ ¬ Charge (top n) xs i

def live (n : ℕ) (xs : List ℕ) : Finset ℕ :=
  (next n xs).filter (openStep n xs)

def rate (n : ℕ) (xs : List ℕ) (i : ℕ) : ℝ :=
  if xs = [] then Pack.Grid.firstWeight (top n i) else 1

def layer (n : ℕ) (w : ℕ → ℝ) : ℕ → (List ℕ → ℝ) → ℝ
  | 0, f => f []
  | j+1, f => layer n w j fun xs =>
    ∑ i ∈ live n xs, (w i * rate n xs i) * f (xs ++ [i])

def budget (n : ℕ) (xs : List ℕ) (i : ℕ) : ℝ :=
  Pack.level (top n) xs i (left n (xs ++ [i]))

/-- Exact losses due to stopping the ideal expansion before its next step. -/
def fee (n : ℕ) (xs : List ℕ) (i : ℕ) : ℝ :=
  if Drop (top n) D xs i then
    4 / left n (xs ++ [i]) * Real.log (left n xs / top n i - 2)
  else if Charge (top n) xs i then 4 / budget n xs i - 4 / left n (xs ++ [i])
  else 0

def debit (n j : ℕ) : ℝ :=
  layer n (wt n) j fun xs =>
    ∑ i ∈ next n xs, (wt n i * rate n xs i) * fee n xs i

variable {n i j : ℕ} {xs : List ℕ}

theorem cut_nil (n : ℕ) : cut n [] = b := by simp [cut]

theorem left_nil (n : ℕ) : left n [] = D := by simp [left]

theorem next_nil (n : ℕ) : next n [] = cells n h a := by simp [next,bound]

theorem cut_snoc (n i : ℕ) (xs : List ℕ) :
    cut n (xs ++ [i]) = min b (bot n i) := by simp [cut]

theorem left_snoc (n i : ℕ) (xs : List ℕ) :
    left n (xs ++ [i]) = left n xs - top n i := by
  simp only [left,mass_append,mass_cons,mass_nil,add_zero]
  ring

theorem cut_le (n : ℕ) (xs : List ℕ) : cut n xs ≤ b := min_le_left _ _

theorem bound_le (n : ℕ) (xs : List ℕ) : bound n xs ≤ a := by
  have h₁ := (cut_le n xs).trans ba.le
  unfold bound
  split
  · exact le_rfl
  split
  · exact (min_le_left _ _).trans h₁
  exact h₁

theorem next_sub (n : ℕ) (xs : List ℕ) : next n xs ⊆ cells n h a := by
  intro i hi
  rw [next,mem_cells] at hi
  exact mem_cells.mpr ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.trans (bound_le _ _)⟩

theorem rate_pos (n i : ℕ) (xs : List ℕ) : 0 < rate n xs i := by
  unfold rate Pack.Grid.firstWeight
  split_ifs <;> norm_num

theorem rate_le (n i : ℕ) (xs : List ℕ) : rate n xs i ≤ 1 := by
  unfold rate Pack.Grid.firstWeight
  split_ifs <;> norm_num

theorem top_le_cut (hi : i ∈ next n xs) (hxs : xs ≠ []) : top n i ≤ cut n xs := by
  have ht := (mem_cells.mp hi).2.2.2
  unfold bound at ht
  rw [ite_eq_right hxs] at ht
  split at ht
  · exact ht.trans (min_le_left ..)
  exact ht

theorem edge_cut (n : ℕ) (xs : List ℕ) (hf : ∀ i ∈ xs, i ∈ cells n h a) :
    Edge n (cut n xs) := by
  induction xs using List.reverseRecOn with
  | nil => rw [cut_nil]; exact edge_b _
  | append_singleton xs i _ =>
    rw [cut_snoc]
    rcases min_choice b (bot n i) with he|he
    · rw [he]; exact edge_b _
    rw [he]; exact edge_bot (mem_cells.mp (hf i (by simp))).1

theorem last_remove {α : Type*} {x y : α} {l u w : List α}
    (he : l ++ [x] = u ++ y :: w) :
    (l = u ∧ y = x) ∨ ∃ t, l = u ++ y :: t := by
  induction w using List.reverseRecOn with
  | nil =>
    have hh : l.length = u.length := by simpa using congrArg List.length he
    have hl := List.append_inj_left he hh
    subst u
    exact Or.inl ⟨rfl,by simpa using he.symm⟩
  | append_singleton w z _ =>
    right
    refine ⟨w,?_⟩
    rw [← List.cons_append,← List.append_assoc] at he
    exact List.append_inj_left he (by
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_singleton] at hh ⊢
      omega)

structure State (n : ℕ) (xs : List ℕ) : Prop where
  cells : ∀ i ∈ xs, i ∈ Mesh.cells n h a
  ordered : xs.Pairwise (· > ·)
  box : Frame (top n) D xs
  cap : ∀ i ∈ xs, cut n xs ≤ bot n i
  floor : h ≤ cut n xs
  room : cut n xs ≤ left n xs
  negative : Odd xs.length → 2 * cut n xs ≤ left n xs

structure Active (n : ℕ) (xs : List ℕ) : Prop extends State n xs where
  clear : Clear (top n) D xs

theorem root (n : ℕ) : Active n [] := by
  have he : Frame (top n) D [] := by
    refine ⟨by norm_num [D,ceiling], by simp, by simp,by simp,by simp,?_⟩
    intro us i ws he
    simp at he
  exact ⟨⟨by simp,by simp,he,by simp,by rw [cut_nil]; exact hb.le,
    by rw [cut_nil,left_nil];norm_num [b,D], by simp⟩,
    by intro us i ws he; simp at he⟩

theorem State.drop_pos (s : State n xs) : 0 < left n xs :=
  h_pos.trans_le (s.floor.trans s.room)

theorem State.sum_nonneg (_s : State n xs) : 0 ≤ mass (top n) xs := by
  unfold mass
  exact List.sum_nonneg (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact top_nonneg _ _)

theorem State.left_le (s : State n xs) : left n xs ≤ D := sub_le_self _ s.sum_nonneg

theorem State.cut_edge (s : State n xs) : Edge n (cut n xs) := edge_cut _ _ s.cells

theorem State.distinct (s : State n xs) : xs.Nodup :=
  s.ordered.imp fun hgt => ne_of_gt hgt

theorem State.len (s : State n xs) : xs.length < 729 := by
  have hs : (xs.length : ℝ) * h ≤ mass (top n) xs := by
    have hf := s.cells
    clear s
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have ht := (mem_cells.mp (hf i List.mem_cons_self)).2.2.1
      have hg := ih (fun t ht => hf _ (List.mem_cons_of_mem _ ht))
      rw [mass_cons,List.length_cons]
      push_cast
      linarith
  by_contra! hl
  have ht : (729:ℝ) ≤ xs.length := by exact_mod_cast hl
  have hp := s.drop_pos
  unfold left D at hp
  unfold h at hs
  linarith only [ht,hp,hs]

theorem State.before (s : State n xs) (hi : i ∈ next n xs) :
    ∀ j ∈ xs, i < j := by
  intro j hj
  exact top_gap_iff.mp ((top_le_cut hi (List.ne_nil_of_mem hj)).trans (s.cap j hj))

theorem cube (hi : i ∈ next n xs) (hx : xs ≠ []) (he : Even xs.length) :
    3 * top n i ≤ left n xs := by
  have hh := (mem_cells.mp hi).2.2.2
  rw [bound,ite_eq_right hx,ite_eq_left he] at hh
  linarith only [hh.trans (min_le_right _ _)]

end WuChen.Tree
end

/-!
SPDX-License-Identifier: Apache-2.0

A leaf is specified by a path, its sign, level and sifting limit.
F returns a signed number at a leaf, w supplies the one-prime weights.
-/
noncomputable section
namespace WuChen.Tree
open Finset Pack Mesh
open scoped Classical

abbrev Read := List ℕ → Bool → ℝ → ℝ → ℝ

def normal (n : ℕ) (F : Read) (xs : List ℕ) : ℝ :=
  if Even xs.length then F xs true (left n xs) (min h (left n xs / 3))
  else F xs false (left n xs) h

def shifted (n : ℕ) (F : Read) (xs : List ℕ) (i : ℕ) : ℝ :=
  F (xs ++ [i]) true (budget n xs i) (budget n xs i / 3)

def outgoing (n : ℕ) (w : ℕ → ℝ) (F : Read) (xs : List ℕ) : ℝ :=
  normal n F xs +
    ∑ i ∈ next n xs, (w i * rate n xs i) *
      (if Charge (top n) xs i then shifted n F xs i else 0)

def account (n : ℕ) (w : ℕ → ℝ) (F : Read) : ℝ :=
  ∑ j ∈ range 729, layer n w j (outgoing n w F)

end WuChen.Tree
end

/-!
SPDX-License-Identifier: Apache-2.0

Admissibility of every generated path. Children at which a cost is
charged still satisfy the geometric and ordering constraints.
-/
noncomputable section
namespace WuChen.Tree
open Finset Mesh Pack
open scoped Classical

variable {n i j : ℕ} {xs : List ℕ}

theorem State.frame_snoc (s : State n xs) (hi : i ∈ Tree.next n xs) :
    Frame (top n) D (xs ++ [i]) := by
  have hpos := h_pos.trans (mem_cells.mp hi).2.2.1
  have horder : (xs ++ [i]).Pairwise (fun x y => top n y ≤ top n x) := by
    refine List.pairwise_append.mpr ⟨s.box.down,by simp,?_⟩
    intro j hj k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ((top_strict n) (s.before hi _ hj)).le
  refine ⟨s.box.limit,?_,horder,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact s.box.pos j h
    obtain rfl := List.mem_singleton.mp h
    exact hpos
  · intro x us he
    have hx : x ∈ xs ++ [i] := by rw [he];simp
    rcases List.mem_append.mp hx with hx|hx
    · have hh := (mem_cells.mp (s.cells x hx)).2.2.2
      exact hh.trans (by norm_num [a])
    obtain rfl := List.mem_singleton.mp hx
    exact (mem_cells.mp (next_sub _ _ hi)).2.2.2.trans (by norm_num [a])
  · intro x y us he
    rcases last_remove (u := [x]) (y := y) (w := us) he with ⟨rfl,rfl⟩|⟨vs,hvs⟩
    · exact ((top_le_cut hi (by simp)).trans (cut_le _ _)).trans (by norm_num [b])
    exact s.box.second _ _ vs hvs
  · intro us x ws he hn ho
    rcases last_remove he with ⟨rfl,rfl⟩|⟨vs,hvs⟩
    · have hh := cube hi (by intro he; simp [he] at hn) ho
      unfold left at hh
      linarith only [hh]
    exact s.box.cube us x vs hvs hn ho

theorem State.next (s : State n xs) (hi : i ∈ Tree.next n xs) :
    State n (xs ++ [i]) := by
  have hhi := next_sub _ _ hi
  have hl := bot_ge (edge_h _) hi
  have hxle : cut n (xs ++ [i]) ≤ top n i :=
    (cut_snoc _ _ _).trans_le ((min_le_right _ _).trans (bot_lt _ _).le)
  refine ⟨?_,?_,s.frame_snoc hi,?_,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact s.cells _ h
    obtain rfl := List.mem_singleton.mp h
    exact hhi
  · refine List.pairwise_append.mpr ⟨s.ordered,by simp,?_⟩
    intro j hj k hk
    obtain rfl := List.mem_singleton.mp hk
    exact s.before hi j hj
  · intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact hxle.trans (top_gap (s.before hi j h))
    obtain rfl := List.mem_singleton.mp h
    rw [cut_snoc]
    exact min_le_right _ _
  · rw [cut_snoc]
    exact le_min hb.le hl
  · rw [left_snoc]
    by_cases hnil : xs = []
    · subst xs
      have htop := (mem_cells.mp hhi).2.2.2
      have hcut := cut_le n ([] ++ [i])
      rw [left_nil]
      unfold a at htop
      unfold b at hcut
      unfold D
      linarith only [htop,hcut]
    have htop := top_le_cut hi hnil
    rcases Nat.even_or_odd xs.length with he|ho
    · linarith only [hxle,cube hi hnil he,h_pos,(mem_cells.mp hi).2.2.1]
    linarith only [hxle,s.negative ho,htop]
  · intro ho
    rw [left_snoc]
    by_cases hnil : xs = []
    · subst xs
      have htop := (mem_cells.mp hhi).2.2.2
      have hcut := cut_le n ([] ++ [i])
      rw [left_nil]
      unfold a at htop
      unfold b at hcut
      unfold D
      linarith only [htop,hcut]
    have he : Even xs.length := by simpa [Nat.odd_add_one] using ho
    linarith only [hxle,cube hi hnil he]

theorem mem_live : i ∈ live n xs ↔ i ∈ next n xs ∧ openStep n xs i :=
  mem_filter

theorem Active.live (s : Active n xs) (hi : i ∈ Tree.live n xs) :
    Active n (xs ++ [i]) := by
  obtain ⟨hi,hp⟩ := mem_live.mp hi
  refine ⟨s.toState.next hi,?_⟩
  intro us x ws he
  rcases last_remove he with ⟨rfl,rfl⟩|⟨vs,hvs⟩
  · exact hp
  exact s.clear us x vs hvs

theorem on_snoc (hi : i ∈ Tree.next n xs) (hx : xs ≠ []) :
    cut n (xs ++ [i]) = bot n i := by
  rw [cut_snoc]
  exact min_eq_right ((bot_lt _ _).le.trans ((top_le_cut hi hx).trans (cut_le _ _)))

theorem State.range_top (s : State n xs) (hi : i ∈ Tree.next n xs) :
    h < top n i ∧ top n i ≤ a ∧ cut n (xs ++ [i]) ≥ h :=
  ⟨(mem_cells.mp hi).2.2.1,(mem_cells.mp (next_sub _ _ hi)).2.2.2,(s.next hi).floor⟩

theorem paid_not_dropped (hp : Charge (top n) xs i) :
    ¬ Drop (top n) D xs i := fun hd => (Nat.not_even_iff_odd.mpr hp.odd) hd.even

theorem State.neg_cut (s : State n xs) (hi : i ∈ Tree.next n xs) (he : Even xs.length) :
    2 * cut n (xs ++ [i]) ≤ left n (xs ++ [i]) :=
  (s.next hi).negative (by simpa [Nat.odd_add_one] using he)

end WuChen.Tree
end

/-!
SPDX-License-Identifier: Apache-2.0

The level sum is a positive linear combination when the weights
are nonnegative. It vanishes identically at depth 729, irrespective
of the size of the grid.
-/
noncomputable section
namespace WuChen.Tree
open Finset Mesh Pack
open scoped Classical

variable {n i j : ℕ} {w : ℕ → ℝ} {f g : List ℕ → ℝ} {C : ℝ}

theorem wt_nn (n : ℕ) : ∀ i ∈ cells n h a, 0 ≤ wt n i :=
  fun _ hi => (wt_pos h_pos (edge_h _) hi).le

theorem live_sub (n : ℕ) (xs : List ℕ) : live n xs ⊆ cells n h a :=
  (filter_subset _ _).trans (next_sub n xs)

theorem layer_add (n : ℕ) (w : ℕ → ℝ) (j : ℕ) (f g : List ℕ → ℝ) :
    layer n w j (fun xs => f xs + g xs) = layer n w j f + layer n w j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    simp only [layer,mul_add,sum_add_distrib]
    exact ih _ _

theorem layer_mul (n : ℕ) (w : ℕ → ℝ) (j : ℕ) (c : ℝ) (f : List ℕ → ℝ) :
    layer n w j (fun xs => c * f xs) = c * layer n w j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    simp only [layer,mul_left_comm _ c,← mul_sum]
    exact ih _

theorem layer_zero (n : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    layer n w j (fun _ => 0) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [layer,mul_zero,sum_const_zero] using ih

theorem layer_mono (hw : ∀ i ∈ cells n h a, 0 ≤ w i)
    (hfg : ∀ xs, xs.length = j → Active n xs → f xs ≤ g xs) :
    layer n w j f ≤ layer n w j g := by
  induction j generalizing f g with
  | zero => exact hfg [] rfl (root n)
  | succ j ih =>
    simp only [layer]
    apply ih
    intro xs hx hs
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hfg (xs ++ [i]) (by simp [hx]) (hs.live hi)) ?_
    exact mul_nonneg (hw i (live_sub _ _ hi)) (rate_pos _ _ _).le

theorem layer_congr (hfg : ∀ xs, xs.length = j → Active n xs → f xs = g xs) :
    layer n w j f = layer n w j g := by
  induction j generalizing f g with
  | zero => exact hfg [] rfl (root n)
  | succ j ih =>
    simp only [layer]
    apply ih
    intro xs hx hs
    apply sum_congr rfl
    intro i hi
    rw [hfg _ (by simp [hx]) (hs.live hi)]

theorem layer_end (n : ℕ) (w : ℕ → ℝ) (f : List ℕ → ℝ) : layer n w 729 f = 0 := by
  refine (layer_congr (g := fun _ => 0) ?_).trans (layer_zero _ _ _)
  intro xs hx hs
  exact (hs.toState.len.ne hx).elim

theorem layer_nn (hw : ∀ i ∈ cells n h a, 0 ≤ w i)
    (hf : ∀ xs, xs.length = j → Active n xs → 0 ≤ f xs) : 0 ≤ layer n w j f :=
  (layer_zero n w j).symm.trans_le (layer_mono hw hf)

theorem layer_bound (hw : ∀ i ∈ cells n h a, 0 ≤ w i)
    (hc : ∑ i ∈ cells n h a, w i ≤ C) (j : ℕ) :
    layer n w j (fun _ => 1) ≤ C ^ j := by
  have hC : 0 ≤ C := (sum_nonneg hw).trans hc
  induction j with
  | zero => simp [layer]
  | succ j ih =>
    rw [pow_succ',layer]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hC)
    rw [← layer_mul]
    apply layer_mono hw
    intro xs _ _
    simp only [mul_one]
    calc
      _ ≤ ∑ i ∈ live n xs, w i := by
        refine sum_le_sum fun i hi => mul_le_of_le_one_right
          (hw _ (live_sub _ _ hi)) (rate_le n i xs)
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (live_sub n xs)
        (fun i hi _ => hw i hi)).trans hc

theorem layer_sum {α : Type*} (n : ℕ) (w : ℕ → ℝ) (j : ℕ)
    (s : Finset α) (F : α → List ℕ → ℝ) :
    layer n w j (fun xs => ∑ i ∈ s, F i xs) = ∑ i ∈ s, layer n w j (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [layer_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [layer_add,ih]

end WuChen.Tree
end
