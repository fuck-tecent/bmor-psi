import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.RingTheory.Nakayama
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part085Lyndon

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Reduction
section

/-!
# Combinatorial part of the confluence reduction

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.
We streamline some of the induction and keep track of an extra
safety property so as to require only a simple case of analytic
confluence.

* Under the kernel congruence, words without Y can be replaced
  with polynomials without X.
* After doubling, this means inputs with all block lengths even
  reduce to combinations of alternating words.
* To treat an odd block, we need to delete a letter. This works
  up to an error term pushing the odd block further along. The
  colors of Z let us do it locally. An invariant ensures that
  even through these deletions, any Y is preceded (somewhere)
  by X; this crucial property ('safety') will be needed for
  merger.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}

/-! ## Finite alphabets -/

def Uses (s : Finset Letter) (w : W) : Prop := ∀ a ∈ w, a ∈ s

theorem finite_alphabet (P : Poly) :
    ∃ s, X ∈ s ∧ Y ∈ s ∧ On (Uses s) P := by
  refine ⟨insert X (insert Y (P.support.biUnion List.toFinset)), by simp, by simp, ?_⟩
  intro w hw a ha
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact .inr (.inr ⟨w,Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr ha⟩)

theorem del_congr_word {S : Letter → Prop} {p q : Weight} (hx : S X)
    (hp : ∀ a b, S a → S b → p a b = q a b)
    {l : Letter} (hl : S l) (hw : ∀ a ∈ w, S a) :
    del p l (word w) = del q l (word w) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [del_cons, del_cons, ih ha (fun _ hb => hw _ (List.mem_cons_of_mem a hb)),
      hp _ _ ha hl, hp _ _ ha]
    cases w
    · exact hx
    · exact hw _ (by simp)

theorem On.del_congr_alphabet {s : Finset Letter} {p q : Weight}
    (h : On (Uses s) P) (hx : X ∈ s) (hy : Y ∈ s)
    (hp : ∀ a b, a ∈ s → b ∈ s → p a b = q a b) :
    del p Y P = del q Y P :=
  h.induct (motive := fun P => del p Y P = del q Y P) (by simp) (fun _ => del_congr_word hx hp hy)
    (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ h => by rw [map_neg,map_neg,h])

theorem del_zero (l : Letter) (P : Poly) : del 0 l P = 0 := by
  simpa using del_add 0 0 l P

theorem On.D_zero {s : Finset Letter} (h : On (Uses s) P)
    (hx : X ∈ s) (hy : Y ∈ s) (hb : b ∉ s) (a : Letter) :
    D a b P = 0 := by
  rw [D, h.del_congr_alphabet hx hy (q := 0), del_zero]
  intro i j hi hj
  simp [pair, show i ≠ b from fun e => hb (e ▸ hi), show j ≠ b from fun e => hb (e ▸ hj)]

theorem del_missing {p : Weight} (hp : ∀ i j, i ≠ b → j ≠ b → p i j = 0)
    (hx : X ≠ b) (hw : b ∉ a :: w) (l : Letter) :
    del p l (word (a :: w)) = p a l • word w := by
  simp only [List.mem_cons, not_or] at hw
  rw [del_cons, del_congr_word (q := 0) hx hp (Ne.symm hw.1)
    (fun _ hi e => hw.2 (e ▸ hi)), del_zero, hp _ (head w) (Ne.symm hw.1)]
  · simp
  · cases w
    · exact hx
    · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))

/-! ## Axis change -/

structure Face (a : Letter) (n : ℕ) (w : W) : Prop where
  legal : Legal w
  len : w.length = n
  avoid : a ∉ w

theorem Cut.face {p : Weight} {v : W} (h : Cut p Y w v) (hw : Face a (n+1) w) :
    Face a n v :=
  ⟨h.legal hw.legal, Nat.succ.inj (h.length.symm.trans hw.len),
    fun hm => hw.avoid (h.sublist.subset hm)⟩

theorem On.face_X_proj (h : On (Face X (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  rintro (_ | ⟨a,w⟩) hw hp
  · simpa using hw.len
  · rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
    · exact hw.avoid (by simp)
    · exact hw.legal.first rfl

theorem On.face_Y_proj (h : On (Face Y (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  intro w hw hp
  cases w using List.reverseRecOn with
  | nil => simpa using hw.len
  | append_singleton w a =>
    rcases hp.base (a := a) (by simp) with rfl|rfl
    · exact hw.legal.ok (by simp)
    · exact hw.avoid (by simp)

def antid (a : Letter) : Poly →+ Poly := extend fun w => - word (w ++ [a])

@[simp] theorem antid_word (a : Letter) (w : W) :
    antid a (word w) = -word (w ++ [a]) := extend_word ..

theorem On.antid_face (h : On (Face X (n+1)) P) (ha : a ≠ X) :
    On (Face X (n+2)) (antid a P) := by
  refine h.map fun w hw => ?_
  rw [antid_word]
  refine On.neg (.single ⟨⟨by simpa [EndOK], ?_⟩, by simp [hw.len],
    by simp [hw.avoid, ha.symm]⟩)
  rw [List.head?_append_of_ne_nil]
  swap; · exact fun e => by simpa [e] using hw.len
  exact hw.legal.first

private theorem del_end (hw : X ∉ w) (ha : a ≠ X) {l : Letter} (hl : l ≠ X)
    (b : Letter) :
    del (pair X b) l (word (w ++ [a])) = if a = b then -word w else 0 := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append, del_cons]
    by_cases h : a = b
    · subst b; simp [pair, hl, ha]
    · simp [pair, ha, h]
  | cons c w ih =>
    simp at hw
    have hc : c ≠ X := Ne.symm hw.1
    have hn : head (w ++ [a]) ≠ X := by
      cases w
      · exact ha
      · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
    rw [List.cons_append, del_cons, ih hw.2 hc]
    split <;> simp [pair, hc, hl, hn]

theorem On.D_antid (h : On (Face X n) P) (ha : a ≠ X) (b : Letter) :
    D X b (antid a P) = if a = b then P else 0 := by
  refine h.induct (motive := fun P => D X b (antid a P) = if a = b then P else 0) (by simp) ?_ ?_ ?_
  · intro w hw
    rw [antid_word,map_neg,D,del_end hw.avoid ha (by simp)]
    split <;> simp
  · intro _ _ h g; rw [map_add,map_add,h,g]; split <;> simp
  · intro _ h; rw [map_neg,map_neg,h]; split <;> simp

/-- Words without Y can be replaced simultaneously. -/
theorem On.replace (h : On (Face Y n) P) :
    ∃ Q, On (Face X n) Q ∧ P - Q ∈ kernel X := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
    simp [List.length_eq_zero_iff.mp hw.len]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw.len
      simpa [EndOK,eq_comm] using hw.legal.ok
    | succ n =>
      choose Q hQ hK using fun a =>
        ih (P := D X a P) (h.map fun w hw => (on_del _ _ w).mono fun _ hc => hc.face hw)
      obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
      have hout := On.sum fun a (ha : a ∈ s.erase X) => (hQ a).antid_face (Finset.mem_erase.mp ha).1
      refine ⟨_, hout, kernel_intro ?_ ?_⟩
      · rw [map_sub,h.face_Y_proj,hout.face_X_proj,sub_zero]
        exact Even.zero
      intro b hb
      rw [map_sub,map_sum,Finset.sum_congr rfl
        (fun a ha => (hQ a).D_antid (Finset.mem_erase.mp ha).1 b), Finset.sum_ite_eq']
      by_cases hbs : b ∈ s
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hb,hbs⟩)]
        exact hK b
      · simp [hbs, hs.D_zero hx hy hbs]

end Confluence

/-- No two consecutive occurrences. -/
abbrev Gap {α : Type*} (a : α) := List.IsChain (fun i j => i = a → j ≠ a)

namespace Confluence

open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}

/-! ## Safety -/

def live (i : ℕ) : Letter → Bool
  | Z j => decide (i ≤ j)
  | _ => false

/-- Every Y is preceded by more X's than live Z's. -/
def Guard (i : ℕ) (w : W) : Prop :=
  ∀ u v : W, w = u ++ Y :: v → u.countP (live i) < u.count X

theorem Guard.mono (h : Guard i w) (hij : i ≤ j) : Guard j w := by
  intro u v e
  refine lt_of_le_of_lt (List.countP_mono_left ?_) (h u v e)
  rintro (_|_|k) _ <;> simp [live]
  omega

theorem Guard.safe (h : Guard i w) : Safe w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | X => trivial
    | Y => simpa using h [] w rfl
    | Z j =>
      apply ih
      rintro u v rfl
      have hh := h (Z j :: u) v rfl
      rw [List.countP_cons, List.count_cons_of_ne (by simp)] at hh
      omega

private theorem live_drop (i : ℕ) (w : W) :
    w.countP (live i) = w.countP (live (i+1)) + w.count (Z i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    cases a <;> simp [live]
    split_ifs <;> omega

theorem Cut.guard (hc : Cut (pair X (Z i)) Y w v) (hw : Guard i w) :
    Guard (i+1) v := by
  obtain ⟨x,a,y,rfl,rfl,h⟩ := hc
  intro u z he
  by_cases hin : ∃ t : W, u = x ++ t
  · obtain ⟨t,rfl⟩ := hin
    rw [List.append_assoc,List.append_cancel_left_eq] at he
    subst y
    have hb := hw (x ++ a :: t) z (by simp)
    rw [live_drop] at hb
    have zm : Z i ∈ x ++ a :: t := by
      by_contra hn
      simp at hn
      have hl : prev Y x ≠ Z i := by
        unfold prev
        cases e : x.getLast? with
        | none => simp
        | some => exact fun ee => hn.1 (ee ▸ List.mem_of_getLast? e)
      have hr : head (t ++ Y :: z) ≠ Z i := by
        cases t <;> simp at hn ⊢
        exact Ne.symm hn.2.2.1
      simp [pair,Ne.symm hn.2.1,hl,hr] at h
    have zp := List.count_pos_iff.mpr zm
    simp only [List.countP_append, List.count_append, List.countP_cons, List.count_cons] at hb zp ⊢
    have : (if a == X then 1 else 0) ≤ 1 := by split <;> decide
    omega
  · obtain ⟨t,rfl,he'⟩ := (List.append_eq_append_iff.mp he).resolve_left (by
      rintro ⟨t,ht,-⟩; exact hin ⟨t,ht⟩)
    cases t with
    | nil => exact (hin ⟨[], by simp⟩).elim
    | cons b t =>
      cases he'
      exact hw.mono (Nat.le_succ i) u (t ++ a :: y) (by simp)

theorem guard_twice (w : W) (i : ℕ) : Guard i (twice w) := by
  induction w with
  | nil =>
    intro u v h
    simp [twice] at h
  | cons a w ih =>
    rintro (_|⟨b,(_|⟨c,u⟩)⟩) v h
    · cases h
    · cases h; simp [live]
    obtain ⟨rfl,rfl,e⟩ : X = b ∧ a = c ∧ twice w = u ++ Y :: v := by simpa [twice] using h
    have := ih _ _ e
    rw [List.countP_cons,List.countP_cons,List.count_cons_self,List.count_cons]
    rw [show live i X = false from rfl, ite_eq_right (by decide : ¬false = true)]
    split <;> omega

/-! ## Shape of output -/

structure Good (i n k : ℕ) (w : W) : Prop where
  len : w.length = n
  excess : n ≤ 2 * w.count X + k
  legal : Legal w
  gap : Gap X w
  guard : Guard i w

theorem Cut.gap {p : Weight} (h : Cut p Y w v) (hw : Gap X w) :
    Gap X v := by
  obtain ⟨u,a,t,rfl,rfl,h⟩ := h
  obtain ⟨hu,ht,-⟩ := List.isChain_append.mp hw
  refine hu.append (List.isChain_cons.mp ht).2 ?_
  rintro _ hx _ hy rfl rfl
  simp [prev,head,show _ = _ from hx,show _ = _ from hy] at h

variable {k : ℕ}

theorem Cut.good (hc : Cut (pair X (Z i)) Y w v) (hw : Good i (n+1) k w) :
    Good (i+1) n (k+1) v := by
  refine ⟨Nat.succ.inj (hc.length.symm.trans hw.len), ?_, hc.legal hw.legal,
    hc.gap hw.gap, hc.guard hw.guard⟩
  obtain ⟨u,a,t,rfl,rfl,-⟩ := hc
  have := hw.excess
  simp only [List.count_append,List.count_cons] at this ⊢
  split at this <;> omega

theorem Face.good_twice (h : Face X n w) (i : ℕ) :
    Good i (2*n) 0 (twice w) := by
  refine ⟨by simp [h.len], ?_, h.legal.twice_legal, ?_, guard_twice w i⟩
  · rw [← h.len, add_zero]
    clear h
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [twice,List.count_cons_self,List.count_cons,List.length_cons]
      omega
  · have ha := h.avoid
    clear h
    induction w with
    | nil => exact List.isChain_nil
    | cons a w ih =>
      simp at ha
      rw [twice, Gap, List.isChain_cons, List.isChain_cons]
      exact ⟨by simpa using Ne.symm ha.1, fun _ _ h => (ha.1 h.symm).elim, ih ha.2⟩

def Red (i n k : ℕ) (P : Poly) : Prop :=
  ∃ Q, On (Good i n k) Q ∧ P - Q ∈ kernel X

namespace Red

theorem zero : Red i n k 0 := ⟨0,.zero,by simp⟩

theorem sub (h : Red i n k P) (g : Red i n k Q) : Red i n k (P - Q) := by
  obtain ⟨P',hp,h⟩ := h
  obtain ⟨Q',hq,g⟩ := g
  refine ⟨_,hp.sub hq,?_⟩
  rw [sub_sub_sub_comm]
  exact (kernel X).sub_mem h g

theorem mono {m k' : ℕ} (h : Red i n k P) (hi : i ≤ j) (hn : n = m) (hk : k ≤ k') :
    Red j m k' P := by
  obtain ⟨P',hp,h⟩ := h
  subst m
  exact ⟨P', hp.mono (fun w hw =>
    ⟨hw.len, hw.excess.trans (Nat.add_le_add_left hk _), hw.legal, hw.gap, hw.guard.mono hi⟩), h⟩

theorem cut (h : Red i (n+1) k P) : Red (i+1) n (k+1) (D X (Z i) P) := by
  obtain ⟨P',hp,h⟩ := h
  exact ⟨D X (Z i) P', hp.map (fun w hw => (on_del _ _ w).mono fun _ hc => hc.good hw),
    by rw [← map_sub]; exact kernel_D h (by simp)⟩

end Red

theorem Face.red_twice (h : Face Y n w) (i : ℕ) :
    Red i (2*n) 0 (word (twice w)) := by
  obtain ⟨P,hP,hK⟩ := (On.single h).replace
  refine ⟨doubleOp P,hP.map ?_,?_⟩
  · intro v hv; rw [double_word]; exact .single (hv.good_twice i)
  · rw [kernel_eq, ← double_word, ← map_sub]
    rw [kernel_eq] at hK
    exact kernel_double ((On.single h.legal).sub (hP.mono fun _ hv => hv.legal)) hK

/-! ## Odd-block step -/

/-- When we cut at a specified color, there may be a second term depending
on the next letter. -/
def correction (i : ℕ) (u : W) : W → Poly
  | [] => 0
  | a :: v => word (u ++ X :: (if a = X then Z i else a) :: v)

private theorem cut_local (hw : Z i ∉ w) :
    cons X (del (pair X (Z i)) X (word (Z i :: w))) = correction i [] w := by
  rw [del_cons]
  cases w with
  | nil => simp [correction]
  | cons a w =>
    rw [del_missing (b := Z i) _ (by simp) hw]
    · by_cases ha : a = X
      · subst a; simp [pair,correction]
      · simp [pair,ha,correction]
    · intro j k hj hk; simp [pair,hj,hk]

private theorem cut_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    {l : Letter} (hl : l ≠ Z i) :
    del (pair X (Z i)) l (word (u ++ X :: Z i :: w)) =
      correction i u w - word (u ++ Z i :: w) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append, del_cons, cut_local hw]
    simp [pair, hl, sub_eq_add_neg]
  | cons a u ih =>
    simp at hu
    have ha : a ≠ Z i := Ne.symm hu.1
    rw [List.cons_append, del_cons, ih hu.2 ha]
    have hh : head (u ++ X :: Z i :: w) ≠ Z i := by
      cases u
      · simp
      · simp at hu
        exact Ne.symm hu.2.1
    simp [pair,hl,ha,hh]
    cases w <;> simp [correction]

theorem red_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    (h : Red i (n+1) k (word (u ++ X :: Z i :: w)))
    (hc : Red (i+1) n (k+1) (correction i u w)) :
    Red (i+1) n (k+1) (word (u ++ Z i :: w)) := by
  have cut := h.cut
  rw [D,cut_raise hu hw (by simp)] at cut
  simpa using hc.sub cut

/-! ## Coding -/

/-- Block with k copies of X. -/
def block (i k : ℕ) : W := List.replicate k X ++ [Z i]

@[simp] theorem len_block (i k : ℕ) : (block i k).length = k+1 := by simp [block]

def colored : List ℕ → W
  | [] => []
  | k :: s => block s.length (k-1) ++ colored s

def odds (s : List ℕ) : ℕ := (s.map (· % 2)).sum

@[simp] theorem odds_nil : odds [] = 0 := rfl

theorem odds_cons (k : ℕ) (s : List ℕ) :
    odds (k :: s) = k % 2 + odds s := rfl

@[simp] theorem odds_reverse (s : List ℕ) : odds s.reverse = odds s := by simp [odds]

variable {s : List ℕ}

theorem map_colored (s : List ℕ) : (colored s).map merge = code s.reverse := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp [colored, block, ih, code_append, code_singleton, merge]

theorem colored_legal (s : List ℕ) : Legal (colored s) ∧ Safe (colored s) := by
  have hy : Y ∉ colored s := by induction s <;> simp [colored,block, *]
  have hg : Guard 0 (colored s) := by
    intro u v he
    simp [he] at hy
  refine ⟨⟨endOK_merge.mp ?_, fun h => hy (List.mem_of_mem_head? h)⟩, hg.safe⟩
  rw [map_colored]
  exact code_end _

theorem colored_avoid (hi : s.length ≤ i) : Z i ∉ colored s := by
  induction s with
  | nil => simp [colored]
  | cons k s ih =>
    have ht : s.length < i := hi
    simp [colored,block,ht.ne',ih ht.le]

theorem twice_append (v w : W) : twice (v ++ w) = twice v ++ twice w := by
  induction v <;> simp [twice, *]

theorem twice_block (i k : ℕ) : twice (block i k) = block i (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block i (k+1) = X :: block i k from rfl, twice, ih,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl

/-- Already processed initial segment. -/
structure Start (i : ℕ) (w : W) : Prop where
  base : ∃ v, w = twice v ∧ Face Y v.length v
  avoid : ∀ j < i, Z j ∉ w

theorem Start.nil (i : ℕ) : Start i [] :=
  ⟨⟨[],rfl,legal_nil,rfl,by simp⟩, by simp⟩

theorem Start.more (h : Start i w) (hj : j ≤ i) (hk : (k+1) % 2 = 0) :
    Start j (w ++ block j k) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := h.base
    have hy : Y ∉ v ++ block j (k/2) := by simp [block,hv.avoid]
    exact ⟨_,by rw [twice_append,twice_block,show 2*(k/2)+1 = k by omega],
      ⟨by simp [EndOK,block],fun e => hy (List.mem_of_mem_head? e)⟩,rfl,hy⟩
  · intro l hl; simp [h.avoid l (hl.trans_le hj),block,hl.ne]

/-! ## Reduction -/

/-- Induct on the number of unprocessed blocks. -/
theorem Start.reduce (h : Start s.length w) (hs : ∀ k ∈ s, 0 < k) :
    Red s.length (w.length + s.sum) (odds s) (word (w ++ colored s)) := by
  induction s using (measure List.length).wf.induction generalizing w with
  | h s ih =>
    cases s with
    | nil =>
      obtain ⟨v,rfl,hv⟩ := h.base
      simpa [colored] using hv.red_twice 0
    | cons k s =>
      simp +contextual at hs
      obtain ⟨hk,hs⟩ := hs
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [List.length_cons] at h ⊢
      rw [odds_cons,List.sum_cons,colored,Nat.succ_sub_one]
      have absorb (l : ℕ) (hl : (l+1) % 2=0)
          (t : List ℕ) (lt : t.length ≤ s.length) (ht : ∀ k ∈ t, 0 < k) :
          Red t.length (w.length + (l+1+t.sum)) (odds t)
            (word ((w ++ List.replicate l X) ++ Z t.length :: colored t)) := by
        simpa [block,Nat.add_assoc] using ih t (Nat.lt_succ_of_le lt)
          (h.more (lt.trans (Nat.le_succ _)) hl) ht
      rw [block,List.append_assoc, ← List.append_assoc w]
      by_cases he : (k+1) % 2=0
      · exact (absorb k he s le_rfl hs).mono (by omega) rfl (by omega)
      have he' : (k+1+1) % 2=0 := by omega
      specialize absorb _ he'
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] at absorb
      rw [show _ % 2 + odds s = odds s + 1 by omega]
      refine red_raise ?_ (colored_avoid le_rfl) ?_ ?_
      · simp [h.avoid s.length (by omega)]
      · rw [List.append_assoc]
        exact (absorb s le_rfl hs).mono le_rfl (by omega) le_rfl
      cases s with
      | nil => exact Red.zero
      | cons l s =>
        simp at hs
        rw [List.sum_cons,List.length_cons,odds_cons]
        match l with
        | 0 => omega
        | 1 =>
          simp [colored,block,correction]
          exact (absorb s (by simp) hs.2).mono (by omega) (by omega) (by omega)
        | m+2 =>
          rw [colored,show block s.length (m+2-1) = X :: block s.length m by rfl]
          simp [correction]
          exact (absorb ((m+1) :: s) le_rfl (by simpa using hs.2)).mono (by simp)
            (by rw [List.sum_cons]; omega) (by rw [odds_cons]; omega)

/-- Combinatorial reduction for any (positively indexed) word. -/
theorem reduction (hs : ∀ k ∈ s, 0 < k) :
    ∃ w : W, w.map merge = code s ∧ w.length = s.sum ∧ Legal w ∧ Safe w ∧
      ∃ P, On (Good s.length s.sum (odds s)) P ∧ word w - P ∈ kernel Y := by
  have hm : (colored s.reverse).map merge = code s := by simp [map_colored]
  refine ⟨_, hm, ?_, (colored_legal _).1, (colored_legal _).2, ?_⟩
  · simpa [code_length hs] using congrArg List.length hm
  rw [← kernel_eq]
  simpa [Red] using (Start.nil _).reduce (s := s.reverse) (by simpa using hs)

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv
section

/-!
# Derivative of the auxiliary polylogarithms

For the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

We prove the differential equation for G in terms of deletion
operators. To keep the analytic prerequisites light, we work
directly with the expansion f in the endpoint variable, say z:
it has a simple recursion under (z-p)∂_z, where p is the pole
associated to the leading letter.

With a correction for the moving endpoint pole (an arbitrary
left boundary label in the recursion), the error in the desired
equation satisfies the same recursion and zero initial data.
Then we take left boundary pole 1, sum the expansion at z=1,
and the correction vanishes in the sum.

We also identify this solution with the KZ path functions in
an appropriate special case.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}

/-! ## Pole and velocity -/

def pole (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 1
  | Z _ => t⁻¹

def vel (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 0
  | Z _ => -(t^2)⁻¹

theorem pole_deriv (ht : t ≠ 0) (a : Letter) :
    HasDerivAt (fun s => pole s a) (vel t a) t := by
  cases a
  · exact hasDerivAt_const ..
  · exact hasDerivAt_const ..
  · simpa [pole,vel] using hasDerivAt_inv ht

theorem pole_r (ht : t ≠ 0) (ha : a ≠ X) :
    pole t a * r a t = 1 := by cases a <;> simp_all [pole,r]

abbrev wx := pair Y X

/-- Pair weight pairing Y with any Z. -/
def wy : Weight
  | Y, Z _ => 1
  | Z _, Y => 1
  | _, _ => 0

/-- Logarithmic derivative of pole difference (an arbitrary
extension on coincident poles). -/
def ld (t : ℝ) (a b : Letter) : ℝ :=
  t⁻¹ * wx a b + (t-1)⁻¹ * wy a b - t⁻¹

theorem ld_symm (t : ℝ) (a b : Letter) : ld t a b = ld t b a := by
  cases a <;> cases b <;> rfl

theorem ld_mul (ht : t ∈ Set.Ioo 0 1) (a b : Letter) :
    ld t a b * (pole t a - pole t b) = vel t a - vel t b := by
  have hn := ht.1.ne'
  have hn' := sub_ne_zero.mpr ht.2.ne
  cases a <;> cases b <;> simp [ld,wx,pair,wy,pole,vel] <;> field_simp <;> ring

theorem ld_continuous (a b : Letter) :
    ContinuousOn (fun t => ld t a b) (Set.Ioo 0 1) := by
  have hinv := continuousOn_id.inv₀ (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) => ht.1.ne')
  exact ((hinv.mul continuousOn_const).add
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun (t : ℝ) (ht : t ∈ Set.Ioo 0 1) => sub_ne_zero.mpr ht.2.ne)).mul continuousOn_const)).sub hinv

/-! ## Series recursion -/

def dz (g : ℕ → ℝ) (n : ℕ) : ℝ := (n+1) * g (n+1)

/-- (z-p) d/dz. -/
def step (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun g n := n * g n - p * dz g n
  map_add' := by intros; ext; simp [dz]; ring
  map_smul' := by intros; ext; simp [dz]; ring

theorem step_apply (p : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    step p g n = n * g n - p * dz g n := rfl

theorem step_eq_zero {p : ℝ} {g : ℕ → ℝ} (hz : g 0 = 0) (h : step p g = 0) :
    g = 0 := by
  ext n
  change g n = 0
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases hp : p = 0
    · simpa [hp,step_apply,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h (n+1)
    · simpa [step_apply,ih,hp,dz,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h n

theorem step_dz (p : ℝ) (g : ℕ → ℝ) :
    step p (dz g) = dz (step p g) - dz g := by
  ext; simp [step_apply,dz]; ring

theorem step_swap (p q : ℝ) (g : ℕ → ℝ) :
    step p g = step q g + (q-p) • dz g := by
  ext; simp [step_apply]; ring

theorem dz_nil (t : ℝ) : dz (f t []) = 0 := by ext; simp [dz]

theorem step_nil (p t : ℝ) : step p (f t []) = 0 := by
  ext n; cases n <;> simp [step_apply,dz_nil]

theorem f_mul (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    n * f t (a :: w) n = -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [f_cons ha,mul_div_cancel₀ _ (by positivity)]

theorem step_f (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (f t (a :: w)) = f t w := by
  ext n
  rw [step_apply]
  by_cases ha : a = X
  · subst a
    have hw' : w ≠ [] := fun e => (endOK_cons.mp hw).2 e rfl
    rw [pole,zero_mul,sub_zero,f_X]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hw']
    · rw [mul_div_cancel₀ _ (by positivity)]
  rw [f_mul ha, dz, ← Nat.cast_succ, f_mul ha, mul_neg, mul_sum, sum_range_succ,
    show n.succ-n = 1 by omega, pow_one, ← mul_assoc, pole_r ht ha, one_mul]
  have hm (m : ℕ) (hm : m ∈ range n) :
      pole t a * (r a t ^ (n.succ-m) * f t w m) = r a t ^ (n-m) * f t w m := by
    rw [Nat.succ_sub (mem_range.mp hm).le,pow_succ',mul_assoc,← mul_assoc (pole t a),
      pole_r ht ha, one_mul]
  rw [sum_congr rfl hm]
  abel

def ft (t : ℝ) (w : W) (n : ℕ) : ℝ := deriv (fun s => f s w n) t

theorem ft_has (t : ℝ) (w : W) (n : ℕ) :
    HasDerivAt (fun s => f s w n) (ft t w n) t :=
  ((differentiable_f w n) t).hasDerivAt

theorem ft_nil (t : ℝ) : ft t [] = 0 := by ext; simp [ft]

theorem ft_zero (t : ℝ) (w : W) : ft t w 0 = 0 := by simp [ft]

theorem step_ft (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (ft t (a :: w)) =
      ft t w + vel t a • dz (f t (a :: w)) := by
  ext n
  have h := ((ft_has t (a :: w) n).const_mul (n : ℝ)).sub
    ((pole_deriv ht a).mul ((ft_has t (a :: w) (n+1)).const_mul (n+1 : ℝ)))
  have e := (ft_has t w n).unique (h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds ht] with s hs using congrFun (step_f hs hw).symm n))
  simp [step_apply,e,dz]
  ring

/-! ## Differential formula -/

theorem step_extended (ht : t ≠ 0) (h : On (fun v => EndOK (a :: v)) P) :
    step (pole t a) (extend (f t) (cons a P)) = extend (f t) P := by
  refine h.induct (motive := fun P => step (pole t a) (extend (f t) (cons a P)) = extend (f t) P) (by simp) ?_ ?_ ?_
  · intro w hw; rw [cons_word,extend_word,extend_word,step_f ht hw]
  · intro _ _ h g; simp only [map_add,h,g]
  · intro _ h; simp only [map_neg,h]

theorem step_del (ht : t ≠ 0) (hw : EndOK w) (a : Letter) (p : Weight) :
    step (pole t a) (extend (f t) (cons a (del p a (word w)))) =
      extend (f t) (del p a (word w)) :=
  step_extended ht ((on_del p a w).mono fun _ hc => hc.cons_end_ok hw)

theorem del_X_zero (p : Weight) (t : ℝ) (w : W) :
    extend (f t) (del p X (word w)) 0 = 0 := by
  refine (on_del p X w).induct (motive := fun P => extend (f t) P 0 = 0) (by simp) ?_ ?_ ?_
  · rintro _ ⟨u,a,v,-,rfl,h⟩
    rw [extend_word,f_zero,ite_eq_right]
    intro e; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e; exact h rfl
  · intro _ _ h g; simp [h,g]
  · intro _ h; simp [h]

def err (t : ℝ) (l : Letter) (w : W) :=
  ft t w + ld t l (head w) • step (pole t l) (f t w) + vel t l • dz (f t w)
    - t⁻¹ • extend (f t) (del wx l (word w))
    - (t-1)⁻¹ • extend (f t) (del wy l (word w))

theorem err_cons (ht : t ∈ Set.Ioo 0 1) (hw : EndOK (a :: w)) (l : Letter) :
    err t l (a :: w) =
      ft t (a :: w) + ld t a (head w) • f t w + vel t a • dz (f t (a :: w))
      - t⁻¹ • extend (f t) (cons a (del wx a (word w)))
      - (t-1)⁻¹ • extend (f t) (cons a (del wy a (word w))) := by
  rw [err,step_swap _ (pole t a),step_f ht.1.ne' hw,head_cons,ld_symm t l,
    smul_add,smul_smul,ld_mul ht,del_cons,del_cons]
  simp only [map_add,map_zsmul,extend_word]
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  unfold ld
  simp only [Int.cast_sub]
  module

theorem err_zero (ht : t ∈ Set.Ioo 0 1) (hw : EndOK w) (l : Letter) :
    err t l w = 0 := by
  induction w generalizing l with
  | nil => simp [err,ft_nil,step_nil,dz_nil]
  | cons a w ih =>
    refine step_eq_zero (p := pole t a) ?_ ?_
    · rw [err_cons ht hw,← err_cons ht hw X]
      simp [err,vel,pole,step_apply,ft_zero,del_X_zero]
    · have hw' := (endOK_cons.mp hw).1
      have hn := ht.1.ne'
      rw [err_cons ht hw]
      simp only [map_add,map_sub,map_smul,step_ft hn hw,step_dz,step_f hn hw,
        step_del hn hw']
      rw [← ih hw' a,err,smul_sub]
      abel

/-! ## Sum the series -/

def ps (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ n ∈ range k, g n
  map_add' := fun _ _ => sum_add_distrib
  map_smul' := fun _ _ => by rw [smul_sum]; rfl

theorem ps_step (g : ℕ → ℝ) (k : ℕ) :
    ps k (step 1 g) = -(k * g k) := by
  change (∑ n ∈ range k, step 1 g n) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,step_apply,dz,Nat.cast_succ]
    ring

theorem ps_has (hw : EndOK w) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    HasDerivAt (fun s => ps k (f s w))
      (t⁻¹ * ps k (extend (f t) (del wx Y (word w)))
       + (t-1)⁻¹ * ps k (extend (f t) (del wy Y (word w)))
       + ld t Y (head w) * (k * f t w k)) t := by
  have h : HasDerivAt (fun s => ps k (f s w)) (ps k (ft t w)) t :=
    HasDerivAt.fun_sum (fun n (_ : n ∈ range k) => ft_has t w n)
  have e := congrArg (ps k) (err_zero ht hw Y)
  simp [err,vel,pole,ps_step] at e
  convert h using 1
  linear_combination -e

private theorem joint {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s)
    (hc : ContinuousOn g s) (hs : s ∈ 𝓝 t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine ((hc.continuousAt hs).tendsto.comp tendsto_snd).congr_uniformity ?_
  intro U hU
  exact prod_mono le_rfl (le_principal_iff.mpr hs) (h.tendstoUniformlyOnFilter U hU)

theorem On.ps_joint (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P))
      (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t)) := by
  refine h.induct (motive := fun P => Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P)) (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t))) (by simp) ?_ ?_ ?_
  · intro w hw
    simp only [extend_word]
    obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    exact joint (hw.uniform hu) (hw.continuousOn hu) (Icc_mem_nhds ht.1 lt)
  · intro _ _ h g; simp only [map_add,Pi.add_apply]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply]; exact h.neg

private theorem joint_deriv {F F' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (F k) (F' k s) s)
    (hg : ∀ᶠ s in 𝓝 t, Tendsto (fun k => F k s) atTop (𝓝 (g s)))
    (hd : Tendsto (fun p : ℕ × ℝ => F' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 d)) :
    HasDerivAt g d t := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := F') (g' := fun _ => d) ?_ ?_ hg
  · have hh : Tendsto (fun p : ℕ × ℝ => (d,F' p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (uniformity ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
          simpa using (tendsto_const_nhds (x := d)).dist hd)
    exact fun _ hU => hh hU
  · filter_upwards [tendsto_snd.eventually h] with p hp using hp p.1

theorem Legal.deriv (hw : Legal w) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (G w)
      (t⁻¹ * extend G (del wx Y (word w)) t +
       (t-1)⁻¹ * extend G (del wy Y (word w)) t) t := by
  refine joint_deriv ((isOpen_Ioo.eventually_mem ht).mono (fun s hs => ps_has hw.ok hs)) ?_ ?_
  · filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs using
      (hw.summable (.inl ⟨hs.1.le,hs.2⟩)).hasSum.tendsto_sum_nat
  · obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    have hd := joint (hw.decay hu) continuousOn_const (Icc_mem_nhds ht.1 lt)
    have hc := (ld_continuous Y (head w)).continuousAt (isOpen_Ioo.mem_nhds ht)
    have sx := ((On.single hw).del_legal wx).ps_joint ht
    have sy := ((On.single hw).del_legal wy).ps_joint ht
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_snd.inv₀ ht.1.ne').mul sx).add
        (((tendsto_snd.sub_const 1).inv₀ (sub_ne_zero.mpr ht.2.ne)).mul sy)).add
        ((hc.tendsto.comp tendsto_snd).mul hd)

theorem On.deriv (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (extend G P)
      (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t := by
  refine h.induct (motive := fun P => HasDerivAt (extend G P) (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t) ?_ ?_ ?_ ?_
  · simp
  · intro w hw; rw [extend_word]; exact hw.deriv ht
  · intro _ _ h g; simp only [map_add,Pi.add_apply,mul_add]
    rw [add_add_add_comm]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply,mul_neg,← neg_add]; exact h.neg

/-! ## Kernel -/

theorem del_sum {ι : Type*} (s : Finset ι) (p : ι → Weight) (l : Letter) (P : Poly) :
    del (∑ i ∈ s, p i) l P = ∑ i ∈ s, del (p i) l P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [del_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,del_add,ih]

private theorem wy_eq (s : Finset Letter) (a b : Letter) (ha : a ∈ s) (hb : b ∈ s) :
    wy a b = (∑ i ∈ (s.erase X).erase Y, pair Y i) a b := by
  simp only [Finset.sum_apply]
  cases a <;> cases b <;> simp [wy,pair,ha,hb]

theorem kernel_wx (h : P ∈ kernel Y) : del wx Y P ∈ kernel Y :=
  kernel_D h (by simp)

theorem kernel_wy (h : P ∈ kernel Y) : del wy Y P ∈ kernel Y := by
  obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
  rw [hs.del_congr_alphabet hx hy (wy_eq s),del_sum]
  exact (kernel Y).sum_mem fun _ hi => kernel_D h (mem_erase.mp hi).1

end Confluence

/-! ## Identification with KZ functions -/

open OAI.NumberTheory.Transcendence.Curves Filter Topology

namespace RegAt

open Polynomial
variable {f g : ℝ → ℂ} {x y : ℂ}

theorem add (h : RegAt f x) (h' : RegAt g y) :
    RegAt (f + g) (x + y) := by
  obtain ⟨p,hx,h⟩ := h
  obtain ⟨q,hy,h'⟩ := h'
  exact ⟨p+q,by simp [hx,hy],by simpa only [Pi.add_apply,eval_add,add_sub_add_comm,add_zero]
    using (h.add h')⟩

theorem const_mul (h : RegAt f x) (c : ℂ) :
    RegAt (fun t => c * f t) (c*x) := by
  obtain ⟨p,hx,h⟩ := h
  exact ⟨C c * p,by simp [hx], by simpa [mul_sub] using h.const_mul c⟩

theorem neg (h : RegAt f x) : RegAt (-f) (-x) := by
  simpa [Pi.neg_def] using h.const_mul (-1)

theorem of_tendsto (h : Tendsto f (𝓝[<] 1) (𝓝 x)) : RegAt f x :=
  ⟨C x,by simp,by simpa using h.sub_const x⟩

theorem add_error (h : RegAt f x) (he : Tendsto (g - f) (𝓝[<] 1) (𝓝 0)) :
    RegAt g x := by simpa using (of_tendsto he).add h

theorem congr (h : RegAt f x) (he : Set.EqOn f g (Set.Ioo 0 1)) : RegAt g x := by
  apply h.add_error
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simp [he ht]

private theorem reg_zero_unique (h : RegAt 0 x) : x = 0 := by
  obtain ⟨p,hx,h⟩ := h
  let L (t : ℝ) : ℂ := Real.log (1-t)
  have hlim : Tendsto (fun t => p.eval (L t)) (𝓝[<] 1) (𝓝 0) := by simpa [L] using h.neg
  rcases le_or_gt p.degree 0 with hdeg|hdeg
  · rw [eq_C_of_degree_le_zero hdeg] at hx hlim
    simp at hx
    simp only [eval_C] at hlim
    exact hx.symm.trans (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have sub : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← sub_self (1:ℝ)]
        exact (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub 1
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
    have norm_top : Tendsto (fun t => ‖L t‖) (𝓝[<] 1) atTop := by
      simp only [L,Complex.norm_real,Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp sub)
    exact False.elim (hlim.norm.not_tendsto (disjoint_nhds_atTop _)
      (p.tendsto_norm_atTop hdeg norm_top))

theorem unique (h : RegAt f x) (h' : RegAt f y) : x = y :=
  sub_eq_zero.mp (reg_zero_unique (by simpa [sub_eq_add_neg] using h.add h'.neg))

end RegAt

theorem eq_path {f g : ℝ → ℂ} {x : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 x))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt f d t ∧ HasDerivAt g d t) :
    Set.EqOn f g (Set.Ioo 0 1) := by
  have hd (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (f-g) 0 t := by
    obtain ⟨d,hf,hg⟩ := h t ht
    simpa using hf.sub hg
  intro t ht
  suffices (f-g) t = x - x by simpa [sub_eq_zero] using this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.sub hg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

open Confluence Letter

private theorem aux_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => (G ((b :: v).map aux) t : ℂ))
      ((G (v.map aux) t : ℂ) / (t - if b then 1 else 0)) t := by
  have hm : Y ∉ aux b :: v.map aux := by
    change Y ∉ (b :: v).map aux
    intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases a <;> cases e
  have hx : ∀ i j, i ≠ Y → j ≠ Y → wx i j = 0 :=
    fun i j hi hj => by simp [wx,pair,hi,hj]
  have hy : ∀ i j, i ≠ Y → j ≠ Y → wy i j = 0 := by
    intro i j hi hj
    cases i <;> cases j <;> first | rfl | contradiction
  have hd := (legal_aux hv).deriv ht
  rw [List.map_cons,del_missing hx (by simp) hm,del_missing hy (by simp) hm] at hd
  cases b <;> simpa [wx,pair,wy,aux,div_eq_mul_inv,mul_comm] using hd.ofReal_comp

variable {A : Words ℂ Bool} {F : List Bool → ℝ → ℂ} {v : List Bool}

theorem IsKZPath.aux_eq (h : IsKZPath A F) (hv : v.getLast? ≠ some false) :
    Set.EqOn (F v) (fun t => (G (v.map aux) t : ℂ)) (Set.Ioo 0 1) := by
  induction v with
  | nil => exact fun t ht => by simp [h.nil ht]
  | cons b v ih =>
    have he : (b :: v).getLast? = some true := by simpa [List.getLast?_cons] using hv
    have hp : ¬IsPure ((b :: v).map aux) :=
      fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
    apply eq_path (h.at_zero _ he)
    · simpa only [Complex.ofReal_zero,G_at_zero hp] using (legal_aux hv).at_zero.ofReal
    intro t ht
    have hv' : v.getLast? ≠ some false :=
      fun e => hv (by simp [List.getLast?_cons,e])
    exact ⟨_,h.deriv _ _ ht,by rw [ih hv' ht]; exact aux_deriv b v hv ht⟩

theorem IsKZ.reg_aux (h : IsKZ A) (hv : v.getLast? ≠ some false) :
    RegAt (fun t => (G (v.map aux) t : ℂ)) (A v) := by
  obtain ⟨F,hF⟩ := h.path
  exact (hF.regularize v).congr (hF.aux_eq hv)

theorem IsKZ.reg_safe (h : IsKZ A) {w : W} (hw : Legal w) (hs : Safe w) :
    RegAt (fun t => (G w t : ℂ)) (A (w.map merge)) := by
  apply (h.reg_aux (endOK_merge.mpr hw.ok)).add_error
  simpa [Pi.sub_def,merged] using (hs.merger hw).ofReal

theorem IsKZ.aux_value (h : IsKZ A) (hv : v.getLast? ≠ some false)
    (hh : v.head? ≠ some true) :
    A v = (G (v.map aux) 1 : ℂ) := by
  apply (h.reg_aux hv).unique
  exact RegAt.of_tendsto ((legal_aux hv).at_one (by
    rw [List.head?_map]
    cases e : v.head? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact (hh e).elim)).ofReal

theorem IsKZ.pure_value (h : IsKZ A) {w : W} (hw : Legal w) (hp : IsPure w) :
    A (w.map merge) = (G w 0 : ℂ) := by
  have hs : Safe w := by
    cases w with
    | nil => trivial
    | cons a w =>
      rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
      · trivial
      · exact (hw.first rfl).elim
  apply (h.reg_safe hw hs).unique
  have e (t : ℝ) : G w t = G w 0 := by
    exact tsum_congr fun n => (hp.f_invariant t n).trans (hp.f_invariant 0 n).symm
  exact RegAt.of_tendsto (tendsto_const_nhds.congr fun t => congrArg _ (e t).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series
section

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

abbrev Tuple (d : ℕ) := {m : Fin d → ℕ // StrictMono m}

variable {d : ℕ}

def Below (n : ℕ) (m : Tuple d) : Prop := ∀ i, m.val i < n

theorem finite_below (d n : ℕ) : Set.Finite {m : Tuple d | Below n m} := by
  exact ((Set.Finite.pi fun _ : Fin d => Set.finite_Iio n).preimage
    (Subtype.val_injective (p := StrictMono)).injOn).subset (fun m hm i _ => hm i)

def box (d n : ℕ) : Finset (Tuple d) := (finite_below d n).toFinset

theorem mem_box {m : Tuple d} {n : ℕ} : m ∈ box d n ↔ Below n m :=
  Set.Finite.mem_toFinset _

theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h

theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _

theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩

theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]

theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega

def init (m : Tuple (d+1)) : Tuple d :=
  ⟨fun i => m.val i.castSucc, fun _ _ h => m.2 h⟩

def snoc {n : ℕ} (m : Tuple d) (hm : m ∈ box d n) : Tuple (d+1) :=
  ⟨Fin.snoc m.val n, by
    intro i j h
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using mem_box.mp hm i
      | cast j => simpa using m.2 (show i < j from h)⟩

def partialValue (s : Fin d → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ box d n, ∏ i : Fin d, 1 / ((m.val i : ℝ) + 1) ^ s i

theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl

theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]

theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]

theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl

theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp

theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]

/-- A block of weight k gives cumulative summation with denominator exponent k. -/
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]

theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]

theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity

theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn

theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp

@[simp] theorem admissible_nil : Admissible [] := by simp [Admissible]

@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm

theorem Admissible.mzv_pos (hs : Admissible s) : 0 < mzv s :=
  hs.hasSum.summable.tsum_pos (fun m => (mzvTerm_pos _ m).le)
    ⟨fun i => i.val, fun _ _ h => h⟩ (mzvTerm_pos ..)

@[simp] theorem admissible_singleton {k : ℕ} : Admissible [k] ↔ 2 ≤ k := by
  simp [Admissible]; omega

theorem mzv_singleton {k : ℕ} (hk : 2 ≤ k) :
    (mzv [k] : ℂ) = riemannZeta k := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
    rw [Complex.natCast_re]; exact_mod_cast hk), mzv, Complex.ofReal_tsum]
  let e : Tuple 1 ≃ ℕ :=
    { toFun := fun m => m.val 0
      invFun := fun n => ⟨fun _ => n, fun _ _ h => False.elim (h.ne (Subsingleton.elim ..))⟩
      left_inv := fun m => Subtype.ext (funext fun i => congrArg m.val (Subsingleton.elim ..))
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  simp [mzvTerm, e]

theorem MZVSeries.assemblyStep : MZVSeries :=
  ⟨fun _ h => h.hasSum.summable, mzv_nil, fun _ h => mzv_singleton h⟩

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
section

/-!
# Confluence relation

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we deduce the needed relation from differential equations.
Namely, for a homogeneous legal kernel element supported on safe
words, the merged value belongs to twice the lattice of associator
coefficients of that weight. Indeed, by the merger bound, that
value is the regularized limit; meanwhile by recursion, the whole
function can be expressed as a combination of KZ path functions
with coefficients in twice the lattice.

We also record here the realization formula for actual multiple zeta
values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.mzv (h : IsKZ A) {s : List ℕ} (hs : Admissible s) :
    A (code s) = (-1) ^ s.length * (mzv s : ℂ) := by
  rw [h.aux_value (code_end s) hs.code_head, hs.G_eq]
  push_cast
  rfl

theorem Realization.assemblyStep : Realization := fun _ h _ => h.mzv

/-! ## Spaces -/

/-- Module spanned by coefficients in a weight. -/
def coeffSpace (R : Type*) [CommRing R] [Algebra R ℂ] (A : Words ℂ Bool) (n : ℕ) :=
  Submodule.span R (A '' {w | w.length = n})

variable {x y : ℂ} {m n : ℕ}

section
variable {R : Type*} [CommRing R] [Algebra R ℂ]

theorem coeff_mem {w : List Bool} (hw : w.length = n) :
    A w ∈ coeffSpace R A n := Submodule.subset_span ⟨w,hw,rfl⟩

theorem IsKZ.one_mem (h : IsKZ A) : 1 ∈ coeffSpace R A 0 := by
  rw [← h.nil]; exact coeff_mem rfl

theorem shuffleSum_mem (S : Submodule R ℂ) {f : List Bool → ℂ} {u v : List Bool}
    (hf : ∀ w ∈ shuffles u v, f w ∈ S) :
    shuffleSum f u v ∈ S := by
  apply list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact hf w hw

theorem IsKZ.mul_mem (h : IsKZ A) (hx : x ∈ coeffSpace R A m)
    (hy : y ∈ coeffSpace R A n) :
    x * y ∈ coeffSpace R A (m+n) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ coeffSpace R A (m+n))
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [← h.shuffle]
    exact shuffleSum_mem _ fun _ hw =>
      coeff_mem ((length_of_mem_shuffles hw).trans (congrArg₂ _ hu hv))
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

end

namespace Confluence

open Filter Topology Letter

def evenSpace (A : Words ℂ Bool) (n : ℕ) : Submodule ℤ ℂ :=
  Ideal.span {(2:ℤ)} • coeffSpace ℤ A n

theorem even_of_double (hx : x ∈ coeffSpace ℤ A n) : x + x ∈ evenSpace A n := by
  rw [← two_smul ℤ]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hx

theorem even_mul (h : IsKZ A) (hx : x ∈ evenSpace A m) (hy : y ∈ coeffSpace ℤ A n) :
    x*y ∈ evenSpace A (m+n) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz; rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h.mul_mem hz hy)
  · intro _ _ hf hg; rw [add_mul]; exact add_mem hf hg

/-! ## Specialization at 0 -/

def mergedValue (A : Words ℂ Bool) := extend (fun w => A (w.map merge))

@[simp] theorem merged_word (A : Words ℂ Bool) (w : W) :
    mergedValue A (word w) = A (w.map merge) := extend_word ..

variable {P : Poly} {p : W → Prop}

theorem On.merged_mem (h : On p P) (S : Submodule ℤ ℂ)
    (hw : ∀ w, p w → A (w.map merge) ∈ S) :
    mergedValue A P ∈ S :=
  h.induct (motive := fun P => mergedValue A P ∈ S) (by simp) (fun w hp => by rw [merged_word]; exact hw w hp)
    (fun _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun _ hf => by rw [map_neg]; exact neg_mem hf)

theorem On.proj_on (h : On p P) : On p (proj P) :=
  h.map fun w hw => by
    by_cases hp : IsPure w
    · rw [hp.proj_eq]; exact .single hw
    · rw [proj_eq_zero hp]; exact .zero

theorem On.halve (h : On p (P + P)) : On p P := by
  intro w hw
  apply h
  rw [Finsupp.add_apply]
  omega

def polylog (P : Poly) (t : ℝ) : ℂ := extend G P t

def initial (A : Words ℂ Bool) (P : Poly) : ℂ := mergedValue A (proj P)

theorem On.initial_even (h : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) : initial A P ∈ evenSpace A n := by
  obtain ⟨Q,hQ⟩ := kernel_proj hk
  have hs := h.proj_on
  rw [hQ] at hs
  rw [initial,hQ,map_add]
  exact even_of_double (hs.halve.merged_mem _ fun w hw =>
    coeff_mem ((List.length_map ..).trans hw))

theorem On.initial_tendsto (h : On Legal P) (ha : IsKZ A) :
    Tendsto (polylog P) (𝓝[>] 0) (𝓝 (initial A P)) := by
  unfold initial polylog
  refine h.induct (motive := fun P => Tendsto (fun t => (extend G P t : ℂ)) (𝓝[>] 0) (𝓝 (mergedValue A (proj P)))) (by simp) ?_ ?_ ?_
  · intro w hw
    by_cases hp : IsPure w
    · rw [hp.proj_eq,merged_word,ha.pure_value hw hp]
      simpa using hw.at_zero.ofReal
    · rw [proj_eq_zero hp]
      simpa [G_at_zero hp] using hw.at_zero.ofReal
  · intro _ _ hf hg; simpa using hf.add hg
  · intro _ hf; simpa using hf.neg

theorem On.initial_wx (h : On Legal P) : initial A (del wx Y P) = 0 := by
  change mergedValue A (proj (D Y X P)) = 0
  rw [h.proj_YX,map_zero]

theorem On.polylog_deriv (h : On Legal P) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (polylog P)
      (polylog (del wx Y P) t / t + polylog (del wy Y P) t / (t-1)) t := by
  unfold polylog
  simpa [div_eq_mul_inv,mul_comm] using (h.deriv ht).ofReal_comp

/-! ## Integrating -/

/-- Sums of positive-length path functions with even coefficients. -/
inductive Expansion (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) → Prop
  | zero : Expansion A F n 0
  | term {c : ℂ} {m : ℕ} {w : List Bool}
      (hc : c ∈ evenSpace A m) (hw : w.getLast? = some true) (hn : m + w.length = n) :
      Expansion A F n (fun t => c * F w t)
  | add {f g} : Expansion A F n f → Expansion A F n g → Expansion A F n (f+g)
  | congr {f g} : Expansion A F n f → Set.EqOn f g (Set.Ioo 0 1) → Expansion A F n g

variable {F : List Bool → ℝ → ℂ}

namespace Expansion

variable {g : ℝ → ℂ}

theorem at_zero (h : Expansion A F n g) (hf : IsKZPath A F) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | @term c m w _ hw => simpa using (hf.at_zero w hw).const_mul c
  | add _ _ i j => simpa [Pi.add_def] using i.add j
  | congr _ he i => exact i.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he)

theorem reg (h : Expansion A F n g) (ha : IsKZ A) (hf : IsKZPath A F) :
    ∃ x ∈ evenSpace A n, RegAt g x := by
  induction h with
  | zero => exact ⟨0,zero_mem _,RegAt.of_tendsto tendsto_const_nhds⟩
  | @term c m w hc _ hn =>
    exact ⟨_,hn ▸ even_mul ha hc (coeff_mem rfl), (hf.regularize w).const_mul c⟩
  | add _ _ i j =>
    obtain ⟨_,hx,rx⟩ := i
    obtain ⟨_,hy,ry⟩ := j
    exact ⟨_,add_mem hx hy,rx.add ry⟩
  | congr _ he i =>
    obtain ⟨_,hx,rx⟩ := i
    exact ⟨_,hx,rx.congr he⟩

theorem integrate (h : Expansion A F n g) (hf : IsKZPath A F) (b : Bool) :
    ∃ f, Expansion A F (n+1) f ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t / (t - if b then 1 else 0)) t := by
  induction h with
  | zero => exact ⟨0,.zero,fun _ _ => by simp⟩
  | @term c m w hc hw hn =>
    refine ⟨_, .term (w := b :: w) hc (by simp [List.getLast?_cons,hw])
      (by simp [← hn,Nat.add_assoc]), fun t ht => ?_⟩
    rw [mul_div_assoc]; exact (hf.deriv b w ht).const_mul c
  | add _ _ i j =>
    obtain ⟨_,hx,dx⟩ := i
    obtain ⟨_,hy,dy⟩ := j
    exact ⟨_,hx.add hy,fun t ht => by rw [Pi.add_apply,add_div]; exact (dx t ht).add (dy t ht)⟩
  | congr _ he i =>
    obtain ⟨_,hx,dx⟩ := i
    exact ⟨_,hx,fun t ht => by rw [← he ht]; exact dx t ht⟩

end Expansion

theorem On.del_len {p : Weight} (h : On (fun w => w.length = n+1) P) :
    On (fun w => w.length = n) (del p Y P) :=
  h.map (fun w hw => (on_del _ _ w).mono fun _ hc => Nat.succ.inj (hc.length.symm.trans hw))

theorem polylog_expansion (ha : IsKZ A) (hf : IsKZPath A F)
    (hl : On Legal P) (hs : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) :
    Expansion A F n (fun t => polylog P t - initial A P) := by
  induction n generalizing P with
  | zero =>
    refine Expansion.zero.congr fun t _ => ?_
    simp only [Pi.zero_apply,eq_comm (a := (0:ℂ)),sub_eq_zero]
    unfold polylog initial
    refine hs.induct (motive := fun P => (extend G P t : ℂ) = mergedValue A (proj P)) (by simp) ?_ ?_ ?_
    · intro w hw; obtain rfl := List.length_eq_zero_iff.mp hw
      rw [(show IsPure [] from fun _ => by simp).proj_eq]
      simp [ha.nil]
    · intro _ _ h g; simp [h,g]
    · intro _ h; simp [h]
  | succ n ih =>
    have hx := ih (hl.del_legal wx) hs.del_len (kernel_wx hk)
    have hy := ih (hl.del_legal wy) hs.del_len (kernel_wy hk)
    have hc : initial A (del wy Y P) ∈ evenSpace A n :=
      hs.del_len.initial_even (kernel_wy hk)
    obtain ⟨f,hf',df⟩ := hx.integrate hf false
    obtain ⟨g,hg,dg⟩ := hy.integrate hf true
    have he := (hf'.add hg).add (Expansion.term (w := [true]) hc rfl rfl)
    refine he.congr (eq_path (he.at_zero hf) ?_ ?_)
    · simpa using (hl.initial_tendsto ha).sub_const (initial A P)
    · intro t ht
      refine ⟨_, ?_, (hl.polylog_deriv t ht).sub_const _⟩
      convert ((df t ht).add (dg t ht)).add
        ((hf.deriv true [] ht).const_mul (initial A (del wy Y P))) using 1
      · simp only [hl.initial_wx, hf.nil ht, Bool.false_eq_true, ite_false, ite_true, sub_zero]
        rw [← mul_div_assoc, mul_one, add_assoc, ← add_div, sub_add_cancel]

theorem polylog_reg (ha : IsKZ A) (hl : On Legal P) (hs : On Safe P) :
    RegAt (polylog P) (mergedValue A P) := by
  unfold polylog
  refine (hl.and hs).induct (motive := fun P => RegAt (fun t => (extend G P t : ℂ)) (mergedValue A P)) ?_ ?_ ?_ ?_
  · apply RegAt.of_tendsto; simp
  · intro w hw; simpa using ha.reg_safe hw.1 hw.2
  · intro _ _ h g; simpa [Pi.add_def] using h.add g
  · intro _ h; simpa [Pi.neg_def] using h.neg

/-- Merging legal safe words in a kernel element gives a relation mod 2. -/
theorem confluence (ha : IsKZ A) (hl : On Legal P) (hsafe : On Safe P)
    (hs : On (fun w => w.length = n) P) (hk : P ∈ kernel Y) :
    mergedValue A P ∈ evenSpace A n := by
  obtain ⟨F,hf⟩ := ha.path
  obtain ⟨x,hx,rx⟩ := (polylog_expansion ha hf hl hs hk).reg ha hf
  have hr : RegAt (polylog P) (x + initial A P) := by
    simpa [Pi.add_def] using rx.add (RegAt.of_tendsto (tendsto_const_nhds (x := initial A P)))
  rw [(polylog_reg ha hl hsafe).unique hr]
  exact add_mem hx (hs.initial_even hk)

/-- Combine with the combinatorial reduction. -/
theorem code_reduction (ha : IsKZ A) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k)
    (S : Submodule ℤ ℂ) (he : evenSpace A s.sum ≤ S)
    (hg : ∀ w, Good s.length s.sum (odds s) w → A (w.map merge) ∈ S) :
    A (code s) ∈ S := by
  obtain ⟨w,hw,hn,hl,hsafe,P,hP,hk⟩ := reduction hs
  have h := he (confluence ha
    ((On.single hl).sub (hP.mono fun _ g => g.legal))
    ((On.single hsafe).sub (hP.mono fun _ g => g.guard.safe))
    ((On.single hn).sub (hP.mono fun _ g => g.len)) hk)
  rw [map_sub,merged_word,hw] at h
  exact (S.sub_mem_iff_left (hP.merged_mem S hg)).mp h

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning
section

/-!
# Spanning by Hoffman words

We finish the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.
The induction counts odd entries in an arbitrary positive index.
The excess condition and gap condition in our combinatorial
reduction ensure a strict improvement for all terms not yet
Hoffman (after an integral shuffle regularization and duality).

We also set up some convenient combinatorics for later use.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.replicate (h : IsKZ A) (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    A (List.replicate k b) = 0 := by
  have hf := h.factorial_mul_replicate b k
  rw [h.letter, zero_pow hk] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast k.factorial_ne_zero)

/-- Sign changes cost nothing over the integers. -/
theorem sign_mem {R : Type*} [CommRing R] [Algebra R ℂ]
    {S : Submodule R ℂ} {z : ℂ} (n : ℕ) :
    (-1)^n * z ∈ S ↔ z ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih

/-! ## Words with gaps -/

namespace Gap
variable {α : Type*} {a b : α} {u v : List α}

@[simp] theorem cons_iff :
    Gap a (b :: v) ↔ Gap a v ∧ (b = a → v.head? ≠ some a) := by
  rw [Gap,List.isChain_cons]
  simp only [Option.mem_def]
  grind

theorem append_iff :
    Gap a (u ++ v) ↔ Gap a u ∧ Gap a v ∧ (u.getLast? = some a → v.head? ≠ some a) := by
  unfold Gap
  rw [List.isChain_append]
  simp only [Option.mem_def]
  grind

theorem left (h : Gap a (u ++ v)) : Gap a u := (append_iff.mp h).1
theorem right (h : Gap a (u ++ v)) : Gap a v := (append_iff.mp h).2.1

@[simp] theorem singleton : Gap a [b] := List.isChain_singleton _

@[simp] theorem reverse_iff : Gap a v.reverse ↔ Gap a v := by
  unfold Gap
  rw [List.isChain_reverse]
  exact ⟨List.IsChain.imp (fun _ _ h x y => h y x), List.IsChain.imp (fun _ _ h x y => h y x)⟩

theorem map_iff {β : Type*} {c : β} {f : α → β} (hf : ∀ x, f x = c ↔ x = a) :
    Gap c (v.map f) ↔ Gap a v := by
  simp [Gap,List.isChain_map,hf]

end Gap

variable {w v : List Bool}

def Spaced (w : List Bool) : Prop := Gap true (true :: w)

@[simp] theorem spaced_nil : Spaced [] := Gap.singleton

theorem spaced_block (k : ℕ) (w : List Bool) :
    Spaced (List.replicate k false ++ true :: w) ↔ k ≠ 0 ∧ Spaced w := by
  have gap (k : ℕ) : Gap true (List.replicate k false ++ true :: w) ↔ Spaced w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,Gap.cons_iff,ih]; simp
  rw [Spaced,Gap.cons_iff,gap]
  cases k <;> simp [List.replicate_succ]

theorem spaced_code (s : List ℕ) :
    Spaced (code s) ↔ ∀ k ∈ s, 2 ≤ k := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append,code_singleton,List.append_assoc,List.singleton_append,spaced_block,ih]
    rw [show k - 1 ≠ 0 ↔ 2 ≤ k by omega]
    simp [and_comm, or_imp, forall_and]

def EndGap (w : List Bool) : Prop := Gap false (w ++ [false])

@[simp] theorem endGap_true : EndGap (true :: w) ↔ EndGap w := by
  simp [EndGap]

theorem EndGap.dual_spaced (h : EndGap w) : Spaced (dual w) := by
  change Gap false _ at h
  replace h := (Gap.map_iff (f := Bool.not) (c := true) (by simp)).mpr
    (Gap.reverse_iff.mpr h)
  simpa [Spaced,dual] using h

@[simp] theorem dual_length (w : List Bool) : (dual w).length = w.length := by simp [dual]

theorem dual_end (h : w.head? ≠ some true) : (dual w).getLast? ≠ some false := by
  simpa [dual,Option.map_eq_some_iff]

theorem count_target {α : Type*} [DecidableEq α] (w : List α)
    {a : α} {f : α → Bool} {b : Bool} (hf : ∀ x, f x = b ↔ x = a) :
    (w.map f).count b = w.count a := by
  induction w <;> simp [List.count_cons, *]

@[simp] theorem dual_depth (w : List Bool) : (dual w).count true = w.count false := by
  rw [dual,count_target _ (a := false) (by simp),List.count_reverse]

private theorem run (b : Bool) (w : List Bool) :
    ∃ k v, w = List.replicate k b ++ v ∧ v.head? ≠ some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      obtain ⟨k,v,rfl,hv⟩ := ih
      exact ⟨k+1,v,rfl,hv⟩
    · exact ⟨0,_,rfl,by simpa⟩

theorem exists_code (h : w.getLast? ≠ some false) :
    ∃ s, (∀ k ∈ s, 0 < k) ∧ code s = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    obtain ⟨k,v,rfl,hv⟩ := run false w
    cases v with
    | nil =>
      cases k with
      | zero => exact ⟨[],by simp,rfl⟩
      | succ k => simp [List.replicate_succ'] at h
    | cons b v =>
      simp at hv
      subst b
      have lt : v.length < (List.replicate k false ++ true :: v).length := by simp; omega
      obtain ⟨s,hs,rfl⟩ := ih v lt (fun e => h (by simp [List.getLast?_cons,e]))
      exact ⟨s ++ [k+1],by simpa [or_imp,forall_and],by simp [code_append,code_singleton]⟩

/-! ## Integral regularization -/

theorem EndGap.insert_true {p : List Bool} (h : EndGap (p ++ v)) :
    EndGap (p ++ true :: v) := by
  rw [EndGap,List.append_assoc,Gap.append_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1, by simp⟩

private theorem endGap_shuffle {v w p : List Bool} {k : ℕ}
    (hw : w ∈ shuffles (List.replicate k true) v) (h : EndGap (p ++ v)) :
    EndGap (p ++ w) := by
  induction k generalizing v w p with
  | zero => simp at hw; rwa [hw]
  | succ k ih =>
    rw [List.replicate_succ] at hw
    induction v generalizing w p with
    | nil =>
      simp at hw; subst w
      exact (ih (by simp) h).insert_true
    | cons a v ih' =>
      rw [shuffles_cons_cons] at hw
      rcases List.mem_append.mp hw with h'|h'
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        exact (ih hz h).insert_true
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        simpa using ih' (p := p ++ [a]) hz (by simpa)

theorem endGap_prepend (k : ℕ) : EndGap (List.replicate k true ++ w) ↔ EndGap w := by
  induction k <;> simp [List.replicate_succ, *]

/-- Regularize leading Y's without introducing denominators; retain
any end-gap constraint. -/
theorem regularize (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ v : List Bool, v.head? ≠ some true →
      v.length = w.length → v.count false = w.count false →
      (EndGap w → EndGap v) → A v ∈ S) :
    A w ∈ S := by
  let r := fun k => List.replicate k true
  let P (v : List Bool) :=
    v.length = w.length ∧ v.count false = w.count false ∧ (EndGap w → EndGap v)
  suffices ∀ (k : ℕ) (v : List Bool), v.head? ≠ some true → P (r k ++ v) → A (r k ++ v) ∈ S by
    obtain ⟨k,v,e,hv⟩ := run true w
    rw [e]; exact this k v hv (by rw [← e]; exact ⟨rfl,rfl,id⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hp
    by_cases hk : k = 0
    · subst k; exact hs v hv hp.1 hp.2.1 hp.2.2
    cases v with
    | nil => simp [r, ha.replicate true hk]
    | cons a v =>
      have aux (i : ℕ) (hi : i ≤ k) :
          shuffleSum (fun t => A (r i ++ t)) (r (k-i)) (a :: v) ∈ S := by
        induction i with
        | zero =>
          simp [r,ha.shuffle,ha.replicate true hk]
        | succ i hi' =>
          have hh := hi' (by omega)
          have hside : shuffleSum (fun t => A (r i ++ a :: t)) (r (k-i)) v ∈ S := by
            apply shuffleSum_mem
            intro t ht
            refine ih i hi (a :: t) hv ?_
            have hl := length_of_mem_shuffles ht
            have hc := (perm_of_mem_shuffles ht).count_eq false
            simp [P,r,List.count_cons,List.count_replicate,endGap_prepend] at hl hc hp ⊢
            exact ⟨by omega, by omega, fun h => endGap_shuffle (p := [a]) ht (hp.2.2 h)⟩
          have er : r (k-i) = true :: r (k-(i+1)) := by
            rw [show k-i=k-(i+1)+1 by omega]; rfl
          rw [er,shuffleSum_cons_cons] at hh
          rw [er] at hside
          rw [show r (i+1) = r i ++ [true] from List.replicate_succ']
          simp only [List.append_assoc,List.singleton_append]
          exact (S.add_mem_iff_left hside).mp hh
      simpa [r] using aux k le_rfl

theorem mem_of_codes (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ s : List ℕ, (∀ k ∈ s, 0 < k) →
      s.sum = w.length → s.length = w.count false →
      (EndGap w → ∀ k ∈ s, 2 ≤ k) → A (code s) ∈ S) :
    A w ∈ S := by
  refine regularize ha S w fun v hv hl hc hg => ?_
  obtain ⟨s,pos,e⟩ := exists_code (dual_end hv)
  rw [ha.duality,sign_mem,← e]
  apply hs s pos
  · rw [← code_length pos,e,dual_length,hl]
  · rw [← code_count_true,e,dual_depth,hc]
  · intro hw; rw [← spaced_code,e]; exact (hg hw).dual_spaced

/-! ## Hoffman words -/

def symbol (w : List Bool) := code (digits w)

@[simp] theorem symbol_nil : symbol [] = [] := rfl

@[simp] theorem symbol_length (w : List Bool) : (symbol w).length = weight w :=
  code_length (admissible_digits w).1

theorem symbol_append (w v : List Bool) : symbol (w ++ v) = symbol v ++ symbol w := by
  simp [symbol,code_append]

theorem symbol_spaced (w : List Bool) : Spaced (symbol w) := by
  rw [symbol,spaced_code]
  intro k hk
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
  exact digit_ge b

theorem symbol_end (w : List Bool) : (symbol w).getLast? ≠ some false := code_end _

theorem IsKZ.symbol_value (ha : IsKZ A) (w : List Bool) :
    A (symbol w) = (-1)^w.length * hoffman w := by
  simpa [symbol,hoffman] using ha.mzv (admissible_digits w)

open Confluence

private theorem excess_test {s : List ℕ} (hs : ∀ k ∈ s, 2 ≤ k) :
    2 * s.length + odds s ≤ s.sum ∧
    (s.sum = 2 * s.length + odds s → ∃ w, digits w = s) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => ⟨[],rfl⟩⟩
  | cons k s ih =>
    simp at hs
    obtain ⟨hb,he⟩ := ih hs.2
    rw [List.length_cons,List.sum_cons,odds_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨w,rfl⟩ := he (by omega)
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl
    · exact ⟨true :: w,rfl⟩
    · exact ⟨false :: w,rfl⟩

private theorem good_gap {w : W} {i n k : ℕ} (h : Good i n k w) :
    EndGap (w.map merge) := by
  rw [EndGap,Gap.append_iff,Gap.map_iff merge_false]
  exact ⟨h.gap,Gap.singleton,fun e => (endOK_merge.mpr h.legal.ok e).elim⟩

/-- Hoffman spanning modulo twice the lattice. -/
theorem span_mod_two (ha : IsKZ A) (n : ℕ) (S : Submodule ℤ ℂ)
    (he : evenSpace A n ≤ S)
    (hsym : ∀ w, weight w = n → A (symbol w) ∈ S) :
    coeffSpace ℤ A n ≤ S := by
  suffices ∀ s : List ℕ, (∀ k ∈ s, 0 < k) → s.sum = n → A (code s) ∈ S by
    rw [coeffSpace,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    exact mem_of_codes ha S w fun s hs hn _ _ => this s hs (hn.trans hw)
  intro s
  induction s using (measure odds).wf.induction with
  | h s ih =>
    rintro hs rfl
    refine code_reduction ha hs S he fun w hw =>
      mem_of_codes ha S _ fun t ht htn htl hg => ?_
    rw [List.length_map,hw.len] at htn
    rw [count_target w merge_false] at htl
    by_cases lt : odds t < odds s
    · exact ih t lt ht htn
    have hx := hw.excess
    obtain ⟨hb,heq⟩ := excess_test (hg (good_gap hw))
    obtain ⟨v,rfl⟩ := heq (by omega)
    exact hsym v htn

variable (E : Type*) [Field E] [Algebra E ℂ]

theorem IsKZ.hoffman_mem (ha : IsKZ A) (w : List Bool) :
    hoffman w ∈ coeffSpace E A (weight w) := by
  rw [← sign_mem w.length, ← ha.symbol_value]
  exact coeff_mem (symbol_length _)

open scoped Pointwise in
theorem IsKZ.spanning (ha : IsKZ A) (n : ℕ) :
    coeffSpace E A n = hoffSpan E n := by
  apply le_antisymm
  · have fg : (coeffSpace ℤ A n).FG := Submodule.fg_span ((length_eq_finite Bool n).image _)
    let S := (hoffSpan E n).restrictScalars ℤ
    have h : coeffSpace ℤ A n ≤ S ⊔ evenSpace A n := by
      refine span_mod_two ha n _ le_sup_right (fun w hw => ?_)
      apply Submodule.mem_sup_left
      change A (symbol w) ∈ hoffSpan E n
      rw [ha.symbol_value,sign_mem,←hw]
      exact mem_hoffSpan _
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h
    have hr0 : (r:E) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      intro e
      apply_fun algebraMap E ℂ at e
      simp at e
      omega
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    apply ((hoffSpan E n).smul_mem_iff hr0).mp
    rw [Int.cast_smul_eq_zsmul]
    exact hr' ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_,coeff_mem hw,rfl⟩)
  · rw [hoffSpan,Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact ha.hoffman_mem E w

theorem IsKZ.space (ha : IsKZ A) (n : ℕ) :
    mzvSpace E n = hoffSpan E n := by
  apply le_antisymm
  · rw [mzvSpace, ← ha.spanning E, Submodule.span_le]
    rintro _ ⟨s,hs,rfl,rfl⟩
    exact (sign_mem s.length).mp (by
      rw [← ha.mzv hs]
      exact coeff_mem (code_length hs.1))
  · rw [hoffSpan, Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact mzv_mem_space _ (admissible_digits w)

/-! ## The generators -/

/-- Length grading on the symbol side is weight on the digit side. -/
def degLy (l : Ly) : ℕ := weight l.1

theorem degLy_ge (l : Ly) : 2 ≤ degLy l := weight_ge_two l.2.1

def Several (l : Ly) : Prop := 2 ≤ l.1.count false

open scoped Classical in
/-- The modified family of symbols, using ordinary zeta for the Lyndon
words with fewer than two 3's. -/
def modified (l : Ly) : List Bool :=
  if Several l then symbol l.1 else code [degLy l]

theorem modified_single {l : Ly} (h : ¬Several l) : modified l = code [degLy l] := ite_eq_right h

theorem modified_several {l : Ly} (h : Several l) : modified l = symbol l.1 := ite_eq_left h

theorem modified_length (l : Ly) : (modified l).length = degLy l := by
  have := degLy_ge l
  unfold modified
  split
  · exact symbol_length _
  · simp [code_singleton]; omega

@[simp] theorem degLy_two : degLy twoLetter = 2 := rfl

@[simp] theorem not_several_two : ¬Several twoLetter := by simp [Several,twoLetter]

theorem modified_two : modified twoLetter = [false,true] := by
  rw [modified_single not_several_two]; rfl

@[simp] theorem degLy_oneThree (k : ℕ) : degLy (oneThree k) = 2*k+3 := singleThree_weight k

@[simp] theorem not_several_oneThree (k : ℕ) : ¬Several (oneThree k) := by
  simp [Several,oneThree]

theorem IsKZ.zeta_single (ha : IsKZ A) {k : ℕ} (hk : 2 ≤ k) :
    A (code [k]) = -riemannZeta k := by
  rw [ha.mzv (admissible_singleton.mpr hk), mzv_singleton hk]; simp

theorem IsKZ.digit_two (ha : IsKZ A) :
    A [false,true] = -((Real.pi : ℂ)^2 / 6) := by
  change A (code [2]) = _
  rw [ha.zeta_single le_rfl,Nat.cast_ofNat,riemannZeta_two]

theorem IsKZ.generator_eq (ha : IsKZ A) (i : Option (ℕ ⊕ Multi)) :
    ∃ c : ℤ, c ≠ 0 ∧ generators i = c • A (modified (generatorLy i)) := by
  match i with
  | none =>
    refine ⟨-6,by decide,?_⟩
    rw [generators,generatorLy,modified_two,ha.digit_two,zsmul_eq_mul]
    push_cast; ring
  | some (.inl k) =>
    refine ⟨-1,by decide,?_⟩
    rw [generators,genS,generatorLy,modified_single (not_several_oneThree k),
      ha.zeta_single (degLy_ge _),degLy_oneThree]
    push_cast
    simp
  | some (.inr w) =>
    have hs : Several w.ly := w.2.2
    refine ⟨(-1)^w.1.length, by simp, ?_⟩
    rw [generators,genS,generatorLy,modified_several hs,ha.symbol_value,
      zsmul_eq_mul,Multi.ly]
    push_cast
    rw [← mul_assoc,← mul_pow]; simp

theorem IsKZ.hoffSpans (ha : IsKZ A) : HoffSpans E where
  one := by rw [← ha.spanning E]; exact ha.one_mem
  mul := by
    intros
    rw [← ha.spanning E] at *
    exact ha.mul_mem ‹_› ‹_›
  space := ha.space E
  gen i := by
    obtain ⟨_,_,he⟩ := ha.generator_eq i
    rw [he, ← ha.spanning E]
    exact Submodule.smul_of_tower_mem _ _
      (coeff_mem ((modified_length _).trans (weight_generatorLy _)))

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end
