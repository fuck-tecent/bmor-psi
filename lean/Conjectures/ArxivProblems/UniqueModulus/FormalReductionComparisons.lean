import Conjectures.ArxivProblems.UniqueModulus.FormalReductionGaps
import Conjectures.ArxivProblems.UniqueModulus.FormalReductionDeletion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalReduction.Comparisons
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j : ZMod N}

structure Moves (A E : Finset (ZMod N)) (g : ZMod N)
    (f : Cube E → Cube E) (r : Cube E → Step) : Prop extends Core A E g where
  positive : ∀ S, 0 < (r S).1
  change : ∀ S, gain f S = (r S).2
  step : ∀ S, (f S).val.val.sum - S.val.val.sum = value (r S) • g

variable {f : Cube E → Cube E} {r : Cube E → Step} {R S T : Cube E}

theorem cube_inside (S : Cube E) : ∀ x ∈ S.val.val, x ∈ E :=
  fun _ hx => Deletion.subset S hx

def Feasible (a : Step) : Prop :=
  12 ≤ a.1 ∧ 7*a.2 < a.1 ∧ ¬ Test a 0 ∧ ¬ Test 0 a

instance (a : Step) : Decidable (Feasible a) := by unfold Feasible; infer_instance

theorem Moves.feasible (m : Moves A E g f r) (S : Cube E) : Feasible (r S) := by
  have pos := m.positive S
  have fwd : ¬ Test (r S) 0 := by
    intro test
    have e := m.compare (cube_inside (f S)) (cube_inside S) (f S).val.nodup
      (by simpa [gain] using m.change S) (by simpa [value] using m.step S) test
    rw [e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  have rev : ¬ Test 0 (r S) := by
    intro test
    have e := m.compare (cube_inside S) (cube_inside (f S)) S.val.nodup
      (by have := m.change S; simp only [gain] at this; simp; omega)
      (by rw [show value 0 = 0 by rfl,zero_sub,neg_smul,←m.step S,neg_sub]) test
    rw [← e.1] at pos
    exact (lt_irrefl (0 : ℤ)) pos
  exact ⟨(slope pos fwd rev).1,(slope pos fwd rev).2,fwd,rev⟩

theorem Sends_source (h : Sends f R S i) :
    S.val.val = R.val.val + {i} := by rw [h.eq,add_comm,Multiset.singleton_add]

theorem Moves.compare_moves (m : Moves A E g f r)
    {I J : Multiset (ZMod N)}
    (hi : ∀ x ∈ I, x ∈ E) (hj : ∀ x ∈ J, x ∈ E)
    (source : S.val.val + I = T.val.val + J)
    (sq : ((f S).val.val + I).Nodup) (test : Test (r S) (r T)) :
    (f T).val.val + J = (f S).val.val + I := by
  have inside {W : Cube E} {K : Multiset (ZMod N)} (h : ∀ x ∈ K, x ∈ E) :
      ∀ x ∈ W.val.val + K, x ∈ E := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a | a
    · exact cube_inside W x a
    · exact h x a
  refine (m.compare (inside hi) (inside hj) sq ?_ ?_ test).2
  · have card := congrArg Multiset.card source
    have cs := m.change S
    have ct := m.change T
    simp only [gain,Multiset.card_add,Finset.card_val] at card cs ct ⊢
    omega
  · have total := congrArg Multiset.sum source
    rw [Multiset.sum_add,Multiset.sum_add] at total
    rw [Multiset.sum_add,Multiset.sum_add,sub_smul]
    linear_combination m.step S - m.step T + total

theorem Moves.receiver (m : Moves A E g f r) (h : Sends f R S i) :
    ¬ Test (r S) (r R) := by
  intro test
  have eq := m.compare_moves (I := 0) (J := {i}) (S := S) (T := R)
    (by simp) (by simpa using h.mem) (by rw [add_zero,Sends_source h])
    (by rw [add_zero]; exact (f S).val.nodup) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [← eq]; simp
  exact h.absent (by simpa using mem)

theorem Moves.receiver_adds (m : Moves A E g f r) (h : Sends f R S i)
    (test : Test (r R) (r S)) : i ∈ (f R).val := by
  by_contra absent
  have eq := m.compare_moves (I := {i}) (J := 0) (S := R) (T := S)
    (by simpa using h.mem) (by simp) (by rw [add_zero,Sends_source h])
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f R).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + (0 : Multiset (ZMod N)) := by rw [eq]; simp
  exact h.absent (by simpa using mem)

theorem Moves.sibling (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Test (r S) (r T)) : j ∈ (f S).val := by
  by_contra absent
  have eq := m.compare_moves (I := {j}) (J := {i}) (S := S) (T := T)
    (by simpa using h'.mem) (by simpa using h.mem)
    (by rw [Sends_source h,Sends_source h']; abel)
    (by rw [add_comm,Multiset.singleton_add]; exact Multiset.nodup_cons.mpr ⟨absent,(f S).val.nodup⟩) test
  have mem : i ∈ (f S).val.val + ({j} : Multiset (ZMod N)) := by rw [← eq]; simp
  simp [h.absent,h.ne h' ne] at mem

def Joint (a b t : Step) : Prop :=
  Test a b ∧ Test b a ∧ t ≠ a+b ∧ Test t (a+b)

instance (a b t : Step) : Decidable (Joint a b t) := by unfold Joint; infer_instance

private theorem count_val (U : Finset (ZMod N)) (x : ZMod N) :
    U.val.count x = if x ∈ U then 1 else 0 := by
  split
  · exact Multiset.count_eq_one_of_mem U.nodup (by assumption)
  · exact Multiset.count_eq_zero_of_notMem (by assumption)

theorem sibling_payment (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (ij : j ∈ (f S).val) (ji : i ∈ (f T).val)
    (miss : ¬ ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val) :
    S.val.val + T.val.val + (f R).val.val ≤
      E.val + (f S).val.val + (f T).val.val + R.val.val := by
  apply Multiset.le_iff_count.mpr
  intro x
  simp only [Multiset.count_add,count_val]
  by_cases xe : x ∈ E
  · by_cases xr : x ∈ R.val
    · have xs : x ∈ S.val := h.source.symm ▸ mem_insert_of_mem xr
      have xt : x ∈ T.val := h'.source.symm ▸ mem_insert_of_mem xr
      have covered : x ∈ (f R).val → x ∈ (f S).val ∨ x ∈ (f T).val := by
        intro hx
        by_contra! rem
        exact miss ⟨x,xr,hx,rem⟩
      simp only [ite_eq_left xe,ite_eq_left xr,ite_eq_left xs,ite_eq_left xt]
      split_ifs <;> first | omega | grind
    · by_cases xi : x = i
      · subst x
        simp only [ite_eq_left xe,ite_eq_right xr,ite_eq_left h.idx,ite_eq_right (h'.other h ne.symm),ite_eq_left ji]
        split_ifs <;> omega
      by_cases xj : x = j
      · subst x
        simp only [ite_eq_left xe,ite_eq_right xr,ite_eq_left h'.idx,ite_eq_right (h.other h' ne),ite_eq_left ij]
        split_ifs <;> omega
      simp only [h.source,h'.source,mem_insert,xi,xj,xr,or_self,ite_false,ite_eq_left xe]
      split_ifs <;> omega
  · have no (Z : Cube E) : x ∉ Z.val := fun hx => xe (Deletion.subset Z hx)
    simp [no,xe]

theorem Moves.joint (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (test : Joint (r S) (r T) (r R)) :
    ∃ x ∈ R.val, x ∈ (f R).val ∧ x ∉ (f S).val ∧ x ∉ (f T).val := by
  by_contra miss
  obtain ⟨a,b,c,t⟩ := test
  have le := sibling_payment h h' ne (m.sibling h h' ne a) (m.sibling h' h ne.symm b) miss
  let L := S.val.val + T.val.val + (f R).val.val
  let H := E.val + (f S).val.val + (f T).val.val + R.val.val
  let V := H-L
  have eq : V + L = H := Multiset.sub_add_cancel le
  have old : ∀ x ∈ E.val, x ∈ E := fun _ hx => hx
  have new : ∀ x ∈ V, x ∈ E := by
    intro x hx
    have mem : x ∈ H := Multiset.mem_of_le (Multiset.sub_le_self ..) hx
    simp only [H,Multiset.mem_add] at mem
    rcases mem with ((hx|hx)|hx)|hx
    · exact hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
    · exact cube_inside _ _ hx
  apply c
  refine (m.compare old new E.nodup ?_ ?_ t).1
  · have length := congrArg Multiset.card eq
    have cs := m.change S
    have ct := m.change T
    have cr := m.change R
    simp only [H,L,Multiset.card_add,Finset.card_val,gain,Prod.snd_add] at length cs ct cr ⊢
    omega
  · have total := congrArg Multiset.sum eq
    simp only [H,L,Multiset.sum_add] at total
    have add : value (r S + r T) = value (r S) + value (r T) := by
      simp only [value,Prod.fst_add,Prod.snd_add]
      ring
    rw [add,sub_smul,add_smul]
    linear_combination m.step R - m.step S - m.step T - total
end Research.Modulus.Path
end

section
-- FormalReduction.Pricing
namespace Research.Modulus.Path

def low : Step := (13,-1)
def red : Step := (12,0)
def high : Step := (15,1)

def primary : List Step := [(12,-1),red,low,(14,0),(15,0),high]

def weight (a : Step) : ℕ :=
  if a = red then 5 else if a = high then 4 else
  if a = (12,-1) ∨ a = (14,0) then 2 else if a = low ∨ a = (15,0) then 1 else 0

def Secondary (a : Step) : Prop := a = (26,2) ∨ a = (29,3)

instance (a : Step) : Decidable (Secondary a) := by unfold Secondary; infer_instance

def cost (a : Step) := a.1 - 16 - 2*a.2

def allowance (a : Step) : ℤ := cost a + weight a - if 16 ≤ cost a then 5 else 0

def boost (a : Step) (k : ℕ) : ℕ :=
  if Secondary a ∧ a.2 < k then 1 else 0

def budget (a : Step) (k : ℕ) : ℚ := (allowance a : ℚ) + boost a k

def largeCap (a : Step) : ℕ := if a = low then 1 else if a = high then 8 else 7

def hit (a b : Step) : ℤ := if Test a b then 1 else 0

def denTwo (first : Bool) (t a b : Step) : ℕ :=
  max (if Joint a b t ∨ (first = true ∧ a = red ∧ b = red) then 2 else 1)
      (hit a b - a.2).toNat

def special (first : Bool) (t a b c : Step) : ℕ :=
  if first = true ∧ a = red ∧ b = red ∧ c = red ∧ Joint a b t then 3 else
  if first = true ∧ a = high ∧ b = high ∧ c = high then 2 else 1

def denThree (first : Bool) (t a b c : Step) : ℕ :=
  max (special first t a b c)
    (max (if Joint a b t ∨ Joint a c t then 2 else 1)
      (hit a b + hit a c - a.2).toNat)

def fee (a : Step) (p : ℕ) : ℚ := (weight a : ℚ) / p

def billTwo (t a b : Step) : ℚ :=
  fee a (denTwo true t a b) + fee b (denTwo false t b a)

def billThree (t a b c : Step) : ℚ :=
  fee a (denThree true t a b c) + fee b (denThree false t b a c) +
    fee c (denThree false t c a b)

def Fits (t : Step) : Prop :=
  0 ≤ allowance t ∧
  ∀ a ∈ primary, ¬ Test a t →
    (weight a : ℚ) ≤ budget t 1 ∧ (largeCap a : ℚ) ≤ budget t 4 ∧
      ∀ b ∈ primary, ¬ Test b t →
        billTwo t a b ≤ budget t 2 ∧
        ∀ c ∈ primary, ¬ Test c t → billThree t a b c ≤ budget t 3

instance (t : Step) : Decidable (Fits t) := by unfold Fits; infer_instance

def PrimaryFacts (a : Step) : Prop :=
  weight a ≤ 5 ∧ largeCap a ≤ 8 ∧
  (a = high ∨ a.2 ≤ 0) ∧
  (a = low ∨ ∀ b ∈ primary, Test a b) ∧
  (a.2 < 0 ∨ a = high ∨ a = red ∨ a = (14,0) ∨ a = (15,0))

instance (a : Step) : Decidable (PrimaryFacts a) := by unfold PrimaryFacts; infer_instance

theorem primary_facts : ∀ a ∈ primary, PrimaryFacts a := by decide +kernel

theorem secondary_pair {a b : Step} (ha : Secondary a) (hb : Secondary b) : Test a b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem secondary_forces {t : Step} (ht : Secondary t) :
    ∀ a ∈ primary, ¬ Test a t → Test t a := by
  rcases ht with rfl | rfl <;> decide +kernel

theorem weight_off {a : Step} (h : a ∉ primary) : weight a = 0 := by
  simp [primary] at h
  simp [weight,h]

theorem fee_le_weight {a : Step} {p : ℕ} (h : 0 < p) : fee a p ≤ (weight a : ℚ) := by
  have hp : (1 : ℚ) ≤ p := by exact_mod_cast h
  exact div_le_self (by positivity) hp

theorem denTwo_pos (first : Bool) (t a b : Step) : 0 < denTwo first t a b := by
  unfold denTwo
  split <;> omega

theorem denThree_pos (first : Bool) (t a b c : Step) : 0 < denThree first t a b c := by
  unfold denThree
  split <;> omega

theorem budget_mono (a : Step) {k l : ℕ} (h : k ≤ l) : budget a k ≤ budget a l := by
  apply add_le_add_right
  norm_cast
  by_cases hs : Secondary a
  · simp only [boost,hs,true_and]
    split_ifs <;> omega
  · simp [boost,hs]

theorem high_cost_fits {t : Step} (bound : 20 ≤ cost t) : Fits t := by
  have big : 15 ≤ allowance t := by unfold allowance; split <;> omega
  have le (k : ℕ) : (15 : ℚ) ≤ budget t k := by
    have big' : (15 : ℚ) ≤ allowance t := by exact_mod_cast big
    unfold budget
    linarith [show (0 : ℚ) ≤ boost t k by positivity]
  have fee_le (a : Step) (h : a ∈ primary) (p : ℕ) (pos : 0 < p) : fee a p ≤ 5 :=
    (fee_le_weight pos).trans (by exact_mod_cast (primary_facts a h).1)
  refine ⟨by omega,?_⟩
  intro a ha _
  refine ⟨le_trans ?_ (le 1),le_trans ?_ (le 4),?_⟩
  · have := (primary_facts a ha).1
    exact_mod_cast (show weight a ≤ 15 by omega)
  · have := (primary_facts a ha).2.1
    exact_mod_cast (show largeCap a ≤ 15 by omega)
  intro b hb _
  constructor
  · unfold billTwo
    linarith [fee_le a ha _ (denTwo_pos true t a b),fee_le b hb _ (denTwo_pos false t b a),le 2]
  intro c hc _
  unfold billThree
  linarith [fee_le a ha _ (denThree_pos true t a b c),
    fee_le b hb _ (denThree_pos false t b a c),fee_le c hc _ (denThree_pos false t c a b),le 3]

theorem compact_range {t : Step} (hc : cost t < 20) (hf : Feasible t) :
    12 ≤ t.1 ∧ t.1 < 51 ∧ -12 ≤ t.2 ∧ t.2 < 8 := by
  obtain ⟨hm,hd,_⟩ := hf
  unfold cost at hc
  omega

end Research.Modulus.Path
end

section
-- FormalReduction.ShortBounds
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g i j k : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

theorem Moves.delta_eq (m : Moves A E g f r) (same : r S = r T) :
    (f S).val.val.sum - S.val.val.sum = (f T).val.val.sum - T.val.val.sum := by
  rw [m.step,m.step,same]

theorem Moves.pair_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) :
    hit (r S) (r T) ≤ (p f S : ℤ) + (r S).2 := by
  rw [← m.change,← added_card]
  unfold hit
  split
  · have := card_pos.mpr ⟨j,h.added_other h' ne (m.sibling h h' ne (by assumption))⟩
    omega
  · omega

theorem Moves.triple_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) :
    hit (r S) (r T) + hit (r S) (r U) ≤ (p f S : ℤ) + (r S).2 := by
  by_cases a : Test (r S) (r T)
  · by_cases b : Test (r S) (r U)
    · have sub : ({j,k} : Finset (ZMod N)) ⊆ added f S :=
        insert_subset (h.added_other h' st (m.sibling h h' st a))
          (singleton_subset_iff.mpr (h.added_other h'' su (m.sibling h h'' su b)))
      have le := card_le_card sub
      rw [card_pair (h'.ne h'' tu)] at le
      rw [← m.change,← added_card]
      simp only [hit,ite_eq_left a,ite_eq_left b]
      omega
    · simpa only [hit,ite_eq_right b,add_zero] using m.pair_cost h h' st
  · simpa only [hit,ite_eq_right a,zero_add] using m.pair_cost h h'' su

theorem Moves.joint_cost (m : Moves A E g f r) (h : Sends f R S i)
    (h' : Sends f R T j) (ne : S ≠ T) (joint : Joint (r S) (r T) (r R)) :
    2 ≤ p f S := by
  obtain ⟨z,hz,_,no,_⟩ := m.joint h h' ne joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have old : z ∈ S.val := h.source.symm ▸ mem_insert_of_mem hz
  have sub : ({i,z} : Finset (ZMod N)) ⊆ removed f S :=
    insert_subset h.deleted (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨old,no⟩))
  exact (card_pair iz).symm.le.trans (card_le_card sub)

theorem Moves.red_pair (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (hs : r S = red) (ht : r T = red) (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have eq := hs.trans ht.symm
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' ne (by rw [eq]; exact test_self _)
  have tj := m.sibling h' h ne.symm (by rw [eq]; exact test_self _)
  exact no_common_swap inj m.exterior h h' ne (m.delta_eq eq) si tj ∅ ∅
    (by simp) (by simp) (by simp) (by simp) (empty_subset _) (empty_subset _)
    (empty_subset _) (empty_subset _) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega)

theorem Moves.red_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = red) (ht : r T = red) (hu : r U = red)
    (joint : Joint (r S) (r T) (r R)) (larger : p f T ≤ p f S) : 3 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show red.2 = 0 from rfl] at qs
  rw [m.change,ht,show red.2 = 0 from rfl] at qt
  have si := m.sibling h h' st joint.1
  have tj := m.sibling h' h st.symm joint.2.1
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  obtain ⟨z,hz,_,zs,zt⟩ := m.joint h h' st joint
  have iz : i ≠ z := fun e => h.outside (e.symm ▸ hz)
  have jz : j ≠ z := fun e => h'.outside (e.symm ▸ hz)
  have delS : z ∈ removed f S := mem_sdiff.mpr ⟨h.source.symm ▸ mem_insert_of_mem hz,zs⟩
  have delT : z ∈ removed f T := mem_sdiff.mpr ⟨h'.source.symm ▸ mem_insert_of_mem hz,zt⟩
  exact no_common_swap inj m.exterior h h' st (m.delta_eq (hs.trans ht.symm)) si tj {z} {k}
    (by simp [iz]) (by simp [jz]) (by simp [h.ne h'' su]) (by simp [h'.ne h'' tu])
    (singleton_subset_iff.mpr delS) (singleton_subset_iff.mpr delT)
    (singleton_subset_iff.mpr (h.added_other h'' su sk))
    (singleton_subset_iff.mpr (h'.added_other h'' tu tk))
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)

theorem Moves.high_triple (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (hs : r S = high) (ht : r T = high) (hu : r U = high)
    (larger : p f T ≤ p f S) : 2 ≤ p f S := by
  by_contra! small
  have qs := added_card f S
  have qt := added_card f T
  rw [m.change,hs,show high.2 = 1 from rfl] at qs
  rw [m.change,ht,show high.2 = 1 from rfl] at qt
  have si := m.sibling h h' st (by rw [hs,ht]; exact test_self _)
  have tj := m.sibling h' h st.symm (by rw [ht,hs]; exact test_self _)
  have sk := m.sibling h h'' su (by rw [hs,hu]; exact test_self _)
  have tk := m.sibling h' h'' tu (by rw [ht,hu]; exact test_self _)
  exact no_common_third inj m.exterior h h' h'' st su tu (m.delta_eq (hs.trans ht.symm))
    si tj sk tk (by omega) (by omega) (by omega) (by omega)

theorem Moves.denTwo_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (ne : S ≠ T)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denTwo first (r R) (r S) (r T) ≤ p f S := by
  apply max_le
  · split
    · rename_i e
      rcases e with joint | ⟨hf,hs,ht⟩
      · exact m.joint_cost h h' ne joint
      · exact m.red_pair inj h h' ne hs ht (larger hf)
    · exact h.pos
  · have := m.pair_cost h h' ne
    omega

theorem Moves.denThree_bound (m : Moves A E g f r) (inj : DoubleInj A)
    (h : Sends f R S i) (h' : Sends f R T j) (h'' : Sends f R U k)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (first : Bool) (larger : first = true → p f T ≤ p f S) :
    denThree first (r R) (r S) (r T) (r U) ≤ p f S := by
  apply max_le
  · unfold special
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu,joint⟩ := e
      exact m.red_triple inj h h' h'' st su tu hs ht hu joint (larger hf)
    split
    · rename_i e
      obtain ⟨hf,hs,ht,hu⟩ := e
      exact m.high_triple inj h h' h'' st su tu hs ht hu (larger hf)
    · exact h.pos
  · apply max_le
    · split
      · rename_i e
        rcases e with e | e
        · exact m.joint_cost h h' st e
        · exact m.joint_cost h h'' su e
      · exact h.pos
    · have := m.triple_cost h h' h'' st su tu
      omega

theorem fee_anti {a : Step} {p q : ℕ} (h : 0 < p) (e : p ≤ q) :
    fee a q ≤ fee a p := by
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h) (by exact_mod_cast e)

end Research.Modulus.Path
end

section
-- FormalReduction.PriceCheck
namespace Research.Modulus.Path

def safety (t : Step) : Prop :=
  Feasible t → cost t < 20 →
    Fits t ∧ (cost t < 16 → Test (26,2) t ∧ Test (29,3) t)

instance (t : Step) : Decidable (safety t) := by unfold safety; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rectangle : ∀ i : Fin 39, ∀ j : Fin 20,
    safety ((i.val : ℤ)+12,(j.val : ℤ)-12) := by decide +kernel

theorem finite_prices {t : Step} (ok : Feasible t) :
    Fits t ∧ (cost t < 16 → ∀ a, Secondary a → Test a t) := by
  by_cases b : cost t < 20
  · have limits := compact_range b ok
    let i : Fin 39 := ⟨(t.1-12).toNat,by omega⟩
    let j : Fin 20 := ⟨(t.2+12).toNat,by omega⟩
    have e : ((i.val : ℤ)+12,(j.val : ℤ)-12) = t := by
      apply Prod.ext <;> dsimp only [i,j] <;> omega
    have tested := rectangle i j
    rw [e] at tested
    obtain ⟨fits,small⟩ := tested ok b
    refine ⟨fits,?_⟩
    intro low a ha
    rcases ha with rfl | rfl
    · exact (small low).1
    · exact (small low).2
  exact ⟨high_cost_fits (by omega),fun h => False.elim (by omega)⟩

end Research.Modulus.Path
end

section
-- FormalReduction.LocalFees
namespace Research.Modulus
open Finset

theorem reciprocal_cap {I : Type*} (D : Finset I) (w p : I → ℕ) {n C : ℕ}
    (size : D.card ≤ n) (pos : ∀ i ∈ D, 0 < p i)
    (bound : ∀ i ∈ D, n * w i ≤ C * p i) :
    (∑ i ∈ D, (w i : ℚ) / p i) ≤ (C : ℚ) := by
  by_cases zero : n = 0
  · have eq : D = ∅ := card_eq_zero.mp (by omega)
    simp [eq]
  have hn : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  have item (i : I) (hi : i ∈ D) : (w i : ℚ) / p i ≤ C / (n : ℚ) := by
    have hp : (0 : ℚ) < p i := by exact_mod_cast pos i hi
    apply (div_le_div_iff₀ hp hn).mpr
    rw [mul_comm (w i : ℚ)]
    exact_mod_cast bound i hi
  refine (sum_le_card_nsmul D _ _ item).trans ?_
  rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hn,mul_comm (C : ℚ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

namespace Path
open Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S T U : Cube E}

def Eligible (f : Cube E → Cube E) (r : Cube E → Step) (R S : Cube E) : Prop :=
  r S ∈ primary ∧ R ∈ receivers f S

theorem Moves.fits (m : Moves A E g f r) (R : Cube E) : Fits (r R) :=
  (finite_prices (m.feasible R)).1

theorem Moves.allowed (m : Moves A E g f r) (h : Eligible f r R S) : ¬ Test (r S) (r R) := by
  obtain ⟨_,send⟩ := sends_iff.mp h.2
  exact m.receiver send

theorem Moves.one_fee (m : Moves A E g f r) (hs : Eligible f r R S) :
    fee (r S) (p f S) ≤ budget (r R) 1 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  exact (fee_le_weight h.pos).trans (((m.fits R).2 _ hs.1 (m.allowed hs)).1)

theorem Moves.two_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T)
    (ne : S ≠ T) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) ≤ budget (r R) 2 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  have bill := (((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)).1
  apply le_trans _ bill
  apply add_le_add
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h h' ne true (fun _ => larger))
  · exact fee_anti (denTwo_pos ..) (m.denTwo_bound inj h' h ne.symm false (by simp))

theorem Moves.three_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (hs : Eligible f r R S) (ht : Eligible f r R T) (hu : Eligible f r R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U) (larger : p f T ≤ p f S) :
    fee (r S) (p f S) + fee (r T) (p f T) + fee (r U) (p f U) ≤ budget (r R) 3 := by
  obtain ⟨_,h⟩ := sends_iff.mp hs.2
  obtain ⟨_,h'⟩ := sends_iff.mp ht.2
  obtain ⟨_,h''⟩ := sends_iff.mp hu.2
  have pair := ((m.fits R).2 _ hs.1 (m.allowed hs)).2.2 _ ht.1 (m.allowed ht)
  apply le_trans _ (pair.2 _ hu.1 (m.allowed hu))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h h' h'' st su tu true (fun _ => larger))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h' h h'' st.symm tu su false (by simp))
  · exact fee_anti (denThree_pos ..)
      (m.denThree_bound inj h'' h h' su.symm tu.symm st false (by simp))

theorem Moves.short_fees (m : Moves A E g f r) (inj : DoubleInj A)
    {D : Finset (Cube E)} (family : ∀ S ∈ D, Eligible f r R S) (small : D.card < 4) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  by_cases zero : D.card = 0
  · rw [zero,card_eq_zero.mp zero,sum_empty]
    have nn : (0 : ℚ) ≤ allowance (r R) := by exact_mod_cast (m.fits R).1
    unfold budget
    exact add_nonneg nn (by positivity)
  obtain ⟨S,hs,top⟩ := exists_max_image D (p f) (card_pos.mp (by omega))
  have rest := card_erase_add_one hs
  rw [← sum_erase_add _ _ hs,add_comm]
  interval_cases h : D.card
  · contradiction
  · have eq : D.erase S = ∅ := card_eq_zero.mp (by omega)
    rw [eq,sum_empty,add_zero]
    exact m.one_fee (family _ hs)
  · obtain ⟨T,eq⟩ := card_eq_one.mp (show (D.erase S).card = 1 by omega)
    have mem : T ∈ D.erase S := by rw [eq]; simp
    obtain ⟨ne,ht⟩ := mem_erase.mp mem
    rw [eq,sum_singleton]
    exact m.two_fees inj (family _ hs) (family _ ht) ne.symm (top _ ht)
  · obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (D.erase S).card = 2 by omega)
    have mt : T ∈ D.erase S := by rw [eq]; simp
    have mu : U ∈ D.erase S := by rw [eq]; simp
    obtain ⟨st,ht⟩ := mem_erase.mp mt
    obtain ⟨su,hu⟩ := mem_erase.mp mu
    rw [eq,sum_pair tu,← add_assoc]
    exact m.three_fees inj (family _ hs) (family _ ht) (family _ hu)
      st.symm su.symm tu (top _ ht)

end Path
end Research.Modulus
end

section
-- FormalReduction.CycleFees
namespace Research.Modulus.Orbit
open Finset Deletion

variable {N : ℕ} {A C : Finset (ZMod N)}
    {b : ZMod N} {S T U R : Cube A}
    {D F : Finset (Cube A)} {f : Cube A → Cube A} {e : ℤ}

def level (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) :=
  D.filter fun S => gain f S = e

def Linked (f : Cube A → Cube A) (D : Finset (Cube A)) (e : ℤ) (R S : Cube A) : Prop :=
  S ∈ D ∧ gain f S = e ∧ R ∈ receivers f S

theorem sender_linked (h : S ∈ senders f (level f D e) R) : Linked f D e R S := by
  obtain ⟨mem,send⟩ := mem_filter.mp h
  obtain ⟨hs,he⟩ := mem_filter.mp mem
  exact ⟨hs,he,send⟩

theorem Returns.sender_count (t : Returns A C b D f)
    (group : ∀ S ∈ F, Linked f D e R S) (hs : S ∈ F) : F.card ≤ p f S + 2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices (fun _ hx => (group _ hx).2.2)
  have bound := sibling_bound index h inj hs (Subset.refl _) (by
    intro T ht ne
    exact t.sibling (group S hs).1 (group T ht).1 (h S hs) (h T ht) ne
      ((group S hs).2.1.trans (group T ht).2.1.symm))
  have := t.gain_le (group S hs).1
  omega

theorem Returns.three_count (t : Returns A C b D f) (inj : DoubleInj A)
    (hs : Linked f D e R S) (ht : Linked f D e R T) (hu : Linked f D e R U)
    (st : S ≠ T) (su : S ≠ U) (tu : T ≠ U)
    (small : p f S ≤ p f T) : 2 ≤ p f T := by
  by_contra! h
  obtain ⟨i,hi⟩ := sends_iff.mp hs.2.2
  obtain ⟨j,hj⟩ := sends_iff.mp ht.2.2
  obtain ⟨k,hk⟩ := sends_iff.mp hu.2.2
  have si := t.sibling hs.1 ht.1 hi hj st (hs.2.1.trans ht.2.1.symm)
  have tj := t.sibling ht.1 hs.1 hj hi st.symm (ht.2.1.trans hs.2.1.symm)
  have sk := t.sibling hs.1 hu.1 hi hk su (hs.2.1.trans hu.2.1.symm)
  have tk := t.sibling ht.1 hu.1 hj hk tu (ht.2.1.trans hu.2.1.symm)
  have ps := added_card f S
  have pt := added_card f T
  have gs := t.gain_le hs.1
  have gt := t.gain_le ht.1
  exact no_common_third inj (Subset.refl _) hi hj hk st su tu
    ((t.delta hs.1).trans (t.delta ht.1).symm) si tj sk tk
    (by omega) (by omega) (by omega) (by omega)

theorem Returns.group_fee (t : Returns A C b D f) (inj : DoubleInj A)
    (group : ∀ S ∈ F, Linked f D e R S) :
    (∑ S ∈ F, (1 : ℚ) / p f S) ≤ 2 := by
  by_cases three : F.card = 3
  · obtain ⟨S,hs,small⟩ := exists_min_image F (p f) (card_pos.mp (by omega))
    have rest := card_erase_add_one hs
    obtain ⟨T,U,tu,eq⟩ := card_eq_two.mp (show (F.erase S).card = 2 by omega)
    have mt : T ∈ F.erase S := by rw [eq]; simp
    have mu : U ∈ F.erase S := by rw [eq]; simp
    obtain ⟨ts,ht⟩ := mem_erase.mp mt
    obtain ⟨us,hu⟩ := mem_erase.mp mu
    have ps : 1 ≤ p f S := t.pos (group _ hs).1
    have pt := t.three_count inj (group _ hs) (group _ ht) (group _ hu)
      ts.symm us.symm tu (small _ ht)
    have pu := t.three_count inj (group _ hs) (group _ hu) (group _ ht)
      us.symm ts.symm tu.symm (small _ hu)
    have first : (1 : ℚ) / p f S ≤ 1 :=
      div_le_self (by norm_num) (by exact_mod_cast ps)
    have second : (1 : ℚ) / p f T ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pt)
    have third : (1 : ℚ) / p f U ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast pu)
    rw [← sum_erase_add _ _ hs,eq,sum_pair tu]
    linarith
  have bound (S) (hs : S ∈ F) : F.card * 1 ≤ 2 * p f S := by
    have := t.sender_count group hs
    have := t.pos (group _ hs).1
    omega
  simpa using reciprocal_cap F (fun _ => 1) (p f) le_rfl
    (fun _ hs => t.pos (group _ hs).1) bound

theorem Returns.level_bound (t : Returns A C b D f) (inj : DoubleInj A)
    (e : ℤ) (B : Finset (Cube A))
    (cover : ∀ R S, Linked f D e R S → R ∈ B) :
    (level f D e).card ≤ 2 * B.card := by
  have le : (∑ R, ∑ S ∈ senders f (level f D e) R, (1 : ℚ) / p f S) ≤
      ∑ R, if R ∈ B then (2 : ℚ) else 0 := by
    apply sum_le_sum
    intro R _
    split
    · exact t.group_fee inj (fun _ hs => sender_linked hs)
    · rename_i h
      have empty : senders f (level f D e) R = ∅ := by
        exact eq_empty_of_forall_notMem (fun S hs => h (cover R S (sender_linked hs)))
      rw [empty,sum_empty]
  rw [transfer f (level f D e) (fun _ => (1 : ℚ)) (fun _ hs => t.pos (mem_filter.mp hs).1),
    sum_ite_mem,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm] at le
  exact_mod_cast le

theorem Returns.level_one (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 1).card ≤ 2 * (kept A C \ D).card := by
  apply t.level_bound inj
  intro R S h
  obtain ⟨i,send⟩ := sends_iff.mp h.2.2
  refine mem_sdiff.mpr ⟨t.receiver_kept h.1 send,fun hr => ?_⟩
  have higher := t.receiver_higher h.1 hr send
  have := t.gain_le hr
  rw [h.2.1] at higher
  omega

theorem Returns.level_zero (t : Returns A C b D f) (inj : DoubleInj A) :
    (level f D 0).card ≤ 6 * (kept A C \ D).card := by
  let B := (kept A C \ D) ∪ level f D 1
  have le : (level f D 0).card ≤ 2 * B.card := by
    apply t.level_bound inj
    intro R S h
    obtain ⟨i,send⟩ := sends_iff.mp h.2.2
    by_cases hr : R ∈ D
    · have higher := t.receiver_higher h.1 hr send
      have := t.gain_le hr
      rw [h.2.1] at higher
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hr,by omega⟩))
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨t.receiver_kept h.1 send,hr⟩))
  have count : B.card ≤ (kept A C \ D).card + (level f D 1).card := card_union_le _ _
  have := t.level_one inj
  omega

end Research.Modulus.Orbit
end

section
-- FormalReduction.LargeFees
namespace Research.Modulus.Path
open Finset Deletion

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}
    {f : Cube E → Cube E} {r : Cube E → Step} {R S : Cube E}
    {D : Finset (Cube E)}

theorem send_pos (h : R ∈ receivers f S) : 0 < p f S := by
  obtain ⟨_,send⟩ := sends_iff.mp h
  exact send.pos

theorem Moves.forced_additions (m : Moves A E g f r)
    (send : ∀ S ∈ D, R ∈ receivers f S)
    (hs : S ∈ D) (forced : ∀ T ∈ D, Test (r S) (r T)) :
    (D.card : ℤ)-1 ≤ p f S + (r S).2 := by
  obtain ⟨index,h,inj⟩ := sibling_indices send
  rw [← m.change]
  exact sibling_bound index h inj hs (Subset.refl _) fun T ht st =>
    m.sibling (h S hs) (h T ht) st (forced T ht)

theorem Moves.low_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (all : ∀ S ∈ D, r S = low) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ 1 := by
  rw [← Nat.cast_one (R := ℚ)]
  apply reciprocal_cap D (fun S => weight (r S)) (p f) le_rfl
  · exact fun S hs => send_pos (family _ hs).2
  intro S hs
  have le := m.forced_additions (fun T ht => (family _ ht).2) hs
    (fun T ht => by rw [all _ hs,all _ ht]; exact test_self _)
  rw [all _ hs,show low.2 = -1 from rfl] at le
  rw [all _ hs,show weight low = 1 by decide,mul_one,one_mul]
  omega

theorem large_item {a : Step} {k d C : ℕ} (prim : a ∈ primary)
    (many : 4 ≤ k) (den : (k : ℤ)-1 ≤ d + a.2) (cap : 7 ≤ C) (highCap : a = high → 8 ≤ C) :
    k * weight a ≤ C*d ∧ (k-1) * weight a ≤ (C-1)*d := by
  by_cases h : a = high
  · have hc := highCap h
    rw [h,show high.2 = 1 from rfl] at den
    rw [h,show weight high = 4 by decide]
    exact ⟨(show k*4 ≤ 8*d by omega).trans (Nat.mul_le_mul_right d hc),
      (show (k-1)*4 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d (by omega))⟩
  have facts := primary_facts a prim
  have neg := facts.2.2.1.resolve_left h
  exact ⟨(Nat.mul_le_mul_left k facts.1).trans
      ((show k*5 ≤ 7*d by omega).trans (Nat.mul_le_mul_right d cap)),
    (Nat.mul_le_mul_left (k-1) facts.1).trans
      ((show (k-1)*5 ≤ 6*d by omega).trans (Nat.mul_le_mul_right d (by omega)))⟩

theorem Moves.large_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S) (many : 4 ≤ D.card) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  have table (S) (hs : S ∈ D) : (largeCap (r S) : ℚ) ≤ budget (r R) D.card :=
    (((m.fits R).2 _ (family _ hs).1 (m.allowed (family _ hs))).2.1).trans
      (budget_mono _ many)
  have pay (S) (hs : S ∈ D) := send_pos (family _ hs).2
  by_cases all : ∀ S ∈ D, r S = low
  · obtain ⟨S,hs⟩ := card_pos.mp (by omega : 0 < D.card)
    have h := table S hs
    rw [all _ hs,show largeCap low = 1 by decide,Nat.cast_one] at h
    exact (m.low_fees family all).trans h
  push Not at all
  obtain ⟨S,hs,diff⟩ := all
  let C : ℕ := if ∃ T ∈ D, r T = high then 8 else 7
  have cap : 7 ≤ C := by unfold C; split <;> omega
  have hcap (T) (ht : T ∈ D) (eq : r T = high) : 8 ≤ C := by
    exact le_of_eq (ite_eq_left (show ∃ T ∈ D, r T = high from ⟨T,ht,eq⟩)).symm
  have base : (C : ℚ) ≤ budget (r R) D.card := by
    unfold C
    split
    · rename_i h
      obtain ⟨T,ht,eq⟩ := h
      have h := table T ht
      rwa [eq,show largeCap high = 8 by decide] at h
    · rename_i h
      have nh : r S ≠ high := fun e => h ⟨S,hs,e⟩
      simpa [largeCap,diff,nh] using table S hs
  have item (T) (ht : T ∈ D) (ne : r T ≠ low) :
      D.card * weight (r T) ≤ C*p f T ∧ (D.card-1) * weight (r T) ≤ (C-1)*p f T := by
    have facts := primary_facts _ (family T ht).1
    have den := m.forced_additions (fun U hu => (family _ hu).2) ht
      (fun U hu => (facts.2.2.2.1.resolve_left ne) _ (family U hu).1)
    exact large_item (family T ht).1 many den cap (hcap T ht)
  let L := D.filter (fun T => r T = low)
  have sub : L ⊆ D := filter_subset _ _
  apply le_trans _ base
  by_cases zero : L = ∅
  · apply reciprocal_cap D (fun T => weight (r T)) (p f) le_rfl pay
    intro T ht
    have notin : T ∉ L := by simp [zero]
    exact (item T ht (fun e => notin (mem_filter.mpr ⟨ht,e⟩))).1
  have lo : 0 < L.card := card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
  have less : (D \ L).card ≤ D.card - 1 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have lower := m.low_fees (D := L) (fun T ht => family T (sub ht))
    (fun _ ht => (mem_filter.mp ht).2)
  have other : (∑ T ∈ D \ L, fee (r T) (p f T)) ≤ ((C-1 : ℕ) : ℚ) := by
    apply reciprocal_cap _ (fun T => weight (r T)) (p f) less
      (fun _ ht => pay _ (mem_sdiff.mp ht).1)
    intro T ht
    obtain ⟨mem,notin⟩ := mem_sdiff.mp ht
    exact (item T mem (fun e => notin (mem_filter.mpr ⟨mem,e⟩))).2
  rw [← sum_sdiff sub]
  rw [Nat.cast_sub (by omega : 1 ≤ C),Nat.cast_one] at other
  linarith

theorem Moves.primary_fees (m : Moves A E g f r) (inj : DoubleInj A)
    (family : ∀ S ∈ D, Eligible f r R S) :
    (∑ S ∈ D, fee (r S) (p f S)) ≤ budget (r R) D.card := by
  rcases lt_or_ge D.card 4 with h | h
  · exact m.short_fees inj family h
  · exact m.large_fees family h

theorem Moves.secondary_fees (m : Moves A E g f r)
    (family : ∀ S ∈ D, Secondary (r S) ∧ R ∈ receivers f S) :
    (∑ S ∈ D, (1 : ℚ) / p f S) ≤ if 16 ≤ cost (r R) then 5 else 0 := by
  split
  · rw [← Nat.cast_ofNat (R := ℚ) (n := 5)]
    have send := fun S hs => (family S hs).2
    have bound (S) (hs : S ∈ D) : D.card * 1 ≤ 5 * p f S := by
      have le := m.forced_additions send hs (fun T ht => secondary_pair (family _ hs).1 (family _ ht).1)
      have := send_pos (send S hs)
      rcases (family _ hs).1 with e | e <;> rw [e] at le <;> dsimp at le <;> omega
    simpa using reciprocal_cap D (fun _ => 1) (p f) le_rfl (fun S hs => send_pos (send S hs)) bound
  · rename_i small
    have empty : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨_,h⟩ := sends_iff.mp (family S hs).2
      exact m.receiver h ((finite_prices (m.feasible R)).2 (by omega) _ (family S hs).1)
    simp [empty]

theorem Moves.boost_pos (m : Moves A E g f r)
    (family : ∀ S ∈ D, Eligible f r R S)
    (secondary : Secondary (r R)) (large : (r R).2 < D.card) : 0 < p f R := by
  obtain ⟨index,hi,inj⟩ := sibling_indices (fun S hs => (family S hs).2)
  have sub : D.image index ⊆ added f R := by
    intro x hx
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
    have hr := secondary_forces secondary _ (family _ hs).1 (m.allowed (family _ hs))
    exact mem_sdiff.mpr ⟨m.receiver_adds (hi _ hs) hr,(hi _ hs).outside⟩
  have le := card_le_card sub
  rw [card_image_of_injOn inj] at le
  have eq := added_card f R
  rw [m.change] at eq
  omega

end Research.Modulus.Path
end
