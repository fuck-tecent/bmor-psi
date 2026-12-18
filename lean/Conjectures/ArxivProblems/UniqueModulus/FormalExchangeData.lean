import Conjectures.ArxivProblems.UniqueModulus.FormalLayersFamily
import Conjectures.ArxivProblems.UniqueModulus.FormalCutsOrientation

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Robert Renneson, Fonollosa's minimum-modulus conjecture
for unique multiset sums, github.com/sidequestbob/fonollosa-minimum-modulus
at e6ccf3cfecc7f4f59521d5d495be477a24771944.
Ported to 4.36.0 with explicit parameters, local resource limits,
and regrouped dependencies for this proof.
-/

section
-- FormalExchange.Data
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def step (c b : ZMod M) : ZMod M := b+b-c

def domain (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  A.filter fun b => step c b ∈ A

def triangles (A : Finset (ZMod M)) (c : ZMod M) : Finset (ZMod M) :=
  (domain A c).filter fun b =>
    step c b ∈ domain A c ∧ step c (step c b) ∈ domain A c ∧
    step c (step c (step c b)) = b ∧ step c b ≠ b

def matchType (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if matched A b a then 0
  else if (fullAt A b a 1 1).Nonempty then 1
  else if (fullAt A b a 2 1).Nonempty then 2 else -1

def helpTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ :=
  if (helpers A b a).Nonempty ∧ (helpers A a b).Nonempty then -2
  else (helpCount A b a : ℤ)

def classTag (A : Finset (ZMod M)) (b a : ZMod M) : ℤ × ℤ :=
  (matchType A b a,helpTag A b a)

def ordered (A : Finset (ZMod M)) : Finset (ZMod M × ZMod M) :=
  (A ×ˢ A).filter fun i => i.2 ≠ i.1

def classPairs (A : Finset (ZMod M)) (m j : ℤ) : Finset (ZMod M × ZMod M) :=
  (ordered A).filter fun i => classTag A i.1 i.2 = (m,j)

def classP (A : Finset (ZMod M)) (m j : ℤ) : ℝ :=
  (classPairs A m j).card / (2 * (pairs A.card : ℝ))

def classMass (A : Finset (ZMod M)) (m j : ℤ) (t r : ℕ) : ℝ :=
  if 2 ≤ r then
    (∑ i ∈ classPairs A m j, ((fullAt A i.1 i.2 t r).card : ℝ)) /
      (2 * (pairs A.card : ℝ) * 4^r)
  else 0

def triFreq [NeZero M] (A : Finset (ZMod M)) : ℝ :=
  (∑ c : ZMod M, if (domain A c).card = 5 then ((triangles A c).card : ℝ) else 0) /
    (pairs A.card : ℝ)

def profile [NeZero M] (A : Finset (ZMod M)) : Var → ℝ
  | .p m j => classP A m j
  | .mass m j t r => classMass A m j t r
  | .tri => triFreq A
  | .exchange t r => exchangeMass A t r
  | _ => 0

lemma mem_ordered {i : ZMod M × ZMod M} :
    i ∈ ordered A ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 := by
  simp only [ordered,mem_filter,mem_product,mem_erase]
  tauto

lemma mem_classPairs {i : ZMod M × ZMod M} {m j : ℤ} :
    i ∈ classPairs A m j ↔ i.1 ∈ A ∧ i.2 ∈ A.erase i.1 ∧ classTag A i.1 i.2 = (m,j) := by
  rw [classPairs,mem_filter,mem_ordered,and_assoc]

lemma sum_ordered {K : Type*} [AddCommMonoid K] (A : Finset (ZMod M)) (f : ZMod M → ZMod M → K) :
    (∑ i ∈ ordered A, f i.1 i.2) = overPairs A f := by
  rw [ordered,sum_filter,sum_product,overPairs]
  refine sum_congr rfl fun b _ => ?_
  have eq : A.erase b = A.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
  rw [eq,sum_filter]

end
end FormalExchange
end

section
-- FormalExchange.Full
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

abbrev Inventory (M : ℕ) := Finset (ZMod M) × Finset (ZMod M)

def higher (A : Finset (ZMod M)) (b a : ZMod M) : Finset (Inventory M) :=
  (full A b a).filter fun i => 2 ≤ i.1.card

lemma mem_higher {i : Inventory M} :
    i ∈ higher A b a ↔ FullRow A b a i.1 i.2 ∧ 2 ≤ i.1.card := by
  rw [higher,mem_filter,mem_full]

lemma full_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (full A b a) Prod.fst Prod.snd ((a+a)-(b+b)) where
  pos _ hi := (mem_full.mp hi).pos
  neg _ hi := (mem_full.mp hi).neg
  disj _ hi := (mem_full.mp hi).disj
  inj _ _ _ _ hp hq := Prod.ext hp hq
  shift i hi := by
    unfold disp
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (b+b)]
    exact (mem_full.mp hi).eq

lemma full_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (full A b a) Prod.fst Prod.snd :=
  (full_fixed A b a).crossing_of_balanced hv (fun _ hi => (mem_full.mp hi).balanced)

lemma higher_fixed (A : Finset (ZMod M)) (b a : ZMod M) :
    Fixed A (higher A b a) Prod.fst Prod.snd ((a+a)-(b+b)) :=
  (full_fixed A b a).mono (filter_subset ..)

lemma higher_cross (hv : Research.Modulus.Valid A) (b a : ZMod M) :
    Crossing (higher A b a) Prod.fst Prod.snd :=
  (full_cross hv b a).mono (filter_subset ..)

lemma proper_full (h : ProperRow A b a P Q) : FullRow A b a P Q :=
  ⟨h.pos.sub,h.neg.sub,h.disj,h.equal⟩

lemma proper_type (h : ProperRow A b a P Q) : rowType b a P Q = 0 := by
  simp [rowType,h.pos.out_b,h.neg.out_a]

lemma type_zero (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (t : rowType b a P Q = 0) : ProperRow A b a P Q := by
  have hp : b ∉ P := by intro k; simp [rowType,k] at t
  have hq : a ∉ Q := by intro k; simp [rowType,k] at t
  have uni : UniqueSums A := unique_of_valid hv
  exact ⟨⟨h.pos,hp,h.out_a uni hb ha⟩,⟨h.neg,h.out_b uni hb ha,hq⟩,h.disj,h.equal⟩

lemma full_forces (hv : Research.Modulus.Valid A) (h : FullRow A b a P Q)
    (miss : a ∉ Q) : helpers A b a ⊆ Q := by
  intro u hu
  obtain ⟨huA,haA,_,_,hua⟩ := helper_data hu
  obtain ⟨c,hc,g⟩ := helper_iff.mp hu
  by_contra miss'
  refine impossible_twice hv (mem_erase.mp hc).2
    (((Supported.of_sub h.neg).cons haA).cons huA) ?_ (Supported.of_sub h.pos) ?_ ?_
  · simp [Multiset.nodup_cons,hua,miss,miss',Q.nodup]
  · simp only [Multiset.card_cons, ← Finset.card_def, h.balanced]
  · rw [Multiset.sum_cons,Multiset.sum_cons]
    linear_combination single_eq g - h.eq

lemma full_unique (board : Board A) {i j : Inventory M}
    (hi : i ∈ full A b a) (hj : j ∈ full A b a)
    (ri : i.1.card = 1) (rj : j.1.card = 1) : i = j := by
  have h := mem_full.mp hi
  have g := mem_full.mp hj
  have eq := ((full_fixed A b a).shift i hi).trans ((full_fixed A b a).shift j hj).symm
  obtain ⟨hp,hq⟩ := board.singleton_unique h.pos h.neg g.pos g.neg h.disj g.disj
    ri (h.balanced.symm.trans ri) rj (g.balanced.symm.trans rj) eq
  exact Prod.ext hp hq

lemma single_uniq_type (board : Board A) {t r : ℕ}
    (h : (fullAt A b a t 1).Nonempty) (g : (fullAt A b a r 1).Nonempty) : t = r := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  obtain ⟨hi,ti,ri⟩ := mem_fullAt.mp hi
  obtain ⟨hj,tj,rj⟩ := mem_fullAt.mp hj
  obtain rfl := full_unique board (i:=i) (j:=j) (mem_full.mpr hi) (mem_full.mpr hj) ri rj
  exact ti.symm.trans tj

lemma full_match_iff (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A) :
    (fullAt A b a 0 1).Nonempty ↔ matched A b a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h,t,k⟩ := mem_fullAt.mp hi
    have row := type_zero hv hb ha h t
    obtain ⟨x,hx⟩ := card_eq_one.mp k
    obtain ⟨y,hy⟩ := card_eq_one.mp (h.balanced.symm.trans k)
    rw [hx,hy] at row
    exact ⟨x,y,row⟩
  · rintro ⟨x,y,h⟩
    exact ⟨({x},{y}), mem_fullAt.mpr ⟨proper_full h, proper_type h,card_singleton x⟩⟩

lemma matchType_zero : matchType A b a = 0 ↔ matched A b a := by
  unfold matchType
  split_ifs <;> simp_all

lemma matchType_full (board : Board A) (hb : b ∈ A) (ha : a ∈ A) {t : ℕ}
    (ht : (fullAt A b a t 1).Nonempty) : matchType A b a = t := by
  have bound : t ≤ 2 := by
    obtain ⟨i,hi⟩ := ht
    rw [← (mem_fullAt.mp hi).2.1]
    exact rowType_le ..
  unfold matchType
  rw [← full_match_iff board.valid hb ha]
  split_ifs with h0 h1 h2
  · exact_mod_cast single_uniq_type board h0 ht
  · exact_mod_cast single_uniq_type board h1 ht
  · exact_mod_cast single_uniq_type board h2 ht
  · interval_cases t <;> contradiction

lemma single_type_match (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : FullRow A b a P Q) (r : P.card = 1) : matchType A b a = rowType b a P Q :=
  matchType_full board hb ha (t:=rowType b a P Q)
    ⟨(P,Q),mem_fullAt.mpr ⟨h,rfl,r⟩⟩

lemma full_if_matchType (hv : Research.Modulus.Valid A) (hb : b ∈ A) (ha : a ∈ A)
    {t : ℕ} (ht : matchType A b a = t) : (fullAt A b a t 1).Nonempty := by
  unfold matchType at ht
  rw [← full_match_iff hv hb ha] at ht
  split_ifs at ht with h k l
  · have : t = 0 := by omega
    rwa [this]
  · have : t = 1 := by omega
    rwa [this]
  · have : t = 2 := by omega
    rwa [this]

lemma fullAt_flip {i : Inventory M} {t r : ℕ} (h : i ∈ fullAt A b a t r) :
    i.swap ∈ fullAt A a b t r := by
  obtain ⟨h,t',r'⟩ := mem_fullAt.mp h
  exact mem_fullAt.mpr ⟨h.symm,(rowType_symm ..).symm.trans t',h.balanced.symm.trans r'⟩

lemma fullAt_nonempty_flip {t r : ℕ} :
    (fullAt A b a t r).Nonempty ↔ (fullAt A a b t r).Nonempty := by
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i.swap,fullAt_flip hi⟩

lemma matchType_swap : matchType A b a = matchType A a b := by
  unfold matchType
  simp only [matched_flip (A:=A) (b:=b) (a:=a),fullAt_nonempty_flip (A:=A) (b:=b) (a:=a)]

lemma helpTag_swap : helpTag A b a = helpTag A a b := by
  simp only [helpTag, and_comm, helpCount_swap A b a]

lemma classTag_swap : classTag A b a = classTag A a b := by
  rw [classTag,classTag,matchType_swap,helpTag_swap]

lemma singleton_reversed (hv : Research.Modulus.Valid A)
    (h : FullRow A b a {u} {v}) {i : Inventory M} (hi : i ∈ higher A b a) :
    u ∈ i.2 ∧ v ∈ i.1 := by
  have g : ({u},{v}) ∈ full A b a := mem_full.mpr h
  have hl := (mem_higher.mp hi).2
  have k := (mem_filter.mp hi).1
  have ne : i ≠ ({u},{v}) := by rintro rfl; simp at hl
  obtain ⟨x,hx,hx'⟩ := full_cross hv b a i k _ g ne
  obtain ⟨y,hy,hy'⟩ := full_cross hv b a _ g i k ne.symm
  exact ⟨mem_singleton.mp hy ▸ hy',mem_singleton.mp hx' ▸ hx⟩

lemma higher_matchType (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (h : (higher A b a).Nonempty) : matchType A b a ≤ 0 := by
  by_contra! hpos
  have hm := full_if_matchType board.valid hb ha (Int.toNat_of_nonneg hpos.le).symm
  obtain ⟨⟨P,Q⟩,hp⟩ := hm
  obtain ⟨hp,_,r⟩ := mem_fullAt.mp hp
  change FullRow A b a P Q at hp
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show P.card = 1 from r)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (hp.balanced.symm.trans r)
  obtain ⟨i,hi⟩ := h
  have g := (mem_higher.mp hi).1
  obtain ⟨hu,hv⟩ := singleton_reversed board.valid hp hi
  have bne : b ≠ u := fun e => g.out_b (unique_of_valid board.valid) hb ha (e.symm ▸ hu)
  have ane : a ≠ v := fun e => g.out_a (unique_of_valid board.valid) hb ha (e.symm ▸ hv)
  rw [single_type_match board hb ha hp r] at hpos
  simp [rowType,bne,ane] at hpos

end
end FormalExchange
end

section
-- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

def center (b a : ZMod M) := b+b-a

lemma center_swap : center b a = center a b ↔ b+b+b = a+a+a := by
  unfold center
  rw [sub_eq_sub_iff_add_eq_add]

@[simp] lemma step_center (b a : ZMod M) : step (center b a) b = a := by
  unfold step center; abel

@[simp] lemma center_step (c b : ZMod M) : center b (step c b) = c := by
  unfold center step; abel

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma domain_input (hb : b ∈ A) (ha : a ∈ A) : b ∈ domain A (center b a) :=
  mem_domain.mpr ⟨hb,by rwa [step_center]⟩

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega

def others (A : Finset (ZMod M)) (b a : ZMod M) :=
  ((domain A (center b a)).erase b).erase a

def otherInputs (A : Finset (ZMod M)) (b a : ZMod M) :=
  (others A b a).filter (fun x => step (center b a) x ≠ b)

lemma mem_others : c ∈ others A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A := by
  rw [others, mem_erase,mem_erase,mem_domain]

lemma mem_otherInputs : c ∈ otherInputs A b a ↔
    c ≠ a ∧ c ≠ b ∧ c ∈ A ∧ step (center b a) c ∈ A ∧ step (center b a) c ≠ b := by
  simp only [otherInputs,mem_filter,mem_others,and_assoc]

lemma properRow_single (hu : u ∈ A) (ha : a ∈ A)
    (ub : u ≠ b) (uc : u ≠ c) (ab : a ≠ b) (ac : a ≠ c) (ua : u ≠ a)
    (eq : b+b+u = c+c+a) : ProperRow A b c {u} {a} := by
  refine ⟨⟨singleton_subset_iff.mpr hu,by simp [ub.symm],by simp [uc.symm]⟩,
    ⟨singleton_subset_iff.mpr ha,by simp [ab.symm],by simp [ac.symm]⟩,
    by simp [ua], dblStamp_iff.mpr ⟨by simp,by simpa using eq⟩⟩

lemma helper_image (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    helpers A b a = (otherInputs A b a).image (step (center b a)) := by
  obtain ⟨ab,ha⟩ := mem_erase.mp ha
  ext u
  constructor
  · intro hu
    obtain ⟨c,hc,h⟩ := helper_iff.mp hu
    obtain ⟨hua,_,ub,_,_,ac,_⟩ := single_data h
    obtain ⟨cb,hc⟩ := mem_erase.mp hc
    have e : step (center b a) c = u := by
      unfold step center
      linear_combination - single_eq h
    exact mem_image.mpr ⟨c,mem_otherInputs.mpr
      ⟨ac.symm,cb,hc,by rwa [e],by rwa [e]⟩,e⟩
  · intro hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨ca,cb,hc,hu,ub⟩ := mem_otherInputs.mp hc
    have uc : step (center b a) c ≠ c := by
      intro h
      have e : c = center b a := by unfold step at h; linear_combination h
      exact center_out board hb ha ab (e ▸ hc)
    have ua : step (center b a) c ≠ a := fun e =>
      cb (step_inj board hc hb (e.trans (step_center b a).symm))
    exact helper_iff.mpr ⟨c,mem_erase.mpr ⟨cb,hc⟩,
      properRow_single hu ha ub uc ab ca.symm ua (by unfold step center; abel)⟩

theorem helper_card (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card = (otherInputs A b a).card := by
  rw [helper_image board hb ha]
  apply card_image_of_injOn
  intro c hc d hd e
  exact step_inj board (mem_otherInputs.mp hc).2.2.1 (mem_otherInputs.mp hd).2.2.1 e

lemma helper_size (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b) :
    (helpers A b a).card + 1 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have sub : otherInputs A b a ⊆ (domain A (center b a)).erase b :=
    (filter_subset ..).trans (erase_subset ..)
  exact (Nat.add_le_add_right (card_le_card sub) 1).trans_eq
    (card_erase_add_one (domain_input hb (mem_erase.mp ha).2))

lemma helper_followed (board : Board A) (hb : b ∈ A) (ha : a ∈ A.erase b)
    (f : a ∈ domain A (center b a)) :
    (helpers A b a).card + 2 ≤ (domain A (center b a)).card := by
  rw [helper_card board hb ha]
  have h := card_le_card (show otherInputs A b a ⊆ others A b a from filter_subset ..)
  have st := card_erase_add_one (domain_input hb (mem_erase.mp ha).2)
  have ht := card_erase_add_one (mem_erase.mpr ⟨(mem_erase.mp ha).1,f⟩)
  unfold others at h
  omega

theorem nine_arrows [NeZero M] (board : Board A) (sharp : UnassistedBound A)
    (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ c : ZMod M, 9 ≤ (domain A c).card := by
  obtain ⟨b,hb,a,ha,hk⟩ := large_dichotomy board sharp hn hM
  exact ⟨center b a, (Nat.add_le_add_right hk 1).trans (helper_size board hb ha)⟩

end

end FormalExchange
end
