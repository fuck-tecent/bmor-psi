import Conjectures.Erdos.P187.Families

section
namespace MultiScale187.Scale

noncomputable def representative {X : Type*} (f : ℕ → X) (m : ℕ)
    (hm : 0 < m) (h : ∀ x, f x = f (HMod.hMod x m)) (v : ℕ) : Fin m := by
  classical
  have e : ∃ i : Fin m, f i = f v := ⟨⟨HMod.hMod v m,Nat.mod_lt v hm⟩,(h v).symm⟩
  exact Classical.choose e

theorem representative_value {X : Type*} (f : ℕ → X) (m : ℕ)
    (hm : 0 < m) (h : ∀ x, f x = f (HMod.hMod x m)) (v : ℕ) :
    f (representative f m hm h v).val = f v := by
  exact Classical.choose_spec (show ∃ i : Fin m, f i = f v from
    ⟨⟨HMod.hMod v m,Nat.mod_lt v hm⟩,(h v).symm⟩)

theorem representative_iff {X : Type*} (f : ℕ → X) (m : ℕ)
    (hm : 0 < m) (h : ∀ x, f x = f (HMod.hMod x m)) (u v : ℕ) :
    representative f m hm h u = representative f m hm h v ↔ f u = f v := by
  constructor
  · intro he
    exact (representative_value f m hm h u).symm.trans
      ((congrArg (fun i : Fin m => f i.val) he).trans (representative_value f m hm h v))
  · intro he
    have aux (x y : X) (hxy : x=y) (hx : ∃ i : Fin m, f i = x) (hy : ∃ i : Fin m, f i = y) :
        Classical.choose hx = Classical.choose hy := by subst y; rfl
    exact aux _ _ he ⟨⟨HMod.hMod u m,Nat.mod_lt _ hm⟩,(h u).symm⟩ ⟨⟨HMod.hMod v m,Nat.mod_lt _ hm⟩,(h v).symm⟩

structure Coding (n : ℕ) where
  m : ℕ
  k : ℕ → Fin m
  l : Fin m → Fin m
  hk : ∀ a b, k a = k b ↔ joint n a = joint n b
  hl : ∀ a b, l (k a) = l (k b) ↔ tag n a = tag n b

noncomputable def concrete (n : ℕ) : Coding n := by
  let M := whole (n+23)
  have hm := whole_pos (n+23)
  have hp (v) : tag n v = tag n (HMod.hMod v M) := joint_tag (joint_period n v)
  let k := representative (joint n) M hm (joint_period n)
  let l := representative (tag n) M hm hp
  refine ⟨M,k,fun i => l i.val,representative_iff _ _ _ _,?_⟩
  intro a b
  have ht (v) : tag n (k v).val = tag n v :=
    joint_tag (representative_value (joint n) M hm (joint_period n) v)
  change l (k a).val = l (k b).val ↔ _
  rw [representative_iff (tag n) M hm hp,ht,ht]

namespace Coding
open Finset Incidence
variable {n : ℕ} (C : Coding n)

def keySet (K a d : ℕ) := (range K).image (fun i => C.k (a+i*d))
def labelSet (K a d : ℕ) := (range K).image (fun i => C.l (C.k (a+i*d)))

theorem key_mem {K a d : ℕ} {v : Fin C.m} :
    v ∈ C.keySet K a d ↔ ∃ i : Fin K, C.k (a+i.val*d) = v := by
  constructor
  · intro hv
    obtain ⟨i,hi,h⟩ := mem_image.mp hv
    exact ⟨⟨i,mem_range.mp hi⟩,h⟩
  · rintro ⟨i,hi⟩
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,hi⟩

theorem label_mem {K a d : ℕ} {v : Fin C.m} :
    v ∈ C.labelSet K a d ↔ ∃ i : Fin K, C.l (C.k (a+i.val*d)) = v := by
  constructor
  · intro hv
    obtain ⟨i,hi,h⟩ := mem_image.mp hv
    exact ⟨⟨i,mem_range.mp hi⟩,h⟩
  · rintro ⟨i,hi⟩
    exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,hi⟩

theorem keys_eq {K a b d e : ℕ}
    (h : ∀ i : Fin K, joint n (a+i.val*d) = joint n (b+i.val*e)) :
    C.keySet K a d = C.keySet K b e :=
  Finset.image_congr (fun i hi => (C.hk _ _).mpr (h ⟨i,mem_range.mp hi⟩))

theorem labels_eq {K a b d e : ℕ}
    (h : ∀ i : Fin K, tag n (a+i.val*d) = tag n (b+i.val*e)) :
    C.labelSet K a d = C.labelSet K b e :=
  Finset.image_congr (fun i hi => (C.hl _ _).mpr (h ⟨i,mem_range.mp hi⟩))

theorem active_refine {j : ℕ} (hj : 21 ≤ j) (hn : j ≤ n) (u v : ℕ) (he : C.k u = C.k v) :
    (active j hj).key u = (active j hj).key v :=
  joint_refines hj hn ((C.hk _ _).mp he)

theorem shift {a t r d : ℕ} :
    (Ico t (t+r)).image (fun i => C.l (C.k (a+i*d))) = C.labelSet r (a+t*d) d := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_image.mpr ⟨i-t,mem_range.mpr (by omega),by rw [add_assoc,← add_mul,Nat.add_sub_of_le h1]⟩
  · intro hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have h := mem_range.mp hi
    exact mem_image.mpr ⟨t+i,mem_Ico.mpr (by omega),by rw [add_mul,add_assoc]⟩

end Coding
end MultiScale187.Scale
end

section
namespace MultiScale187.Scale.Coding
open Finset Incidence
variable {n : ℕ} (C : Coding n)
open scoped Classical

noncomputable def labEvents (j r : ℕ) : Finset (Finset (Fin C.m)) :=
  univ.filter (fun T => T.card = r ∧ ∃ a d, frozen j r a d ∧
    (r = long j ∨ ret j r d) ∧ C.labelSet r a d = T)

noncomputable def keyEvents (j : ℕ) : Finset (Finset (Fin C.m)) :=
  univ.filter (fun T => ∃ a d, Core j a d ∧ C.keySet (len j) a d = T)

noncomputable def outer (J : ℕ) :=
  (Icc J n).biUnion (fun j => (Ioc (short j) (long j)).biUnion (C.labEvents j))
noncomputable def inner (J : ℕ) := (Icc J n).biUnion C.keyEvents

noncomputable def rare (J : ℕ) (T : Finset (Fin C.m)) : Bool :=
  decide (¬ Blocks C.l (C.outer J) T)

theorem labels_nonempty (J : ℕ) (T) (ht : T ∈ C.outer J) : T.Nonempty := by
  obtain ⟨j,_,h⟩ := mem_biUnion.mp ht
  obtain ⟨r,hr,hT⟩ := mem_biUnion.mp h
  apply card_pos.mp
  rw [(mem_filter.mp hT).2.1]
  exact (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1

theorem keys_nonempty (J : ℕ) (T) (ht : T ∈ C.inner J) : T.Nonempty := by
  obtain ⟨j,_,h⟩ := mem_biUnion.mp ht
  obtain ⟨a,d,_,rfl⟩ := (mem_filter.mp h).2
  exact ⟨_,C.key_mem.mpr ⟨⟨0,len_pos j⟩,rfl⟩⟩

theorem block_aligned {j a d t r : ℕ} (h : Core j a d)
    (hr : 0 < r) (ht : t+r ≤ len j) : frozen j r (a+t*d) d := by
  intro i hi
  rw [add_assoc,← add_mul,h.2.2 _ (by omega),h.2.2 _ (by omega)]

theorem blocks_from_regular {J j a d r : ℕ} (hJ : 21 ≤ J) (hj : J ≤ j) (hn : j ≤ n)
    (h : Core j a d) (hsize : short j < r ∧ r ≤ long j)
    (hr : r = long j ∨ ret j r d) (hreg : regular j r n a d) :
    Blocks C.l (C.outer J) (C.keySet (len j) a d) := by
  have h21 := hJ.trans hj
  have hp := (Nat.zero_le _).trans_lt hsize.1
  have hh := (Nat.mul_le_mul_left 2 hsize.2).trans (long_half h21)
  apply core_blocks h21 h C.k (C.active_refine h21 hn) C.l _ hp hh
  intro t ht
  have hinj : Set.InjOn (fun i => C.l (C.k (a+i*d))) (Ico t (t+r)) :=
    fun _ hu _ hv he => hreg t ht hu hv ((C.hl _ _).mp he)
  refine ⟨hinj,mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj,hn⟩,mem_biUnion.mpr
    ⟨r,mem_Ioc.mpr hsize,mem_filter.mpr ⟨mem_univ _,?_,a+t*d,d,block_aligned h hp ht,hr,C.shift.symm⟩⟩⟩⟩
  rw [card_image_of_injOn hinj,Nat.card_Ico]
  omega

theorem rare_implies_exceptional {J j a d : ℕ} (hJ : 21 ≤ J) (hj : J ≤ j) (hn : j ≤ n)
    (h : Core j a d) (hr : C.rare J (C.keySet (len j) a d) = true) :
    exceptional j a d := by
  have hb : ¬Blocks C.l (C.outer J) (C.keySet (len j) a d) := of_decide_eq_true hr
  rcases classify hn a d with hlong | ⟨r,hs,hl,hret,hreg⟩ | he
  · have h1 : short j < long j := Nat.pow_lt_pow_right (by decide) (by omega)
    exact (hb (C.blocks_from_regular hJ hj hn h ⟨h1,le_refl _⟩ (Or.inl rfl) hlong)).elim
  · exact (hb (C.blocks_from_regular hJ hj hn h ⟨hs,hl⟩ (Or.inr hret) hreg)).elim
  · exact he

theorem key_size {j : ℕ} (h21 : 21 ≤ j) (hn : j ≤ n) (T)
    (ht : T ∈ C.keyEvents j) : len j ≤ 2*T.card := by
  obtain ⟨a,d,h,rfl⟩ := (mem_filter.mp ht).2
  exact core_support h21 h C.k (C.active_refine h21 hn)
end MultiScale187.Scale.Coding
end

section
namespace MultiScale187
open Finset Incidence

theorem card_of_covered {A : Type*} {B : ℕ} {S : Finset A}
    (h : Covered (fun x : ↥S => x.val) B) : S.card ≤ B := by
  obtain ⟨T,ht,hm⟩ := h
  exact (card_le_card (show S ⊆ T from fun v hv => hm ⟨v,hv⟩)).trans ht

namespace Scale.Coding
variable {n : ℕ} (C : Coding n)
open scoped Classical

def eventCount (j r : ℕ) :=
  if r=long j then ordinaryCount j r else r * anchorCount j r

theorem lab_count {j : ℕ} (hn : j ≤ n) (r : ℕ) (v : Fin C.m) :
    (star (C.labEvents j r) id v).card ≤ eventCount j r := by
  let X := ↥(star (C.labEvents j r) id v)
  have he (x : X) : ∃ a d, frozen j r a d ∧ (r = long j ∨ ret j r d) ∧
      C.labelSet r a d = x.val := (mem_filter.mp (mem_filter.mp x.property).1).2.2
  choose a d hf hr hs using he
  have ha (x : X) : ∃ i : Fin r, C.l (C.k (a x + i.val*d x)) = v := by
    apply C.label_mem.mp
    rw [hs]
    exact (mem_filter.mp x.property).2
  choose i hi using ha
  have ht (x y : X) : tag n (a x+(i x).val*d x) = tag n (a y+(i y).val*d y) :=
    (C.hl _ _).mp ((hi x).trans (hi y).symm)
  apply card_of_covered
  unfold eventCount
  split
  · have hword := ordinary_words (n:=n) hf (fun x y => ⟨i x,i y,ht x y⟩)
    apply hword.refine
    intro x y hxy
    exact (hs x).symm.trans ((C.labels_eq (congrFun hxy)).trans (hs y))
  · rename_i hnot
    have hind : Covered i r := ⟨univ,(card_fin _).le,fun _ => mem_univ _⟩
    apply hind.split
    intro t
    let Y := {x : X // i x = t}
    have hfix (x y : Y) : tag n (a x.val+t.val*d x.val) = tag n (a y.val+t.val*d y.val) := by
      have hh := ht x.val y.val
      rwa [x.property,y.property] at hh
    have hword := anchored_words (a:=fun y : Y => a y.val) (d:=fun y : Y => d y.val)
      hn (fun y => hf y.val) (fun y => (hr y.val).resolve_left hnot) t hfix
    apply hword.refine
    intro x y hxy
    exact (hs x.val).symm.trans ((C.labels_eq (congrFun hxy)).trans (hs y.val))

theorem key_count (j : ℕ) (v : Fin C.m) :
    (star (C.keyEvents j) id v).card ≤ whole (j+1)^2 := by
  let X := ↥(star (C.keyEvents j) id v)
  have he (x : X) : ∃ a d, Core j a d ∧ C.keySet (len j) a d = x.val :=
    (mem_filter.mp (mem_filter.mp x.property).1).2
  choose a d hc hs using he
  have ha (x : X) : ∃ i : Fin (len j), C.k (a x+i.val*d x) = v := by
    apply C.key_mem.mp
    rw [hs]
    exact (mem_filter.mp x.property).2
  choose i hi using ha
  have ht (x y : X) : joint n (a x+(i x).val*d x) = joint n (a y+(i y).val*d y) :=
    (C.hk _ _).mp ((hi x).trans (hi y).symm)
  apply card_of_covered
  apply (joint_count j n a d hc (fun x y => ⟨i x,i y,ht x y⟩)).refine
  intro x y hxy
  exact (hs x).symm.trans ((C.keys_eq (congrFun hxy)).trans (hs y))

theorem rare_count {J j : ℕ} (hJ : 21 ≤ J) (hj : J ≤ j) (hn : j ≤ n)
    (v : Fin C.m) :
    ((star (C.keyEvents j) id v).filter (fun T => C.rare J T = true)).card ≤ rareCount j := by
  let X := ↥((star (C.keyEvents j) id v).filter (fun T => C.rare J T = true))
  have he (x : X) : ∃ a d, Core j a d ∧ C.keySet (len j) a d = x.val :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp x.property).1).1).2
  choose a d hc hs using he
  have ha (x : X) : ∃ i : Fin (len j), C.k (a x+i.val*d x) = v := by
    apply C.key_mem.mp
    rw [hs]
    exact (mem_filter.mp (mem_filter.mp x.property).1).2
  choose i hi using ha
  have ht (x y : X) : joint n (a x+(i x).val*d x) = joint n (a y+(i y).val*d y) :=
    (C.hk _ _).mp ((hi x).trans (hi y).symm)
  have hrare (x : X) : exceptional j (a x) (d x) := by
    apply C.rare_implies_exceptional hJ hj hn (hc x)
    rw [hs]
    exact (mem_filter.mp x.property).2
  apply card_of_covered
  apply (rare_words hc (fun x y => ⟨i x,i y,ht x y⟩) hrare).refine
  intro x y hxy
  exact (hs x).symm.trans ((C.keys_eq (congrFun hxy)).trans (hs y))

end Scale.Coding
end MultiScale187
end

section
namespace MultiScale187
open Finset Incidence

theorem star_union {V ι : Type*} [DecidableEq V] (s : Finset ι)
    (F : ι → Finset (Finset V)) (w : Finset V → ℝ) (hw : ∀ T, 0 ≤ w T) (v : V) :
    (∑ T ∈ star (s.biUnion F) id v, w T) ≤ ∑ i ∈ s, ∑ T ∈ star (F i) id v, w T := by
  classical
  let U := star (s.biUnion F) id v
  let W (T : Finset V) (i : ι) := if T ∈ star (F i) id v then w T else 0
  calc
    _ ≤ ∑ T ∈ U, ∑ i ∈ s, W T i := by
      apply sum_le_sum
      intro T hT
      obtain ⟨h1,h2⟩ := mem_filter.mp hT
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h1
      have he : w T = W T i := (ite_eq_left (mem_filter.mpr ⟨ht,h2⟩)).symm
      rw [he]
      exact single_le_sum (f:=W T) (fun _ _ => by unfold W; split; exact hw _; exact le_rfl) hi
    _ = ∑ i ∈ s, ∑ T ∈ U, W T i := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      unfold W
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ ht => (mem_filter.mp ht).2) (fun _ _ _ => hw _)

namespace Scale.Coding
variable {n : ℕ} (C : Coding n)
open scoped Classical

noncomputable def labCharge (j : ℕ) (c : ℝ) :=
  ∑ r ∈ Ioc (short j) (long j), (eventCount j r:ℝ)*(2*((9/10:ℝ)*c)^r)

noncomputable def keyCharge (j : ℕ) (c p q : ℝ) :=
  ((whole (j+1)^2:ℕ):ℝ)*(2*(q*c)^(len j/2)) + (rareCount j:ℝ)*(2*((1-p)*c)^(len j/2))

theorem total_labels (J : ℕ) {c : ℝ} (hc : 1 ≤ c) (v : Fin C.m) :
    (∑ T ∈ star (C.outer J) id v, (2*(9/10:ℝ)^T.card)*c^T.card) ≤
      ∑ j ∈ Icc J n, labCharge j c := by
  have hc0 : 0 < c := by linarith only [hc]
  let w (T : Finset (Fin C.m)) := 2*(9/10:ℝ)^T.card*c^T.card
  have hw (T) : 0 ≤ w T := by unfold w; positivity
  apply (star_union _ _ w hw v).trans
  apply sum_le_sum
  intro j hj
  have hn := (mem_Icc.mp hj).2
  apply (star_union _ _ w hw v).trans
  apply sum_le_sum
  intro r _
  let S := star (C.labEvents j r) id v
  calc
    _ = ∑ _T ∈ S, 2*((9/10:ℝ)*c)^r := by
      apply sum_congr rfl
      intro T ht
      have he : T.card = r := (mem_filter.mp (mem_filter.mp ht).1).2.1
      unfold w
      rw [he,mul_assoc,mul_pow]
    _ = (S.card:ℝ)*(2*((9/10:ℝ)*c)^r) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast C.lab_count hn r v) (by positivity)

theorem total_keys {J : ℕ} (hJ : 21 ≤ J) {c p q : ℝ} (hc : 1 ≤ c)
    (hp : p ≤ 1/2) (hq : 0 < q) (hcq : q*c ≤ 1) (hcp : (1-p)*c ≤ 1)
    (v : Fin C.m) :
    (∑ T ∈ star (C.inner J) id v, (2*price (C.rare J) p q T)*c^T.card) ≤
      ∑ j ∈ Icc J n, keyCharge j c p q := by
  have hc0 : 0 < c := by linarith only [hc]
  have hp0 : 0 < 1-p := by linarith only [hp]
  let w (T : Finset (Fin C.m)) := 2*price (C.rare J) p q T*c^T.card
  have hw (T) : 0 ≤ w T := by unfold w price; split <;> positivity
  apply (star_union _ _ w hw v).trans
  apply sum_le_sum
  intro j hj
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  let S := star (C.keyEvents j) id v
  let R := S.filter (fun T => C.rare J T = true)
  let A := 2*(q*c)^(len j/2)
  let B := 2*((1-p)*c)^(len j/2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ ∑ T ∈ S, (A + if C.rare J T = true then B else 0) := by
      apply sum_le_sum
      intro T ht
      have hsize := C.key_size (hJ.trans h1) h2 T (mem_filter.mp ht).1
      have hle : len j/2 ≤ T.card := by omega
      unfold w price
      split
      · rw [mul_assoc,←mul_pow]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (mul_nonneg hp0.le hc0.le)
          hcp hle) (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_left hA)
      · rw [add_zero,mul_assoc,←mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (mul_nonneg hq.le hc0.le) hcq hle)
          (by norm_num)
    _ = (S.card:ℝ)*A + (R.card:ℝ)*B := by
      rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (by exact_mod_cast C.key_count j v) hA)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast C.rare_count hJ h1 h2 v) hB)
end Scale.Coding
end MultiScale187
end

section
namespace MultiScale187
open Filter Scale Scale.Coding

/-- Only numerical inequalities remain in this sufficient condition. -/
structure Budget where
  J : ℕ
  hJ : 21 ≤ J
  c1 : ℝ
  c2 : ℝ
  p : ℝ
  q : ℝ
  M : ℕ
  hc1 : 1 ≤ c1
  hc2 : 1 ≤ c2
  hp : 0 < p
  hp' : p ≤ 1/2
  hq : 0 < q
  hq' : q ≤ 1
  hq16 : p = q^16
  hm : p*(M+1:ℝ) = 1
  hcq : q*c2 ≤ 1
  hcp : (1-p)*c2 ≤ 1
  labels : ∀ n, c1 * ∑ j ∈ Finset.Icc J n, labCharge j c1 ≤ c1-1
  keys : ∀ n, c2 * ∑ j ∈ Finset.Icc J n, keyCharge j c2 p q ≤ c2-1

noncomputable def Budget.scheme (b : Budget) (n : ℕ) : Scheme b.J n := by
  classical
  let C := concrete n
  refine {
    K := C.m
    L := C.m
    label := C.l
    key := C.k
    F := C.outer b.J
    G := C.inner b.J
    rare := C.rare b.J
    neF := C.labels_nonempty b.J
    neG := C.keys_nonempty b.J
    blocks := ?_
    covered := ?_
    c1 := b.c1
    c2 := b.c2
    p := b.p
    q := b.q
    M := b.M
    hc1 := b.hc1
    hc2 := b.hc2
    hp := b.hp
    hp' := b.hp'
    hq := b.hq
    hq' := b.hq'
    hq16 := b.hq16
    hm := b.hm
    labelBudget := ?_
    keyBudget := ?_ }
  · intro T _ hr
    by_contra hh
    have he : C.rare b.J T = true := decide_eq_true hh
    rw [he] at hr
    contradiction
  · intro j hj hn a d hc
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_Icc.mpr ⟨hj,hn⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,d,hc,rfl⟩⟩
  · intro x
    exact (mul_le_mul_of_nonneg_left (C.total_labels b.J b.hc1 x)
      (zero_le_one.trans b.hc1)).trans (b.labels n)
  · intro x
    exact (mul_le_mul_of_nonneg_left (C.total_keys b.hJ b.hc2 b.hp' b.hq b.hcq b.hcp x)
      (zero_le_one.trans b.hc2)).trans (b.keys n)

theorem of_budget (b : Budget) :
(
letI := Classical.propDecidable;
∃ c : ℕ → Bool, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ d : ℕ in Filter.atTop, ∀ a m : ℕ,
    (1 - δ) * Real.log (d : ℝ) / Real.log 2 < (m : ℝ) →
      ¬ ∃ b : Bool, ∀ i : ℕ, i < m → c (a + i * d) = b
) := by
  exact of_scheme b.J (fun n => ⟨b.scheme n⟩)
end MultiScale187
end

section
namespace MultiScale187

def Bits (v b : ℕ) : Prop := v ≤ 2^b

namespace Bits
variable {a b u v : ℕ}
theorem refl (j : ℕ) : Bits (2^j) j := le_refl _
theorem weak (h : Bits a u) (hu : u ≤ v) : Bits a v :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hu)
theorem down (h : Bits a u) (ha : b ≤ a) : Bits b u := Nat.le_trans ha h
theorem mul (h : Bits a u) (h' : Bits b v) : Bits (a*b) (u+v) := by
  unfold Bits
  rw [pow_add]
  exact Nat.mul_le_mul h h'
theorem succ (h : Bits a u) : Bits (a+1) (u+1) := by
  unfold Bits at *
  rw [pow_succ]
  have hp := Nat.two_pow_pos u
  omega
theorem pow (h : Bits a u) (n : ℕ) : Bits (a^n) (u*n) := by
  unfold Bits at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _
theorem four (h : Bits a u) (h' : Bits b v) : Bits (4*(a*b)+1) (2+(u+v)+1) :=
  ((refl 2).mul (h.mul h')).succ

theorem prod {ι : Type*} [Fintype ι] {f : ι → ℕ} (h : ∀ i, Bits (f i) u) :
    Bits (∏ i, f i) (u*Fintype.card ι) := by
  unfold Bits
  rw [pow_mul,←Finset.card_univ,←Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => h i)

end Bits

namespace Scale
open Forms

theorem exp_mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h

theorem dilation_bits (s : ℕ) : Bits (dilation s) (4*2^(5*s)) := by
  have h : Bits (dilation s) (4*s*2^(4*s)) :=
    ((Bits.refl (4*s)).pow _).down (Nat.factorial_le_pow _)
  apply h.weak
  rw [show 5*s = s+4*s by omega,pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 Nat.lt_two_pow_self.le)

theorem whole_bits (s : ℕ) : Bits (whole s) (1048582*len s) := by
  apply ((dilation_bits s).mul (Bits.refl (1048578*len s))).weak
  have h : 2^(5*s) ≤ len s := exp_mono (by omega)
  omega

theorem full_bits (j : ℕ) : Bits (whole (j+1)^2) (200000000000*len j) := by
  apply ((whole_bits (j+1)).pow 2).weak
  rw [len_succ]
  omega

theorem place_bits (s : ℕ) (i : Fin (dim s)) : Bits (place s i.val) (16*s+21) := by
  unfold Bits place
  have h := Nat.mul_le_mul_left (powQ s) (show i.val+1 ≤ dim s from i.isLt)
  rw [digits] at h
  rw [pow_add]
  change len s+_ ≤ len s*2097152
  omega

theorem wall_bits (s : ℕ) (i : Fin (dim s)) :
    Bits (Fintype.card (Walls (place s i.val) (cellsN s))) (1616*s+26) := by
  simp only [Walls,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact (((Bits.refl 1).mul ((place_bits s i).succ.mul
    (((Bits.refl 1).mul (Bits.refl (1600*s))).succ))).succ).weak (by omega)

theorem y_bits {j s K : ℕ} (hs : s ≤ j+1) (hk : K ≤ len j) (i : Fin (dim s)) :
    Bits (yBudget K (place s i.val) (cellsN s)) (10000*2^j) := by
  have hK : Bits K (16*j) := hk
  have hw := ((hK.four hK).pow 2).mul (((hK.four hK.succ.succ).pow 2).mul
    ((hK.four (wall_bits s i)).pow 2))
  exact hw.weak (by have h := Nat.lt_two_pow_self (n:=j); omega)

theorem anchor_bits {j K : ℕ} (hk : K ≤ len j) :
    Bits (anchorBudget K) (10000*2^j) := by
  have hK : Bits K (16*j) := hk
  apply (((hK.four hK).pow 2).mul (hK.mul ((hK.four (Bits.refl 3)).pow 2))).weak
  have h := Nat.lt_two_pow_self (n:=j)
  omega

theorem grid_bits {j s : ℕ} (hs : s ≤ j+1) : Bits (gridSize s) (60000*2^(5*j)) := by
  apply ((dilation_bits s).mul (Bits.refl (1600*s))).weak
  have h1 := exp_mono (by omega : 5*s ≤ 5*j+5)
  rw [pow_add] at h1
  have h2 := Nat.lt_two_pow_self (n:=5*j)
  omega

theorem global_bits {j s K : ℕ} (hs : s ≤ j+1) (hk : K ≤ len j) :
    Bits (globalBudget K s) (200000*2^(5*j)) := by
  have hK : Bits K (16*j) := hk
  apply (((hK.four hK).pow 2).mul ((hK.four ((grid_bits hs).mul hK).succ).pow 2)).weak
  have h := Nat.lt_two_pow_self (n:=5*j)
  omega

end Scale
end MultiScale187
end

section
namespace MultiScale187.Scale
open Forms Coding

theorem per_label_bits {j K s d m xs : ℕ} (hs : s ≤ j+1) (hK : K ≤ len j)
    (hd : 1 ≤ d) (hx : Bits xs (m*2^(d*j))) :
    Bits (labelBudget K s xs) ((m+10000)*2*2^((d+1)*j)) := by
  have hY (i : Fin (dim s)) : Bits (yBudget K (place s i.val) (cellsN s)) (10000*2^(d*j)) :=
    (y_bits hs hK i).weak (Nat.mul_le_mul_left _ (exp_mono (Nat.le_mul_of_pos_left _ hd)))
  apply (Bits.prod (fun i => hx.mul (hY i))).weak
  rw [Fintype.card_fin]
  have hm : dim s ≤ 2^j*2 := by rw [←pow_succ]; exact exp_mono hs
  apply (Nat.mul_le_mul_left _ hm).trans
  rw [add_mul d 1,one_mul,pow_add]
  exact le_of_eq (by ring)

theorem live_card (j : ℕ) : Fintype.card (Live j) ≤ j+2 := by
  rw [Fintype.card_coe,Nat.card_Icc]
  omega

theorem ordinary_bits {j K : ℕ} (hk : K ≤ len j) :
    Bits (ordinaryCount j K) (420000*(j+2)*2^(6*j)) := by
  have h (s : Live j) : Bits (labelBudget K s.val (globalBudget K s.val)) (420000*2^(6*j)) :=
    per_label_bits (live_hi s) hk (d:=5) (m:=200000) (by decide) (global_bits (live_hi s) hk)
  apply (Bits.prod h).weak
  exact (Nat.mul_le_mul_left _ (live_card j)).trans (le_of_eq (by ring))

theorem anchored_bits {j K : ℕ} (hk : K ≤ len j) :
    Bits (anchorCount j K) (40000*(j+2)*2^(2*j)) := by
  have h (s : Live j) : Bits (labelBudget K s.val (anchorBudget K)) (40000*2^(2*j)) := by
    apply per_label_bits (live_hi s) hk (d:=1) (m:=10000) (by decide)
    rw [one_mul]
    exact anchor_bits hk
  apply (Bits.prod h).weak
  exact (Nat.mul_le_mul_left _ (live_card j)).trans (le_of_eq (by ring))

theorem band_cap_bits {s j : ℕ} (hs : s ≤ j+1) :
    Bits (bandCap s) (100000000000*2^(15*j)) := by
  have h10 : Bits 10 4 := by unfold Bits; decide
  have hD : Bits (dim s) s := Bits.refl s
  apply (hD.mul ((h10.mul (Bits.refl (powQ s))).pow 2)).succ.weak
  have h1 : powQ s ≤ 2^(15*j+35) := exp_mono (by omega)
  rw [pow_add] at h1
  have h2 := Nat.lt_two_pow_self (n:=15*j)
  omega

theorem per_band_bits {j s : ℕ} (hs : s ≤ j+1) :
    Bits (perBand j s) (3000000000000*2^(15*j)) := by
  unfold perBand
  split
  · have hK : Bits (len j) (16*j) := Bits.refl _
    apply (((hK.four hK).pow 2).mul (hK.succ.mul
      ((hK.four (band_cap_bits hs)).pow 12))).weak
    have h := Nat.lt_two_pow_self (n:=15*j)
    omega
  · rename_i hl
    apply ((whole_bits s).pow 2).weak
    have h : len s ≤ 2^(15*j) := exp_mono (by omega)
    omega

theorem rare_bits (j : ℕ) :
    Bits (rareCount j) (4000000000000*(j+2)*2^(15*j)) := by
  apply ((ordinary_bits (le_refl (len j))).mul
    (Bits.prod (fun s : Live j => per_band_bits (live_hi s)))).weak
  have h1 := Nat.mul_le_mul_left (420000*(j+2)) (exp_mono (by omega : 6*j ≤ 15*j))
  have h2 := Nat.mul_le_mul_left (3000000000000*2^(15*j)) (live_card j)
  apply (Nat.add_le_add h1 h2).trans
  rw [show 420000*(j+2)*2^(15*j)+3000000000000*2^(15*j)*(j+2) =
    3000000420000*(j+2)*2^(15*j) by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem event_bits {j r : ℕ} (hr : r ≤ long j) :
    (r=long j ∧ Bits (eventCount j r) (420000*(j+2)*2^(6*j))) ∨
    (r≠long j ∧ Bits (eventCount j r) (40001*(j+2)*2^(2*j))) := by
  have hk : r ≤ len j := hr.trans (exp_mono (by omega : 8*j ≤ 16*j))
  have hb : Bits r (8*j) := hr
  by_cases h : r=long j
  · exact Or.inl ⟨h,by rw [eventCount,ite_eq_left h]; exact ordinary_bits hk⟩
  · refine Or.inr ⟨h,?_⟩
    rw [eventCount,ite_eq_right h]
    apply (hb.mul (anchored_bits hk)).weak
    have h2 : 8*j ≤ (j+2)*2^(2*j) := by
      have he : 8*j ≤ (j+2)*(2*j+1) := by
        rcases j with _ | _ | j <;> nlinarith
      exact he.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n:=2*j)))
    linarith only [h2]

end MultiScale187.Scale
end

section
namespace MultiScale187.Scale

theorem eventually_square (j : ℕ) (hj : 6 ≤ j) : (j+2)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith

theorem eventual_linear (A : ℕ) : ∃ J, ∀ j ≥ J, A*(j+2) ≤ 2^j := by
  refine ⟨A+6,?_⟩
  intro j hj
  exact (Nat.mul_le_mul_right (j+2) (show A ≤ j+2 by omega)).trans
    (by rw [←pow_two]; exact eventually_square j (by omega))

theorem half_cancel (E t : ℕ) :
    (2:ℝ)^E*(2*(1/2:ℝ)^(E+t+1)) = (1/2:ℝ)^t := by
  rw [pow_succ,pow_add]
  calc
    _ = (2^E*(1/2:ℝ)^E)*(1/2:ℝ)^t := by ring
    _ = _ := by rw [←mul_pow]; norm_num

theorem charge_half {N E k t : ℕ} {c : ℝ} (hc : 0 ≤ c) (hb : Bits N E)
    (he : c^k ≤ (1/2:ℝ)^(E+t+1)) :
    (N:ℝ)*(2*c^k) ≤ (1/2:ℝ)^t := by
  have h1 : (N:ℝ) ≤ (2:ℝ)^E := by exact_mod_cast (show N ≤ 2^E from hb)
  exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans (half_cancel E t).le

theorem exp_cost (C d : ℕ) {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    ∃ J, ∀ j ≥ J, ∀ N k : ℕ, Bits N (C*(j+2)*2^(d*j)) → 2^((d+1)*j) ≤ 2*k →
      (N:ℝ)*(2*c^k) ≤ (1/2:ℝ)^(10*j+1) := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) h1
  obtain ⟨J,hJ⟩ := eventual_linear (2*m*(C+10))
  refine ⟨J,?_⟩
  intro j hj N k hN hk
  let W := C*(j+2)*2^(d*j)+(10*j+1)+1
  have hW : W ≤ (C+10)*(j+2)*2^(d*j) := by
    have h2 : 10*(j+2) ≤ 10*(j+2)*2^(d*j) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    unfold W
    linarith only [h2]
  have hmk : m*W ≤ k := by
    have h2 : 2*(m*W) ≤ 2*k := calc
      _ ≤ 2*(m*((C+10)*(j+2)*2^(d*j))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW)
      _ = 2*m*(C+10)*(j+2)*2^(d*j) := by ring
      _ ≤ 2^j*2^(d*j) := Nat.mul_le_mul_right _ (hJ j hj)
      _ = 2^((d+1)*j) := by rw [←pow_add,add_mul d 1,one_mul,add_comm j]
      _ ≤ _ := hk
    omega
  apply charge_half h0 hN
  calc
    c^k ≤ c^(m*W) := pow_le_pow_of_le_one h0 h1.le hmk
    _ = (c^m)^W := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hm.le W

theorem ordinary_key_charge {q c : ℝ} {C : ℕ} (hq : 0 ≤ q) (hc : 0 ≤ c)
    (h : q*c ≤ (1/2:ℝ)^(2*(C+1))) {j : ℕ}
    (hN : Bits (whole (j+1)^2) (C*len j)) (hj : 0 < j) :
    ((whole (j+1)^2:ℕ):ℝ)*(2*(q*c)^(len j/2)) ≤ (1/2:ℝ)^j := by
  apply charge_half (mul_nonneg hq hc) hN
  calc
    _ ≤ ((1/2:ℝ)^(2*(C+1)))^(len j/2) := pow_le_pow_left₀ (mul_nonneg hq hc) h _
    _ = (1/2:ℝ)^(2*(C+1)*(len j/2)) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      have hlen : 2*(len j/2) = len j := by
        have he : 2 ∣ len j := by
          have hh : 2^1 ∣ 2^(16*j) := Nat.pow_dvd_pow _ (by omega)
          simpa [len] using hh
        exact Nat.mul_div_cancel' he
      rw [mul_comm 2 (C+1),mul_assoc,hlen,add_mul,one_mul]
      have hle : j < len j := lt_of_lt_of_le Nat.lt_two_pow_self (exp_mono (by omega : j ≤ 16*j))
      omega

end MultiScale187.Scale
end

section
namespace MultiScale187.Scale
open Finset Coding

theorem labels_eventually {c : ℝ} (hc : 1 ≤ c) (hc' : 9/10*c < 1) :
    ∃ J, ∀ j ≥ J, labCharge j c ≤ (1/2:ℝ)^j := by
  have hp : 0 < 9/10*c := by linarith
  obtain ⟨J1,h1⟩ := exp_cost 420000 6 hp.le hc'
  obtain ⟨J2,h2⟩ := exp_cost 40001 2 hp.le hc'
  refine ⟨max J1 J2,?_⟩
  intro j hj
  have he (r : ℕ) (hr : r ∈ Ioc (short j) (long j)) :
      (eventCount j r:ℝ)*(2*((9/10:ℝ)*c)^r) ≤ (1/2:ℝ)^(10*j+1) := by
    obtain ⟨hs,hl⟩ := mem_Ioc.mp hr
    rcases event_bits hl with ⟨he,ha⟩ | ⟨_,ha⟩
    · apply h1 j (by omega) _ _ ha
      have h7 : 2^((6+1)*j) ≤ long j := exp_mono (by omega)
      omega
    · apply h2 j (by omega) _ _ ha
      change short j ≤ 2*r
      omega
  unfold labCharge
  calc
    _ ≤ ∑ _r ∈ Ioc (short j) (long j), (1/2:ℝ)^(10*j+1) := sum_le_sum he
    _ = ((Ioc (short j) (long j)).card:ℝ) * (1/2:ℝ)^(10*j+1) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2:ℝ)^(8*j)*(1/2:ℝ)^(8*j+j) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have hh : (Ioc (short j) (long j)).card ≤ 2^(8*j) := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
        exact_mod_cast hh
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by rw [pow_add,←mul_assoc,←mul_pow]; norm_num

theorem keys_eventually {q c p : ℝ} (hq : 0 < q) (hc : 1 ≤ c) (hp : p ≤ 1/2)
    (hcp : (1-p)*c < 1) {C : ℕ} (hcq : q*c ≤ (1/2:ℝ)^(2*(C+1)))
    (hN : ∀ j, Bits (whole (j+1)^2) (C*len j)) :
    ∃ J, ∀ j ≥ J, keyCharge j c p q ≤ 2*(1/2:ℝ)^j := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hp0 : 0 ≤ (1-p)*c := mul_nonneg (by linarith only [hp]) hc0
  obtain ⟨J,hJ⟩ := exp_cost 4000000000000 15 hp0 hcp
  refine ⟨J+1,?_⟩
  intro j hj
  have he : 2^((15+1)*j) ≤ 2*(len j/2) := by
    have h2 : 2 ∣ len j := by
      have h3 : 2^1 ∣ 2^(16*j) := Nat.pow_dvd_pow _ (by omega)
      simpa [len] using h3
    rw [Nat.mul_div_cancel' h2]
    exact le_refl _
  rw [keyCharge,two_mul ((1/2:ℝ)^j)]
  exact add_le_add (ordinary_key_charge hq.le hc0 hcq (hN j) (by omega))
    ((hJ j (by omega) _ _ (rare_bits j) he).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : j ≤ 10*j+1)))

theorem half_tail (J n : ℕ) : (∑ j ∈ Icc J n, (1/2:ℝ)^j) ≤ 2*(1/2:ℝ)^J := by
  by_cases h : J ≤ n
  · have he : Icc J n = Ico J (n+1) := by ext i; simp
    rw [he]
    let f (j : ℕ) := -(2*(1/2:ℝ)^j)
    have hf (j) : (1/2:ℝ)^j = f (j+1)-f j := by unfold f; rw [pow_succ]; ring
    calc
      _ = ∑ j ∈ Ico J (n+1), (f (j+1)-f j) := sum_congr rfl (fun j _ => hf j)
      _ = f (n+1)-f J := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        unfold f
        linarith only [show (0:ℝ) ≤ (1/2:ℝ)^(n+1) by positivity]
  · rw [Icc_eq_empty_of_lt (by omega : n < J),sum_empty]
    positivity

theorem pay_tail (f : ℕ → ℝ) {c : ℝ} (hc : 1 < c)
    (h : ∃ J, ∀ j ≥ J, f j ≤ 2*(1/2:ℝ)^j) :
    ∃ J0, ∀ J ≥ J0, ∀ n, c * ∑ j ∈ Icc J n, f j ≤ c-1 := by
  have hp : 0 < c := by linarith only [hc]
  have hr : 0 < (c-1)/(4*c) := div_pos (sub_pos.mpr hc) (by positivity)
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1/2:ℝ) < 1)
  refine ⟨max A B,?_⟩
  intro J hJ n
  have hb := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show B ≤ J by omega)).trans hB.le
  have hs : (∑ j ∈ Icc J n, f j) ≤ 4*(1/2:ℝ)^J := by
    calc
      _ ≤ ∑ j ∈ Icc J n, 2*(1/2:ℝ)^j := sum_le_sum (fun j hj =>
        hA j ((show A ≤ J by omega).trans (mem_Icc.mp hj).1))
      _ ≤ _ := by rw [←mul_sum]; linarith only [half_tail J n]
  apply (mul_le_mul_of_nonneg_left hs hp.le).trans
  linarith only [(le_div_iff₀ (by positivity : (0:ℝ)<4*c)).mp hb]

end MultiScale187.Scale
end

section
namespace MultiScale187
open Scale Scale.Coding

theorem budget_for (C : ℕ) (hN : ∀ j, Bits (whole (j+1)^2) (C*len j)) : Nonempty Budget := by
  let m := 2*(C+1)+1
  let q := (1/2:ℝ)^m
  let p := q^16
  let c := 1+p/4
  let M := 2^(m*16)-1
  have hp : 0 < p := by unfold p q; positivity
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp' : p ≤ 1/2 := by
    unfold p q
    rw [←pow_mul]
    calc
      _ ≤ (1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold m; omega)
      _ = _ := pow_one _
  have hc : 1 < c := by unfold c; linarith only [hp]
  have hcp : (1-p)*c < 1 := by
    unfold c
    nlinarith only [hp,sq_nonneg p]
  have hcq : q*c ≤ (1/2:ℝ)^(2*(C+1)) := by
    have h2 : c ≤ 2 := by unfold c; linarith only [hp']
    apply (mul_le_mul_of_nonneg_left h2 hq.le).trans
    unfold q m
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hm : p*((M:ℝ)+1) = 1 := by
    have hM : M+1 = 2^(m*16) := Nat.sub_add_cancel (Nat.two_pow_pos _)
    have hM' : (M:ℝ)+1 = 2^(m*16) := by exact_mod_cast hM
    rw [hM']
    unfold p q
    rw [←pow_mul,←mul_pow]
    norm_num
  have h1 : 1 < (101/100:ℝ) := by norm_num
  obtain ⟨A,hA⟩ := labels_eventually h1.le (by norm_num)
  have hA' (j : ℕ) (hj : A ≤ j) : labCharge j (101/100) ≤ 2*(1/2:ℝ)^j :=
    (hA j hj).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨J1,hJ1⟩ := pay_tail _ h1 ⟨A,hA'⟩
  obtain ⟨J2,hJ2⟩ := pay_tail _ hc (keys_eventually hq hc.le hp' hcp hcq hN)
  let J := max 21 (max J1 J2)
  refine ⟨{
    J := J
    hJ := le_max_left _ _
    c1 := 101/100
    c2 := c
    p := p
    q := q
    M := M
    hc1 := h1.le
    hc2 := hc.le
    hp := hp
    hp' := hp'
    hq := hq
    hq' := hq'
    hq16 := rfl
    hm := hm
    hcq := hcq.trans (pow_le_one₀ (by norm_num) (by norm_num))
    hcp := hcp.le
    labels := hJ1 J (by unfold J; omega)
    keys := hJ2 J (by unfold J; omega) }⟩

theorem proved_budget : Nonempty Budget := budget_for 200000000000 full_bits
end MultiScale187
end
