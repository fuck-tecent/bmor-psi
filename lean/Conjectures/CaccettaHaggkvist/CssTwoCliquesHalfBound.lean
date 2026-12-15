import Mathlib
import Conjectures.CaccettaHaggkvist.CycleExtraction
import Conjectures.CaccettaHaggkvist.CssFourFunctionsInequality

noncomputable section
open Finset
open scoped Classical

namespace CliqueGrid

variable {V : Type} [Fintype V]

def nbr (R : V → V → Prop) (S : Finset V) : Finset V :=
  univ.filter (fun y => ∃ x ∈ S, R x y)

lemma nbr_iff (R : V → V → Prop) (S : Finset V) (y : V) :
    y ∈ nbr R S ↔ ∃ x ∈ S, R x y := by simp [nbr]

lemma matching [DecidableEq V] (R : V → V → Prop) :
    ∃ (S U : Finset V) (f : V → V), Set.InjOn f U ∧
    (∀ x ∈ U, R x (f x)) ∧ (univ \ S).card + (nbr R S).card ≤ U.card := by
  obtain ⟨S,_,hmax⟩ := exists_max_image (univ : Finset (Finset V))
    (fun s => (s.card : ℤ) - (nbr R s).card) univ_nonempty
  let d := S.card - (nbr R S).card
  let t := fun x : V => (nbr R {x}).disjSum (univ : Finset (Fin d))
  have hall : ∀ A : Finset V, A.card ≤ (A.biUnion t).card := by
    intro A
    by_cases ha : A.Nonempty
    · have sub : (nbr R A).disjSum (univ : Finset (Fin d)) ⊆ A.biUnion t := by
        rintro (y|z) hy
        · rcases (mem_filter.mp (inl_mem_disjSum.mp hy)).2 with ⟨x,hx,hxy⟩
          exact mem_biUnion.mpr ⟨x,hx,inl_mem_disjSum.mpr
            (mem_filter.mpr ⟨mem_univ _,x,mem_singleton_self _,hxy⟩)⟩
        · obtain ⟨x,hx⟩ := ha
          exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (mem_univ _)⟩
      refine le_trans ?_ (card_le_card sub)
      rw [card_disjSum,card_univ,Fintype.card_fin]
      have := hmax A (mem_univ _)
      unfold d
      omega
    · simp [not_nonempty_iff_eq_empty.mp ha]
  obtain ⟨g,hg,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let f := fun x : V => Sum.elim id (fun _ => x) (g x)
  let U := univ.filter fun x => g x = Sum.inl (f x)
  have hu (x : V) (hx : x ∈ U) : g x = Sum.inl (f x) := (mem_filter.mp hx).2
  refine ⟨S,U,f,?_,?_,?_⟩
  · intro x hx y hy e
    exact hg ((hu x hx).trans ((congrArg Sum.inl e).trans (hu y hy).symm))
  · intro x hx
    have hh := he x
    rw [hu x hx] at hh
    have := inl_mem_disjSum.mp hh
    simpa [nbr] using this
  · have sub : (univ \ U).image g ⊆ (univ : Finset (Fin d)).map
        (Function.Embedding.inr : Fin d ↪ V ⊕ Fin d) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      cases h : g x with
      | inl y =>
        exact ((mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,by simp [f,h]⟩)).elim
      | inr y => exact mem_map.mpr ⟨y,mem_univ _,rfl⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ hg, card_map, card_univ, Fintype.card_fin,
      card_sdiff_of_subset (subset_univ _)] at le
    have h := hmax ∅ (mem_univ _)
    simp [nbr] at h
    have hsz : (nbr R S).card ≤ S.card := by simpa [nbr] using h
    rw [card_sdiff_of_subset (subset_univ _)]
    unfold d at le
    have := card_le_card (subset_univ S)
    omega

omit [Fintype V] in
lemma hallPair [DecidableEq V] (U : Finset V) (f : V → V)
    (X Y : Finset V) (h : U.card < (X ∩ U).card + (Y ∩ U.image f).card) :
    ∃ x ∈ U, x ∈ X ∧ f x ∈ Y := by
  by_contra! hn
  have sub : Y ∩ U.image f ⊆ (U \ (X ∩ U)).image f := by
    intro y hy
    obtain ⟨hy,hf'⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf'
    exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,fun a => hn x hx (mem_inter.mp a).1 hy⟩,rfl⟩
  have le := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset inter_subset_right] at le
  have := card_le_card (inter_subset_right (s₁ := X) (s₂ := U))
  omega

variable [Nonempty V]
abbrev Box (V : Type) := V × V

lemma square (e : V ≃ Fin (Fintype.card V)) (U : Finset (Box V))
    (f : Box V → Box V) (hf : Set.InjOn f U) (C D : Finset (Box V))
    (hp : ∀ x ∈ U, e x.1 < e (f x).1 ∧ e x.2 < e (f x).2)
    (hm : ∀ x ∈ U, ∀ y ∈ U.image f, e x.1 < e y.1 → e x.2 < e y.2 →
      (y.1,x.2) ∈ C ∧ (x.1,y.2) ∈ D) :
    2 * U.card ≤ C.card + D.card := by
  let n := Fintype.card V
  let E := e.prodCongr e
  let w (A : Finset (Box V)) (z : Fin n × Fin n) : ℚ := if E.symm z ∈ A then 1 else 0
  have hw (A : Finset (Box V)) (Z : Finset (Fin n × Fin n)) :
      (∑ z ∈ Z, w A z) = ((Z.image E.symm ∩ A).card : ℚ) := by
    have eq : (Z.image E.symm ∩ A) = (Z.filter fun z => E.symm z ∈ A).image E.symm := by
      ext a
      simp only [mem_inter,mem_image,mem_filter]
      constructor
      · rintro ⟨⟨z,hz,rfl⟩,h⟩
        exact ⟨z,⟨hz,h⟩,rfl⟩
      · rintro ⟨z,⟨hz,h⟩,rfl⟩
        exact ⟨⟨z,hz,rfl⟩,h⟩
    rw [eq,card_image_of_injective _ E.symm.injective]
    simp [w]
    congr 1
  have hu (A : Finset (Box V)) : ∑ z, w A z = (A.card : ℚ) := by
    have him : (univ.image E.symm) = univ := by
      ext x
      exact iff_of_true (mem_image.mpr ⟨E x,mem_univ _,E.symm_apply_apply _⟩) (mem_univ _)
    rw [hw,him,univ_inter]
  have nn (A : Finset (Box V)) (z) : 0 ≤ w A z := by unfold w; split <;> norm_num
  have bound : (U.card:ℚ) * U.card ≤ (C.card:ℚ) * D.card := by
    have h := Conjectures.CaccettaHaggkvist.CssFourFunctionsInequality n n
      Fintype.card_pos Fintype.card_pos (w U) (w (U.image f)) (w C) (w D)
      (nn _) (nn _) (nn _) (nn _)
    suffices (∑ z, w U z) * (∑ z, w (U.image f) z) ≤ (∑ z, w C z) * (∑ z, w D z) by
      simpa only [hu,card_image_of_injOn hf] using this
    refine h ?_ ?_ ?_
    · intro i i' j j' hi hj
      by_cases hx : E.symm (i,j) ∈ U
      · by_cases hy : E.symm (i',j') ∈ U.image f
        · obtain ⟨hc,hd⟩ := hm _ hx _ hy
            (by change e (e.symm i) < e (e.symm i'); simpa using hi)
            (by change e (e.symm j) < e (e.symm j'); simpa using hj)
          change E.symm (i',j) ∈ C at hc
          change E.symm (i,j') ∈ D at hd
          simp [w,hx,hy,hc,hd]
        · rw [show w _ (i',j') = 0 from ite_eq_right hy, mul_zero]
          exact mul_nonneg (nn _ _) (nn _ _)
      · rw [show w _ (i,j) = 0 from ite_eq_right hx, zero_mul]
        exact mul_nonneg (nn _ _) (nn _ _)
    · simp only [hu,card_image_of_injOn hf]
    · intro X Y hxy
      dsimp only at hxy
      rw [hu,hw,hw] at hxy
      obtain ⟨x,hx,hxx,hyy⟩ := hallPair U f (X.image E.symm) (Y.image E.symm)
        (by exact_mod_cast hxy)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hxx
      obtain ⟨j,hj,he⟩ := mem_image.mp hyy
      have hh := hp _ hx
      rw [← he] at hh
      refine ⟨i,hi,j,hj,?_⟩
      change e (e.symm i.1) < e (e.symm j.1) ∧ e (e.symm i.2) < e (e.symm j.2) at hh
      simpa only [Equiv.apply_symm_apply,Fin.lt_def] using hh
  have hr : 2 * (U.card:ℚ) ≤ C.card + D.card := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [bound,sq_nonneg ((C.card:ℚ)-D.card)]
  exact_mod_cast hr

omit [Nonempty V] in
lemma numbering (R : V → V → Prop) (ir : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (tot : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ x y, R x y ↔ e x < e y := by
  let P (x : V) := univ.filter (fun y => R y x)
  have hx (x) : x ∉ P x := fun h => ir x (mem_filter.mp h).2
  let r (x : V) : Fin (Fintype.card V) := ⟨(P x).card, by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => hx x (h (mem_univ _))⟩⟩
  have mono (x y) (h : R x y) : r x < r y := by
    apply card_lt_card
    exact ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,tr z x y (mem_filter.mp hz).2 h⟩,
      fun k => hx x (k (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have inj : Function.Injective r := by
    intro x y h
    by_contra hne
    exact (tot x y hne).elim (fun k => (mono _ _ k).ne h) (fun k => (mono _ _ k).ne h.symm)
  have bij : Function.Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨inj,by simp⟩
  refine ⟨Equiv.ofBijective r bij,fun x y => ⟨mono x y,fun h => ?_⟩⟩
  change r x < r y at h
  exact (tot x y (fun e => h.ne (congrArg r e))).resolve_right
    (fun k => (mono _ _ k).not_ge h.le)

def Cycle (A : V → V → Prop) (m : ℕ) :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨Nat.mod (i.val + 1) m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def Walk (A : V → V → Prop) (m : ℕ) (u v : V) :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))

omit [Fintype V] [Nonempty V] in
lemma ascend (A : V → V → Prop) (r : V → ℕ) (h : ∀ x y, A x y → r x < r y) :
    ∀ v m, 0 < m → ¬ Walk A m v v := by
  rintro v m hm ⟨f,h0,hm',hf⟩
  have aux (i : ℕ) (hi : i ≤ m) : r (f 0) + i ≤ r (f i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have := h _ _ (hf i hi)
      specialize ih (by omega)
      omega
  have := aux m le_rfl
  rw [h0,hm'] at this
  omega

omit [Nonempty V] in
lemma merge (B : V → V → Prop) (e : V ≃ Fin (Fintype.card V)) (L : V → Prop)
    (hl : ∀ x y, L x → L y → B x y → e x < e y)
    (hr : ∀ x y, ¬ L x → ¬ L y → B x y → e y < e x)
    (hc : ∀ x y v w, L x → ¬ L y → L v → ¬ L w →
        B y x → B v w → e x ≤ e v → e w < e y) :
    ∀ v m, 0 < m → ¬ Walk B m v v := by
  let n := Fintype.card V
  let T := fun v => univ.filter (fun y => ¬ L y ∧ ∃ x, L x ∧ B y x ∧ e x ≤ e v)
  let t := fun y => n - (e y).val
  let k := fun v => (T v).sup t
  let r := fun v => if L v then (n+1) * k v + ((e v).val+1) else (n+1) * t v
  apply ascend B r
  intro v w hvw
  have ev : (e v).val < n := (e v).isLt
  have ew : (e w).val < n := (e w).isLt
  unfold r
  by_cases hv : L v <;> by_cases hw : L w
  · rw [ite_eq_left hv, ite_eq_left hw]
    have hk : k v ≤ k w := by
      apply Finset.sup_mono
      intro y hy
      obtain ⟨hn,x,hx,hb,he⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,hn,x,hx,hb,he.trans (hl _ _ hv hw hvw).le⟩
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hk)
      (Nat.succ_lt_succ (hl _ _ hv hw hvw))
  · rw [ite_eq_left hv, ite_eq_right hw]
    have hk : k v ≤ t w - 1 := by
      apply Finset.sup_le
      intro y hy
      obtain ⟨hn,x,hx,hb,he⟩ := (mem_filter.mp hy).2
      have h : (e w).val < (e y).val := hc _ _ _ _ hx hn hv hw hb hvw he
      unfold t
      omega
    have hpos : 0 < t w := Nat.sub_pos_of_lt ew
    have ha := Nat.mul_le_mul_left (n+1) (show k v + 1 ≤ t w by omega)
    rw [Nat.mul_add,Nat.mul_one] at ha
    omega
  · rw [ite_eq_right hv, ite_eq_left hw]
    have hk : t v ≤ k w := Finset.le_sup (f := t)
      (show v ∈ T w from mem_filter.mpr ⟨mem_univ _,hv,w,hw,hvw,le_rfl⟩)
    have := Nat.mul_le_mul_left (n+1) hk
    omega
  · rw [ite_eq_right hv, ite_eq_right hw]
    have h : (e w).val < (e v).val := hr _ _ hv hw hvw
    exact Nat.mul_lt_mul_of_pos_left (show t v < t w by unfold t; omega) (by omega)

def arcs (A : V → V → Prop) := univ.filter (fun p : Box V => A p.1 p.2)

def holes (A : V → V → Prop) :=
  univ.filter (fun p : Box V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)

def feedback (A : V → V → Prop) (F : Finset (Box V)) :=
  F ⊆ arcs A ∧ ∀ v m, 0 < m → ¬ Walk (fun x y => A x y ∧ (x,y) ∉ F) m v v

lemma short (A : V → V → Prop) (ir : ∀ v, ¬ A v v) (h2 : ¬ Cycle A 2)
    (h3 : ¬ Cycle A 3) :
    (∀ x y, A x y → ¬ A y x) ∧ (∀ x y z, A x y → A y z → ¬ A z x) := by
  have avoid : ∀ v m, 0 < m → m ≤ 3 → ¬ Walk A m v v := by
    apply ((Conjectures.CaccettaHaggkvist.CycleExtraction 3 V A ir).1).mpr
    intro m lo hi
    interval_cases m
    · exact h2
    · exact h3
  constructor
  · intro x y h k
    apply avoid x 2 (by decide) (by decide)
    refine ⟨fun i => if i = 1 then y else x,rfl,rfl,?_⟩
    intro i hi
    interval_cases i <;> simp [h,k]
  · intro x y z h k g
    apply avoid x 3 (by decide) le_rfl
    refine ⟨fun i => if i = 1 then y else if i = 2 then z else x,rfl,rfl,?_⟩
    intro i hi
    interval_cases i <;> simp [h,k,g]

omit [Nonempty V] in
lemma arrange (A : V → V → Prop) (L : V → Prop)
    (ir : ∀ x, ¬ A x x)
    (asym : ∀ x y, A x y → ¬ A y x)
    (tri : ∀ x y z, A x y → A y z → ¬ A z x)
    (tot : ∀ x y, (L x ↔ L y) → x ≠ y → A x y ∨ A y x) :
    ∃ e : V ≃ Fin (Fintype.card V),
      (∀ x y, L x → L y → (A x y ↔ e x < e y)) ∧
      (∀ x y, ¬ L x → ¬ L y → (A x y ↔ e y < e x)) := by
  let R := fun x y => if L x then ¬ L y ∨ A x y else ¬ L y ∧ A y x
  have t (x y z : V) (he : L x ↔ L z) (a : A x y) (b : A y z) : A x z := by
    have ne : x ≠ z := by rintro rfl; exact asym _ _ a b
    exact (tot _ _ he ne).resolve_right (tri _ _ _ a b)
  have tr (x y z : V) (a : R x y) (b : R y z) : R x z := by
    by_cases hx : L x <;> by_cases hy : L y <;> by_cases hz : L z <;>
      simp [R,hx,hy,hz] at a b ⊢
    · exact t _ _ _ (by simp [hx,hz]) a b
    · exact t _ _ _ (by simp [hx,hz]) b a
  have total (x y : V) (hne : x ≠ y) : R x y ∨ R y x := by
    by_cases hx : L x <;> by_cases hy : L y <;> simp [R,hx,hy]
    · exact tot _ _ (by simp [hx,hy]) hne
    · exact (tot _ _ (by simp [hx,hy]) hne).symm
  obtain ⟨e,h⟩ := numbering R (fun x => by by_cases hx : L x <;> simp [R,hx,ir]) tr total
  refine ⟨e,?_,?_⟩
  · intro x y hx hy
    simpa [R,hx,hy] using h x y
  · intro x y hx hy
    simpa [R,hx,hy] using h y x

lemma upper (A : V → V → Prop) (ir : ∀ v, ¬ A v v) (h2 : ¬ Cycle A 2)
    (h3 : ¬ Cycle A 3) (L : V → Prop)
    (tot : ∀ x y, (L x ↔ L y) → x ≠ y → A x y ∨ A y x) :
    ∃ F : Finset (Box V), feedback A F ∧ 4 * F.card ≤ (holes A).card := by
  obtain ⟨asym,tri⟩ := short A ir h2 h3
  obtain ⟨e,hl,hr⟩ := arrange A L ir asym tri tot
  let a := fun p : Box V => L p.1 ∧ ¬ L p.2 ∧ A p.2 p.1
  let b := fun p : Box V => L p.1 ∧ ¬ L p.2 ∧ A p.1 p.2
  let R := fun p q : Box V => a p ∧ b q ∧ e p.1 < e q.1 ∧ e p.2 < e q.2
  let Z := (holes A).filter fun p => L p.1 ∧ ¬ L p.2
  let high := fun p : Box V => ∃ w, ¬ L w ∧ e p.2 < e w ∧ A p.1 w
  let C := Z.filter high
  let D := Z.filter fun p => ¬ high p
  obtain ⟨S,U,f,hin,hf,hcard⟩ := matching R
  have hh (x y) (hx : L x) (hy : ¬ L y) (h : ¬ A x y) (g : ¬ A y x) : (x,y) ∈ Z :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun eq => hy ((congrArg L (show x = y from eq)).mp hx),h,g⟩,hx,hy⟩
  have sq : 2 * U.card ≤ C.card + D.card := by
    refine square e U f hin C D (fun p hp => (hf p hp).2.2) ?_
    rintro ⟨x,y⟩ hx ⟨v,w⟩ hy h1 h2'
    obtain ⟨lx,ny,yx⟩ := (hf _ hx).1
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hy
    have hv : b (v,w) := hz' ▸ (hf _ hz).2.1
    obtain ⟨lv,nw,vw⟩ := hv
    have xv := (hl _ _ lx lv).mpr h1
    have wy := (hr _ _ nw ny).mpr h2'
    refine ⟨mem_filter.mpr ⟨hh v y lv ny (tri _ _ _ yx xv) (tri _ _ _ vw wy),w,nw,h2',vw⟩,
      mem_filter.mpr ⟨hh x w lx nw (tri _ _ _ wy yx) (tri _ _ _ xv vw),?_⟩⟩
    rintro ⟨r,nr,hwr,xr⟩
    exact tri _ _ _ yx xr ((hr _ _ nr ny).mpr (lt_trans h2' hwr))
  have bound : 2 * Z.card ≤ (holes A).card := by
    have dis : Disjoint Z (Z.image Prod.swap) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
      exact (mem_filter.mp hq).2.2 (mem_filter.mp hp).2.1
    have sub : Z ∪ Z.image Prod.swap ⊆ holes A := by
      intro p hp
      rcases mem_union.mp hp with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨ne,h,g⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
        exact mem_filter.mpr ⟨mem_univ _,Ne.symm ne,g,h⟩
    have h := card_le_card sub
    rw [card_union_of_disjoint dis,card_image_of_injective _ (show Function.Injective (Prod.swap : Box V → Box V) from (Equiv.prodComm V V).injective)] at h
    omega
  let P := (univ \ S).filter a
  let Q := nbr R S
  let F := P.image Prod.swap ∪ Q
  have hq (q) (hq : q ∈ Q) : b q := by
    obtain ⟨p,_,h⟩ := (nbr_iff R S q).mp hq
    exact h.2.1
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨q,hq',rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq').2.2.2⟩
    · exact mem_filter.mpr ⟨mem_univ _,(hq p h).2.2⟩
  · refine merge _ e L (fun x y hx hy h => (hl x y hx hy).mp h.1)
      (fun x y hx hy h => (hr x y hx hy).mp h.1) ?_
    rintro x y v w lx ny lv nw ⟨yx,hx⟩ ⟨vw,hw⟩ he
    by_contra! hw'
    have p : a (x,y) := ⟨lx,ny,yx⟩
    have mem : (x,y) ∈ S := by
      by_contra h
      exact hx (mem_union_left _ (mem_image.mpr
        ⟨(x,y),mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,p⟩,rfl⟩))
    rcases he.eq_or_lt with h|h
    · obtain rfl := e.injective h
      rcases hw'.eq_or_lt with j|j
      · obtain rfl := e.injective j
        exact asym _ _ yx vw
      exact tri _ _ _ yx vw ((hr _ _ nw ny).mpr j)
    rcases hw'.eq_or_lt with j|j
    · obtain rfl := e.injective j
      exact tri _ _ _ yx ((hl _ _ lx lv).mpr h) vw
    exact hw (mem_union_right _ (show (v,w) ∈ Q from (nbr_iff R S _).mpr
      ⟨(x,y),mem,p,⟨lv,nw,vw⟩,h,j⟩))
  · have hF : F.card ≤ P.card + Q.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have hP : P.card ≤ (univ \ S).card := card_filter_le _ _
    have hCD : C.card + D.card = Z.card := card_filter_add_card_filter_not _
    unfold Q at hF
    omega

def cover (A : V → V → Prop) :=
  ∃ K J : Finset V,
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → A x y ∨ A y x) ∧
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y → A x y ∨ A y x) ∧ ∀ x, x ∈ K ∨ x ∈ J

lemma upperCover (A : V → V → Prop) (ir : ∀ v, ¬ A v v) (h2 : ¬ Cycle A 2)
    (h3 : ¬ Cycle A 3) (hc : cover A) :
    ∃ F : Finset (Box V), feedback A F ∧ 4 * F.card ≤ (holes A).card := by
  obtain ⟨K,J,hk,hj,h⟩ := hc
  apply upper A ir h2 h3 (fun x => x ∈ K)
  intro x y he hne
  by_cases hx : x ∈ K
  · exact hk _ hx _ (he.mp hx) hne
  exact hj _ ((h x).resolve_left hx) _ ((h y).resolve_left (mt he.mpr hx)) hne

def opp (i : Fin 4) : Fin 4 :=
  if hi : i.val < 2 then ⟨i.val+2,by omega⟩ else ⟨i.val-2,by omega⟩

def link {m : ℕ} (x y : Fin 4 × Fin m) : Prop :=
  (x.1.val = y.1.val ∧ x.2.val < y.2.val) ∨ x.1.val + 1 = y.1.val ∨
    (x.1.val = 3 ∧ y.1.val = 0)

lemma missing {m : ℕ} (x y : Fin 4 × Fin m) :
    (x ≠ y ∧ ¬ link x y ∧ ¬ link y x) ↔ y.1 = opp x.1 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  simp only [link,Prod.mk.injEq,ne_eq,opp]
  split <;> simp only [Fin.ext_iff] <;> omega

omit [Nonempty V] in
lemma exactHoles {m : ℕ} (e : V ≃ Fin 4 × Fin m) :
    (holes (fun x y => link (e x) (e y))).card = 4 * m * m := by
  let g (p : V × Fin m) := (p.1,e.symm (opp (e p.1).1,p.2))
  have inj : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp [g] at h
    exact Prod.ext h.1 h.2.2
  have he : holes (fun x y => link (e x) (e y)) = univ.image g := by
    ext ⟨x,y⟩
    have hne : x ≠ y ↔ e x ≠ e y := not_congr e.injective.eq_iff.symm
    simp only [holes,mem_filter,mem_univ,true_and,hne,missing]
    constructor
    · intro h
      refine mem_image.mpr ⟨(x,(e y).2),mem_univ _,?_⟩
      simp [g,← h]
    · intro h
      obtain ⟨⟨z,j⟩,_,hk⟩ := mem_image.mp h
      change (z,e.symm (opp (e z).1,j)) = (x,y) at hk
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hk
      simp
  rw [he,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_congr e]
  simp

omit [Nonempty V] in
lemma forced {m : ℕ} (e : V ≃ Fin 4 × Fin m) (F : Finset (Box V))
    (h : feedback (fun x y => link (e x) (e y)) F) : m * m ≤ F.card := by
  let label (p : Box V) :=
    if (e p.1).1.val = 0 ∨ (e p.1).1.val = 2 then ((e p.1).2,(e p.2).2)
    else ((e p.2).2,(e p.1).2)
  have sub : (univ : Finset (Fin m × Fin m)) ⊆ F.image label := by
    rintro ⟨i,j⟩ _
    by_contra hn
    let a := e.symm (0,i)
    let b := e.symm (1,j)
    let c := e.symm (2,i)
    let d := e.symm (3,j)
    have miss (u v) (he : label (u,v) = (i,j)) : (u,v) ∉ F :=
      fun ht => hn (mem_image.mpr ⟨_,ht,he⟩)
    apply h.2 a 4 (by decide)
    refine ⟨fun k => if k = 1 then b else if k = 2 then c else if k = 3 then d else a,
      rfl,rfl,?_⟩
    intro k hk
    interval_cases k <;> constructor
    · change link (e a) (e b)
      simp [a,b,link]
    · exact miss a b (by simp [label,a,b])
    · change link (e b) (e c)
      simp [b,c,link]
    · exact miss b c (by simp [label,b,c])
    · change link (e c) (e d)
      simp [c,d,link]
    · exact miss c d (by simp [label,c,d])
    · change link (e d) (e a)
      simp [d,a,link]
    · exact miss d a (by simp [label,d,a])
  simpa using (card_le_card sub).trans card_image_le

omit [Nonempty V] in
lemma exampleFour {m : ℕ} (e : V ≃ Fin 4 × Fin m) :
    ∃ A : V → V → Prop, (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ cover A ∧
      (holes A).card = 4 * m * m ∧ ∀ F, feedback A F → m * m ≤ F.card := by
  let A := fun x y => link (e x) (e y)
  refine ⟨A,?_,?_,?_,?_,exactHoles e,forced e⟩
  · intro i
    unfold A link
    omega
  · rintro ⟨f,_,s⟩
    have a : A (f 0) (f 1) := s 0
    have b : A (f 1) (f 0) := s 1
    unfold A link at a b
    omega
  · rintro ⟨f,_,s⟩
    have a : A (f 0) (f 1) := s 0
    have b : A (f 1) (f 2) := s 1
    have c : A (f 2) (f 0) := s 2
    unfold A link at a b c
    omega
  · let L := fun x => (e x).1.val < 2
    have adj (x y : V) (hn : x ≠ y) (he : L x ↔ L y) : A x y ∨ A y x := by
      by_contra! h
      have hc := (missing (e x) (e y)).mp ⟨fun eq => hn (e.injective eq),h.1,h.2⟩
      unfold L at he
      unfold opp at hc
      rw [Fin.ext_iff] at hc
      split at hc <;> dsimp only at hc <;> omega
    refine ⟨univ.filter L,univ.filter (fun x => ¬ L x),?_,?_,?_⟩
    · intro x hx y hy hn
      exact adj x y hn (iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    · intro x hx y hy hn
      exact adj x y hn (iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    · intro x
      simp only [mem_filter,mem_univ,true_and]
      exact em _

end CliqueGrid

open CliqueGrid

theorem Conjectures.CaccettaHaggkvist.CssTwoCliquesHalfBound : (
by
  classical
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
        ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A m =>
        ∃ f : Fin m → V, Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A =>
        (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
      let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
        F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      let IsClique : Rel → Finset V → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let TwoCliques : Rel → Prop := fun A =>
        ∃ K1 K2 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ ∀ v : V, v ∈ K1 ∨ v ∈ K2
      ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 → TwoCliques A →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A) ∧
    (∀ m : ℕ, 1 ≤ m →
      let Rel : Type := Fin (4 * m) → Fin (4 * m) → Prop
      let Walk : Rel → ℕ → Fin (4 * m) → Fin (4 * m) → Prop := fun A k u v =>
        ∃ f : ℕ → Fin (4 * m), f 0 = u ∧ f k = v ∧ ∀ i < k, A (f i) (f (i + 1))
      let Cycle : Rel → ℕ → Prop := fun A k =>
        ∃ f : Fin k → Fin (4 * m), Function.Injective f ∧
          ∀ i, A (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Arcs : Rel → Finset (Fin (4 * m) × Fin (4 * m)) := fun A =>
        Finset.univ.filter (fun p => A p.1 p.2)
      let NonEdges : Rel → ℕ := fun A =>
        (Finset.univ.filter (fun p : Fin (4 * m) × Fin (4 * m) =>
          p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
      let Acyclic : Rel → Prop := fun B => ∀ v k, 0 < k → ¬ Walk B k v v
      let FeedbackSet : Rel → Finset (Fin (4 * m) × Fin (4 * m)) → Prop := fun A F =>
        F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
      let IsClique : Rel → Finset (Fin (4 * m)) → Prop := fun A K =>
        ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
      let TwoCliques : Rel → Prop := fun A =>
        ∃ K1 K2 : Finset (Fin (4 * m)), IsClique A K1 ∧ IsClique A K2 ∧
          ∀ v : Fin (4 * m), v ∈ K1 ∨ v ∈ K2
      ∃ A : Rel, (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ TwoCliques A ∧
        NonEdges A = 4 * m * m ∧ ∀ F, FeedbackSet A F → m * m ≤ F.card)
) := by
  classical
  constructor
  · intro V _ _
    exact upperCover
  · intro m _
    obtain ⟨A,h0,h2,h3,hc,he,hf⟩ :=
      exampleFour (finProdFinEquiv.symm : Fin (4*m) ≃ Fin 4 × Fin m)
    exact ⟨A,h0,h2,h3,hc,by
      refine Eq.trans ?_ he
      apply congrArg Finset.card
      ext p
      simp [holes],hf⟩
