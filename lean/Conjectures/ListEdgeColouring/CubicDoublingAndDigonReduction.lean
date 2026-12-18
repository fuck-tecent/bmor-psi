import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
open scoped Classical
noncomputable section
namespace Seven
variable {V E : Type} (g : E → Sym2 V) (S : Finset E)
def P (c : E → ℕ) := ∀ e ∈ S, ∀ f ∈ S, (e ≠ f ∧ ∃ v, v ∈ g e ∧ v ∈ g f) → c e ≠ c f
def Sol (L : E → Finset ℕ) := ∃ c, P g S c ∧ ∀ e ∈ S, c e ∈ L e
def A := S.biUnion fun e => (g e).toFinset
def B (v : V) := S.filter fun e => v ∈ g e
def Cut (W : Finset V) := S.filter fun e => (∃ u ∈ W, u ∈ g e) ∧ ∃ v, v ∉ W ∧ v ∈ g e
def D (L : E → Finset ℕ) := ∀ e ∈ S, ∀ f ∈ S, e ≠ f → g e = g f → L e = L f
def Conn := S.Nonempty ∧ ∀ W ⊆ A g S, W.Nonempty → W ≠ A g S → (Cut g S W).Nonempty
def Core := ∀ (V E : Type) [Fintype E] (g : E → Sym2 V), (∀ e, ¬ (g e).IsDiag) →
  ∀ (S : Finset E) (L : E → Finset ℕ), Conn g S → (∀ W ⊆ A g S, (Cut g S W).card ≠ 1) →
  (S.Nonempty ∧ ∀ v ∈ A g S, (B g S v).card = 3) → (∃ c, P g S c ∧ (S.image c).card ≤ 3) →
  (∀ e ∈ S, (L e).card = 3) → D g S L → Sol g S L
@[simp] lemma act {v : V} : v ∈ A g S ↔ ∃ e ∈ S, v ∈ g e := by simp [A]
lemma inj {c} (p : P g S c) (v : V) : Set.InjOn c ↑(B g S v) := by
  intro e he f hf h
  obtain ⟨a,b⟩ := mem_filter.mp he
  obtain ⟨d,i⟩ := mem_filter.mp hf
  exact by_contra fun n => p e a f d ⟨n,v,b,i⟩ h
variable {g S} {c : E → ℕ} {K : Finset ℕ}
def Full (g : E → Sym2 V) (S : Finset E) (c : E → ℕ) (K : Finset ℕ) :=
  ∀ v ∈ A g S, (B g S v).image c = K
lemma bridge (loop : ∀ e, ¬ (g e).IsDiag) (p : P g S c) (full : Full g S c K)
    (k : K.card = 3) (W : Finset V) (hw : W ⊆ A g S) : (Cut g S W).card ≠ 1 := by
  intro one
  obtain ⟨e,he⟩ := card_eq_one.mp one
  have em : e ∈ Cut g S W := he.symm ▸ mem_singleton_self e
  obtain ⟨es,⟨u,uw,ue⟩,v,vw,ve⟩ := mem_filter.mp em
  have count (i : ℕ) (hi : i ∈ K) : ∃ n : ℕ, W.card = n * 2 + if c e = i then 1 else 0 := by
    let T := S.filter fun f => c f = i ∧ ∃ x ∈ W, x ∈ g f
    let F := fun f => (g f).toFinset ∩ W
    have eq : W = T.biUnion F := by
      ext x
      constructor
      · intro hx
        obtain ⟨f,hf,rfl⟩ := mem_image.mp ((full x (hw hx)).symm ▸ hi : i ∈ (B g S x).image c)
        obtain ⟨fs,xf⟩ := mem_filter.mp hf
        exact mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨fs,rfl,x,hx,xf⟩,mem_inter.mpr ⟨by simpa using xf,hx⟩⟩
      · intro hx
        obtain ⟨f,_,h⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp h).2
    have dis : Set.PairwiseDisjoint ↑T F := by
      intro a ha b hb ab
      obtain ⟨as',ai,_⟩ := mem_filter.mp ha
      obtain ⟨bs,bi,_⟩ := mem_filter.mp hb
      apply disjoint_left.mpr
      intro x xa xb
      exact p a as' b bs ⟨ab,x,by simpa using (mem_inter.mp xa).1,by simpa using (mem_inter.mp xb).1⟩ (ai.trans bi.symm)
    have rest : ∑ f ∈ T.erase e, (F f).card = (T.erase e).card * 2 := by
      calc
        _ = ∑ _f ∈ T.erase e, 2 := by
          apply sum_congr rfl
          intro f hf
          obtain ⟨ne,ft⟩ := mem_erase.mp hf
          obtain ⟨fs,_,hit⟩ := mem_filter.mp ft
          have sub : (g f).toFinset ⊆ W := by
            intro x hx
            by_contra hn
            have m : f ∈ Cut g S W := mem_filter.mpr ⟨fs,hit,x,hn,by simpa using hx⟩
            rw [he] at m
            exact ne (mem_singleton.mp m)
          exact (congrArg Finset.card (inter_eq_left.mpr sub)).trans ((g f).card_toFinset_of_not_isDiag (loop f))
        _ = _ := by simp
    refine ⟨(T.erase e).card, ?_⟩
    rw [eq,card_biUnion dis,← rest]
    split
    next h =>
      have et : e ∈ T := mem_filter.mpr ⟨es,h,u,uw,ue⟩
      have l : (F e).card < 2 := by
        rw [← (g e).card_toFinset_of_not_isDiag (loop e)]
        exact card_lt_card ⟨inter_subset_left,fun sub => vw (mem_inter.mp (sub (show v ∈ (g e).toFinset by simpa using ve))).2⟩
      have r : 0 < (F e).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨by simpa using ue,uw⟩⟩
      rw [← sum_erase_add _ _ et,show (F e).card = 1 by omega]
    next h =>
      have et : e ∉ T := fun m => h (mem_filter.mp m).2.1
      rw [erase_eq_of_notMem et,Nat.add_zero]
  have ce : c e ∈ K := (full u (hw uw)) ▸ mem_image_of_mem c (mem_filter.mpr ⟨es,ue⟩ : e ∈ B g S u)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (K.erase (c e)).card by rw [card_erase_of_mem ce,k]; decide)
  obtain ⟨a,ha⟩ := count (c e) ce
  obtain ⟨b,hb⟩ := count i (mem_erase.mp hi).2
  rw [ite_eq_left rfl] at ha
  rw [ite_eq_right (mem_erase.mp hi).1.symm] at hb
  omega


variable {L : E → Finset ℕ}
lemma components [Fintype E] (core : Core) (loop : ∀ e, ¬ (g e).IsDiag)
    (k : K.card = 3) (p : P g S c) (full : Full g S c K)
    (ex : ∀ e ∈ S, (L e).card = 3) (d : D g S L) : Sol g S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|ne
    · subst S
      exact ⟨c,p,by simp⟩
    by_cases con : Conn g S
    · apply core V E g loop S L con (bridge loop p full k) _ _ ex d
      · refine ⟨ne,fun v hv => ?_⟩
        rw [← card_image_of_injOn (inj g S p v), full v hv,k]
      · refine ⟨c,p,?_⟩
        rw [← k]
        apply card_le_card
        intro i hi
        obtain ⟨e,es,rfl⟩ := mem_image.mp hi
        obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (g e).toFinset.card by rw [(g e).card_toFinset_of_not_isDiag (loop e)]; decide)
        have ve : v ∈ g e := by simpa using hv
        rw [← full v ((act g S).mpr ⟨e,es,ve⟩)]
        exact mem_image_of_mem c (mem_filter.mpr ⟨es,ve⟩)
    unfold Conn at con
    simp only [ne,true_and] at con
    push Not at con
    obtain ⟨W,sub,wn,wa,empty⟩ := con
    let R := fun e => ∃ v ∈ W, v ∈ g e
    have side (e) (es : e ∈ S) (v) (ve : v ∈ g e) : R e ↔ v ∈ W := by
      refine ⟨fun h => ?_,fun h => ⟨v,h,ve⟩⟩
      by_contra hn
      have m : e ∈ Cut g S W := mem_filter.mpr ⟨es,h,v,hn,ve⟩
      simp [empty] at m
    have same (e) (es : e ∈ S) (f) (fs : f ∈ S) (h : ∃ v, v ∈ g e ∧ v ∈ g f) : R e ↔ R f := by
      obtain ⟨v,a,b⟩ := h
      exact (side e es v a).trans (side f fs v b).symm
    have piece (Q : E → Prop) [DecidablePred Q] (miss : ∃ e ∈ S, ¬ Q e)
        (eq : ∀ e ∈ S, ∀ f ∈ S, (R e ↔ R f) → Q e → Q f) : Sol g (S.filter Q) L := by
      have le := filter_subset Q S
      obtain ⟨e,es,en⟩ := miss
      apply ih _ ⟨le,fun h => en (mem_filter.mp (h es)).2⟩
      · exact fun a ha b hb => p a (le ha) b (le hb)
      · intro v hv
        obtain ⟨a,ha,va⟩ := (act _ _).mp hv
        have h : B g (S.filter Q) v = B g S v := by
          ext b
          simp only [B,mem_filter]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,eq a (le ha) b h.1 (same a (le ha) b h.1 ⟨v,va,h.2⟩) (mem_filter.mp ha).2⟩,h.2⟩⟩
        rw [h,full v ((act _ _).mpr ⟨a,le ha,va⟩)]
      · exact fun a ha => ex a (le ha)
      · exact fun a ha b hb => d a (le ha) b (le hb)
    obtain ⟨x,xw⟩ := wn
    obtain ⟨a,as',xa⟩ := (act _ _).mp (sub xw)
    obtain ⟨y,ya,yw⟩ := exists_of_ssubset (show W ⊂ A g S from ⟨sub,fun h => wa (Subset.antisymm sub h)⟩)
    obtain ⟨b,bs,yb⟩ := (act _ _).mp ya
    obtain ⟨l,pl,fl⟩ := piece R ⟨b,bs,fun h => yw ((side b bs y yb).mp h)⟩ (fun _ _ _ _ h => h.mp)
    obtain ⟨r,pr,fr⟩ := piece (fun e => ¬ R e) ⟨a,as',not_not.mpr ⟨x,xw,xa⟩⟩ (fun _ _ _ _ h => mt h.mpr)
    refine ⟨fun e => if R e then l e else r e,?_,?_⟩
    · intro e es f fs h
      by_cases he : R e
      · have hf := (same e es f fs h.2).mp he
        simpa [he,hf] using pl e (mem_filter.mpr ⟨es,he⟩) f (mem_filter.mpr ⟨fs,hf⟩) h
      · have hf := mt (same e es f fs h.2).mpr he
        simpa [he,hf] using pr e (mem_filter.mpr ⟨es,he⟩) f (mem_filter.mpr ⟨fs,hf⟩) h
    · intro e es
      dsimp only
      split
      · exact fl e (mem_filter.mpr ⟨es,by assumption⟩)
      · exact fr e (mem_filter.mpr ⟨es,by assumption⟩)


lemma bm {v : V} {e : E} : e ∈ B g S v ↔ e ∈ S ∧ v ∈ g e := mem_filter
lemma double [Fintype E] (core : Core) (loop : ∀ e, ¬ (g e).IsDiag)
    (k : K.card = 3) (p : P g S c) (kc : S.image c ⊆ K)
    (ex : ∀ e ∈ S, (L e).card = 3) (d : D g S L) : Sol g S L := by
  let I := (Bool × E) ⊕ (↥(A g S) × ↥K)
  let G : I → Sym2 (Bool × V) := Sum.elim (fun a => (g a.2).map (Prod.mk a.1))
    (fun a => s((false,a.1.val),(true,a.1.val)))
  let C : I → ℕ := Sum.elim (fun a => c a.2) (fun a => a.2.val)
  let M : I → Finset ℕ := Sum.elim (fun a => L a.2) (fun _ => K)
  let T := univ.filter (Sum.elim (fun a : Bool × E => a.2 ∈ S)
    (fun a : ↥(A g S) × ↥K => a.2.val ∉ (B g S a.1.val).image c))
  have left (b : Bool) (e : E) : Sum.inl (b,e) ∈ T ↔ e ∈ S := by simp [T]
  have right (v : ↥(A g S)) (i : ↥K) : Sum.inr (v,i) ∈ T ↔ i.val ∉ (B g S v.val).image c := by simp [T]
  have lm (b a : Bool) (v : V) (e : E) : (b,v) ∈ G (.inl (a,e)) ↔ a = b ∧ v ∈ g e := by
    simp [G,Sym2.mem_map,and_comm]
  have rm (b : Bool) (v : V) (w : ↥(A g S)) (i : ↥K) : (b,v) ∈ G (.inr (w,i)) ↔ v = w.val := by
    cases b <;> simp [G,Sym2.mem_iff]
  have lp : ∀ e, ¬ (G e).IsDiag := by
    rintro (⟨b,e⟩|⟨v,i⟩)
    · exact mt (Sym2.isDiag_map (show Function.Injective (Prod.mk b : V → Bool × V) from fun _ _ h => (Prod.mk.inj h).2)).mp (loop e)
    · simp [G]
  have cp : P G T C := by
    rintro (⟨a,e⟩|⟨x,i⟩) he (⟨b,f⟩|⟨y,j⟩) hf ⟨ne,⟨z,v⟩,ve,vf⟩ eq
    · obtain ⟨rfl,ve'⟩ := (lm _ _ _ _).mp ve
      obtain ⟨rfl,vf'⟩ := (lm _ _ _ _).mp vf
      exact p e ((left _ _).mp he) f ((left _ _).mp hf) ⟨fun h => ne (by rw [h]),v,ve',vf'⟩ eq
    · obtain rfl := (rm _ _ _ _).mp vf
      exact (right _ _).mp hf (mem_image.mpr ⟨e,bm.mpr ⟨(left _ _).mp he,((lm _ _ _ _).mp ve).2⟩,eq⟩)
    · obtain rfl := (rm _ _ _ _).mp ve
      exact (right _ _).mp he (mem_image.mpr ⟨f,bm.mpr ⟨(left _ _).mp hf,((lm _ _ _ _).mp vf).2⟩,eq.symm⟩)
    · have h : x = y := Subtype.ext (((rm _ _ _ _).mp ve).symm.trans ((rm _ _ _ _).mp vf))
      have h' : i = j := Subtype.ext eq
      exact ne (by rw [h,h'])
  have full : Full G T C K := by
    rintro ⟨b,v⟩ hv
    have av : v ∈ A g S := by
      obtain ⟨⟨a,e⟩|⟨w,i⟩,he,h⟩ := (act _ _).mp hv
      · exact (act _ _).mpr ⟨e,(left _ _).mp he,((lm _ _ _ _).mp h).2⟩
      · rw [(rm _ _ _ _).mp h]
        exact w.property
    ext i
    constructor
    · intro hi
      obtain ⟨⟨a,e⟩|⟨w,j⟩,he,rfl⟩ := mem_image.mp hi
      · exact kc (mem_image_of_mem c ((left _ _).mp (bm.mp he).1))
      · exact j.property
    · intro hi
      by_cases h : i ∈ (B g S v).image c
      · obtain ⟨e,he,rfl⟩ := mem_image.mp h
        obtain ⟨es,ve⟩ := mem_filter.mp he
        exact mem_image.mpr ⟨.inl (b,e),bm.mpr ⟨(left _ _).mpr es,(lm _ _ _ _).mpr ⟨rfl,ve⟩⟩,rfl⟩
      · exact mem_image.mpr ⟨.inr (⟨v,av⟩,⟨i,hi⟩),bm.mpr ⟨(right _ _).mpr h,(rm _ _ _ _).mpr rfl⟩,rfl⟩
  have mx : ∀ e ∈ T, (M e).card = 3 := by
    rintro (⟨a,e⟩|⟨v,i⟩) he
    · exact ex e ((left _ _).mp he)
    · exact k
  have proj (b : Bool) (e : E) : (G (.inl (b,e))).map Prod.snd = g e := by
    change Sym2.map Prod.snd (Sym2.map (Prod.mk b) (g e)) = _
    rw [Sym2.map_map]
    exact congrFun Sym2.map_id _
  have bad (b : Bool) (e : E) (v : ↥(A g S)) (i : ↥K) : G (.inl (b,e)) ≠ G (.inr (v,i)) := by
    intro h
    apply loop e
    rw [← proj b e,h]
    simp [G]
  have md : D G T M := by
    rintro (⟨a,e⟩|⟨x,i⟩) he (⟨b,f⟩|⟨y,j⟩) hf _ h
    · change L e = L f
      by_cases ef : e = f
      · rw [ef]
      apply d e ((left _ _).mp he) f ((left _ _).mp hf) ef
      rw [← proj a e,← proj b f,h]
    · exact (bad _ _ _ _ h).elim
    · exact (bad _ _ _ _ h.symm).elim
    · rfl
  obtain ⟨r,pr,fr⟩ := components core lp k cp full mx md
  refine ⟨fun e => r (.inl (false,e)),?_,fun e he => fr _ ((left false e).mpr he)⟩
  rintro e he f hf ⟨ne,v,ve,vf⟩
  exact pr _ ((left false e).mpr he) _ ((left false f).mpr hf)
    ⟨fun h => ne (Prod.mk.inj (Sum.inl.inj h)).2,(false,v),(lm _ _ _ _).mpr ⟨rfl,ve⟩,(lm _ _ _ _).mpr ⟨rfl,vf⟩⟩

lemma pick {X Y Z : Finset ℕ} (x : X.card = 3) (y : Y.card = 3) (z : Z.card ≤ 2)
    (ne : X ≠ Y) : ∃ a ∈ X, ∃ b ∈ Y, a ∉ Z ∧ b ∉ Z ∧ a ≠ b := by
  obtain ⟨a,ax,az⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < X.card by omega)
  obtain ⟨b,by',bz⟩ := exists_mem_notMem_of_card_lt_card (show Z.card < Y.card by omega)
  by_contra! h
  have ab := h a ax b by' az bz
  have l : X ⊆ insert b Z := by
    intro i hi
    by_cases hz : i ∈ Z
    · exact mem_insert_of_mem hz
    · exact mem_insert.mpr (.inl (h i hi b by' hz bz))
  have r : Y ⊆ insert b Z := by
    intro i hi
    by_cases hz : i ∈ Z
    · exact mem_insert_of_mem hz
    · exact mem_insert.mpr (.inl ((h a ax i hi az hz).symm.trans ab))
  have sz := card_insert_le b Z
  exact ne ((eq_of_subset_of_card_le l (by omega)).trans (eq_of_subset_of_card_le r (by omega)).symm)

lemma small {e f : E} (es : e ∈ S) (fs : f ∈ S) (ef : e ≠ f)
    (par : g e = g f) (p : P g S c) (sz : (S.image c).card ≤ 3)
    {T : Finset E} (sub : T ⊆ S) (en : e ∉ T) (fn : f ∉ T)
    (v : V) (ve : v ∈ g e) : (B g T v).card ≤ 1 := by
  have bound : (B g S v).card ≤ 3 := by
    rw [← card_image_of_injOn (inj g S p v)]
    exact le_trans (card_le_card (image_mono c (filter_subset _ _))) sz
  have l : insert e (insert f (B g T v)) ⊆ B g S v := by
    refine insert_subset (bm.mpr ⟨es,ve⟩) (insert_subset (bm.mpr ⟨fs,par ▸ ve⟩) ?_)
    exact fun i hi => bm.mpr ⟨sub (bm.mp hi).1,(bm.mp hi).2⟩
  have h := (card_le_card l).trans bound
  rw [card_insert_of_notMem (by simp [ef,bm,en]),card_insert_of_notMem (by simp [bm,fn])] at h
  omega


lemma extend {e : E} {a : ℕ} (p : P g S c) (fit : ∀ i ∈ S, c i ∈ L i)
    (ae : a ∈ L e) (safe : ∀ i ∈ S, (∃ v, v ∈ g e ∧ v ∈ g i) → a ≠ c i) :
    P g (insert e S) (fun i => if i = e then a else c i) ∧
    ∀ i ∈ insert e S, (if i = e then a else c i) ∈ L i := by
  constructor
  · intro i hi j hj h
    by_cases ie : i = e
    · subst i
      simpa [h.1.symm] using safe j ((mem_insert.mp hj).resolve_left h.1.symm) h.2
    have is' := (mem_insert.mp hi).resolve_left ie
    by_cases je : j = e
    · subst j
      obtain ⟨v,vi,vj⟩ := h.2
      simpa [ie] using (safe i is' ⟨v,vj,vi⟩).symm
    simpa [ie,je] using p i is' j ((mem_insert.mp hj).resolve_left je) h
  · intro i hi
    split
    next h => exact h.symm ▸ ae
    next h => exact fit i ((mem_insert.mp hi).resolve_left h)

lemma solve [Fintype E] (core : Core) (loop : ∀ e, ¬ (g e).IsDiag)
    (p : P g S c) (sz : (S.image c).card ≤ 3) (ex : ∀ e ∈ S, (L e).card = 3) : Sol g S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases d : D g S L
    · obtain ⟨K,kc,k⟩ := Infinite.exists_superset_card_eq _ _ sz
      exact double core loop k p kc ex d
    unfold D at d
    push Not at d
    obtain ⟨e,es,f,fs,ef,par,ne⟩ := d
    let T := (S.erase e).erase f
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have en : e ∉ T := by simp [T]
    have fn : f ∉ T := by simp [T]
    obtain ⟨r,pr,fr⟩ := ih T ⟨sub,fun h => en (h es)⟩
      (fun i hi j hj => p i (sub hi) j (sub hj))
      ((card_le_card (image_mono c sub)).trans sz) (fun i hi => ex i (sub hi))
    have pair : ∃ u v, g e = s(u,v) := Sym2.inductionOn (g e) fun u v => ⟨u,v,rfl⟩
    obtain ⟨u,v,uv⟩ := pair
    let Z := (B g T u ∪ B g T v).image r
    have z : Z.card ≤ 2 := by
      have h := small es fs ef par p sz sub en fn
      exact card_image_le.trans ((card_union_le _ _).trans
        (Nat.add_le_add (h u (by simp [uv])) (h v (by simp [uv]))))
    have blocked (i) (hi : i ∈ T) (hit : ∃ w, w ∈ g e ∧ w ∈ g i) : r i ∈ Z := by
      obtain ⟨w,we,wi⟩ := hit
      apply mem_image_of_mem
      rw [uv,Sym2.mem_iff] at we
      rcases we with rfl|rfl
      · exact mem_union_left _ (bm.mpr ⟨hi,wi⟩)
      · exact mem_union_right _ (bm.mpr ⟨hi,wi⟩)
    obtain ⟨a,ae,b,bf,az,bz,ab⟩ := pick (ex e es) (ex f fs) z ne
    obtain ⟨pa,fa⟩ := extend pr fr ae (fun i hi h eq => az (eq.symm ▸ blocked i hi h))
    have eq : insert f (insert e T) = S := by
      ext i
      by_cases ie : i = e
      · subst i; simp [es]
      by_cases jf : i = f
      · subst i; simp [fs]
      simp [T,ie,jf]
    rw [← eq]
    refine ⟨_,extend pa fa bf ?_⟩
    intro i hi hit
    split
    · exact ab.symm
    next h =>
      rw [← par] at hit
      exact fun he => bz (he.symm ▸ blocked i ((mem_insert.mp hi).resolve_left h) hit)
end Seven

theorem Conjectures.ListEdgeColouring.CubicDoublingAndDigonReduction : (
by
  classical
  exact
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let Cut : SetE → Finset V → SetE := fun S W => S.filter (fun e => (∃ u ∈ W, u ∈ ends e) ∧ ∃ v, v ∉ W ∧ v ∈ ends e)
    let Conn : SetE → Prop := fun S => S.Nonempty ∧ ∀ W ⊆ ActV S, W.Nonempty → W ≠ ActV S → (Cut S W).Nonempty
    let NoBridge : SetE → Prop := fun S => ∀ W ⊆ ActV S, (Cut S W).card ≠ 1
    let Cubic : SetE → Prop := fun S => S.Nonempty ∧ ∀ v ∈ ActV S, (Star S v).card = 3
    let DigonEq : SetE → Lists → Prop := fun S L => ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ends e = ends f → L e = L f
    Loop → ∀ (S : SetE) (L : Lists),
      Conn S → NoBridge S → Cubic S → Plain S 3 → Exact S 3 L → DigonEq S L → Sol S L) →
    (∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    (Loop → ∀ (S : SetE) (L : Lists), Plain S 3 → Exact S 3 L → Sol S L))
 : Prop) := by
  intro core V E inst g
  dsimp only
  intro loop S L plain ex
  obtain ⟨c,p,sz⟩ := plain
  exact Seven.solve (g := g) (S := S) (L := L) (c := c) core loop p sz ex
