import Mathlib
import Conjectures.Erdos.TuzaCriticalEdgeSubgraph
-- Critical edge theorem by qubyyang, verified commit b22983ec4ddc243470f5ec884aab0a6ddd93672c.
open Finset
namespace Anchor
variable {V : Type} [DecidableEq V]
abbrev Family (V : Type) := Finset (Finset V)
abbrev Reln (V : Type) := V → V → Prop

def Safe (R : Reln V) (C : Finset V) (x y : V) :=
  x ∈ C ∨ ∀ z, R x z → z = y ∨ z ∈ C

def Free (M : Family V) (x : V) := ∀ e ∈ M, x ∉ e

structure Pack (R : Reln V) (C : Finset V) (M : Family V) : Prop where
  edge : ∀ e ∈ M, ∃ x y, e = {x,y} ∧ R x y ∧ Safe R C x y ∧ Safe R C y x
  sep : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

def Win (R : Reln V) := ∃ (C : Finset V) (M : Family V), Pack R C M ∧ M.Nonempty ∧ C.card ≤ M.card

variable {R : Reln V} {C H : Finset V} {M : Family V} {x y : V}

theorem Pack.add (p : Pack R C M) (rx : R x y) (sx : Safe R C x y)
    (sy : Safe R C y x) (fx : Free M x) (fy : Free M y) :
    Pack R C (insert {x,y} M) ∧ (insert ({x,y} : Finset V) M).card = M.card + 1 := by
  have fresh : ({x,y} : Finset V) ∉ M := fun h => fx _ h (by simp)
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem fresh⟩
  · simp only [mem_insert]
    grind [Pack]
  · simp only [mem_insert, disjoint_left]
    have := p.sep
    simp only [disjoint_left] at this
    unfold Free at *
    grind

theorem emptyPack : Pack R C ∅ := by constructor <;> simp

theorem donePack (p : Pack R C M) (pos : 0 < M.card) (le : C.card ≤ M.card) : Win R :=
  ⟨C,M,p,card_pos.mp pos,le⟩

structure Graph (R : Reln V) (H : Finset V) : Prop where
  sym : ∀ {a b}, R a b → R b a
  ne : ∀ {a b}, R a b → a ≠ b
  low : ∀ {a b}, a ∉ H → R a b → ∃ c, c ≠ b ∧ ∀ z, R a z ↔ z = b ∨ z = c
  big : ∀ {a}, a ∈ H → ∀ b c, ∃ z, R a z ∧ z ≠ b ∧ z ≠ c
  size : H.card ≤ 4

def Short (R : Reln V) (H : Finset V) :=
  ∀ ⦃a b c⦄, a ∉ H → b ∉ H → c ∉ H → R a b → R b c → a = c

def Shrink (R : Reln V) (a b x c : V) : Reln V :=
  fun i j => (R i j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b) ∨
    (i = x ∧ j = c) ∨ (i = c ∧ j = x)

set_option maxHeartbeats 2000000 in
theorem liftWin {a b c : V} (g : Graph R H)
    (A : ∀ z, R a z ↔ z = b ∨ z = x) (B : ∀ z, R b z ↔ z = a ∨ z = c)
    (ab : a ≠ b) (ax : a ≠ x) (ac : a ≠ c) (bx : b ≠ x) (bc : b ≠ c)
    (xc : x ≠ c) (nr : ¬R x c) (w : Win (Shrink R a b x c)) : Win R := by
  obtain ⟨C,M,p,pos,le⟩ := w
  let N := M.erase {x,c}
  have sub : N ⊆ M := erase_subset _ _
  have good : ∀ e ∈ N, ∃ i j, e = {i,j} ∧ R i j ∧ i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧
      Safe (Shrink R a b x c) C i j ∧ Safe (Shrink R a b x c) C j i := by
    intro e he
    obtain ⟨i,j,rfl,r,s,t⟩ := p.edge _ (sub he)
    have n := (mem_erase.mp he).1
    refine ⟨i,j,rfl,?_⟩
    unfold Shrink at r
    have eq : ({c,x} : Finset V) = {x,c} := by ext; simp [or_comm]
    grind
  have fa : Free N a := by
    intro e he
    obtain ⟨i,j,rfl,h⟩ := good e he
    simp only [mem_insert, mem_singleton]
    grind
  have fb : Free N b := by
    intro e he
    obtain ⟨i,j,rfl,h⟩ := good e he
    simp only [mem_insert, mem_singleton]
    grind
  have rab := (A b).mpr (.inl rfl)
  have rax := (A x).mpr (.inr rfl)
  have rbc := (B c).mpr (.inr rfl)
  have sym := @g.sym
  have base : ∀ D : Finset V, C ⊆ D →
      (Free N x ∨ x ∈ D ∨ a ∈ D) → (Free N c ∨ c ∈ D ∨ b ∈ D) → Pack R D N := by
    intro D cd fx fc
    refine ⟨?_,fun e he f hf => p.sep e (sub he) f (sub hf)⟩
    intro e he
    obtain ⟨i,j,rfl,r,ia,ib,ja,jb,s,t⟩ := good e he
    have sub' : ∀ z ∈ C, z ∈ D := cd
    unfold Free at fx fc
    have mi : i ∈ ({i,j} : Finset V) := by simp
    have mj : j ∈ ({i,j} : Finset V) := by simp
    have xx : i = x ∨ j = x → x ∈ D ∨ a ∈ D := by grind
    have cc : i = c ∨ j = c → c ∈ D ∨ b ∈ D := by grind
    refine ⟨i,j,rfl,r,?_,?_⟩ <;> simp only [Safe, Shrink] at * <;> grind
  by_cases h : ({x,c} : Finset V) ∈ M
  · have free : ∀ z ∈ ({x,c} : Finset V), Free N z := by
      intro z hz e he
      exact disjoint_left.mp (p.sep _ h e (sub he) (mem_erase.mp he).1.symm) hz
    have fx := free x (by simp)
    have fc := free c (by simp)
    have addtwo : ∀ D : Finset V, C ⊆ D → a ∈ D ∨ b ∈ D →
        Safe R D x a → Safe R D c b → D.card ≤ C.card + 1 → Win R := by
      intro D cd dab sx sc bound
      obtain ⟨p1,n1⟩ := (base D cd (.inl fx) (.inl fc)).add rax
        (by unfold Safe; grind) sx fa fx
      obtain ⟨p2,n2⟩ := p1.add rbc (by unfold Safe; grind) sc
        (by simp [Free, ab.symm, bx]; exact fb)
        (by simp [Free, ac.symm, xc.symm]; exact fc)
      have nn : N.card = M.card - 1 := card_erase_of_mem h
      exact donePack p2 (by omega) (by omega)
    obtain ⟨i,j,eq,r,s,t⟩ := p.edge _ h
    have eq' : (i = x ∧ j = c) ∨ (i = c ∧ j = x) := by
      have hi : i ∈ ({x,c} : Finset V) := by rw [eq]; simp
      have hj : j ∈ ({x,c} : Finset V) := by rw [eq]; simp
      have ij : i ≠ j := by unfold Shrink at r; have := @g.ne; grind
      simp only [mem_insert,mem_singleton] at hi hj
      grind only
    have nxb : ¬R x b := fun h => (B x).mp (g.sym h) |>.elim ax.symm xc
    have nca : ¬R c a := fun h => (A c).mp (g.sym h) |>.elim bc.symm xc.symm
    have nrc : ¬R c x := fun h => nr (g.sym h)
    clear base good free
    have st : Safe (Shrink R a b x c) C x c ∧ Safe (Shrink R a b x c) C c x := by grind only
    clear s t eq eq' r
    obtain ⟨s,t⟩ := st
    have sx : Safe R (insert a C) x a := by
      rcases s with h|h
      · exact .inl (mem_insert_of_mem h)
      right
      intro z rz
      by_cases za : z = a
      · exact .inl za
      have zb : z ≠ b := by grind only
      have := h z (.inl ⟨rz,ax.symm,bx.symm,za,zb⟩)
      simp only [mem_insert]
      grind only
    have sc : Safe R (insert a C) c b := by
      rcases t with h|h
      · exact .inl (mem_insert_of_mem h)
      right
      intro z rz
      by_cases zb : z = b
      · exact .inl zb
      have za : z ≠ a := by grind only
      have := h z (.inl ⟨rz,ac.symm,bc.symm,za,zb⟩)
      simp only [mem_insert]
      grind only
    exact addtwo (insert a C) (subset_insert _ _) (.inl (mem_insert_self ..)) sx sc (card_insert_le ..)
  · have en : N = M := erase_eq_of_notMem h
    have condition : x ∈ C ∨ c ∈ C ∨ Free N x ∧ Free N c := by
      by_cases hx : x ∈ C
      · exact .inl hx
      by_cases hc : c ∈ C
      · exact .inr (.inl hc)
      refine .inr (.inr ⟨?_,?_⟩) <;> intro e he <;>
        obtain ⟨i,j,rfl,r,ia,ib,ja,jb,s,t⟩ := good e he <;>
        simp only [mem_insert,mem_singleton] <;> unfold Safe Shrink at s t <;> grind
    rcases condition with hx|hc|⟨fx,fc⟩
    · obtain ⟨q,n⟩ := (base (insert b C) (subset_insert ..) (by simp [hx]) (by simp)).add
        rab (by simp [Safe]; grind) (by simp [Safe]) fa fb
      have := card_insert_le b C
      exact donePack q (by omega) (by rw [n,en]; omega)
    · obtain ⟨q,n⟩ := (base (insert a C) (subset_insert ..) (by simp) (by simp [hc])).add
        rab (by simp [Safe]) (by simp [Safe]; grind) fa fb
      have := card_insert_le a C
      exact donePack q (by omega) (by rw [n,en]; omega)
    · exact ⟨C,N,base C (Subset.refl _) (.inl fx) (.inl fc),en.symm ▸ pos,by rwa [en]⟩

set_option maxHeartbeats 1200000 in
theorem shrinkGraph {a b c : V} (g : Graph R H)
    (A : ∀ z, R a z ↔ z = b ∨ z = x) (B : ∀ z, R b z ↔ z = a ∨ z = c)
    (la : a ∉ H) (lb : b ∉ H)
    (_ab : a ≠ b) (ax : a ≠ x) (ac : a ≠ c) (bx : b ≠ x) (bc : b ≠ c)
    (xc : x ≠ c) (nr : ¬R x c) : Graph (Shrink R a b x c) H := by
  have sym := @g.sym
  have ne := @g.ne
  have change : ∀ i, i ≠ a → i ≠ b → ∃ f : V ≃ V, ∀ j, Shrink R a b x c i j ↔ R i (f j) := by
    intro i ia ib
    have ia' : R i a ↔ i = x := by grind only
    have ib' : R i b ↔ i = c := by grind only
    by_cases hi : i = x
    · subst i
      refine ⟨Equiv.swap a c, fun j => ?_⟩
      by_cases ja : j = a
      · simp [ja,Shrink,nr,ax.symm,xc,ac]
      by_cases jc : j = c
      · simp [jc,Shrink,ia']
      rw [Equiv.swap_apply_of_ne_of_ne ja jc]
      unfold Shrink
      grind only
    by_cases hi' : i = c
    · subst i
      refine ⟨Equiv.swap b x, fun j => ?_⟩
      by_cases jb : j = b
      · have nr' : ¬R c x := fun h => nr (g.sym h)
        simp [jb,Shrink,nr',bc.symm,xc.symm,bx]
      by_cases jx : j = x
      · simp [jx,Shrink,ib']
      rw [Equiv.swap_apply_of_ne_of_ne jb jx]
      unfold Shrink
      grind only
    refine ⟨Equiv.refl _, fun j => ?_⟩
    simp only [Equiv.refl_apply, Shrink]
    grind only
  refine ⟨?_,?_,?_,?_,g.size⟩
  · unfold Shrink; grind only
  · unfold Shrink; grind only
  · intro i j li r
    obtain ⟨f,hf⟩ := change i (by unfold Shrink at r; grind only) (by unfold Shrink at r; grind only)
    obtain ⟨k,nk,ek⟩ := g.low li ((hf j).mp r)
    refine ⟨f.symm k, by simpa [Equiv.symm_apply_eq] using nk, fun z => ?_⟩
    rw [hf, ek, f.injective.eq_iff, Equiv.eq_symm_apply]
  · intro i hi u v
    obtain ⟨f,hf⟩ := change i (by grind only) (by grind only)
    obtain ⟨k,rk,ku,kv⟩ := g.big hi (f u) (f v)
    exact ⟨f.symm k, (hf _).mpr (by simpa), by simpa [Equiv.symm_apply_eq] using ku,
      by simpa [Equiv.symm_apply_eq] using kv⟩

theorem reduce (base : ∀ S : Reln V, Graph S H → (∃ i j, S i j) → Short S H → Win S)
    (U : Finset V) (g : Graph R H) (nz : ∃ i j, R i j)
    (su : ∀ i j, R i j → i ∈ U) : Win R := by
  induction U using Finset.strongInductionOn generalizing R with
  | _ U ih =>
    by_cases sh : Short R H
    · exact base R g nz sh
    unfold Short at sh
    push Not at sh
    obtain ⟨a,b,c,la,lb,lc,rab,rbc,ac⟩ := sh
    obtain ⟨x,xb,A⟩ := g.low la rab
    have rax := (A x).mpr (.inr rfl)
    have ab := g.ne rab
    have bc := g.ne rbc
    have ax := g.ne rax
    obtain ⟨d,da,D⟩ := g.low lb (g.sym rab)
    have dc : d = c := by have := (D c).mp rbc; grind only
    subst d
    by_cases xc : x = c
    · obtain ⟨p,n⟩ := (emptyPack (C := {c})).add rab
        (by simp [Safe]; grind only) (by simp [Safe]; grind only)
        (by simp [Free]) (by simp [Free])
      exact donePack p (by omega) (by simp)
    by_cases nr : R x c
    · obtain ⟨z,zb,Z⟩ := g.low lc (g.sym rbc)
      have zx : z = x := by have := (Z x).mp (g.sym nr); grind only
      subst z
      obtain ⟨p,n⟩ := (emptyPack (C := {x,b})).add rab
        (by simp [Safe]; grind only) (by simp [Safe])
        (by simp [Free]) (by simp [Free])
      obtain ⟨q,m⟩ := p.add nr (by simp [Safe]) (by simp [Safe]; grind only)
        (by simp [Free, ax.symm,xb]) (by simp [Free,ac.symm,bc.symm])
      have h : ({x,b} : Finset V).card ≤ 2 := card_le_two
      exact donePack q (by omega) (by rw [m,n,card_empty]; omega)
    apply liftWin g A D ab ax ac xb.symm bc xc nr
    apply ih (U.erase a) (erase_ssubset (su a b rab))
      (shrinkGraph g A D la lb ab ax ac xb.symm bc xc nr)
      ⟨x,c,.inr (.inl ⟨rfl,rfl⟩)⟩
    intro i j r
    have ux := su x a (g.sym rax)
    have uc := su c b (g.sym rbc)
    simp only [mem_erase]
    unfold Shrink at r
    grind only


theorem assign {S : Finset V} (t : V → Finset V)
    (le : ∀ T ⊆ S, T.card ≤ (T.biUnion t).card) :
    ∃ f : V → V, Set.InjOn f ↑S ∧ ∀ i ∈ S, f i ∈ t i := by
  classical
  have hall : ∀ U : Finset ↥S, U.card ≤ (U.biUnion fun i => t i.val).card := by
    intro U
    have h := le (U.image Subtype.val) (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property)
    rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at h
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  refine ⟨fun i => if h : i ∈ S then f ⟨i,h⟩ else i, ?_, ?_⟩
  · intro i hi j hj eq
    simp only [dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] at eq
    exact congrArg Subtype.val (inj eq)
  · intro i hi
    simpa only [dite_eq_left hi] using hf ⟨i,hi⟩

theorem extendPack {S : Finset V} {f : V → V}
    (p : Pack R C M) (inj : Set.InjOn f ↑S)
    (hf : ∀ i ∈ S, f i ∈ C ∧ R i (f i) ∧ i ∉ C ∧ (∀ z, R i z → z ∈ C) ∧
      Free M i ∧ Free M (f i)) :
    ∃ N, Pack R C N ∧ N.card = M.card + S.card ∧
        ∀ z, Free M z → z ∉ S → (∀ i ∈ S, f i ≠ z) → Free N z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,p,by simp,fun _ h _ _ => h⟩
  | @insert a S ha ih =>
    have sub : S ⊆ insert a S := subset_insert _ _
    obtain ⟨N,q,n,fr⟩ := ih (inj.mono (by exact_mod_cast sub)) (fun i hi => hf i (sub hi))
    obtain ⟨fc,r,ac,sa,fa,ffa⟩ := hf a (mem_insert_self ..)
    have u : Free N a := fr a fa ha (fun i hi he => ac (he ▸ (hf i (sub hi)).1))
    have v : Free N (f a) := by
      apply fr _ ffa
      · exact fun h => (hf _ (sub h)).2.2.1 fc
      intro i hi he
      exact ha ((inj (sub hi) (mem_insert_self ..) he) ▸ hi)
    obtain ⟨q',n'⟩ := q.add r (.inr fun z rz => .inr (sa z rz)) (.inl fc) u v
    refine ⟨_,q',by rw [card_insert_of_notMem ha]; omega,?_⟩
    intro z fz hz avoid
    have fz' := fr z fz (fun h => hz (sub h)) (fun i hi => avoid i (sub hi))
    have az := avoid a (mem_insert_self ..)
    simp only [mem_insert,not_or] at hz
    simp [Free,hz.1,az.symm]
    exact fz'

variable [Fintype V]
open scoped Classical
noncomputable def singles (R : Reln V) (H : Finset V) : Finset V :=
  univ.filter fun i => i ∉ H ∧ (∃ j, R i j) ∧ ∀ j, R i j → j ∈ H

open scoped Classical in
noncomputable def pairs (R : Reln V) (H : Finset V) : Family V :=
  univ.filter fun e => ∃ i j, i ∉ H ∧ j ∉ H ∧ R i j ∧ e = {i,j}

theorem single (h : x ∈ singles R H) : x ∉ H ∧ (∃ j, R x j) ∧ ∀ j, R x j → j ∈ H :=
  (mem_filter.mp h).2

theorem pair (h : C ∈ pairs R H) : ∃ i j, i ∉ H ∧ j ∉ H ∧ R i j ∧ C = {i,j} :=
  (mem_filter.mp h).2

open scoped Classical in
noncomputable def nb (R : Reln V) (H : Finset V) (i : V) := H.filter (R i)

omit [DecidableEq V] [Fintype V] in
theorem mem_nb : y ∈ nb R H x ↔ y ∈ H ∧ R x y := mem_filter

theorem expansion (no : ¬Win R) (S : Finset V) (sub : S ⊆ singles R H) (pos : S.Nonempty) :
    S.card < (S.biUnion (nb R H)).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let t := nb R H
    have le : ∀ T ⊆ S, T.card ≤ (T.biUnion t).card := by
      intro T ts
      by_cases h : T.Nonempty
      · by_cases e : T = S
        · subst T
          obtain ⟨i,hi⟩ := pos
          have sm := erase_ssubset hi
          by_cases pp : (S.erase i).Nonempty
          · have lt := ih _ sm (Subset.trans sm.1 sub) pp
            have mono : (S.erase i).biUnion t ⊆ S.biUnion t := by
              intro a ha
              obtain ⟨b,hb,m⟩ := mem_biUnion.mp ha
              exact mem_biUnion.mpr ⟨b,sm.1 hb,m⟩
            have := card_le_card mono
            rw [card_erase_of_mem hi] at lt
            unfold t at *
            omega
          · obtain ⟨j,r⟩ := (single (sub hi)).2.1
            have hp : j ∈ S.biUnion t :=
              mem_biUnion.mpr ⟨i,hi,mem_nb.mpr ⟨(single (sub hi)).2.2 j r,r⟩⟩
            have := card_pos.mpr (show (S.biUnion t).Nonempty from ⟨j,hp⟩)
            have z := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pp)
            rw [card_erase_of_mem hi] at z
            omega
        exact (ih T (Finset.ssubset_iff_subset_ne.mpr ⟨ts,e⟩) (Subset.trans ts sub) h).le
      simp [not_nonempty_iff_eq_empty.mp h]
    obtain ⟨f,inj,hf⟩ := assign t le
    let C := S.biUnion t
    have cs : C ⊆ H := by
      intro a ha
      obtain ⟨b,_,m⟩ := mem_biUnion.mp ha
      exact (mem_nb.mp m).1
    obtain ⟨M,p,n,_⟩ := extendPack (emptyPack (R := R) (C := C)) inj (by
      intro i hi
      obtain ⟨li,_,all⟩ := single (sub hi)
      refine ⟨mem_biUnion.mpr ⟨i,hi,hf i hi⟩,(mem_nb.mp (hf i hi)).2,
        fun h => li (cs h),?_,by simp [Free],by simp [Free]⟩
      exact fun z rz => mem_biUnion.mpr ⟨i,hi,mem_nb.mpr ⟨all z rz,rz⟩⟩)
    by_contra! h
    exact no (donePack p (by rw [n]; simpa using card_pos.mpr pos) (by rw [n, card_empty,zero_add]; exact h))

theorem avoidOne (no : ¬Win R) (S : Finset V) (sub : S ⊆ singles R H) (z : V) :
    ∃ f : V → V, Set.InjOn f ↑S ∧ ∀ i ∈ S, f i ∈ H ∧ R i (f i) ∧ f i ≠ z := by
  let t := fun i => (nb R H i).erase z
  have le : ∀ T ⊆ S, T.card ≤ (T.biUnion t).card := by
    intro T ts
    by_cases p : T.Nonempty
    · have lt := expansion no T (Subset.trans ts sub) p
      have mono : T.biUnion (nb R H) ⊆ insert z (T.biUnion t) := by
        intro a ha
        obtain ⟨b,hb,m⟩ := mem_biUnion.mp ha
        by_cases e : a = z
        · simp [e]
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_erase.mpr ⟨e,m⟩⟩)
      have := card_le_card mono
      have := card_insert_le z (T.biUnion t)
      omega
    simp [not_nonempty_iff_eq_empty.mp p]
  obtain ⟨f,inj,hf⟩ := assign t le
  refine ⟨f,inj,fun i hi => ?_⟩
  obtain ⟨n,m⟩ := mem_erase.mp (hf i hi)
  exact ⟨(mem_nb.mp m).1,(mem_nb.mp m).2,n⟩


theorem pairMem (i j : V) (li : i ∉ H) (lj : j ∉ H) (r : R i j) :
    ({i,j} : Finset V) ∈ pairs R H := mem_filter.mpr ⟨mem_univ _,i,j,li,lj,r,rfl⟩

theorem pairFree (g : Graph R H) (h : x ∈ H ∨ x ∈ singles R H) : Free (pairs R H) x := by
  intro e he
  obtain ⟨i,j,li,lj,r,rfl⟩ := pair he
  simp only [mem_insert,mem_singleton]
  rcases h with h|h
  · grind only
  have a := (single h).2.2
  have := g.sym r
  grind only

theorem pairPack (g : Graph R H) (sh : Short R H)
    (cov : ∀ i j, i ∉ H → j ∉ H → R i j → ∀ z ∈ H, R i z → z ∈ C) :
    Pack R C (pairs R H) := by
  have safe : ∀ i j, i ∉ H → j ∉ H → R i j → Safe R C i j := by
    intro i j li lj r
    right
    intro z rz
    by_cases hz : z ∈ H
    · exact .inr (cov i j li lj r z hz rz)
    exact .inl (sh hz li lj (g.sym rz) r)
  constructor
  · intro e he
    obtain ⟨i,j,li,lj,r,rfl⟩ := pair he
    exact ⟨i,j,rfl,r,safe i j li lj r,safe j i lj li (g.sym r)⟩
  intro e he f hf
  obtain ⟨i,j,li,lj,r,rfl⟩ := pair he
  obtain ⟨a,b,la,lb,t,rfl⟩ := pair hf
  have ij := g.sym r
  have ba := g.sym t
  have comm : ({j,i} : Finset V) = {i,j} := by ext; simp [or_comm]
  simp only [disjoint_left,mem_insert,mem_singleton]
  unfold Short at sh
  grind only

noncomputable def total (R : Reln V) (H : Finset V) :=
  (pairs R H).card + (singles R H).card

theorem build (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (A : Finset V) (sub : A ⊆ singles R H) (z : V) (C_sub : C ⊆ H)
    (cov : ∀ i j, i ∉ H → j ∉ H → R i j → ∀ u ∈ H, R i u → u ∈ C)
    (cov' : ∀ i ∈ A, ∀ u, R i u → u ∈ C) :
    ∃ M, Pack R C M ∧ M.card = (pairs R H).card + A.card ∧
      (∀ u ∈ H, (u = z ∨ ∀ i ∈ A, ¬R i u) → Free M u) ∧
      (∀ i ∈ singles R H, i ∉ A → Free M i) := by
  obtain ⟨f,inj,hf⟩ := avoidOne no A sub z
  obtain ⟨M,p,n,free⟩ := extendPack (pairPack g sh cov) inj (by
    intro i hi
    obtain ⟨fh,r,_⟩ := hf i hi
    have li := (single (sub hi)).1
    have ic : i ∉ C := by
      by_contra hi'
      exact li (by exact C_sub hi')
    exact ⟨cov' i hi _ r,r,ic,cov' i hi,pairFree g (.inr (sub hi)),pairFree g (.inl fh)⟩)
  refine ⟨M,p,n,?_,?_⟩
  · intro u hu avoid
    apply free _ (pairFree g (.inl hu)) (fun h => (single (sub h)).1 hu)
    intro i hi e
    obtain ⟨_,r,ne⟩ := hf i hi
    rcases avoid with rfl|a
    · exact ne e
    exact a i hi (e ▸ r)
  intro i hi ni
  apply free _ (pairFree g (.inr hi)) ni
  intro j hj e
  exact (single hi).1 (e ▸ (hf j hj).1)


noncomputable def lowNb (R : Reln V) (H : Finset V) (z : V) :=
  univ.filter fun i => i ∉ H ∧ R z i

theorem mem_low : y ∈ lowNb R H x ↔ y ∉ H ∧ R x y := by simp [lowNb]

theorem incidence (g : Graph R H) :
    ∑ z ∈ H, (lowNb R H z).card ≤ 2 * total R H := by
  let P := pairs R H
  let S := singles R H
  let T := P.biUnion id
  have cover : ∀ z, lowNb R H z ⊆ (S.filter fun i => R i z) ∪ (T.filter fun i => R i z) := by
    intro z i hi
    obtain ⟨li,r⟩ := mem_low.mp hi
    have rz := g.sym r
    by_cases q : ∀ j, R i j → j ∈ H
    · have m : i ∈ S := mem_filter.mpr ⟨mem_univ _,li,⟨z,rz⟩,q⟩
      exact mem_union_left _ (mem_filter.mpr ⟨m,rz⟩)
    push Not at q
    obtain ⟨j,t,lj⟩ := q
    have m : i ∈ T := mem_biUnion.mpr ⟨_,pairMem i j li lj t,by simp⟩
    exact mem_union_right _ (mem_filter.mpr ⟨m,rz⟩)
  have count : ∀ A : Finset V, (∑ z ∈ H, (A.filter fun i => R i z).card) =
      ∑ i ∈ A, (nb R H i).card := by
    intro A
    have h : ∀ (X : Finset V) (p : V → Prop), (X.filter p).card = ∑ i ∈ X, if p i then 1 else (0:ℕ) := by
      intro X p
      simp
    simp only [nb,h]
    rw [sum_comm]
  have sBound : ∑ i ∈ S, (nb R H i).card ≤ S.card * 2 := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨li,⟨j,r⟩,_⟩ := single hi
    obtain ⟨k,_,a⟩ := g.low li r
    have sub : nb R H i ⊆ {j,k} := by
      intro u hu
      simpa only [mem_insert,mem_singleton] using (a u).mp (mem_nb.mp hu).2
    exact (card_le_card sub).trans card_le_two
  have tBound : ∑ i ∈ T, (nb R H i).card ≤ T.card * 1 := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨e,he,ie⟩ := mem_biUnion.mp hi
    obtain ⟨a,b,la,lb,r,rfl⟩ := pair he
    simp only [id,mem_insert,mem_singleton] at ie
    have ex : ∃ j, i ∉ H ∧ j ∉ H ∧ R i j := by
      rcases ie with rfl|rfl
      · exact ⟨b,la,lb,r⟩
      exact ⟨a,lb,la,g.sym r⟩
    obtain ⟨j,li,lj,rij⟩ := ex
    obtain ⟨k,_,q⟩ := g.low li rij
    apply card_le_one.mpr
    intro u hu v hv
    have := mem_nb.mp hu
    have := mem_nb.mp hv
    grind only
  have sizeT : T.card ≤ P.card * 2 := by
    rw [← smul_eq_mul, ← sum_const]
    refine card_biUnion_le.trans (sum_le_sum fun e he => ?_)
    obtain ⟨a,b,_,_,_,rfl⟩ := pair he
    exact card_le_two
  calc
    _ ≤ ∑ z ∈ H, ((S.filter fun i => R i z).card + (T.filter fun i => R i z).card) :=
      sum_le_sum fun z _ => (card_le_card (cover z)).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,count,count]
      change _ ≤ 2 * (P.card + S.card)
      omega


def Pure (R : Reln V) (H : Finset V) (u : V) := ∀ j, R u j → j ∈ H

omit [Fintype V] in
theorem pureInfo (g : Graph R H) (hx : x ∈ H) (p : Pure R H x) :
    H.card = 4 ∧ ∀ y ∈ H, y ≠ x → R x y := by
  obtain ⟨a,ra,_,_⟩ := g.big hx x x
  obtain ⟨b,rb,ba,_⟩ := g.big hx a a
  obtain ⟨c,rc,ca,cb⟩ := g.big hx a b
  have xa := g.ne ra
  have xb := g.ne rb
  have xc := g.ne rc
  have le : ({x,a,b,c} : Finset V) ⊆ H := by
    intro i hi
    have := p a ra
    have := p b rb
    have := p c rc
    simp only [mem_insert,mem_singleton] at hi
    grind only
  have card : ({x,a,b,c} : Finset V).card = 4 :=
    card_eq_four.mpr ⟨x,a,b,c,xa,xb,xc,ba.symm,ca.symm,cb.symm,rfl⟩
  have eq := eq_of_subset_of_card_le le (by rw [card]; exact g.size)
  rw [← eq]
  exact ⟨card,by simp only [mem_insert,mem_singleton]; grind only⟩

theorem pureZero (hx : (lowNb R H x).card = 0) : Pure R H x := by
  intro j r
  by_contra lj
  have h : j ∈ lowNb R H x := mem_low.mpr ⟨lj,r⟩
  simp [card_eq_zero.mp hx] at h

theorem fullBuild (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (C_sub : C ⊆ H) (outside : ∀ x ∈ H, x ∉ C → Pure R H x) (z : V) :
    ∃ M, Pack R C M ∧ M.card = total R H ∧
      ∀ u ∈ H, (u = z ∨ ∀ i ∈ singles R H, ¬R i u) → Free M u := by
  have inside : ∀ i, i ∉ H → ∀ u ∈ H, R i u → u ∈ C := by
    intro i li u hu r
    by_contra h
    exact li (outside u hu h i (g.sym r))
  obtain ⟨M,p,n,f,_⟩ := build g sh no _ (Subset.refl _) z C_sub
    (fun i _ li _ _ => inside i li)
    (fun i hi u r => inside i (single hi).1 u ((single hi).2.2 u r) r)
  exact ⟨M,p,n,f⟩

theorem freePure (g : Graph R H) (px : Pure R H x) :
    ∀ i ∈ singles R H, ¬R i x := fun i hi r => (single hi).1 (px i (g.sym r))

theorem twoPure (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) (px : Pure R H x) (py : Pure R H y)
    (zero : total R H = 0 → ∀ u ∈ H, Pure R H u) : False := by
  obtain ⟨size,all⟩ := pureInfo g hx px
  let C := (H.erase x).erase y
  have sizeC : C.card = 2 := by
    have m : y ∈ H.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    unfold C
    rw [card_erase_of_mem m,card_erase_of_mem hx,size]
  have sub : C ⊆ H := Subset.trans (erase_subset ..) (erase_subset ..)
  have out : ∀ u ∈ H, u ∉ C → Pure R H u := by
    simp only [C,mem_erase]
    grind only
  have sx : Safe R C x y := by
    right
    intro u r
    have := g.ne r
    have := px u r
    simp only [C,mem_erase]
    grind only
  have sy : Safe R C y x := by
    right
    intro u r
    have := g.ne r
    have := py u r
    simp only [C,mem_erase]
    grind only
  have xy := all y hy ne.symm
  by_cases z : total R H = 0
  · obtain ⟨u,v,uv,eq⟩ := card_eq_two.mp sizeC
    have uc : u ∈ C := by simp [eq]
    have vc : v ∈ C := by simp [eq]
    have r := (pureInfo g (sub uc) (zero z u (sub uc))).2 v (sub vc) uv.symm
    obtain ⟨p,n⟩ := (emptyPack (C := C)).add xy sx sy (by simp [Free]) (by simp [Free])
    simp only [C,mem_erase] at uc vc
    obtain ⟨q,m⟩ := p.add r (.inl (by simp [eq])) (.inl (by simp [eq]))
      (by simp [Free,uc.1,uc.2.1]) (by simp [Free,vc.1,vc.2.1])
    exact no (donePack q (by omega) (by rw [m,n,card_empty]; omega))
  obtain ⟨M,p,n,f⟩ := fullBuild g sh no sub out x
  obtain ⟨q,m⟩ := p.add xy sx sy (f x hx (.inl rfl)) (f y hy (.inr (freePure g py)))
  exact no (donePack q (by omega) (by omega))


omit [DecidableEq V] [Fintype V] in
theorem sumLower (A : Finset V) (f : V → ℕ) (n : ℕ) (h : ∀ i ∈ A, n ≤ f i) :
    A.card * n ≤ ∑ i ∈ A, f i := by
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum h

theorem impossiblePure (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (hx : x ∈ H) (px : Pure R H x) : False := by
  obtain ⟨size,all⟩ := pureInfo g hx px
  have inc := incidence g
  let f := fun u => (lowNb R H u).card
  have part : ∀ u ∈ H, (∑ z ∈ H.erase u, f z) + f u = ∑ z ∈ H, f z :=
    fun u hu => sum_erase_add _ _ hu
  change ∑ z ∈ H, f z ≤ 2 * total R H at inc
  by_cases t : 2 ≤ total R H
  · obtain ⟨y,r,ny,_⟩ := g.big hx x x
    have hy := px y r
    obtain ⟨M,p,n,fr⟩ := fullBuild g sh no (erase_subset x H)
      (by intro u hu h; simp [hu] at h; exact h.symm ▸ px) y
    have sx : Safe R (H.erase x) x y := .inr fun z rz =>
      .inr (mem_erase.mpr ⟨(g.ne rz).symm,px z rz⟩)
    obtain ⟨q,m⟩ := p.add r sx (.inl (mem_erase.mpr ⟨ny,hy⟩))
      (fr x hx (.inr (freePure g px))) (fr y hy (.inl rfl))
    exact no (donePack q (by omega) (by rw [card_erase_of_mem hx]; omega))
  have ex : ∃ y ∈ H.erase x, f y = 0 := by
    by_contra! hn
    have b := sumLower (H.erase x) f 1 (fun u hu => Nat.one_le_iff_ne_zero.mpr (hn u hu))
    rw [card_erase_of_mem hx,size] at b
    have := part x hx
    omega
  obtain ⟨y,hy,zero⟩ := ex
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  apply twoPure g sh no hx hy ne.symm px (pureZero zero)
  intro eq u hu
  have := part u hu
  apply pureZero
  change f u = 0
  omega


theorem saveSingle {s : V} (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (hx : x ∈ H) (hs : s ∈ singles R H) (r : R x s)
    (unique : ∀ i, i ∉ H → R x i → i = s) (z : V) :
    ∃ M, Pack R (H.erase x) M ∧ M.card = total R H ∧
      ∀ u ∈ H, u ≠ x → (u = z ∨ ∀ i ∈ singles R H, R i u → i = s) → Free M u := by
  let A := (singles R H).erase s
  have cov : ∀ i j, i ∉ H → j ∉ H → R i j → ∀ u ∈ H, R i u → u ∈ H.erase x := by
    intro i j li lj rij u hu ri
    refine mem_erase.mpr ⟨?_,hu⟩
    rintro rfl
    have is := unique i li (g.sym ri)
    exact lj ((single hs).2.2 j (is ▸ rij))
  have cov' : ∀ i ∈ A, ∀ u, R i u → u ∈ H.erase x := by
    intro i hi u ru
    obtain ⟨ne,m⟩ := mem_erase.mp hi
    have h := single m
    refine mem_erase.mpr ⟨?_,h.2.2 u ru⟩
    rintro rfl
    exact ne (unique i h.1 (g.sym ru))
  obtain ⟨M,p,n,f,d⟩ := build g sh no A (erase_subset ..) z (erase_subset ..) cov cov'
  have fx := f x hx (.inr (by
    intro i hi ri
    exact (mem_erase.mp (cov' i hi x ri)).1 rfl))
  have sx : Safe R (H.erase x) x s := by
    right
    intro i ri
    by_cases m : i ∈ H
    · exact .inr (mem_erase.mpr ⟨(g.ne ri).symm,m⟩)
    exact .inl (unique i m ri)
  have ss : Safe R (H.erase x) s x := by
    right
    intro i ri
    by_cases e : i = x
    · exact .inl e
    exact .inr (mem_erase.mpr ⟨e,(single hs).2.2 i ri⟩)
  obtain ⟨q,m⟩ := p.add r sx ss fx (d s hs (by simp [A]))
  refine ⟨_,q,?_,?_⟩
  · unfold A at n
    rw [card_erase_of_mem hs] at n
    have := card_ne_zero_of_mem hs
    unfold total
    omega
  intro u hu ux e
  have us : u ≠ s := by
    rintro rfl
    exact (single hs).1 hu
  simp [Free,ux,us]
  apply f u hu
  rcases e with e|h
  · exact .inl e
  right
  intro i hi ri
  exact (mem_erase.mp hi).1 (h i (mem_erase.mp hi).2 ri)

theorem uniqueLow {s : V} (one : (lowNb R H x).card = 1) (ls : s ∉ H) (r : R x s) :
    ∀ i, i ∉ H → R x i → i = s :=
  fun _ li ri => card_le_one_iff.mp one.le (mem_low.mpr ⟨li,ri⟩) (mem_low.mpr ⟨ls,r⟩)

theorem nextHigh (g : Graph R H) (hx : x ∈ H) (one : (lowNb R H x).card = 1) (w : V) :
    ∃ y ∈ H, R x y ∧ y ≠ w := by
  obtain ⟨s,hs⟩ := card_eq_one.mp one
  obtain ⟨y,r,n,d⟩ := g.big hx s w
  refine ⟨y,?_,r,d⟩
  by_contra ly
  have : y ∈ lowNb R H x := mem_low.mpr ⟨ly,r⟩
  simp [hs,n] at this

theorem boundAtOne (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (hx : x ∈ H) (one : (lowNb R H x).card = 1) :
    total R H + 1 < H.card := by
  by_contra! small
  by_cases has : ∃ s ∈ singles R H, R x s
  · obtain ⟨s,hs,r⟩ := has
    obtain ⟨M,p,n,_⟩ := saveSingle g sh no hx hs r (uniqueLow one (single hs).1 r) x
    have pos : 0 < total R H :=
      Nat.add_pos_right _ (card_pos.mpr (show (singles R H).Nonempty from ⟨s,hs⟩))
    exact no (donePack p (by omega) (by rw [card_erase_of_mem hx]; omega))
  obtain ⟨y,hy,r,_⟩ := nextHigh g hx one x
  obtain ⟨M,p,n,f⟩ := fullBuild g sh no (Subset.refl H) (by grind only) y
  have fx := f x hx (.inr (fun i hi ri => has ⟨i,hi,g.sym ri⟩))
  obtain ⟨q,m⟩ := p.add r (.inl hx) (.inl hy) fx (f y hy (.inl rfl))
  exact no (donePack q (by omega) (by omega))

theorem finishSingle (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (all : ∀ u ∈ H, (lowNb R H u).card = 1)
    (sz : H.card = 4) (tt : total R H = 2) (pos : (singles R H).Nonempty) : False := by
  obtain ⟨s,hs⟩ := pos
  obtain ⟨ls,⟨x,rx⟩,a⟩ := single hs
  obtain ⟨y,yx,b⟩ := g.low ls rx
  have ry := (b y).mpr (.inr rfl)
  have hx := a x rx
  have hy := a y ry
  obtain ⟨z,hz,r,zx⟩ := nextHigh g hy (all y hy) x
  obtain ⟨M,p,n,f⟩ := saveSingle g sh no hx hs (g.sym rx)
    (uniqueLow (all x hx) ls (g.sym rx)) z
  have fy := f y hy yx (.inr (fun i hi ri =>
    uniqueLow (all y hy) ls (g.sym ry) i (single hi).1 (g.sym ri)))
  obtain ⟨q,m⟩ := p.add r (.inl (mem_erase.mpr ⟨yx,hy⟩)) (.inl (mem_erase.mpr ⟨zx,hz⟩))
    fy (f z hz zx (.inl rfl))
  exact no (donePack q (by omega) (by rw [card_erase_of_mem hx]; omega))


theorem finishPairs (g : Graph R H) (sh : Short R H) (no : ¬Win R)
    (all : ∀ u ∈ H, (lowNb R H u).card = 1)
    (sz : H.card = 4) (tt : total R H = 2) (none : ¬(singles R H).Nonempty) : False := by
  have pp := pairPack (C := H) g sh (fun _ _ _ _ _ _ h _ => h)
  have count : (pairs R H).card = 2 := by
    simpa [total,not_nonempty_iff_eq_empty.mp none] using tt
  have win : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H,
      c ≠ a → c ≠ b → d ≠ a → d ≠ b → R a b → R c d → False := by
    intro a ha b hb c hc d hd ca cb da db r t
    obtain ⟨p,n⟩ := pp.add r (.inl ha) (.inl hb) (pairFree g (.inl ha)) (pairFree g (.inl hb))
    obtain ⟨q,m⟩ := p.add t (.inl hc) (.inl hd)
      (by simp [Free,ca,cb]; exact pairFree g (.inl hc))
      (by simp [Free,da,db]; exact pairFree g (.inl hd))
    exact no (donePack q (by omega) (by omega))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨b,hb,r,ba⟩ := nextHigh g ha (all a ha) a
  have hba := mem_erase.mpr ⟨ba,hb⟩
  have n : ((H.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hba,card_erase_of_mem ha,sz]
  obtain ⟨c,d,cd,e⟩ := card_eq_two.mp n
  have cs : c ∈ (H.erase a).erase b := by simp [e]
  have ds : d ∈ (H.erase a).erase b := by simp [e]
  simp only [mem_erase] at cs ds
  obtain ⟨cb,ca,hc⟩ := cs
  obtain ⟨db,da,hd⟩ := ds
  have h : ∀ u ∈ H, u = a ∨ u = b ∨ u = c ∨ u = d := by
    intro u hu
    by_cases ua : u = a
    · exact .inl ua
    by_cases ub : u = b
    · exact .inr (.inl ub)
    have m := mem_erase.mpr ⟨ub,mem_erase.mpr ⟨ua,hu⟩⟩
    rw [e] at m
    exact .inr (.inr (by simpa using m))
  have nt : ¬ R c d := win a ha b hb c hc d hd ca cb da db r
  have nt' : ¬ R d c := fun t => nt (g.sym t)
  obtain ⟨u,hu,cu,ub⟩ := nextHigh g hc (all c hc) b
  obtain ⟨v,hv,dv,va⟩ := nextHigh g hd (all d hd) a
  have ua : u = a := by have := g.ne cu; have := h u hu; grind only
  have vb : v = b := by have := g.ne dv; have := h v hv; grind only
  subst u v
  exact win c hc a ha d hd b hb cd.symm da cb.symm ba cu dv

theorem shortWin (g : Graph R H) (nz : ∃ i j, R i j) (sh : Short R H) : Win R := by
  by_contra no
  have pos : H.Nonempty := by
    obtain ⟨i,j,r⟩ := nz
    by_cases hi : i ∈ H
    · exact ⟨i,hi⟩
    by_cases hj : j ∈ H
    · exact ⟨j,hj⟩
    obtain ⟨k,kj,eq⟩ := g.low hi r
    refine ⟨k,?_⟩
    by_contra hk
    exact kj (sh hk hi hj (g.sym ((eq k).mpr (.inr rfl))) r)
  obtain ⟨v,hv⟩ := pos
  obtain ⟨M,p,n,_⟩ := fullBuild g sh no (Subset.refl H) (by grind only) v
  have less : total R H < H.card := by
    by_contra! h
    have := card_pos.mpr (show H.Nonempty from ⟨v,hv⟩)
    exact no (donePack p (by omega) (by omega))
  let f := fun u => (lowNb R H u).card
  have positive : ∀ u ∈ H, 1 ≤ f u := by
    intro u hu
    by_contra! h
    have z : f u = 0 := by omega
    exact impossiblePure g sh no hu (pureZero z)
  have inc := incidence g
  change ∑ z ∈ H, f z ≤ 2 * total R H at inc
  have ex : ∃ u ∈ H, f u = 1 := by
    by_contra! h
    have b := sumLower H f 2 (by
      intro u hu
      have := positive u hu
      have := h u hu
      omega)
    omega
  obtain ⟨u,hu,one⟩ := ex
  have b := boundAtOne g sh no hu one
  have lower := sumLower H f 1 positive
  have := g.size
  have sz : H.card = 4 := by omega
  have tt : total R H = 2 := by omega
  have all : ∀ i ∈ H, f i = 1 := by
    intro i hi
    have eq := sum_erase_add H f hi
    have lo := sumLower (H.erase i) f 1 (fun j hj => positive j (mem_erase.mp hj).2)
    rw [card_erase_of_mem hi] at lo
    have := positive i hi
    omega
  by_cases h : (singles R H).Nonempty
  · exact finishSingle g sh no all sz tt h
  exact finishPairs g sh no all sz tt h

theorem graphWin (g : Graph R H) (nz : ∃ i j, R i j) : Win R :=
  reduce (fun _ g' nz' sh => shortWin g' nz' sh) univ g nz (fun _ _ _ => mem_univ _)


omit [Fintype V] in
theorem incident {e : Finset V} (size : e.card = 2) (h : x ∈ e) :
    ∃ y, x ≠ y ∧ e = {x,y} := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp size
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨b,ab,rfl⟩
  exact ⟨a,ab.symm,by ext; simp [or_comm]⟩

def Adj (E : Family V) (i j : V) := ({i,j} : Finset V) ∈ E

def vertices (E : Family V) := E.biUnion fun e => e

def star (E : Family V) (i : V) := E.filter fun e => i ∈ e

def hubs (E : Family V) := (vertices E).filter fun i => 3 ≤ (star E i).card

variable {E : Family V}

omit [Fintype V] in
theorem inVertices {e : Finset V} (he : e ∈ E) (hi : x ∈ e) : x ∈ vertices E :=
  mem_biUnion.mpr ⟨e,he,hi⟩

omit [Fintype V] in
theorem makeGraph (two : ∀ e ∈ E, e.card = 2) (deg : ∀ i ∈ vertices E, 2 ≤ (star E i).card)
    (sz : (hubs E).card ≤ 4) : Graph (Adj E) (hubs E) := by
  have ne : ∀ {i j}, Adj E i j → i ≠ j := by
    intro i j r eq
    subst j
    have h := two {i,i} r
    simp at h
  have mem : ∀ {i j}, Adj E i j ↔ ({i,j} : Finset V) ∈ star E i := by
    intro i j
    simp [star,Adj]
  refine ⟨?_,ne,?_,?_,sz⟩
  · intro i j r
    have eq : ({j,i} : Finset V) = {i,j} := by ext; simp [or_comm]
    unfold Adj
    rw [eq]
    exact r
  · intro i j li r
    have m := mem.mp r
    have hi : i ∈ vertices E := inVertices (show ({i,j} : Finset V) ∈ E from r) (by simp)
    have lb := deg i hi
    have ub : ¬ 3 ≤ (star E i).card := fun h => li (mem_filter.mpr ⟨hi,h⟩)
    have n : ((star E i).erase {i,j}).card = 1 := by
      rw [card_erase_of_mem m]
      omega
    obtain ⟨e,eq⟩ := card_eq_one.mp n
    have he : e ∈ (star E i).erase {i,j} := by simp [eq]
    obtain ⟨diff,hm⟩ := mem_erase.mp he
    obtain ⟨he,ie⟩ := mem_filter.mp hm
    obtain ⟨k,ik,rfl⟩ := incident (two _ he) ie
    have kj : k ≠ j := by rintro rfl; contradiction
    refine ⟨k,kj,fun z => ⟨?_,?_⟩⟩
    · intro rz
      have zi := (ne rz).symm
      by_cases zj : z = j
      · exact .inl zj
      have d : ({i,z} : Finset V) ≠ {i,j} := by
        intro e
        have h : z ∈ ({i,j} : Finset V) := by rw [← e]; simp
        simp [zi,zj] at h
      have h := mem_erase.mpr ⟨d,mem.mp rz⟩
      rw [eq,mem_singleton] at h
      have q : z ∈ ({i,k} : Finset V) := by rw [← h]; simp
      exact .inr (by simpa [zi] using q)
    rintro (rfl|rfl)
    · exact r
    exact he
  intro i hi a b
  have bound : 3 ≤ (star E i).card := (mem_filter.mp hi).2
  by_contra! bad
  have sub : star E i ⊆ {({i,a} : Finset V),{i,b}} := by
    intro e m
    obtain ⟨he,ie⟩ := mem_filter.mp m
    obtain ⟨j,_,rfl⟩ := incident (two _ he) ie
    have h := bad j he
    by_cases ja : j = a
    · simp [ja]
    simp [h ja]
  have lim := (card_le_card sub).trans card_le_two
  omega

omit [Fintype V] in
theorem hit {e : Finset V} (two : ∀ f ∈ E, f.card = 2) (he : e ∈ E)
    (hx : x ∈ e) (safe : Safe (Adj E) C x y) (d : e ≠ {x,y}) :
    (e ∩ (C ∩ vertices E)).Nonempty := by
  obtain ⟨z,_,rfl⟩ := incident (two _ he) hx
  rcases safe with h|h
  · exact ⟨x, mem_inter.mpr ⟨hx,mem_inter.mpr ⟨h,inVertices he hx⟩⟩⟩
  have hz : z ∈ ({x,z} : Finset V) := by simp
  have zc := (h z he).resolve_left (by rintro rfl; contradiction)
  exact ⟨z,mem_inter.mpr ⟨hz,mem_inter.mpr ⟨zc,inVertices he hz⟩⟩⟩

theorem solve (pos : E.Nonempty) (two : ∀ e ∈ E, e.card = 2)
    (deg : ∀ i ∈ vertices E, 2 ≤ (star E i).card) (sz : (hubs E).card ≤ 4) :
    ∃ (M : Family V) (C : Finset V), M.Nonempty ∧ M ⊆ E ∧ C ⊆ vertices E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ vertices M).Nonempty → (e ∩ C).Nonempty) := by
  obtain ⟨e,he⟩ := pos
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp (two e he)
  obtain ⟨C,M,p,m,n⟩ := graphWin (makeGraph two deg sz) ⟨i,j,he⟩
  refine ⟨M,C ∩ vertices E,m,?_,inter_subset_right,
    (card_le_card inter_subset_left).trans n,p.sep,?_⟩
  · intro e h
    obtain ⟨x,y,rfl,r,_⟩ := p.edge e h
    exact r
  intro e h touch
  obtain ⟨he,nm⟩ := mem_sdiff.mp h
  obtain ⟨u,hu⟩ := touch
  obtain ⟨ue,um⟩ := mem_inter.mp hu
  obtain ⟨f,hf,uf⟩ := mem_biUnion.mp um
  obtain ⟨x,y,rfl,_,sx,sy⟩ := p.edge _ hf
  simp only [mem_insert,mem_singleton] at uf
  have d : e ≠ {x,y} := by rintro rfl; contradiction
  rcases uf with hu|hu
  · subst u
    exact hit two he ue sx d
  subst u
  have eq : ({y,x} : Finset V) = {x,y} := by ext; simp [or_comm]
  exact hit two he ue sy (by rwa [eq])

end Anchor

open Finset
namespace TuzaProof
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev F (V : Type) := Finset (Finset V)
def T (D : F V) := (univ : Finset V).powersetCard 3 |>.filter (fun t => t.powersetCard 2 ⊆ D)
def Pack (D P : F V) := P ⊆ T D ∧ ∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1
def Cov (D B : F V) := B ⊆ D ∧ ∀ t ∈ T D, ∃ e ∈ B, e ⊆ t
def Opt (D P B : F V) := Pack D P ∧ Cov D B ∧
  (∀ P', Pack D P' → P'.card ≤ P.card) ∧ (∀ B', Cov D B' → B.card ≤ B'.card)
def Slack (D : F V) := ∃ P B, Pack D P ∧ Cov D B ∧ B.card + 1 ≤ 2 * P.card
def Blocks (D L : F V) :=
  (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
  (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
  (∀ t ∈ T D, ∃ K ∈ L, t ⊆ K)
def BP (D : F V) := ∃ L, Blocks D L
def Good (D : F V) := Slack D ∨ BP D
def Det (D : F V) (K : Finset V) :=
  K.powersetCard 2 ⊆ D ∧ ∀ t ∈ T D, 2 ≤ (t ∩ K).card → t ⊆ K
variable {D L B P R A X Y : F V} {K W e t u Q Z : Finset V}

lemma mt : t ∈ T D ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ D := by
  simp [T]

lemma mono {a b : Finset V} (h : a ⊆ b) : a.powersetCard 2 ⊆ b.powersetCard 2 := by
  intro f hf
  obtain ⟨s,c⟩ := mem_powersetCard.mp hf
  exact mem_powersetCard.mpr ⟨s.trans h,c⟩

lemma tm (h : Y ⊆ X) : T Y ⊆ T X := by
  intro f hf
  obtain ⟨s,c⟩ := mt.mp hf
  exact mt.mpr ⟨s,c.trans h⟩

lemma small (s : t ⊆ K) (r : u ⊆ W) (h : (K ∩ W).card ≤ 1) :
    (t ∩ u).card ≤ 1 :=
  (card_le_card (inter_subset_inter s r)).trans h

lemma join (p : Pack D P) (r : Pack D R)
    (h : ∀ t ∈ P, ∀ u ∈ R, (t ∩ u).card ≤ 1) :
    Pack D (P ∪ R) ∧ (P ∪ R).card = P.card + R.card := by
  refine ⟨⟨union_subset p.1 r.1, ?_⟩, card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro a ha b hb ab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact p.2 a ha b hb ab
    · exact h a ha b hb
    · rw [inter_comm]
      exact h b hb a ha
    · exact r.2 a ha b hb ab
  · intro a ha hb
    have f := h a ha a hb
    rw [inter_self, (mt.mp (p.1 ha)).1] at f
    omega

lemma one (h : t ∈ T D) : Pack D {t} := by
  simp [Pack,h]

lemma ins (p : Pack D P) (h : t ∈ T D) (a : ∀ w ∈ P, (w ∩ t).card ≤ 1) :
    Pack D (insert t P) ∧ (insert t P).card = P.card + 1 := by
  simpa using join p (one h) (by simpa using a)

lemma chooseTwo (h : (K ∩ e).card ≤ 2) (c : 4 ≤ K.card) :
    ∃ f ⊆ K, f.card = 2 ∧ K ∩ e ⊆ f := by
  have d := card_sdiff_add_card_inter K e
  obtain ⟨g,hg,cg⟩ := le_card_iff_exists_subset_card.mp
    (show 2 - (K ∩ e).card ≤ (K \ e).card by omega)
  have dg : Disjoint g (K ∩ e) := by
    rw [disjoint_left]
    intro x hx he
    exact (mem_sdiff.mp (hg hx)).2 (mem_inter.mp he).2
  refine ⟨g ∪ (K ∩ e), union_subset (hg.trans sdiff_subset) inter_subset_left, ?_, subset_union_right⟩
  rw [card_union_of_disjoint dg]
  omega

def Avoid (Q Z t : Finset V) := ∀ u : Finset V, u ⊆ Q ∪ Z → (u \ Q).card ≤ 1 → (t ∩ u).card ≤ 1

lemma localPack (c : K.card = 4 ∨ K.card = 5) (q : (K ∩ Q).card ≤ 1)
    (z : Z.card ≤ 2) (kd : K.powersetCard 2 ⊆ D) :
    ∃ P, Pack D P ∧ (∀ t ∈ P, t ⊆ K ∧ Avoid Q Z t) ∧ P.card = K.card - 3 := by
  have aux : ∀ s : Finset V, s ⊆ K → s.card = 3 → s ∈ T D :=
    fun s hs cs => mt.mpr ⟨cs,(mono hs).trans kd⟩
  have av : ∀ t : Finset V, t ⊆ K \ Q → Avoid Q Z t := by
    intro t ht u _ cu
    apply le_trans _ cu
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨b,(mem_sdiff.mp (ht a)).2⟩
  have d := card_sdiff_add_card_inter K Q
  rcases c with c|c
  · obtain ⟨s,hs,cs⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ (K \ Q).card by omega)
    have sk := hs.trans sdiff_subset
    exact ⟨{s},one (aux _ sk cs), by simpa using And.intro sk (av s hs), by simp [c]⟩
  obtain ⟨a,ha,hac⟩ := le_card_iff_exists_subset_card.mp (show 4 ≤ (K \ Q).card by omega)
  have ak := ha.trans sdiff_subset
  have dz := card_le_card_sdiff_add_card (s := a) (t := Z)
  obtain ⟨f,hf,cf⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (a \ Z).card by omega)
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp cf
  have xh := mem_sdiff.mp (hf (by simp : x ∈ ({x,y} : Finset V)))
  have yh := mem_sdiff.mp (hf (by simp : y ∈ ({x,y} : Finset V)))
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card (show a.card < K.card by omega)
  have bx : b ≠ x := by grind
  have by' : b ≠ y := by grind
  have s := (erase_subset x a).trans ha
  have t : ({b,x,y} : Finset V) ⊆ K := by simp [insert_subset_iff,hb,ak xh.1,ak yh.1]
  have h1 := aux _ (s.trans sdiff_subset) (by rw [card_erase_of_mem xh.1,hac])
  have h2 := aux _ t (card_eq_three.mpr ⟨_,_,_,bx,by',xy,rfl⟩)
  have h3 : ((a.erase x) ∩ ({b,x,y} : Finset V)).card ≤ 1 := by
    rw [card_le_one]
    simp only [mem_inter,mem_erase,mem_insert,mem_singleton]
    grind
  have h4 : Avoid Q Z {b,x,y} := by
    intro u hu _
    have xn := (mem_sdiff.mp (ha xh.1)).2
    have yn := (mem_sdiff.mp (ha yh.1)).2
    rw [card_le_one]
    simp only [mem_inter,mem_insert,mem_singleton]
    have xu : x ∉ u := fun h => (mem_union.mp (hu h)).elim xn xh.2
    have yu : y ∉ u := fun h => (mem_union.mp (hu h)).elim yn yh.2
    grind
  obtain ⟨p,cp⟩ := ins (one h1) h2 (by simpa using h3)
  refine ⟨_,p,?_,by rw [cp,card_singleton,c]⟩
  simp [t,h4,s.trans sdiff_subset,av _ s]


lemma localCov (c : K.card = 4 ∨ K.card = 5) (kd : K.powersetCard 2 ⊆ D)
    (ce : e.card = 2) :
    ∃ B ⊆ D, (∀ t ⊆ K, t.card = 3 → ∃ f ∈ B, f ⊆ t) ∧
      (e ⊆ K → e ∈ B) ∧ B.card ≤ 2 * (K.card - 3) := by
  obtain ⟨f,hf,cf,ef⟩ := chooseTwo (K := K) (e := e)
    ((card_le_card inter_subset_right).trans ce.le) (by omega)
  refine ⟨insert f ((K \ f).powersetCard 2),insert_subset
    (kd (mem_powersetCard.mpr ⟨hf,cf⟩)) ((mono sdiff_subset).trans kd),?_,?_,?_⟩
  · intro s hs cs
    by_cases fs : f ⊆ s
    · exact ⟨f,mem_insert_self ..,fs⟩
    have d := card_sdiff_add_card_inter s f
    have lt : (s ∩ f).card < f.card := by
      by_contra! le
      have eq := eq_of_subset_of_card_le inter_subset_right le
      exact fs (eq ▸ (inter_subset_left : s ∩ f ⊆ s))
    obtain ⟨g,hg,cg⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (s \ f).card by omega)
    refine ⟨g,mem_insert_of_mem (mem_powersetCard.mpr ⟨?_,cg⟩),hg.trans sdiff_subset⟩
    intro x hx
    exact mem_sdiff.mpr ((mem_sdiff.mp (hg hx)).imp_left (fun h => hs h))
  · intro h
    rw [inter_eq_right.mpr h] at ef
    rw [eq_of_subset_of_card_le ef (by omega)]
    exact mem_insert_self ..
  · apply (card_insert_le _ _).trans
    rw [card_powersetCard,card_sdiff_of_subset hf,cf]
    rcases c with h|h <;> rw [h] <;> decide

lemma assemble (h : ∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D)
    (d : ∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1)
    (q : ∀ K ∈ L, (K ∩ Q).card ≤ 1) (z : Z.card ≤ 2) (f : Finset V → Finset V) (ce : ∀ K ∈ L, (f K).card = 2) :
    ∃ P B, Pack D P ∧ B ⊆ D ∧ (∀ t ∈ P, (∃ K ∈ L, t ⊆ K) ∧ Avoid Q Z t) ∧
      (∀ K ∈ L, (∀ t ⊆ K, t.card = 3 → ∃ f ∈ B, f ⊆ t) ∧ (f K ⊆ K → f K ∈ B)) ∧
      B.card ≤ 2 * P.card := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [Pack]⟩
  | @insert K L hK ih =>
    have l := fun {a : Finset V} (ha : a ∈ L) => (show a ∈ insert K L from mem_insert.mpr (Or.inr ha))
    have k := mem_insert_self K L
    obtain ⟨p,b,hp,hb,hpq,hbq,bc⟩ := ih (fun a ha => h a (l ha))
      (fun a ha b hb => d a (l ha) b (l hb)) (fun a ha => q a (l ha)) (fun a ha => ce a (l ha))
    obtain ⟨r,hr,hrq,rc⟩ := localPack (h K k).1 (q K k) z (h K k).2
    obtain ⟨a,ha,haq,ae,ac⟩ := localCov (h K k).1 (h K k).2 (ce K k)
    obtain ⟨pp,pc⟩ := join hp hr (by
      intro t ht u hu
      obtain ⟨W,hw,tw⟩ := (hpq t ht).1
      exact small tw (hrq u hu).1 (d W (l hw) K k (by grind)))
    refine ⟨_,_,pp,union_subset hb ha,?_,?_,?_⟩
    · intro t ht
      rcases mem_union.mp ht with ht|ht
      · obtain ⟨⟨W,hw,tw⟩,av⟩ := hpq t ht
        exact ⟨⟨W,l hw,tw⟩,av⟩
      exact ⟨⟨K,k,(hrq t ht).1⟩,(hrq t ht).2⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨fun t ht ct => (haq t ht ct).imp fun _ g => ⟨mem_union_right _ g.1,g.2⟩,
          fun h' => mem_union_right _ (ae h')⟩
      · exact ⟨fun t ht ct => ((hbq W hw).1 t ht ct).imp fun _ g => ⟨mem_union_left _ g.1,g.2⟩,
          fun h' => mem_union_left _ ((hbq W hw).2 h')⟩
    · have := card_union_le b a
      omega

lemma build (b : Blocks D L) (q : ∀ K ∈ L, (K ∩ Q).card ≤ 1)
    (z : Z.card ≤ 2) (ce : e.card = 2) :
    ∃ P B, Pack D P ∧ Cov D B ∧ B.card ≤ 2 * P.card ∧
      (∀ t ∈ P, Avoid Q Z t) ∧ (∀ K ∈ L, e ⊆ K → e ∈ B) := by
  obtain ⟨p,a,hp,ha,hpq,haq,c⟩ := assemble b.1 b.2.1 q z (fun _ => e) (fun _ _ => ce)
  refine ⟨_,_,hp,⟨ha,?_⟩,c,fun t ht => (hpq t ht).2,fun K hk => (haq K hk).2⟩
  intro t ht
  obtain ⟨K,hk,tk⟩ := b.2.2 t ht
  exact (haq K hk).1 t tk (mt.mp ht).1


def Pages (X : F V) (Q : Finset V) (B : F V) :=
  ((T X).erase Q).filter (fun t => (t ∩ Q).card = 2 ∧ Disjoint (t.powersetCard 2) B)

lemma page (h : t ∈ Pages X Q B) :
    t ∈ T X ∧ (t ∩ Q).card = 2 ∧ (t \ Q).card = 1 ∧ Disjoint (t.powersetCard 2) B := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have f := (mem_erase.mp a).2
  have := card_sdiff_add_card_inter t Q
  have := (mt.mp f).1
  exact ⟨f,b,by omega,c⟩

lemma sep (h : Y = X \ Q.powersetCard 2) (a : K.powersetCard 2 ⊆ Y) :
    (K ∩ Q).card ≤ 1 := by
  by_contra! hh
  obtain ⟨f,hf,cf⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (K ∩ Q).card by omega)
  rw [h] at a
  exact (mem_sdiff.mp (a (mem_powersetCard.mpr ⟨hf.trans inter_subset_left,cf⟩))).2
    (mem_powersetCard.mpr ⟨hf.trans inter_subset_right,cf⟩)

lemma splitT (h : Y = X \ Q.powersetCard 2) (c : Q.card = 3) (a : t ∈ T X) :
    t ∈ T Y ∨ t = Q ∨ t ∈ Pages X Q ∅ := by
  have ct := (mt.mp a).1
  by_cases l : (t ∩ Q).card ≤ 1
  · left
    rw [h]
    refine mt.mpr ⟨ct,fun e he => mem_sdiff.mpr ⟨(mt.mp a).2 he,fun he' => ?_⟩⟩
    obtain ⟨s,r⟩ := mem_powersetCard.mp he
    have := card_le_card (subset_inter s (mem_powersetCard.mp he').1)
    omega
  right
  by_cases eq : t = Q
  · exact Or.inl eq
  have lt : (t ∩ Q).card < 3 := by
    by_contra! g
    have i : t ∩ Q = t := eq_of_subset_of_card_le inter_subset_left (by omega)
    have j : t ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact eq (i.symm.trans j)
  exact Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,a⟩,by omega,by simp⟩)

lemma different (p : t ∈ Pages X Q B) (r : u ∈ Pages X Q B)
    (d : t ∩ Q ≠ u ∩ Q) (a : t \ Q ≠ u \ Q) : (t ∩ u).card ≤ 1 := by
  obtain ⟨_,ct,xt,_⟩ := page p
  obtain ⟨_,cu,xu,_⟩ := page r
  have sub : t ∩ u ⊆ Q := by
    intro x hx
    by_contra xq
    obtain ⟨ht,hu⟩ := mem_inter.mp hx
    have ft : {x} ⊆ t \ Q := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ht,xq⟩)
    have fu : {x} ⊆ u \ Q := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hu,xq⟩)
    exact a ((eq_of_subset_of_card_le ft (by simp [xt])).symm.trans
      (eq_of_subset_of_card_le fu (by simp [xu])))
  by_contra! gt
  exact d ((eq_of_subset_of_card_le (subset_inter inter_subset_left sub) (by omega)).symm.trans
    (eq_of_subset_of_card_le (subset_inter inter_subset_right sub) (by omega)))

lemma grouping (S : F V) (Q : Finset V) (ne : S.Nonempty) :
    (∃ t ∈ S, ∀ u ∈ S, u ∩ Q = t ∩ Q) ∨
    (∃ t ∈ S, ∀ u ∈ S, u \ Q = t \ Q) ∨
    ∃ t ∈ S, ∃ u ∈ S, t ∩ Q ≠ u ∩ Q ∧ t \ Q ≠ u \ Q := by
  obtain ⟨t,ht⟩ := ne
  by_cases f : ∀ u ∈ S, u ∩ Q = t ∩ Q
  · exact .inl ⟨t,ht,f⟩
  by_cases g : ∀ u ∈ S, u \ Q = t \ Q
  · exact .inr (.inl ⟨t,ht,g⟩)
  push Not at f g
  obtain ⟨u,hu,du⟩ := f
  obtain ⟨v,hv,dv⟩ := g
  right
  right
  by_cases i : u \ Q = t \ Q
  · by_cases j : v ∩ Q = t ∩ Q
    · exact ⟨u,hu,v,hv,by grind,by grind⟩
    exact ⟨v,hv,t,ht,j,dv⟩
  exact ⟨u,hu,t,ht,du,i⟩

lemma grow (h : Y = X \ Q.powersetCard 2) (q : Q ∈ T X) (p : Pack Y P) :
    Pack X (insert Q P) ∧ (insert Q P).card = P.card + 1 := by
  have y : Y ⊆ X := h ▸ sdiff_subset
  exact ins ⟨p.1.trans (tm y),p.2⟩ q (fun _ hw => sep h (mt.mp (p.1 hw)).2)

lemma star (q : Q ∈ T X) (p : t ∈ Pages X Q B)
    (f : ∀ u ∈ Pages X Q B, u \ Q = t \ Q) :
    ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ ∀ u ∈ Pages X Q B, u ⊆ K := by
  have := (mt.mp q).1
  have cx := (page p).2.2.1
  refine ⟨Q ∪ (t \ Q),?_,subset_union_left,?_⟩
  · rw [card_union_of_disjoint (by simp [disjoint_left]; tauto)]
    omega
  · intro u hu
    rw [← f u hu]
    intro x hx
    simp only [mem_union,mem_sdiff]
    tauto


lemma extraCov (h : Y = X \ Q.powersetCard 2) (q : Q ∈ T X) (b : Cov Y B)
    (A : F V) (a : ∃ e ∈ A, e ⊆ Q ∧ e.card = 2)
    (f : ∀ u ∈ Pages X Q B, ∃ e ∈ A, e ⊆ u ∧ e.card = 2) :
    ∃ C, Cov X C ∧ C.card ≤ B.card + A.card := by
  have y : Y ⊆ X := h ▸ sdiff_subset
  refine ⟨B ∪ (A ∩ X),⟨union_subset (b.1.trans y) inter_subset_right,?_⟩,
    (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)⟩
  intro t ht
  by_cases o : ∃ e ∈ B, e ⊆ t
  · exact o.imp fun _ g => ⟨mem_union_left _ g.1,g.2⟩
  have s : ∃ e ∈ A, e ⊆ t ∧ e.card = 2 := by
    rcases splitT h (mt.mp q).1 ht with i|rfl|i
    · exact (o (b.2 t i)).elim
    · exact a
    apply f
    exact mem_filter.mpr ⟨(mem_filter.mp i).1,(page i).2.1,disjoint_left.mpr
      fun e he eb => o ⟨e,eb,(mem_powersetCard.mp he).1⟩⟩
  obtain ⟨e,ea,et,ce⟩ := s
  exact ⟨e,mem_union_right _ (mem_inter.mpr ⟨ea,(mt.mp ht).2
    (mem_powersetCard.mpr ⟨et,ce⟩)⟩),et⟩

lemma hit4 (ck : K.card = 4) (ek : e ⊆ K) (ce : e.card = 2)
    (tk : t ⊆ K) (ct : t.card = 3) : e ⊆ t ∨ K \ e ⊆ t := by
  by_cases et : e ⊆ t
  · exact Or.inl et
  right
  have d := card_sdiff_add_card_inter t e
  have lt : (t ∩ e).card < 2 := by
    by_contra! g
    have i : t ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact et (i ▸ (inter_subset_left : t ∩ e ⊆ t))
  have s : t \ e ⊆ K \ e := by
    intro x hx
    exact mem_sdiff.mpr ((mem_sdiff.mp hx).imp_left fun h => tk h)
  have eq := eq_of_subset_of_card_le s (by rw [card_sdiff_of_subset ek]; omega)
  rw [← eq]
  exact sdiff_subset

lemma fullK (q : Q ∈ T X) (ck : K.card = 4) (qk : Q ⊆ K)
    (g : ∀ u ∈ Pages X Q ∅, u ⊆ K)
    (n : ¬ ∃ t ∈ Pages X Q ∅, ∀ u ∈ Pages X Q ∅, u ∩ Q = t ∩ Q)
    (p : t ∈ Pages X Q ∅) : K.powersetCard 2 ⊆ X := by
  have cq := (mt.mp q).1
  obtain ⟨u,pu,du⟩ := not_forall₂.mp (show ¬ ∀ u ∈ Pages X Q ∅, u ∩ Q = t ∩ Q from
    fun h => n ⟨t,p,h⟩)
  have kt := g t p
  have ku := g u pu
  have ct := (mt.mp (page p).1).1
  have cu := (mt.mp (page pu).1).1
  have ut : u ≠ t := by grind
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (K \ t).card = 1 by rw [card_sdiff_of_subset kt]; omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (K \ u).card = 1 by rw [card_sdiff_of_subset ku]; omega)
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (K \ Q).card = 1 by rw [card_sdiff_of_subset qk]; omega)
  have tq := (mem_erase.mp (mem_filter.mp p).1).1
  have uq := (mem_erase.mp (mem_filter.mp pu).1).1
  intro e he
  obtain ⟨ek,ce⟩ := mem_powersetCard.mp he
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp ce
  have cases : ({x,y} : Finset V) ⊆ Q ∨ ({x,y} : Finset V) ⊆ t ∨ ({x,y} : Finset V) ⊆ u := by
    simp only [Finset.ext_iff,mem_sdiff,mem_singleton,subset_iff,mem_insert] at ha hb hc ek kt ku qk ut tq uq ⊢
    grind
  rcases cases with i|i|i
  · exact (mt.mp q).2 (mono i (by simp [xy]))
  · exact (mt.mp (page p).1).2 (mono i (by simp [xy]))
  · exact (mt.mp (page pu).1).2 (mono i (by simp [xy]))

lemma fromBP (h : Y = X \ Q.powersetCard 2) (q : Q ∈ T X) (bp : BP Y) :
    Slack X ∨ (BP X ∧ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ Det X K) := by
  obtain ⟨L,b⟩ := bp
  have y : Y ⊆ X := h ▸ sdiff_subset
  have cq := (mt.mp q).1
  have qs := fun K hk => sep h (b.1 K hk).2
  obtain ⟨e,eq,ce⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ Q.card by omega)
  have single : ∀ f ⊆ Q, f.card = 2 → (∀ u ∈ Pages X Q ∅, f ⊆ u) → Slack X := by
    intro f fq cf all
    obtain ⟨P,B,p,a,c,_⟩ := build b qs (Z := ∅) (by simp) ce
    obtain ⟨r,cr⟩ := grow h q p
    refine ⟨_,insert f B,r,⟨insert_subset ((mt.mp q).2 (mem_powersetCard.mpr ⟨fq,cf⟩))
      (a.1.trans y),?_⟩,by have := card_insert_le f B; omega⟩
    intro t ht
    rcases splitT h cq ht with i|rfl|i
    · exact (a.2 t i).imp fun _ g => ⟨mem_insert_of_mem g.1,g.2⟩
    · exact ⟨_,mem_insert_self ..,fq⟩
    exact ⟨_,mem_insert_self ..,all t i⟩
  by_cases ne : (Pages X Q ∅).Nonempty
  case neg => exact .inl (single _ eq ce fun _ a => (ne ⟨_,a⟩).elim)
  by_cases n : ∃ t ∈ Pages X Q ∅, ∀ u ∈ Pages X Q ∅, u ∩ Q = t ∩ Q
  · obtain ⟨t,p,g⟩ := n
    exact .inl (single _ inter_subset_right (page p).2.1 (fun u hu => g u hu ▸ inter_subset_left))
  rcases (grouping _ Q ne).resolve_left n with ⟨t,p,f⟩|⟨t,p,u,r,d,a⟩
  · obtain ⟨K,ck,qk,g⟩ := star q p f
    have kx := fullK q ck qk g n p
    by_cases low : ∀ W ∈ L, (W ∩ K).card ≤ 1
    · right
      have alt : ∀ s ∈ T X, (∃ W ∈ L, s ⊆ W) ∨ s ⊆ K := by
        intro s hs
        rcases splitT h cq hs with i|rfl|i
        · exact .inl (b.2.2 _ i)
        · exact .inr qk
        exact .inr (g _ i)
      refine ⟨⟨insert K L,?_,?_,?_⟩,K,ck,qk,kx,?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl|hw
        · exact ⟨.inl ck,kx⟩
        exact ⟨(b.1 W hw).1,(b.1 W hw).2.trans y⟩
      · intro W hw U hu nu
        rcases mem_insert.mp hw with rfl|hwL <;> rcases mem_insert.mp hu with rfl|hu
        · contradiction
        · rw [inter_comm]; exact low _ hu
        · exact low _ hwL
        exact b.2.1 W hwL U hu nu
      · intro s hs
        rcases alt s hs with ⟨W,hw,sw⟩|sk
        · exact ⟨_,mem_insert_of_mem hw,sw⟩
        exact ⟨_,mem_insert_self ..,sk⟩
      · intro s hs large
        rcases alt s hs with ⟨W,hw,sw⟩|sk
        · have := small sw (Subset.refl K) (low W hw)
          omega
        exact sk
    push Not at low
    obtain ⟨W,hw,big⟩ := low
    obtain ⟨j,hj,cj⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ (W ∩ K).card by omega)
    obtain ⟨P,B,hp,hb,c,_,jb⟩ := build b qs (Z := ∅) (by simp) cj
    obtain ⟨rr,cr⟩ := grow h q hp
    have jk := hj.trans inter_subset_right
    have cf : (K \ j).card = 2 := by rw [card_sdiff_of_subset jk]; omega
    left
    refine ⟨_,insert (K \ j) B,rr,⟨insert_subset (kx (mem_powersetCard.mpr ⟨sdiff_subset,cf⟩))
      (hb.1.trans y),?_⟩,by have := card_insert_le (K \ j) B; omega⟩
    intro s hs
    by_cases sy : s ∈ T Y
    · exact (hb.2 s sy).imp fun _ i => ⟨mem_insert_of_mem i.1,i.2⟩
    have sk : s ⊆ K := by
      rcases (splitT h cq hs).resolve_left sy with rfl|i
      · exact qk
      exact g s i
    rcases hit4 ck jk cj sk (mt.mp hs).1 with i|i
    · exact ⟨_,mem_insert_of_mem (jb W hw (hj.trans inter_subset_left)),i⟩
    exact ⟨_,mem_insert_self ..,i⟩
  · left
    have z := card_union_le (t \ Q) (u \ Q)
    have ct := (page p).2.2.1
    have cu := (page r).2.2.1
    obtain ⟨P,B,hp,hb,c,av,_⟩ := build b qs
      (show ((t \ Q) ∪ (u \ Q)).card ≤ 2 by omega) ce
    have sub : ∀ s : Finset V, s \ Q ⊆ (t \ Q) ∪ (u \ Q) → s ⊆ Q ∪ ((t \ Q) ∪ (u \ Q)) := by
      intro s ss x hx
      by_cases xq : x ∈ Q
      · exact mem_union_left _ xq
      exact mem_union_right _ (ss (mem_sdiff.mpr ⟨hx,xq⟩))
    obtain ⟨pt,tc⟩ := ins (show Pack X P from ⟨hp.1.trans (tm y),hp.2⟩) (page p).1
      (fun w hw => av w hw t (sub t subset_union_left) ct.le)
    obtain ⟨pu,uc⟩ := ins pt (page r).1 (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact different p r d a
      exact av w hw u (sub u subset_union_right) cu.le)
    obtain ⟨C,hc,cc⟩ := extraCov h q hb (Q.powersetCard 2)
      ⟨e,mem_powersetCard.mpr ⟨eq,ce⟩,eq,ce⟩ (fun s i =>
      ⟨_,mem_powersetCard.mpr ⟨inter_subset_right,(page i).2.1⟩,inter_subset_left,(page i).2.1⟩)
    rw [card_powersetCard,cq] at cc
    norm_num at cc
    exact ⟨_,_,pu,hc,by omega⟩


lemma optimalSlack (o : Opt D P B) (s : Slack D) : B.card + 1 ≤ 2 * P.card := by
  obtain ⟨p,b,hp,hb,c⟩ := s
  have := o.2.2.1 p hp
  have := o.2.2.2 b hb
  omega

lemma completion (h : Y = X \ Q.powersetCard 2) (q : Q ∈ T X)
    (g : Good Y) (o : Opt Y P B) (r : Opt X R A) :
    A.card ≤ 2 * R.card ∧
    (A.card = 2 * R.card →
      (BP Y ∧ BP X ∧ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ Det X K) ∨
      (Slack Y ∧ P.card + 1 = R.card ∧ B.card + 3 = A.card ∧ B.card + 1 = 2 * P.card ∧
        (∀ e ∈ Q.powersetCard 2, ∃ t ∈ Pages X Q B, e ⊆ t) ∧
        ∃ t ∈ Pages X Q B, ∃ u ∈ Pages X Q B, t ∩ Q ≠ u ∩ Q ∧ t \ Q ≠ u \ Q ∧
          ∀ U : F V, Pack Y U → U.card = P.card →
            ∃ w ∈ U, 2 ≤ (w ∩ t).card ∨ 2 ≤ (w ∩ u).card)) := by
  have cq := (mt.mp q).1
  obtain ⟨e,eq,ce⟩ := le_card_iff_exists_subset_card.mp (show 2 ≤ Q.card by omega)
  rcases g with s|b
  case inr =>
    rcases fromBP h q b with sl|⟨bx,det⟩
    · have := optimalSlack r sl
      exact ⟨by omega,fun _ => by omega⟩
    obtain ⟨L,hL⟩ := bx
    obtain ⟨p,b',hp,hb,c,_⟩ := build hL (Q := ∅) (by simp) (Z := ∅) (by simp) ce
    have := r.2.2.1 _ hp
    have := r.2.2.2 _ hb
    exact ⟨by omega,fun _ => .inl ⟨b,⟨L,hL⟩,det⟩⟩
  have bs := optimalSlack o s
  obtain ⟨pr,cr⟩ := grow h q o.1
  have rp := r.2.2.1 _ pr
  have size : (Q.powersetCard 2).card = 3 := by rw [card_powersetCard,cq]; decide
  have bound : ∀ C : F V, (∃ e ∈ C, e ⊆ Q ∧ e.card = 2) →
      (∀ u ∈ Pages X Q B, ∃ e ∈ C, e ⊆ u ∧ e.card = 2) → A.card ≤ B.card + C.card := by
    intro C a b
    obtain ⟨_,hc,cc⟩ := extraCov h q o.2.1 C a b
    exact (r.2.2.2 _ hc).trans cc
  have cost := bound (Q.powersetCard 2) ⟨_,mem_powersetCard.mpr ⟨eq,ce⟩,eq,ce⟩
    (fun t ht => ⟨_,mem_powersetCard.mpr ⟨inter_subset_right,(page ht).2.1⟩,
      inter_subset_left,(page ht).2.1⟩)
  refine ⟨by omega,fun aa => .inr ⟨s,by omega,by omega,by omega,?_,?_⟩⟩
  · intro f hf
    by_contra no
    have cc : ((Q.powersetCard 2).erase f).card = 2 := by rw [card_erase_of_mem hf,size]
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((Q.powersetCard 2).erase f).card by omega)
    have ww := mem_powersetCard.mp (mem_erase.mp hw).2
    have := bound _ ⟨w,hw,ww⟩ (by
      intro t ht
      have ct := (page ht).2.1
      have ne : t ∩ Q ≠ f := fun he => no ⟨_,ht,he ▸ inter_subset_left⟩
      exact ⟨_,mem_erase.mpr ⟨ne,mem_powersetCard.mpr ⟨inter_subset_right,ct⟩⟩,
        inter_subset_left,ct⟩)
    omega
  · have ne : (Pages X Q B).Nonempty := by
      by_contra hn
      have := bound {e} ⟨_,mem_singleton_self _,eq,ce⟩ (fun _ ht => (hn ⟨_,ht⟩).elim)
      rw [card_singleton] at this
      omega
    rcases grouping _ Q ne with ⟨t,pt,d⟩|⟨t,pt,d⟩|⟨t,pt,u,pu,d,a⟩
    · have ct := (page pt).2.1
      have := bound {t ∩ Q} ⟨_,mem_singleton_self _,inter_subset_right,ct⟩
        (fun u hu => ⟨_,mem_singleton_self _,d u hu ▸ inter_subset_left,ct⟩)
      rw [card_singleton] at this
      omega
    · obtain ⟨K,ck,qk,gk⟩ := star q pt d
      have ek := eq.trans qk
      have cf : (K \ e).card = 2 := by rw [card_sdiff_of_subset ek]; omega
      have lim := bound {e,K \ e} ⟨_,mem_insert_self ..,eq,ce⟩ (by
        intro u hu
        rcases hit4 ck ek ce (gk u hu) (mt.mp (page hu).1).1 with i|i
        · exact ⟨_,mem_insert_self ..,i,ce⟩
        exact ⟨_,by simp,i,cf⟩)
      have := card_insert_le e ({K \ e} : F V)
      rw [card_singleton] at this
      omega
    refine ⟨_,pt,_,pu,d,a,?_⟩
    intro U hu cu
    by_contra nh
    push Not at nh
    have y : Y ⊆ X := h ▸ sdiff_subset
    obtain ⟨hp,cp⟩ := ins (show Pack X U from ⟨hu.1.trans (tm y),hu.2⟩)
      (page pt).1 (fun w hw => by have := (nh w hw).1; omega)
    obtain ⟨hr,cc⟩ := ins hp (page pu).1 (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact different pt pu d a
      have := (nh w hw).2
      omega)
    have := r.2.2.1 _ hr
    omega

def link (D : F V) (v : V) := D.filter fun e => v ∉ e ∧ insert v e ∈ T D
def nbr (D : F V) (v : V) := (univ : Finset V).filter fun x => x ≠ v ∧ ({v,x} : Finset V) ∈ D
def deg (G : F V) (x : V) := (G.filter fun e => x ∈ e).card
def ends (D : F V) := D.biUnion id
def high (D : F V) := D.filter fun e => 3 ≤ ((T D).filter fun t => e ⊆ t).card
def spoke (v x : V) : Finset V := {v,x}
def Residue (D M : F V) (v : V) := D.filter fun e => v ∉ e ∧ e ∉ M

variable {v x y z : V} {M : F V} {S : Finset V}

lemma pairEdge (ht : t ∈ T D) (hx : x ∈ t) (hy : y ∈ t) (n : x ≠ y) :
    ({x,y} : Finset V) ∈ D := by
  exact (mt.mp ht).2 (mem_powersetCard.mpr ⟨by simp [insert_subset_iff,hx,hy],card_pair n⟩)

lemma linkT (a : v ∈ t) (ht : t ∈ T D) : t.erase v ∈ link D v := by
  have c := (mt.mp ht).1
  apply mem_filter.mpr
  refine ⟨(mt.mp ht).2 (mem_powersetCard.mpr ⟨erase_subset _ _,?_⟩),notMem_erase _ _,?_⟩
  · rw [card_erase_of_mem a,c]
  rwa [insert_erase a]

lemma linkP (eL : e ∈ link D v) :
    e.card = 2 ∧ v ∉ e ∧ insert v e ∈ T D ∧ e ⊆ nbr D v := by
  obtain ⟨_,h,t⟩ := mem_filter.mp eL
  have c := (mt.mp t).1
  rw [card_insert_of_notMem h] at c
  refine ⟨by omega,h,t,?_⟩
  intro x hx
  have ne : x ≠ v := by grind
  exact mem_filter.mpr ⟨mem_univ _,ne,pairEdge t (mem_insert_self ..) (mem_insert_of_mem hx) ne.symm⟩

lemma degEq (v x : V) (hx : x ≠ v) (D : F V) :
    deg (link D v) x = ((T D).filter (fun t => ({v,x} : Finset V) ⊆ t)).card := by
  unfold deg
  apply card_bij (fun e _ => insert v e)
  · intro e he
    obtain ⟨le,xe⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(linkP le).2.2.1,by simp [insert_subset_iff,xe]⟩
  · intro a ha b hb eq
    have va := (linkP (mem_filter.mp ha).1).2.1
    have vb := (linkP (mem_filter.mp hb).1).2.1
    simpa [va,vb] using congrArg (fun t : Finset V => t.erase v) eq
  · intro t ht
    obtain ⟨tt,vt⟩ := mem_filter.mp ht
    simp only [insert_subset_iff,singleton_subset_iff] at vt
    exact ⟨_,mem_filter.mpr ⟨linkT vt.1 tt,mem_erase.mpr ⟨hx,vt.2⟩⟩,insert_erase vt.1⟩

lemma linkEq (hd : ∀ e ∈ D, e.card = 2) (v : V) :
    D.filter (fun e => v ∉ e ∧ ∀ x ∈ e, ({v,x} : Finset V) ∈ D) = link D v := by
  ext e
  constructor
  · intro he
    obtain ⟨he,vn,hx⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he,vn,mt.mpr ⟨by rw [card_insert_of_notMem vn, hd _ he],?_⟩⟩
    intro f hf
    obtain ⟨fs,fc⟩ := mem_powersetCard.mp hf
    by_cases vf : v ∈ f
    · obtain ⟨x,hx',xn⟩ := exists_mem_notMem_of_card_lt_card
        (show ({v} : Finset V).card < f.card by rw [fc,card_singleton]; decide)
      have xv : x ≠ v := by simpa using xn
      have h : ({v,x} : Finset V) = f := eq_of_subset_of_card_le
        (insert_subset vf (singleton_subset_iff.mpr hx')) (by rw [fc,card_pair xv.symm])
      exact h ▸ hx _ ((mem_insert.mp (fs hx')).resolve_left xv)
    · have h : f = e := eq_of_subset_of_card_le (by
        intro x h
        exact (mem_insert.mp (fs h)).resolve_left (fun eq => vf (eq ▸ h)))
        (by rw [hd e he,fc])
      exact h.symm ▸ he
  · intro h
    refine mem_filter.mpr ⟨(mem_filter.mp h).1,(linkP h).2.1,?_⟩
    intro x hx
    exact (mem_filter.mp ((linkP h).2.2.2 hx)).2.2

set_option maxHeartbeats 1800000 in
lemma classification {E : F V} (hE : ∀ e ∈ E, e.card = 2)
    (pick : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      ((high E).filter fun e => v ∈ e ∧ e ⊆ S).card ≤ 4)
    (de : D ⊆ E) : Good D := by
  rcases Conjectures.Erdos.TuzaCriticalEdgeSubgraph D (fun e h => hE e (de h)) with
    good | ⟨Y,P,B,yd,ne,_,_,_,_,two,_,_,_,_,_,bad⟩
  · exact good
  have ye := yd.trans de
  have cardY (e) (he : e ∈ Y) : e.card = 2 := hE _ (ye he)
  have nn : (ends Y).Nonempty := by
    obtain ⟨e,he⟩ := ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [cardY _ he]; decide)
    exact ⟨x,mem_biUnion.mpr ⟨e,he,hx⟩⟩
  obtain ⟨v,hv,c⟩ := pick (ends Y) nn
  specialize bad v hv
  dsimp only at bad
  rw [linkEq cardY v] at bad
  have low (x) (hx : x ∈ nbr Y v) : 2 ≤ deg (link Y v) x := by
    obtain ⟨_,xv,h⟩ := mem_filter.mp hx
    rw [degEq v x xv]
    exact two _ h
  have sub : Anchor.vertices (link Y v) ⊆ nbr Y v := by
    intro i hi
    obtain ⟨e,he,ie⟩ := mem_biUnion.mp hi
    exact (linkP he).2.2.2 ie
  have sz : (Anchor.hubs (link Y v)).card ≤ 4 := by
    apply le_trans _ c
    apply card_le_card_of_injOn (spoke v)
    · intro x hx
      obtain ⟨hn,hg⟩ := mem_filter.mp hx
      obtain ⟨_,xv,h⟩ := mem_filter.mp (sub hn)
      change 3 ≤ deg (link Y v) x at hg
      rw [degEq _ _ xv] at hg
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨ye h,le_trans hg (card_le_card ?_)⟩,by simp [spoke],?_⟩
      · intro t ht
        exact mem_filter.mpr ⟨tm ye (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
      · intro u hu
        exact mem_biUnion.mpr ⟨_,h,hu⟩
    · intro x hx y hy eq
      have xn := (mem_filter.mp (sub (mem_filter.mp hx).1)).2.1
      have eq' : x ∈ spoke v y := eq ▸ (show x ∈ spoke v x by simp [spoke])
      simpa [spoke,xn] using eq'
  have pos : (link Y v).Nonempty := by
    obtain ⟨e,he,ve⟩ := mem_biUnion.mp hv
    obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two _ he))
    obtain ⟨ht,et⟩ := mem_filter.mp ht
    exact ⟨_,linkT (et ve) ht⟩
  obtain ⟨M,C,h⟩ := Anchor.solve pos (fun _ he => (linkP he).1) (fun i hi => low i (sub hi)) sz
  exact (bad ⟨M,C,h⟩).elim

end TuzaProof

open TuzaProof


theorem Conjectures.Erdos.TuzaFourHighTightCompletion : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let pack := fun (D P : Finset (Finset V)) =>
      P ⊆ tri D ∧ (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1)
    let cover := fun (D B : Finset (Finset V)) =>
      B ⊆ D ∧ (∀ t ∈ tri D, ∃ e ∈ B, e ⊆ t)
    let opt := fun (D P B : Finset (Finset V)) =>
      pack D P ∧ cover D B ∧
      (∀ P', pack D P' → P'.card ≤ P.card) ∧ (∀ B', cover D B' → B.card ≤ B'.card)
    let slack := fun D : Finset (Finset V) =>
      ∃ P B : Finset (Finset V), pack D P ∧ cover D B ∧ B.card + 1 ≤ 2 * P.card
    let blocks := fun (D L : Finset (Finset V)) =>
      (∀ K ∈ L, (K.card = 4 ∨ K.card = 5) ∧ K.powersetCard 2 ⊆ D) ∧
      (∀ K ∈ L, ∀ W ∈ L, K ≠ W → (K ∩ W).card ≤ 1) ∧
      (∀ t ∈ tri D, ∃ K ∈ L, t ⊆ K)
    let bp := fun D : Finset (Finset V) => ∃ L, blocks D L
    let good := fun D : Finset (Finset V) => slack D ∨ bp D
    let detached := fun (D : Finset (Finset V)) (K : Finset V) =>
      K.powersetCard 2 ⊆ D ∧ (∀ t ∈ tri D, 2 ≤ (t ∩ K).card → t ⊆ K)
    let H := E.filter (fun e => 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card)
    (∀ e ∈ E, e.card = 2) →
    (∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      (H.filter (fun e => v ∈ e ∧ e ⊆ S)).card ≤ 4) →
    (∀ D : Finset (Finset V), D ⊆ E → good D) ∧
    ∀ Q : Finset V, Q.card = 3 →
      let Y := E \ Q.powersetCard 2
      let X := E ∪ Q.powersetCard 2
      ∀ P B R A : Finset (Finset V), opt Y P B → opt X R A →
        let pages := ((tri X).erase Q).filter (fun t =>
          (t ∩ Q).card = 2 ∧ Disjoint (t.powersetCard 2) B)
        A.card ≤ 2 * R.card ∧
        (A.card = 2 * R.card →
          (bp Y ∧ bp X ∧ ∃ K : Finset V, K.card = 4 ∧ Q ⊆ K ∧ detached X K) ∨
          (slack Y ∧ P.card + 1 = R.card ∧ B.card + 3 = A.card ∧ B.card + 1 = 2 * P.card ∧
            (∀ e ∈ Q.powersetCard 2, ∃ t ∈ pages, e ⊆ t) ∧
            ∃ t ∈ pages, ∃ u ∈ pages, t ∩ Q ≠ u ∩ Q ∧ t \ Q ≠ u \ Q ∧
              ∀ U : Finset (Finset V), pack Y U → U.card = P.card →
                ∃ w ∈ U, 2 ≤ (w ∩ t).card ∨ 2 ≤ (w ∩ u).card))) := by

  classical
  intro V inst dec E
  dsimp only
  intro hE pick
  constructor
  · intro D de
    exact classification hE pick de
  intro Q cq
  intro P B R A o r
  let Y := E \ Q.powersetCard 2
  let X := E ∪ Q.powersetCard 2
  have h : Y = X \ Q.powersetCard 2 := by
    ext e
    simp only [Y,X,mem_sdiff,mem_union]
    tauto
  have q : Q ∈ T X := mt.mpr ⟨cq,subset_union_right⟩
  exact completion (P := P) (B := B) (R := R) (A := A) h q (classification hE pick sdiff_subset) o r
