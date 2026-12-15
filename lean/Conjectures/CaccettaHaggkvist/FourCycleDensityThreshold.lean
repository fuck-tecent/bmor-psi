import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Based on H. Liang and J.-M. Xu, A note on directed 4-cycles in digraphs,
   https://arxiv.org/abs/1204.4515, Theorem 1.2. We explicitly verify
   distance bounds from both endpoints before adding the second layer. -/
namespace DensityFour
open Finset
open scoped Classical

variable {V U : Type} {S X : Finset V} {R : V → Finset V} {L k p q d i j : ℕ} {x y z : V}

def Walk (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ f : ℕ → V, f 0 = x ∧ f d = y ∧ ∀ i < d, f (i+1) ∈ R (f i)

def Near (R : V → Finset V) (d : ℕ) (x y : V) : Prop :=
  ∃ m ≤ d, Walk R m x y

def Nice (S : Finset V) (R : V → Finset V) (L : ℕ) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, (R x).Nonempty) ∧ (∀ x ∈ S, R x ⊆ S) ∧
  ∀ x ∈ S, ∀ d, 0 < d → d ≤ L → ¬ Walk R d x x

lemma zero (x : V) : Walk R 0 x x := ⟨fun _ => x,rfl,rfl,by simp⟩

lemma zeroEq (h : Walk R 0 x y) : x = y := by
  obtain ⟨_,hx,hy,_⟩ := h
  exact hx.symm.trans hy

lemma edge (h : y ∈ R x) : Walk R 1 x y := by
  refine ⟨fun a => if a = 0 then x else y,by simp,by simp,?_⟩
  intro a ha
  have : a = 0 := by omega
  simpa [this] using h

lemma Walk.join (h : Walk R p x y) (t : Walk R q y z) : Walk R (p+q) x z := by
  obtain ⟨f,f0,fp,fh⟩ := h
  obtain ⟨g,g0,gq,gh⟩ := t
  let u := fun i : ℕ => if i < p then f i else g (i-p)
  have lo : ∀ i ≤ p, u i = f i := by
    intro i h
    by_cases a : i < p
    · exact ite_eq_left a
    · have : i = p := by omega
      simp [u,this,g0,fp]
  have hi : ∀ i, p ≤ i → u i = g (i-p) := fun _ h => ite_eq_right (by omega)
  refine ⟨u,(lo 0 (by omega)).trans f0,by rw [hi _ (by omega),Nat.add_sub_cancel_left,gq],?_⟩
  intro i h
  by_cases a : i < p
  · rw [lo _ (by omega),lo _ (by omega)]
    exact fh _ a
  · rw [hi _ (by omega),hi _ (by omega),show i+1-p=i-p+1 by omega]
    exact gh _ (by omega)

lemma Walk.map {T : U → Finset U} (h : Walk R p x y) (f : V → U)
    (hf : ∀ a b, b ∈ R a → f b ∈ T (f a)) : Walk T p (f x) (f y) := by
  obtain ⟨g,g0,gp,gh⟩ := h
  exact ⟨fun i => f (g i),congrArg f g0,congrArg f gp,fun i hi => hf _ _ (gh i hi)⟩

lemma Walk.last (h : Walk R (d+1) x y) : ∃ z, Walk R d x z ∧ y ∈ R z := by
  obtain ⟨f,h0,hf,hw⟩ := h
  exact ⟨f d,⟨f,h0,rfl,fun i hi => hw i (by omega)⟩,hf ▸ hw d (by omega)⟩

lemma Near.inc (h : Near R i x y) (hi : i ≤ j) : Near R j x y := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a,ha.trans hi,w⟩

lemma Near.step (h : Near R i x y) (e : z ∈ R y) : Near R (i+1) x z := by
  obtain ⟨a,ha,w⟩ := h
  exact ⟨a+1,by omega,w.join (edge e)⟩

lemma Near.self (R : V → Finset V) (i : ℕ) (x : V) : Near R i x x :=
  ⟨0,by omega,zero x⟩

lemma shorten (R : V → Finset V) (h : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x)
    (free : ∀ x, x ∉ R x) :
    ∃ m, 2 ≤ m ∧ m ≤ L ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i, f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ ∈ R (f i) := by
  let m := Nat.find h
  obtain ⟨hm,ml,x,f,hf,fx,hw⟩ := Nat.find_spec h
  change 0 < m at hm
  change m ≤ L at ml
  change f m = x at fx
  change ∀ i < m, f (i+1) ∈ R (f i) at hw
  have two : 2 ≤ m := by
    by_contra no
    have a := hw 0 hm
    rw [show 0+1=m by omega,fx,hf] at a
    exact free x a
  have different : ∀ i j : ℕ, i < j → j < m → f i ≠ f j := by
    intro i j a b eq
    have short : Walk R (j-i) (f i) (f i) := by
      refine ⟨fun t => f (i+t),by simp,?_,?_⟩
      · change f (i+(j-i)) = f i
        rw [show i+(j-i)=j by omega,eq]
      intro t ht
      change f (i+(t+1)) ∈ R (f (i+t))
      rw [← Nat.add_assoc]
      exact hw _ (by omega)
    have le : m ≤ j-i := Nat.find_min' h ⟨by omega,by omega,f i,short⟩
    omega
  refine ⟨m,two,ml,fun i => f i.val,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact False.elim (different _ _ a j.isLt eq)
    · exact a
    · exact False.elim (different _ _ a i.isLt eq.symm)
  intro i
  change f ((i.val+1) % m) ∈ R (f i.val)
  have a := hw _ i.isLt
  by_cases b : i.val+1 < m
  · rw [Nat.mod_eq_of_lt b]
    exact a
  have e : i.val+1 = m := by omega
  rw [e,fx] at a
  rw [e,Nat.mod_self,hf]
  exact a

variable {r : ℕ} {u v w : V}
noncomputable def inn (S : Finset V) (R : V → Finset V) (x : V) := S.filter (fun y => x ∈ R y)

structure Critical (S : Finset V) (R : V → Finset V) (r : ℕ) : Prop where
  free : Nice S R 4
  reg : ∀ u ∈ S, (R u).card = r
  dense : 14433*S.card ≤ 50000*r
  small : ∀ X ⊆ S, X.Nonempty → X.card < S.card →
    ∃ w ∈ X, 50000*(R w ∩ X).card < 14433*X.card

lemma avoid (h : Critical S R r) (yu : y ∈ inn S R u)
    (ny : Near R 3 u y) : False := by
  obtain ⟨j,hj,p⟩ := ny
  obtain ⟨ys,yu'⟩ := mem_filter.mp yu
  exact h.free.2.2.2 y ys (1+j) (by omega) (by omega) ((edge yu').join p)

lemma grow (h : Critical S R r) (hu : u ∈ S) (uv : v ∈ R u) :
    ∃ X ⊆ S, X.Nonempty ∧ X.card < S.card ∧
      (∀ w ∈ X, Near R 2 u w ∧ Near R 2 v w) ∧
      50000*r + 35567*(R u ∩ R v).card ≤ 50000*X.card := by
  have hv := h.free.2.2.1 _ hu uv
  have rv := h.free.2.2.1 _ hv
  have small : ∀ Z ⊆ S, (∀ w ∈ Z, Near R 2 v w) → Z.card < S.card := by
    intro Z zs hz
    have no : u ∉ Z := fun e => avoid (u:=v) (y:=u) h (mem_filter.mpr ⟨hu,uv⟩)
      ((hz _ e).inc (by decide))
    exact card_lt_card ⟨zs,fun p => no (p hu)⟩
  have near : ∀ w ∈ R v, Near R 2 u w ∧ Near R 2 v w := by
    intro w hw
    exact ⟨⟨2,by decide,(edge uv).join (edge hw)⟩,⟨1,by decide,edge hw⟩⟩
  have lt := small (R v) rv (fun z hz => (near z hz).2)
  by_cases t : (R u ∩ R v).Nonempty
  · obtain ⟨w,hw,low⟩ := h.small _ (inter_subset_right.trans rv) t
      (lt_of_le_of_lt (card_le_card inter_subset_right) lt)
    have ws := rv (mem_inter.mp hw).2
    have sub := union_subset rv (h.free.2.2.1 _ ws)
    have all : ∀ z ∈ R v ∪ R w, Near R 2 u z ∧ Near R 2 v z := by
      intro z hz
      rcases mem_union.mp hz with e|e
      · exact near z e
      exact ⟨⟨2,by decide,(edge (mem_inter.mp hw).1).join (edge e)⟩,
        ⟨2,by decide,(edge (mem_inter.mp hw).2).join (edge e)⟩⟩
    refine ⟨_,sub,⟨w,mem_union.mpr (.inl (mem_inter.mp hw).2)⟩,
      small _ sub (fun z hz => (all z hz).2),all,?_⟩
    have z := card_le_card (show (R w ∪ (R u ∩ R v)) ⊆ R v ∪ R w from
      union_subset subset_union_right (inter_subset_right.trans subset_union_left))
    have y := card_union_add_card_inter (R w) (R u ∩ R v)
    rw [h.reg w ws] at y
    omega
  have zero := not_nonempty_iff_eq_empty.mp t
  refine ⟨R v,rv,h.free.2.1 _ hv,lt,near,?_⟩
  rw [zero,card_empty,h.reg _ hv]
  omega

lemma localSum (h : Critical S R r) (hu : u ∈ S) (uv : v ∈ R u) :
    4278350000*r + 1265011489*(R u ∩ R v).card +
      2500000000*(inn S R u).card + 2500000000*(inn S R v).card ≤
    2500000000*S.card + 2500000000*(inn S R u ∩ inn S R v).card := by
  obtain ⟨X,xs,xn,lt,all,sz⟩ := grow h hu uv
  obtain ⟨w,hw,sm⟩ := h.small X xs xn lt
  have ab := (h.free.2.2.1 _ (xs hw))
  have ds : Disjoint (X ∪ R w) (inn S R u ∪ inn S R v) := by
    apply disjoint_left.mpr
    intro z hz zi
    have nn : Near R 3 u z ∧ Near R 3 v z := by
      rcases mem_union.mp hz with e|e
      · exact ⟨(all _ e).1.inc (by decide),(all _ e).2.inc (by decide)⟩
      exact ⟨(all _ hw).1.step e,(all _ hw).2.step e⟩
    rcases mem_union.mp zi with e|e
    · exact avoid h e nn.1
    exact avoid h e nn.2
  have ct := card_le_card (union_subset (union_subset xs ab)
    (union_subset (show inn S R u ⊆ S from filter_subset _ _)
      (show inn S R v ⊆ S from filter_subset _ _)))
  rw [card_union_of_disjoint ds] at ct
  have a := card_union_add_card_inter X (R w)
  rw [inter_comm,h.reg _ (xs hw)] at a
  have b := card_union_add_card_inter (inn S R u) (inn S R v)
  omega

lemma exchange (h : Critical S R r) (f : V → V → ℕ) :
    (∑ u ∈ S, ∑ v ∈ R u, f u v) = ∑ v ∈ S, ∑ u ∈ inn S R v, f u v := by
  simp only [inn,sum_filter]
  rw [sum_comm (s := S) (t := S)]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  congr 1
  ext v
  exact (mem_filter.trans (and_iff_right_of_imp (fun e => h.free.2.2.1 _ hu e))).symm

lemma triangles (h : Critical S R r) :
    (∑ u ∈ S, ∑ v ∈ R u, (inn S R u ∩ inn S R v).card) =
    ∑ u ∈ S, ∑ v ∈ R u, (R u ∩ R v).card := by
  rw [exchange h (fun u v => (R u ∩ R v).card)]
  apply sum_congr rfl
  intro u hu
  have l : ∀ v, inn S R u ∩ inn S R v = (inn S R u).filter (fun w => v ∈ R w) := by
    intro v
    ext w
    simp only [inn, mem_inter, mem_filter]
    tauto
  have k : ∀ w, R w ∩ R u = (R u).filter (fun v => v ∈ R w) := by
    intro w
    ext v
    simp [and_comm]
  simp only [l,k,card_filter]
  rw [sum_comm]

lemma skew (h : Critical S R r) (hu : u ∈ S) :
    2*(∑ v ∈ R u, (R u ∩ R v).card) ≤ r*r := by
  let E := fun v w : V => if w ∈ R v then (1:ℕ) else 0
  have b : ∀ v, (R u ∩ R v).card = ∑ w ∈ R u, E v w := by
    intro v
    have eq : R u ∩ R v = (R u).filter (fun w => w ∈ R v) := by
      ext w; simp
    rw [eq,card_filter]
  have g : ∀ v ∈ R u, ∀ w ∈ R u, E v w + E w v ≤ 1 := by
    intro v hv w _
    dsimp only [E]
    split <;> split <;> try omega
    next f b' =>
      exact False.elim (h.free.2.2.2 v (h.free.2.2.1 _ hu hv) 2 (by decide)
        (by decide) ((edge f).join (edge b')))
  have s := sum_le_sum (s:=R u) (fun v hv => sum_le_sum (s:=R u) (g v hv))
  have sw : (∑ v ∈ R u, ∑ w ∈ R u, E w v) = ∑ v ∈ R u, ∑ w ∈ R u, E v w := sum_comm
  simp only [sum_add_distrib,sw,sum_const,Nat.nsmul_eq_mul,h.reg _ hu,Nat.mul_one] at s
  simp only [b,two_mul]
  exact s

lemma mass (h : Critical S R r) : (∑ u ∈ S, (inn S R u).card) = S.card*r := by
  have m := exchange h (fun _ _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at m
  rw [← m]
  exact (sum_congr rfl h.reg).trans (by simp)

lemma meanSq (h : Critical S R r) :
    S.card*r*r ≤ ∑ u ∈ S, ∑ v ∈ R u, (inn S R v).card := by
  rw [exchange h (fun _ v => (inn S R v).card)]
  have low : ∀ d : ℕ, (2*r)*d ≤ d*d + r*r := by
    intro d
    nlinarith [sq_nonneg ((d : ℤ) - r)]
  have s := sum_le_sum (s:=S) (fun u _ => low (inn S R u).card)
  rw [← mul_sum,mass h,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    show 2*r*(S.card*r) = 2*(S.card*r*r) by ring,← Nat.mul_assoc S.card] at s
  simp only [sum_const,Nat.nsmul_eq_mul]
  omega

lemma total (h : Critical S R r) : False := by
  have sz : 0 < S.card := card_pos.mpr h.free.1
  have den := h.dense
  have rp : 0 < r := by omega
  have tr := sum_le_sum (s:=S) (fun u hu => skew h hu)
  rw [← mul_sum,sum_const,Nat.nsmul_eq_mul,← Nat.mul_assoc] at tr
  have sq := meanSq h
  have s := sum_le_sum (s:=S) (fun u hu => sum_le_sum (s:=R u) (fun v hv => localSum h hu hv))
  simp only [sum_add_distrib, ← mul_sum] at s
  rw [triangles h] at s
  have fix : ∀ b : ℕ, (∑ u ∈ S, ∑ _v ∈ R u, b) = S.card*r*b := by
    intro b
    simp only [sum_const,Nat.nsmul_eq_mul]
    exact (sum_congr rfl (fun u hu => congrArg (fun z => z*b) (h.reg u hu))).trans (by
      simp [Nat.mul_assoc])
  have mi : (∑ u ∈ S, ∑ _v ∈ R u, (inn S R u).card) = S.card*r*r := by
    simp only [sum_const,Nat.nsmul_eq_mul]
    refine (sum_congr rfl (fun u hu => congrArg (fun z => z*(inn S R u).card) (h.reg u hu))).trans ?_
    rw [← mul_sum,mass h,Nat.mul_comm]
  rw [fix r, fix S.card, mi] at s
  have z := Nat.mul_le_mul_left (S.card*r) den
  rw [Nat.mul_left_comm (S.card*r) 14433,Nat.mul_left_comm (S.card*r) 50000] at z
  have p : 0 < S.card*r*r := Nat.mul_pos (Nat.mul_pos sz rp) rp
  omega

lemma minimal [Fintype V] [Nonempty V]
    (dense : ∀ u, 14433 * Fintype.card V ≤ 50000 * (R u).card)
    (closed : ∀ u m, 0 < m → m ≤ 4 → ¬ Walk R m u u) : False := by
  have ex : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ S.Nonempty ∧
      ∀ u ∈ S, 14433*S.card ≤ 50000*(R u ∩ S).card := by
    refine ⟨_,univ,rfl,univ_nonempty,?_⟩
    intro u _
    simpa only [inter_univ,card_univ] using dense u
  obtain ⟨S,sz,ne,good⟩ := Nat.find_spec ex
  let r := (14433*S.card+49999)/50000
  have rp : 0 < r := by
    have := card_pos.mpr ne
    dsimp [r]; omega
  have reg : ∀ u, ∃ T ⊆ R u ∩ S, u ∈ S → T.card = r := by
    intro u
    by_cases hu : u ∈ S
    · have ge : r ≤ (R u ∩ S).card := by
        have := good u hu
        dsimp [r]; omega
      obtain ⟨T,t,e⟩ := exists_subset_card_eq ge
      exact ⟨T,t,fun _ => e⟩
    exact ⟨∅,empty_subset _,fun h => False.elim (hu h)⟩
  choose B br using reg
  have eq : ∀ u ∈ S, (B u).card = r := fun u hu => (br u).2 hu
  have sub : ∀ u, B u ⊆ R u := fun u => (br u).1.trans inter_subset_left
  apply total (S:=S) (R:=B) (r:=r)
  refine ⟨⟨ne,?_,fun u _ => (br u).1.trans inter_subset_right,?_⟩,eq,?_,?_⟩
  · intro u hu
    exact card_pos.mp (by rw [eq _ hu];exact rp)
  · intro u _ d hp hu hw
    exact closed _ _ hp hu (hw.map id (fun u _ h => sub u h))
  · dsimp [r]; omega
  intro X xs xn xlt
  by_contra no
  have mm : Nat.find ex ≤ X.card := by
    apply Nat.find_min' ex
    refine ⟨X,rfl,xn,?_⟩
    intro u hu
    have b : 14433*X.card ≤ 50000*(B u ∩ X).card :=
      Nat.le_of_not_lt (fun z => no ⟨u,hu,z⟩)
    exact b.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter (sub u) (Subset.refl _))))
  omega

end DensityFour
open Finset DensityFour

theorem Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A r, Prem A r → 28866 * Fintype.card V ≤ 100000 * r →
      Cycle A 2 ∨ Cycle A 3 ∨ Cycle A 4) := by
  classical
  intro V inst ne
  dsimp only
  intro A r prem den
  let R := fun u => univ.filter (A u)
  have nl : ∀ u, u ∉ R u := fun u hu => prem.2.1 u (mem_filter.mp hu).2
  have ex : ∃ d, 0 < d ∧ d ≤ 4 ∧ ∃ x, Walk R d x x := by
    by_contra no
    apply minimal (R:=R)
    · intro u
      have h : r ≤ (R u).card := prem.2.2 u
      omega
    exact fun u d hp hu hw => no ⟨d,hp,hu,u,hw⟩
  obtain ⟨m,hm,ml,f,hf,fw⟩ := shorten R ex nl
  have steps := fun i => (mem_filter.mp (fw i)).2
  rcases show m = 2 ∨ m = 3 ∨ m = 4 by omega with e|e|e
  · subst m; exact Or.inl ⟨f,hf,steps⟩
  · subst m; exact Or.inr (Or.inl ⟨f,hf,steps⟩)
  · subst m; exact Or.inr (Or.inr ⟨f,hf,steps⟩)
