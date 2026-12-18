import Mathlib
open Finset
namespace OPack
abbrev P := ℤ × ℤ
abbrev N := Finset ℕ
abbrev Fam := Finset N
variable (u v : ℕ → ℤ)
def dot (p : P) (i : ℕ) := p.1 * u i + p.2 * v i
def Gen (S : N) (p : P) := ∀ i ∈ S, dot u v p i ≠ 0
def Hit (B : N) := ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ i ∈ B, 0 ≤ dot u v (a,b) i
def Pack (F : Fam) (T : N) (m : ℕ) :=
  (∀ B ∈ F, B ⊆ T ∧ 2 ≤ B.card ∧ B.card ≤ m ∧ Hit u v B) ∧
    ∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C
def pos (T : N) (p : P) := T.filter fun i => 0 < dot u v p i
variable {u v} {S T : N} {p q : P}

lemma perturb (S : N) (u v : ℕ → ℤ) (p q : P) :
    ∃ w : P, ∀ i ∈ S, (0 < dot u v p i → 0 < dot u v w i) ∧
      (dot u v p i < 0 → dot u v w i < 0) ∧
      (dot u v p i = 0 → dot u v w i = dot u v q i) := by
  let k := (∑ i ∈ S, |dot u v q i|) + 1
  refine ⟨(k*p.1+q.1,k*p.2+q.2), fun i hi => ?_⟩
  have h : |dot u v q i| < k := by
    have hl := (single_le_sum (f := fun j => |dot u v q j|) (fun j _ => abs_nonneg _) hi)
    unfold k; omega
  have he : dot u v (k*p.1+q.1,k*p.2+q.2) i = k * dot u v p i + dot u v q i := by
    simp only [dot]; ring
  rw [he]
  obtain ⟨l,r⟩ := abs_lt.mp h
  have hk : 0 ≤ k := by omega
  refine ⟨fun a => ?_, fun a => ?_, fun a => by rw [a]; ring⟩
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ dot u v p i by omega) hk
    linarith
  · have := mul_le_mul_of_nonneg_left (show dot u v p i ≤ -1 by omega) hk
    linarith

lemma generic (nz : ∀ i ∈ S, u i ≠ 0 ∨ v i ≠ 0) : ∃ p, Gen u v S p := by
  obtain ⟨w,h⟩ := perturb S u v (1,0) (0,1)
  refine ⟨w, fun i hi => ?_⟩
  have a := h i hi
  have b := nz i hi
  simp [dot] at a ⊢
  omega

lemma ghit (g : Gen u v S p) {B : N} (bs : B ⊆ S) (ne : B.Nonempty) :
    Hit u v B ↔ ∀ w, Gen u v S w → ∃ i ∈ B, 0 < dot u v w i := by
  constructor
  · rintro h ⟨a,b⟩ hw
    obtain ⟨j,hj⟩ := ne
    have hn := hw j (bs hj)
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! e
      simp [dot,e.1,e.2] at hn
    obtain ⟨i,hi,he⟩ := h a b hab
    exact ⟨i,hi,lt_of_le_of_ne he (Ne.symm (hw i (bs hi)))⟩
  · intro h a b _
    obtain ⟨w,hw⟩ := perturb S u v (a,b) p
    have gw : Gen u v S w := by
      intro i hi
      have := hw i hi
      have := g i hi
      omega
    obtain ⟨i,hi,he⟩ := h w gw
    have := hw i (bs hi)
    exact ⟨i,hi,by omega⟩

lemma negdot (u v : ℕ → ℤ) (p : P) (i : ℕ) : dot u v (-p) i = -dot u v p i := by
  simp [dot]; ring

lemma gneg (g : Gen u v S p) : Gen u v S (-p) := by
  intro i hi
  rw [negdot]
  exact neg_ne_zero.mpr (g i hi)

lemma opp (g : Gen u v S p) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) :
    Hit u v {i,j} ↔ ∀ w, Gen u v S w → (0 < dot u v w i ↔ ¬ 0 < dot u v w j) := by
  rw [ghit (B := {i,j}) g (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp)]
  simp only [mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left]
  constructor
  · intro h w gw
    have a := h w gw
    have b := h (-w) (gneg gw)
    simp only [negdot] at b
    omega
  · intro h w gw
    have := h w gw
    omega

lemma extend {F : Fam} {B : N} {m : ℕ} (hf : Pack u v F (T \ B) m)
    (bs : B ⊆ T) (bl : 2 ≤ B.card) (bh : B.card ≤ m) (hit : Hit u v B) :
    Pack u v (insert B F) T m ∧ (insert B F).card = F.card + 1 := by
  have hd : ∀ C ∈ F, Disjoint B C := by
    intro C hc
    exact disjoint_left.mpr fun i hi hic => (mem_sdiff.mp ((hf.1 C hc).1 hic)).2 hi
  have bn : B ∉ F := by
    intro h
    have := disjoint_self.mp (hd B h)
    simp [this] at bl
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem bn⟩
  · intro C hc
    rcases mem_insert.mp hc with rfl|h
    · exact ⟨bs,bl,bh,hit⟩
    · exact ⟨(hf.1 C h).1.trans sdiff_subset,(hf.1 C h).2⟩
  · intro C hc D hd' hne
    rcases mem_insert.mp hc with rfl|hc2 <;> rcases mem_insert.mp hd' with rfl|hd'
    · contradiction
    · exact hd _ hd'
    · exact (hd _ hc2).symm
    · exact hf.2 _ hc2 _ hd' hne

lemma cover (g : Gen u v S p) (T : N) (ts : T ⊆ S) :
    ∃ (M : Fam) (C : N), Pack u v M T 2 ∧ C ⊆ T ∧ C.card = M.card ∧
    ∀ i ∈ T, ∀ j ∈ T, Hit u v {i,j} → i ∈ C ∨ j ∈ C := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : ∃ i ∈ T, ∃ j ∈ T, Hit u v {i,j}
    · obtain ⟨i,hi,j,hj,hij⟩ := e
      have a := (opp g (ts hi) (ts hj)).mp hij
      have ij : i ≠ j := by
        intro h
        have := a p g
        rw [h] at this
        tauto
      let R := T \ {i,j}
      have rr : R ⊂ T := ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hi)).2 (by simp)⟩
      obtain ⟨M,C,hm,hc,he,hcov⟩ := ih R rr (rr.1.trans ts)
      have pair : ({i,j} : N).card = 2 := card_pair ij
      obtain ⟨hp,hcard⟩ := extend hm (show ({i,j} : N) ⊆ T from insert_subset hi (singleton_subset_iff.mpr hj)) pair.ge pair.le hij
      have sym : ∀ x y, Hit u v {x,y} → Hit u v {y,x} := by
        intro x y h; rwa [pair_comm]
      have alt : (∀ x ∈ R, Hit u v {i,x} → x ∈ C) ∨ (∀ y ∈ R, Hit u v {j,y} → y ∈ C) := by
        by_contra! h
        obtain ⟨⟨x,hx,hix,nx⟩,y,hy,hjy,ny⟩ := h
        have xs := ts (rr.1 hx)
        have ys := ts (rr.1 hy)
        have xy : Hit u v {x,y} := by
          apply (opp g xs ys).mpr
          intro w gw
          have h1 := (opp g (ts hi) xs).mp hix w gw
          have h2 := (opp g (ts hj) ys).mp hjy w gw
          have h3 := a w gw
          tauto
        exact (hcov _ hx _ hy xy).elim nx ny
      have ci : i ∉ C := fun h => (mem_sdiff.mp (hc h)).2 (by simp)
      have cj : j ∉ C := fun h => (mem_sdiff.mp (hc h)).2 (by simp)
      have ct := hc.trans rr.1
      have self : ∀ x ∈ T, ¬ Hit u v {x,x} := by
        intro x hx h
        have := (opp g (ts hx) (ts hx)).mp h p g
        tauto
      have split : ∀ x ∈ T, x = i ∨ x = j ∨ x ∈ R := by
        simp only [R,mem_sdiff,mem_insert,mem_singleton]; grind
      rcases alt with alt|alt
      · refine ⟨_,insert j C,hp,insert_subset hj ct,by rw [card_insert_of_notMem cj, he,hcard],?_⟩
        intro x hx y hy h
        simp only [mem_insert]
        grind
      · refine ⟨_,insert i C,hp,insert_subset hi ct,by rw [card_insert_of_notMem ci, he,hcard],?_⟩
        intro x hx y hy h
        simp only [mem_insert]
        grind
    · exact ⟨∅,∅,by simp [Pack],empty_subset _,rfl,fun i hi j hj h => (e ⟨i,hi,j,hj,h⟩).elim⟩

lemma count {F : Fam} {m : ℕ} (h : Pack u v F T m) (C : N) :
    (∑ B ∈ F, (B ∩ C).card) ≤ C.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  · intro B hb D hd ne
    exact (h.2 B hb D hd ne).mono inter_subset_left inter_subset_left

lemma meets {B C : N} {i : ℕ} (hi : i ∈ B) (hc : i ∈ C) : 1 ≤ (B ∩ C).card :=
  card_pos.mpr ⟨_,mem_inter.mpr ⟨hi,hc⟩⟩

lemma survive {F : Fam} {m : ℕ} (h : Pack u v F T m) (D : N) :
    ∃ E, Pack u v E (T \ D) m ∧ F.card ≤ E.card + D.card := by
  let E := F.filter fun B => Disjoint B D
  refine ⟨E,⟨?_,?_⟩,?_⟩
  · intro B hb
    obtain ⟨b,d⟩ := mem_filter.mp hb
    exact ⟨fun i hi => mem_sdiff.mpr ⟨(h.1 _ b).1 hi,disjoint_left.mp d hi⟩,(h.1 _ b).2⟩
  · intro B hb C hc
    exact h.2 _ (mem_filter.mp hb).1 _ (mem_filter.mp hc).1
  · have l : ∑ _B ∈ F, 1 ≤ ∑ B ∈ F, ((if Disjoint B D then 1 else 0) + (B ∩ D).card) := by
      apply sum_le_sum
      intro B _
      split
      · omega
      · rename_i hn
        obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hn
        exact by simpa using meets hi hj
    rw [sum_add_distrib,← sum_filter] at l
    simp only [sum_const,Nat.cast_id,nsmul_eq_mul,mul_one] at l
    exact l.trans (Nat.add_le_add_left (count h D) _)

lemma necessary {r t : ℕ} (g : Gen u v S p) (hr : r ≤ S.card) (ht : 0 < t)
    (h : ∀ D : N, D ⊆ S → D.card ≤ r → ∃ F, Pack u v F (S \ D) 3 ∧ t ≤ F.card) :
    (∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → r+t ≤ (S.filter fun i => 0 ≤ dot u v (a,b) i).card) ∧
    ∃ M, Pack u v M S 2 ∧ 3*t ≤ (S.card-r) + (M.card-r) := by
  constructor
  · intro a b hab
    let C := S.filter fun i => 0 ≤ dot u v (a,b) i
    obtain ⟨D,ds,de⟩ := exists_subset_card_eq (min_le_right r C.card)
    obtain ⟨F,hf,tf⟩ := h D (ds.trans (filter_subset _ _)) (by omega)
    have l : ∑ _B ∈ F, 1 ≤ ∑ B ∈ F, (B ∩ (C \ D)).card := by
      apply sum_le_sum
      intro B hb
      obtain ⟨i,hi,he⟩ := (hf.1 B hb).2.2.2 a b hab
      obtain ⟨is,id⟩ := mem_sdiff.mp ((hf.1 B hb).1 hi)
      exact meets hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨is,he⟩,id⟩)
    have z := l.trans (count hf _)
    rw [card_sdiff_of_subset ds] at z
    simp only [sum_const,Nat.cast_id,nsmul_eq_mul,mul_one] at z
    change r+t ≤ C.card
    omega
  · obtain ⟨M,C,hm,cs,ce,hc⟩ := cover g S (Subset.refl _)
    refine ⟨M,hm,?_⟩
    obtain ⟨A,ac,ae⟩ := exists_subset_card_eq (min_le_right r C.card)
    obtain ⟨D,ad,ds,de⟩ := exists_subsuperset_card_eq (ac.trans cs) (show A.card ≤ r by omega) hr
    obtain ⟨F,hf,tf⟩ := h D ds de.le
    have l : ∑ _B ∈ F, 3 ≤ ∑ B ∈ F, (B.card + (B ∩ (C \ A)).card) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨bs,bl,bh,hit⟩ := hf.1 B hb
      by_cases e : B.card = 2
      · obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp e
        have hi := mem_sdiff.mp (bs (mem_insert_self _ _))
        have hj := mem_sdiff.mp (bs (mem_insert_of_mem (mem_singleton_self _)))
        have z : 1 ≤ (({i,j} : N) ∩ (C \ A)).card := by
          rcases hc i hi.1 j hj.1 hit with a|a
          · exact meets (mem_insert_self _ _) (mem_sdiff.mpr ⟨a,fun h => hi.2 (ad h)⟩)
          · exact meets (mem_insert_of_mem (mem_singleton_self _)) (mem_sdiff.mpr ⟨a,fun h => hj.2 (ad h)⟩)
        omega
      · omega
    have f : ∑ B ∈ F, B.card ≤ (S \ D).card := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) (count hf (S \ D))
      intro B hb
      rw [inter_eq_left.mpr (hf.1 B hb).1]
    rw [sum_add_distrib] at l
    simp only [sum_const,Nat.cast_id,nsmul_eq_mul] at l
    have z := count hf (C \ A)
    rw [card_sdiff_of_subset ac] at z
    rw [card_sdiff_of_subset ds] at f
    omega

def slope (u v : ℕ → ℤ) (p : P) (i : ℕ) : ℚ :=
  (dot u v (-p.2,p.1) i : ℚ) / dot u v p i

lemma linear (g : Gen u v S p) (hs : S.Nonempty) (w : P) :
    ∃ a b : ℚ, ∀ i ∈ S, (dot u v w i : ℚ) =
      (dot u v p i : ℚ) * (a + b * slope u v p i) := by
  let d : ℚ := (p.1 : ℚ)^2 + (p.2 : ℚ)^2
  have dn : d ≠ 0 := by
    obtain ⟨i,hi⟩ := hs
    have z := g i hi
    by_cases e : p.1 = 0
    · have f : p.2 ≠ 0 := by intro f; simp [dot,e,f] at z
      simp [d,e,f]
    · unfold d
      positivity
  refine ⟨(w.1*p.1+w.2*p.2 : ℚ)/d, (w.2*p.1-w.1*p.2 : ℚ)/d, fun i hi => ?_⟩
  have nz : (dot u v p i : ℚ) ≠ 0 := by exact_mod_cast g i hi
  unfold slope
  field_simp
  simp only [d,dot]
  push_cast
  ring

lemma middle (g : Gen u v S p) {i j k : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (a : slope u v p i ≤ slope u v p j) (b : slope u v p j ≤ slope u v p k)
    (signs : (0 < dot u v p i ∧ dot u v p j < 0 ∧ 0 < dot u v p k) ∨
      (dot u v p i < 0 ∧ 0 < dot u v p j ∧ dot u v p k < 0)) :
    Hit u v {i,j,k} := by
  intro x y _
  obtain ⟨c,d,h⟩ := linear g ⟨i,hi⟩ (x,y)
  by_contra! bad
  have neg : ∀ l ∈ ({i,j,k} : N), l ∈ S →
      (0 < dot u v p l → c+d*slope u v p l < 0) ∧
      (dot u v p l < 0 → 0 < c+d*slope u v p l) := by
    intro l hl ls
    have z : (dot u v (x,y) l : ℚ) < 0 := by exact_mod_cast bad l hl
    rw [h l ls] at z
    rcases mul_neg_iff.mp z with ⟨e,f⟩|⟨e,f⟩
    · norm_cast at e; exact ⟨fun _ => f,fun t => by omega⟩
    · norm_cast at e; exact ⟨fun t => by omega,fun _ => f⟩
  have l := neg i (by simp) hi
  have m := neg j (by simp) hj
  have r := neg k (by simp) hk
  rcases signs with ⟨s,t,w⟩|⟨s,t,w⟩
  · rcases le_total 0 d with e|e
    · linarith [m.2 t,r.1 w,mul_le_mul_of_nonneg_left b e]
    · linarith [m.2 t,l.1 s,mul_le_mul_of_nonpos_left a e]
  · rcases le_total 0 d with e|e
    · linarith [m.1 t,l.2 s,mul_le_mul_of_nonneg_left a e]
    · linarith [m.1 t,r.2 w,mul_le_mul_of_nonpos_left b e]

lemma cut (g : Gen u v S p) (c : ℚ) :
    ∃ w, Gen u v S w ∧ ∀ i ∈ S, (0 < dot u v w i ↔
      (0 < dot u v p i ∧ slope u v p i ≤ c) ∨
      (dot u v p i < 0 ∧ c < slope u v p i)) := by
  let q : P := (c.num*p.1+c.den*p.2,c.num*p.2-c.den*p.1)
  obtain ⟨w,h⟩ := perturb S u v q p
  refine ⟨w,?_,?_⟩
  · intro i hi
    have := g i hi
    have := h i hi
    omega
  · intro i hi
    have nz : (dot u v p i : ℚ) ≠ 0 := by exact_mod_cast g i hi
    have dn : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
    have he : (dot u v q i : ℚ) = c.den * (dot u v p i : ℚ) * (c - slope u v p i) := by
      unfold slope
      rw [mul_sub,mul_right_comm (c.den : ℚ) _ c, mul_comm (c.den : ℚ) c, Rat.mul_den_eq_num]
      field_simp
      simp only [dot,q]
      push_cast
      ring
    have a := h i hi
    rcases lt_or_gt_of_ne nz with s|s
    · have z := mul_neg_of_pos_of_neg dn s
      norm_cast at s
      rcases lt_trichotomy c (slope u v p i) with l|l|l
      · have e := he.trans_gt (mul_pos_of_neg_of_neg z (sub_neg.mpr l))
        norm_cast at e
        simp [s,l,show 0 < dot u v w i by omega]
      · rw [l,sub_self,mul_zero] at he
        norm_cast at he
        simp [l,show ¬ 0 < dot u v p i by omega,show ¬ 0 < dot u v w i by omega]
      · have e := he.trans_lt (mul_neg_of_neg_of_pos z (sub_pos.mpr l))
        norm_cast at e
        simp [l.not_gt,show ¬ 0 < dot u v p i by omega,show ¬ 0 < dot u v w i by omega]
    · have z := mul_pos dn s
      norm_cast at s
      rcases lt_trichotomy c (slope u v p i) with l|l|l
      · have e := he.trans_lt (mul_neg_of_pos_of_neg z (sub_neg.mpr l))
        norm_cast at e
        simp [l.not_ge,show ¬ dot u v p i < 0 by omega,show ¬ 0 < dot u v w i by omega]
      · rw [l,sub_self,mul_zero] at he
        norm_cast at he
        simp [l,s,show 0 < dot u v w i by omega]
      · have e := he.trans_gt (mul_pos z (sub_pos.mpr l))
        norm_cast at e
        simp [s,l.le,show 0 < dot u v w i by omega]

def Ranked (A : N) (s : ℕ → ℚ) (f : ℕ → ℕ) :=
  (∀ i, i < A.card → f i ∈ A ∧
    (A.filter fun x => s x < s (f i)).card ≤ i ∧
    (A.filter fun x => s (f i) < s x).card + i < A.card) ∧
  ∀ i j, i < A.card → j < A.card → f i = f j → i = j

lemma ranks (A : N) (s : ℕ → ℚ) : ∃ f, Ranked A s f := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|h
    · exact ⟨id, by simp [Ranked,e]⟩
    obtain ⟨x,hx,l⟩ := exists_min_image A s h
    obtain ⟨f,hf,he⟩ := ih _ (erase_ssubset hx)
    have ce := card_erase_add_one hx
    have m : ∀ i, i < (A.erase x).card → f i ≠ x ∧ f i ∈ A :=
      fun i hi => mem_erase.mp (hf i hi).1
    refine ⟨fun i => match i with | 0 => x | n+1 => f n, ?_,?_⟩
    · rintro (_|i) hi
      · refine ⟨hx,?_,?_⟩
        · have z : (A.filter fun y => s y < s x) = ∅ :=
            filter_eq_empty_iff.mpr fun y hy => not_lt.mpr (l y hy)
          simp [z]
        · have z : (A.filter fun y => s x < s y) ⊆ A.erase x := by
            intro y hy
            obtain ⟨ha,hb⟩ := mem_filter.mp hy
            exact mem_erase.mpr ⟨fun e => by subst y; exact lt_irrefl _ hb,ha⟩
          exact lt_of_le_of_lt (card_le_card z) (by omega)
      · have ii : i < (A.erase x).card := by omega
        obtain ⟨_,a,b⟩ := hf i ii
        refine ⟨(m i ii).2,?_,?_⟩
        · have z : (A.filter fun y => s y < s (f i)) ⊆ insert x ((A.erase x).filter fun y => s y < s (f i)) := by
            simp only [subset_iff,mem_filter,mem_insert,mem_erase]; grind
          exact (card_le_card z).trans ((card_insert_le _ _).trans (by omega))
        · have z : (A.filter fun y => s (f i) < s y) ⊆ ((A.erase x).filter fun y => s (f i) < s y) := by
            intro y hy
            obtain ⟨ha,hb⟩ := mem_filter.mp hy
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by subst y; exact (l _ (m i ii).2).not_gt hb,ha⟩,hb⟩
          exact lt_of_le_of_lt (Nat.add_le_add_right (card_le_card z) _) (by omega)
    · rintro (_|i) (_|j) a b e
      · rfl
      · exact ((m j (by omega)).1 (Eq.symm e)).elim
      · exact ((m i (by omega)).1 e).elim
      · exact congrArg Nat.succ (he i j (by omega) (by omega) e)

lemma compareRank {A B : N} {s : ℕ → ℚ} {f h : ℕ → ℕ} {k i j : ℕ}
    (a : Ranked A s f) (b : Ranked B s h)
    (bound : ∀ c, k ≤ (A.filter fun x => s x ≤ c).card + (B.filter fun x => c < s x).card)
    (hi : i < A.card) (hj : j < B.card) (e : i+B.card ≤ j+k) :
    s (f i) ≤ s (h j) := by
  by_contra! bad
  have z : (A.filter fun x => s x ≤ s (h j)) ⊆ (A.filter fun x => s x < s (f i)) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt (mem_filter.mp hx).2 bad⟩
  have := card_le_card z
  have := bound (s (h j))
  have := (a.1 i hi).2.1
  have := (b.1 j hj).2.2
  omega

lemma bounds (g : Gen u v S p) (ts : T ⊆ S) {k : ℕ}
    (dep : ∀ w, Gen u v S w → k ≤ (pos u v T w).card) (c : ℚ) :
    let A := pos u v T p
    let B := pos u v T (-p)
    let s := slope u v p
    k ≤ (A.filter fun x => s x ≤ c).card + (B.filter fun x => c < s x).card ∧
    k ≤ (B.filter fun x => s x ≤ c).card + (A.filter fun x => c < s x).card := by
  obtain ⟨w,gw,hw⟩ := cut g c
  intro A B s
  constructor
  · refine (dep w gw).trans ((card_le_card ?_).trans (card_union_le _ _))
    intro i hi
    obtain ⟨it,ip⟩ := mem_filter.mp hi
    have := (hw i (ts it)).mp ip
    simp only [A,B,s,pos,mem_union,mem_filter,negdot]
    grind
  · refine (dep (-w) (gneg gw)).trans ((card_le_card ?_).trans (card_union_le _ _))
    intro i hi
    obtain ⟨it,ip⟩ := mem_filter.mp hi
    rw [negdot] at ip
    have := hw i (ts it)
    have := g i (ts it)
    simp only [A,B,s,pos,mem_union,mem_filter,negdot]
    grind

lemma triples {t n : ℕ} (hn : 3*t ≤ n) (X : ℕ → ℕ)
    (mem : ∀ i, i < n → X i ∈ T)
    (inj : ∀ i j, i < n → j < n → X i = X j → i = j)
    (hit : ∀ i, i < t → Hit u v {X i,X (i+t),X (i+(n-t))}) :
    ∃ F, Pack u v F T 3 ∧ t ≤ F.card := by
  let B := fun i => ({X i,X (i+t),X (i+(n-t))} : N)
  have dis : ∀ i < t, ∀ j < t, i ≠ j → Disjoint (B i) (B j) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x h1 h2
    simp only [B,mem_insert,mem_singleton] at h1 h2
    rcases h1 with rfl|rfl|rfl <;> rcases h2 with e|e|e <;>
      have z := inj _ _ (by omega) (by omega) e <;> omega
  refine ⟨(range t).image B,⟨?_,?_⟩,?_⟩
  · intro C hc
    obtain ⟨i,h,rfl⟩ := mem_image.mp hc
    have hi := mem_range.mp h
    have l : X i ≠ X (i+t) := fun e => by
      have := inj _ _ (by omega) (by omega) e
      omega
    have r : X i ≠ X (i+(n-t)) := fun e => by
      have := inj _ _ (by omega) (by omega) e
      omega
    have m : X (i+t) ≠ X (i+(n-t)) := fun e => by
      have := inj _ _ (by omega) (by omega) e
      omega
    have z : (B i).card = 3 := by simp [B,l,r,m]
    exact ⟨insert_subset (mem _ (by omega)) (insert_subset (mem _ (by omega))
      (singleton_subset_iff.mpr (mem _ (by omega)))),by omega,z.le,hit i hi⟩
  · intro C hc D hd ne
    obtain ⟨i,h,rfl⟩ := mem_image.mp hc
    obtain ⟨j,k,rfl⟩ := mem_image.mp hd
    exact dis _ (mem_range.mp h) _ (mem_range.mp k) (fun e => ne (congrArg B e))
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    by_contra ne
    have z := dis i (mem_range.mp hi) j (mem_range.mp hj) ne
    rw [he] at z
    simp [B] at z

lemma arrange (g : Gen u v S p) (ts : T ⊆ S) {t : ℕ}
    (hn : 3*t ≤ T.card) (ht : t ≤ (pos u v T p).card)
    (small : (pos u v T p).card = t ∨ T.card = 3*t)
    (dep : ∀ w, Gen u v S w → (pos u v T p).card ≤ (pos u v T w).card) :
    ∃ F, Pack u v F T 3 ∧ t ≤ F.card := by
  let A := pos u v T p
  let B := pos u v T (-p)
  let s := slope u v p
  obtain ⟨f,hf⟩ := ranks A s
  obtain ⟨h,hh⟩ := ranks B s
  have am : ∀ i, i < A.card → f i ∈ T ∧ 0 < dot u v p (f i) :=
    fun i hi => mem_filter.mp (hf.1 i hi).1
  have bm : ∀ i, i < B.card → h i ∈ T ∧ dot u v p (h i) < 0 := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp (hh.1 i hi).1
    rw [negdot] at l
    exact ⟨m,by omega⟩
  have ab : A.card + B.card = T.card := by
    have e : B = T.filter fun i => ¬ 0 < dot u v p i := by
      apply filter_congr
      intro i hi
      rw [negdot]
      have := g i (ts hi)
      omega
    rw [e]
    exact card_filter_add_card_filter_not _
  have kl : A.card ≤ B.card := dep _ (gneg g)
  change t ≤ A.card at ht
  change A.card = t ∨ T.card = 3*t at small
  let X := fun i => if i < A.card then f i else h (i-A.card)
  have ab1 : ∀ i j, i < A.card → j < B.card → i+B.card ≤ j+A.card → s (f i) ≤ s (h j) :=
    fun _ _ => compareRank hf hh (fun c => (bounds g ts dep c).1)
  have ab2 : ∀ j i, j < B.card → i < A.card → j ≤ i → s (h j) ≤ s (f i) :=
    fun _ _ a b e => compareRank hh hf (fun c => (bounds g ts dep c).2) a b (Nat.add_le_add_right e _)
  apply triples hn X
  · intro i hi
    unfold X
    split
    · exact (am _ (by omega)).1
    · exact (bm _ (by omega)).1
  · intro i j hi hj he
    unfold X at he
    split at he <;> split at he
    · exact hf.2 _ _ (by omega) (by omega) he
    · have a := (am i (by omega)).2
      rw [he] at a
      have := (bm (j-A.card) (by omega)).2
      omega
    · have a := (am j (by omega)).2
      rw [← he] at a
      have := (bm (i-A.card) (by omega)).2
      omega
    · have := hh.2 _ _ (by omega) (by omega) he
      omega
  · intro i hi
    let j := i+(T.card-t)-A.card
    have ia : i < A.card := by omega
    have jb : j < B.card := by unfold j; omega
    obtain ⟨im,ip⟩ := am i ia
    obtain ⟨jm,jp⟩ := bm j jb
    have ij := ab1 i j ia jb (by unfold j; omega)
    unfold X
    rw [ite_eq_left ia,ite_eq_right (show ¬ i+(T.card-t) < A.card by omega)]
    split
    · rename_i ha
      obtain ⟨km,kp⟩ := am (i+t) ha
      have z := middle g (ts im) (ts jm) (ts km) ij
        (ab2 j (i+t) jb ha (by unfold j; omega)) (.inl ⟨ip,jp,kp⟩)
      rwa [show ({f i,f (i+t),h j} : N) = {f i,h j,f (i+t)} by rw [pair_comm (f (i+t))]]
    · let l := i+t-A.card
      have lb : l < B.card := by unfold l; omega
      obtain ⟨lm,lp⟩ := bm l lb
      have z := middle g (ts lm) (ts im) (ts jm)
        (ab2 l i lb ia (by unfold l; omega)) ij (.inr ⟨lp,ip,jp⟩)
      rw [insert_comm]
      exact z

lemma lose (u v : ℕ → ℤ) (T D : N) (w : P) :
    (pos u v T w).card ≤ (pos u v (T \ D) w).card + (pos u v D w).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simp only [pos,mem_filter,mem_union,mem_sdiff] at *
  tauto

lemma enoughTriples (g : Gen u v S p) {t : ℕ} (T : N) (ts : T ⊆ S)
    (hn : 3*t ≤ T.card) (dep : ∀ w, Gen u v S w → t ≤ (pos u v T w).card) :
    ∃ F, Pack u v F T 3 ∧ t ≤ F.card := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have e : ∃ n, ∃ w, Gen u v S w ∧ (pos u v T w).card = n := ⟨_,p,g,rfl⟩
    obtain ⟨w,gw,he⟩ := Nat.find_spec e
    have low : ∀ q, Gen u v S q → (pos u v T w).card ≤ (pos u v T q).card := by
      intro q hq
      rw [he]
      exact Nat.find_min' e ⟨q,hq,rfl⟩
    have ht := dep w gw
    by_cases h : (pos u v T w).card = t ∨ T.card = 3*t
    · exact arrange gw ts hn ht h low
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have ss : T \ {i} ⊂ T := ⟨sdiff_subset,fun b => (mem_sdiff.mp (b hi)).2 (by simp)⟩
    obtain ⟨F,hf,tf⟩ := ih _ ss (ss.1.trans ts) (by
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),card_singleton]
      omega) (by
        intro q hq
        have := low q hq
        have := lose u v T {i} q
        have z : (pos u v {i} q).card ≤ 1 := (card_filter_le _ _).trans (by simp)
        omega)
    exact ⟨F,⟨fun B hb => ⟨(hf.1 B hb).1.trans ss.1,(hf.1 B hb).2⟩,hf.2⟩,tf⟩

lemma sufficient (g : Gen u v S p) {t : ℕ} (T : N) (ts : T ⊆ S)
    (dep : ∀ w, Gen u v S w → t ≤ (pos u v T w).card)
    (M : Fam) (hm : Pack u v M T 2) (sz : 3*t ≤ T.card + M.card) :
    ∃ F, Pack u v F T 3 ∧ t ≤ F.card := by
  induction t generalizing T M with
  | zero => exact ⟨∅,by simp [Pack],by simp⟩
  | succ t ih =>
    rcases M.eq_empty_or_nonempty with e|⟨B,hb⟩
    · subst M
      simp at sz
      exact enoughTriples g T ts sz dep
    obtain ⟨bs,bl,bh,hit⟩ := hm.1 B hb
    have sub : T \ B ⊆ T := sdiff_subset
    have d : ∀ w, Gen u v S w → t ≤ (pos u v (T \ B) w).card := by
      intro w gw
      have z : (pos u v B w).card ≤ 1 := by
        obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (show B.card = 2 by omega)
        rw [eq] at hit bs ⊢
        have a := (opp g (ts (bs (mem_insert_self _ _))) (ts (bs (mem_insert_of_mem (mem_singleton_self _))))).mp hit w gw
        by_cases b : 0 < dot u v w i
        · simp [pos,filter_insert,filter_singleton,b,a.mp b]
        · simp [pos,filter_insert,filter_singleton,b,show 0 < dot u v w j by tauto]
      have := lose u v T B w
      have := dep w gw
      omega
    have m : Pack u v (M.erase B) (T \ B) 2 := by
      constructor
      · intro C hc
        obtain ⟨ne,cm⟩ := mem_erase.mp hc
        exact ⟨fun i hi => mem_sdiff.mpr ⟨(hm.1 C cm).1 hi,disjoint_left.mp (hm.2 _ cm _ hb ne) hi⟩,
          (hm.1 C cm).2⟩
      · intro C hc D hd
        exact hm.2 _ (mem_erase.mp hc).2 _ (mem_erase.mp hd).2
    obtain ⟨F,hf,tf⟩ := ih _ (sub.trans ts) d _ m (by
      rw [card_sdiff_of_subset bs]
      have := card_erase_add_one hb
      omega)
    obtain ⟨hp,he⟩ := extend hf bs bl (by omega) hit
    exact ⟨_,hp,by omega⟩

lemma main (nz : ∀ i ∈ S, u i ≠ 0 ∨ v i ≠ 0) {r t : ℕ} (hr : r ≤ S.card) (ht : 0 < t) :
    (∀ D : N, D ⊆ S → D.card ≤ r → ∃ F, Pack u v F (S \ D) 3 ∧ t ≤ F.card) ↔
    ((∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → r+t ≤ (S.filter fun i => 0 ≤ dot u v (a,b) i).card) ∧
    ∃ M, Pack u v M S 2 ∧ 3*t ≤ (S.card-r) + (M.card-r)) := by
  obtain ⟨p,g⟩ := generic nz
  refine ⟨necessary g hr ht,?_⟩
  rintro ⟨h,M,hm,sz⟩ D ds dr
  obtain ⟨E,he,l⟩ := survive hm D
  refine sufficient g _ sdiff_subset ?_ E he ?_
  · rintro ⟨a,b⟩ gw
    have lb := (h 1 0 (Or.inl one_ne_zero)).trans (card_filter_le _ _)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
    have ab : a ≠ 0 ∨ b ≠ 0 := by
      have z := gw i hi
      by_contra! e
      simp [dot,e.1,e.2] at z
    have z : r+t ≤ (pos u v S (a,b)).card := by
      refine (h a b ab).trans (card_le_card ?_)
      intro j hj
      obtain ⟨js,je⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨js,lt_of_le_of_ne je (Ne.symm (gw j js))⟩
    have := lose u v S D (a,b)
    have l' : (pos u v D (a,b)).card ≤ D.card := card_filter_le _ _
    omega
  · rw [card_sdiff_of_subset ds]
    omega

end OPack

theorem Conjectures.Goldbach.Gh001RobustOriginPacking : (by
  classical
  exact
    ∀ (S : Finset ℕ) (u v : ℕ → ℤ),
      (∀ i ∈ S, u i ≠ 0 ∨ v i ≠ 0) →
      ∀ r t : ℕ, r ≤ S.card → 0 < t →
      let H := fun (a b : ℤ) (i : ℕ) => 0 ≤ a * u i + b * v i
      let G := fun (F : Finset (Finset ℕ)) (T : Finset ℕ) (m : ℕ) =>
        (∀ B ∈ F, B ⊆ T ∧ 2 ≤ B.card ∧ B.card ≤ m ∧
          ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ i ∈ B, H a b i) ∧
        ∀ B ∈ F, ∀ C ∈ F, B ≠ C → Disjoint B C
      ((∀ D : Finset ℕ, D ⊆ S → D.card ≤ r →
        ∃ F : Finset (Finset ℕ), G F (S \ D) 3 ∧ t ≤ F.card) ↔
      ((∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 →
          r+t ≤ (S.filter (H a b)).card) ∧
        ∃ M : Finset (Finset ℕ), G M S 2 ∧
          3*t ≤ (S.card-r) + (M.card-r)))) := by
  intro S u v nz r t hr ht
  exact OPack.main nz hr ht
