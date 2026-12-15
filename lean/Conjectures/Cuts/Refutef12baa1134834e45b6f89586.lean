import Mathlib
import Conjectures.Cuts.Refutefa800e206555fef22a30c34e

-- The progression estimates used below are from FrontGrowth by quietsmile.
open Finset FrontGrowth
open scoped Classical

namespace T613
noncomputable section

def C (s : Finset ℕ) : Matrix ↥s ↥s ℚ :=
  Matrix.of fun i j => (1/2:ℚ) ^ Nat.dist i.val j.val / 2

def leftOf (s : Finset ℕ) (x : ℕ) := s.filter fun y => y < x

def fac (d : ℕ) : ℚ := (1 - (1/4:ℚ)^d)/2

def W (s : Finset ℕ) (x : ℕ) : ℚ :=
  if h : (leftOf s x).Nonempty then fac (x - (leftOf s x).max' h) else 1/2

lemma rows (x : ℕ) (s : Finset ℕ) (lt : ∀ y ∈ s, y < x) (hs : s.Nonempty) :
    (C (insert x s)).det = (C s).det * fac (x - s.max' hs) := by
  let a := s.max' hs
  have ha := max'_mem s hs
  have ax : a < x := lt a ha
  let f : (↥s ⊕ Unit) → ↥(insert x s : Finset ℕ) :=
    Sum.elim (fun i => ⟨i.val, mem_insert_of_mem i.property⟩)
      (fun _ => ⟨x,mem_insert_self _ _⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (i|i) (j|j) h
      · have hh := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext hh)
      · exact False.elim ((lt _ i.property).ne (congrArg Subtype.val h))
      · exact False.elim ((lt _ j.property).ne (congrArg Subtype.val h.symm))
      · exact congrArg Sum.inr (Subsingleton.elim i j)
    · rintro ⟨y,hy⟩
      rcases mem_insert.mp hy with rfl | h
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl ⟨y,h⟩, rfl⟩
  let e := Equiv.ofBijective f bij
  let A := (C (insert x s)).submatrix e e
  let u : ↥s ⊕ Unit := Sum.inr ()
  let v : ↥s ⊕ Unit := Sum.inl ⟨a,ha⟩
  let r : ℚ := -((1/2:ℚ)^(x-a))
  let B := Matrix.of fun (i : ↥s) (_ : Unit) => A (Sum.inl i) u
  let D : Matrix Unit Unit ℚ := Matrix.of fun _ _ => fac (x-a)
  have eq : A.updateRow u (A u + r • A v) = Matrix.fromBlocks (C s) B 0 D := by
    ext i j
    rcases i with i | ⟨⟩
    · rw [Matrix.updateRow_ne (show Sum.inl i ≠ u by simp [u])]
      cases j <;> rfl
    · change A.updateRow u (A u + r • A v) u j = _
      rw [Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases j with j | ⟨⟩
      · change (1/2:ℚ)^(Nat.dist x j.val)/2 +
          -((1/2:ℚ)^(x-a)) * ((1/2:ℚ)^(Nat.dist a j.val)/2) = 0
        have hj : j.val ≤ a := le_max' s _ j.property
        rw [show Nat.dist x j.val = x-a + Nat.dist a j.val by unfold Nat.dist; omega,
          pow_add]
        ring
      · change (1/2:ℚ)^(Nat.dist x x)/2 +
          -((1/2:ℚ)^(x-a)) * ((1/2:ℚ)^(Nat.dist a x)/2) = fac (x-a)
        rw [show Nat.dist x x = 0 by simp, show Nat.dist a x = x-a by unfold Nat.dist; omega,
          fac, show (1/4:ℚ) = 1/2 * (1/2) by norm_num, mul_pow]
        ring
  rw [← Matrix.det_submatrix_equiv_self e]
  change A.det = _
  rw [← Matrix.det_updateRow_add_smul_self A (show u ≠ v by simp [u,v]) r,eq,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_eq_elem_of_subsingleton D ()]
  rfl

lemma det_formula (s : Finset ℕ) : (C s).det = ∏ x ∈ s, W s x := by
  induction s using Finset.induction_on_max with
  | empty => rw [Matrix.det_isEmpty, prod_empty]
  | insert x s lt ih =>
    have hx : x ∉ s := fun h => (lt x h).false
    have l : leftOf (insert x s) x = s := by
      ext y
      simp only [leftOf,mem_filter,mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne,fun h => ⟨Or.inr h,lt y h⟩⟩
    have b : (∏ y ∈ s, W (insert x s) y) = ∏ y ∈ s, W s y := by
      refine prod_congr rfl ?_
      intro y hy
      have le := lt y hy
      have h : leftOf (insert x s) y = leftOf s y := by
        ext z
        simp only [leftOf,mem_filter,mem_insert]
        exact ⟨fun k => ⟨k.1.resolve_left (by omega),k.2⟩, fun k => ⟨Or.inr k.1,k.2⟩⟩
      unfold W
      simp only [h]
    rw [prod_insert hx,b,← ih,mul_comm]
    by_cases hs : s.Nonempty
    · rw [rows x s lt hs]
      simp [W,l,hs]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      rw [Matrix.det_isEmpty (A := C ∅), one_mul]
      let _ : Subsingleton ↥(insert x ∅ : Finset ℕ) :=
        ⟨fun i j => Subtype.ext ((show i.val = x by simpa using i.property).trans
          (show j.val = x by simpa using j.property).symm)⟩
      rw [Matrix.det_eq_elem_of_subsingleton _ ⟨x, by simp⟩]
      have he : ¬ (leftOf (insert x ∅) x).Nonempty := by
        rintro ⟨y,hy⟩
        obtain ⟨hm,hl⟩ := mem_filter.mp hy
        have eq : y = x := by simpa using hm
        exact hl.ne eq
      change (1/2:ℚ)^(Nat.dist x x)/2 = _
      rw [W,dite_eq_right he,show Nat.dist x x = 0 by simp,pow_zero]

lemma fmono : Monotone fac := by
  intro x y h
  unfold fac
  have := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/4) (by norm_num) h
  linarith

lemma fmax (d : ℕ) : fac d ≤ 1/2 := by
  unfold fac
  have : 0 ≤ (1/4:ℚ)^d := by positivity
  linarith

lemma Wsub {s t : Finset ℕ} (sub : s ⊆ t) (x : ℕ) : W t x ≤ W s x := by
  unfold W
  by_cases h : (leftOf s x).Nonempty
  · have ss : leftOf s x ⊆ leftOf t x := filter_subset_filter _ sub
    rw [dite_eq_left (h.mono ss),dite_eq_left h]
    apply fmono
    exact Nat.sub_le_sub_left (le_max' _ _ (ss (max'_mem _ h))) _
  · rw [dite_eq_right h]
    split
    · exact fmax _
    · exact le_rfl

lemma Wlower {s : Finset ℕ} {x d : ℕ} (h : ∀ y ∈ s, y < x → d ≤ x-y) :
    fac d ≤ W s x := by
  unfold W
  split
  next he =>
    obtain ⟨m,lt⟩ := mem_filter.mp (max'_mem _ he)
    exact fmono (h _ m lt)
  · exact fmax _

lemma Wnear {s : Finset ℕ} {x : ℕ} (h : x ∈ s) : W s (x+2) ≤ 15/32 := by
  have m : x ∈ leftOf s (x+2) := mem_filter.mpr ⟨h,by omega⟩
  have e : (leftOf s (x+2)).Nonempty := ⟨x,m⟩
  rw [W,dite_eq_left e]
  have := le_max' _ _ m
  exact (fmono (show x+2 - (leftOf s (x+2)).max' e ≤ 2 by omega)).trans (by norm_num [fac])

lemma Wpos (s : Finset ℕ) (x : ℕ) : 0 < W s x :=
  lt_of_lt_of_le (by norm_num [fac] : (0:ℚ) < fac 1) (Wlower fun _ _ lt => by omega)

def sep (s : Finset ℕ) := ∀ x ∈ s, Odd x
def J (s t : Finset ℕ) := t.filter fun z => z ∉ s ∧ ∃ x ∈ s, x ∉ t ∧ z = x+2
def G (s : Finset ℕ) (x : ℕ) : ℚ := if x ∈ s then W s x else 1
def bump (b : ℚ) (s : Finset ℕ) (x : ℕ) : ℚ := if x ∈ s then b else 1
def r : ℚ := 17/16

lemma bumpG (s t : Finset ℕ) (odd : sep t) (z : ℕ) (mem : z ∈ s ∪ t) :
    W (s ∪ t) z * bump r (J s t) z ≤
    G s z * G t z * bump (r^13) (s ∩ t) z := by
  have L : W (s ∪ t) z ≤ W s z := Wsub subset_union_left _
  have R : W (s ∪ t) z ≤ W t z := Wsub subset_union_right _
  by_cases hs : z ∈ s
  · have nj : z ∉ J s t := fun h => (mem_filter.mp h).2.1 hs
    by_cases ht : z ∈ t
    · have bound : fac 2 ≤ W t z := by
        apply Wlower
        intro y hy hyz
        obtain ⟨a,ha⟩ := odd y hy
        obtain ⟨b,hb⟩ := odd z ht
        omega
      have key : (1:ℚ) ≤ W t z * r^13 :=
        le_trans (by norm_num [r,fac] : (1:ℚ) ≤ fac 2 * r^13)
          (mul_le_mul_of_nonneg_right bound (by norm_num [r]))
      simp [G,bump,nj,hs,ht]
      rw [mul_assoc]
      exact L.trans (le_mul_of_one_le_right (Wpos s z).le key)
    · simpa [G,bump,nj,hs,ht] using L
  · have ht := (mem_union.mp mem).resolve_left hs
    by_cases hj : z ∈ J s t
    · obtain ⟨x,hx,nx,rfl⟩ := (mem_filter.mp hj).2.2
      have bound : fac 4 ≤ W t (x+2) := by
        apply Wlower
        intro y hy hyz
        obtain ⟨a,ha⟩ := odd y hy
        obtain ⟨b,hb⟩ := odd _ ht
        have ne : y ≠ x := fun e => nx (e ▸ hy)
        omega
      have aux := Wnear (mem_union.mpr (.inl hx) : x ∈ s ∪ t)
      simp [G,bump,hj,hs,ht]
      exact le_trans (mul_le_mul_of_nonneg_right aux (by norm_num [r] : (0:ℚ) ≤ r))
        (le_trans (by norm_num [r,fac] : (15/32:ℚ)*r ≤ fac 4) bound)
    · simpa [G,bump,hj,hs,ht] using R

lemma prodG {s t : Finset ℕ} (h : s ⊆ t) : (∏ x ∈ t, G s x) = (C s).det := by
  rw [det_formula, ← prod_subset h (f := G s) (by intros; simp_all [G])]
  exact prod_congr rfl fun x hx => by simp [G,hx]

lemma prodB {s t : Finset ℕ} (b : ℚ) (h : s ⊆ t) :
    (∏ x ∈ t, bump b s x) = b^s.card := by
  rw [← prod_subset h (f := bump b s) (by intros; simp_all [bump])]
  calc
    _ = ∏ _ ∈ s, b := prod_congr rfl fun x hx => by simp [bump,hx]
    _ = _ := prod_const _

lemma det_pos (s : Finset ℕ) : 0 < (C s).det := by
  rw [det_formula]
  exact prod_pos fun x _ => Wpos s x

lemma major (s t : Finset ℕ) (odd : sep t) :
    (C (s ∪ t)).det * r^(J s t).card ≤ (C s).det * (C t).det * (r^13)^(s ∩ t).card := by
  have sub : J s t ⊆ s ∪ t := (filter_subset _ t).trans subset_union_right
  have sub' : s ∩ t ⊆ s ∪ t := inter_subset_union
  have h := prod_le_prod₀ (fun z hz =>
    mul_nonneg (Wpos _ z).le (show 0 ≤ bump r (J s t) z by unfold bump; split <;> norm_num [r]))
    (bumpG s t odd)
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,
    ← det_formula,prodB _ sub,prodB _ sub',prodG subset_union_left,prodG subset_union_right] at h
  exact h

lemma scarcity (s t : Finset ℕ) (odd : sep t) (k : ℕ)
    (hyp : 2^s.card * ((C s).det * (C t).det)^k < (C (s ∪ t)).det^k) :
    (J s t).card ≤ 13 * (s ∩ t).card := by
  by_contra! h
  have hh := major s t odd
  rw [← pow_mul] at hh
  have pp := mul_pos (det_pos s) (det_pos t)
  have h' := hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num [r] : (1:ℚ) ≤ r) h.le) pp.le)
  have le := le_of_mul_le_mul_right h' (pow_pos (by norm_num [r] : 0 < r) _)
  exact hyp.not_ge ((pow_le_pow_left₀ (det_pos _).le le k).trans
    (le_mul_of_one_le_left (pow_pos pp k).le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))))

def P (n : ℕ) := (Ico 3 n).filter Nat.Prime
def Q (n : ℕ) := (P n).image fun x => n-x

lemma qsep {n : ℕ} (ev : Even n) : sep (Q n) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  obtain ⟨l,t⟩ := mem_Ico.mp hy
  obtain ⟨a,ha⟩ := py.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := ev
  exact ⟨b-a-1,by omega⟩

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma shifted (n N : ℕ) (small : Finset.card (J (P n) (Q n)) ≤ 13 * Finset.card (P n ∩ Q n)) :
    Finset.card ((pairs N (0:ZMod m) 262144).filter (fun z => z.1+z.2+2 = n)) ≤
      15 * Finset.card (P n ∩ Q n) := by
  let I := P n ∩ Q n
  let B := I.image fun x => x+2
  let U := (I ∪ B) ∪ J (P n) (Q n)
  have count : Finset.card U ≤ 15 * Finset.card I := by
    have hb : Finset.card B ≤ Finset.card I := card_image_le
    have hu : Finset.card U ≤ Finset.card (I ∪ B) + Finset.card (J (P n) (Q n)) := card_union_le _ _
    have hi := card_union_le I B
    change Finset.card (J (P n) (Q n)) ≤ 13 * Finset.card I at small
    omega
  apply le_trans _ count
  apply card_le_card_of_injOn (fun z => z.1+2)
  · rintro ⟨x,y⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨_,px,py,lx,ly,_⟩ := mem_filter.mp h
    change x+y+2 = n at e
    change 262144 ≤ x at lx
    change 262144 ≤ y at ly
    have hx : x ∈ P n := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,px⟩
    have hy : y ∈ P n := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,py⟩
    have hz : x+2 ∈ Q n := mem_image.mpr ⟨y,hy,by omega⟩
    change x+2 ∈ U
    by_cases hp : x+2 ∈ P n
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hp,hz⟩))
    by_cases hq : x ∈ Q n
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,hq⟩,rfl⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hz,hp,x,hx,hq,rfl⟩)
  · rintro ⟨x,y⟩ h ⟨a,b⟩ h' e
    have h1 : x+y+2 = n := (mem_filter.mp h).2
    have h2 : a+b+2 = n := (mem_filter.mp h').2
    change x+2 = a+2 at e
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)

omit [NeZero m] in
lemma unshifted {n N : ℕ} (lim : n ≤ 3*N) (res : (n:ZMod m) = 2) :
    Finset.card (P n ∩ Q n) ≤ Finset.card ((pairs (3*N) (2:ZMod m) 0).filter (fun z => z.1+z.2 = n)) := by
  apply card_le_card_of_injOn (fun x => (x,n-x)) _ (fun _ _ _ _ e => (Prod.mk.inj e).1)
  intro x hx
  obtain ⟨l,r'⟩ := mem_inter.mp hx
  obtain ⟨y,hy,h⟩ := mem_image.mp r'
  change n-y = x at h
  obtain ⟨lx,px⟩ := mem_filter.mp l
  obtain ⟨ly,py⟩ := mem_filter.mp hy
  obtain ⟨_,_⟩ := mem_Ico.mp lx
  obtain ⟨_,_⟩ := mem_Ico.mp ly
  have add : x+y = n := by omega
  change (x,n-x) ∈ _
  rw [show n-x = y by omega]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ioc.mpr ⟨px.pos,by omega⟩,mem_Ioc.mpr ⟨py.pos,by omega⟩⟩,px,py,
    Nat.zero_le _,Nat.zero_le _,?_⟩,add⟩
  change (x:ZMod m) + y = 2
  rw [← Nat.cast_add,add,res]

-- Group the two counts by the same even parameter before using the
-- progression bounds. The first sum has been translated by two.
def thin := ∀ n : ℕ, 65536 ≤ n → Even n →
    Finset.card (J (P n) (Q n)) ≤ 13 * Finset.card (P n ∩ Q n)

lemma compare (H : thin) (N : ℕ) (hN : 2 ≤ N) :
    Finset.card (pairs N (0 : ZMod m) 262144) ≤ 15 * Finset.card (pairs (3*N) (2 : ZMod m) 0) := by
  let S := (Icc 65536 (3*N)).filter fun (n : ℕ) => Even n ∧ (n:ZMod m) = 2
  let A := pairs N (0:ZMod m) 262144
  let B := pairs (3*N) (2:ZMod m) 0
  let F := fun z : ℕ × ℕ => z.1 + z.2 + 2
  let T := fun z : ℕ × ℕ => z.1 + z.2
  have image : Set.MapsTo F ↑A ↑S := by
    rintro ⟨a,b⟩ hab
    simp only [A,pairs,mem_coe,mem_filter,mem_product,mem_Ioc] at hab
    obtain ⟨⟨⟨_,l⟩,_,u⟩,pa,pb,x,y,eq⟩ := hab
    obtain ⟨i,hi⟩ := pa.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := pb.odd_of_ne_two (by omega)
    change a+b+2 ∈ S
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨i+j+2,by omega⟩,?_⟩
    push_cast
    rw [eq,zero_add]
  calc
    Finset.card A = ∑ n ∈ S, Finset.card (A.filter fun z => F z = n) := card_eq_sum_card_fiberwise image
    _ ≤ ∑ n ∈ S, 15 * Finset.card (B.filter fun z => T z = n) := by
      apply sum_le_sum
      intro n h
      obtain ⟨lim,ev,res⟩ := mem_filter.mp h
      obtain ⟨l,u⟩ := mem_Icc.mp lim
      exact (shifted (m := m) n N (H n l ev)).trans
        (Nat.mul_le_mul_left 15 (unshifted u res))
    _ ≤ 15 * Finset.card B := by
      rw [← mul_sum,sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)

lemma contradiction_of_thin (H : thin) : False := by
  obtain ⟨a,ha,sparseA⟩ := FrontGrowth.sparse
  obtain ⟨N,K,hn,hk,densityA⟩ := FrontGrowth.scale a
  have low := FrontGrowth.lower (fun t h => (densityA t h).1)
  have high := FrontGrowth.upper hk (fun t h => (densityA t h).2)
  have bad := low.trans ((compare (m := a) H N hn).trans (Nat.mul_le_mul_left 15 high))
  have unit : (1:ZMod a) ∈ good a := by
    simp [good,show (2:ZMod a)-1 = 1 by ring]
  have pos := card_pos.mpr ⟨_,unit⟩
  have aux : 15 * (Finset.card (good a)*576+24) < a.totient := by omega
  have kp : 0 < K := lt_of_lt_of_le (Nat.mul_pos (NeZero.pos a) (NeZero.pos a)) hk
  apply (Nat.mul_lt_mul_of_pos_right aux (Nat.mul_pos kp kp)).not_ge
  exact bad.trans (by apply le_of_eq; ring)

end
end T613

theorem Conjectures.Cuts.Refutef12baa1134834e45b6f89586 : ¬ (
by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let Q := P.image (fun p => n-p)
      let k := Nat.log 2 n
      ∀ r : ℚ, 0 ≤ r → 2*r ≤ 1 →
        let D := fun S : Finset ℕ =>
          (Matrix.of (fun i j : ↥S => r^(Nat.dist i.val j.val) / 2)).det
        2^P.card * (D P * D Q)^(2*k) < (D (P ∪ Q))^(2*k)
) := by
  classical
  intro H
  apply T613.contradiction_of_thin
  intro n hn ev
  exact T613.scarcity (T613.P n) (T613.Q n) (T613.qsep ev) (2 * Nat.log 2 n)
    (H n hn ev (1/2) (by norm_num) (by norm_num))
