import Mathlib
namespace GB
open Finset
noncomputable section
variable {A : Type} [DecidableEq A] {L R : Finset A} {s c : A → ℚ}
def fit (L R : Finset A) (s c : A → ℚ) (v u : ℚ) :=
  0 < v ∧ (∀ i ∈ L, c i - v*s i ≤ u) ∧ (∀ i ∈ R, u ≤ c i - v*s i) ∧
  (∃ i ∈ L, c i - v*s i = u) ∧ (∃ i ∈ R, c i - v*s i = u)
def rim (L R : Finset A) (s c : A → ℚ) (j : A) :=
  j ∈ R ∧ (∀ i ∈ L, s j ≤ s i) ∧ (∀ i ∈ R, s i ≤ s j ∧ (s i = s j → c j ≤ c i))
lemma bound {v u : ℚ} (h : fit L R s c v u) (hc : ∀ i ∈ L, c i < 0)
    (hd : ∀ i ∈ R, 0 < c i) :
    ∃ i ∈ L, ∃ j ∈ R, s i < s j ∧ ∀ w t, fit L R s c w t → w ≤ v ∧ (w = v → t = u) := by
  obtain ⟨hv,_,_,⟨i,hi,ei⟩,j,hj,ej⟩ := h
  have e : 0 < v * (s j - s i) := by linarith [hc i hi, hd j hj]
  have p := pos_of_mul_pos_right e hv.le
  refine ⟨i,hi,j,hj,sub_pos.mp p,fun w t g => ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ p
    linarith [g.2.1 i hi,g.2.2.1 j hj]
  · rintro rfl
    linarith [g.2.1 i hi,g.2.2.1 j hj]
lemma sweep (hc : ∀ i ∈ L, c i < 0) (hd : ∀ i ∈ R, 0 < c i) (hr : R.Nonempty) :
    (∃ v u, fit L R s c v u) ∨ ∃ j, rim L R s c j := by
  classical
  let D := (L ×ˢ R).filter fun e => s e.1 < s e.2
  by_cases h : D.Nonempty
  · left
    obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_min_image D (fun e => (c e.2 - c e.1)/(s e.2 - s e.1)) h
    simp only [D,mem_filter,mem_product] at hij hm
    obtain ⟨⟨hi,hj⟩,hs⟩ := hij
    let v := (c j - c i)/(s j - s i)
    have hv : 0 < v := div_pos (sub_pos.mpr ((hc i hi).trans (hd j hj))) (sub_pos.mpr hs)
    have eq : c i - v*s i = c j - v*s j := by
      linarith [show v*(s j-s i) = c j-c i from div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')]
    have all : ∀ a ∈ L, ∀ b ∈ R, c a - v*s a ≤ c b - v*s b := by
      intro a ha b hb
      rcases lt_or_ge (s a) (s b) with hab|hab
      · have hh : v ≤ (c b-c a)/(s b-s a) := hm (a,b) ⟨⟨ha,hb⟩,hab⟩
        linarith [(le_div_iff₀ (sub_pos.mpr hab)).mp hh]
      · linarith [mul_le_mul_of_nonneg_left hab hv.le,hc a ha,hd b hb]
    exact ⟨v,_,hv,fun a ha => (all a ha j hj).trans_eq eq.symm,all i hi,⟨i,hi,rfl⟩,j,hj,eq.symm⟩
  · right
    obtain ⟨k,hk,m⟩ := exists_max_image R s hr
    obtain ⟨j,hj,n⟩ := exists_min_image (R.filter fun x => s x = s k) c ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
    obtain ⟨hj,e⟩ := mem_filter.mp hj
    exact ⟨j,hj,fun i hi => le_of_not_gt fun p => h ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,p⟩⟩,
      fun i hi => ⟨(m i hi).trans_eq e.symm,fun p => n i (mem_filter.mpr ⟨hi,p.trans e⟩)⟩⟩
end
end GB
namespace GB
open Finset
noncomputable section
abbrev Pt := ℤ × ℤ
abbrev SetP := Finset Pt
abbrev Pair := SetP × SetP
def X (k : ℚ) (x : Pt) : ℚ := x.1 + k*x.2
def dx (k : ℚ) (x y : Pt) := X k y - X k x
def dy (x y : Pt) : ℚ := y.2 - x.2
def N (x y : Pt) : ℚ := ((y.1:ℚ)-x.1)^2 + ((y.2:ℚ)-x.2)^2
def sl (k : ℚ) (x y : Pt) := dy x y / dx k x y
def ct (k : ℚ) (x y : Pt) := N x y / dx k x y
def sep (P : SetP) (k : ℚ) := Set.InjOn (X k) (P : Set Pt)
def side (S : SetP) (k : ℚ) (d : ℚ) (x : Pt) := S.filter fun y => 0 < d * dx k x y
def sg (d : ℚ) := d = 1 ∨ d = -1
def ok (x y p : Pt) :=
  let t := (y.1-x.1)*(p.2-x.2) - (y.2-x.2)*(p.1-x.1)
  t < 0 ∨ (t = 0 ∧ 0 < (p.1-x.1)*(p.1-y.1) + (p.2-x.2)*(p.2-y.2))
instance (x y p : Pt) : Decidable (ok x y p) := by unfold ok; infer_instance
variable {P S : SetP} {k d : ℚ} {x y p : Pt}
lemma separate (P : SetP) : ∃ k, sep P k := by
  let B := (P ×ˢ P).image fun e => ((e.1.1:ℚ)-e.2.1)/((e.2.2:ℚ)-e.1.2)
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset B
  refine ⟨k,fun x hx y hy h => ?_⟩
  unfold X at h
  by_cases he : y.2 = x.2
  · rw [he] at h
    exact Prod.ext (by exact_mod_cast add_right_cancel h) he.symm
  · exact False.elim (hk (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast he : (y.2:ℚ) ≠ x.2))).mpr (by linarith)⟩))
lemma np (h : y ≠ x) : 0 < N x y := by
  unfold N
  rcases not_and_or.mp (mt Prod.ext_iff.mpr h) with a|a
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast a))) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast a)))
lemma dn (hd : sg d) : d ≠ 0 := by rcases hd with rfl|rfl <;> norm_num
lemma sn (h : y ∈ side S k d x) : y ≠ x := by
  rintro rfl
  have t := (mem_filter.mp h).2
  simp [dx] at t
lemma cp (h : y ∈ side S k d x) : 0 < d * ct k x y := by
  have t := (mem_filter.mp h).2
  unfold ct
  rw [← mul_div_assoc]
  rcases mul_pos_iff.mp t with ⟨a,b⟩|⟨a,b⟩
  · exact div_pos (mul_pos a (np (sn h))) b
  · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos a (np (sn h))) b
lemma coord (hd : sg d) (h : dx k x p ≠ 0) :
    ((p.1:ℚ)-x.1) = d*dx k x p*(d*(1-k*sl k x p)) ∧
    ((p.2:ℚ)-x.2) = d*dx k x p*(d*sl k x p) := by
  have e : dx k x p * sl k x p = dy x p := mul_div_cancel₀ _ h
  have f : (p.1:ℚ)-x.1 = dx k x p - k*dy x p := by unfold dx X dy; ring
  rw [f,← show dy x p = (p.2:ℚ)-x.2 from rfl,← e]
  rcases hd with rfl|rfl <;> constructor <;> ring
def wt (k d s : ℚ) := (d*(1-k*s))^2 + (d*s)^2
lemma wp (hd : sg d) (k s : ℚ) : 0 < wt k d s := by
  by_cases h : s = 0
  · rcases hd with rfl|rfl <;> simp [wt,h]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero (dn hd) h))
lemma cost (hd : sg d) (h : dx k x p ≠ 0) :
    d*ct k x p = d*dx k x p*wt k d (sl k x p) := by
  obtain ⟨a,b⟩ := coord hd h
  unfold ct N wt
  rw [a,b,← mul_div_assoc,div_eq_iff h]
  rcases hd with rfl|rfl <;> ring
lemma orient (hd : sg d) (hy : 0 < d*dx k x y) (hp : dx k x p ≠ 0) :
    ok x y p ↔ d*dx k x p*(sl k x p-sl k x y) < 0 ∨
    (sl k x p = sl k x y ∧ 0 < d*dx k x p*(d*ct k x p-d*ct k x y)) := by
  have hn := right_ne_zero_of_mul (ne_of_gt hy)
  have e : ((y.1:ℚ)-x.1)*(p.2-x.2)-((y.2:ℚ)-x.2)*(p.1-x.1) =
      d*dx k x y*(d*dx k x p*(sl k x p-sl k x y)) := by
    rw [(coord hd hp).1,(coord hd hp).2,(coord hd hn).1,(coord hd hn).2]
    rcases hd with rfl|rfl <;> ring
  have f : sl k x p = sl k x y →
      ((p.1:ℚ)-x.1)*(p.1-y.1)+((p.2:ℚ)-x.2)*(p.2-y.2) =
      d*dx k x p*(d*ct k x p-d*ct k x y) := by
    intro hs
    rw [show (p.1:ℚ)-y.1 = (p.1-x.1:ℚ)-(y.1-x.1:ℚ) by ring,
      show (p.2:ℚ)-y.2 = (p.2-x.2:ℚ)-(y.2-x.2:ℚ) by ring,
      (coord hd hp).1,(coord hd hp).2,(coord hd hn).1,(coord hd hn).2,cost hd hp,cost hd hn,hs]
    unfold wt
    ring
  unfold ok
  dsimp only
  have aux : ∀ a b : ℤ, (a < 0 ∨ a = 0 ∧ 0 < b) ↔ ((a:ℚ) < 0 ∨ (a:ℚ) = 0 ∧ 0 < (b:ℚ)) := by
    intros; norm_cast
  rw [aux]
  push_cast
  rw [e,show ∀ a : ℚ, d*dx k x y*a < 0 ↔ a < 0 from fun a => by simpa using (show d*dx k x y*a < d*dx k x y*0 ↔ a < 0 from mul_lt_mul_iff_right₀ hy),mul_eq_zero,or_iff_right hy.ne',mul_eq_zero,
    or_iff_right (mul_ne_zero (dn hd) hp),sub_eq_zero]
  by_cases hs : sl k x p = sl k x y
  · rw [f hs]
  · simp [hs]
def edge (S : SetP) (k d : ℚ) (x y : Pt) :=
  y ∈ side S k d x ∧ ∀ p ∈ S, p ≠ x → p ≠ y → ok x y p
def F (S : SetP) (k d : ℚ) (x : Pt) :=
  fit (side S k (-d) x) (side S k d x) (sl k x) (fun p => d*ct k x p)
def H (S : SetP) (k d : ℚ) (x : Pt) :=
  rim (side S k (-d) x) (side S k d x) (sl k x) (fun p => d*ct k x p)
lemma cn (h : p ∈ side S k (-d) x) : d * ct k x p < 0 := by simpa using cp h
lemma dxn (h : p ∈ side S k d x) : dx k x p ≠ 0 :=
  right_ne_zero_of_mul (ne_of_gt (mem_filter.mp h).2)
lemma uniq (hs : sep S k) (hd : sg d) (a : p ∈ side S k d x) (b : y ∈ side S k d x)
    (e : sl k x p = sl k x y) (f : d*ct k x p = d*ct k x y) : p = y := by
  rw [cost hd (dxn a),cost hd (dxn b),e] at f
  exact hs (mem_filter.mp a).1 (mem_filter.mp b).1 (sub_left_inj.mp
    (mul_left_cancel₀ (dn hd) (mul_right_cancel₀ (wp hd k _).ne' f)))
lemma heq (hs : sep S k) (hx : x ∈ S) (hd : sg d) :
    H S k d x y ↔ edge S k d x y := by
  constructor
  · rintro ⟨hy,l,r⟩
    refine ⟨hy,fun p hp px py => ?_⟩
    have hn : dx k x p ≠ 0 := sub_ne_zero.mpr fun h => px (hs hp hx h)
    rw [orient hd (mem_filter.mp hy).2 hn]
    rcases lt_or_gt_of_ne (mul_ne_zero (dn hd) hn) with a|a
    · have b : p ∈ side S k (-d) x := mem_filter.mpr ⟨hp,by simpa using a⟩
      rcases (l p b).eq_or_lt with e|e
      · exact .inr ⟨e.symm,mul_pos_of_neg_of_neg a (sub_neg.mpr ((cn b).trans (cp hy)))⟩
      exact .inl (mul_neg_of_neg_of_pos a (sub_pos.mpr e))
    · have b : p ∈ side S k d x := mem_filter.mpr ⟨hp,a⟩
      rcases (r p b).1.eq_or_lt with e|e
      · exact .inr ⟨e,mul_pos a (sub_pos.mpr (lt_of_le_of_ne ((r p b).2 e)
          fun f => py (uniq hs hd b hy e f.symm)))⟩
      exact .inl (mul_neg_of_pos_of_neg a (sub_neg.mpr e))
  · rintro ⟨hy,h⟩
    refine ⟨hy,?_,?_⟩
    · intro p hp
      by_contra! e
      have a : d*dx k x p < 0 := by simpa using (mem_filter.mp hp).2
      have b := (orient hd (mem_filter.mp hy).2 (dxn hp)).mp
        (h p (mem_filter.mp hp).1 (sn hp) (by rintro rfl; exact lt_irrefl _ e))
      exact b.elim (not_lt.mpr (mul_pos_of_neg_of_neg a (sub_neg.mpr e)).le) (fun g => e.ne g.1)
    · intro p hp
      by_cases e : p = y
      · subst p; exact ⟨le_rfl,fun _ => le_rfl⟩
      have a := (mem_filter.mp hp).2
      rcases (orient hd (mem_filter.mp hy).2 (dxn hp)).mp (h p (mem_filter.mp hp).1 (sn hp) e) with b|⟨b,c⟩
      · have t : sl k x p < sl k x y := by
          by_contra! z
          exact b.not_ge (mul_nonneg a.le (sub_nonneg.mpr z))
        exact ⟨t.le,fun f => False.elim (t.ne f)⟩
      exact ⟨b.le,fun _ => (sub_pos.mp (pos_of_mul_pos_right c a.le)).le⟩
lemma onlyH (hs : sep S k) (hd : sg d) (a : H S k d x p) (b : H S k d x y) : p = y := by
  have e := le_antisymm (b.2.2 p a.1).1 (a.2.2 y b.1).1
  exact uniq hs hd a.1 b.1 e (le_antisymm ((a.2.2 y b.1).2 e.symm) ((b.2.2 p a.1).2 e))
lemma onlyF {v u w t : ℚ} (a : F S k d x v u) (b : F S k d x w t) : v = w ∧ u = t := by
  obtain ⟨_,_,_,_,_,g⟩ := bound a (fun _ => cn) (fun _ => cp)
  obtain ⟨_,_,_,_,_,f⟩ := bound b (fun _ => cn) (fun _ => cp)
  have e := le_antisymm (f v u a).1 (g w t b).1
  exact ⟨e,(f v u a).2 e⟩
lemma excl {v u : ℚ} (a : F S k d x v u) (b : H S k d x y) : False := by
  obtain ⟨i,hi,j,hj,e,_⟩ := bound a (fun _ => cn) (fun _ => cp)
  exact e.not_ge (((b.2.2 j hj).1).trans (b.2.1 i hi))
end
end GB
namespace GB
open Finset
noncomputable section
open scoped Classical
variable {P S : SetP} {k d v u : ℚ} {x p : Pt} {T : Pair}
def powerI (a b m : ℤ) (p : Pt) := (m*p.1-a)^2 + (m*p.2-b)^2
def circles (P : SetP) := (P.powerset ×ˢ P.powerset).filter (fun T =>
  3 ≤ T.1.card ∧ ∃ a b m z : ℤ, 0 < m ∧ T.1 = P.filter (fun p => powerI a b m p = z) ∧
    T.2 = P.filter (fun p => z < powerI a b m p))
def G (k d : ℚ) (x : Pt) (v u : ℚ) (p : Pt) :=
  N x p - d*dx k x p*u - d*dy x p*v
def form (P : SetP) (k d : ℚ) (x : Pt) (v u : ℚ) : Pair :=
  (P.filter fun p => G k d x v u p = 0,P.filter fun p => 0 < G k d x v u p)
lemma bridge {a b m : ℤ} (hm : 0 < m)
    (ha : (m:ℚ)*(d*u+2*x.1) = 2*a)
    (hb : (m:ℚ)*(d*(k*u+v)+2*x.2) = 2*b) :
    form P k d x v u =
      (P.filter fun p => powerI a b m p = powerI a b m x,
       P.filter fun p => powerI a b m x < powerI a b m p) := by
  have e (p : Pt) : (powerI a b m p:ℚ) - powerI a b m x = (m:ℚ)^2 * G k d x v u p := by
    unfold powerI G N dx X dy
    push_cast
    linear_combination (m:ℚ)*(p.1-x.1)*ha + (m:ℚ)*(p.2-x.2)*hb
  have pos : 0 < (m:ℚ)^2 := by positivity
  apply Prod.ext <;> apply filter_congr <;> intro p _
  · change G k d x v u p = 0 ↔ _
    rw [← mul_eq_zero_iff_left pos.ne',← e,sub_eq_zero]
    norm_cast
  · change 0 < G k d x v u p ↔ _
    rw [← mul_pos_iff_of_pos_left pos,← e,sub_pos]
    norm_cast
lemma toInt (P : SetP) (k d : ℚ) (x : Pt) (v u : ℚ) :
    ∃ a b m z : ℤ, 0 < m ∧ (form P k d x v u).1 = P.filter (fun p => powerI a b m p = z) ∧
      (form P k d x v u).2 = P.filter (fun p => z < powerI a b m p) := by
  let A : ℚ := d*u+2*x.1
  let B : ℚ := d*(k*u+v)+2*x.2
  let m : ℤ := 2*A.den*B.den
  have h : 0 < m := by have := A.den_pos; have := B.den_pos; unfold m; positivity
  have a : (m:ℚ)*A = 2*((A.num*(B.den:ℤ):ℤ):ℚ) := by
    unfold m
    push_cast
    linear_combination 2*(B.den:ℚ)*Rat.mul_den_eq_num A
  have b : (m:ℚ)*B = 2*((B.num*(A.den:ℤ):ℤ):ℚ) := by
    unfold m
    push_cast
    linear_combination 2*(A.den:ℚ)*Rat.mul_den_eq_num B
  have e := bridge (P := P) (k := k) (d := d) (x := x) (v := v) (u := u) h a b
  exact ⟨_,_,_,_,h,congrArg Prod.fst e,congrArg Prod.snd e⟩
lemma fromInt (h : T ∈ circles P) (hx : x ∈ T.1) (k : ℚ) (hd : sg d) :
    ∃ v u, T = form P k d x v u := by
  obtain ⟨_,_,a,b,m,z,hm,e,f⟩ := mem_filter.mp h
  rw [e] at hx
  have ez := (mem_filter.mp hx).2
  subst z
  let u := ((2*(a:ℚ))/m-2*x.1)/d
  let v := ((2*(b:ℚ))/m-2*x.2)/d-k*u
  have hn := dn hd
  have mn : (m:ℚ) ≠ 0 := by positivity
  refine ⟨v,u,?_⟩
  rw [bridge (a := a) (b := b) hm]
  · exact Prod.ext e f
  · unfold u; field_simp; ring
  · unfold v; field_simp; ring
def mid (B : SetP) (k : ℚ) (x : Pt) :=
  x ∈ B ∧ (side B k (-1) x).Nonempty ∧ (side B k 1 x).Nonempty
lemma flip (hd : sg d) (B : SetP) (k : ℚ) (x : Pt) :
    mid B k x ↔ x ∈ B ∧ (side B k (-d) x).Nonempty ∧ (side B k d x).Nonempty := by
  rcases hd with rfl|rfl
  · rfl
  · simp [mid,and_comm]
lemma factG (h : dx k x p ≠ 0) (hd : sg d) :
    G k d x v u p = d*dx k x p*(d*ct k x p-v*sl k x p-u) := by
  unfold G ct sl
  rcases hd with rfl|rfl <;> field_simp <;> ring
lemma ends (hd : sg d) (h : mid (S ∩ (form P k d x v u).1) k x) :
    (∃ i ∈ side S k (-d) x, d*ct k x i-v*sl k x i = u) ∧
    (∃ i ∈ side S k d x, d*ct k x i-v*sl k x i = u) := by
  obtain ⟨_,⟨i,hi⟩,j,hj⟩ := (flip hd _ _ _).mp h
  have aux {p : Pt} {t : ℚ} (ht : p ∈ side (S ∩ (form P k d x v u).1) k t x) :
      p ∈ side S k t x ∧ d*ct k x p-v*sl k x p = u := by
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨c,e⟩ := mem_inter.mp a
    have g : G k d x v u p = 0 := (mem_filter.mp e).2
    rw [factG (dxn ht) hd] at g
    exact ⟨mem_filter.mpr ⟨c,b⟩,sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left
      (mul_ne_zero (dn hd) (dxn ht)))⟩
  exact ⟨⟨i,aux hi⟩,⟨j,aux hj⟩⟩
def valid (S : SetP) (T : Pair) := S ⊆ T.1 ∪ T.2
def hit (P S : SetP) (k d : ℚ) (x : Pt) (T : Pair) :=
  ∃ v u, F S k d x v u ∧ T = form P k d x v u
lemma fits (hd : sg d) (h : mid (S ∩ (form P k d x v u).1) k x)
    (a : valid S (form P k d x v u)) (hv : 0 < v) : F S k d x v u := by
  have g (p) (hp : p ∈ S) : 0 ≤ G k d x v u p := by
    rcases mem_union.mp (a hp) with b|b
    · exact (show G k d x v u p = 0 from (mem_filter.mp b).2).ge
    exact (show 0 < G k d x v u p from (mem_filter.mp b).2).le
  refine ⟨hv,?_,?_,ends hd h⟩
  · intro p hp
    have e := g p (mem_filter.mp hp).1
    rw [factG (dxn hp) hd] at e
    have t : d*dx k x p < 0 := by simpa using (mem_filter.mp hp).2
    exact le_of_not_gt fun b => e.not_gt (mul_neg_of_neg_of_pos t (sub_pos.mpr b))
  · intro p hp
    have e := g p (mem_filter.mp hp).1
    rw [factG (dxn hp) hd] at e
    exact le_of_not_gt fun b => e.not_gt (mul_neg_of_pos_of_neg (mem_filter.mp hp).2 (sub_neg.mpr b))
lemma splitHit (hc : T ∈ circles P) (h : mid (S ∩ T.1) k x) (a : valid S T) :
    hit P S k 1 x T ∨ hit P S k (-1) x T := by
  obtain ⟨v,u,rfl⟩ := fromInt hc (mem_inter.mp h.1).2 k (show sg 1 from Or.inl rfl)
  rcases lt_trichotomy 0 v with e|e|e
  · exact .inl ⟨v,u,fits (.inl rfl) h a e,rfl⟩
  · obtain ⟨⟨i,hi,ei⟩,j,hj,ej⟩ := ends (.inl rfl) h
    subst v
    linarith [cn hi,cp hj]
  · have eq : form P k 1 x v u = form P k (-1) x (-v) (-u) := by
      have ff : G k 1 x v u = G k (-1) x (-v) (-u) := by
        funext p; unfold G; ring
      unfold form; rw [ff]
    rw [eq] at h a ⊢
    exact .inr ⟨-v,-u,fits (.inr rfl) h a (neg_pos.mpr e),rfl⟩
lemma realize (hs : sep S k) (sub : S ⊆ P) (hx : x ∈ S) (hd : sg d) (h : F S k d x v u) :
    form P k d x v u ∈ circles P ∧ valid S (form P k d x v u) ∧
      mid (S ∩ (form P k d x v u).1) k x := by
  let B := (form P k d x v u).1
  have xb : x ∈ B := mem_filter.mpr ⟨sub hx,by simp [G,N,dx,dy]⟩
  obtain ⟨i,hi,ei⟩ := h.2.2.2.1
  obtain ⟨j,hj,ej⟩ := h.2.2.2.2
  have touch {p : Pt} {t : ℚ} (hp : p ∈ side S k t x) (e : d*ct k x p-v*sl k x p = u) :
      p ∈ B := mem_filter.mpr ⟨sub (mem_filter.mp hp).1,by rw [factG (dxn hp) hd,e]; ring⟩
  have ib := touch hi ei
  have jb := touch hj ej
  have ij : i ≠ j := by
    rintro rfl
    exact (cn hi).not_ge (cp hj).le
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_powerset.mpr (filter_subset _ _)⟩,?_,toInt P k d x v u⟩,?_,(flip hd _ _ _).mpr ?_⟩
  · have b : ({i,j,x} : SetP) ⊆ B := by simp [insert_subset_iff,ib,jb,xb]
    have t := card_le_card b
    simpa [ij,sn hi,sn hj] using t
  · intro p hp
    have g : 0 ≤ G k d x v u p := by
      by_cases pe : p = x
      · subst p; simp [G,N,dx,dy]
      have hn : dx k x p ≠ 0 := sub_ne_zero.mpr fun e => pe (hs hp hx e)
      rw [factG hn hd]
      rcases le_or_gt 0 (d*dx k x p) with b|b
      · exact mul_nonneg b (sub_nonneg.mpr (h.2.2.1 p (mem_filter.mpr
          ⟨hp,lt_of_le_of_ne b (mul_ne_zero (dn hd) hn).symm⟩)))
      exact mul_nonneg_of_nonpos_of_nonpos b.le (sub_nonpos.mpr (h.2.1 p
        (mem_filter.mpr ⟨hp,by simpa using b⟩)))
    exact mem_union.mpr (g.eq_or_lt.imp (fun e => mem_filter.mpr ⟨sub hp,e.symm⟩)
      (fun e => mem_filter.mpr ⟨sub hp,e⟩))
  · exact ⟨mem_inter.mpr ⟨hx,xb⟩,⟨i,mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hi).1,ib⟩,
      (mem_filter.mp hi).2⟩⟩,j,mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hj).1,jb⟩,(mem_filter.mp hj).2⟩⟩
lemma exclusive (h : mid (S ∩ T.1) k x) (a : hit P S k 1 x T) (b : hit P S k (-1) x T) : False := by
  obtain ⟨v,u,f,e⟩ := a
  obtain ⟨w,t,g,z⟩ := b
  have both {p : Pt} {d : ℚ} (hp : p ∈ side (S ∩ T.1) k d x) :
      ct k x p-v*sl k x p = u ∧ -ct k x p-w*sl k x p = t := by
    have hh := (mem_inter.mp (mem_filter.mp hp).1).2
    have a : G k 1 x v u p = 0 := (mem_filter.mp (show p ∈ (form P k 1 x v u).1 by rw [← e]; exact hh)).2
    have b : G k (-1) x w t p = 0 := (mem_filter.mp (show p ∈ (form P k (-1) x w t).1 by rw [← z]; exact hh)).2
    rw [factG (dxn hp) (.inl rfl)] at a
    rw [factG (dxn hp) (.inr rfl)] at b
    simpa [dxn hp,sub_eq_zero] using And.intro a b
  obtain ⟨_,⟨i,hi⟩,j,hj⟩ := h
  obtain ⟨a1,a2⟩ := both hi
  obtain ⟨b1,b2⟩ := both hj
  have c : ct k x i < 0 := by simpa using cp hi
  have l : 0 < ct k x j := by simpa using cp hj
  have r : sl k x i < sl k x j := sub_pos.mp (pos_of_mul_pos_right
    (show 0 < v*(sl k x j-sl k x i) by linarith) f.1.le)
  linarith [mul_lt_mul_of_pos_left r g.1]
end
end GB
namespace GB
open Finset
open scoped Classical
noncomputable section
variable {P S : SetP} {k d : ℚ} {x y : Pt} {T : Pair}
def ind (p : Prop) : ℕ := if p then 1 else 0
@[simp] lemma yes {p : Prop} (h : p) : ind p = 1 := by simp [ind,h]
@[simp] lemma no {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind,h]
lemma indCard {A : Type} (B : Finset A) (p : A → Prop) [inst : DecidablePred p] :
    ∑ a ∈ B, ind (p a) = (B.filter p).card := by
  trans ∑ a ∈ B, if p a then (1:ℕ) else 0
  · apply sum_congr rfl
    intro a _
    by_cases h : p a <;> simp [ind,h]
  rw [← sum_filter]
  simp
lemma single {A : Type} (B : Finset A) (p : A → Prop) {a : A} (ha : a ∈ B)
    (h : p a) (f : ∀ b ∈ B, p b → b = a) : ∑ b ∈ B, ind (p b) = 1 := by
  rw [sum_eq_single_of_mem a ha,yes h]
  exact fun b hb e => no (fun g => e (f b hb g))
lemma localCount (hs : sep S k) (sub : S ⊆ P) (hx : x ∈ S) (hd : sg d) :
    (∑ T ∈ circles P, ind (hit P S k d x T)) + (∑ y ∈ S, ind (edge S k d x y)) =
      ind (side S k d x).Nonempty := by
  by_cases h : (side S k d x).Nonempty
  · rw [yes h]
    rcases sweep (s := sl k x) (c := fun i => d*ct k x i)
      (L := side S k (-d) x) (fun _ => cn) (fun _ => cp) h with ⟨v,u,a⟩|⟨y,b⟩
    · have h1 : hit P S k d x (form P k d x v u) := ⟨v,u,a,rfl⟩
      rw [single _ _ (realize hs sub hx hd a).1 h1, sum_eq_zero, Nat.add_zero]
      · intro y _
        exact no fun e => excl a ((heq hs hx hd).mpr e)
      · rintro T _ ⟨w,t,b,rfl⟩
        obtain ⟨rfl,rfl⟩ := onlyF a b
        rfl
    · change H S k d x y at b
      rw [single S _ (mem_filter.mp b.1).1 ((heq hs hx hd).mp b),sum_eq_zero,zero_add]
      · rintro T _
        exact no fun ⟨_,_,a,_⟩ => excl a b
      · exact fun p _ g => onlyH hs hd ((heq hs hx hd).mpr g) b
  · rw [no h,sum_eq_zero,sum_eq_zero,zero_add]
    · exact fun y _ => no fun e => h ⟨y,e.1⟩
    · exact fun T _ => no fun ⟨_,_,a,_⟩ => h (let ⟨j,hj,_⟩ := a.2.2.2.2; ⟨j,hj⟩)
lemma sides (hs : sep S k) (hd : sg d) :
    ∑ x ∈ S, ind (side S k d x).Nonempty = S.card - 1 := by
  rcases S.eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨a,ha,m⟩ := exists_max_image S (fun x => d*X k x) h
  rw [indCard,← card_erase_of_mem ha]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨hx,y,hy⟩
    obtain ⟨hy,b⟩ := mem_filter.mp hy
    refine ⟨fun e => ?_,hx⟩
    subst x
    unfold dx at b
    linarith [m y (mem_filter.mp hy).1]
  · rintro ⟨e,hx⟩
    refine ⟨hx,a,mem_filter.mpr ⟨ha,?_⟩⟩
    unfold dx
    rw [mul_sub,sub_pos]
    exact lt_of_le_of_ne (m x hx) fun eq => e (hs hx ha (mul_left_cancel₀ (dn hd) eq))
lemma midCount (hs : sep S k) :
    ∑ x ∈ S, ind (mid S k x) = S.card - 2 := by
  by_cases small : S.card ≤ 1
  · rw [sum_eq_zero,show S.card - 2 = 0 by omega]
    intro x hx
    exact no fun h => by
      obtain ⟨p,hp⟩ := h.2.2
      exact sn hp (card_le_one.mp small p (mem_filter.mp hp).1 x hx)
  have eq : (∑ x ∈ S, ind (mid S k x)) + ∑ _x ∈ S, (1:ℕ) =
      (∑ x ∈ S, ind (side S k (-1) x).Nonempty) + ∑ x ∈ S, ind (side S k 1 x).Nonempty := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    obtain ⟨p,hp,px⟩ := exists_mem_ne (show 1 < S.card by omega) x
    have e : dx k x p ≠ 0 := sub_ne_zero.mpr fun f => px (hs hp hx f)
    have a : (side S k (-1) x).Nonempty ∨ (side S k 1 x).Nonempty := by
      rcases lt_or_gt_of_ne e with f|f
      · exact .inl ⟨p,mem_filter.mpr ⟨hp,by simpa using f⟩⟩
      · exact .inr ⟨p,mem_filter.mpr ⟨hp,by simpa using f⟩⟩
    unfold mid ind
    split_ifs <;> first | rfl | tauto
  rw [sides hs (.inr rfl),sides hs (.inl rfl),sum_const,smul_eq_mul,mul_one] at eq
  omega
def score (S : SetP) (T : Pair) := if valid S T then (S ∩ T.1).card - 2 else 0
lemma cCount (hs : sep S k) (sub : S ⊆ P) (hc : T ∈ circles P) :
    ∑ x ∈ S, (ind (hit P S k 1 x T) + ind (hit P S k (-1) x T)) = score S T := by
  have eq : ∀ x ∈ S, ind (hit P S k 1 x T) + ind (hit P S k (-1) x T) =
      ind (valid S T ∧ mid (S ∩ T.1) k x) := by
    intro x hx
    have aux {d : ℚ} (hd : sg d) (h : hit P S k d x T) : valid S T ∧ mid (S ∩ T.1) k x := by
      obtain ⟨v,u,f,rfl⟩ := h
      exact (realize hs sub hx hd f).2
    by_cases h : valid S T ∧ mid (S ∩ T.1) k x
    · rw [yes h]
      rcases splitHit hc h.2 h.1 with a|a
      · rw [yes a,no (exclusive h.2 a)]
      · rw [yes a,no (fun b => exclusive h.2 b a)]
    · rw [no h,no (mt (aux (.inl rfl)) h),no (mt (aux (.inr rfl)) h)]
  rw [sum_congr rfl eq]
  unfold score
  split_ifs with h
  · simp only [h,true_and]
    rw [← midCount (hs.mono (show ((S ∩ T.1 : SetP) : Set Pt) ⊆ S from fun _ e => (mem_inter.mp e).1))]
    exact (sum_subset inter_subset_left (fun x _ a => no fun b => a b.1)).symm
  · simp [h,ind]
def pairs (P : SetP) := (P ×ˢ P).filter fun e => e.1 ≠ e.2
def good (S : SetP) (e : Pt × Pt) := e.1 ∈ S ∧ e.2 ∈ S ∧
  ∀ p ∈ S, p ≠ e.1 → p ≠ e.2 → ok e.1 e.2 p
lemma eCount (hs : sep S k) (sub : S ⊆ P) :
    (∑ e ∈ pairs P, ind (good S e)) =
      ∑ x ∈ S, ∑ y ∈ S, (ind (edge S k 1 x y) + ind (edge S k (-1) x y)) := by
  have h : pairs S ⊆ pairs P := filter_subset_filter _ (product_subset_product sub sub)
  have z : ∑ e ∈ pairs S, ind (good S e) = ∑ e ∈ pairs P, ind (good S e) := by
    apply sum_subset h
    intro e he hn
    exact no fun g => hn (mem_filter.mpr ⟨mem_product.mpr ⟨g.1,g.2.1⟩,(mem_filter.mp he).2⟩)
  rw [← z,pairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  by_cases e : x = y
  · subst y
    simp [edge,ind,side,dx]
  have hn : dx k x y ≠ 0 := sub_ne_zero.mpr fun f => e (hs hx hy f.symm)
  rcases lt_or_gt_of_ne hn with t|t
  · simp [edge,good,ind,side,hx,hy,e,t,t.not_gt]
  · simp [edge,good,ind,side,hx,hy,e,t,t.not_gt]
lemma balance (sub : S ⊆ P) :
    (∑ T ∈ circles P, score S T) + (∑ e ∈ pairs P, ind (good S e)) = 2*S.card-2 := by
  obtain ⟨k,hs⟩ := separate S
  rw [eCount hs sub]
  rw [sum_congr rfl (fun T h => (cCount hs sub h).symm),sum_comm,← sum_add_distrib]
  have aux (x) (hx : x ∈ S) := congrArg₂ (fun a b : ℕ => a + b) (localCount hs sub hx (.inl rfl))
    (localCount hs sub hx (.inr rfl))
  trans ∑ x ∈ S, (ind (side S k 1 x).Nonempty + ind (side S k (-1) x).Nonempty)
  · apply sum_congr rfl
    intro x hx
    rw [sum_add_distrib,sum_add_distrib,← aux x hx]
    exact add_add_add_comm _ _ _ _
  rw [sum_add_distrib,sides hs (.inl rfl),sides hs (.inr rfl)]
  omega
end
end GB
namespace GB
open Finset
open scoped Classical
noncomputable section
variable {P S : SetP} {T : Pair} {r b : ℕ}
lemma parts (h : Disjoint T.1 T.2) (a : valid S T) :
    S ∩ T.1 ∪ S ∩ T.2 = S ∧ Disjoint (S ∩ T.1) (S ∩ T.2) :=
  ⟨by rw [← inter_union_distrib_left,inter_eq_left.mpr a],
    h.mono inter_subset_right inter_subset_right⟩
lemma chooseCount (h : Disjoint T.1 T.2) (a : T.1 ⊆ P) (c : T.2 ⊆ P) (hr : b ≤ r) :
    ∑ S ∈ powersetCard r P, ind (valid S T ∧ (S ∩ T.1).card = b) =
      T.1.card.choose b * T.2.card.choose (r-b) := by
  rw [indCard,← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij (fun S _ => (S ∩ T.1,S ∩ T.2))
  · intro S hs
    obtain ⟨hs,hv,hb⟩ := mem_filter.mp hs
    obtain ⟨e,f⟩ := parts h hv
    have g := card_union_of_disjoint f
    rw [e,(mem_powersetCard.mp hs).2,hb] at g
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hb⟩,
      mem_powersetCard.mpr ⟨inter_subset_right,by dsimp; omega⟩⟩
  · intro S hs U hu e
    have s := (parts h (mem_filter.mp hs).2.1).1
    have u := (parts h (mem_filter.mp hu).2.1).1
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    rw [e1,e2,u] at s
    exact s.symm
  · rintro ⟨A,B⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨aa,ca⟩ := mem_powersetCard.mp ha
    obtain ⟨bb,cb⟩ := mem_powersetCard.mp hb
    have f : (A ∪ B) ∩ T.1 = A := by
      rw [union_inter_distrib_right,inter_eq_left.mpr aa,disjoint_iff_inter_eq_empty.mp
        (h.symm.mono_left bb),union_empty]
    have g : (A ∪ B) ∩ T.2 = B := by
      rw [union_inter_distrib_right,inter_eq_left.mpr bb,disjoint_iff_inter_eq_empty.mp
        (h.mono_left aa),empty_union]
    refine ⟨A ∪ B,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (aa.trans a) (bb.trans c),?_⟩,
      union_subset_union aa bb,by rw [f,ca]⟩,by rw [f,g]⟩
    rw [card_union_of_disjoint (h.mono aa bb),ca,cb]; omega
lemma circleSum (h : T ∈ circles P) (r : ℕ) :
    ∑ S ∈ powersetCard r P, score S T =
      ∑ b ∈ Icc 3 r, (b-2)*T.1.card.choose b*T.2.card.choose (r-b) := by
  obtain ⟨ht,_,a,b,m,z,_,e,f⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  have hd : Disjoint T.1 T.2 := by
    rw [e,f,disjoint_left]
    intro p hp hq
    exact (mem_filter.mp hq).2.ne (mem_filter.mp hp).2.symm
  trans ∑ S ∈ powersetCard r P, ∑ n ∈ Icc 3 r,
    (n-2)*ind (valid S T ∧ (S ∩ T.1).card = n)
  · apply sum_congr rfl
    intro S hs
    have le : (S ∩ T.1).card ≤ r :=
      (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hs).2
    by_cases hv : valid S T
    · unfold score
      rw [ite_eq_left hv,sum_eq_single (S ∩ T.1).card]
      · simp [ind,hv]
      · intro n _ en
        simp [ind,Ne.symm en]
      · intro h
        rw [mem_Icc] at h
        rw [show (S ∩ T.1).card - 2 = 0 by omega,zero_mul]
    · simp [score,hv,ind]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← mul_sum,chooseCount hd (mem_powerset.mp ha) (mem_powerset.mp hb) (mem_Icc.mp hn).2,mul_assoc]
def W (P : SetP) (x y : Pt) := P.filter (ok x y)
lemma edgeSum {e : Pt × Pt} (he : e ∈ pairs P) (hr : 2 ≤ r) :
    ∑ S ∈ powersetCard r P, ind (good S e) = (W P e.1 e.2).card.choose (r-2) := by
  obtain ⟨⟨x1,x2⟩,⟨y1,y2⟩⟩ := e
  let x : Pt := (x1,x2)
  let y : Pt := (y1,y2)
  change (x,y) ∈ pairs P at he
  obtain ⟨h,hxy⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp h
  change x ≠ y at hxy
  let B : SetP := {x,y}
  have cb : B.card = 2 := by simp [B,hxy]
  have hd : Disjoint B (W P x y) := by
    simp [B,W,ok,disjoint_left,mul_comm]
  have sub : B ⊆ P := by simp [B,insert_subset_iff,hx,hy]
  have aux := chooseCount (T := (B,W P x y)) hd sub (filter_subset _ _) hr
  dsimp only at aux
  rw [cb,Nat.choose_self,one_mul] at aux
  refine Eq.trans ?_ aux
  apply sum_congr rfl
  intro S hs
  have sp := (mem_powersetCard.mp hs).1
  apply congrArg ind
  apply propext
  change good S (x,y) ↔ S ⊆ B ∪ W P x y ∧ (S ∩ B).card = 2
  have eq : (S ∩ B).card = 2 ↔ B ⊆ S := by
    constructor
    · intro h
      rw [← show S ∩ B = B from eq_of_subset_of_card_le inter_subset_right (by omega)]
      exact inter_subset_left
    · intro h; rw [inter_eq_right.mpr h,cb]
  rw [eq]
  simp only [good,B,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨a,b,g⟩
    refine ⟨fun p hp => ?_,a,b⟩
    by_cases px : p = x
    · simp [px]
    by_cases py : p = y
    · simp [py]
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨sp hp,g p hp px py⟩))
  · rintro ⟨a,b,c⟩
    refine ⟨b,c,fun p hp px py => ?_⟩
    exact (mem_filter.mp ((mem_union.mp (a hp)).resolve_left (by simp [px,py]))).2
lemma result (P : SetP) (r : ℕ) (hr : 2 ≤ r) :
    (∑ T ∈ circles P, ∑ b ∈ Icc 3 r,
        (b-2) * Nat.choose T.1.card b * Nat.choose T.2.card (r-b)) +
        (∑ e ∈ pairs P, Nat.choose (W P e.1 e.2).card (r-2)) =
        (2*r-2) * Nat.choose P.card r := by
  rw [sum_congr rfl (fun T h => (circleSum h r).symm),
      sum_congr (s₁ := pairs P) rfl (fun e h => (edgeSum h hr).symm)]
  rw [sum_comm,sum_comm (s := pairs P),← sum_add_distrib]
  trans ∑ _S ∈ powersetCard r P, (2*r-2)
  · apply sum_congr rfl
    intro S hs
    rw [balance (mem_powersetCard.mp hs).1,(mem_powersetCard.mp hs).2]
  rw [sum_const,card_powersetCard,smul_eq_mul,mul_comm]
end
end GB

theorem Conjectures.Goldbach.Gh004SampleEmptyCircleBalance : (by
  classical
  exact
    ∀ (P : Finset (ℤ × ℤ)) (r : ℕ), 2 ≤ r → r ≤ P.card →
      let U := P.powerset
      let C := (U ×ˢ U).filter (fun T =>
        3 ≤ T.1.card ∧ ∃ a b d z : ℤ, 0 < d ∧
          let h := fun x : ℤ × ℤ => (d*x.1-a)^2 + (d*x.2-b)^2
          T.1 = P.filter (fun x => h x = z) ∧
          T.2 = P.filter (fun x => z < h x))
      let Q := (P ×ˢ P).filter (fun e => e.1 ≠ e.2)
      let W := fun (x y : ℤ × ℤ) => P.filter (fun p =>
        let t := (y.1-x.1)*(p.2-x.2) - (y.2-x.2)*(p.1-x.1)
        t < 0 ∨ (t = 0 ∧ 0 < (p.1-x.1)*(p.1-y.1) + (p.2-x.2)*(p.2-y.2)))
      (∑ T ∈ C, ∑ b ∈ Finset.Icc 3 r,
        (b-2) * Nat.choose T.1.card b * Nat.choose T.2.card (r-b)) +
        (∑ e ∈ Q, Nat.choose (W e.1 e.2).card (r-2)) =
        (2*r-2) * Nat.choose P.card r) := by
  intro P r hr _
  exact GB.result P r hr
