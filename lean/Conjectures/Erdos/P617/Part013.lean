import Mathlib
import Conjectures.Erdos.P617.Part012
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/

/-! The range from 70 through 159. -/

namespace Bounty

/- VIII. The estimates for r from 70 to 159 -/

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Multiply
open Strong
variable {n : ℕ}

def extend (G : Web V) (n : ℕ) : Web (V × Fin n) where
  link i j := G.link i.1 j.1
  diag _ := G.diag _
  sym := G.sym

def copies (X : Finset V) (n : ℕ) := X ×ˢ (univ : Finset (Fin n))
def divide (w : V → ℝ) (n : ℕ) (j : V × Fin n) := w j.1/n
def combine (f : V × Fin n → ℝ) (i : V) := ∑ j, f (i,j)
def same (l : V → ℝ) (n : ℕ) (i : V × Fin n) := l i.1

lemma member {j : V × Fin n} : j ∈ copies X n ↔ j.1 ∈ X := by simp [copies]

lemma fold_sum (X : Finset V) (f : V × Fin n → ℝ) :
    ∑ i ∈ copies X n, f i = ∑ i ∈ X, combine f i := sum_product .. 

lemma fold_load (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) (i : V × Fin n) :
    load (extend G n) (copies X n) v i = load G X (combine v) i.1 := by
  rw [load,fold_sum,load]
  exact sum_congr rfl fun j _ => by rw [combine,combine,sum_mul]; rfl

lemma fold_sq (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) :
    sq (extend G n) (copies X n) v = sq G X (combine v) := by
  rw [sq,rect_load,fold_sum,sq,rect_load]
  refine sum_congr rfl fun j _ => ?_
  simp only [combine,fold_load,sum_mul]

lemma fold_len (X : Finset V) (l : V → ℝ) (v : V × Fin n → ℝ) :
    ∑ i ∈ copies X n,same l n i * v i = ∑ i ∈ X,l i * combine v i := by
  rw [fold_sum]
  exact sum_congr rfl fun j _ => by rw [combine,combine,mul_sum]; rfl

lemma lower {v : V × Fin n → ℝ} (nn : Nonneg (copies X n) v) : Nonneg X (combine v) :=
  fun _ hi => sum_nonneg fun _ _ => nn _ (member.mpr hi)

lemma cap (h : Cap G X a) (n : ℕ) : Cap (extend G n) (copies X n) a := by
  intro I s f
  have inj : Set.InjOn Prod.fst (↑I : Set (V × Fin n)) := by
    intro i hi j hj a
    exact by_contra fun ne => f _ hi _ hj ne (show G.link i.1 j.1 by rw [a]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply h
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (s hj)
  intro i hi j hj ne
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact f k hk m hm fun e => ne (congrArg Prod.fst e)

variable [NeZero n]

lemma fold_divide (w : V → ℝ) (n : ℕ) [NeZero n] : combine (divide w n) = w := by
  ext i
  simp only [combine,divide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

omit [NeZero n] in
lemma norm_le (nw : Positive X w) (v : V × Fin n → ℝ) :
    normCost X w (combine v) ≤ normCost (copies X n) (divide w n) v := by
  rw [normCost,normCost,fold_sum]
  refine sum_le_sum fun i hi => ?_
  have p := nw i hi
  have q := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => v (i,j))
  rw [card_univ,Fintype.card_fin] at q
  simp only [combine,divide,← sum_div]
  field_simp
  linarith only [q]


lemma system (h : WeightSys G X w l δ a) (ud : δ ≤ 1) (n : ℕ) [NeZero n] :
    WeightSys (extend G n) (copies X n) (divide w n) (same l n) δ a := by
  refine ⟨fun _ hi => div_pos (h.pos _ (member.mp hi)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    fun _ hi => h.len _ (member.mp hi),cap h.cap n,?_⟩
  intro u nn
  rw [fold_sq,fold_len]
  exact (h.pal _ (lower nn)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (norm_le h.pos u) (sub_nonneg.mpr ud)) _)

lemma box (h : Box G X w l δ) (n : ℕ) [NeZero n] :
    Box (extend G n) (copies X n) (divide w n) (same l n) δ := by
  intro u nn p
  rw [fold_sq,fold_len]
  apply h _ (lower nn)
  conv_rhs => rw [← fold_divide w n]
  exact fun _ hi => sum_le_sum fun _ _ => p _ (member.mpr hi)

omit [NeZero n] in
lemma gap (h : Sharp.Gap X l) (n : ℕ) : Sharp.Gap (copies X n) (same l n) :=
  fun _ hi => h _ (member.mp hi)

lemma total (X : Finset V) (w : V → ℝ) (n : ℕ) [NeZero n] :
    (∑ i ∈ copies X n, divide w n i) = ∑ i ∈ X, w i := by rw [fold_sum,fold_divide]

lemma energy_eq (G : Web V) (X : Finset V) (w : V → ℝ) (a n : ℕ) [NeZero n] :
    energy (extend G n) (copies X n) (divide w n) a = energy G X w a := by
  rw [energy,energy,total,fold_sq,fold_divide]

lemma length_eq (X : Finset V) (w l : V → ℝ) (n : ℕ) [NeZero n] :
    lengthCost (copies X n) (divide w n) (same l n) = lengthCost X w l := by
  rw [lengthCost,lengthCost,fold_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n,divide w n (i,j)*(l i-1)) = _
  rw [← sum_mul]
  exact congrArg (·*(l i-1)) (congrFun (fold_divide w n) i)

omit [NeZero n] in
lemma row_eq (G : Web V) (X : Finset V) (x : V × Fin n) :
    row (extend G n) (copies X n) x = copies (row G X x.1) n := by
  ext j
  simp only [row,mem_filter,member]
  rfl


def ramp (n : ℕ) (t : V → ℝ) (i : V × Fin n) :=
  min 1 (max 0 ((n:ℝ)*t i.1-i.2.val))

omit [NeZero n] in
lemma ramp_cont (V : Type) (n : ℕ) : Continuous (ramp (V:=V) n) := by
  unfold ramp
  fun_prop

omit [NeZero n] in
lemma ramp_low (n : ℕ) (t : V → ℝ) : 0 ≤ ramp n t := fun _ => le_min zero_le_one (le_max_left ..)

omit [NeZero n] in
lemma ramp_top (n : ℕ) (t : V → ℝ) : ramp n t ≤ fun _ => 1 := fun _ => min_le_left ..

omit [NeZero n] in
lemma on {i : V × Fin n} (h : 0 < ramp n t i) : 0 < (n:ℝ)*t i.1-i.2.val :=
  lt_of_not_ge fun g => by simp [ramp,max_eq_left g] at h

omit [NeZero n] in
lemma below {i : V × Fin n} (h : ramp n t i < 1) : (n:ℝ)*t i.1-i.2.val < 1 := by
  by_contra! g
  exact (not_lt.mpr (le_min le_rfl (le_max_of_le_right g))) h

omit [NeZero n] in
lemma thin_row (n : ℕ) (t : V → ℝ) (i : V) :
    ∑ j : Fin n,ramp n t (i,j)*(1-ramp n t (i,j)) ≤ 1 := by
  let p := fun j => 0 < ramp n t (i,j) ∧ ramp n t (i,j) < 1
  have eq (j) (e : ¬p j) : ramp n t (i,j)*(1-ramp n t (i,j)) = 0 := by
    rcases eq_or_lt_of_le (ramp_low n t (i,j)) with a|a
    · simp [← a]
    have u := le_of_not_gt fun h => e ⟨a,h⟩
    rw [le_antisymm (ramp_top n t (i,j)) u]
    norm_num
  by_cases u : ∃ j, p j
  · obtain ⟨j,hj⟩ := u
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (mul_le_of_le_one_right hj.1.le (sub_le_self _ hj.1.le)).trans hj.2.le
    intro k _ ne
    apply eq
    intro e
    have v := on hj.1
    have u := on e.1
    have x := below hj.2
    have y := below e.2
    simp only at u v x y
    rcases lt_or_gt_of_ne ne with b|b
    · have a : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt b
      linarith only [a,v,y]
    have a : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt b
    linarith only [a,u,x]
  rw [sum_eq_zero (fun j _ => eq j (fun g => u ⟨j,g⟩))]
  exact zero_le_one


open Game617 Soft

lemma low_variance (pw : Nonneg Y w) (n : ℕ) [NeZero n] (t : V → ℝ) :
    variance (copies Y n) (divide w n) (ramp n t) ≤ (∑ i ∈ Y,w i)/n := by
  unfold variance Projected.spread
  refine le_trans (sum_le_sum_of_subset_of_nonneg (part_sub ..) ?_) ?_
  · intro i hi _
    exact mul_nonneg (mul_nonneg (div_nonneg (pw _ (member.mp hi)) (Nat.cast_nonneg n))
      (ramp_low n t i)) (sub_nonneg.mpr (ramp_top n t i))
  rw [copies,sum_product,sum_div]
  refine sum_le_sum fun i hi => ?_
  simp only [divide,mul_assoc,← mul_sum]
  exact mul_le_of_le_one_right (div_nonneg (pw _ ‹_›) (Nat.cast_nonneg n)) (thin_row n t _)

variable [Fintype V]
abbrev Copies (V : Type) (n : ℕ) := V × Fin n
abbrev Dual (V : Type) (n : ℕ) := (Copies V n → ℝ) × Moment (Copies V n)

def direct (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t : V → ℝ) (i : V) :=
  univ.sup' univ_nonempty fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)

def choice (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t z : V → ℝ) :=
  ∑ i, direct S r θ p t i * z i

def Uniform (E : Finset (Copies V n × Copies V n)) (r : Copies V n → ℝ) :=
  ∀ (i : V) (j k : Fin n), r (i,j) = r (i,k) ∧
    (∀ a, ((i,j),a) ∈ E → ((i,k),a) ∈ E) ∧
    (∀ a, (a,(i,j)) ∈ E → (a,(i,k)) ∈ E)

lemma choose (S : Tester (Copies V n)) (E : Finset (Copies V n × Copies V n))
    (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t : V → ℝ)
    (un : Uniform E r) (ht : t ∈ Set.Icc 0 (fun _ => 1))
    (best : ∀ z ∈ Set.Icc 0 (fun _ => 1), choice S r θ p t z ≤ choice S r θ p t t) :
    S.Chooses E r θ p.1 (ramp n t) p.2 := by
  rintro ⟨i,j⟩
  have a := box_best univ (direct S r θ p t) t ht best (mem_univ i)
  constructor
  · intro b
    have q := on b
    change 0 < (n:ℝ)*t i-j.val at q
    have f : 0 < t i := pos_of_mul_pos_right (by linarith only [q,Nat.cast_nonneg (α:=ℝ) j.val]
      : 0 < (n:ℝ)*t i) (Nat.cast_nonneg _)
    have k := nonneg_of_mul_nonneg_left a.2 f
    unfold direct at k
    obtain ⟨u,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j))
    rw [eq] at k
    exact ⟨(i,u),(un i j u).1,(un i j u).2.1,(un i j u).2.2,sub_nonneg.mp k⟩
  intro b
  have q := below b
  change (n:ℝ)*t i-j.val < 1 at q
  have u : t i < 1 := by
    by_contra! e
    have m : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith only [m,q,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have f : direct S r θ p t i ≤ 0 := by
    by_contra! y
    linarith only [a.1,mul_pos y (sub_pos.mpr u)]
  have m := (le_sup' (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)) (mem_univ j)).trans f
  exact sub_nonpos.mp m


variable (S : Tester (Copies V n)) {R : (Copies V n → ℝ) → Copies V n → ℝ}
open Game617.Tester

lemma choice_cont (hr : Continuous R) (θ : ℝ) :
    Continuous (fun p : Dual V n × (V → ℝ) × (V → ℝ) =>
      choice S (R (ramp n p.2.1)) θ p.1 p.2.1 p.2.2) := by
  let D := Dual V n × (V → ℝ) × (V → ℝ)
  let f : D → Copies V n → ℝ := fun p => ramp n p.2.1
  have ct : Continuous f := (ramp_cont _ _).comp (continuous_fst.comp continuous_snd)
  have h (i : V) (j : Fin n) :
      Continuous (fun p : D => S.coeff (R (f p)) θ p.1 (f p) (i,j)) := by
    have e : Continuous (fun p : D => S.diag (f p) (i,j) p.1.2) :=
      (S.cdiag (i,j)).comp (ct.prodMk (continuous_snd.comp continuous_fst))
    have a : Continuous (fun p : D => R (f p) (i,j)) :=
      (continuous_apply (i,j)).comp (hr.comp ct)
    have b : Continuous (fun p : D => p.1.1 (i,j)) :=
      (continuous_apply (i,j)).comp (continuous_fst.comp continuous_fst)
    exact continuous_const.sub (((continuous_const.mul e).add a).add b)
  have k (i : V) :
      Continuous (fun p : D => direct S (R (f p)) θ p.1 p.2.1 i) :=
    Continuous.finset_sup'_apply (f:=fun (j : Fin n) (p : D) =>
      S.coeff (R (f p)) θ p.1 (f p) (i,j)) univ_nonempty (fun j _ => h i j)
  exact continuous_finsetSum _ fun i _ =>
    (k i).mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

lemma choice_combo (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t x y : V → ℝ)
    (a b : ℝ) :
    choice S r θ p t (a • x+b • y) = a*choice S r θ p t x+b*choice S r θ p t y := by
  unfold choice
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma pullPay {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (f : A → B → C → ℝ)
    (h : Continuous (fun p : A × B × C => f p.1 p.2.1 p.2.2))
    (g : D → C) (hg : Continuous g) :
    Continuous (fun p : A × B × D => f p.1 p.2.1 (g p.2.2)) :=
  h.comp (show Continuous (fun p : A × B × D => (p.1,p.2.1,g p.2.2)) from
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (hg.comp (continuous_snd.comp continuous_snd))))

theorem ramp_saddle (E : Finset (Copies V n × Copies V n)) {w : Copies V n → ℝ}
    (pw : ∀ i, 0 < w i) (hr : Continuous R)
    (θ : ℝ) :
    ∃ u ∈ Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w),
      ∃ p ∈ fees w (ceiling w) ×ˢ domain w (ceiling w),
      ∃ t ∈ Set.Icc 0 (fun _ : V => (1:ℝ)),
        (∀ v ∈ Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w),
          S.payoff E w (R (ramp n t)) v p (ramp n t) ≤ S.payoff E w (R (ramp n t)) u p (ramp n t)) ∧
        (∀ q ∈ fees w (ceiling w) ×ˢ domain w (ceiling w),
          S.payoff E w (R (ramp n t)) u p (ramp n t) ≤ S.payoff E w (R (ramp n t)) u q (ramp n t)) ∧
        (∀ z ∈ Set.Icc 0 (fun _ : V => (1:ℝ)),
          choice S (R (ramp n t)) θ p t z ≤ choice S (R (ramp n t)) θ p t t) := by
  have pc := (ceiling_pos pw).le
  exact saddle_point
    (Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w))
    (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : V => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (fun u p t => S.payoff E w (R (ramp n t)) u p (ramp n t))
    (fun p t => choice S (R (ramp n t)) θ p t)
    (pullPay (fun u p t => S.payoff E w (R t) u p t) (S.payoff_adaptive E w hr) (ramp n) (ramp_cont V n)) (choice_cont S hr θ)
    (fun u v p t => S.payoff_left E w (R (ramp n t)) u v p (ramp n t))
    (fun u p q t => S.payoff_right E w (R (ramp n t)) u p q (ramp n t))
    (fun p t x y a b _ => choice_combo S (R (ramp n t)) θ p t x y a b)

theorem equilibrium (E : Finset (Copies V n × Copies V n)) {w : Copies V n → ℝ}
    (pw : ∀ i, 0 < w i) (hr : Continuous R) (nr : ∀ t i, 0 ≤ R t i)
    (un : ∀ t, Uniform E (R t)) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w (R (ramp n t)) θ u c (ramp n t) Q := by
  obtain ⟨u,h,p,hp,t,l,u1,d1,t1⟩ := ramp_saddle S E pw hr θ
  exact ⟨u,p.1,t,p.2,pw,nr _,h,hp.1,hp.2,⟨ramp_low n t,ramp_top n t⟩,u1,
    fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,choose S E (R (ramp n t)) θ p t (un (ramp n t)) l t1⟩


open Desk Savings Track

omit [NeZero n] [Fintype V] in
lemma uniform {L : Copies V n → ℝ} (f : ∀ i j k, L (i,j) = L (i,k)) :
    Uniform (market (extend G n) (copies Y n)) (stocked (copies Y n) L) := by
  intro i j k
  refine ⟨?_,?_,?_⟩
  · simp only [stocked,member,f i j k]
  · intro a h
    rw [Desk.mem] at h ⊢
    exact ⟨member.mpr ((member (j:=(i,j))).mp h.1),h.2⟩
  intro a h
  rw [Desk.mem] at h ⊢
  exact ⟨h.1,member.mpr ((member (j:=(i,j))).mp h.2.1),h.2.2⟩

omit [NeZero n] [Fintype V] in
lemma uniform_price (w l : V → ℝ) (z γ ν β : ℝ) (t : Copies V n → ℝ) (i : V) (j k : Fin n) :
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,j) =
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,k) := by
  unfold Track.price same Arcs.surplus deep Track.front
  rw [fold_load,fold_load]
  rfl

theorem acquire (G : Web V) (pw : Positive Y w) (n : ℕ) [NeZero n]
    (L : (Copies V n → ℝ) → Copies V n → ℝ) (ct : Continuous L)
    (nl : ∀ t, Nonneg (copies Y n) (L t))
    (cl : ∀ t i j k, L t (i,j) = L t (i,k))
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : Copies V n → ℝ) (a : ℝ) (D : Arcs (Copies V n) (Copies V n × Copies V n)),
      Chart (extend G n) (copies Y n) (divide w n) (L t) t g δ θ a D ∧
      SpreadBound D (copies Y n) (part (copies Y n) t) (divide w n) δ ∧
      variance (copies Y n) (divide w n) t ≤ (∑ i ∈ Y,w i)/n := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let U := copies Y n
  let W := divide w n
  let R := extend G n
  have pos : Positive U W := fun i hi => div_pos (pw _ (member.mp hi)) pn
  have a (i : Copies V n) : 0 < stocked U W i := by unfold stocked; split; exact pos _ ‹_›; norm_num
  have b (t : Copies V n → ℝ) (i : Copies V n) : 0 ≤ stocked U (L t) i := by
    unfold stocked; split; exact nl t _ ‹_›; norm_num
  have c : Continuous fun t => stocked U (L t) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ U
    · simp only [stocked,hi,ite_true]
      fun_prop
    simp only [stocked,hi,ite_false]
    fun_prop
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := Multiply.equilibrium (Projected.testing s (stocked U W)) (market R U)
    a c b (fun t => uniform (cl t)) θ
  let e := ramp n t
  have y : Play R U (part U e) (U.filter (fun i => e i=1)) W (L e) s θ u c e Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pos
  refine ⟨_,_,_,_,B,spread_of B.pat pos ud e (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_,low_variance pw.nn n t⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))

end Multiply

end
end Packet617

/- A certificate interface for checking interval subdivisions using the kernel. -/

end Bounty
