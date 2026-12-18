import Mathlib
import Conjectures.Erdos.P617.Part006
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a s : ℝ}
  {w t x y : I → ℝ} {Q : Moment I} {i j : I}
variable {E : Finset (I × I)} {u v : I × I → ℝ} {r c : I → ℝ} {θ : ℝ}
variable {C H L : Finset I} {f κ d : ℝ}
lemma gram_bound (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      d * ((testing hs w).diag t i Q + vol w C Q / κ) := by
  apply sub_nonneg.mp
  apply hq.check (fun Q => d * ((testing hs w).diag t i Q + vol w C Q / κ) -
      ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, w j * (testing hs w).pair t (i,j) (a • A + b • B) =
        a*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs w).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,vol_linear w C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact vector_bound hs pw ht h pk pd bound i x

lemma plain (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      ((∑ j ∈ H, w j)+κ) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  have n : 0 ≤ ∑ j ∈ H, w j := sum_nonneg fun j _ => (pw j).le
  refine gram_bound hs pw ht h pk (by positivity) ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  rw [square_adjust hs]
  linarith only [e,mul_nonneg pk.le (div_nonneg (sq_nonneg (dot w t v)) (positive hs w t).le)]

lemma sharp (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (cap : width σ w t ≤ b) (ku : κ ≤ b)
    (on : ∀ j ∈ H, t j = 1) (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, w j
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      (f+κ*(1-f/b)) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (pw j).le
  have pb := pk.trans_le ku
  have m := sub_nonneg.mpr ((div_le_one pb).mpr ku)
  have d : 0 < f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b) = κ + (1-κ/b)*f by ring]
    exact add_pos_of_pos_of_nonneg pk (mul_nonneg m n)
  refine gram_bound hs pw ht h pk d ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  have j : dot w t v = ∑ i ∈ H, w i*v i := by
    rw [dot_cut w t hv]
    exact sum_congr rfl fun j hj => by simp [on j hj]
  have y := div_le_div_of_nonneg_left (sq_nonneg (dot w t v)) (positive hs _ _) cap
  rw [square_adjust hs]
  rw [← j] at e ⊢
  change _ ≤ f * square w v at e
  have z := mul_le_mul_of_nonneg_left e m
  simp only [div_eq_mul_inv] at z y ⊢
  linarith only [z,mul_le_mul_of_nonneg_left y pk.le]


lemma off (hs : 0 < σ) (w : I → ℝ) (h : Gram Q) (i : I) (ti : t i = 0) :
    (testing hs w).diag t i Q ≤ Q i i := by
  apply sub_nonneg.mp
  apply h.check (fun R => R i i - (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t i]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  intro x
  simp only [diag_on,adjust,ti,mul_zero,zero_mul,sub_zero,pureM,pow_two,sub_self,le_refl]

lemma control (hs : 0 < σ) (_pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) :
    ∑ i ∈ C, w i * (testing hs w).diag t i Q ≤ vol w C Q := by
  apply sub_nonneg.mp
  apply h.check (fun R => vol w C R - ∑ i ∈ C, w i * (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [vol_linear w C]
    have e : ∑ j ∈ C, w j * (testing hs w).diag t j (a • A+b • B) =
        a*(∑ j ∈ C, w j * (testing hs w).diag t j A)+
        b*(∑ j ∈ C, w j * (testing hs w).diag t j B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_linear hs w t j]; ring
    rw [e]; ring
  intro x
  simp only [diag_on,vol,pureM,← pow_two,sub_nonneg]
  have a : square w (adjust σ w t x) ≤ square w x := by
    rw [square_adjust hs]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (positive hs _ _).le)
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rwa [e,add_le_add_iff_left] at a

omit [Fintype I] in
lemma vol_nn (C : Finset I) (pw : ∀ i, 0 < w i) (h : Gram Q) : 0 ≤ vol w C Q :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (h.diag i)

lemma split (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) (s : Disjoint L C) :
    (∑ i ∈ L, w i * (testing hs w).diag t i Q) + vol w C Q ≤ volume w Q := by
  have a : vol w (L∪C) Q ≤ volume w Q := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => mul_nonneg (pw i).le (h.diag i))
  apply le_trans _ a
  unfold vol
  rw [sum_union s]
  exact add_le_add_left (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (off hs w h i (ht _ (disjoint_left.mp s hi))) (pw i).le)) _


lemma unaltered (σ : ℝ) (w : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    adjust σ w t x = x := by
  have e : dot w t x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases dis i with a|a <;> simp [a]
  funext i; simp [adjust,e]

lemma outside_test {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (x : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    ∑ e ∈ E, u e*(x e.1+x e.2)^2 ≤ square w x := by
  have q := h.test x
  simp only [pair_on,unaltered σ w dis,volume_pure] at q
  exact q

def norm (hs : 0 < σ) (w t c : I → ℝ) (Q : Moment I) :=
  fun i => (testing hs w).diag t i Q + c i

def budget (w c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q + ∑ j ∈ C, w j * c j

variable {hs : 0 < σ}

lemma norm_nn (h : (testing hs w).Equil E w r θ u c t Q) (i : I) :
    0 ≤ norm hs w t c Q i :=
  (add_nonneg) (diag_pos hs w t h.gr.1 i) (h.fe.1 i)

lemma low (h : (testing hs w).Equil E w r θ u c t Q) (hi : t i < 1) :
    θ ≤ 2*norm hs w t c Q i + r i := by
  unfold norm
  linarith only [(h.threshold i).2 hi,h.fe.1 i]

lemma clear (h : (testing hs w).Equil E w r θ u c t Q) (lt : θ < 1/2)
    (hi : 0 < t i) (hj : 0 < t j) : (i,j) ∉ E := by
  intro e
  obtain ⟨x,_,m,_,a⟩ := (h.threshold i).1 hi
  obtain ⟨y,_,_,n,f⟩ := (h.threshold j).1 hj
  have b := h.bounds _ (n _ (m _ e))
  unfold Tester.price at b
  dsimp only at b
  have d := pair_le hs w t h.gr.1 (x,y)
  dsimp only at d
  linarith only [a,f,b,d,lt]

lemma used (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t) :
    ∑ i ∈ C, w i*norm hs w t c Q i ≤ budget w c C Q := by
  simp only [norm,budget,mul_add,sum_add_distrib]
  exact add_le_add_left (control hs h.pw ht h.gr.1) _

lemma expense (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (s : Disjoint L C) :
    (∑ i ∈ L, w i*norm hs w t c Q i)+budget w c C Q ≤
      ∑ e ∈ E, Tester.price r e * u e := by
  have a : (∑ i ∈ L∪C, w i*c i) ≤ spend w c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ ..)
      (fun i _ _ => mul_nonneg (h.pw i).le (h.fe.1 i))
  rw [sum_union s] at a
  simp only [norm,budget,mul_add,sum_add_distrib]
  linarith only [a,split hs h.pw ht h.gr.1 s,h.value_bound]

lemma size (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (sc : ∑ i ∈ C, w i ≤ b) (sb : σ ≤ b) : width σ w t ≤ b := by
  refine max_le sb ?_
  rw [square_cut w ht]
  refine le_trans (sum_le_sum ?_) sc
  intro i _
  exact mul_le_of_le_one_right (h.pw i).le (pow_le_one₀ (h.cube.1 i) (h.cube.2 i))


lemma adjust_fee (h : (testing hs w).Equil E w r θ u c t Q)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (kd : κ ≤ d) (fd : (∑ j ∈ H, w j) ≤ d)
    (bound : (∑ j ∈ H, w j*(testing hs w).pair t (i,j) Q) ≤
      d*((testing hs w).diag t i Q+vol w C Q/κ)) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      d*(norm hs w t c Q i+budget w c C Q/κ) := by
  have q (j : I) (hj : j ∈ H) :
      w j * Tester.price r (i,j) ≤ w j*(testing hs w).pair t (i,j) Q+w j*c i+w j*c j := by
    have u := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (h.pw j).le
    dsimp only at u
    linarith only [u]
  have p := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at p
  have a : (∑ j ∈ H, w j*c j) ≤ (∑ j ∈ C, w j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j _ _ => mul_nonneg (h.pw _).le (h.fe.1 _)
  have b : (∑ j ∈ C, w j*c j) ≤ d*((∑ j ∈ C, w j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j _ => mul_nonneg (h.pw _).le (h.fe.1 _))
  unfold norm budget
  rw [add_div]
  linarith only [p,bound,a,b,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]

lemma rough_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      ((∑ j ∈ H, w j)+κ)*(norm hs w t c Q i+budget w c C Q/κ) :=
  adjust_fee h miss sub pk (le_add_of_nonneg_left (sum_nonneg fun j _ => (h.pw j).le))
    (le_add_of_nonneg_right pk.le) (plain hs h.pw ht sub pk i h.gr.1)

lemma sharp_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (ku : κ ≤ b) (sc : (∑ i ∈ C, w i) ≤ b) (sb : σ ≤ b)
    (on : ∀ j ∈ H, t j = 1) :
    let f := ∑ j ∈ H, w j
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+budget w c C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (h.pw j).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h.pw i).le)).trans sc
  have b' := pk.trans_le ku
  have u : κ ≤ f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr ku)))
  have z := le_add_of_nonneg_right (a:=f) (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  exact adjust_fee h miss sub pk u z (sharp hs h.pw ht sub pk (size h ht sc sb) ku on i h.gr.1)

end Projected

end
end Game617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

open Game617

/-- Certificate from the maximization problem on the missing pairs of Y. -/
structure Book (G : Web V) (Y C J : Finset V) (w l g : V → ℝ)
    (δ θ a : ℝ) (D : Arcs V W) : Prop where
  valid : D.Valid G Y w δ
  sub : C ⊆ Y
  sub' : J ⊆ C
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  test : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
  positive : Nonneg Y g
  large : ∀ i ∈ Y\J, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ C, w i*g i) ≤ a
  value : (∑ i ∈ Y\C, w i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  rough : ∀ i ∈ Y, ∀ H ⊆ C, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ : ℝ, 0 < κ →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ ((∑ j ∈ H, w j)+κ)*(g i + a/κ)
  sharp : ∀ i ∈ Y, ∀ H ⊆ J, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ i ∈ C, w i) ≤ b → 1-δ ≤ b →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ denom b κ (∑ j ∈ H, w j)*(g i + a/κ)
  pair : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → ∀ b : ℝ, 0 < b →
    1-l i-l j ≤ (1+b)*g i+(1+1/b)*g j

namespace Desk

def market (G : Web V) (Y : Finset V) := (Y ×ˢ Y).filter fun e => ¬ G.link e.1 e.2

def stocked (Y : Finset V) (w : V → ℝ) := fun i => if i ∈ Y then w i else 1

def rows (C : Finset V) (p : V → ℝ) (e : V × V) :=
  e.1 ∈ C ∨ (e.2 ∉ C ∧ p e.2 < p e.1)

def select (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    Arcs V (V × V) where
  E := (market G Y).filter (fun e => 0 < u e)
  fst := fun e => if rows C p e then e.2 else e.1
  snd := fun e => if rows C p e then e.1 else e.2
  wt := u

variable {u : V × V → ℝ} {i j : V} {θ : ℝ} {J : Finset V}

lemma mem {e : V × V} : e ∈ market G Y ↔ e.1 ∈ Y ∧ e.2 ∈ Y ∧ ¬ G.link e.1 e.2 := by
  simp [market,and_assoc]

lemma ready (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    (select G Y C u p).Ready G Y := by
  refine ⟨fun e he => (mem_filter.mp he).2,?_,?_,?_⟩
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split
    · exact mt G.sym a
    · exact a

lemma cost (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p x : V → ℝ) (e : V × V) :
    (select G Y C u p).cost x e = x e.1 + x e.2 := by
  simp only [Arcs.cost,select]
  split
  · exact add_comm ..
  · rfl


lemma funded (nn : Nonneg (market G Y) u) (C : Finset V) (p : V → ℝ) (f : V × V → ℝ) :
    ∑ e ∈ (select G Y C u p).E, f e*u e = ∑ e ∈ market G Y, f e*u e := by
  apply sum_subset (filter_subset ..)
  intro e he a
  have zero := le_antisymm (le_of_not_gt (fun pos => a (mem_filter.mpr ⟨he,pos⟩))) (nn _ he)
  rw [zero,mul_zero]

lemma pay_eq (_nn : Nonneg (market G Y) u) (C : Finset V) (p q : V → ℝ) :
    (select G Y C u p).pay = (select G Y C u q).pay := by
  have g (x : V → ℝ) :
      ∑ i ∈ Y, (select G Y C u p).pay i*x i =
      ∑ i ∈ Y, (select G Y C u q).pay i*x i := by
    rw [Arcs.pay,Arcs.pay,(ready ..).integrate,(ready ..).integrate]
    simp only [cost]
    exact sum_congr rfl fun _ _ => rfl
  funext i
  by_cases h : i ∈ Y
  · simpa [h] using g (fun j => if i=j then 1 else 0)
  · rw [(ready ..).out h,(ready ..).out h]

lemma side (cl : Full G C) {e : V × V} (he : e ∈ (select G Y C u p).E) :
    (select G Y C u p).fst e ∉ C := by
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  simp only [select]
  by_cases h : rows C p e
  · rw [ite_eq_left h]
    rcases h with h|h
    · exact fun m => a (cl _ h _ m)
    · exact h.1
  · rw [ite_eq_right h]; exact (not_or.mp h).1

def priority (G : Web V) (Y C : Finset V) (u : V × V → ℝ) :=
  load G Y (select G Y C u 0).pay

lemma heavy (nn : Nonneg (market G Y) u) (C : Finset V)
    (e : V × V) :
    let D := select G Y C u (priority G Y C u)
    D.snd e ∉ C → load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e) := by
  intro D
  have h : load G Y D.pay = priority G Y C u := by
    unfold D priority
    rw [pay_eq nn C _ 0]
  rw [h]
  simp only [D,select]
  by_cases b : rows C (priority G Y C u) e
  · rw [ite_eq_left b,ite_eq_left b]
    unfold rows at b
    intro a
    exact ((b.resolve_left a).2).le
  · rw [ite_eq_right b,ite_eq_right b]
    unfold rows at b
    intro a
    exact le_of_not_gt (fun h => b (.inr ⟨a,h⟩))


lemma stocked_here {i : V} (h : i ∈ Y) (w : V → ℝ) : stocked Y w i = w i :=
  ite_eq_left h

lemma integrate (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ)
    (v : V × V → ℝ) (x : V → ℝ) :
    (∑ i ∈ Y, (select G Y C u p).both v i*x i) =
       ∑ e ∈ (select G Y C u p).E, v e*(x e.1+x e.2) := by
  simp only [(ready ..).integrate,cost]

lemma payoff (nn : Nonneg (market G Y) u) (C : Finset V) (p l : V → ℝ) :
    (∑ e ∈ market G Y, Tester.price (stocked Y l) e*u e) =
    (select G Y C u p).total - ∑ i ∈ Y, (select G Y C u p).pay i*l i := by
  rw [← funded nn C p,Arcs.pay,integrate,Arcs.total,← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b,k⟩ := mem.mp (mem_filter.mp he).1
  rw [Tester.price,stocked_here a,stocked_here b]
  change _ = u e - u e*(l e.1+l e.2)
  ring

variable [Fintype V]
variable {Q : Moment V} {c : V → ℝ} {hs : 0 < 1-δ}

structure Play (G : Web V) (Y C J : Finset V) (w l : V → ℝ) (hs : 0 < 1-δ) (θ : ℝ)
    (u : V × V → ℝ) (c t : V → ℝ) (Q : Moment V) : Prop where
  game : (Projected.testing hs (stocked Y w)).Equil (market G Y) (stocked Y w)
    (stocked Y l) θ u c t Q
  level : θ < 1/2
  sup : C = Y.filter (fun i => 0 < t i)
  top : J = Y.filter (fun i => t i = 1)

namespace Play
variable (h : Play G Y C J w l hs θ u c t Q)
include h

lemma sub : C ⊆ Y := h.sup.symm ▸ filter_subset ..
lemma top_sub : J ⊆ C := by
  rw [h.sup,h.top]
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.symm ▸ zero_lt_one⟩

lemma nonneg : Nonneg (market G Y) u := fun e _ => h.game.box.1 e

lemma full : Full G C := by
  rw [h.sup]
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  by_contra f
  exact Projected.clear h.game h.level b e (mem.mpr ⟨a,d,f⟩)

lemma focus : Projected.focused C t := by
  intro i hi
  apply le_antisymm _ (h.game.cube.1 i)
  apply le_of_not_gt
  intro e
  by_cases y : i ∈ Y
  · exact hi (by rw [h.sup]; exact mem_filter.mpr ⟨y,e⟩)
  obtain ⟨j,u,_,_,a⟩ := (h.game.threshold i).1 e
  rw [← u,stocked,ite_eq_right y] at a
  linarith only [a,h.level,h.game.fe.1 j,Projected.diag_pos hs (stocked Y w) t h.game.gr.1 j]

lemma pay (p : V → ℝ) (i : V) (hi : i ∈ Y) : (select G Y C u p).pay i ≤ w i := by
  let v := fun j => if i=j then (1:ℝ) else 0
  have n (j : V) : 0 ≤ v j := by unfold v; split <;> norm_num
  have a := h.game.charge n
  have eq : (∑ e ∈ market G Y, u e*(v e.1+v e.2)) =
     ∑ j ∈ Y, (select G Y C u p).pay j*v j := by
    rw [Arcs.pay,integrate]
    change _ = ∑ e ∈ (select G Y C u p).E, u e*(v e.1+v e.2)
    simp only [mul_comm (u _)]
    exact (funded h.nonneg C p (fun e => v e.1+v e.2)).symm
  rw [eq] at a
  simpa [Game617.spend,v,hi,stocked] using a


lemma test (p v : V → ℝ) (off : ∀ i ∈ C, v i = 0) :
    (∑ e ∈ (select G Y C u p).E, (select G Y C u p).wt e*((select G Y C u p).cost v e)^2)
      ≤ ∑ i ∈ Y, w i*(v i)^2 := by
  let x := fun i => if i ∈ Y then v i else 0
  have dis (i : V) : t i = 0 ∨ x i = 0 := by
    by_cases e : i ∈ C
    · right; simp [x,h.sub e,off i e]
    · exact .inl (h.focus _ e)
  have a := Projected.outside_test h.game x dis
  have r : Projected.square (stocked Y w) x = ∑ i ∈ Y, w i * (v i)^2 := by
    unfold Projected.square
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [x,hi])]
    exact sum_congr rfl fun i hi => by simp [stocked,x,hi]
  rw [r] at a
  apply le_trans _ a
  simp only [cost]
  have b := funded h.nonneg C p (fun e => (x e.1+x e.2)^2)
  apply le_of_eq
  simp only [mul_comm (u _)]
  rw [← b]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  change u e * _ = _
  simp only [x,ite_eq_left l,ite_eq_left r,mul_comm (u e)]

lemma primal (p : V → ℝ) (v : V × V → ℝ) :
    let D := select G Y C u p
    normCost Y w (D.both v) - (∑ i ∈ Y, D.both v i*t i)^2/
      Projected.width (1-δ) (stocked Y w) t ≤ normCost D.E D.wt v := by
  intro D
  let z := fun e => if e ∈ D.E then v e else 0
  let b := D.both v
  have bz (i : V) (out : i ∉ Y) : b i = 0 :=
    (ready G Y C u p).no_load ((ready G Y C u p).out out) _
  have e (x : V → ℝ) :
      (∑ i, b i*x i) = ∑ e ∈ market G Y, z e*(x e.1+x e.2) := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    unfold b D
    rw [integrate]
    simp only [z,D,select,ite_mul,zero_mul]
    rw [sum_filter]
    exact sum_congr rfl fun e he => by simp [he]
  have z0 (e : V × V) (he : e ∈ market G Y) (hu : u e = 0) : z e = 0 := by
    simp [z,D,select,hu]
  have t₁ : (∑ i, (b i)^2/stocked Y w i) = normCost Y w b := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    exact sum_congr rfl fun i hi => by rw [stocked_here hi]
  have t₂ : (∑ i, b i*t i) = (∑ i ∈ Y, b i*t i) :=
    (sum_subset (subset_univ Y) (fun i _ hi => by rw [bz i hi,zero_mul])).symm
  have t₃ : (∑ e ∈ market G Y, (z e)^2/u e) = normCost D.E D.wt v := by
    rw [← sum_subset (show D.E ⊆ market G Y from filter_subset ..)
      (fun e _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by rw [show z i = v i from ite_eq_left hi]; rfl
  have m := Projected.primal h.game b e z0
  rw [t₁,t₂,t₃] at m
  exact m


lemma valid (p : V → ℝ) : (select G Y C u p).Valid G Y w δ := by
  let D := select G Y C u p
  have hD : D.Ready G Y := ready ..
  refine ⟨hD,h.pay p,?_⟩
  intro v nv
  let s := gather D.E D.snd v
  have ns : Nonneg Y s := fun i _ => gather_nn D.snd nv i
  have nn : 0 ≤ ∑ i ∈ Y, D.both v i * t i :=
    sum_nonneg fun i _ => mul_nonneg (Arcs.both_nn nv _) (h.game.cube.1 _)
  have bound : (∑ i ∈ Y, D.both v i * t i) ≤ ∑ i ∈ C, s i := by
    rw [← sum_sdiff h.sub]
    rw [sum_eq_zero (s:=Y\C) (fun i hi => by rw [h.focus i (mem_sdiff.mp hi).2,mul_zero]),zero_add]
    refine sum_le_sum fun i hi => ?_
    have g : gather D.E D.fst v i = 0 := by
      exact sum_eq_zero fun e he => ite_eq_right (fun (eq : D.fst e = i) => side (p:=p) (u:=u) h.full he (eq.symm ▸ hi))
    rw [Arcs.both,Pi.add_apply,g,zero_add]
    exact mul_le_of_le_one_right (ns i (h.sub hi)) (h.game.cube.2 _)
  have ineq : (∑ i ∈ Y, D.both v i*t i)^2 ≤ sq G Y s := by
    apply (pow_le_pow_left₀ nn bound 2).trans
    rw [sq_split G h.sub,sq_full h.full]
    exact le_add_of_nonneg_left (add_nonneg (rect_nn G (ns.mono sdiff_subset)
      (ns.mono sdiff_subset)) (mul_nonneg (by norm_num)
        (rect_nn G (ns.mono h.sub) (ns.mono sdiff_subset))))
  have part : (1-δ)*((∑ i ∈ Y, D.both v i*t i)^2/Projected.width (1-δ) (stocked Y w) t)
      ≤ sq G Y s := by
    apply le_trans _ ineq
    rw [← mul_div_assoc,div_le_iff₀ (Projected.positive hs _ _),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)
  change (1-δ)*normCost Y w (D.both v) ≤ (1-δ)*normCost D.E D.wt v + sq G Y s
  have q := h.primal p v
  dsimp only at q
  unfold D at *
  linarith only [part,mul_le_mul_of_nonneg_left q hs.le]


lemma pair (hi : i ∈ Y) (hj : j ∈ Y) (miss : ¬G.link i j) (b : ℝ) (pb : 0 < b) :
    let g := Projected.norm hs (stocked Y w) t c Q
    1-l i-l j ≤ (1+b)*g i + (1+1/b)*g j := by
  intro g
  let S := Projected.testing hs (stocked Y w)
  have u : S.pair t (i,j) Q ≤ (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q := by
    apply sub_nonneg.mp
    apply h.game.gr.1.check (fun Q =>
      (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q-S.pair t (i,j) Q)
    · intro A B a d
      dsimp only [S]
      rw [Projected.diag_linear hs _ t i,Projected.diag_linear hs _ t j,
        (Projected.testing hs _).lin t (i,j)]
      ring
    intro x
    simp only [S,Projected.pair_on,Projected.diag_on]
    field_simp
    linarith only [sq_nonneg (b*Projected.adjust (1-δ) (stocked Y w) t x i -
      Projected.adjust (1-δ) (stocked Y w) t x j)]
  have v := h.game.bounds (i,j) (mem.mpr ⟨hi,hj,miss⟩)
  simp only [Tester.price,stocked_here hi,stocked_here hj] at v
  unfold g Projected.norm
  unfold S at u
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [v,u,mul_nonneg pb.le (h.game.fe.1 i),
    mul_nonneg (inv_pos.mpr pb).le (h.game.fe.1 j)]

lemma book :
    Book G Y C J w l (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.budget (stocked Y w) c C Q) (select G Y C u (priority G Y C u)) := by
  let g := Projected.norm hs (stocked Y w) t c Q
  have eq (H : Finset V) (s : H ⊆ Y) (x : V → ℝ) :
      ∑ i ∈ H, stocked Y w i*x i = ∑ i ∈ H, w i*x i :=
    sum_congr rfl fun i hi => by rw [stocked_here (s hi)]
  have sz (H : Finset V) (s : H ⊆ Y) : ∑ i ∈ H, stocked Y w i = ∑ i ∈ H, w i :=
    sum_congr rfl fun i hi => stocked_here (s hi) _
  have same (H : Finset V) (s : H ⊆ Y) (i : V) (hi : i ∈ Y) :
      (∑ j ∈ H, stocked Y w j * Tester.price (stocked Y l) (i,j)) =
        ∑ j ∈ H, w j*(1-l i-l j) :=
    sum_congr rfl fun j hj => by simp only [Tester.price,stocked_here hi,stocked_here (s hj)]
  refine ⟨h.valid _,h.sub,h.top_sub,h.full,fun e he => side h.full he,fun e _ => heavy h.nonneg C e,
    h.test _,fun i _ => Projected.norm_nn h.game i,?_,?_,?_,?_,?_,fun i hi j hj => h.pair hi hj⟩
  · intro i hi
    have ti : t i < 1 := by
      apply lt_of_le_of_ne (h.game.cube.2 i)
      intro top
      exact (mem_sdiff.mp hi).2 (by rw [h.top]; exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1,top⟩)
    have r := Projected.low h.game ti
    rwa [stocked_here (mem_sdiff.mp hi).1] at r
  · rw [← eq C h.sub]; exact Projected.used h.game h.focus
  · rw [← eq (Y\C) sdiff_subset,← payoff h.nonneg]
    exact Projected.expense h.game h.focus (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  · intro i hi H sub miss κ pk
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (sub hj),miss j hj⟩
    have r := Projected.rough_price h.game h.focus m sub pk
    rwa [same _ (sub.trans h.sub) i hi,sz _ (sub.trans h.sub)] at r
  · intro i hi H sub miss κ b pk ku ge ub
    have s := sub.trans h.top_sub
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (s hj),miss j hj⟩
    have on (j : V) (hj : j ∈ H) : t j=1 := by
      have a := sub hj
      rw [h.top] at a
      exact (mem_filter.mp a).2
    rw [← sz _ h.sub] at ge
    have r := Projected.sharp_price h.game h.focus m s pk ku ge ub on
    dsimp only at r
    rw [same _ (s.trans h.sub) i hi,sz _ (s.trans h.sub)] at r
    exact r

end Play


theorem obtain_book (G : Web V) (pw : Positive Y w) (nl : Nonneg Y l)
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (C J : Finset V) (g : V → ℝ) (a : ℝ) (D : Arcs V (V × V)),
      Book G Y C J w l g δ θ a D := by
  have a (i : V) : 0 < stocked Y w i := by unfold stocked; split; exact pw _ ‹_›; norm_num
  have b (i : V) : 0 ≤ stocked Y l i := by unfold stocked; split; exact nl _ ‹_›; norm_num
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := (Projected.testing s (stocked Y w)).play (market G Y) a b θ
  have y : Play G Y (Y.filter (fun i => 0<t i)) (Y.filter (fun i => t i=1))
      w l s θ u c t Q := ⟨h,ht,rfl,rfl⟩
  exact ⟨_,_,_,_,_,y.book⟩

end Desk

end
end Packet617

end Bounty
