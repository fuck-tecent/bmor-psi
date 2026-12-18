import Conjectures.Goldbach.FfsumOdd.Erase

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFInserted in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFExceptions

/-!
Collect the losses before average over auxiliary primes.
The scale U absorbs all polynomial factors.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {U H w r u v k L P Q S A W N T : ℕ}

theorem sparse (hU : 2 ≤ U) (hh : 8*H ≤ 𝓺^U) (hp : P ≤ 𝓺^U)
    (hw : w ≤ U) (hr : v+32*U ≤ u+r) (hq : 𝓺^r ≤ 𝓺^(2*U)*Q)
    (he : L*(U*Q)^2 ≤ (2*H)^2*P*𝓺^r*𝓺^(v+w)) :
    L*𝓺^(16*U) ≤ 𝓺^u := by
  have hl : 𝓺^r ≤ 𝓺^(2*U)*(U*Q) :=
    hq.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega)))
  have hk := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hl 2)
  rw [mul_pow,mul_left_comm] at hk
  have hx : L * 𝓺^(r*2) ≤ 𝓺^(2*U*2+U*2+U+r+(v+w)) := by
    rw [pow_mul]
    refine le_trans hk ((Nat.mul_le_mul_left _ he).trans ?_)
    rw [← pow_mul,pow_add _ _ (v+w),pow_add _ _ r,pow_add _ _ U,
      pow_add _ (2*U*2),pow_mul _ U 2]
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    gcongr
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^(r*2))
  rw [mul_right_comm,← pow_add]
  exact (Nat.mul_le_mul_right _ hx).trans (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right order_pos (by omega))

theorem sparse_union {α β : Type*} [DecidableEq β] [Fintype α] (f : α → Finset β)
    (ha : Fintype.card α ≤ 𝓺^U) (hf : ∀ x, (f x).card * 𝓺^(16*U) ≤ 𝓺^u) :
    (univ.biUnion f).card * 𝓺^(15*U) ≤ 𝓺^u := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^U)
  rw [mul_assoc,← pow_add,show 15*U+U=16*U by omega]
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul,mul_comm (𝓺^u)]
  refine (sum_le_sum fun x _ => hf x).trans ?_
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ha

theorem relative_loss (hr : 4*U ≤ r) (hy : 4*U ≤ w) (hv : v ≤ 𝓺^U)
    (hs : 𝓺^r ≤ 𝓺^U*S) (hl : L ≤ v*𝓺^(r-w)) :
    𝓺^U*L ≤ S := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 𝓺^U)
  refine le_trans ?_ hs
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (hl.trans (Nat.mul_le_mul_right _ hv)))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem keep_half (hU : 2 ≤ U) (hl : 𝓺^U*L ≤ S) (hs : S ≤ Q+L) :
    S ≤ 2*Q := by
  have h3 := (Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos hU)
  have h := (Nat.mul_le_mul_right _ h3).trans hl
  omega

theorem exclude (hu : 0 < U) (h : U*W*Q ≤ 2*H*A) (hs : S ≤ 2*Q)
    (he : A ≤ T+L*W) (hl : 8*H*L ≤ S) :
    U*W*S ≤ 8*H*T := by
  have hw : U*W*S ≤ 4*H*A := by
    calc
      _ ≤ U*W*(2*Q) := Nat.mul_le_mul_left _ hs
      _ = 2*(U*W*Q) := by ring
      _ ≤ 2*(2*H*A) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have hh : 8*H*L*W ≤ U*W*S :=
    (Nat.mul_le_mul_right _ hl).trans (by rw [mul_comm S,mul_assoc]; exact Nat.le_mul_of_pos_left _ hu)
  have h₁ := hw.trans (Nat.mul_le_mul_left _ he)
  linarith only [h₁,hh]

end Pick

end
end OddGoldbach

end FFExceptions

section FFPanel

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

structure Panel {ι : Type*} [Fintype ι] (D : ι → ℕ) (u v s r h j i H U y : ℕ) : Prop where
  scale : 2 ≤ U
  order : u ≤ v
  length : (∑ k, D k) = r
  range : 32*U ≤ r
  space : j+(v+s)+i+(𝓹-1)*r ≤ h
  cutoff : 4*U ≤ y
  labels : j+i ≤ U
  big : y < s
  lower : ∀ k, y < D k
  upper : ∀ k, D k < s
  distinct : Function.Injective D
  degrees : v+u ≤ 𝓺^U
  large : 8*H ≤ 𝓺^U
  primeCost : 3*s ≤ 𝓺^U
  slotsCost : (3*s)^Fintype.card ι ≤ 𝓺^U
  rayCost : (v+i+j+2)^(2*Fintype.card ι) ≤ 𝓺^U

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i H U y : ℕ} {E J I P : Poly}
    (p : Panel D u v s r h j i H U y)
include p

omit [DecidableEq ι] in
theorem Panel.small : i ≤ y := by have := p.labels; have := p.cutoff; omega

theorem Panel.full : 𝓺^r ≤ 𝓺^U*(slots D).card := by
  rw [← p.length]
  exact (slots_lower (fun k => (Nat.zero_le y).trans_lt (p.lower k))
    (fun k => (p.upper k).le)).trans (Nat.mul_le_mul_right _ p.slotsCost)

theorem Panel.slot_loss (he : E.Monic) (hr : rough y E) (hv : E.natDegree ≤ 𝓺^U) :
    𝓺^U*((slots D).filter fun x => ¬ IsCoprime (slotProduct x) E).card ≤ (slots D).card := by
  have h := disjoint_loss p.distinct he hr
  rw [p.length] at h
  have hn := p.range
  exact relative_loss (by omega) p.cutoff hv p.full h

theorem Panel.unit_many (he : monicAt v E) (hr : rough y E)
    (hi : monicAt i I) : (slots D).card ≤ 2*(unitSlots D (E*I)).card := by
  have hs := p.slot_loss he.1 hr (by rw [he.2]; exact (Nat.le_add_right _ _).trans p.degrees)
  refine keep_half p.scale hs ?_
  refine (card_filter_add_card_filter_not (s := slots D) (fun x => IsCoprime (slotProduct x) E)).ge.trans ?_
  exact Nat.add_le_add_right (by
    apply card_le_card
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have hf := slot_rough p.lower hx
    exact mem_filter.mpr ⟨hx,hc.mul_right (rough_small hf hi.1 (hi.2.le.trans p.small))⟩) _

theorem Panel.unit_floor (he : monicAt v E) (hr : rough y E) (hi : monicAt i I) :
    𝓺^r ≤ 𝓺^(2*U)*(unitSlots D (E*I)).card := by
  have hu := p.scale
  have hz : 2 ≤ 𝓺^U := (by decide : 2 ≤ 3^2).trans ((Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos hu))
  refine p.full.trans ((Nat.mul_le_mul_left _ (p.unit_many he hr hi)).trans ?_)
  rw [← mul_assoc,two_mul U,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hz)

omit [DecidableEq ι] in
theorem Panel.prime_loss (he : E.Monic) (hr : rough y E) (hv : E.natDegree ≤ 𝓺^U) :
    𝓺^U*((primes s).filter fun P => ¬ IsCoprime P E).card ≤ (primes s).card := by
  have hbig := p.big
  have h := (primes_floor _ (show 0 < s by omega)).trans (Nat.mul_le_mul_right _ p.primeCost)
  have hb : primes s ⊆ monics s := by
    intro P hp
    obtain ⟨hm,_,hs⟩ := mem_primes.mp hp
    exact mem_monics.mpr ⟨hm,hs⟩
  refine relative_loss (p.cutoff.trans hbig.le) p.cutoff hv h ?_
  exact (card_le_card (filter_subset_filter _ hb)).trans (by
    have e : ((monics s).filter fun Y => ¬ IsCoprime Y E) =
        ((monics s).filter fun Y => ¬ IsCoprime E Y) :=
      filter_congr fun _ _ => not_congr ⟨IsCoprime.symm,IsCoprime.symm⟩
    rw [e]; exact nonunit_bound he hr (Subset.refl _))

end Pick

end
end OddGoldbach

end FFPanel

section FFShortage

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def supply (B I : Poly) (a h j H U : ℕ) : Prop :=
  ∀ v : BoxData I j, U*𝓺^(h-j-I.natDegree) ≤ H*(sampleIn B a h v).card

def shortage (B E F I : Poly) (D : ι → ℕ) (a h j H U u : ℕ) : Finset Poly :=
  (monics u).filter fun J => ∃ b : BoxData I j, J ∈ thin B E F D a h H U u b

theorem mem_shortage : J ∈ shortage B E F I D a h j H U u ↔
    J ∈ monics u ∧ ∃ b : BoxData I j, J ∈ thin B E F D a h H U u b := mem_filter

theorem prime_rough (hp : P ∈ primes s) (hy : y < s) : rough y P := by
  obtain ⟨hm,hi,he⟩ := mem_primes.mp hp
  intro A hA hd
  obtain ⟨ha,hk,hl⟩ := mem_primeSet.mp hA
  have he' := eq_of_monic_of_associated ha hm (hk.associated_of_dvd hi hd)
  rw [he',he] at hl
  exact hy.not_ge hl

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.prime_coprime (hp : P ∈ primes s) {x : ι → Poly} (hx : x ∈ slots D) :
    IsCoprime (slotProduct x) P :=
  ((slot_smooth hx (fun k => Nat.le_sub_one_of_lt (p.upper k))).coprime (slot_degree hx).1
    (prime_rough hp (Nat.sub_lt (Nat.zero_le y |>.trans_lt p.big) (by decide)))).symm

theorem Panel.few_thin (hn : v+32*U ≤ u+r) (F : Poly) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^𝓹).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^𝓹) a (h+r) j H U) (b : BoxData (M^𝓹) j) :
    (thin (E*P) E F D a h H U u b).card * 𝓺^(16*U) ≤ 𝓺^u := by
  have ht : monicAt i (M^𝓹) := ⟨hm.pow _,hi⟩
  have h₀ := mem_primes.mp hp
  have hf : monicAt (v+s) (E*P) := monicAt_mul he ⟨h₀.1,h₀.2.2⟩
  have hh := thin_bound F he.1 hf.1 hm (dvd_mul_right E P)
    (rough_small hr ht.1 (hi.le.trans p.small)) (p.order.trans he.2.ge)
    (fun _ hx => disjoint_square p.distinct hx _)
    (fun _ hx hc => by
      rw [IsCoprime.mul_right_iff] at hc
      exact (hc.1.mul_right (p.prime_coprime hp hx)).mul_right hc.2)
    (fun k => (Nat.zero_le y).trans_lt (p.lower k)) p.length
    (h := h) (by rw [hf.2,hi]; exact p.space) b hg
  rw [natDegree_mul he.1.ne_zero ht.1.ne_zero,he.2,hi,add_assoc v i j,add_comm i j] at hh
  exact sparse p.scale p.large (by rw [show v+(j+i) = v+i+j by omega]; exact p.rayCost)
    p.labels hn (p.unit_floor he hr ht) hh

theorem Panel.few (hn : v+32*U ≤ u+r) (F : Poly) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^𝓹).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^𝓹) a (h+r) j H U) :
    (shortage (E*P) E F (M^𝓹) D a h j H U u).card * 𝓺^(15*U) ≤ 𝓺^u := by
  have hh := digits_card (hm.pow 𝓹) j
  rw [hi] at hh
  have ht : Finite (BoxData (M^𝓹) j) := (Nat.card_pos_iff.mp (by rw [hh]; positivity)).2
  let _ := Fintype.ofFinite (BoxData (M^𝓹) j)
  have H₀ : Fintype.card (BoxData (M^𝓹) j) ≤ 𝓺^U := by
    rw [← Nat.card_eq_fintype_card,hh]
    exact Nat.pow_le_pow_right order_pos p.labels
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (sparse_union _ H₀ (p.few_thin hn F he hr hm hi hp hg))
  intro J hJ
  obtain ⟨b,hb⟩ := (mem_shortage.mp hJ).2
  exact mem_biUnion.mpr ⟨b,mem_univ _,hb⟩

end Pick

end
end OddGoldbach

end FFShortage

section FFTrial

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def accept (E J P R : Poly) (a : ℕ) (C : Poly) : Prop :=
  IsCoprime P (E*J) ∧ IsCoprime R (E*J) ∧ regularSample (E*P) a (wronskian (E*P) (C*R))

def choices (E J F P : Poly) (D : ι → ℕ) (a h : ℕ) (b : BoxData I j) : ℕ :=
  ∑ x ∈ slots D, ((partBox E b (rowSeed E F J).val h).filter
    (accept E J P (slotProduct x) a)).card

theorem throw_out (hc : IsCoprime P (E*J)) (F : Poly) (D : ι → ℕ) (a h : ℕ) (b : BoxData I j) :
    multiCount (E*P) E D a h b (rowSeed E F J).val ≤ choices E J F P D a h b +
      ((slots D).filter fun x => ¬IsCoprime (slotProduct x) (E*J)).card *
        (partBox E b (rowSeed E F J).val h).card := by
  have H (T : Finset (ι → Poly)) (c : ℕ) : T.card*c = ∑ _ ∈ T, c := by
    rw [sum_const,smul_eq_mul]
  rw [multiCount,choices,H,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : IsCoprime (slotProduct x) (E*J)
  · refine le_add_right (card_le_card ?_)
    intro C hC
    exact mem_filter.mpr ⟨(mem_filter.mp hC).1,hc,hx,(mem_filter.mp hC).2⟩
  · rw [ite_eq_left hx]
    exact le_add_left (card_filter_le _ _)

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.many (he : monicAt v E) (hr : rough y E) (hk : monicAt u J)
    (hj : rough y J) (hej : IsCoprime E J) (hi : monicAt i I)
    (hc : IsCoprime P (E*J)) (b : BoxData I j)
    (hh : J ∉ shortage (E*P) E F I D a h j H U u) :
    U*𝓺^(h-j-i-v)*(slots D).card ≤ 8*H*choices E J F P D a h b := by
  have ht := p.space
  have hw : (partBox E b (rowSeed E F J).val h).card = 𝓺^(h-j-i-v) := by
    rw [partBox_card he.1 hi.1 (rough_small hr hi.1 (hi.2.le.trans p.small))
      (by rw [he.2,hi.2]; omega),he.2,hi.2]
  have hf := throw_out hc F D a h b
  rw [hw] at hf
  have hl := p.slot_loss (he.1.mul hk.1) (hr.mul hj)
    (by rw [natDegree_mul he.1.ne_zero hk.1.ne_zero,he.2,hk.2]; exact p.degrees)
  refine exclude (by have := p.scale; omega : 0 < U) ?_ (p.unit_many he hr hi) hf
    ((Nat.mul_le_mul_right _ p.large).trans hl)
  by_contra! hn
  apply hh
  refine mem_shortage.mpr ⟨mem_monics.mpr hk,b,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_monics.mpr hk,hej⟩,?_⟩⟩
  rw [he.2,hi.2]
  exact hn

end Pick

end
end OddGoldbach

end FFTrial

section FFBoxShift

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {E I C : Poly} {h j n : ℕ}

theorem shift_part (he : E.Monic) (hc : IsCoprime E I) (hm : monicAt h C)
    (hr : j+E.natDegree+n=h) (P : Poly → Prop) :
    ((shifts I n).filter fun t => P (C-E*t)).card =
      ((partBox E (digits I j C) (AdjoinRoot.mk E C) h).filter P).card := by
  have hh : h-j = E.natDegree+n := by omega
  have hC : C ∈ partBox E (digits I j C) (AdjoinRoot.mk E C) h :=
    mem_partBox.mpr ⟨hm,rfl,rfl⟩
  apply card_bij (fun t _ => C-E*t)
  · intro t ht
    obtain ⟨ht,hp⟩ := mem_filter.mp ht
    obtain ⟨hv,hd⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨?_,hp⟩
    rw [sub_eq_add_neg]
    refine part_add hC (dvd_neg.mpr (dvd_mul_right _ _))
      (dvd_neg.mpr (dvd_mul_of_dvd_right hd _)) (by omega) ?_
    rw [hh,mem_vectors,degree_neg,← mem_vectors,vector_mul he.ne_zero]
    exact hv
  · intro t _ t' _ e
    exact mul_left_cancel₀ he.ne_zero (by linear_combination -e)
  · intro Y hY
    obtain ⟨hY,hp⟩ := mem_filter.mp hY
    obtain ⟨hy,hd,he'⟩ := mem_partBox.mp hY
    obtain ⟨hi,hy'⟩ := (digits_eq hm hy (by omega : j ≤ h)).mp hd.symm
    obtain ⟨t,ht⟩ := AdjoinRoot.mk_eq_mk.mp he'.symm
    rw [ht] at hi
    rw [hh,ht,← mem_vectors,vector_mul he.ne_zero] at hy'
    have hCY : C-E*t = Y := by rw [← ht]; abel
    exact ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨hy',hc.symm.dvd_of_dvd_mul_left hi⟩,
      hCY.symm ▸ hp⟩,hCY⟩

end
end OddGoldbach

end FFBoxShift

section FFSignal

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

open Critical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}
variable {m c n : ℕ} {A C x : Poly}

def signal (E J C : Poly) (a : ℕ) (t : Poly × (ι → Poly)) (x : Poly) : ℂ :=
  if accept E J t.1 (slotProduct t.2) a (C-E*x) then 1 else 0

omit [DecidableEq ι] in
theorem signal_bound (E J C : Poly) (a : ℕ) (t : Poly × (ι → Poly)) (x : Poly) :
    ‖signal E J C a t x‖ ≤ 1 := by unfold signal; split <;> simp

theorem signal_stable (E J C : Poly) (a : ℕ)
    (hl : s+(𝓹-1)*(∑ i, D i)+𝓹*c ≤ m+(𝓹-1)) :
    Stable m c (directions s D) direction (signal E J C a) := by
  intro t ht z hz
  obtain ⟨hp,hx⟩ := mem_product.mp ht
  obtain ⟨h₁,_,h₂⟩ := mem_primes.mp hp
  have hr := slot_degree hx
  constructor
  · by_cases hn : z = 0
    · simp [hn,mem_vectors,char_pos.ne']
    have hq := mem_vectors.mp hz
    rw [degree_eq_natDegree hn] at hq
    norm_cast at hq
    have hh := hr.1.pow (𝓹-1)
    have ht := (h₁.mul hh).ne_zero
    rw [mem_vectors,direction,degree_eq_natDegree (mul_ne_zero ht (pow_ne_zero _ hn)),
      natDegree_mul ht (pow_ne_zero _ hn),natDegree_mul h₁.ne_zero hh.ne_zero,
      natDegree_pow,natDegree_pow,hr.2,h₂]
    norm_cast
    have hq' := Nat.mul_le_mul_left 𝓹 (show z.natDegree+1 ≤ c from hq)
    rw [mul_add,mul_one] at hq'
    have := char_pos
    omega
  · intro x _
    let R := slotProduct t.2
    have he : (C-E*(x+direction t*z^𝓹))*R =
        (C-E*x)*R-E*(t.1*(R*z)^𝓹) := by
      unfold direction
      rw [mul_pow,← pow_pred R]
      unfold R
      ring
    have hm := (wronskian_row_translate E J 0 ((C-E*x)*R) t.1 (R*z)).1
    unfold signal accept
    rw [he,hm]

theorem signal_mass (he : E.Monic) (hc : IsCoprime E I)
    (hm : monicAt h (C-E*x)) (hr : j+E.natDegree+n=h)
    (hf : IsCoprime E F) (hj : IsCoprime E J) (ha : E*A+J*C=F)
    (D : ι → ℕ) (s a : ℕ) :
    (∑ t ∈ shifts I n, ∑ w ∈ directions s D, signal E J C a w (x+t)) =
      ((∑ P ∈ primes s, choices E J F P D a h (digits I j (C-E*x)):ℕ):ℂ) := by
  have ht := rowSeed_eval hf hj (show E*(A+J*x)+J*(C-E*x)=F by linear_combination ha)
  rw [sum_comm,directions,sum_product,Nat.cast_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [choices,Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← ht,← shift_part he hc hm hr]
  simp only [signal,show ∀ t : Poly, C-E*(x+t) = C-E*x-E*t by intro t; ring,sum_boole]

end Pick

end
end OddGoldbach

end FFSignal

section FFIncidence

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {α β : Type*} {S : Finset α} {T : Finset β} {U u : ℕ}

def exceptions (S : Finset α) (T : Finset β) (f : β → Finset α) : Finset α :=
  S.filter fun J => T.card < 4*(T.filter fun P => J ∈ f P).card

theorem exception_cost (hu : 2 ≤ U) (ht : 0 < T.card)
    {f : β → Finset α} (hf : ∀ P ∈ T, (f P).card*𝓺^(15*U) ≤ 𝓺^u) :
    (exceptions S T f).card*𝓺^(14*U) ≤ 𝓺^u := by
  let L := exceptions S T f
  have ht' : L.card*T.card ≤ 4*∑ J ∈ L, (T.filter fun P => J ∈ f P).card := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun J hJ => ((mem_filter.mp hJ).2).le
  have hc : (∑ J ∈ L, (T.filter fun P => J ∈ f P).card) ≤ ∑ P ∈ T, (f P).card := by
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    refine sum_le_sum fun P _ => ?_
    rw [← Finset.card_filter]
    exact card_le_card fun J hJ => (mem_filter.mp hJ).2
  have hq : 4*𝓺^(14*U) ≤ 𝓺^(15*U) := by
    rw [show 15*U=U+14*U by omega,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 3^2).trans ((Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos hu)))
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ (ht'.trans (Nat.mul_le_mul_left 4 hc))).trans ?_
  rw [mul_comm 4,mul_assoc]
  refine (Nat.mul_le_mul_left _ hq).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hf).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]

theorem many_good (hu : 2 ≤ U) (f : β → Finset α) {J : α} (hJ : J ∈ S)
    (h : J ∉ exceptions S T f) (p : β → Prop) [DecidablePred p]
    (hl : 𝓺^U*(T.filter fun P => ¬p P).card ≤ T.card) :
    T.card ≤ 2*(T.filter fun P => p P ∧ J ∉ f P).card := by
  have hd : 4*(T.filter fun P => J ∈ f P).card ≤ T.card := by
    exact le_of_not_gt fun hn => h (mem_filter.mpr ⟨hJ,hn⟩)
  have hv := (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left order_ge 2).trans (Nat.pow_le_pow_right order_pos hu))).trans hl
  have he := card_filter_add_card_filter_not (s := T) p
  have hg := card_filter_add_card_filter_not (s := T.filter p) (fun P => J ∈ f P)
  have hs : ((T.filter p).filter fun P => J ∈ f P).card ≤ (T.filter fun P => J ∈ f P).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  rw [filter_filter p (fun P => J ∉ f P) T] at hg
  omega

end Pick

end
end OddGoldbach

end FFIncidence

section FFSelection

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

def goodSupply (E I : Poly) (a s h r j H U : ℕ) : Prop :=
  ∀ P ∈ primes s, IsCoprime P E → supply (E*P) I a (h+r) j H U

theorem supplies {C A n d : ℕ} (hc : 0 < C) (hU : Cost.Large C A U)
    (q : Cost.Scope C A n d j M.natDegree y a U)
    (hn : 2*(v+s)+d=n) (hd : 𝓹 ∣ d) (hs : y < s)
    (he : monicAt v E) (hk : Squarefree E) (hm : M.Monic) (hr : rough y E)
    (hh : h+r = v+s+d+1) :
    goodSupply E (M^𝓹) a s h r j (Cost.marginalPrice C*n) U := by
  intro P hp hP b
  obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp hp
  have hf := monicAt_mul he (show monicAt s P from ⟨h₁,h₃⟩)
  exact box_marginal hc hU q (by rw [hf.2]; exact hn) hd hf.1
    (squarefree_mul_iff.mpr ⟨hP.symm.isRelPrime,hk,h₂.squarefree⟩) hm
    (hr.mul (prime_rough hp hs)) (by rw [hf.2]; exact hh) b

def failList (E F I : Poly) (D : ι → ℕ) (a h j H U u : ℕ) (P : Poly) : Finset Poly :=
  if IsCoprime P E then shortage (E*P) E F I D a h j H U u else ∅

def rare (E F I : Poly) (D : ι → ℕ) (a h j H U u s : ℕ) :=
  exceptions (monics u) (primes s) (failList E F I D a h j H U u)

/-- The row estimate only requires the total number of exceptions. -/
def RareBound (M : Poly) (D : ι → ℕ) (v y a h j H U u s : ℕ) :=
  ∀ F : Poly, (∑ E ∈ (monics v).filter (fun E => Squarefree E ∧ rough y E),
    (rare E F (M^𝓹) D a h j H U u s).card) * 𝓺^(14*U) ≤ 𝓺^(v+u)

variable (p : Panel D u v s r h j i H U y)
include p

theorem Panel.rare_cost (hn : v+32*U ≤ u+r) (F : Poly) (he : monicAt v E) (hr : rough y E)
    (hm : M.Monic) (hi : (M^𝓹).natDegree=i) (hg : goodSupply E (M^𝓹) a s h r j H U) :
    (rare E F (M^𝓹) D a h j H U u s).card * 𝓺^(14*U) ≤ 𝓺^u := by
  have hp := p.big
  have ht : 0 < (primes s).card := by
    have hf := primes_floor s (by omega)
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,mul_zero] at hf
    exact (by positivity : 0 < 𝓺^s).not_ge hf
  refine exception_cost p.scale ht fun P hP => ?_
  by_cases hc : IsCoprime P E
  · rw [failList,ite_eq_left hc]
    exact p.few hn F he hr hm hi hP (hg P hP hc)
  · simp [failList,hc]

theorem Panel.rare_total (hn : v+32*U ≤ u+r) (hm : M.Monic)
    (hi : (M^𝓹).natDegree=i)
    (hg : ∀ E, monicAt v E → Squarefree E → rough y E →
      goodSupply E (M^𝓹) a s h r j H U) :
    RareBound M D v y a h j H U u s := by
  intro F
  rw [sum_mul,pow_add]
  refine (sum_le_sum (g := fun _ => 𝓺^u) ?_).trans ?_
  · intro E hE
    obtain ⟨he,hk,hr⟩ := mem_filter.mp hE
    exact p.rare_cost hn F (mem_monics.mp he) hr hm hi (hg E (mem_monics.mp he) hk hr)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_monics _))

set_option maxHeartbeats 500000 in
theorem Panel.average (he : monicAt v E) (hr : rough y E) (hk : monicAt u J)
    (hj : rough y J) (hej : IsCoprime E J) (hi : monicAt i I)
    (b : BoxData I j) (hh : J ∉ rare E F I D a h j H U u s) :
    U*𝓺^(h-j-i-v)*((primes s).card*(slots D).card) ≤
      16*H*∑ P ∈ primes s, choices E J F P D a h b := by
  have hl := p.prime_loss (he.1.mul hk.1) (hr.mul hj)
    (by rw [natDegree_mul he.1.ne_zero hk.1.ne_zero,he.2,hk.2]; exact p.degrees)
  let f := failList E F I D a h j H U u
  let T := (primes s).filter fun P => IsCoprime P (E*J) ∧ J ∉ f P
  have ht : (primes s).card ≤ 2*T.card := by
    have ht₀ := many_good (T := primes s) (S := monics u) p.scale f (mem_monics.mpr hk) hh
      (fun P => IsCoprime P (E*J)) hl
    refine ht₀.trans_eq ?_
    apply congrArg (fun S : Finset Poly => 2*S.card)
    have heq (q : Poly → Prop) (a b : DecidablePred q) :
        @Finset.filter _ q a (primes s) = @Finset.filter _ q b (primes s) := by rw [Subsingleton.elim a b]
    exact heq _ _ _
  calc
    _ ≤ U*𝓺^(h-j-i-v)*(2*T.card*(slots D).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = 2*∑ _P ∈ T, U*𝓺^(h-j-i-v)*(slots D).card := by rw [sum_const,smul_eq_mul]; ring
    _ ≤ 2*∑ P ∈ T, 8*H*choices E J F P D a h b := by
      apply Nat.mul_le_mul_left
      refine sum_le_sum fun P hP => ?_
      obtain ⟨hc,hn⟩ := (mem_filter.mp hP).2
      unfold f failList at hn
      rw [ite_eq_left (IsCoprime.mul_right_iff.mp hc).1] at hn
      exact p.many he hr hk hj hej hi hc b hn
    _ = 16*H*∑ P ∈ T, choices E J F P D a h b := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset (show T ⊆ primes s from filter_subset _ _))

end Pick

end
end OddGoldbach

end FFSelection
