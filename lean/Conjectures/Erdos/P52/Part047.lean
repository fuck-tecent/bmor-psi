import Mathlib
import Conjectures.Erdos.P52.Part035
import Conjectures.Erdos.P52.Part045
import Conjectures.Erdos.P52.Part046

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace JetHeights
noncomputable section
open Classical Finset JetRecurrence JetTranslation IntegralArrays DyadicPlan

variable {ι : Type} [Fintype ι] {q c r k j h a z m b : ℕ} {t : ℤ}

def fee (c q z a : ℕ) := c*q*(c*(c+2)*z^4 + (a+4)*z)

set_option maxHeartbeats 4000000 in
lemma basic (hm : m ≤ 2^a) (ht : t.natAbs ≤ 2^a) {d : ℕ}
    (hd : m.factorial ≤ 2^d) (b : ℕ) :
    Good ((d+a+4)*(m*b)) (matrix m b t) := by
  refine ⟨?_,det _ _ _⟩
  intro u
  have hp : 1 ≤ (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have hs : t.natAbs + 2*m+1 ≤ 2^a * 4 := by omega
  have hh : 2*m.factorial*(t.natAbs+2*m+1) ≤ 2^(d+a+3) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) hs).trans_eq ?_
    rw [pow_add,pow_add]
    ring
  refine (sum_le_card_nsmul _ _ _ (fun v _ => (upper t u v).trans (Nat.pow_le_pow_left hh _))).trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=m*b)).le).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
lemma factorial (hz : 0 < z) (c : ℕ) :
    (c*z^2).factorial ≤ 2^(c*(c+2)*z^3) := by
  have hc : c ≤ 2^(c*z) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hz))
  have h : c*z^2 ≤ 2^((c+2)*z) := by
    refine (Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)).trans_eq ?_
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  refine (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left h _).trans_eq ?_)
  rw [← pow_mul]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
lemma pay (hz : 0 < z) (hd : z ∣ q) (hm : c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) :
    Good (fee c q z a) (matrix (c*z^2) (q/z) t) := by
  refine up (basic hm ht (factorial hz c) _) ?_
  unfold fee
  calc
    _ = c*(z*(q/z))*(c*(c+2)*z^4+(a+4)*z) := by ring
    _ ≤ _ := by rw [Nat.mul_div_cancel' hd]

set_option maxHeartbeats 4000000 in
lemma balanced (h : ℕ) : (∑ k ∈ range h, (2:ℕ)^(4*window k h)) + 1 ≤ 4^h := by
  induction h using Nat.twoStepInduction with
  | zero => simp
  | one => simp [window]
  | more h ih _ =>
    rw [sum_range_succ,sum_range_succ',pow_succ,pow_succ]
    have hw : ∀ k ∈ range h, (2:ℕ)^(4*window (k+1) (h+2)) = 16*2^(4*window k h) := by
      intro k hk
      rw [mem_range] at hk
      rw [show 4*window (k+1) (h+2) = 4+4*window k h by unfold window; omega,pow_add]
      rfl
    rw [sum_congr rfl hw,← mul_sum,show window 0 (h+2) = 0 by simp [window],
      show window (h+1) (h+2) = 0 by unfold window; omega]
    simp only [mul_zero,pow_zero]
    omega

set_option maxHeartbeats 4000000 in
lemma powers (r h : ℕ) :
    ∑ k ∈ range h, divisor r k h ^ 4 ≤ (2^r)^4 * 4^h := by
  have hs : (∑ k ∈ range h, (2:ℕ)^(4*window k h)) ≤ 4^h := by
    have := balanced h; omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [divisor,pow_add,mul_pow,← pow_mul (2:ℕ) (window k h) 4,mul_comm (window k h)]

def rate (ι : Type) [Fintype ι] := 8 * width ι
def tick (ι : Type) [Fintype ι] (c q r k h : ℕ) :=
  fee c q (divisor r k h) (rate ι * unitSize r k)
def cycle (ι : Type) [Fintype ι] (c : ℕ) := c * (c*(c+2)+rate ι+4)

set_option maxHeartbeats 4000000 in
lemma high (ι : Type) [Fintype ι] (r k : ℕ) (hj : j < turns ι) :
    side ι r k (j+1) ≤ 2^(rate ι * unitSize r k) := by
  unfold side jump
  rw [← pow_mul,mul_comm (2 * _),← mul_assoc]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right
  unfold rate
  unfold turns at hj
  omega

set_option maxHeartbeats 4000000 in
lemma steps (ι : Type) [Fintype ι] (hr : 0 < r) (hc : c ≤ 2^r) (hk : k < h)
    (hj : j < turns ι) (hq : 2^(r+h) ∣ q) (ht : t.natAbs ≤ side ι r k (j+1)) :
    Good (tick ι c q r k h) (matrix (nodes c r k h) (q/divisor r k h) t) :=
  pay (DyadicPlan.positive _ _ _) ((divides r hk).trans hq)
    ((nodes_le ι hr hc _ _ _).trans (high ι _ _ hj))
    (ht.trans (high ι _ _ hj))

set_option maxHeartbeats 4000000 in
theorem total_fee (ι : Type) [Fintype ι] (hr : 0 < r) (h c q : ℕ) :
    ∑ k ∈ range h, tick ι c q r k h ≤ cycle ι c * q * (2^r)^4 * unitSize r h := by
  have hu k : 1 ≤ unitSize r k := (hr.trans_le (Nat.le_add_right _ _)).trans_le (big hr _)
  have h1 : (∑ k ∈ range h, divisor r k h ^ 4) ≤ (2^r)^4 * unitSize r h := by
    refine (powers _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.le_mul_of_pos_left _ hr
  have h2 : (∑ k ∈ range h, divisor r k h * unitSize r k) ≤ (2^r)^4 * unitSize r h := by
    refine (total _ _).trans (Nat.mul_le_mul_right _ ?_)
    simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ)^r by positivity) (show 1 ≤ 4 by decide)
  calc
    _ ≤ ∑ k ∈ range h, c*q*(c*(c+2)*divisor r k h^4 +
          (rate ι+4)*(divisor r k h*unitSize r k)) := by
      apply sum_le_sum
      intro k _
      unfold tick fee
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add_left
      rw [mul_comm (divisor _ _ _),← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [add_mul]
      have := hu k; omega
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2))).trans_eq (by unfold cycle; ring)

end
end JetHeights
end

section
namespace RouteMoves
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes SmoothSections
  JetRecurrence JetTranslation DyadicPlan JetHeights

variable {ι : Type} [DecidableEq ι] [Fintype ι] {L r k j h a z : ℕ}
  {P : Budget} {t : ℤ}

def mismatch (ι : Type) [DecidableEq ι] [Fintype ι] := Fintype.card (Axis ι)*2

set_option maxHeartbeats 4000000 in
lemma matched {f : G ι ℤ → G ι ℤ} (hf : Fits L 1 z f) (hd : z ∣ P.q)
    (φ : G ι ℤ → G ι ℤ) :
    Both P (fun x : Mask ι L => φ (point x)) (fun x => φ (f (point x)))
      0 (mismatch ι * (P.q/z)) := by
  obtain ⟨σ,hσ⟩ := hf
  rw [mul_one,← mul_assoc] at hσ
  refine pairing σ _ (by_ratio hd hσ) ?_
  intro i hi
  simp only [mem_filter,mem_univ,true_and,ne_eq,not_not] at hi
  rw [hi]

abbrev Sample (P : Budget) (z : ℕ) := Index (P.c*z^2) (P.q/z)

def strip (P : Budget) (z : ℕ) (g : G ι ℤ) (i : Option ι) (t : ℤ) :=
  line (P.c*z^2) (P.q/z) g i t

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma slide (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) (g : G ι ℤ) (i : Option ι) :
    Route P (strip P z g i 0) (strip P z g i t) (fee P.c P.q z a)
      ((P.C+1)*(P.q/z)) := by
  refine ⟨_,pay hz hd hb ht,?_⟩
  intro K B V _ _ F hF u
  have eq (s : ℤ) : pre F u (strip P z g i s) =
      F ∘ line (P.c*z^2) (P.q/z) (u*g) i s := by
    funext j
    simp only [pre,strip,line,Function.comp_apply,mul_assoc]
  rw [eq,eq]
  exact sample hF P.qpos hz hC hd _ _ _

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma two_slides (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) (g : G ι ℤ) (i : Option ι) :
    Both P (strip P z g i 0) (strip P z g i t) (fee P.c P.q z a)
      ((P.C+1)*(P.q/z)) := by
  refine ⟨slide hz hC hd hb ht g i,?_⟩
  have eq (s : ℤ) : strip P z (g*move i t) i s = strip P z g i (s+t) := by
    funext j
    simp only [strip,line,mul_assoc,move_add]
    rw [add_comm t,add_assoc]
  have h' := slide hz hC hd hb (t:=-t) (by simpa using ht) (g*move i t) i
  rwa [eq,eq,zero_add,neg_add_cancel] at h'

def base (P : Budget) (z L : ℕ) (g : G ι ℤ) :=
  fun x : Sample P z × Mask ι L => point x.2 * g

def joined (P : Budget) (z L : ℕ) (g : G ι ℤ) (e : Option ι) (t : ℤ) :=
  fun x : Sample P z × Mask ι L => strip P z (point x.2 * g) e t x.1

set_option maxHeartbeats 4000000 in
lemma compare (hd : z ∣ P.q) {g : G ι ℤ} {e : Option ι}
    (hf : ∀ p : ℕ, p < P.c*z^2 →
      Fits L 1 z (fun u => u * (g * move e (p:ℤ) * g⁻¹))) (t : ℤ) :
    Both P (base P z L (g * move e t)) (joined P z L g e t)
      0 (mismatch ι * (P.q/z)) := by
  let w := Equiv.prodComm (Sample P z) (Mask ι L)
  suffices he : Both P (base P z L (g * move e t) ∘ w.symm)
      (joined P z L g e t ∘ w.symm) 0 (mismatch ι * (P.q/z)) by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using relabel he w
  apply stack
  intro j
  have he : (fun x : Mask ι L => (joined P z L g e t ∘ w.symm) (x,j)) =
      fun x => point x * (g * move e (node j.1) * g⁻¹) * (g * move e t) := by
    funext x
    change point x * g * move e (node j.1+t) = _
    simp only [← move_add,mul_assoc,inv_mul_cancel_left]
  rw [he]
  exact matched (hf _ j.1.isLt) hd (fun v => v*(g*move e t))

def charge (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) :=
  mismatch ι + (P.C+1) + mismatch ι

set_option maxHeartbeats 4000000 in
theorem through (hz : 0 < z) (hC : P.C ≤ z) (hd : z ∣ P.q)
    (hb : P.c*z^2 ≤ 2^a) (ht : t.natAbs ≤ 2^a) {g : G ι ℤ} {e : Option ι}
    (hf : ∀ p : ℕ, p < P.c*z^2 →
      Fits L 1 z (fun u => u * (g * move e (p:ℤ) * g⁻¹))) :
    Both P (base P z L g) (base P z L (g*move e t))
      (fee P.c P.q z a) (charge ι P * (P.q/z)) := by
  have m : Both P (joined P z L g e 0) (joined P z L g e t)
      (fee P.c P.q z a) ((P.C+1)*(P.q/z)) :=
    stack (fun x => two_slides hz hC hd hb ht (point x * g) e)
  have h' := glue (glue (compare hd hf 0) m) (And.symm (compare hd hf t))
  simpa only [move_zero,mul_one,zero_add,add_zero,charge,add_mul] using h'

structure Start (ι : Type) [Fintype ι] (P : Budget) (r : ℕ) : Prop where
  pos : 0 < r
  degree : P.c ≤ 2^r
  tolerance : P.C ≤ 2^r
  box : SubsetBounds.loss ι ≤ 2^r
  corner : price ι P.c ≤ 2^r

set_option maxHeartbeats 4000000 in
lemma across (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j < turns ι) (x : Mask ι (side ι r k (j+1))) :
    Both P (base P (divisor r k h) (side ι r k j) (1 : G ι ℤ))
      (base P (divisor r k h) (side ι r k j) (point x))
      (SubsetWords.length ι * tick ι P.c P.q r k h)
      (SubsetWords.length ι * (charge ι P * (P.q/divisor r k h))) := by
  obtain ⟨F,h₀,h₁,hF⟩ := follow hs.pos hs.degree hs.corner h x
  rw [← h₀,← h₁]
  refine SectionRoutes.iterate (fun j' => base P (divisor r k h) (side ι r k j) (F j')) ?_
  intro n hn
  obtain ⟨i,t,ht,he,hf⟩ := hF n hn
  rw [he]
  have hz : P.C ≤ divisor r k h := hs.tolerance.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  exact through (DyadicPlan.positive _ _ _) hz ((divides r hk).trans hq)
    ((nodes_le ι hs.pos hs.degree _ _ _).trans (high ι _ _ hj)) (ht.trans (high ι _ _ hj)) hf

end
end RouteMoves
end

section
namespace UniformLists
noncomputable section
open Classical Finset SubsetShift SectionRoutes

variable {ι I J R D E : Type} [DecidableEq ι]
   [Fintype I] [Fintype J] [Fintype R] [Fintype D] [Fintype E]
   {P : Budget} {x : I → G ι ℤ} {y : J → G ι ℤ} {u : R → G ι ℤ}
   {f : D → I} {g : E → I} {m n a l a' l' : ℕ}

def Uniform (f : D → I) : Prop :=
  ∃ (T : Type) (_ : Finite T) (_ : Nonempty T) (e : D ≃ I × T), ∀ i, (e i).1 = f i

omit [Fintype D] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma same (I : Type) : Uniform (id : I → I) :=
  ⟨Unit,inferInstance,inferInstance,(Equiv.prodPUnit I).symm,fun _ => rfl⟩

omit [Fintype D] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma fst_copy (hf : Uniform f) (E : Type) [Finite E] [Nonempty E] :
    Uniform (fun w : D × E => f w.1) := by
  obtain ⟨T,iT,nT,e,he⟩ := hf
  exact ⟨T × E,inferInstance,inferInstance,
    (Equiv.prodCongr e (Equiv.refl E)).trans (Equiv.prodAssoc _ _ _),fun w => he w.1⟩

omit [Fintype D] [Fintype E] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma change (hf : Uniform f) (e : E ≃ D) : Uniform (f ∘ e) := by
  obtain ⟨T,iT,nT,d,hd⟩ := hf
  exact ⟨T,iT,nT,e.trans d,fun w => hd (e w)⟩

set_option maxHeartbeats 4000000 in
lemma divides (hf : Uniform f) : Fintype.card I ∣ Fintype.card D := by
  obtain ⟨T,iT,_,e,_⟩ := hf
  let := Fintype.ofFinite T
  exact ⟨Fintype.card T,(Fintype.card_congr e).trans (Fintype.card_prod _ _)⟩

set_option maxHeartbeats 4000000 in
lemma align [Nonempty D] (hf : Uniform f) (hg : Uniform g)
    (hc : Fintype.card D = Fintype.card E) : ∃ e : D ≃ E, g ∘ e = f := by
  obtain ⟨T,iT,_,d,hd⟩ := hf
  obtain ⟨U,iU,_,e,he⟩ := hg
  let := Fintype.ofFinite T
  let := Fintype.ofFinite U
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr (Nonempty.map f inferInstance)
  have h : Fintype.card T = Fintype.card U := by
    apply Nat.eq_of_mul_eq_mul_left hi
    rw [← Fintype.card_prod,← Fintype.card_prod,← Fintype.card_congr d,← Fintype.card_congr e,hc]
  let w := Fintype.equivOfCardEq h
  refine ⟨(d.trans (Equiv.prodCongr (Equiv.refl I) w)).trans e.symm,?_⟩
  funext j
  simp only [Function.comp_apply,Equiv.trans_apply,← he,Equiv.apply_symm_apply]
  exact hd j

set_option maxHeartbeats 4000000 in
lemma form [Nonempty D] (h : Fintype.card I ∣ Fintype.card D) :
    ∃ f : D → I, Uniform f := by
  obtain ⟨m,hm⟩ := h
  have hp : 0 < m := Nat.pos_of_ne_zero fun h0 =>
    Fintype.card_ne_zero (α:=D) (by rw [hm,h0,mul_zero])
  have hn : Nonempty (Fin m) := ⟨⟨0,hp⟩⟩
  let d : D ≃ I × Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,hm])
  exact ⟨fun j => (d j).1,Fin m,inferInstance,hn,d,fun _ => rfl⟩

structure Road (P : Budget) (x : I → G ι ℤ) (y : J → G ι ℤ) (m a l : ℕ) : Prop where
  pos : 0 < m
  src : Fintype.card I ∣ m
  dst : Fintype.card J ∣ m
  use : ∀ {D : Type} [Fintype D] [DecidableEq D] [Nonempty D],
    m ∣ Fintype.card D → ∀ (f : D → I) (g : D → J),
      Uniform f → Uniform g → Both P (x ∘ f) (y ∘ g) a l

set_option maxHeartbeats 4000000 in
lemma permutation [DecidableEq D] [Nonempty D] {s t : D → I}
    (hs : Uniform s) (ht : Uniform t) (x : I → G ι ℤ) (P : Budget) :
    Both P (x ∘ s) (x ∘ t) 0 0 := by
  obtain ⟨e,he⟩ := align ht hs rfl
  exact pairing e ∅ (by simp) (fun i _ => congrArg x (congrFun he i))

set_option maxHeartbeats 4000000 in
lemma extend [DecidableEq E] [Nonempty E] {s : E → I} {t : E → J}
    (hs : Uniform s) (ht : Uniform t) (h : Both P (x ∘ s) (y ∘ t) a l) :
    Road P x y (Fintype.card E) a l := by
  refine ⟨Fintype.card_pos,divides hs,divides ht,?_⟩
  intro D _ _ _ hd f g hf hg
  obtain ⟨w,hw⟩ := form hd
  obtain ⟨T,iT,nT,e,_⟩ := hw
  let := Fintype.ofFinite T
  have h₁ : Uniform (fun i : D => s (e i).1) := change (fst_copy hs T) e
  have h₂ : Uniform (fun i : D => t (e i).1) := change (fst_copy ht T) e
  have h₃ := glue (permutation hf h₁ x P) (relabel (repeat_left h T) e)
  simpa only [zero_add,add_zero] using glue h₃ (permutation h₂ hg y P)

set_option maxHeartbeats 4000000 in
lemma trivial_road [Nonempty I] (x : I → G ι ℤ) (P : Budget) :
    Road P x x (Fintype.card I) 0 0 :=
  ⟨Fintype.card_pos,dvd_refl _,dvd_refl _,fun _ _ _ hf hg => permutation hf hg x P⟩

set_option maxHeartbeats 4000000 in
lemma compose (h : Road P x y m a l) (h' : Road P y u n a' l') :
    Road P x u (m*n) (a+a') (l+l') := by
  refine ⟨Nat.mul_pos h.pos h'.pos,h.src.trans (Nat.dvd_mul_right ..),
    h'.dst.trans (Nat.dvd_mul_left ..),?_⟩
  intro D _ _ _ hd f g hf hg
  have hm := (Nat.dvd_mul_right m n).trans hd
  have hn := (Nat.dvd_mul_left n m).trans hd
  obtain ⟨w,hw⟩ := form (h.dst.trans hm)
  exact glue (h.use hm f w hf hw) (h'.use hn w g hw hg)

set_option maxHeartbeats 4000000 in
lemma increase (h : Road P x y m a l) (ha : a ≤ a') (hl : l ≤ l') :
    Road P x y m a' l' := by
  refine ⟨h.pos,h.src,h.dst,?_⟩
  intro D _ _ _ hd f g hf hg
  obtain ⟨p,q⟩ := h.use hd f g hf hg
  exact ⟨widen p ha hl,widen q ha hl⟩

end
end UniformLists
end

section
namespace MaskExpansion
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan JetHeights

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P : Budget} {L M r k j h z : ℕ}

set_option maxHeartbeats 4000000 in
lemma inhabited_mask (ι : Type) [DecidableEq ι] [Fintype ι] (h : 0 < L) :
    Nonempty (Mask ι L) :=
  Fintype.card_pos_iff.mp (by rw [size_mask]; exact pow_pos h _)

set_option maxHeartbeats 4000000 in
lemma sample_size (P : Budget) (hd : z ∣ P.q) : Fintype.card (Sample P z) = P.c*z*P.q := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,sq,← mul_assoc,mul_assoc,
    Nat.mul_div_cancel' hd]

set_option maxHeartbeats 4000000 in
lemma snd_copy (A B : Type) [Finite A] [Nonempty A] :
    Uniform (fun x : A × B => x.2) :=
  ⟨A,inferInstance,inferInstance,Equiv.prodComm _ _,fun _ => rfl⟩

set_option maxHeartbeats 4000000 in
lemma replace_center (hd : z ∣ P.q)
    (he : ∀ x : Mask ι L, Fits M 1 z (fun y => point x * y)) :
    Both P (fun w : (Sample P z × Mask ι L) × Mask ι M => point w.1.2 * point w.2)
      (fun w => point w.2) 0 (mismatch ι * (P.q/z)) := by
  have hr : Both P (fun w : Mask ι M × (Sample P z × Mask ι L) => point w.1)
      (fun w => point w.2.2 * point w.1) 0 (mismatch ι * (P.q/z)) :=
    stack (fun w => matched (he w.2) hd id)
  exact relabel (And.symm hr) (Equiv.prodComm _ _)

def chargeAll (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) :=
  SubsetWords.length ι * charge ι P + mismatch ι

def copies (ι : Type) [DecidableEq ι] [Fintype ι] (c z L M : ℕ) :=
  c*z*L^exponent ι*M^exponent ι

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma stack' {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [d : DecidableEq (I × J)] {a l : ℕ} {s t : I × J → G ι ℤ} (h : ∀ j,
    Both P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Both P s t a l := by
  have he : d = instDecidableEqProd := Subsingleton.elim .. 
  rw [he]
  exact stack h

set_option maxHeartbeats 4000000 in
lemma expand (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j < turns ι) :
    Road P (@point ι _ _ (side ι r k j)) (@point ι _ _ (side ι r k (j+1)))
      (copies ι P.c (divisor r k h) (side ι r k j) (side ι r k (j+1)) * P.q)
      (SubsetWords.length ι * tick ι P.c P.q r k h)
      (chargeAll ι P * (P.q/divisor r k h)) := by
  let z := divisor r k h
  let L := side ι r k j
  let M := side ι r k (j+1)
  have hd : z ∣ P.q := (DyadicPlan.divides r hk).trans hq
  have ha : Nonempty (Sample P z) := Fintype.card_pos_iff.mp
    (by rw [sample_size P hd]; exact Nat.mul_pos (Nat.mul_pos P.cpos (DyadicPlan.positive ..)) P.qpos)
  have hl : Nonempty (Mask ι L) := inhabited_mask _ (side_pos ..)
  have hm : Nonempty (Mask ι M) := inhabited_mask _ (side_pos ..)
  have he : Both P (fun w : (Sample P z × Mask ι L) × Mask ι M => point w.1.2)
      (fun w => point w.1.2 * point w.2) (SubsetWords.length ι * tick ι P.c P.q r k h)
      (SubsetWords.length ι * (charge ι P * (P.q/z))) := by
    apply stack'
    intro x
    have h' := across hs hq hk hj x
    unfold base at h'
    simpa only [mul_one] using h'
  have hf : Uniform (fun w : (Sample P z × Mask ι L) × Mask ι M => w.1.2) := fst_copy (snd_copy _ _) _
  have hu := glue he (replace_center hd (fun x => enter hs.pos hs.box h x))
  have ht := UniformLists.extend (x:=@point ι _ _ L) (y:=@point ι _ _ M)
    hf (snd_copy (Sample P z × Mask ι L) (Mask ι M)) hu
  have hcard : Fintype.card ((Sample P z × Mask ι L) × Mask ι M) = copies ι P.c z L M * P.q := by
    rw [Fintype.card_prod,Fintype.card_prod,sample_size P hd,size_mask,size_mask,copies]
    ring
  rw [hcard,add_zero] at ht
  rwa [chargeAll,add_mul,mul_assoc (SubsetWords.length ι)]

def copiesUpTo (ι : Type) [DecidableEq ι] [Fintype ι] (c r k h j : ℕ) :=
  (side ι r k 0)^exponent ι *
    ∏ i ∈ range j, copies ι c (divisor r k h) (side ι r k i) (side ι r k (i+1))

set_option maxHeartbeats 4000000 in
lemma within_cycle (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (hk : k < h) (hj : j ≤ turns ι) :
    Road P (@point ι _ _ (side ι r k 0)) (@point ι _ _ (side ι r k j))
      (copiesUpTo ι P.c r k h j * P.q^j)
      (j * (SubsetWords.length ι * tick ι P.c P.q r k h))
      (j * (chargeAll ι P * (P.q/divisor r k h))) := by
  induction j with
  | zero =>
    have hl := inhabited_mask ι (side_pos ι r k 0)
    simpa only [copiesUpTo,prod_range_zero,mul_one,pow_zero,zero_mul,size_mask]
      using trivial_road (@point ι _ _ (side ι r k 0)) P
  | succ j ih =>
    have ht := UniformLists.compose (ih (Nat.le_of_succ_le hj)) (expand hs hq hk hj)
    rw [Nat.succ_mul,Nat.succ_mul]
    convert ht using 1
    unfold copiesUpTo
    rw [prod_range_succ,pow_succ]
    ring

def allCopies (ι : Type) [DecidableEq ι] [Fintype ι] (c r h k : ℕ) :=
  (side ι r 0 0)^exponent ι *
    ∏ i ∈ range k, copiesUpTo ι c r i h (turns ι)

set_option maxHeartbeats 4000000 in
lemma cycles (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q) (hk : k ≤ h) :
    Road P (@point ι _ _ (side ι r 0 0)) (@point ι _ _ (side ι r k 0))
      (allCopies ι P.c r h k * P.q^(k*turns ι))
      (turns ι * SubsetWords.length ι * ∑ i ∈ range k, tick ι P.c P.q r i h)
      (turns ι * chargeAll ι P * ∑ i ∈ range k, P.q/divisor r i h) := by
  induction k with
  | zero =>
    have hl := inhabited_mask ι (side_pos ι r 0 0)
    simpa only [allCopies,prod_range_zero,mul_one,pow_zero,zero_mul,size_mask,sum_range_zero,mul_zero]
      using trivial_road (@point ι _ _ (side ι r 0 0)) P
  | succ k ih =>
    have h₁ := within_cycle hs hq hk le_rfl
    rw [side_cycle] at h₁
    have ht := UniformLists.compose (ih (Nat.le_of_succ_le hk)) h₁
    rw [sum_range_succ,sum_range_succ]
    convert ht using 1
    · unfold allCopies
      rw [prod_range_succ,Nat.succ_mul,pow_add]
      ring
    · ring
    · ring

end
end MaskExpansion
end

section
namespace HubRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan JetHeights MaskExpansion

variable {ι I D : Type} [DecidableEq ι] [Fintype ι] {P : Budget}
  {q r k j h c C : ℕ} {t : ℤ}

set_option maxHeartbeats 4000000 in
lemma initial (hq : 2^(r+h) ∣ q) : 2^r ∣ q :=
  (pow_dvd_pow _ (Nat.le_add_right _ _)).trans hq

set_option maxHeartbeats 4000000 in
lemma losses (hq : 2^(r+h) ∣ q) :
    ∑ i ∈ range h, q / divisor r i h ≤ 4 * (q/2^r) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(r+h) by positivity)
  rw [sum_mul]
  calc
    _ = ∑ i ∈ range h, q * 2^(h - window i h) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have he : 2^(r+h) = divisor r i h * 2^(h - window i h) := by
        rw [divisor,← pow_add]
        congr 1
        unfold window
        omega
      rw [he,← mul_assoc,Nat.div_mul_cancel ((DyadicPlan.divides r hi).trans hq)]
    _ ≤ _ := by
      rw [← mul_sum]
      refine (Nat.mul_le_mul_left _ (clearance h)).trans_eq ?_
      rw [pow_add (2:ℕ) r h,mul_assoc 4 (q / 2^r),← mul_assoc (q / 2^r),Nat.div_mul_cancel (initial hq)]
      ring

def level (ι : Type) [Fintype ι] (r : ℕ) := side ι r 0 0

abbrev Alphabet (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) := Mask ι (level ι r)

def multiplier (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) :=
  allCopies ι c r h h

def count (ι : Type) [DecidableEq ι] [Fintype ι] (c r h q : ℕ) :=
  multiplier ι c r h * q^(h*turns ι)

def highFee (ι : Type) [Fintype ι] (c : ℕ) :=
  turns ι * SubsetWords.length ι * JetHeights.cycle ι c

def height (ι : Type) [Fintype ι] (c r h : ℕ) :=
  highFee ι c * (2^r)^4 * unitSize r h

def lowFee (ι : Type) [DecidableEq ι] [Fintype ι] (C : ℕ) :=
  turns ι * (SubsetWords.length ι * (mismatch ι+(C+1)+mismatch ι) + mismatch ι) * 4

def indexed (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) := @point ι _ _ (level ι r)

set_option maxHeartbeats 4000000 in
theorem outward (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q) :
    Road P (indexed ι r) (indexed ι (unitSize r h)) (count ι P.c r h P.q)
      (height ι P.c r h * P.q) (lowFee ι P.C * (P.q / 2^r)) := by
  have ht := cycles hs hq le_rfl
  have he : side ι r h 0 = level ι (unitSize r h) := by
    simp [level,side,jump,unitSize]
  rw [he] at ht
  refine increase ht ?_ ?_
  · exact (Nat.mul_le_mul_left _ (total_fee ι hs.pos h P.c P.q)).trans_eq
      (by unfold height highFee; ring)
  exact (Nat.mul_le_mul_left _ (losses hq)).trans_eq
    (by unfold lowFee chargeAll charge; ring)

def shifted (ι : Type) [DecidableEq ι] [Fintype ι] (k : ℕ) (t : ℤ) :=
  fun x : Alphabet ι k => point x * middle t

def accepted (ι : Type) [Fintype ι] (r k : ℕ) (t : ℤ) :=
  SubsetBounds.loss ι * t.natAbs * 2^r ≤ level ι k

set_option maxHeartbeats 4000000 in
lemma center (hq : 2^r ∣ P.q) (ht : accepted ι r k t) :
    Road P (indexed ι k) (shifted ι k t)
      (Fintype.card (Alphabet ι k)) 0 (mismatch ι * (P.q / 2^r)) := by
  have hn : Nonempty (Alphabet ι k) := inhabited_mask _ (side_pos ..)
  have hf : Fits (level ι k) 1 (2^r) (fun x : G ι ℤ => x * middle t) :=
    SubsetBox.shift (side_pos ..) (by rw [one_mul]; exact ht)
  exact UniformLists.extend (x:=indexed ι k) (y:=shifted ι k t)
    (same _) (same _) (matched hf hq id)

def roundFee (ι : Type) [DecidableEq ι] [Fintype ι] (C : ℕ) :=
  lowFee ι C + mismatch ι + lowFee ι C

set_option maxHeartbeats 4000000 in
lemma translated {x y : D → G ι ℤ} [Fintype D] [DecidableEq D]
    {a l : ℕ} (h : Route P x y a l) (t : ℤ) :
    Route P (fun i => x i * middle t) (fun i => y i * middle t) a l := by
  simpa only [middle_comm] using SectionRoutes.translate h (middle t)

set_option maxHeartbeats 4000000 in
theorem round_trip (hs : Start ι P r) (hq : 2^(r+h) ∣ P.q)
    (ht : accepted ι r (unitSize r h) t)
    [Fintype D] [DecidableEq D] [Nonempty D]
    (hd : count ι P.c r h P.q ∣ Fintype.card D)
    {f : D → Alphabet ι r} (hf : Uniform f) :
    Route P (indexed ι r ∘ f) (shifted ι r t ∘ f)
      (2 * height ι P.c r h * P.q) (roundFee ι P.C * (P.q/2^r)) := by
  have ho := outward hs hq
  have he := ho.dst.trans hd
  obtain ⟨g,hg⟩ := form he
  obtain ⟨ha,hb⟩ := ho.use hd f g hf hg
  have hc := ((center (initial hq) ht).use he g g hg hg).1
  have hh := concatenate (concatenate ha hc) (translated hb t)
  rw [add_zero,← two_mul,← mul_assoc] at hh
  rwa [roundFee,add_mul,add_mul]

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma bigger (hs : Start ι P r) (hk : r ≤ k) : Start ι P k :=
  let le := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  ⟨hs.pos.trans_le hk,hs.degree.trans le,hs.tolerance.trans le,hs.box.trans le,hs.corner.trans le⟩

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma at_hub (hs : Start ι P r) (h : ℕ) : Start ι P (unitSize r h) :=
  bigger hs ((Nat.le_add_right _ _).trans (big hs.pos h))

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma admitted (hs : Start ι P r) (ht : t.natAbs ≤ 2^(unitSize r h)) :
    accepted ι r (unitSize r h) t := by
  have hk : r ≤ unitSize r h := (Nat.le_add_right _ _).trans (big hs.pos h)
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  refine (Nat.mul_le_mul (Nat.mul_le_mul (hs.box.trans hv) ht) hv).trans ?_
  unfold level side jump
  rw [← pow_add,← pow_add,← pow_mul,show unitSize (unitSize r h) 0 = unitSize r h by simp [unitSize]]
  apply Nat.pow_le_pow_right (by decide)
  unfold width
  rw [add_zero,mul_add]
  omega

end
end HubRoutes
end

section
namespace CommonRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan HubRoutes IntegralArrays

variable {ι I J D : Type} [DecidableEq ι] [Fintype ι] [Fintype I] {P : Budget}
  {q r h c C : ℕ} {m : I → ℕ} {y : I → J → ℤ}

def multiple (r h : ℕ) (m : I → ℕ) :=
  2^(r+h) * ∏ i, 2^(unitSize r h + m i)

def rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :=
  count ι c r h q * ∏ i, count ι c (unitSize r h) (m i) q

def leading (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) :=
  multiplier ι c r h * ∏ i, multiplier ι c (unitSize r h) (m i)

def power (ι : Type) [Fintype ι] (h : ℕ) (m : I → ℕ) :=
  h*turns ι + ∑ i, m i*turns ι

set_option maxHeartbeats 4000000 in
lemma row_count (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :
    rows ι c r h m q = leading ι c r h m * q^power ι h m := by
  unfold rows count leading power
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
  ring

set_option maxHeartbeats 4000000 in
lemma multiple_pos (r h : ℕ) (m : I → ℕ) : 0 < multiple r h m :=
  Nat.mul_pos (pow_pos (by decide) _) (prod_pos fun _ _ => pow_pos (by decide) _)

set_option maxHeartbeats 4000000 in
lemma initial_multiple (hq : multiple r h m ∣ q) : 2^(r+h) ∣ q :=
  (Nat.dvd_mul_right ..).trans hq

set_option maxHeartbeats 4000000 in
lemma later_multiple (hq : multiple r h m ∣ q) (i : I) : 2^(unitSize r h+m i) ∣ q :=
  (dvd_prod_of_mem (fun j => 2^(unitSize r h+m j)) (mem_univ i)).trans
    ((Nat.dvd_mul_left ..).trans hq)

set_option maxHeartbeats 4000000 in
lemma rows_pos (hs : Start ι P r) (hq : multiple r h m ∣ P.q) :
    0 < rows ι P.c r h m P.q :=
  Nat.mul_pos (outward hs (initial_multiple hq)).pos
    (prod_pos fun i _ => (outward (at_hub hs h) (later_multiple hq i)).pos)

set_option maxHeartbeats 4000000 in
lemma first_rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ) :
    count ι c r h q ∣ rows ι c r h m q := Nat.dvd_mul_right ..

set_option maxHeartbeats 4000000 in
lemma later_rows (ι : Type) [DecidableEq ι] [Fintype ι] (c r h : ℕ) (m : I → ℕ) (q : ℕ)
    (i : I) : count ι c (unitSize r h) (m i) q ∣ rows ι c r h m q :=
  (dvd_prod_of_mem (fun j => count ι c (unitSize r h) (m j) q) (mem_univ i)).trans
    (Nat.dvd_mul_left ..)

def commonLoss (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) (r : ℕ) :=
  lowFee ι P.C * (P.q/2^r)
def laterLoss (ι : Type) [DecidableEq ι] [Fintype ι] (P : Budget) (k : ℕ) :=
  roundFee ι P.C * (P.q/2^k)

def Available (r h : ℕ) (m : I → ℕ) (y : I → J → ℤ) :=
  ∀ i j, (y i j).natAbs ≤ 2^unitSize (unitSize r h) (m i)

structure RouteSystem (ι D : Type) [DecidableEq ι] [Fintype ι] [Fintype D] [DecidableEq D]
    (P : Budget) (r h : ℕ) (m : I → ℕ) (y : I → J → ℤ) where
  start : D → Alphabet ι r
  hub : D → Alphabet ι (unitSize r h)
  input : Uniform start
  output : Uniform hub
  left : Matrix D D ℤ
  right : I → J → Matrix D D ℤ
  first : Good (height ι P.c r h * P.q) left
  rest : ∀ i j, Good (2 * height ι P.c (unitSize r h) (m i) * P.q) (right i j)
  common : Serves P (indexed ι r ∘ start) (indexed ι (unitSize r h) ∘ hub)
    (commonLoss ι P r) left
  later : ∀ i j, Serves P (indexed ι (unitSize r h) ∘ hub)
    (shifted ι (unitSize r h) (y i j) ∘ hub) (laterLoss ι P (unitSize r h)) (right i j)

set_option maxHeartbeats 4000000 in
theorem construct (hs : Start ι P r) (hq : multiple r h m ∣ P.q)
    (hy : Available r h m y) [Fintype D] [DecidableEq D] [Nonempty D]
    (hd : rows ι P.c r h m P.q ∣ Fintype.card D) :
    Nonempty (RouteSystem ι D P r h m y) := by
  have ho := outward hs (initial_multiple hq)
  have hd₀ := (first_rows _ _ _ _ _ _).trans hd
  obtain ⟨f,hf⟩ := form (ho.src.trans hd₀)
  obtain ⟨g,hg⟩ := form (ho.dst.trans hd₀)
  obtain ⟨A,hA,he⟩ := (ho.use hd₀ f g hf hg).1
  have hh (i : I) (j : J) :=
    round_trip (at_hub hs h) (later_multiple hq i) (admitted (at_hub hs h) (hy i j))
      ((later_rows _ _ _ _ _ _ i).trans hd) hg
  unfold Route at hh
  choose R hR hr using hh
  exact ⟨⟨f,g,hf,hg,A,R,hA,hR,he,hr⟩⟩

set_option maxHeartbeats 4000000 in
theorem finite_system (hs : Start ι P r) (hq : multiple r h m ∣ P.q)
    (hy : Available r h m y) :
    ∃ d > 0, d = leading ι P.c r h m * P.q^power ι h m ∧
      Nonempty (RouteSystem ι (Fin d) P r h m y) := by
  have hh := rows_pos hs hq
  have hn : Nonempty (Fin (rows ι P.c r h m P.q)) := ⟨⟨0,hh⟩⟩
  exact ⟨_,hh,row_count ..,construct hs hq hy (by rw [Fintype.card_fin])⟩

end
end CommonRoutes
end

section
namespace MatrixCoding
noncomputable section
open Classical Finset ArrayActions Module

variable {I J B V W K : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]

def bundle (K I B : Type) [Field K] : (I × B → K) →ₗ[K] (I → B → K) where
  toFun x i b := x (i,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat (K I B : Type) [Field K] : (I → B → K) →ₗ[K] (I × B → K) where
  toFun x i := x i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encode (f : (I → B → K) →ₗ[K] (I → V → K)) :=
  LinearMap.toMatrix' (((flat K I V).comp f).comp (bundle K I B))

set_option maxHeartbeats 4000000 in
lemma rank_le (f : (I → B → K) →ₗ[K] (I → V → K)) :
    (encode f).rank ≤ finrank K (LinearMap.range f) := by
  have he : (encode f).mulVecLin = ((flat K I V).comp f).comp (bundle K I B) := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec _ _
  rw [Matrix.rank,he]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

set_option maxHeartbeats 4000000 in
lemma product [Fintype V] [DecidableEq V] (f : (I → B → K) →ₗ[K] (I → V → K))
    (g : (I → V → K) →ₗ[K] (I → W → K)) :
    encode (g.comp f) = encode g * encode f := by
  unfold encode
  rw [← LinearMap.toMatrix'_comp]
  rfl

def stack (F : J → Matrix V B K) : Matrix (J × V) B K := Matrix.of fun p b => F p.1 p.2 b

omit [Fintype B] [DecidableEq B] in
set_option maxHeartbeats 4000000 in
lemma stack_product [Fintype V] (F : J → Matrix W V K) (G : Matrix V B K) :
    stack (fun j => F j * G) = stack F * G := rfl

set_option maxHeartbeats 4000000 in
lemma stack_bound [Fintype V] [DecidableEq V]
    (f : (I → B → K) →ₗ[K] (I → V → K))
    (g : J → (I → V → K) →ₗ[K] (I → W → K)) :
    (stack (fun j => encode ((g j).comp f))).rank ≤ finrank K (LinearMap.range f) := by
  simp_rw [product]
  rw [stack_product]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_le f)

omit [Fintype I] [Fintype B] in
set_option maxHeartbeats 4000000 in
lemma basis (j : I) (b : B) (i : I) :
    bundle K I B (Pi.single (j,b) 1) i = if i = j then Pi.single b 1 else 0 := by
  funext a
  simp only [bundle,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq]
  by_cases h : i = j <;> simp [h,Pi.single_apply]

set_option maxHeartbeats 4000000 in
lemma entries (A : Matrix I I ℤ) (s t : I → (B → K) →ₗ[K] (V → K))
    (i j : I) (v : V) (b : B) :
    encode (error A s t) (i,v) (j,b) =
      (A i j:K) * (LinearMap.toMatrix' (s j) v b - LinearMap.toMatrix' (t i) v b) := by
  change error A s t (bundle K I B (Pi.single (j,b) 1)) i v = _
  simp only [error,LinearMap.sub_apply,LinearMap.comp_apply,Pi.sub_apply,lift_eval,diag_eval,basis,
    LinearMap.toMatrix'_apply]
  simp [apply_ite,ite_apply,Finset.sum_apply,mul_sub]

set_option maxHeartbeats 4000000 in
lemma encoded_projection [Fintype V] [DecidableEq V]
    (p : (V → K) →ₗ[K] (B → K)) (s : (B → K) →ₗ[K] (V → K)) (h : Function.LeftInverse p s) :
    LinearMap.toMatrix' p * LinearMap.toMatrix' s = 1 := by
  rw [← LinearMap.toMatrix'_comp,show p.comp s = LinearMap.id from LinearMap.ext h,
    LinearMap.toMatrix'_id]

def delta (A : Matrix I I ℤ) (s t : I → Matrix V B K) : Matrix (I × V) (I × B) K :=
  Matrix.of fun i j => (A i.1 j.1:K) * (s j.1 i.2 j.2 - t i.1 i.2 j.2)

set_option maxHeartbeats 4000000 in
lemma split [Fintype V] [DecidableEq V] (A : Matrix I I ℤ) (D : J → Matrix I I ℤ)
    (s t : I → (B → K) →ₗ[K] (V → K)) (u : J → I → (B → K) →ₗ[K] (V → K)) :
    ∃ W W' : J → Matrix (I × V) (I × B) K,
      (∀ j, delta (D j*A) (fun i => LinearMap.toMatrix' (s i))
        (fun i => LinearMap.toMatrix' (u j i)) = W j + W' j) ∧
      (stack W).rank ≤ cost A s t ∧ ∀ j, (W' j).rank ≤ cost (D j) t (u j) := by
  refine ⟨fun j => encode ((lift K (V → K) (D j)).comp (error A s t)),
    fun j => encode ((error (D j) t (u j)).comp (lift K (B → K) A)),?_,
    stack_bound (error A s t) (fun j => lift K (V → K) (D j)),?_⟩
  · intro j
    have he : delta (D j*A) (fun i => LinearMap.toMatrix' (s i))
        (fun i => LinearMap.toMatrix' (u j i)) = encode (error (D j*A) s (u j)) := by
      ext ⟨i,v⟩ ⟨k,b⟩
      exact (entries _ s (u j) i k v b).symm
    rw [he,split_error (D j) A s t (u j)]
    unfold encode
    rw [LinearMap.comp_add,LinearMap.add_comp,map_add]
  intro j
  exact (rank_le _).trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

end
end MatrixCoding
end

section
namespace MatrixRoutes
noncomputable section
open Classical Finset SubsetShift SubsetBox SectionRoutes UniformLists RouteMoves
  DyadicPlan HubRoutes IntegralArrays CommonRoutes MatrixCoding SmoothSections

variable {ι I J D B V K : Type} [DecidableEq ι] [Fintype ι]
  [DecidableEq D] [Fintype D] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
  [Field K] {P : Budget}
  {r h c C : ℕ} {m : I → ℕ} {y : I → J → ℤ}

def matrix (s : RouteSystem ι D P r h m y) (i : I) (j : J) :=
  s.right i j * s.left

def amount (ι : Type) [Fintype ι] (c r h k : ℕ) :=
  2 * height ι c (unitSize r h) k + height ι c r h

set_option maxHeartbeats 4000000 in
lemma bounded (s : RouteSystem ι D P r h m y) (i : I) (j : J) :
    Good (amount ι P.c r h (m i) * P.q) (matrix s i j) := by
  rw [amount,add_mul]
  exact IntegralArrays.join (s.rest i j) s.first

set_option maxHeartbeats 4000000 in
lemma sharpen {q a b d l : ℕ} (hq : 0 < q) (h : a*q ≤ l*(q/d)*b) :
    a*d ≤ l*b := by
  apply Nat.le_of_mul_le_mul_right _ hq
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right d h).trans ?_
  calc
    _ = l*b*(q/d*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

def minus (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (r : ℕ) :=
  fun x : Alphabet ι r => LinearMap.toMatrix' (F (point x))

def plus (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (u : ℕ) (t : ℤ) :=
  fun x : Alphabet ι u => LinearMap.toMatrix' (F (point x * middle t))

omit [Fintype ι] [DecidableEq D] [DecidableEq B] [Fintype V] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
lemma cost_of {x z : D → G ι ℤ} {A : Matrix D D ℤ} {l : ℕ}
    {F : G ι ℤ → (B → K) →ₗ[K] (V → K)} (hF : Smooth P.q P.c P.C F)
    (ha : Serves P x z (l * (P.q/2^r)) A) :
    ArrayActions.cost A (F ∘ x) (F ∘ z) * 2^r ≤ l * Fintype.card (D × B) := by
  have he (w : D → G ι ℤ) : pre F 1 w = F ∘ w := by
    funext i
    simp only [pre,one_mul,Function.comp_apply]
  have hh := ha F hF 1
  rw [he,he] at hh
  rw [Fintype.card_prod]
  exact sharpen P.qpos hh

set_option maxHeartbeats 4000000 in
theorem split_bounds (s : RouteSystem ι D P r h m y)
    (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (hF : Smooth P.q P.c P.C F) (j : J) :
    ∃ E E' : I → Matrix (D × V) (D × B) K,
      (∀ i, delta (matrix s i j) (minus F r ∘ s.start)
        (plus F (unitSize r h) (y i j) ∘ s.hub) = E i + E' i) ∧
      (MatrixCoding.stack E).rank * 2^r ≤ lowFee ι P.C * Fintype.card (D × B) ∧
      ∀ i, (E' i).rank * 2^unitSize r h ≤ roundFee ι P.C * Fintype.card (D × B) := by
  obtain ⟨E,E',he,hl,hr⟩ := MatrixCoding.split s.left (fun i => s.right i j)
    (F ∘ (indexed ι r ∘ s.start)) (F ∘ (indexed ι (unitSize r h) ∘ s.hub))
    (fun i => F ∘ (shifted ι (unitSize r h) (y i j) ∘ s.hub))
  exact ⟨E,E',he,(Nat.mul_le_mul_right _ hl).trans (cost_of hF s.common),
    fun i => (Nat.mul_le_mul_right _ (hr i)).trans (cost_of hF (s.later i j))⟩

omit [Fintype D] [DecidableEq D] in
set_option maxHeartbeats 4000000 in
lemma even {f : D → I} (hf : Uniform f) (a b : I) :
    Nat.card {j // f j = a} = Nat.card {j // f j = b} := by
  obtain ⟨T,iT,nT,e,he⟩ := hf
  let w (x : I) : {j // f j = x} ≃ T := {
    toFun j := (e j.val).2
    invFun t := ⟨e.symm (x,t),by rw [← he,e.apply_symm_apply]⟩
    left_inv j := by
      apply Subtype.ext
      change e.symm (x,(e j.val).2) = j.val
      apply e.injective
      rw [e.apply_symm_apply]
      exact Prod.ext (((he j.val).trans j.property).symm) rfl
    right_inv t := by simp }
  exact Nat.card_congr ((w a).trans (w b).symm)

def sizeFactor (ι : Type) [Fintype ι] := 2 * width ι * exponent ι

set_option maxHeartbeats 4000000 in
lemma mask_count (ι : Type) [DecidableEq ι] [Fintype ι] (r : ℕ) :
    Fintype.card (Alphabet ι r) = 2^(sizeFactor ι * r) := by
  rw [size_mask,level,side,jump,unitSize,pow_zero,mul_one,add_zero,← pow_mul,← pow_mul]
  congr 1
  unfold sizeFactor
  ring

end
end MatrixRoutes
end

section
namespace PacketParameters
noncomputable section
open Classical Finset ChartIndex WittChart SectionRoutes

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  {C n t p u : ℕ} {β : ℝ}

def base (C : ℕ) := 400*(C+1)
def rate (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) := base C * slots ι
def size (ι : Type) [Fintype ι] := stepCount ι * (stepCount ι + 1)
def loss (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) := penalty ι (rate ι C)
def order (ι : Type) [Fintype ι] [DecidableEq ι] (n t : ℕ) := 2*n*(slots ι*t)
def count (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) := rate ι C * t
def limit (ι : Type) [Fintype ι] (C : ℕ) := base C * size ι
def ratio (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) :=
  aspect ι (rate ι C) (size ι)

set_option maxHeartbeats 4000000 in
lemma base_pos (C : ℕ) : 2 ≤ base C := by unfold base; omega

set_option maxHeartbeats 4000000 in
lemma size_pos (ι : Type) [Fintype ι] : 0 < size ι := by
  unfold size stepCount
  positivity

set_option maxHeartbeats 4000000 in
lemma rate_ge (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) :
    2 ≤ rate ι C :=
  (base_pos C).trans (Nat.le_mul_of_pos_right _ (slots_pos ι))

set_option maxHeartbeats 4000000 in
lemma count_ge (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) (ht : 0 < t) :
    2 ≤ count ι C t := (rate_ge ι C).trans (Nat.le_mul_of_pos_right _ ht)

def plan (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℕ) (ht : 0 < t) : Budget where
  q := count ι C t
  c := size ι
  C := loss ι C
  qpos := (by decide : 0 < 2).trans_le (count_ge ι C ht)
  cpos := size_pos ι

set_option maxHeartbeats 4000000 in
lemma allowance (ι : Type) [Fintype ι] [DecidableEq ι] (C n t : ℕ) :
    200 * (C * order ι n t) ≤ n * count ι C t := by
  unfold order count rate base
  rw [show 200 * (C * (2*n*(slots ι*t))) = n*(400*C*slots ι*t) by ring]
  gcongr
  omega

set_option maxHeartbeats 4000000 in
lemma degree (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) :
    stepCount ι * (slots ι*t + (Dim ι+1)*count ι C t) ≤ size ι * count ι C t := by
  rw [size, mul_assoc, add_mul (stepCount ι) 1, one_mul, add_comm (_ * count ι C t) (count ι C t)]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  unfold count rate
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ((by decide : 0 < 2).trans_le (base_pos C)))

set_option maxHeartbeats 4000000 in
lemma contain (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ) :
    stepCount ι * (slots ι*t) ≤ size ι * count ι C t :=
  (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (degree ι C t)

set_option maxHeartbeats 4000000 in
lemma room (hβ : β * limit ι C ≤ 1) (hu : (u:ℝ) ≤ β * n) (t : ℕ) :
    n*(slots ι*t)+u*(size ι*count ι C t) ≤ order ι n t := by
  have hl : u*limit ι C ≤ n := by
    have h : (u:ℝ)*limit ι C ≤ n :=
      calc _ ≤ β*n*limit ι C := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
           _ = (β*limit ι C)*n := by ring
           _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) hβ
    exact_mod_cast h
  rw [show u*(size ι*count ι C t) = u*limit ι C*(slots ι*t) by
    unfold limit count rate; ring, order, two_mul, add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _

set_option maxHeartbeats 4000000 in
lemma polynomial (ι : Type) [Fintype ι] [DecidableEq ι] (C t : ℕ)
    [Fact p.Prime] (hp : size ι * (count ι C t)^2 < p) :
    (large ι p (size ι * count ι C t)).card ≤ p^((1+Dim ι)*slots ι) := by
  apply (large_le _ _ _).trans
  rw [pow_mul,pow_add,pow_one]
  have hx : count ι C t ≤ (count ι C t)^2 := by nlinarith
  have hy := (Nat.mul_le_mul_left (size ι) hx).trans_lt hp
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hy) _

end
end PacketParameters
end

section
namespace PacketWitness
noncomputable section
open Classical Finset ChartIndex WittChart ChartSections SectionRoutes
  DecodingMatrices ProbeConversion SignSwitch PacketParameters
  CommonRoutes MatrixRoutes DyadicPlan
open HubRoutes (lowFee roundFee Alphabet)

variable {ι I J α b D U W L X Y : Type} [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype α] [Fintype U] [DecidableEq W] [Fintype D] [DecidableEq D]
  {C n t p r h a : ℕ} {β ζ : ℝ}
  {m : I → ℕ} {A : J → α → ℤ} {x : I → α → ℤ} {M : I → L → Matrix U W ℤ}

structure Witness (I J L X Y : Type) [Fintype J] (p : ℕ) [Fact p.Prime]
    (S : I → L → Matrix U W ℤ) (first : L) (R : I → J → Matrix D D ℤ)
    (left : D → X) (right : D → Y) (a k l r v : ℕ) (β : ℝ) where
  B : Type
  V : Type
  [finB : Fintype B]
  [finV : Fintype V]
  [decB : DecidableEq B]
  [decV : DecidableEq V]
  [posB : Nonempty B]
  [posV : Nonempty V]
  aspect : Fintype.card V ≤ a * Fintype.card B
  π : Matrix B V (ZMod p)
  F : X → Matrix V B (ZMod p)
  G : I → J → Y → Matrix V B (ZMod p)
  pre : ∀ i, π * F i = 1
  post : ∀ i j y, π * G i j y = 1
  costs : ∀ j, ∃ E E' : I → Matrix (D × V) (D × B) (ZMod p),
    (∀ i, MatrixCoding.delta (R i j) (F ∘ left) (G i j ∘ right) = E i + E' i) ∧
    (MatrixCoding.stack E).rank * 2^r ≤ k * Fintype.card (D × B) ∧
    ∀ i, (E' i).rank * 2^v ≤ l * Fintype.card (D × B)
  reads : Robust β (fun i k => castMat (ZMod p) (S i k)) first π G

instance instP52WitnessfinB : (fun {α : Sort _} (_ : α) => α) (@Witness.finB) := @Witness.finB
instance instP52WitnessfinV : (fun {α : Sort _} (_ : α) => α) (@Witness.finV) := @Witness.finV
instance instP52WitnessdecB : (fun {α : Sort _} (_ : α) => α) (@Witness.decB) := @Witness.decB
instance instP52WitnessdecV : (fun {α : Sort _} (_ : α) => α) (@Witness.decV) := @Witness.decV
instance instP52WitnessposB : (fun {α : Sort _} (_ : α) => α) (@Witness.posB) := @Witness.posB
instance instP52WitnessposV : (fun {α : Sort _} (_ : α) => α) (@Witness.posV) := @Witness.posV

set_option maxHeartbeats 4000000 in
lemma section_matrix [Fact p.Prime] (h : small ι p r ⊆ large ι p a)
    (g : SubsetShift.G ι ℤ) :
    LinearMap.toMatrix' (projectTo (ZMod p) h) *
      LinearMap.toMatrix' (family p (ZMod p) h g) = 1 := by
  rw [← LinearMap.toMatrix'_comp]
  have he : (projectTo (ZMod p) h).comp (family p (ZMod p) h g) = LinearMap.id :=
    LinearMap.ext (sections _ h)
  rw [he,LinearMap.toMatrix'_id]

set_option maxHeartbeats 4000000 in
lemma both (ι : Type) [Fintype ι] [DecidableEq ι] (p r d : ℕ)
    [Fact p.Prime] (h : stepCount ι * r ≤ d) :
    Nonempty ↥(small ι p r) ∧ Nonempty ↥(large ι p d) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (small_pos ι p r)
  exact ⟨⟨⟨x,hx⟩⟩,⟨⟨x,included h hx⟩⟩⟩

def property (ι : Type) [Fintype ι] [DecidableEq ι] (C r h p : ℕ) [Fact p.Prime]
    (β : ℝ) (S : I → L → Matrix U W ℤ) (first : L) (R : I → J → Matrix D D ℤ)
    (left : D → X) (right : D → Y) :=
  ∃ w : Witness I J L X Y p S first R left right (ratio ι C)
    (lowFee ι (loss ι C)) (roundFee ι (loss ι C)) r (unitSize r h) β,
    Fintype.card w.V ≤ p^((1+Dim ι)*slots ι)

set_option maxHeartbeats 4000000 in
lemma make [Fact p.Prime] (ht : 0 < t)
    (s : RouteSystem ι D (plan ι C ht) r h m (code A ∘ x))
    (hp : size ι * (count ι C t)^2 < p) (hβ : β * limit ι C ≤ 1) (first : L)
    (hw : CertifiedAt ι p ((Dim ι + 1)*count ι C t) (order ι (Fintype.card J) t * p^Dim ι)
      (ZMod p) (code A ∘ x) M) :
    property ι C r h p β M first (matrix s) s.start s.hub := by
  let hd := contain ι C t
  let sub := included (p:=p) hd
  let F := family p (ZMod p) sub
  have hf : SmoothSections.Smooth (plan ι C ht).q (plan ι C ht).c (plan ι C ht).C F :=
    ChartIndex.smooth (a:=rate ι C) _ ht rfl hp hd
  obtain ⟨hB,hV⟩ := both ι p _ _ hd
  have hw' := decoder sub hw first β (fun z : Alphabet ι (unitSize r h) => SubsetBox.point z)
    (degree ι C t) (fun b hb => Nat.mul_le_mul_right _ (room hβ hb t))
  refine ⟨{
    B := ↥(small ι p (slots ι*t))
    V := ↥(large ι p (size ι*count ι C t))
    posB := hB
    posV := hV
    aspect := ?_
    π := LinearMap.toMatrix' (projectTo (ZMod p) sub)
    F := minus F r
    G := fun i j => plus F (unitSize r h) (code A (x i) j)
    pre := fun _ => section_matrix sub _
    post := fun _ _ _ => section_matrix sub _
    costs := split_bounds s _ hf
    reads := hw'
  },?_⟩
  · simp only [Fintype.card_coe]
    exact ChartIndex.compare (ι:=ι) (a:=rate ι C) ht rfl
  · simp only [Fintype.card_coe]
    exact polynomial ι C t hp

open ProbeSamples

set_option maxHeartbeats 4000000 in
theorem often [Nonempty J] [Fintype b] [Fintype W] {H : I → ℝ}
    {S : I → Option b → Matrix U W ℤ} (ht : 0 < t)
    (s : RouteSystem ι D (plan ι C ht) r h m (code A ∘ x))
    (ha : Design A) (hβ : β * limit ι C ≤ 1)
    (hw : Test x H S (Dim ι) C (order ι (Fintype.card J) t) a ζ) (l : ℕ) :
    ∃ p > l, ∃ _ : Fact p.Prime,
      property ι C r h p β S none (matrix s) s.start s.hub := by
  let u := C * order ι (Fintype.card J) t
  let q := count ι C t
  obtain ⟨p,hp,hp',K,hK,hch,hi,hf⟩ :=
    hw.certificates (l + Fintype.card J + u + size ι*q^2 + RepeatedRows.hurdle A q u)
  have hP : size ι*q^2 < p := by omega
  refine ⟨p,by omega,hp',make ht s hP hβ none ?_⟩
  exact SignPolarization.polarize ι ha (count_ge ι C ht) (allowance ι C _ t)
    (by omega) (show RepeatedRows.hurdle A q u < p by omega) (show u < p by omega) hf

end
end PacketWitness
end

section
namespace PacketHeights
noncomputable section
open Classical Finset PacketParameters DyadicPlan MatrixRoutes CommonRoutes
  SignSwitch ProbeConversion
open HubRoutes (highFee height)
open Real (log exp)

variable {ι α I J D : Type} [Fintype ι] [Fintype α] [Fintype D] [DecidableEq D]
  {C r h k n t K : ℕ} {A : J → α → ℤ} {x : I → α → ℤ} {H : I → ℝ} {Z : ℝ}

set_option maxHeartbeats 4000000 in
lemma board_exists (α : Type) [Fintype α] (n : ℕ) :
    ∃ A : Fin (2^Fintype.card α*n) → α → ℤ, Design A := by
  have h : Fintype.card (Fin (2^Fintype.card α*n)) =
      Fintype.card ((α → Bool) × Fin n) := by simp
  exact ⟨_,reindex (symmetry α (Fin n)) (Fintype.equivOfCardEq h)⟩

set_option maxHeartbeats 4000000 in
lemma natural (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

set_option maxHeartbeats 4000000 in
lemma weight (ha : Design A) (j : J) (y : α → ℤ) (w : ℝ)
    (h : ∀ k, |(y k:ℝ)| ≤ exp (3*w)) (hy : log (Fintype.card α) ≤ w)
    [Nonempty α] : ((code A y j).natAbs:ℝ) ≤ exp (4*w) := by
  rw [natural,ProbeConversion.code,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _k : α, exp (3*w) := by
      refine sum_le_sum fun k _ => ?_
      rcases ha.signs j k with he|he <;> simpa [he] using h k
    _ = Fintype.card α * exp (3*w) := by simp
    _ ≤ exp w * exp (3*w) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (Real.log_le_iff_le_exp (by positivity)).mp hy
    _ = _ := by rw [← Real.exp_add]; ring_nf

set_option maxHeartbeats 4000000 in
lemma two (n : ℕ) : log ((2:ℝ)^n) = n*log 2 := Real.log_pow _ _

set_option maxHeartbeats 4000000 in
lemma scale (hk : 0 < k) {v : ℝ} (hv : (k:ℝ) ≤ v) :
    ∃ m : ℕ, v ≤ unitSize k m ∧ (unitSize k m:ℝ) ≤ 4*v := by
  have he : ∃ m : ℕ, v ≤ (unitSize k m:ℝ) := by
    obtain ⟨m,hm⟩ := exists_nat_gt v
    refine ⟨m,hm.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.lt_two_pow_self (n:=m)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (Nat.le_mul_of_pos_left _ hk))
  let m := Nat.find he
  refine ⟨m,Nat.find_spec he,?_⟩
  have hv' : 0 < v := (Nat.cast_pos.mpr hk).trans_le hv
  cases hm : m with
  | zero => simp only [unitSize,pow_zero,mul_one]; linarith
  | succ j =>
    have hj : ¬v ≤ (unitSize k j:ℝ) :=
      Nat.find_min he (show j < m by omega)
    rw [show unitSize k (j+1) = unitSize k j * 4 by unfold unitSize; rw [pow_succ,mul_assoc]]
    push_cast
    linarith

set_option maxHeartbeats 4000000 in
lemma reach {z : ℤ} {v : ℝ} (hz : (z.natAbs:ℝ) ≤ exp (4*v))
    (hk : 8*v ≤ k) : z.natAbs ≤ 2^k := by
  have hh : 1 ≤ 2*log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h : 4*v ≤ (k:ℝ)*log 2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have h' := hz.trans (Real.exp_le_exp.mpr h)
  rw [← two,Real.exp_log (by positivity)] at h'
  exact_mod_cast h'

def fee (ι : Type) [Fintype ι] (r h : ℕ) :=
  2 * (highFee ι (size ι)*(2^unitSize r h)^4) +
    highFee ι (size ι)*(2^r)^4

set_option maxHeartbeats 4000000 in
lemma pay (ι : Type) [Fintype ι] (r h k : ℕ) :
    amount ι (size ι) r h k ≤ fee ι r h * unitSize (unitSize r h) k := by
  have he : unitSize r h ≤ unitSize (unitSize r h) k :=
    Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  unfold amount height fee
  rw [add_mul,mul_assoc 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

def budget (ι : Type) [Fintype ι] (C r h : ℕ) :=
  64 * fee ι r h * base C

def floor (α : Type) [Fintype α] (K r h : ℕ) :=
  (K:ℝ) * (1 + log (Fintype.card α) + unitSize r h)

set_option maxHeartbeats 4000000 in
lemma floor_pos (α : Type) [Fintype α] (hk : 0 < K) (r h : ℕ) :
    0 < floor α K r h := by
  have := Real.log_natCast_nonneg (Fintype.card α)
  unfold floor
  positivity

set_option maxHeartbeats 4000000 in
theorem prepare [Nonempty α] (ι : Type) [Fintype ι] 
    (hr : 0 < r) (hk : 0 < K) (ha : Design A)
    (hf : ∀ i, floor α K r h ≤ H i)
    (hx : ∀ i j, |(x i j:ℝ)| ≤ exp (3*(H i/K))) :
    ∃ m : I → ℕ, Available r h m (code A ∘ x) ∧
      ∀ i, (amount ι (size ι) r h (m i):ℝ) ≤ (fee ι r h:ℝ)*(32*(H i/K)) := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hl := Real.log_natCast_nonneg (Fintype.card α)
  have he (i) : 1 + log (Fintype.card α) + unitSize r h ≤ H i/K := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact hf i
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (fun i : I =>
    scale (show 0 < unitSize r h from Nat.mul_pos hr (pow_pos (by decide) _))
      (v:=8*(H i/K)) (by linarith [he i, Nat.cast_nonneg (α:=ℝ) (unitSize r h)]))
  refine ⟨m,fun i j => reach (weight ha j _ _ (hx i) ?_) (hm i).1,fun i => ?_⟩
  · linarith [he i, Nat.cast_nonneg (α:=ℝ) (unitSize r h)]
  refine le_trans (Nat.cast_le.mpr (pay ι r h (m i))) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [(hm i).2]) (Nat.cast_nonneg _)

variable [DecidableEq ι]

set_option maxHeartbeats 4000000 in
lemma exact_fee {v : ℝ} {l : ℕ} (hk : 0 < K) (hn : 0 < n) (hv : 0 ≤ v)
    (hb : (budget ι C r h:ℝ) ≤ Z*K)
    (hl : (l:ℝ) ≤ (fee ι r h:ℝ)*(32*(v/K))) :
    ((l * count ι C t:ℕ):ℝ) ≤ Z * (order ι n t * v)/(4*n) := by
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans ?_
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold budget at hb
  unfold count rate order
  push_cast at hb ⊢
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ v*(ChartIndex.slots ι:ℝ)*(t:ℝ) by positivity)]

set_option maxHeartbeats 4000000 in
lemma entry {R : Matrix D D ℤ} {l : ℕ} (ha : IntegralArrays.Good l R)
    (i j : D) : |(R i j:ℝ)| ≤ exp l := by
  have he := (single_le_sum (f:=fun j => (R i j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (ha.height i)
  rw [← natural]
  have h : ((R i j).natAbs:ℝ) ≤ 2^l := by exact_mod_cast he
  refine h.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [two]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

end
end PacketHeights
end

section
namespace ProbeRank
noncomputable section
open Classical Finset ProbeSamples TaylorProbes WittEvaluation
open IntegralExpressions JetBounds PivotEnergy

variable {I R D L β α K : Type} [Fintype R] [Fintype D] [Field K]
variable {s J A C p n : ℕ} [Fact p.Prime] {ζ : ℝ} {H : I → ℝ}
variable {x : I → α → ℤ}

omit [Fintype D] in
set_option maxHeartbeats 4000000 in
lemma left_inverse {M : I → L → Matrix R D ℤ} [DecidableEq D]
    (h : Certified x M s J C p K) (i : I) (l : L) :
    ∃ G : Matrix D R K, G * (M i l).map (fun z => (z:K)) = 1 := by
  choose w hw hg he using h i
  let E := run (RingHom.id K) (pointZ p s K (x i))
  refine ⟨Matrix.of fun r a => E (w r a),?_⟩
  ext r q
  have hq := High.vanish (he r l q) (by positivity)
  rw [map_sub,sub_eq_zero] at hq
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [response,map_sum,map_mul,map_intCast,apply_ite E,map_one,map_zero,Matrix.map_apply,
    Matrix.of_apply,E] using hq

set_option maxHeartbeats 4000000 in
lemma dimensions {M : I → L → Matrix R D ℤ} (h : Certified x M s J C p K)
    (i : I) (l : L) : Fintype.card D ≤ Fintype.card R := by
  obtain ⟨G,hG⟩ := left_inverse h i l
  have e := Matrix.rank_mul_le_right G ((M i l).map (fun z => (z:K)))
  rw [hG,Matrix.rank_one] at e
  exact e.trans (Matrix.rank_le_card_height _)

variable [Fintype β] [Fintype α] {M : I → Option β → Matrix R D ℤ}
set_option maxHeartbeats 4000000 in
lemma size (h : Test x H M s C J A ζ) (i : I) : Fintype.card D ≤ Fintype.card R := by
  obtain ⟨p,_,hp,K,hK,_,_,he⟩ := h.certificates 0
  exact dimensions he i none

set_option maxHeartbeats 4000000 in
lemma more (h : Test x H M s C J A ζ) (i : I) (hH : 0 < H i) (hz : 0 < ζ) (hJ : 0 < J) :
    Nonempty β := by
  by_contra! he
  obtain ⟨e,g,_,_,hs⟩ := h.factors i
  have h0 : univ.lcm g = 1 := by simp
  rw [h0,Nat.cast_one,Real.log_one,mul_zero] at hs
  exact (not_le.mpr (by positivity)) hs

end
end ProbeRank
end
