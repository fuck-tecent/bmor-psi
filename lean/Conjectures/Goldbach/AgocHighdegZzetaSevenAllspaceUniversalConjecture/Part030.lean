import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part017
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part012
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part028
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part019
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024

-- Blend
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Sift

variable {Ω : Type*} (T : Ideal O → Ω → Prop)
  {A B : Finset (Ideal O)} {f g : Ω → ℝ} {b c L M : ℝ}

def alive (A : Finset (Ideal O)) (x : Ω) : ℝ :=
  if ∀ P ∈ A, ¬ T P x then 1 else 0

lemma alive_empty (x : Ω) : alive T ∅ x = 1 := by simp [alive]

lemma alive_union (A B : Finset (Ideal O)) (x : Ω) :
    alive T (A ∪ B) x = alive T A x * alive T B x := by
  simp only [alive,mem_union,or_imp,forall_and]
  split_ifs <;> norm_num <;> tauto

inductive Blend (A : Finset (Ideal O)) : (Ω → ℝ) → ℝ → ℝ → Prop
  | base (s : Finset (Ideal O)) (hs : s ⊆ A) : Blend A (alive T s) (primeDensity s) 1
  | add {f g : Ω → ℝ} {b c L M : ℝ} (h : Blend A f b L) (k : Blend A g c M) :
    Blend A (fun x => f x+g x) (b+c) (L+M)
  | scale {f : Ω → ℝ} {b L : ℝ} (a : ℝ) (h : Blend A f b L) :
    Blend A (fun x => a * f x) (a*b) (|a| * L)
  | mono {f : Ω → ℝ} {b L M : ℝ} (h : Blend A f b L) (hm : L ≤ M) : Blend A f b M

variable {T}

lemma Blend.one (T : Ideal O → Ω → Prop) (A : Finset (Ideal O)) :
    Blend T A (fun _ => 1) 1 1 := by
  simpa [funext (alive_empty T),primeDensity] using Blend.base (T:=T) ∅ (empty_subset A)

lemma Blend.nn (h : Blend T A f b L) : 0 ≤ L := by
  induction h with
  | base => norm_num
  | add _ _ ih ik => exact add_nonneg ih ik
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ h ih => exact ih.trans h

lemma Blend.subset (h : Blend T A f b L) (hab : A ⊆ B) : Blend T B f b L := by
  induction h with
  | base s hs => exact .base s (hs.trans hab)
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => exact .scale a ih
  | mono _ hm ih => exact ih.mono hm

lemma Blend.left (h : Blend T B f b L) (s : Finset (Ideal O)) (hs : s ⊆ A)
    (hd : Disjoint A B) :
    Blend T (A ∪ B) (fun x => alive T s x * f x) (primeDensity s*b) L := by
  induction h with
  | base t ht =>
    have hh := Blend.base (T:=T) (s ∪ t) (union_subset_union hs ht)
    have he : primeDensity (s ∪ t) = primeDensity s * primeDensity t :=
      prod_union (Disjoint.mono hs ht hd)
    simpa only [funext (alive_union T s t),he] using hh
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | scale a _ ih =>
    simpa only [mul_left_comm a] using Blend.scale a ih
  | mono _ hm ih => exact ih.mono hm

lemma Blend.mul (h : Blend T A f b L) (k : Blend T B g c M) (hd : Disjoint A B) :
    Blend T (A ∪ B) (fun x => f x*g x) (b*c) (L*M) := by
  induction h with
  | base s hs => rw [one_mul]; exact k.left s hs hd
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | scale a _ ih => simpa only [mul_assoc] using Blend.scale a ih
  | mono _ hm ih => exact ih.mono (mul_le_mul_of_nonneg_right hm k.nn)

def hits (T : Ideal O → Ω → Prop) (A : Finset (Ideal O)) (x : Ω) :=
  (A.filter fun P => T P x).card

def thin (A : Finset (Ideal O)) (d : ℝ) :=
  ∏ P ∈ A, (1-d*(1/(Ideal.absNorm P:ℝ)))

lemma blend_thin (T : Ideal O → Ω → Prop) (A : Finset (Ideal O))
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    Blend T A (fun x => (1-d)^hits T A x) (thin A d) 1 := by
  induction A using Finset.induction_on with
  | empty => simpa [hits,thin] using Blend.one T ∅
  | insert P A hp ih =>
    have ha := Blend.add (Blend.scale (1-d) (Blend.one T {P}))
      (Blend.scale d (Blend.base (T:=T) {P} (Subset.refl _)))
    have hb := ha.mul ih (disjoint_singleton_left.mpr hp)
    rw [singleton_union,abs_of_nonneg hd,abs_of_nonneg (sub_nonneg.mpr hd'),
      mul_one,mul_one,mul_one,sub_add_cancel] at hb
    have he : thin (insert P A) d = ((1-d)+d*primeDensity {P})*thin A d := by
      simp only [thin,prod_insert hp,primeDensity,prod_singleton]
      ring
    rw [he]
    convert hb using 1
    funext x
    by_cases h : T P x
    · simp [hits,h,filter_insert,hp,alive,pow_succ',sub_eq_add_neg]
    · simp [hits,h,filter_insert,alive]


variable [Fintype Ω] {w : Ω → ℝ} {E : ℝ}

def score (w f : Ω → ℝ) := ∑ x, f x*w x

lemma score_add (w f g : Ω → ℝ) : score w (fun x => f x+g x) = score w f+score w g := by
  simp [score,add_mul,sum_add_distrib]

lemma score_scale (w f : Ω → ℝ) (a : ℝ) :
    score w (fun x => a*f x) = a*score w f := by
  simp [score,mul_assoc,mul_sum]

lemma Blend.eval (h : Blend T B g c M) (hE : 0 ≤ E)
    (he : ∀ s ⊆ B, |score w (alive T s) - primeDensity s * score w (fun _ => 1)| ≤ E) :
    |score w g - c * score w (fun _ => 1)| ≤ M*E := by
  induction h with
  | base s hs => simpa using he s hs
  | @add f g b c L M h k ih ik =>
    rw [score_add,add_mul,add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih ik)
  | scale a _ ih =>
    rw [score_scale,mul_assoc a,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg a)
  | mono _ hm ih => exact ih.trans (mul_le_mul_of_nonneg_right hm hE)

lemma Blend.test (h : Blend T A f b L) (k : Blend T B g c M) (hE : 0 ≤ E)
    (he : ∀ s ⊆ A, ∀ t ⊆ B,
      |score w (fun x => alive T s x * alive T t x) -
        primeDensity t * score w (alive T s)| ≤ E) :
    |score w (fun x => f x * g x) - c * score w f| ≤ L*(M*E) := by
  induction h with
  | base s hs =>
    rw [one_mul]
    have hh := k.eval (w:=fun x => alive T s x*w x) hE (fun t ht => by
      simpa only [score,one_mul,mul_assoc,mul_left_comm (alive T t _)] using he s hs t ht)
    simpa only [score,one_mul,mul_assoc,mul_left_comm (alive T s _)] using hh
  | add _ _ ih ik =>
    simp only [add_mul,score_add,mul_add]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih ik)
  | scale a _ ih =>
    simp only [mul_assoc,score_scale]
    rw [mul_left_comm c a,← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg a)
  | mono _ hm ih => exact ih.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg k.nn hE))


end Sift

end Aux
end
end Seven
end

-- PreLayers
section
open Finset Filter Real NumberField CMGold
open scoped Classical
namespace Seven
noncomputable section
namespace Aux

def stepLog (i : ℕ) : ℝ := exp (10000 * log 2) ^ i

lemma stepLog_pow (i : ℕ) : stepLog i = ((2:ℝ)^i)^10000 := by
  have h (n : ℕ) : exp (n * log 2) = (2:ℝ)^n := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [stepLog,show exp (10000 * log 2) = (2:ℝ)^10000 from h 10000,
    ← pow_mul,← pow_mul,mul_comm]

def stepMass (J : Finset (Ideal O)) : ℝ := ∑ P ∈ J, 1/(Ideal.absNorm P:ℝ)
def stepBand (J : Finset (Ideal O)) (i : ℕ) :=
  J.filter fun P => stepLog i ≤ log (Ideal.absNorm P) ∧ log (Ideal.absNorm P) < stepLog (i+1)

lemma stepLog_pos (i : ℕ) : 0 < stepLog i := by unfold stepLog; positivity
lemma stepLog_mono : Monotone stepLog := by
  intro i j h
  rw [stepLog_pow,stepLog_pow]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h) _
lemma stepLog_grow (i : ℕ) : 8*stepLog i ≤ stepLog (i+1) := by
  rw [stepLog_pow,stepLog_pow,pow_succ' (2:ℝ) i,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide : 3 ≤ 10000)))
    (by positivity)

lemma stepMass_nn (J : Finset (Ideal O)) : 0 ≤ stepMass J := sum_nonneg fun _ _ => by positivity

lemma stepBand_mem {J : Finset (Ideal O)} {P : Ideal O} {i : ℕ} :
    P ∈ stepBand J i ↔ P ∈ J ∧ stepLog i ≤ log (Ideal.absNorm P) ∧
      log (Ideal.absNorm P) < stepLog (i+1) := mem_filter

variable {J I : Finset (Ideal O)} {k l m i : ℕ} {C u : ℝ}

lemma stepMass_mono (h : I ⊆ J) : stepMass I ≤ stepMass J :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private def cells (J : Finset (Ideal O)) (f : Ideal O → ℕ) (i : ℕ) :=
  J.filter fun P => f P = i

private lemma cells_total (f : Ideal O → ℕ) (hf : ∀ P ∈ J,f P < k) :
    ∑ i ∈ range k,stepMass (cells J f i) = stepMass J := by
  simp only [stepMass,cells,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun P hP => by rw [sum_ite_eq,ite_eq_left (mem_range.mpr (hf _ hP))]

private lemma fill (hk : 0 < k) (hu : 0 < u) (hJ : stepMass J ≤ k*u)
    (hp : ∀ P ∈ J,1/(Ideal.absNorm P:ℝ) ≤ u) :
    ∃ f : Ideal O → ℕ, (∀ P ∈ J,f P < k) ∧ ∀ i < k,stepMass (cells J f i) ≤ 2*u := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,by simp,fun i _ => ?_⟩
    simp only [stepMass,cells,filter_empty,sum_empty]
    positivity
  | @insert P J hP ih =>
    obtain ⟨f,hf,hb⟩ := ih ((stepMass_mono (subset_insert P J)).trans hJ)
      (fun _ h => hp _ (mem_insert_of_mem h))
    have hh : ∃ i < k,stepMass (cells J f i) ≤ u := by
      by_contra! hn
      have h₁ := sum_lt_sum_of_nonempty (show (range k).Nonempty from ⟨0,mem_range.mpr hk⟩)
        (fun i hi => hn i (mem_range.mp hi))
      rw [cells_total f hf,sum_const,card_range,nsmul_eq_mul] at h₁
      exact h₁.not_ge ((stepMass_mono (subset_insert P J)).trans hJ)
    obtain ⟨j,hj,hm⟩ := hh
    let g : Ideal O → ℕ := Function.update f P j
    refine ⟨g,?_,?_⟩
    · intro Q hQ
      rcases mem_insert.mp hQ with rfl|hQ
      · simpa [g] using hj
      · simpa [g,show Q ≠ P from ne_of_mem_of_not_mem hQ hP] using hf _ hQ
    intro i hi
    have he : J.filter (fun Q => g Q=i) = cells J f i :=
      filter_congr fun Q hQ => by rw [show g Q = f Q from
        Function.update_of_ne (ne_of_mem_of_not_mem hQ hP) _ _]
    have h₁ := hp P (mem_insert_self P J)
    unfold cells
    rw [filter_insert,he,show g P = j from Function.update_self _ _ _]
    split
    · next hj' =>
      subst i
      have hn : P ∉ cells J f j := fun h => hP (mem_filter.mp h).1
      rw [stepMass,sum_insert hn]
      unfold stepMass at hm
      linarith
    · exact hb _ hi

private lemma buckets (hk : 0 < k) (hu : 0 < u) (hJ : stepMass J ≤ k*u)
    (hp : ∀ P ∈ J,1/(Ideal.absNorm P:ℝ) ≤ u) :
    ∃ A : ℕ → Finset (Ideal O), (range k).biUnion A = J ∧
      (↑(range k):Set ℕ).PairwiseDisjoint A ∧
      (∀ i < k, stepMass (A i) ≤ 2*u ∧ A i ⊆ J) ∧
      (∑ i ∈ range k,stepMass (A i)^2) ≤ (2*u)*stepMass J := by
  obtain ⟨f,hf,hb⟩ := fill hk hu hJ hp
  refine ⟨cells J f,?_,?_,fun i hi => ⟨hb i hi,filter_subset _ J⟩,?_⟩
  · ext P
    exact ⟨fun h => by obtain ⟨i,_,h⟩ := mem_biUnion.mp h; exact (mem_filter.mp h).1,
      fun h => mem_biUnion.mpr ⟨f P,mem_range.mpr (hf _ h),mem_filter.mpr ⟨h,rfl⟩⟩⟩
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ ha hb =>
      hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · conv_rhs => rw [← cells_total f hf,Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb _ (mem_range.mp hi)) (stepMass_nn _)

private def splice {α : Type*} (k : ℕ) (f g : ℕ → α) (i : ℕ) :=
  if i < k then f i else g (i-k)

private lemma splice_left {α : Type*} (f g : ℕ → α) {i : ℕ} (hi : i < k) :
    splice k f g i = f i := ite_eq_left hi

private lemma splice_right {α : Type*} (f g : ℕ → α) (k i : ℕ) :
    splice k f g (k+i) = g i := by simp [splice]

private lemma splice_union (f g : ℕ → Finset (Ideal O)) (k l : ℕ) :
    (range (k+l)).biUnion (splice k f g) = (range k).biUnion f ∪ (range l).biUnion g := by
  ext P
  simp only [mem_biUnion,mem_range,mem_union]
  constructor
  · rintro ⟨i,hi,hP⟩
    by_cases he : i < k
    · exact Or.inl ⟨i,he,by rwa [splice_left _ _ he] at hP⟩
    · exact Or.inr ⟨i-k,by omega,by rwa [splice,ite_eq_right he] at hP⟩
  · rintro (⟨i,hi,hP⟩|⟨i,hi,hP⟩)
    · exact ⟨i,by omega,by rwa [splice_left _ _ hi]⟩
    · exact ⟨k+i,by omega,by rwa [splice_right]⟩

private lemma splice_cost {α : Type*} (f g : ℕ → α) (k l : ℕ) (w : α → ℝ) :
    (∑ i ∈ range (k+l),w (splice k f g i)) =
      (∑ i ∈ range k,w (f i)) + ∑ i ∈ range l,w (g i) := by
  rw [sum_range_add]
  simp only [splice_right]
  congr 1
  exact sum_congr rfl fun i hi => by rw [splice_left f g (mem_range.mp hi)]

private lemma splice_pair (f g : ℕ → Finset (Ideal O)) (k l : ℕ)
    (hf : (↑(range k):Set ℕ).PairwiseDisjoint f) (hg : (↑(range l):Set ℕ).PairwiseDisjoint g)
    (h : ∀ i<k,∀ j<l,Disjoint (f i) (g j)) :
    (↑(range (k+l)):Set ℕ).PairwiseDisjoint (splice k f g) := by
  intro i hi j hj hij
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  change Disjoint (splice k f g i) (splice k f g j)
  unfold splice
  split_ifs with hei hej hej
  · exact hf (mem_range.mpr hei) (mem_range.mpr hej) hij
  · exact h _ hei _ (by omega)
  · exact (h _ hej _ (by omega)).symm
  · exact hg (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)

private lemma splice_mono (f : ℕ → ℕ) (k l m : ℕ)
    (hf : MonotoneOn f (↑(range k):Set ℕ)) (h : ∀ i<k,f i < m) :
    MonotoneOn (splice k f (fun _ => m)) (↑(range (k+l)):Set ℕ) := by
  intro i _ j _ hij
  unfold splice
  split_ifs with hei hej hej
  · exact hf (mem_range.mpr hei) (mem_range.mpr hej) hij
  · exact (h _ hei).le
  · omega
  · exact le_rfl

private def width (i m : ℕ) := min i (m-1-i)+1
private def slots (a i m : ℕ) := a*(width i m)^2
private def room (i m : ℕ) := 1/(8*(width i m:ℝ)^2)

private lemma width_pos (i m : ℕ) : 0 < width i m := Nat.succ_pos _
private lemma room_pos (i m : ℕ) : 0 < room i m := by
  have := width_pos i m
  unfold room
  positivity

private lemma room_le (i m : ℕ) : 2*room i m ≤ 1/4 := by
  have hh : 1 ≤ (width i m:ℝ) := Nat.one_le_cast.mpr (width_pos i m)
  unfold room
  field_simp
  linarith only [one_le_pow₀ (n:=2) hh]

private lemma room_cover {a : ℕ} (ha : 8*C ≤ a) (i m : ℕ) :
    C ≤ (slots a i m:ℝ)*room i m := by
  have := width_pos i m
  unfold slots room
  push_cast
  field_simp
  linarith

private lemma stepLog_big (i : ℕ) : (2:ℝ)^i ≤ stepLog i := by
  rw [stepLog_pow]
  exact le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by decide : 10000 ≠ 0)



private lemma slot_bounds (a : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ m : ℕ, 2*slots a i m ≤ 2^i ∧
      ∀ J : Finset (Ideal O),∀ P ∈ stepBand J i,1/(Ideal.absNorm P:ℝ) ≤ room i m := by
  let b := max a 8
  have hb : 8 ≤ b := le_max_right _ _
  have hb' : 0 < b := by omega
  have hv := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  filter_upwards [hv.eventually (gt_mem_nhds (show (0:ℝ)<1/(8*b:ℝ) by positivity)),
    eventually_ge_atTop 1] with i hi hi' m
  have hh : (i:ℝ)^2/(2:ℝ)^i < 1/(8*b:ℝ) := hi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have hh' : i^2*(8*b) < (1:ℕ)*2^i := by exact_mod_cast hh
  have hd : width i m ≤ 2*i := by unfold width; omega
  have hu : 2*slots b i m ≤ 2^i := by
    have h₁ := Nat.mul_le_mul_left (2*b) (Nat.pow_le_pow_left hd 2)
    unfold slots
    rw [← mul_assoc]
    exact h₁.trans (by rw [one_mul] at hh'; exact le_trans (le_of_eq (by ring)) hh'.le)
  constructor
  · exact le_trans (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ (le_max_left a 8))) hu
  intro J P hp
  have h₁ := (stepBand_mem.mp hp).2.1
  have hn : 0 < (Ideal.absNorm P:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at h₁
    exact lt_irrefl (0:ℝ) (lt_of_lt_of_le (stepLog_pos i) h₁)
  refine one_div_le_one_div_of_le (by have := width_pos i m; positivity)
    (le_trans ?_ ((Real.le_log_iff_exp_le hn).mp h₁))
  have h₂ : (8:ℝ)*(width i m:ℝ)^2 ≤ (2:ℝ)^i := by
    have hx : 8*(width i m)^2 ≤ 2^i :=
      (Nat.mul_le_mul_right _ hb).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hu)
    exact_mod_cast hx
  exact h₂.trans ((stepLog_big i).trans (by linarith only [Real.add_one_le_exp (stepLog i)]))

private def fund (i m : ℕ) : ℝ := (1-1/((i:ℝ)+1))+1/((m:ℝ)-i+1)
private def pay (a i m : ℕ) : ℝ := 8*(a:ℝ)*((m:ℝ)-i+1)^2*stepLog i

private lemma fund_nn (hi : i ≤ m) : 0 ≤ fund i m := by
  have hx : (1:ℝ) ≤ i+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hy : (0:ℝ) ≤ m-i := sub_nonneg.mpr (by exact_mod_cast hi)
  exact add_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le one_pos hx |>.trans
    (by norm_num))) (by positivity)

private lemma fund_step (hi : i < m) : 2*room i m ≤ fund (i+1) m - fund i m := by
  have hh (x : ℝ) (hx : 1 ≤ x) : 2*(1/(8*x^2)) ≤ 1/x - 1/(x+1) := by
    have h : 0 < x := by linarith
    field_simp
    linarith
  have hx : (1:ℝ) ≤ i+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hy : (1:ℝ) ≤ m-i := by
    have h : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    linarith
  have h₁ := hh _ hx
  have h₂ := hh _ hy
  rw [fund,fund,Nat.cast_add,Nat.cast_one,show (m:ℝ)-(i+1)+1=(m:ℝ)-i by ring]
  have h₃ : 0 ≤ 2*(1/(8*((i:ℝ)+1)^2)) := by positivity
  have h₄ : 0 ≤ 2*(1/(8*((m:ℝ)-i)^2)) := by positivity
  unfold room
  rcases min_choice i (m-1-i) with h|h
  · rw [show width i m = i+1 by unfold width; rw [h],Nat.cast_add,Nat.cast_one]
    linarith only [h₁,h₂,h₄]
  · rw [show width i m = m-i by unfold width; omega,Nat.cast_sub hi.le]
    linarith only [h₁,h₂,h₃]

private lemma pay_step (a : ℕ) (hi : i < m) :
    pay a i m + (slots a i m:ℝ)*(4*stepLog (i+1)) ≤ pay a (i+1) m := by
  have hh (d w x y : ℝ) (hd : 1 ≤ d) (hw : 0 ≤ w) (hw' : w ≤ d)
      (hx : 0 ≤ x) (hy : 8*x ≤ y) :
      8*(a:ℝ)*(d+1)^2*x + a*w^2*(4*y) ≤ 8*a*d^2*y := by
    have h₁ : (d+1)^2 ≤ 4*d^2 := by nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ hx
    have h₃ := mul_le_mul_of_nonneg_left hy (sq_nonneg d)
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hw' 2) (show 0≤y by linarith)
    have h₅ : 8*(d+1)^2*x + w^2*(4*y) ≤ 8*d^2*y := by linarith only [h₂,h₃,h₄]
    convert mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) a) using 1 <;> ring
  rw [pay,pay,slots,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    show (m:ℝ)-(i+1)+1=(m:ℝ)-i by ring]
  apply hh _ _ _ _ _ (by positivity) _ (stepLog_pos i).le (stepLog_grow i)
  · have h : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    linarith only [h]
  · rw [← Nat.cast_sub hi.le]
    exact_mod_cast (show width i m ≤ m-i by unfold width; omega)

private def early (J : Finset (Ideal O)) (i : ℕ) :=
  J.filter fun P => log (Ideal.absNorm P) < stepLog i

private lemma early_succ (J : Finset (Ideal O)) (i : ℕ) :
    early J i ∪ stepBand J i = early J (i+1) := by
  ext P
  simp only [early,stepBand,mem_filter,mem_union]
  constructor
  · rintro (⟨h,h'⟩|⟨h,_,h'⟩)
    · exact ⟨h,lt_of_lt_of_le h' (stepLog_mono (Nat.le_succ _))⟩
    · exact ⟨h,h'⟩
  · rintro ⟨h,h'⟩
    exact (lt_or_ge (log (Ideal.absNorm P:ℝ)) (stepLog i)).imp (fun h₁ => ⟨h,h₁⟩)
      fun h₁ => ⟨h,h₁,h'⟩

private structure Packed (J : Finset (Ideal O)) (C : ℝ) (a l i m : ℕ) where
  k : ℕ
  A : ℕ → Finset (Ideal O)
  ν : ℕ → ℕ
  union_eq : (range k).biUnion A = early J i
  pair : (↑(range k):Set ℕ).PairwiseDisjoint A
  mono : MonotoneOn ν (↑(range k):Set ℕ)
  prop : ∀ j < k, ν j ∈ Ico l i ∧ j+1 ≤ 2^(ν j) ∧ stepMass (A j) ≤ 1/4 ∧ A j ⊆ stepBand J (ν j)
  squares : (∑ j ∈ range k,stepMass (A j)^2) ≤ C*fund i m
  cost : (∑ j ∈ range k,4*stepLog (ν j+1)) ≤ pay a i m
  length : 2*k ≤ 2^i

private lemma packed_zero (a : ℕ) (hC : 0 < C) (hl : l ≤ m)
    (hJ : ∀ P ∈ J, stepLog l ≤ log (Ideal.absNorm P)) :
    Nonempty (Packed J C a l l m) := by
  refine ⟨⟨0,fun _ => ∅,fun _ => 0,?_,?_,?_,?_,?_,?_,Nat.zero_le _⟩⟩
  · ext P
    simp only [range_zero,biUnion_empty,notMem_empty,early,mem_filter,false_iff]
    exact fun h => (hJ P h.1).not_gt h.2
  · intro u hu
    exact (Nat.not_lt_zero u (mem_range.mp hu)).elim
  · intro u hu
    exact (Nat.not_lt_zero u (mem_range.mp hu)).elim
  · exact fun u hu => (Nat.not_lt_zero u hu).elim
  · rw [range_zero,sum_empty]
    exact mul_nonneg hC.le (fund_nn hl)
  · rw [range_zero,sum_empty,pay]
    exact mul_nonneg (by positivity) (stepLog_pos _).le

private lemma packed_step {a : ℕ} (hC : 0 < C) (ha : 8*C ≤ a) (hl : l ≤ i) (hi : i < m)
    (hB : stepMass (stepBand J i) ≤ C) (hs : 2*slots a i m ≤ 2^i)
    (hp : ∀ P ∈ stepBand J i,1/(Ideal.absNorm P:ℝ) ≤ room i m)
    (p : Packed J C a l i m) : Nonempty (Packed J C a l (i+1) m) := by
  have ha' : 0 < a := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) ha)
  have hb : 0 < slots a i m := Nat.mul_pos ha' (pow_pos (width_pos i m) _)
  obtain ⟨f,hf,hdis,hsize,hsq⟩ :=
    buckets hb (room_pos i m) (hB.trans (room_cover ha i m)) hp
  have hlen : p.k+slots a i m ≤ 2^i := by have := p.length; omega
  refine ⟨⟨p.k+slots a i m,splice p.k p.A f,splice p.k p.ν (fun _ => i),
    ?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [splice_union,p.union_eq,hf,early_succ]
  · apply splice_pair _ _ _ _ p.pair hdis
    intro u hu v hv
    apply disjoint_left.mpr
    intro P hP hQ
    have h₁ := (stepBand_mem.mp ((p.prop u hu).2.2.2 hP)).2.2
    have h₂ := (stepBand_mem.mp ((hsize v hv).2 hQ)).2.1
    have h₃ := (mem_Ico.mp (p.prop u hu).1).2
    exact h₂.not_gt (lt_of_lt_of_le h₁ (stepLog_mono h₃))
  · exact splice_mono _ _ _ _ p.mono (fun u hu => (mem_Ico.mp (p.prop u hu).1).2)
  · intro u hu
    by_cases h : u < p.k
    · rw [splice_left _ _ h,splice_left _ _ h]
      obtain ⟨h₁,h₂⟩ := p.prop u h
      exact ⟨mem_Ico.mpr ⟨(mem_Ico.mp h₁).1,Nat.lt_succ_of_lt (mem_Ico.mp h₁).2⟩,h₂⟩
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [splice_right,splice_right]
      obtain ⟨h₁,h₂⟩ := hsize v (by omega)
      exact ⟨mem_Ico.mpr ⟨hl,Nat.lt_succ_self _⟩,hu.trans_le hlen,h₁.trans (room_le _ _),h₂⟩
  · rw [splice_cost p.A f p.k (slots a i m) (fun s => stepMass s ^ 2)]
    refine (add_le_add p.squares (hsq.trans (mul_le_mul_of_nonneg_left hB
      (mul_nonneg (by norm_num) (room_pos _ _).le)))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (fund_step hi) hC.le]
  · rw [splice_cost p.ν (fun _ => i) p.k (slots a i m) (fun s => 4*stepLog (s+1)),
      sum_const,card_range,nsmul_eq_mul]
    exact (add_le_add_left p.cost _).trans (pay_step a hi)
  · rw [pow_succ]
    omega

theorem step_pack {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ l : ℕ in atTop, ∀ m ≥ l, ∀ J : Finset (Ideal O),
    (∀ P ∈ J,stepLog l ≤ log (Ideal.absNorm P) ∧ log (Ideal.absNorm P) < stepLog m) →
    (∀ i ∈ Ico l m,stepMass (stepBand J i) ≤ C) →
    ∃ (k : ℕ) (A : ℕ → Finset (Ideal O)) (ν : ℕ → ℕ),
      (range k).biUnion A = J ∧ (↑(range k):Set ℕ).PairwiseDisjoint A ∧
      MonotoneOn ν (↑(range k):Set ℕ) ∧
      (∀ j < k, ν j ∈ Ico l m ∧ j+1 ≤ 2^(ν j) ∧ stepMass (A j) ≤ 1/4 ∧
        A j ⊆ stepBand J (ν j)) ∧
      (∑ j ∈ range k,stepMass (A j)^2) ≤ D ∧
      (∑ j ∈ range k,4*stepLog (ν j+1)) ≤ D*stepLog m := by
  obtain ⟨a,ha⟩ := exists_nat_gt (8*C)
  refine ⟨2*C+8*a,by positivity,?_⟩
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp (slot_bounds a)
  filter_upwards [eventually_ge_atTop i₀] with l hl m hm J hJ hB
  have packed (i : ℕ) (hi : l ≤ i) (hi' : i ≤ m) : Nonempty (Packed J C a l i m) := by
    induction i,hi using Nat.le_induction with
    | base => exact packed_zero a hC hm (fun _ h => (hJ _ h).1)
    | succ i hi ih =>
      obtain ⟨p⟩ := ih (by omega)
      obtain ⟨hs,hp⟩ := hi₀ i (hl.trans hi) m
      exact packed_step hC ha.le hi hi' (hB _ (mem_Ico.mpr ⟨hi,hi'⟩)) hs (hp J) p
  obtain ⟨p⟩ := packed m hm le_rfl
  refine ⟨p.k,p.A,p.ν,p.union_eq.trans ?_,p.pair,p.mono,p.prop,p.squares.trans ?_,p.cost.trans ?_⟩
  · exact filter_true_of_mem (fun P hP => (hJ P hP).2)
  · have h : fund m m ≤ 2 := by
      rw [fund,sub_self,zero_add,div_one]
      linarith only [show 0 ≤ 1/((m:ℝ)+1) by positivity]
    linarith only [mul_le_mul_of_nonneg_left h hC.le,Nat.cast_nonneg (α:=ℝ) a]
  · rw [pay,sub_self,zero_add,one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (stepLog_pos m).le

end Aux
end
end Seven
end

-- BlendThin
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open NumberField CMGold
namespace Sift
variable {Ω : Type*} {A : Finset (Ideal O)} {d : ℝ}

lemma thin_bounds (hp : ∀ P ∈ A, Prime P) (hd : 0 ≤ d) (hu : d ≤ 1) :
    1-d*stepMass A ≤ thin A d ∧
    thin A d ≤ 1-d*stepMass A + d^2*(stepMass A)^2/2 := by
  induction A using Finset.induction_on with
  | empty => simp [thin,stepMass]
  | insert P A h ih =>
    obtain ⟨hl,hr⟩ := ih fun Q hQ => hp _ (mem_insert_of_mem hQ)
    let p := 1/(Ideal.absNorm P:ℝ)
    have hp₀ : 0 ≤ p := by unfold p; positivity
    have hp₁ : p ≤ 1 := by
      have he : (1:ℝ) < Ideal.absNorm P := by
        exact_mod_cast two_le_absNorm_of_prime (hp P (mem_insert_self _ _))
      exact (one_div_le_one_div_of_le zero_lt_one he.le).trans_eq (by norm_num)
    have hb : 0 ≤ 1-d*p := sub_nonneg.mpr ((mul_le_of_le_one_left hp₀ hu).trans hp₁)
    have hm : stepMass (insert P A) = p+stepMass A := sum_insert h
    have he : thin (insert P A) d = (1-d*p)*thin A d := prod_insert h
    rw [hm,he]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl hb,
        mul_nonneg (mul_nonneg (sq_nonneg d) hp₀) (stepMass_nn A)]
    · linarith only [mul_le_mul_of_nonneg_left hr hb,sq_nonneg (d*p),
        mul_nonneg (mul_nonneg (pow_nonneg hd 3) hp₀) (sq_nonneg (stepMass A))]

def damp (d : ℝ) (n : ℕ) := (1-(1-(1-d)^n)/d)^2

def dampAvg (A : Finset (Ideal O)) (d : ℝ) :=
  (1/d^2)*((1-d)^2 + (-(2*(1-d)))*thin A d + thin A (1-(1-d)^2))

lemma damp_bound (hp : ∀ P ∈ A, Prime P) (hd : 0 < d) (hu : d ≤ 1)
    (hμ : stepMass A ≤ 1/4) :
    dampAvg A d ≤ primeDensity A * exp (4*(stepMass A)^2) := by
  have hl := (thin_bounds hp hd.le hu).1
  have hu' := sub_nonneg.mpr hu
  have h₁ : 0 ≤ 1-(1-d)^2 :=
    sub_nonneg.mpr (pow_le_one₀ hu' (by linarith))
  have hr := (thin_bounds hp h₁ (sub_le_self _ (sq_nonneg _))).2
  have hv : dampAvg A d ≤ 1-stepMass A + 2*(stepMass A)^2 := by
    rw [dampAvg,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hu',hr,
      mul_nonneg (mul_nonneg (pow_nonneg hd.le 3) (show 0 ≤ 4-d by linarith))
        (sq_nonneg (stepMass A))]
  have hρ : 1-stepMass A ≤ primeDensity A := by
    simpa [thin,primeDensity] using (thin_bounds hp zero_le_one le_rfl).1
  apply hv.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (primeDensity_pos hp).le)
  linarith only [hρ,mul_le_mul_of_nonneg_right (show 1/2 ≤ primeDensity A by linarith)
    (sq_nonneg (stepMass A))]


lemma damp_mix (T : Ideal O → Ω → Prop) (A : Finset (Ideal O))
    (hd : 0 < d) (hu : d ≤ 1) :
    Blend T A (fun x => damp d (hits T A x)) (dampAvg A d) (4/d^2) := by
  have h₁ : 0 ≤ 1-(1-d)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu) (by linarith))
  have h := Blend.scale (1/d^2)
    (((Blend.scale ((1-d)^2) (Blend.one T A)).add (Blend.scale (-(2*(1-d)))
      (blend_thin T A hd.le hu))).add (blend_thin T A h₁ (sub_le_self _ (sq_nonneg _))))
  have he : (fun x => damp d (hits T A x)) = (fun x =>
      1/d^2 * ((1-d)^2 * 1 + -(2*(1-d)) * (1-d)^hits T A x +
        (1-(1-(1-d)^2))^hits T A x)) := by
    funext x
    rw [sub_sub_cancel,← pow_mul,mul_comm (2:ℕ) (hits T A x),pow_mul,damp]
    field_simp
    <;> ring
  rw [he,dampAvg]
  simp only [mul_one] at h ⊢
  refine h.mono ?_
  rw [abs_of_pos (by positivity : 0 < 1/d^2),abs_of_nonneg (sq_nonneg _),
    abs_neg,abs_of_nonneg (show 0 ≤ 2*(1-d) by linarith),one_div,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [pow_le_one₀ (sub_nonneg.mpr hu) (show 1-d ≤ 1 by linarith) (n:=2)]

def count (d : ℝ) (n : ℕ) := (1-(1-d)^n)/d

lemma count_le (hd : 0 < d) (hu : d ≤ 1) (n : ℕ) :
    count d n ≤ n := by
  rw [count,div_le_iff₀ hd]
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -d by linarith) n
  rw [← sub_eq_add_neg] at h
  linarith

lemma count_low (hd : 0 < d) (hu : d ≤ 1) (n : ℕ) :
    (n:ℝ) - (n:ℝ)^2*d ≤ count d n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have he : count d (n+1) = count d n + (1-d)^n := by
      unfold count
      rw [pow_succ]
      field_simp
      ring
    have h := (div_le_iff₀ hd).mp (count_le hd hu n)
    rw [he,Nat.cast_succ]
    linarith only [ih,h,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hd.le]

lemma count_one (hd : 0 < d) (hu : d ≤ 1) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ count d n := by
  rw [count,le_div_iff₀ hd]
  have h := pow_le_pow_of_le_one (sub_nonneg.mpr hu) (show 1-d ≤ 1 by linarith) hn
  rw [pow_one] at h
  linarith

lemma square_swap (y : ℝ) : (1-y)^2 = (y-1)^2 := by ring

lemma damp_le (hd : 0 < d) (hu : d ≤ 1) (n : ℕ) : damp d n ≤ (1-(n:ℝ))^2 := by
  by_cases h : n = 0
  · simp [h,damp]
  rw [damp,← count,square_swap,square_swap (n:ℝ)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (count_one hd hu (Nat.one_le_iff_ne_zero.mpr h)))
    (sub_le_sub (count_le hd hu _) le_rfl) _

lemma damp_loss (hd : 0 < d) (hu : d ≤ 1) {n : ℕ} {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hn : (n:ℝ)^2*d ≤ η/8) :
    (1-(n:ℝ))^2 ≤ exp η * damp d n := by
  rcases n with _|n
  · simpa [damp] using (one_le_exp hη)
  by_cases h : n = 0
  · rw [h]
    simp only [Nat.cast_succ,Nat.cast_zero,zero_add,sub_self,zero_pow (by decide : 2 ≠ 0)]
    unfold damp
    positivity
  have hh : (2:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have h₁ : 1/2 ≤ count d (n+1) - 1 := by
    linarith only [hn,hh,hη',count_low hd hu (n+1)]
  have h₂ : (↑(n+1:ℕ):ℝ)-1 ≤ (1+η/4)*(count d (n+1)-1) := by
    linarith only [hn,count_low hd hu (n+1),mul_le_mul_of_nonneg_left h₁ hη]
  rw [damp,← count,square_swap,square_swap (count d (n+1))]
  apply (pow_le_pow_left₀ (by linarith only [hh]) h₂ 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [add_one_le_exp η]


end Sift

end Aux
end
end Seven
end

-- BlendProd
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Sift

variable {Ω : Type*} (T : Ideal O → Ω → Prop) (A : ℕ → Finset (Ideal O))
  {d η : ℝ} {k : ℕ}

def seen (A : ℕ → Finset (Ideal O)) (k : ℕ) := (range k).biUnion A
def raw (k : ℕ) (x : Ω) := ∏ i ∈ range k, (1-(hits T (A i) x:ℝ))^2
def soft (k : ℕ) (d : ℝ) (x : Ω) := ∏ i ∈ range k, damp d (hits T (A i) x)

lemma seen_succ (A : ℕ → Finset (Ideal O)) (k : ℕ) :
    seen A (k+1) = seen A k ∪ A k := by simp [seen,range_add_one,union_comm]

lemma seen_sub {i : ℕ} (hi : i < k) : A i ⊆ seen A k :=
  fun _ hp => mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩

lemma seen_disjoint (hd : (↑(range k) : Set ℕ).PairwiseDisjoint A) {i : ℕ} (hi : i < k) :
    Disjoint (seen A i) (A i) := by
  refine disjoint_left.mpr fun P hp hP => ?_
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hp
  have h := mem_range.mp hj
  exact disjoint_left.mp (hd (mem_range.mpr (h.trans hi)) (mem_range.mpr hi) h.ne) hj' hP

lemma soft_mixed (hd : 0 < d) (hu : d ≤ 1)
    (h : ∀ i < k, Disjoint (seen A i) (A i)) :
    Blend T (seen A k) (soft T A k d) (∏ i ∈ range k, dampAvg (A i) d) ((4/d^2)^k) := by
  induction k with
  | zero => unfold soft; simpa using Blend.one T (seen A 0)
  | succ k ih =>
    have hh := (ih (fun i hi => h i (by omega))).mul
      (damp_mix T (A k) hd hu) (h k (by omega))
    unfold soft
    simpa only [soft,seen_succ,prod_range_succ,pow_succ] using hh

lemma soft_nn (k : ℕ) (d : ℝ) (x : Ω) : 0 ≤ soft T A k d x :=
  prod_nonneg fun _ _ => sq_nonneg _

lemma soft_le (k : ℕ) (hd : 0 < d) (hu : d ≤ 1) (x : Ω) :
    soft T A k d x ≤ raw T A k x :=
  prod_le_prod₀ (fun _ _ => sq_nonneg _) fun _ _ => damp_le hd hu _

lemma raw_le (k : ℕ) (hd : 0 < d) (hu : d ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (x : Ω) (hn : (hits T (seen A k) x:ℝ)^2*d ≤ η/8) :
    raw T A k x ≤ exp (k*η) * soft T A k d x := by
  have he : exp (k*η) = ∏ _i ∈ range k, exp η := by
    rw [prod_const,card_range,exp_nat_mul]
  rw [he,soft,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i hi => damp_loss hd hu hη hη' ?_
  apply le_trans _ hn
  have hh : hits T (A i) x ≤ hits T (seen A k) x :=
    card_le_card (filter_subset_filter _ (seen_sub A (mem_range.mp hi)))
  gcongr


variable [Fintype Ω] {w : Ω → ℝ} {E B P : ℝ}

lemma score_nn (hw : ∀ x, 0 ≤ w x) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ score w f := sum_nonneg fun x _ => mul_nonneg (hf x) (hw x)

lemma score_le (hw : ∀ x, 0 ≤ w x) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    score w f ≤ score w g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hw x)

lemma soft_step (hd : 0 < d) (hu : d ≤ 1)
    (h : ∀ i < k, Disjoint (seen A i) (A i))
    (hp : ∀ P ∈ A k, Prime P) (hμ : stepMass (A k) ≤ 1/4)
    (hw : ∀ x, 0 ≤ w x) (hE : 0 ≤ E)
    (he : ∀ s ⊆ seen A k, ∀ t ⊆ A k, |score w (alive T (s ∪ t)) -
        primeDensity t * score w (alive T s)| ≤ E) :
    score w (soft T A (k+1) d) ≤
      primeDensity (A k) * exp (4 * stepMass (A k)^2) * score w (raw T A k) +
        (4/d^2)^(k+1) * E := by
  have h₁ := (soft_mixed T A hd hu h).test (damp_mix T (A k) hd hu) hE
    (fun s hs t ht => by simpa only [funext (alive_union T s t)] using he s hs t ht)
  have h₂ := sub_le_iff_le_add'.mp (abs_le.mp h₁).2
  have h₃ := mul_le_mul_of_nonneg_right (damp_bound hp hd hu hμ)
    (score_nn hw _ (soft_nn T A k d))
  have h₄ := mul_le_mul_of_nonneg_left (score_le hw (soft_le T A k hd hu))
    (mul_nonneg (primeDensity_pos hp).le (exp_pos (4*stepMass (A k)^2)).le)
  have h₅ : soft T A (k+1) d = (fun x => soft T A k d x * damp d (hits T (A k) x)) :=
    funext fun x => prod_range_succ _ _
  rw [h₅,pow_succ _ k,mul_assoc _ (4/d^2) E]
  exact h₂.trans (add_le_add (h₃.trans h₄) le_rfl)

lemma raw_step (hd : 0 < d) (hu : d ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B) (hb : ∀ x, raw T A k x ≤ B)
    (S : Finset Ω) (hc : ∀ x ∉ S, (hits T (seen A k) x:ℝ)^2*d ≤ η/8)
    (hs : (∑ x ∈ S, w x) ≤ P) :
    score w (raw T A k) ≤ exp (k*η)*score w (soft T A k d) + B*P := by
  rw [score,score,← sum_add_sum_compl S]
  have h₁ := (sum_le_sum (s:=S) fun x _ => mul_le_mul_of_nonneg_right (hb x) (hw x))
  rw [← mul_sum] at h₁
  rw [add_comm]
  refine add_le_add ?_ (h₁.trans (mul_le_mul_of_nonneg_left hs hB))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ) (fun x _ _ =>
    mul_nonneg (exp_pos _).le (mul_nonneg (soft_nn T A k d x) (hw x))))
  refine sum_le_sum fun x hx => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (raw_le T A k hd hu hη hη' x
    (hc x (mem_compl.mp hx))) (hw x)


end Sift

end Aux
end
end Seven
end

-- BlendPay
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Sift

def smear (v : ℝ) := exp (-200*v)
def tax (v : ℝ) := exp (-4*v)
def extra (v : ℝ) := exp (-v)

structure Budget (v w : ℝ) : Prop where
  large : 100 ≤ v
  lo : exp v ≤ w
  hi : w ≤ exp (2*v)
  credit : 4*(2*v)^10000*v ≤ w/2

variable {v w : ℝ} (p : Budget v w)
include p

lemma Budget.pos : 0 < v := by linarith only [p.large]
lemma Budget.size : 1 ≤ w := (one_le_exp p.pos.le).trans p.lo
lemma Budget.prob : smear v ≤ 1 := exp_le_one_iff.mpr (by linarith only [p.pos])
lemma Budget.tax : Sift.tax v ≤ 1 := exp_le_one_iff.mpr (by linarith only [p.pos])

lemma Budget.count : (w^30)^2*smear v ≤ Sift.tax v/8 := by
  rw [le_div_iff₀ (by norm_num)]
  have h : 8 ≤ exp v := by linarith only [p.large,add_one_le_exp v]
  have hw := p.size
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hw) _ : 0 ≤ w^30) (pow_le_pow_left₀
      (by linarith : 0 ≤ w) p.hi 30) 2) (exp_pos (-200*v)).le)
    h (by norm_num) (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,Sift.tax,exp_le_exp]
  push_cast
  linarith only [p.pos]

lemma Budget.surcharge {k : ℕ} (hk : (k:ℝ) ≤ v) :
    k*Sift.tax v ≤ extra v := by
  apply (mul_le_mul_of_nonneg_right (hk.trans (show v ≤ exp v by
    linarith only [add_one_le_exp v])) (exp_pos (-4*v)).le).trans
  rw [← exp_add,extra,exp_le_exp]
  linarith only [p.pos]

lemma Budget.coeff {k : ℕ} (hk : (k:ℝ) ≤ v) :
    (4/smear v^2)^k ≤ exp (402*v^2) := by
  have h : 4 ≤ exp (2*v) := by linarith only [p.large,add_one_le_exp (2*v)]
  apply (pow_le_pow_left₀ (by unfold smear;positivity)
    (div_le_div_of_nonneg_right h (sq_nonneg (smear v))) k).trans
  rw [smear,← exp_nat_mul,← exp_sub,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hk p.pos.le]

lemma Budget.fund {k : ℕ} (hk : (k:ℝ) ≤ v) :
    exp (k*Sift.tax v) * ((4/smear v^2)^k * exp (-5*v^4)) +
      exp (w/2) * (4 * exp (-w)) ≤ exp (-3*v) := by
  have h₁ : k*Sift.tax v ≤ 1 := (p.surcharge hk).trans (exp_le_one_iff.mpr
    (neg_nonpos.mpr p.pos.le))
  have h₂ : 4 ≤ exp v := by linarith only [p.large,add_one_le_exp v]
  have hh : 2 * exp (-4*v) ≤ exp (-3*v) := by
    apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp v by linarith) (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  apply le_trans _ hh
  rw [two_mul]
  have hpos : 0 < v := p.pos
  have hlarge := p.large
  apply add_le_add
  · apply (mul_le_mul (exp_le_exp.mpr h₁) (mul_le_mul_of_nonneg_right (p.coeff hk)
      (exp_pos _).le) (by unfold smear; positivity) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    have hv : 10000 ≤ v^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg v),show v ≤ v^2 by nlinarith,hv]
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
      (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    have h : 10 ≤ (2*v)^10000 :=
      (show 10 ≤ 2*v by linarith).trans (le_self_pow₀ (by linarith) (by decide))
    have hc := p.credit
    generalize (2*v)^10000 = y at h hc
    linarith only [mul_le_mul_of_nonneg_right h hpos.le,hc,hpos]


variable {Ω : Type*}

lemma Budget.bound (T : Ideal O → Ω → Prop) (A : ℕ → Finset (Ideal O))
    {k : ℕ} (hk : (k:ℝ) ≤ v) (h : ((seen A k).card:ℝ)+1 ≤ exp (2*(2*v)^10000)) (x : Ω) :
    raw T A k x ≤ exp (w/2) := by
  have h₁ (i : ℕ) (hi : i ∈ range k) :
      (1 - (hits T (A i) x:ℝ))^2 ≤ exp (4*(2*v)^10000) := by
    have hu : hits T (A i) x ≤ (seen A k).card :=
      card_le_card ((filter_subset _ _).trans (seen_sub A (mem_range.mp hi)))
    have he : |1-(hits T (A i) x:ℝ)| ≤ exp (2*(2*v)^10000) := by
      apply le_trans _ h
      have h₁ : (hits T (A i) x:ℝ) ≤ (seen A k).card := by exact_mod_cast hu
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (hits T (A i) x)]
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq ?_
    rw [← exp_nat_mul,Nat.cast_ofNat,← mul_assoc,show (2:ℝ)*2=4 by norm_num]
  refine (prod_le_prod₀ (s:=range k) (fun _ _ => sq_nonneg _) h₁).trans ?_
  rw [prod_const,card_range,← exp_nat_mul,exp_le_exp,mul_comm]
  exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans p.credit


end Sift

end Aux
end
end Seven
end

-- BlendStep
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

namespace Sift

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {T : Ideal O → Ω → Prop}
  {A : ℕ → Finset (Ideal O)} {k : ℕ} {v u M : ℝ}

structure Input (T : Ideal O → Ω → Prop) (A : ℕ → Finset (Ideal O)) (k : ℕ)
    (w : Ω → ℝ) (v u M : ℝ) : Prop where
  pay : Budget v u
  index : (↑(k+1:ℕ):ℝ) ≤ v
  rate : extra v ≤ primeDensity (seen A (k+1))
  size : ((seen A (k+1)).card:ℝ)+1 ≤ exp (2*(2*v)^10000)
  prime : ∀ P ∈ A k, Prime P
  price : stepMass (A k) ≤ 1/4
  split : ∀ s ⊆ seen A k, ∀ t ⊆ A k,
    |score w (alive T (s ∪ t)) - primeDensity t * score w (alive T s)| ≤ exp (-5*v^4)*M
  few : ∃ S : Finset Ω, (∀ x ∉ S, (hits T (seen A (k+1)) x:ℝ) ≤ u^30) ∧
    (∑ x ∈ S, w x) ≤ 4*exp (-u)*M

omit [Fintype Ω] in
lemma raw_nn (T : Ideal O → Ω → Prop) (A : ℕ → Finset (Ideal O)) (k : ℕ) (x : Ω) :
    0 ≤ raw T A k x := prod_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 800000 in
lemma Input.lift (h : Input T A k w v u M) (hw : ∀ x, 0 ≤ w x) (hm : 0 ≤ M)
    (hd : ∀ i < k, Disjoint (seen A i) (A i)) :
    score w (raw T A (k+1)) ≤ exp (extra v + 4*stepMass (A k)^2) *
      primeDensity (A k) * score w (raw T A k) + exp (-3*v)*M := by
  have p := h.pay
  obtain ⟨S,hs,hs'⟩ := h.few
  have h₁ := raw_step T A (exp_pos (-200*v)) p.prob (exp_pos (-4*v)).le p.tax
    hw (exp_pos (u/2)).le (p.bound T A h.index h.size) S (fun x hx => le_trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hs x hx) 2)
        (exp_pos _).le) p.count) hs'
  have h₂ := soft_step T A (exp_pos (-200*v)) p.prob hd h.prime h.price hw
    (mul_nonneg (exp_pos _).le hm) h.split
  apply h₁.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le) le_rfl).trans
  have h₃ := mul_le_mul_of_nonneg_right (p.fund h.index) hm
  have h₄ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (p.surcharge h.index))
    (mul_nonneg (mul_nonneg (primeDensity_pos h.prime).le
      (exp_pos (4*stepMass (A k)^2)).le) (score_nn hw _ (raw_nn T A k)))
  rw [exp_add]
  unfold smear tax extra at *
  linarith only [h₃,h₄]

def normScore (T : Ideal O → Ω → Prop) (A : ℕ → Finset (Ideal O)) (w : Ω → ℝ) (k : ℕ) :=
  score w (raw T A k) / primeDensity (seen A k)

lemma Input.step (h : Input T A k w v u M) (hw : ∀ x, 0 ≤ w x) (hm : 0 ≤ M)
    (hp : ∀ P ∈ seen A k, Prime P) (hd : ∀ i ≤ k, Disjoint (seen A i) (A i)) :
    normScore T A w (k+1) + M ≤ exp (extra v + 4*stepMass (A k)^2) *
      (normScore T A w k + M) := by
  have hx := h.lift hw hm (fun i hi => hd i hi.le)
  have h₀ := primeDensity_pos hp
  have h₁ := primeDensity_pos h.prime
  have h₂ : primeDensity (seen A (k+1)) =
      primeDensity (seen A k) * primeDensity (A k) := by
    rw [seen_succ,primeDensity,prod_union (hd k le_rfl)]
    rfl
  have h₃ : exp (-3*v) ≤ extra v * primeDensity (seen A (k+1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h.rate (exp_pos (-v)).le)
    rw [extra,← exp_add,exp_le_exp]
    linarith only [h.pay.pos]
  have h₄ : exp (-3*v)*M / primeDensity (seen A (k+1)) ≤ extra v*M := by
    apply (div_le_iff₀ (by rw [h₂]; positivity)).mpr
    rw [mul_right_comm _ M]
    exact mul_le_mul_of_nonneg_right h₃ hm
  have h₅ : 1 + extra v ≤ exp (extra v + 4*stepMass (A k)^2) := by
    linarith only [add_one_le_exp (extra v + 4*stepMass (A k)^2),sq_nonneg (stepMass (A k))]
  unfold normScore
  apply (add_le_add (div_le_div_of_nonneg_right hx (by rw [h₂];positivity)) le_rfl).trans
  rw [add_div,mul_add,add_assoc]
  apply add_le_add
  · rw [h₂]
    apply le_of_eq
    field_simp
  · linarith only [h₄,mul_le_mul_of_nonneg_right h₅ hm]


lemma extra_sum (V : ℕ → ℝ) (k : ℕ) (h : ∀ i < k, (↑(i+1:ℕ):ℝ) ≤ V i) :
    ∑ i ∈ range k, extra (V i) ≤ 1 := by
  suffices h₁ : ∑ i ∈ range k, extra (V i) + exp (-(k:ℝ)) ≤ 1 by
    linarith only [h₁,exp_pos (-(k:ℝ))]
  induction k with
  | zero => simp
  | succ k ih =>
    have he := h k (by omega)
    have hu : extra (V k) ≤ exp (-(↑(k+1:ℕ):ℝ)) := exp_le_exp.mpr (neg_le_neg he)
    have h₂ : 2 * exp (-(↑(k+1:ℕ):ℝ)) ≤ exp (-(k:ℝ)) := by
      apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
        (exp_pos _).le).trans
      rw [← exp_add,Nat.cast_succ,exp_le_exp]
      linarith
    rw [sum_range_succ]
    linarith only [hu,h₂,ih (fun i hi => h i (by omega))]

theorem accumulate {V U : ℕ → ℝ} {D : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : 0 ≤ M) (hd : (↑(range k):Set ℕ).PairwiseDisjoint A)
    (hs : ∑ i ∈ range k, stepMass (A i)^2 ≤ D)
    (h : ∀ i < k, Input T A i w (V i) (U i) M) :
    score w (raw T A k) ≤ primeDensity (seen A k) * exp (1+4*D) * ((∑ x, w x)+M) := by
  let f (i : ℕ) := extra (V i) + 4*stepMass (A i)^2
  have hp (l) (hl : l ≤ k) : ∀ P ∈ seen A l,Prime P := by
    intro P hP
    obtain ⟨i,hi,h₁⟩ := mem_biUnion.mp hP
    exact (h i (lt_of_lt_of_le (mem_range.mp hi) hl)).prime P h₁
  have h₁ (l : ℕ) (hl : l ≤ k) :
      normScore T A w l + M ≤ exp (∑ i ∈ range l, f i) * ((∑ x, w x)+M) := by
    induction l with
    | zero => simp [normScore,score,raw,primeDensity,seen]
    | succ l ih =>
      have hh := (h l hl).step hw hm (hp l (by omega))
        (fun i hi => seen_disjoint A hd (by omega))
      rw [sum_range_succ,add_comm _ (f l),exp_add,mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le)
  have h₂ : ∑ i ∈ range k, f i ≤ 1+4*D := by
    simp only [f,sum_add_distrib,← mul_sum]
    exact add_le_add (extra_sum V k fun i hi => (h i hi).index)
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h₃ := (le_add_of_nonneg_right hm).trans ((h₁ k le_rfl).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₂)
      (add_nonneg (sum_nonneg fun _ _ => hw _) hm)))
  rw [normScore,div_le_iff₀ (primeDensity_pos (hp k le_rfl))] at h₃
  exact h₃.trans_eq (by ring)


end Sift

end Aux
end
end Seven
end

-- GatePush
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open scoped BigOperators
open ConeSelection

namespace Gate
variable {m T h n N : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
  (q : ConeSelection m z ε δ c C T h S) (i j k : Fin 6)

def shiftAvg (n : ℕ) (x : Γ n) :=
  𝔼 u ∈ unitPool m T, q.F n k (x + gridMap n (displacement z (positions realPeriod) i j u))

lemma source_nn (n : ℕ) (x : Γ n) : 0 ≤ q.F n k x := by
  apply sum_nonneg
  intro y _
  simp only [P,latticeWeight]
  split_ifs <;> norm_num

lemma shift_nn (n : ℕ) (x : Γ n) : 0 ≤ shiftAvg q i j k n x :=
  expect_nonneg fun _ _ => source_nn q k n _

variable [Fintype (Γ n)] [Fintype (Γ N)]

omit [Fintype (Γ N)] in
lemma shift_mass (n : ℕ) [Fintype (Γ n)] :
    ∑ x, shiftAvg q i j k n x ≤ totalMass (q.F n) := by
  have he (d : Γ n) : ∑ x, q.F n k (x+d) = ∑ x, q.F n k x :=
    Equiv.sum_comp (Equiv.addRight d) (q.F n k)
  simp only [shiftAvg]
  rw [← expect_sum_comm]
  simp_rw [he]
  have h : (unitPool m T).Nonempty := by
    refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
    simp [unitSquare,mem_unitIndices]
  rw [expect_const h]
  exact single_le_sum (f:=fun l => ∑ x, q.F n l x)
    (fun l _ => sum_nonneg fun x _ => source_nn q l n x) (mem_univ k)

omit [Fintype (Γ N)] in
lemma shift_pay (d : O) (a : Γ n → ℝ) :
    ∑ x, q.F n k (x+gridMap n d) * a x =
      ∑ y ∈ q.cell, q.P k y * a (gridMap n (y-d)) := by
  simp only [F,liftWeights,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [ite_mul,zero_mul,← sub_eq_iff_eq_add,map_sub,sum_ite_eq,mem_univ,ite_true]

lemma shift_down (hl : principalGrid N ≤ principalGrid n) (a : Γ n → ℝ) :
    ∑ x, shiftAvg q i j k N x * a (gridDown hl x) =
    ∑ x, shiftAvg q i j k n x * a x := by
  simp only [shiftAvg,expect_mul]
  rw [← expect_sum_comm,← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  rw [shift_pay q k _ (fun x => a (gridDown hl x)),shift_pay]
  simp_rw [gridDown_mk]

lemma shift_le (hl : principalGrid N ≤ principalGrid n) (x : Γ N) :
    shiftAvg q i j k N x ≤ shiftAvg q i j k n (gridDown hl x) := by
  have h := shift_down q i j k hl (fun y => if y = gridDown hl x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  rw [← h]
  exact le_trans (le_of_eq (ite_eq_left (rfl : gridDown hl x = gridDown hl x)).symm)
    (single_le_sum (f:=fun y => if gridDown hl y = gridDown hl x then shiftAvg q i j k N y else 0)
      (fun y _ => by split; exact shift_nn q i j k N y; exact le_rfl) (mem_univ x))

lemma shift_fourth (hl : principalGrid N ≤ principalGrid n) :
    (∑ x, (shiftAvg q i j k N x)^4) ≤ ∑ x, (shiftAvg q i j k n x)^4 := by
  apply le_trans _ ((shift_down q i j k hl (fun y => (shiftAvg q i j k n y)^3)).trans
    (sum_congr rfl fun _ _ => (pow_succ' _ 3).symm)).le
  refine sum_le_sum fun x _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (shift_nn q i j k N x)
    (shift_le q i j k hl x) _) (shift_nn q i j k N x)

end Gate

end Aux
end
end Seven
end

-- GateBand
section
open scoped Classical
open Finset Filter
namespace Seven
noncomputable section
namespace Aux

open scoped ComplexConjugate
namespace Gate

variable {G : Type} [AddCommGroup G] {π : O →+ G} {Δ : AddSubgroup O}
  {B b : ℝ} {x : AddChar G ℂ → ℝ}

def modify (n r : ℕ) (c x : ℝ) :=
  ∑ i ∈ range (n+1), if c*n ≤ i then x^(i-r)*(1-x)^(n-i)*(n.choose i:ℝ) else 0

lemma modify_zero (n : ℕ) (c x : ℝ) : modify n 0 c x = area n c x := by
  simp [modify,area,term]

lemma modify_one {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    modify n 1 c x * x = area n c x := by
  rw [modify,area,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : c*n ≤ i
  · have hi := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) h)
    rw [if_pos h,if_pos h,term,show x^i = x^(i-1)*x by
      rw [← pow_succ,Nat.sub_add_cancel hi]]
    ring
  · rw [if_neg h,if_neg h,zero_mul]

lemma band_modify (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (n r : ℕ) (c : ℝ) :
    Band π Δ (n*B) (3^n) (fun χ => (modify n r c (x χ) : ℂ)) := by
  have hy : Band π Δ B 2 (fun χ => ((1-x χ : ℝ) : ℂ)) := by
    have he := (Band.const π Δ 1).add (hx.smul (-1))
    simpa [max_eq_right hB,sub_eq_add_neg,one_add_one_eq_two] using he
  let l (i : ℕ) := (1:ℝ)^i * 2^(n-i) * (n.choose i:ℝ)
  have hl : (3:ℝ)^n = ∑ i ∈ range (n+1), l i := by
    rw [show (3:ℝ)=1+2 by norm_num,add_pow]
  rw [hl]
  simp only [modify,Complex.ofReal_sum]
  apply Band.sum _ (by positivity)
  intro i hi
  have hn : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases h : c*n ≤ i
  · have he := ((hx.pow (i-r)).mul (hy.pow (n-i))).smul (n.choose i:ℂ)
    have hb : ((i-r:ℕ):ℝ)*B + ((n-i:ℕ):ℝ)*B ≤ n*B := by
      rw [← add_mul,← Nat.cast_add]
      gcongr
      omega
    have ht := he.mono hb (M:=l i) (by simp [l,mul_comm])
    simpa only [if_pos h,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      mul_comm (n.choose i:ℂ)] using ht
  · simpa only [if_neg h,Complex.ofReal_zero] using
      (Band.const π Δ 0).mono (show 0 ≤ (n:ℝ)*B by positivity)
        (show ‖(0:ℂ)‖ ≤ l i by rw [norm_zero]; unfold l; positivity)

def degree (b : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), rounds b i

def tap (b x : ℝ) (j : ℕ) :=
  ∏ i ∈ range (j+1), modify (rounds b i) (if i=0 then 1 else 0) (cut b i) x

lemma tap_eq (hb : 0 < b) (x : ℝ) (j : ℕ) :
    tap b x j * x = approx b x j := by
  induction j with
  | zero =>
    simpa [tap,approx,piece] using modify_one (rounds_pos hb 0) (cut_pos hb 0) x
  | succ j ih =>
    rw [tap,prod_range_succ,mul_right_comm,approx_step]
    rw [← tap,ih,if_neg (Nat.succ_ne_zero _),modify_zero]
    rfl

lemma band_tap (hB : 0 ≤ B) (hx : Band π Δ B 1 (fun χ => (x χ : ℂ)))
    (b : ℝ) (j : ℕ) :
    Band π Δ (degree b j * B) (3^degree b j) (fun χ => (tap b (x χ) j : ℂ)) := by
  simp only [degree,Nat.cast_sum,sum_mul,← Finset.prod_pow_eq_pow_sum,tap,Complex.ofReal_prod]
  apply Band.prod
  exact fun i _ => band_modify hB hx _ _ _

lemma band_approx [Fintype G] (hB : 0 ≤ B) {A : AddChar G ℂ → ℂ} (ha : Band π Δ B 1 A)
    (hb : 0 < b) (j : ℕ) :
    ∃ ψ : AddChar G ℂ → ℂ, Band π Δ (degree b j * (B+B)+B) (3^degree b j) ψ ∧
      ∀ χ, (approx b (‖A χ‖^2) j:ℂ) = ψ χ * conj (A χ) := by
  have hx : Band π Δ (B+B) 1 (fun χ => ((‖A χ‖^2:ℝ) : ℂ)) := by
    simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_one] using ha.mul ha.conjBand
  have he := (band_tap (add_nonneg hB hB) hx b j).mul ha
  rw [mul_one] at he
  refine ⟨_,he,fun χ => ?_⟩
  rw [← tap_eq hb,Complex.ofReal_mul]
  simp only [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

end Gate

end Aux
end
end Seven
end

-- GateNorm
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
open ConeSelection
namespace Gate

variable {m T h n : ℕ} {z : O} {ε δ c C b t : ℝ} {S : Finset ℕ}
  (q : ConeSelection m z ε δ c C T h S) (i j k : Fin 6) [Fintype (Γ n)]

def symbol (m T n : ℕ) (z : O) (i j : Fin 6) (χ : AddChar (Γ n) ℂ) :=
  edgeSymbol (gridMap n) z (positions realPeriod) (unitPool m T) χ i j

lemma pool_ne (m T : ℕ) : (unitPool m T).Nonempty := by
  refine ⟨_,mem_image.mpr ⟨(0,0),?_,rfl⟩⟩
  simp [unitSquare,mem_unitIndices]

lemma symbol_le (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  exact expect_le (pool_ne _ _) fun _ _ => (AddChar.norm_apply _ _).le

lemma symbol_unit (m T : ℕ) (z : O) (χ : AddChar (Γ n) ℂ) :
    ‖symbol m T n z i j χ‖^2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) (symbol_le i j m T z χ)⟩

def shifted (n : ℕ) (x : Γ n) := (shiftAvg q i j k n x : ℂ)

lemma shifted_transform (χ : AddChar (Γ n) ℂ) :
    fiberFourier (shifted q i j k n) χ =
      conj (symbol m T n z i j χ) * realTransform (q.F n k) χ := by
  have he (f : O → ℂ) : conj (𝔼 u ∈ unitPool m T, f u) =
      𝔼 u ∈ unitPool m T, conj (f u) := by
    simp [expect_eq_sum_div_card,map_sum]
  simp only [fiberFourier,shifted,shiftAvg,Complex.ofReal_expect,expect_mul,
    symbol,edgeSymbol,he]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun u _ => ?_
  let d := gridMap n (displacement z (positions realPeriod) i j u)
  rw [realTransform,fiberFourier,mul_sum,← Equiv.sum_comp (Equiv.addRight d)
    (fun x => conj (χ d)*((q.F n k x:ℂ)*χ x))]
  refine sum_congr rfl fun x _ => ?_
  change (q.F n k (x+d):ℂ)*χ x = conj (χ d)*((q.F n k (x+d):ℂ)*χ (x+d))
  rw [← AddChar.inv_apply_eq_conj,AddChar.map_add_eq_mul]
  have hu : χ d ≠ 0 := by
    intro hh
    simpa [hh] using AddChar.norm_apply χ d
  field_simp

lemma shifted_second {D : ℝ} (hp : 0 < q.density)
    (hd : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    (∑ x, ‖shifted q i j k n x‖^2) ≤ (1+D)*totalMass (q.F n)*q.density := by
  let p := q.density
  have he (x : Γ n) : ‖shifted q i j k n x‖^2 * p^2 ≤
      shiftAvg q i j k n x * p^3 + shiftAvg q i j k n x ^ 4 := by
    let u := shiftAvg q i j k n x
    have hu : 0 ≤ u := shift_nn q i j k n x
    rw [shifted,Complex.norm_real,Real.norm_of_nonneg hu]
    rcases le_total u p with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact (show u^2*p^2 = u*p^2*u by ring).trans_le
        ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u*p^2)).trans_eq (by unfold u; ring))
    · apply le_add_of_nonneg_of_le (mul_nonneg hu (pow_nonneg hp.le 3))
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2)
        (sq_nonneg u)).trans_eq (by unfold u; ring)
  have h₁ := sum_le_sum (s:=univ) fun x _ => he x
  rw [← sum_mul,sum_add_distrib,← sum_mul] at h₁
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  exact h₁.trans ((add_le_add (mul_le_mul_of_nonneg_right (shift_mass q i j k n)
    (pow_nonneg hp.le 3)) hd).trans_eq (by ring))

lemma shifted_fourth (n : ℕ) [Fintype (Γ n)] :
    (∑ x, ‖shifted q i j k n x‖^4) = ∑ x, shiftAvg q i j k n x ^ 4 := by
  simp only [shifted,Complex.norm_real,Real.norm_of_nonneg (shift_nn q i j k n _)]

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma compare (f g : G → ℂ) {E : ℝ} (h : ∀ χ, ‖fiberFourier f χ‖ ≤ E*‖fiberFourier g χ‖) :
    ∑ x, ‖f x‖^2 ≤ E^2 * ∑ x, ‖g x‖^2 := by
  rw [← fiber_fourier_parseval,← fiber_fourier_parseval,mul_expect]
  exact expect_le_expect fun χ _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (h χ) 2).trans_eq (mul_pow _ _ _)

lemma fourier_sub (f g : G → ℂ) (χ : AddChar G ℂ) :
    fiberFourier (fun x => f x-g x) χ = fiberFourier f χ - fiberFourier g χ := by
  simp [fiberFourier,sub_mul,sum_sub_distrib]


variable (s : FiberShell m z ε δ c C t) {a : ℝ}

lemma params (ha : 0 < a) (hu : a ≤ 1) (χ : AddChar (Γ n) ℂ) :
    Parameters (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) := by
  refine ⟨by positivity,?_,symbol_unit i j _ _ _ _⟩
  linarith only [pow_le_one₀ ha.le hu (n:=2)]

lemma edge (ha : 0 < a) (hu : a ≤ 1) (hij : i ≠ j) :
    Window.OnEdges n m (scaleT t) z (a/4) (auxGate s n i j k a) := by
  intro χ hχ
  refine ⟨i,j,hij,?_⟩
  rw [auxGate,wedge_fourier_inv,← symbol] at hχ
  by_contra! hl
  have hh : ‖symbol m (scaleT t) n z i j χ‖^2 ≤ a^2/4 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hl.le 2).trans_eq
    ring
  exact hχ (by rw [show gate _ _ = 0 from (params (m:=m) (z:=z) (t:=t) i j ha hu χ).below hh,
    Complex.ofReal_zero,zero_mul])

def trial (n : ℕ) [Fintype (Γ n)] (a : ℝ) (l : ℕ) : Γ n → ℂ :=
  wedgeInv fun χ => (approx (a^2/4) (‖symbol m (scaleT t) n z i j χ‖^2) (l+1) : ℂ)
    * realTransform (s.F n k) χ

lemma energy (ha : 0 < a) (hu : a ≤ 1) :
    ∑ x, ‖auxGate s n i j k a x‖^2 ≤
    (rounds (a^2/4) 0:ℝ)^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  apply compare
  intro χ
  rw [auxGate,wedge_fourier_inv,shifted_transform,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  rw [Real.norm_of_nonneg p.bounds.1]
  exact ((p.gate_le 0).trans p.first).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (Nat.cast_nonneg _))

lemma distance (ha : 0 < a) (hu : a ≤ 1) (l : ℕ) :
    ∑ x, ‖auxGate s n i j k a x - trial i j k s n a l x‖^2 ≤
    (rounds (a^2/4) 0 * exp (-(l:ℝ)))^2 * ∑ x, ‖shifted s i j k n x‖^2 := by
  refine compare (fun x => auxGate s n i j k a x - trial i j k s n a l x)
    (shifted s i j k n) (fun χ => ?_)
  rw [fourier_sub,auxGate,trial,wedge_fourier_inv,wedge_fourier_inv,shifted_transform,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm,Complex.norm_conj,← mul_assoc,← symbol]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have p := params (m:=m) (z:=z) (t:=t) i j ha hu χ
  exact (p.err l).trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (symbol_le i j _ _ _ _))
    (by positivity))


end Gate

end Aux
end
end Seven
end

-- GateLocal
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open scoped BigOperators ComplexConjugate
open ConeSelection CMGold WedgeGrid
namespace Gate

variable {m n : ℕ} {z : O} {ε δ c C t a B : ℝ} (q : FiberShell m z ε δ c C t)
  (i j k : Fin 6) [Fintype (Γ n)]

omit [Fintype (Γ n)] in
lemma symbol_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B) :
    Band (gridMap n) q.lattice B 1 (symbol m (scaleT t) n z i j) := by
  apply Band.avg (unitPool m (scaleT t)) (pool_ne _ _) hb
    (u:=fun u χ => χ (gridMap n (displacement z (positions realPeriod) i j u)))
  intro u hu
  refine Band.char _ _ _ (unitPool_lattice (splitTuple q.φ) m (scaleT t) z _
    starO_position i j u hu) ?_
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact h ⟨(i,j),hij⟩ ⟨v,hv⟩

lemma trial_band (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ) :
    ∃ ψ : AddChar (Γ n) ℂ → ℂ,
      Band (gridMap n) q.lattice (degree (a^2/4) (l+1)*(B+B)+B) (3^degree (a^2/4) (l+1)) ψ ∧
      trial i j k q n a l = wedgeInv (fun χ => ψ χ * fiberFourier (shifted q i j k n) χ) := by
  obtain ⟨ψ,hψ,he⟩ := band_approx hb (symbol_band (n:=n) q i j hij hb h)
    (show 0 < a^2/4 by positivity) (l+1)
  refine ⟨ψ,hψ,?_⟩
  simp only [trial,he,shifted_transform,mul_assoc]

lemma trial_small (hij : i ≠ j) (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (ha : 0 < a) (l : ℕ)
    (hs : degree (a^2/4) (l+1)*(B+B) + B + B ≤ (inner t:ℝ)/2) :
    ∀ x ∉ q.selCenters (inner t) n, ∀ y ∈ q.lattice, ht y ≤ (inner t:ℝ)/2 →
      trial i j k q n a l (x+gridMap n y) = 0 := by
  obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha l
  intro x hx y hy hy'
  rw [he]
  apply hψ.vanish
  intro v hv hv'
  rw [shifted,shiftAvg]
  apply Complex.ofReal_eq_zero.mpr
  refine expect_eq_zero fun u hu => ?_
  let d := displacement z (positions realPeriod) i j u
  have hd : d ∈ q.lattice :=
    unitPool_lattice (splitTuple q.φ) m (scaleT t) z _ starO_position i j u hu
  have hd' : ht d ≤ B := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    exact h ⟨(i,j),hij⟩ ⟨r,hr⟩
  have hsize : ht (y + -v + d) ≤ inner t := by
    apply (ht_add_le _ _).trans
    have h₁ := ht_add_le y (-v)
    rw [ht_neg] at h₁
    linarith only [hy',hv',hd',hs,h₁]
  have hz := q.sel_outside k x hx hsize (q.lattice.add_mem (q.lattice.add_mem hy
    (q.lattice.neg_mem hv)) hd)
  simpa only [map_add,map_neg,sub_eq_add_neg,add_assoc,d] using hz

end Gate

end Aux
end
end Seven
end

-- GatePrice
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open WedgeGrid CMGold ConeSelection
namespace Gate

variable {w : ℕ} {a : ℝ}

lemma ceil_price {x y : ℝ} (h : 0 ≤ x) (h' : x + 1 ≤ y) : (⌈x⌉₊:ℝ) ≤ y :=
  (Nat.ceil_lt_add_one h).le.trans h'

lemma round_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    {i : ℕ} (hi : i ≤ w+1) :
    (rounds (a^2/4) i : ℝ) ≤ (w:ℝ)^15 := by
  have hw' : 0 < (w:ℝ) := by linarith
  have ha' : 0 < a := (by positivity : 0 < 1/(w:ℝ)).trans_le ha
  have hi' : (i:ℝ)+2 ≤ 2*w := by
    have hh : (i:ℝ) ≤ w+1 := by exact_mod_cast hi
    linarith
  have hw₁ : (1:ℝ) ≤ w := by linarith
  have hp : 1 ≤ a*w := (div_le_iff₀ hw').mp ha
  apply ceil_price (by unfold pad; positivity)
  have h₁ : 16*((i:ℝ)+2)/pad (a^2/4) i^2 =
      16384*((i:ℝ)+2)^5 / a^4 := by
    unfold pad
    field_simp
    ring
  rw [h₁]
  have h₂ : 1/a^4 ≤ (w:ℝ)^4 := by
    rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]
    exact one_le_pow₀ hp
  have h₃ : 524289 ≤ (w:ℝ)^6 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hw 6)
  rw [div_eq_mul_one_div]
  apply (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hi' 5) (by norm_num : (0:ℝ) ≤ 16384))
    h₂ (by positivity) (by positivity)) (one_le_pow₀ (n:=9) hw₁)).trans
  convert mul_le_mul_of_nonneg_right h₃ (pow_nonneg hw'.le 9) using 1 <;> ring

lemma degree_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    (degree (a^2/4) (w+1):ℝ) ≤ (w:ℝ)^17 := by
  rw [degree,Nat.cast_sum]
  apply (sum_le_sum (s:=range (w+1+1)) fun i hi =>
    round_price hw ha (Nat.le_of_lt_succ (mem_range.mp hi))).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  have h : (w:ℝ)+1+1 ≤ (w:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (w:ℝ)^15)).trans_eq (by ring)

lemma height_price {B r : ℝ} (hb : 0 ≤ B) (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a)
    (hr : (w:ℝ) ≤ r) :
    degree (a^2/4) (w+1)*(B+B) + B + B ≤ r^126*B := by
  have h : (1:ℝ) ≤ w := by linarith
  have h₁ : (w:ℝ)^18 ≤ r^126 :=
    (pow_le_pow_right₀ h (by decide : 18 ≤ 126)).trans (pow_le_pow_left₀ (by positivity) hr 126)
  have h₂ : 2*(degree (a^2/4) (w+1):ℝ) + 2 ≤ r^126 := by
    apply le_trans _ h₁
    rw [pow_succ (w:ℝ) 17]
    linarith only [degree_price hw ha,one_le_pow₀ (n:=17) h,
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^17 by positivity)]
  exact le_trans (le_of_eq (by ring : _ = (2*(degree (a^2/4) (w+1):ℝ)+2)*B))
    (mul_le_mul_of_nonneg_right h₂ hb)


lemma coeff_price (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) :
    ((3:ℝ)^degree (a^2/4) (w+1))^4 ≤ exp ((w:ℝ)^19) := by
  have ht : (3:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ht
    (degree (a^2/4) (w+1))) 4).trans
  rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have h₁ : 8 ≤ (w:ℝ)^2 := by nlinarith
  linarith only [degree_price hw ha,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ (w:ℝ)^17 by positivity)]

lemma energy_price {D : ℝ} (hw : 100 ≤ (w:ℝ)) (ha : 1/(w:ℝ) ≤ a) (hd : 1+D ≤ w) :
    (rounds (a^2/4) 0:ℝ)^2 * (1+D) ≤ (w:ℝ)^32 := by
  have h := pow_le_pow_left₀ (by positivity) (round_price hw ha (Nat.zero_le _)) 2
  apply (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
  rw [← pow_mul,← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma price_late : ∀ᶠ w : ℕ in atTop, (w:ℝ)^32 ≤ exp w ∧ 100 ≤ (w:ℝ) := by
  have he := ((tendsto_pow_const_div_const_pow_of_one_lt 32 (show 1 < exp 1 by
    exact one_lt_exp_iff.mpr zero_lt_one))).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [he,eventually_ge_atTop 100] with w hw hw'
  have hu : (w:ℝ)^32 / exp 1 ^ w < 1 := hw
  rw [div_lt_one (by positivity),← exp_nat_mul,mul_one] at hu
  exact ⟨hu.le,by exact_mod_cast hw'⟩


end Gate

end Aux
end
end Seven
end

-- GateSupply
section
open scoped Classical
open Finset Real Filter
namespace Seven
noncomputable section
namespace Aux

open WedgeGrid CMGold ConeSelection
namespace Gate

variable {m n w r : ℕ} {z : O} {ε δ c C t a D : ℝ}
  {q : FiberShell m z ε δ c C t} {i j k : Fin 6} [Fintype (Γ n)]

structure Ready (q : FiberShell m z ε δ c C t) (n : ℕ) [Fintype (Γ n)]
    (i j k : Fin 6) (a : ℝ) (w : ℕ) : Prop where
  density : 0 < q.density
  mass : 0 ≤ totalMass (q.F n)
  radius : 100 ≤ (w:ℝ)
  edge : Window.OnEdges n m (scaleT t) z (a/4) (auxGate q n i j k a)
  support : ∀ x ∉ q.selCenters (inner t) n, ∀ y ∈ q.lattice, ht y ≤ (inner t:ℝ)/2 →
    trial i j k q n a w (x+gridMap n y) = 0
  energy : ∑ x, ‖auxGate q n i j k a x‖^2 ≤
    (w:ℝ)^32 * totalMass (q.F n) * q.density
  error : ∑ x, ‖auxGate q n i j k a x - trial i j k q n a w x‖^2 ≤
    exp (-(w:ℝ)) * totalMass (q.F n) * q.density
  small : ∑ x, ‖trial i j k q n a w x‖^4 ≤
    exp ((w:ℝ)^20) * totalMass (q.F n) * q.density^3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
lemma ready {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ e u, ht (Window.label m (scaleT t) z e u) ≤ B)
    (hB : (r:ℝ)^126 * B ≤ (inner t:ℝ)/2)
    (hw : 100 ≤ (w:ℝ)) (hr : w ≤ r) (hwe : (w:ℝ)^32 ≤ exp w)
    (ha : 1/(w:ℝ) ≤ a) (hu : a ≤ 1) (hij : i ≠ j)
    (hd : 1+D ≤ w) (hp : 0 < q.density) (hm : 0 ≤ totalMass (q.F n))
    (hf : (∑ x, shiftAvg q i j k n x ^ 4) ≤ D * totalMass (q.F n) * q.density^3) :
    Ready q n i j k a w := by
  have hpw : (0:ℝ) < w := by linarith
  have ha' := lt_of_lt_of_le (one_div_pos.mpr hpw) ha
  have h₂ := shifted_second q i j k hp hf
  have ht := energy_price hw ha hd
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hm) hp.le
  refine ⟨hp,hm,hw,edge i j k q ha' hu hij,trial_small q i j k hij hb h ha' w
    ((height_price hb hw ha (Nat.cast_le.mpr hr)).trans hB),?_,?_,?_⟩
  · apply ((energy i j k q ha' hu).trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    exact le_trans (le_of_eq (by ring)) h₁
  · apply ((distance i j k q ha' hu w).trans
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ht.trans hwe) hm) hp.le
    apply le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hv
      (sq_nonneg (exp (-(w:ℝ))))).trans ?_)
    rw [← mul_assoc,← mul_assoc,← exp_nat_mul,← exp_add]
    push_cast
    rw [show 2 * -(w:ℝ) + w = -(w:ℝ) by ring]
  · obtain ⟨ψ,hψ,he⟩ := trial_band (n:=n) q i j k hij hb h ha' w
    rw [he]
    have h₄ := hψ.fourth (shifted q i j k n)
    rw [shifted_fourth] at h₄
    apply (h₄.trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hm
    have hd' : D ≤ exp w := by linarith only [hd,add_one_le_exp w]
    apply (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (coeff_price hw ha) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp,pow_succ (w:ℝ) 19]
    have hw' : 1 ≤ (w:ℝ) := by linarith
    linarith only [le_self_pow₀ hw' (by decide : 19 ≠ 0),
      mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (w:ℝ)^19 by positivity)]


lemma Ready.support' (h : Ready q n i j k a w) (x : Γ n) (hx : x ∉ q.selCenters (inner t) n) :
    trial i j k q n a w x = 0 := by
  simpa using h.support x hx 0 q.lattice.zero_mem (by rw [ht_zero]; positivity)

lemma Ready.prepared (h : Ready q n i j k a w) (hr : w ≤ r) (hr' : (r:ℝ)^20 ≤ exp w) :
    Window.Prepared q n t r ((w:ℝ)^32) (auxGate q n i j k a) := by
  have hw := h.radius
  have hw' : 1 ≤ (w:ℝ) := by linarith
  have hr₀ : (w:ℝ) ≤ r := Nat.cast_le.mpr hr
  have hr₁ : 0 < (r:ℝ) := by linarith
  refine ⟨_,h.support,h.energy,h.error.trans ?_,h.small.trans ?_⟩
  · rw [le_div_iff₀ (by positivity),mul_right_comm,mul_right_comm _ _ ((r:ℝ)^20)]
    gcongr
    · exact h.density.le
    · exact h.mass
    rw [exp_neg,← div_eq_inv_mul]
    exact (div_le_one_of_le₀ hr' (exp_pos _).le).trans (one_le_pow₀ hw')
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg h.density.le _)
    apply mul_le_mul_of_nonneg_right _ h.mass
    apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ (one_le_pow₀ hw')))
    exact exp_le_exp.mpr ((pow_le_pow_right₀ hw' (by decide : 20 ≤ 400)).trans
      (pow_le_pow_left₀ (by positivity) hr₀ _))



lemma Ready.few (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : (S.card:ℝ) ≤ exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖trial i j k q n a w x‖^2) ≤
      exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  have hp := h.density
  have hm := h.mass
  have h₁ := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun x => ‖trial i j k q n a w x‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    show ∀ x : ℝ, (x^2)^2=x^4 by intro x;ring] at h₁
  have h₂ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (f:=fun x => ‖trial i j k q n a w x‖^4)
    (fun _ _ _ => by positivity)).trans h.small
  apply le_of_sq_le_sq _ (by positivity)
  apply h₁.trans
  apply (mul_le_mul hs h₂ (by positivity) (by positivity)).trans
  have he : exp (-((w:ℝ)^25)) * exp ((w:ℝ)^20) ≤ exp (-(w:ℝ))^2 := by
    rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    have hw := h.radius
    have hw' : 1 ≤ (w:ℝ) := by linarith
    have h₃ : 3 ≤ (w:ℝ)^5 := by linarith only [hw,le_self_pow₀ hw' (by decide : 5 ≠ 0)]
    linarith only [le_self_pow₀ hw' (by decide : 20 ≠ 0),
      mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ (w:ℝ)^20 by positivity)]
  convert mul_le_mul_of_nonneg_right he (sq_nonneg (totalMass (q.F n)*q.density)) using 1
  · field_simp
    <;> ring
  · ring

lemma Ready.sparse (h : Ready q n i j k a w) (S : Finset (Γ n))
    (hs : ((S ∩ q.selCenters (inner t) n).card:ℝ) ≤
      exp (-((w:ℝ)^25)) * totalMass (q.F n)/q.density) :
    (∑ x ∈ S, ‖auxGate q n i j k a x‖^2) ≤
      4 * exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
  let f := auxGate q n i j k a
  let g := trial i j k q n a w
  have he : (∑ x ∈ S, ‖g x‖^2) ≤ exp (-(w:ℝ)) * totalMass (q.F n) * q.density := by
    rw [← sum_subset (inter_subset_left (s₂:=q.selCenters (inner t) n))
      (fun x hx hx' => by rw [show g x = 0 from h.support' x
        (fun hh => hx' (mem_inter.mpr ⟨hx,hh⟩)),norm_zero]; norm_num)]
    exact h.few _ hs
  have hd := (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun x => ‖f x-g x‖^2) (fun _ _ _ => sq_nonneg _)).trans h.error
  have hh (x) : ‖f x‖^2 ≤ 2 * ‖f x-g x‖^2 + 2 * ‖g x‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add (f x) (g x)) 2).trans
    nlinarith [sq_nonneg (‖f x-g x‖ - ‖g x‖)]
  apply (sum_le_sum fun x _ => hh x).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [he,hd]


end Gate

end Aux
end
end Seven
end

