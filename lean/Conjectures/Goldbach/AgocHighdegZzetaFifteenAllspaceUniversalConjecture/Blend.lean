import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.RealTable

/- Adapted from @zhengjieji, Seven, 30 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- Blend
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end

-- PreLayers
section
open Finset Filter Real NumberField CMGold
open scoped Classical
namespace Fifteen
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
end Fifteen
end

-- BlendThin
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end

-- BlendProd
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end

-- BlendPay
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end

-- BlendStep
section
open scoped Classical
open Finset Real Filter
namespace Fifteen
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
end Fifteen
end
