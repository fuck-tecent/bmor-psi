import Conjectures.Goldbach.Ogp12ErdosDistinct.EkModel

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Finset Real
noncomputable section

def delta (F : ℕ → ℝ) (n : ℕ) := F (n+1) - F n
def dif : ℕ → (ℕ → ℝ) → ℝ
  | 0, F => F 0
  | j+1, F => dif j (delta F)

lemma dif_bound {F : ℕ → ℝ} {B : ℝ} (h : ∀ n, |F n| ≤ B) (k : ℕ) : |dif k F| ≤ B*2^k := by
  induction k generalizing F B with
  | zero => simpa [dif] using h 0
  | succ k ih =>
    have hd (n : ℕ) : |delta F n| ≤ B+B := (abs_sub ..).trans (add_le_add (h _) (h _))
    rw [dif,pow_succ]
    exact (ih hd).trans_eq (by ring)

def poly (F : ℕ → ℝ) (k : ℕ) (A : Finset ℕ) := ∑ T ∈ A.powerset, if T.card < k then dif T.card F else 0
def layer (k : ℕ) (A : Finset ℕ) := ∑ T ∈ A.powerset, if T.card = k then (1 : ℝ) else 0

lemma brun {F : ℕ → ℝ} {B : ℝ} (h : ∀ n, |F n| ≤ B) (k : ℕ) (A : Finset ℕ) :
    |F A.card - poly F k A| ≤ B * 2^k * layer k A := by
  induction A using Finset.induction_on generalizing k F B with
  | empty =>
    have hn := (abs_nonneg _).trans (h 0)
    cases k <;> simp [poly,layer,dif,h]
    positivity
  | @insert p A hp ih =>
    cases k with
    | zero => simpa [poly,layer,← sum_filter] using h (insert p A).card
    | succ k =>
      have hp' : poly F (k+1) (insert p A) = poly F (k+1) A + poly (delta F) k A := by
        unfold poly
        rw [sum_powerset_insert hp]
        congr 1
        exact sum_congr rfl fun T ht => by
          simp only [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hp),dif,Nat.succ_lt_succ_iff]
      have hl : layer (k+1) (insert p A) = layer (k+1) A + layer k A := by
        unfold layer
        rw [sum_powerset_insert hp]
        congr 1
        exact sum_congr rfl fun T ht => by
          simp only [card_insert_of_notMem (notMem_mono (mem_powerset.mp ht) hp),Nat.succ.injEq]
      have hd (n : ℕ) : |delta F n| ≤ B+B := (abs_sub ..).trans (add_le_add (h _) (h _))
      rw [hp', hl,card_insert_of_notMem hp,show F (A.card+1) - (poly F (k+1) A + poly (delta F) k A) =
        (F A.card - poly F (k+1) A) + (delta F A.card - poly (delta F) k A) by unfold delta; ring]
      refine (abs_add_le ..).trans ((add_le_add (ih h (k+1)) (ih hd k)).trans_eq ?_)
      ring

variable {ι : Type*} {S : Finset ι} {P : Finset ℕ} {a : ι → ℝ} {A : ι → Finset ℕ} {w : ℕ → ℝ}

def incl (S : Finset ι) (a : ι → ℝ) (A : ι → Finset ℕ) (T : Finset ℕ) :=
  ∑ i ∈ S, a i * (if T ⊆ A i then 1 else 0)

lemma layer_sum (hA : ∀ i ∈ S, A i ⊆ P) (a : ι → ℝ) (F : Finset ℕ → ℝ) :
    (∑ i ∈ S, a i * ∑ T ∈ (A i).powerset, F T) = ∑ T ∈ P.powerset, incl S a A T * F T := by
  simp only [incl,sum_mul]
  rw [sum_comm (s := P.powerset)]
  refine sum_congr rfl fun i hi => ?_
  have he : (P.powerset.filter (· ⊆ A i)) = (A i).powerset := by
    ext T
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans (hA i hi)
  rw [← he,sum_filter,mul_sum]
  exact sum_congr rfl fun T _ => by split <;> simp

def approx (P : Finset ℕ) (b : Finset ℕ → ℝ) (F : ℕ → ℝ) (k : ℕ) :=
  ∑ T ∈ P.powerset, b T * (if T.card < k then dif T.card F else 0)
def kth (P : Finset ℕ) (b : Finset ℕ → ℝ) (k : ℕ) :=
  ∑ T ∈ P.powerset, b T * (if T.card = k then 1 else 0)
def joint (w : ℕ → ℝ) (T : Finset ℕ) := ∏ p ∈ T, w p

lemma approx_bound (hA : ∀ i ∈ S, A i ⊆ P) (ha : ∀ i ∈ S, 0 ≤ a i) {F : ℕ → ℝ}
    (hF : ∀ n, |F n| ≤ 1) (k : ℕ) :
    |(∑ i ∈ S, a i * F (A i).card) - approx P (incl S a A) F k| ≤ 2^k * kth P (incl S a A) k := by
  rw [approx,kth,← layer_sum hA a (fun T => if T.card < k then dif T.card F else 0),
    ← layer_sum hA a (fun T => if T.card = k then 1 else 0),← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (ha i hi),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_mul,poly,layer] using brun hF k (A i)) (ha i hi)

lemma model_approx (hw : good P w) {F : ℕ → ℝ} (hF : ∀ n, |F n| ≤ 1) (k : ℕ) :
    |avg P w F - approx P (joint w) F k| ≤ 2^k * kth P (joint w) k := by
  have he : ∀ T ∈ P.powerset, incl P.powerset (wt P w) id T = joint w T :=
    fun T ht => wt_joint (mem_powerset.mp ht) w
  have hh := approx_bound (S := P.powerset) (A := id) (P := P) (a := wt P w)
    (fun _ ht => mem_powerset.mp ht) (fun _ ht => wt_nn hw ht) hF k
  have he₁ : approx P (incl P.powerset (wt P w) id) F k = approx P (joint w) F k :=
    sum_congr rfl fun T ht => by rw [he T ht]
  have he₂ : kth P (incl P.powerset (wt P w) id) k = kth P (joint w) k :=
    sum_congr rfl fun T ht => by rw [he T ht]
  rw [he₁,he₂] at hh
  exact hh

lemma exp_prod (hw : good P w) {r : ℝ} (hr : 0 ≤ r) :
    (∑ T ∈ P.powerset, r^T.card * joint w T) ≤ exp (r * mu P w) := by
  rw [mu,mul_sum,exp_sum]
  calc
    _ = ∏ p ∈ P, (1+r*w p) := by simp only [prod_one_add,prod_mul_distrib,prod_const,joint]
    _ ≤ _ := prod_le_prod₀ (fun p hp => by have := (hw p hp).1; positivity)
      (fun p _ => by simpa [add_comm] using add_one_le_exp (r*w p))

lemma layer_bound (hw : good P w) (k : ℕ) : 2^k * kth P (joint w) k ≤ exp (4 * mu P w) / 2^k := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^k), mul_right_comm,← mul_pow,kth,mul_sum]
  refine le_trans ?_ (exp_prod hw (by norm_num : (0 : ℝ) ≤ 4))
  refine sum_le_sum fun T ht => ?_
  have hn : 0 ≤ joint w T := prod_nonneg fun p hp => (hw p (mem_powerset.mp ht hp)).1
  split
  · next he => rw [he,mul_one]; norm_num
  · rw [mul_zero,mul_zero]; positivity

def budget (P : Finset ℕ) (k : ℕ) (b d : Finset ℕ → ℝ) :=
  ∑ T ∈ P.powerset, if T.card ≤ k then |b T - d T| else 0

theorem compare (hA : ∀ i ∈ S, A i ⊆ P) (ha : ∀ i ∈ S, 0 ≤ a i) (hw : good P w)
    {F : ℕ → ℝ} (hF : ∀ n, |F n| ≤ 1) (k : ℕ) :
    |(∑ i ∈ S, a i * F (A i).card) - avg P w F| ≤
      2 * (2^k * budget P k (incl S a A) (joint w) + exp (4 * mu P w) / 2^k) := by
  let b := incl S a A
  let d := joint w
  have hpoly : |approx P b F k - approx P d F k| ≤ 2^k * budget P k b d := by
    rw [approx,approx,budget,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun T ht => ?_)
    rw [← sub_mul,abs_mul,mul_comm]
    by_cases hh : T.card < k
    · rw [ite_eq_left hh,ite_eq_left hh.le]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (dif_bound hF _).trans (by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hh.le)
    · rw [ite_eq_right hh,abs_zero,zero_mul]; split <;> positivity
  have hk : kth P b k - kth P d k ≤ budget P k b d := by
    rw [kth,kth,budget,← sum_sub_distrib]
    refine sum_le_sum fun T _ => ?_
    by_cases he : T.card = k
    · rw [ite_eq_left he,ite_eq_left he.le,mul_one,mul_one]; exact le_abs_self _
    · rw [ite_eq_right he,mul_zero,mul_zero,sub_self]; split <;> positivity
  have hv := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ 2^k by positivity)
  have hu := layer_bound hw k
  have ht := approx_bound hA ha hF k
  have hm := model_approx hw hF k
  dsimp only [b,d] at hpoly hv
  rw [abs_le] at hpoly ht hm ⊢
  constructor <;> linarith

lemma avg_tail (hw : good P w) (k : ℕ) :
    avg P w (fun n => if k ≤ n then 1 else 0) ≤ exp (mu P w) / 2^k := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^k),avg,sum_mul]
  calc
    _ ≤ ∑ T ∈ P.powerset, (∏ p ∈ T, 2*w p) * ∏ p ∈ P \ T, (1-w p) := by
      refine sum_le_sum fun T ht => ?_
      rw [prod_mul_distrib,prod_const,mul_assoc (2^T.card),mul_comm (2^T.card),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (wt_nn hw ht)
      split
      · next h => rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) h
      · rw [zero_mul]; positivity
    _ = ∏ p ∈ P, (1+w p) := by
      rw [← prod_add (fun p => 2*w p) (fun p => 1-w p)]
      exact prod_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [mu,exp_sum]
      exact prod_le_prod₀ (fun p hp => by have := (hw p hp).1; positivity)
        (fun p _ => by simpa [add_comm] using add_one_le_exp (w p))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
