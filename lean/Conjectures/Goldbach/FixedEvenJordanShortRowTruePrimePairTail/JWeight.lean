import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JReflection
open Real Finset JordanPeel
open scoped Classical
noncomputable section
namespace JT
open RootPrime (H)
variable {x k n b r : ℕ} {s : ℝ} {p : Fin k → ℕ} {U : Finset ℕ}

def delta (s v : ℝ) := 1-exp (-s*v)
def weight (x : ℕ) (s : ℝ) (r : ℕ) := delta s (u x r)*mark x s r
def fare (x : ℕ) (s : ℝ) := 8*cR*s^2*x/(log x)^2
def fee (x : ℕ) (s : ℝ) (b : ℕ) := fare x s * (log b/b)

lemma wpos (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hr : 0<u x r) : 0 ≤ weight x s r :=
  mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr.le))) (mark_nn hx hs r)

lemma fee_pos (x : ℕ) (s : ℝ) (b : ℕ) : 0 ≤ fee x s b := by
  have hh := log_natCast_nonneg b
  have := cR_pos
  unfold fee fare
  positivity

lemma dprice (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hb : b∈P x r) :
    delta s (u x r) ≤ 2*s*log b/log x := by
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  apply le_trans (b:=s*u x r)
  · unfold delta
    linarith only [add_one_le_exp (-s*u x r)]
  unfold u
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [mul_le_mul_of_nonneg_left (log_price hb) (by linarith : 0 ≤ s)]

lemma price (hx : 16≤(x:ℝ)) (n : ℕ) : a x n ≤ 2*log x/S x := by
  have hx2 : (2:ℝ)≤x := by linarith
  have hx0 : (0:ℝ)<x := by linarith
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  have hs := zero_le_one.trans (series x)
  unfold a
  split
  · rename_i h
    apply div_le_div_of_nonneg_right _ hs
    apply le_trans (log_le_log (Nat.cast_pos.mpr h.pos : (0:ℝ)<(N x-n : ℕ))
      (Nat.cast_le.mpr (Nat.sub_le (N x) n)))
    unfold N
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hx0.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) hx2]
  positivity

lemma product_quote (hx : 16≤(x:ℝ)) (p : Fin k → ℕ) (r : ℕ) :
    (∏ i, a x (p i*r)) ≤ (2*log x/S x)^k := by
  apply le_trans (prod_le_prod₀ (fun i _ => (term_bounds _ _).1) (fun i _ => price hx (p i*r)))
  rw [prod_const,card_univ,Fintype.card_fin]

lemma cancel (hx : 16≤(x:ℝ)) (hk : k≤2) (b n : ℕ) (s : ℝ) :
    (cR*((x:ℝ)/b)/(log x)^(k+1)*(s*S x^k*H n)) *
      (2*s*log b/log x*(2*log x/S x)^k) ≤ fee x s b * H n := by
  have h0 : 0<S x := zero_lt_one.trans_le (series x)
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  have h1 : (2:ℝ)^k ≤ 4 := by interval_cases k <;> norm_num
  have h2 : (S x)^k*(2*log x/S x)^k = 2^k*(log x)^k := by
    rw [←mul_pow,mul_div_cancel₀ _ h0.ne',mul_pow]
  apply le_trans (b:=(2:ℝ)^k/4 * (fee x s b * H n))
  · apply le_of_eq
    unfold fee fare
    rw [pow_succ,div_pow,mul_pow]
    field_simp
    ring
  apply mul_le_of_le_one_left (mul_nonneg (fee_pos _ _ _) (hn n))
  linarith only [h1]

lemma weighted (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hk : 1≤k) (hk' : k≤2) (hn : diffs p n)
    (hp : ∀ i, (p i).Prime) (hb : 0<b) (hu : (b:ℝ)≤√x)
    (hr : ∀ r∈U, 1≤r ∧ 0<u x r ∧ b∈P x r ∧ ∀ i, p i∈P x r) :
    (∑ r∈U,weight x s r * ∏ i,a x (p i*r)) ≤ fee x s b * H n := by
  let V := U.filter fun r => ∀ i, (N x-p i*r).Prime
  have he : (∑ r∈V,weight x s r * ∏ i,a x (p i*r)) =
      (∑ r∈U,weight x s r * ∏ i,a x (p i*r)) := by
    apply sum_subset (filter_subset _ _)
    intro r h hv
    have h' : ¬∀ i, (N x-p i*r).Prime := fun hh => hv (mem_filter.mpr ⟨h,hh⟩)
    obtain ⟨i,hi⟩ := not_forall.mp h'
    rw [prod_eq_zero (mem_univ i) (by simp [a,hi]),mul_zero]
  have hm {l r : ℕ} (h : 1≤r) (ht : l∈P x r) : l*r≤x := by
    have hu' := (prime_mem ht).2.2
    rw [X,le_div_iff₀ (Nat.cast_pos.mpr h)] at hu'
    exact_mod_cast hu'
  have hv : ∀ r∈V, 1≤r ∧ b*r≤x ∧ ∀ i, p i*r≤x ∧ (N x-p i*r).Prime := by
    intro r h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,_,h4,h5⟩ := hr r h1
    exact ⟨h3,hm h3 h4,fun i => ⟨hm h3 (h5 i),h2 i⟩⟩
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  have hs0 : 0 < s := by linarith
  have hz := zero_le_one.trans (series x)
  have ht := log_natCast_nonneg b
  rw [←he]
  apply le_trans _ (cancel hx hk' b n s)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (reflection hx hs hk hk' hn hp hb hu hv) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun r h => ?_
  obtain ⟨_,h1,h2,_⟩ := hr r (mem_filter.mp h).1
  rw [←mul_assoc]
  apply mul_le_mul _ (product_quote hx p r)
    (prod_nonneg fun i _ => (term_bounds _ _).1) (mul_nonneg (mark_nn hx hs r) (by positivity))
  rw [weight,mul_comm]
  exact mul_le_mul_of_nonneg_left (dprice hx hs h2) (mark_nn hx hs r)

end JT
