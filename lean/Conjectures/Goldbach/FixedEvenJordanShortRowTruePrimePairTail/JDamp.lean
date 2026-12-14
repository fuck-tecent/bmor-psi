import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JScale
open Real Finset RootPrime JHarmonic
open scoped Classical
noncomputable section
namespace JT
variable {x y s : ℝ} {l r : ℕ} {T : Finset ℕ}
def alpha (x s : ℝ) (l : ℕ) := exp (-s*(log l/log x))
def damp (x s : ℝ) (l : ℕ) := 1-alpha x s l/l
def mark (x s : ℝ) (r : ℕ) := ∏ l∈r.primeFactors, (1-alpha x s l)

lemma alpha_ok (hx : 16≤x) (hs : 1 ≤ s) (l : ℕ) : 0≤alpha x s l ∧ alpha x s l≤1 := by
  have hl := log_pos (show 1<x by linarith)
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (div_nonneg (log_natCast_nonneg _) hl.le))⟩

lemma mark_nn (hx : 16≤x) (hs : 1 ≤ s) (r : ℕ) : 0 ≤ mark x s r :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (alpha_ok hx hs _).2

lemma test_mark (hx : 16≤x) (hs : 1 ≤ s) (hv : V T) (hr : 1≤r) :
    mark x s r ≤ test T (alpha x s) r := by
  refine prod_le_prod_of_subset_of_le_one₀ ?_ (fun l _ => sub_nonneg.mpr (alpha_ok hx hs l).2)
    (fun l _ _ => sub_le_self _ (alpha_ok hx hs l).1)
  intro l hl
  exact Nat.mem_primeFactors.mpr ⟨(hv _ (mem_filter.mp hl).1).1,(mem_filter.mp hl).2,by omega⟩

lemma damp_lb (hx : 16≤x) (hs : 1 ≤ s) (l : ℕ) : base l ≤ damp x s l :=
  sub_le_sub_left (div_le_div_of_nonneg_right (alpha_ok hx hs _).2 (by positivity)) _

lemma damp_loc (hx : 16≤x) (hs : 1 ≤ s) (hl : l.Prime) :
    damp x s l ≤ base l*exp ((2*s/log x)*(log l/l)) := by
  have hl0 : (0:ℝ)<l := Nat.cast_pos.mpr hl.pos
  have hl1 : (2:ℝ)≤l := by exact_mod_cast hl.two_le
  have hb := lower hl
  have h0 := log_pos (show 1<x by linarith)
  have ha : 1-alpha x s l ≤ s*(log l/log x) := by
    unfold alpha
    linarith only [Real.add_one_le_exp (-s*(log l/log x))]
  have h1 : 0 ≤ s*(log l/log x) :=
    mul_nonneg (by linarith) (div_nonneg (log_natCast_nonneg _) h0.le)
  have hm := mul_le_mul_of_nonneg_left hb h1
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith : 0≤base l))
  have he : damp x s l = base l+(1-alpha x s l)/l := by unfold base damp; ring
  rw [he,mul_add,mul_one,add_comm]
  apply add_le_add_left
  rw [div_le_iff₀ hl0,show base l * (2*s/log x*(log l/l))*l=2*(s*(log l/log x)*base l)
    by field_simp]
  linarith only [ha,hm]

lemma pool_mono {a b : ℝ} (h : a≤b) : pool a ⊆ pool b := by
  exact filter_subset_filter _ (Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h)))

lemma damp_bound (hx : 16≤x) (hs : 1 ≤ s) :
    (∏ l ∈ pool (scale x), damp x s l) ≤ (32/scale x)*(s*exp 4) := by
  have hy := scale_pos hx
  have hs0 : 0 < s := by linarith
  have hl := log_pos (show 1<x by linarith)
  let z := scale x/s
  have hz : 0<z := div_pos hy hs0
  have hd (l : ℕ) (hp : l.Prime) : 0≤damp x s l :=
    (by norm_num : (0:ℝ)≤1/2).trans ((lower hp).trans (damp_lb hx hs l))
  have e : (∏ l ∈ pool (scale x), damp x s l) ≤ ∏ l∈pool z,damp x s l := by
    apply prod_le_prod_of_subset_of_le_one₀ (pool_mono (div_le_self hy.le hs))
    · exact fun p hp => hd p (valid _ p hp).1
    exact fun p _ _ => sub_le_self _ (div_nonneg (alpha_ok hx hs p).1 (by positivity))
  apply e.trans
  apply le_trans (prod_le_prod₀ (fun p hp => hd p (valid _ p hp).1)
    (fun p hp => damp_loc hx hs (valid _ p hp).1))
  rw [prod_mul_distrib,←exp_sum,←mul_sum]
  have he : (2*s/log x)*(∑ l∈pool z,log l/l) ≤ 4 := by
    apply le_trans (mul_le_mul_of_nonneg_left (harmonic hz (Subset.refl _)) (by positivity))
    unfold z scale
    field_simp
    norm_num
  have he' := exp_le_exp.mpr he
  apply le_trans (mul_le_mul (base_pool hz) he' (exp_pos _).le (by positivity))
  unfold z
  exact le_of_eq (by field_simp)

end JT
