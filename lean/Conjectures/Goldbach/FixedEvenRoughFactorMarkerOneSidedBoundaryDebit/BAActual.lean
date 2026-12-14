import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BAPlane
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BDSign
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSCuts
open Finset Filter
open scoped Classical Topology
namespace Debit
noncomputable section

open PrimeSimplex

def miss (x : ℕ) := ∀ p ∈ Ioc (x/2) x, p.Prime → ¬(2*x-p).Prime

def actual (x : ℕ) := (∑ n ∈ rough x, a x n * W x n)/Z x
def score (x : ℕ) := (∑ n ∈ rough x, (a x n - Boundary.b x n)*W x n)/Z x

lemma score_eq (x : ℕ) : score x = actual x - Boundary.model x := by
  change score x = actual x - (∑ n ∈ rough x, Boundary.b x n * W x n)/Z x
  simp only [score,sub_mul,sum_sub_distrib,sub_div,actual]

lemma a_nonneg (x n : ℕ) : 0 ≤ a x n :=
  ite_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Boundary.series_pos x).le) le_rfl

variable {x n p : ℕ}

def squares (x : ℕ) := (Icc 1 (Nat.sqrt x)).image (fun i => i*i)

lemma repeated (hx : p*p ≤ x) (hp : p.Prime) : p*p ∈ squares x :=
  mem_image.mpr ⟨p,mem_Icc.mpr ⟨hp.pos,Nat.le_sqrt.mpr hx⟩,rfl⟩

lemma squares_card (x : ℕ) : ((squares x).card:ℝ) ≤ (x:ℝ)^(1/2:ℝ) := by
  unfold squares
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel,← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show (Nat.sqrt x)^2 ≤ x by rw [sq]; exact Nat.sqrt_le _)

lemma square_sum (hx : 2 ≤ x) :
    (∑ n ∈ squares x, a x n)/Z x ≤
      (4/(2*Boundary.constant)) * ((Real.log x)^2 / (x:ℝ)^(1/2:ℝ)) := by
  have hu := Boundary.const_pos
  have hx' : (1:ℝ) < x := by exact_mod_cast (show 1 < x from hx)
  have hl := Real.log_pos hx'
  have hm (n : ℕ) : a x n ≤ (2*Real.log x)/(2*Boundary.constant) := by
    unfold a
    split
    · rename_i hp
      apply div_le_div₀ (by positivity) _ (by positivity) (Boundary.series_lb x)
      apply le_trans (Real.log_le_log (by exact_mod_cast hp.pos :
        (0:ℝ) < (↑(2*x-n:ℕ):ℝ)) (Nat.cast_le.mpr (Nat.sub_le _ _)))
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hx : (2:ℝ) ≤ x)]
    · positivity
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun n (_ : n ∈ squares x) => hm n)
    (Z_pos hx).le)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (squares_card x) (by positivity : 0 ≤ 2*Real.log x/(2*Boundary.constant))) (Z_pos hx).le)
  unfold Z
  rw [← Real.sqrt_eq_rpow]
  exact le_of_eq (by field_simp;rw [Real.sq_sqrt (by positivity)];ring)

lemma square_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (∑ n ∈ squares x, a x n)/Z x ≤ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
  have hl := (h.comp tendsto_natCast_atTop_atTop).const_mul (4/(2*Boundary.constant))
  simp only [Function.comp_def,mul_zero,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hl
  filter_upwards [eventually_ge_atTop 2,hl.eventually (gt_mem_nhds he)] with x hx hh
  exact (square_sum hx).trans (le_of_lt hh)

lemma distinct_pair {q : ℕ} (hc : Context x n) (hi : n ∈ Ioc (x/2) x)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (he : n = p*q) (hb : Debit.β < t x p) :
    n ∈ select pairFace x := by
  let u : Fin (1+1) → ℕ := ![p,q]
  have hu : primes u := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
  have hu' : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact rfl
    · exact (hlt.ne h).elim
    · exact (hlt.ne.symm h).elim
    · exact rfl
  have hnum : num u = n := by simp [num,Fin.prod_univ_two,u,he]
  have hs : Squarefree n := hnum ▸ (num_sqfree hu).mpr hu'
  refine mem_filter.mpr ⟨hi,hs,u,hu',hnum,hu,pair_iff.mpr ⟨?_,?_⟩⟩
  · intro i
    have hpu : p ≤ u i := by
      fin_cases i
      · exact le_rfl
      · exact hlt.le
    exact hb.le.trans ((t_mono hc.hx hp.pos hpu).trans (Marker.t_le hc.hx hi _))
  have hl := Real.log_pos (by exact_mod_cast hc.hn : (1:ℝ) < n)
  unfold coords
  rw [← sum_div,← Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hu i).ne_zero),
    ← Nat.cast_prod,←show num u = ∏ i, u i from rfl,hnum,div_self hl.ne']

def positive (x : ℕ) := (rough x).filter (fun n => 0 < a x n * W x n)

lemma support (hc : ∀ n ∈ rough x, Context x n) (hm : miss x) :
    positive x ⊆ select pairFace x ∪ squares x := by
  intro n hn
  obtain ⟨hr,ht⟩ := mem_filter.mp hn
  have hh := hc n hr
  have hi := (mem_filter.mp hr).1
  have hw := pos_of_mul_pos_right ht (a_nonneg _ _)
  have hp : (2*x-n).Prime := by
    by_contra h
    simp [a,h] at ht
  rcases (classification hh hw).2 with h | ⟨p,q,hp',hq,hle,he,hv⟩
  · exact (hm n hi h hp).elim
  rcases hle.eq_or_lt with heq|hlt
  · subst q
    subst n
    exact mem_union_right _ (repeated (mem_Ioc.mp hi).2 hp')
  · exact mem_union_left _ (distinct_pair hh hi hp' hq hlt he.symm hv)

lemma actual_finite (hx : 2 ≤ x) (hc : ∀ n ∈ rough x, Context x n) (hm : miss x) :
    actual x ≤ (∑ n ∈ select pairFace x, a x n)/Z x +
      (∑ n ∈ squares x, a x n)/Z x := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Z_pos hx).le
  trans ∑ n ∈ positive x, a x n
  · have hd := sum_filter_add_sum_filter_not (rough x) (fun n => 0 < a x n * W x n)
      (fun n => a x n * W x n)
    rw [← hd]
    apply le_trans (add_le_of_nonpos_right (sum_nonpos fun n hn =>
      le_of_not_gt (mem_filter.mp hn).2))
    apply sum_le_sum
    intro n hn
    obtain ⟨hr,ht⟩ := mem_filter.mp hn
    exact mul_le_of_le_one_right (a_nonneg x n)
      (classification (hc n hr) (pos_of_mul_pos_right ht (a_nonneg _ _))).1
  apply le_trans (sum_le_sum_of_subset_of_nonneg (support hc hm) (fun _ _ _ => a_nonneg ..))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => a_nonneg ..)

theorem actual_upper {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, miss x → actual x ≤ K + ε := by
  filter_upwards [eventually_ge_atTop 2,eventually_context,
    pair_upper (half_pos he),square_small (half_pos he)] with x hx hc hp hs hm
  exact (actual_finite hx hc hm).trans ((add_le_add hp hs).trans_eq (by ring))

theorem debit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, miss x → score x ≤ K - Boundary.model x + ε := by
  filter_upwards [actual_upper he] with x h hm
  rw [score_eq]
  linarith [h hm]

end
end Debit
