import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Slicing

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

open Real

theorem avg_prod (hg : Regular g s) (f : ι → ℝ) :
    avg g s (fun d => ∏ i ∈ d, f i) = ∏ i ∈ s, (1-g i+g i*f i) := by
  calc
    _ = V g s * ∑ d ∈ s.powerset, ∏ i ∈ d, odds g i * f i := by
      rw [avg,mul_sum]
      exact sum_congr rfl fun d _ => by rw [prod_mul_distrib,prob,coeff,mul_assoc]
    _ = _ := by
      rw [← prod_one_add,V,← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      rw [mul_add,mul_one,← mul_assoc,hg.odds_eq hi]

theorem exp_line {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : exp r ≤ 1 + 7/4 * r := by
  have h := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ 0) hr
    (sub_nonneg.mpr hr') (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero,exp_zero] at h
  linarith [mul_le_mul_of_nonneg_left exp_one_lt_d9.le hr]

theorem avg_exp (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    avg g s (fun d => exp (wt w d)) ≤ exp (7/4 * ∑ i ∈ s, g i * w i) := by
  simp only [wt,exp_sum]
  rw [avg_prod hg,mul_sum,exp_sum]
  apply prod_le_prod₀
  · exact fun i hi => add_nonneg (hg.pos hi).le (mul_nonneg (hg i hi).1 (exp_pos _).le)
  intro i hi
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left (exp_line (hw i hi).1 (hw i hi).2) (hg i hi).1]

theorem tail_exp (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1)
    (hw' : (∑ i ∈ s, g i * w i) ≤ 161/10) :
    avg g s (fun d => bit (39 < wt w d)) ≤ 1/10000 := by
  apply (mul_le_mul_iff_right₀ (exp_pos 39)).mp
  rw [← avg_mul]
  refine le_trans ?_ ((avg_exp hg hw).trans ?_)
  · refine avg_mono hg fun d _ => ?_
    by_cases h : 39 < wt w d
    · rw [bit_yes h,mul_one]
      exact exp_le_exp.mpr h.le
    rw [bit_no h,mul_zero]
    exact (exp_pos _).le
  apply le_trans (exp_le_exp.mpr (show 7/4 * ∑ i ∈ s, g i * w i ≤ 29 by linarith))
  rw [show (39:ℝ) = 29 + (10:ℕ)*1 by norm_num,exp_add,exp_nat_mul,mul_assoc]
  have h : (2.7:ℝ)^10 ≤ exp 1 ^10 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  exact le_mul_of_one_le_right (exp_pos 29).le (by linarith)

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

variable {k : ι → ℕ} {n : ℕ}

def idx (k : ι → ℕ) (d : Finset ι) : ℕ := ∑ i ∈ d, k i
def pmf (g : ι → ℝ) (s : Finset ι) (k : ι → ℕ) (n : ℕ) :=
  avg g s (fun d => bit (idx k d = n))

theorem pmf_nonneg (hg : Regular g s) (k : ι → ℕ) (n : ℕ) :
    0 ≤ pmf g s k n := avg_nonneg hg fun _ _ => bit_nonneg _

theorem pmf_zero (hg : Regular g s) (k : ι → ℕ) :
    pmf g s k 0 = V g (s.filter (fun i => 0 < k i)) := by
  have he (d : Finset ι) :
      bit (idx k d = 0) = ∏ i ∈ d, (if k i = 0 then (1:ℝ) else 0) := by
    rw [idx,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),prod_boole]
    unfold bit
    split_ifs <;> rfl
  simp_rw [pmf,he]
  rw [avg_prod hg,V,prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : k i = 0
  · simp [h]
  simp [h,Nat.pos_of_ne_zero h]

theorem pmf_sum (g : ι → ℝ) (s : Finset ι) (k : ι → ℕ) (N : ℕ) :
    (∑ n ∈ range (N+1), pmf g s k n) = avg g s (fun d => bit (idx k d ≤ N)) := by
  unfold pmf
  rw [← avg_sum]
  have he (d : Finset ι) : (∑ n ∈ range (N+1), bit (idx k d = n)) =
      bit (idx k d ≤ N) := by
    by_cases h : idx k d ≤ N
    · rw [bit_yes h,sum_eq_single_of_mem (idx k d) (mem_range.mpr (by omega))]
      · exact bit_yes rfl
      exact fun j _ hj => bit_no (Ne.symm hj)
    rw [bit_no h]
    refine sum_eq_zero fun j hj => bit_no ?_
    have := mem_range.mp hj
    omega
  simp_rw [he]

theorem pmf_erase [DecidableEq ι] (hg : Regular g s) (hi : i ∈ s)
    (k : ι → ℕ) (n : ℕ) : pmf g s k n - g i ≤ pmf g (s.erase i) k n := by
  have hs : Regular g (insert i (s.erase i)) := by rwa [insert_erase hi]
  nth_rw 1 [← insert_erase hi]
  rw [pmf,avg_insert (notMem_erase _ _) hs]
  have ht := hg.sub (erase_subset i s)
  have hb : avg g (s.erase i) (fun d => bit (idx k (insert i d) = n)) ≤ 1 :=
    avg_le ht fun _ _ => bit_le _
  have hx := pmf_nonneg ht k n
  unfold pmf at *
  linarith [mul_le_mul_of_nonneg_left hb (hg i hi).1,mul_nonneg (hg i hi).1 hx]

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

theorem sum_fibers {κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ) (k : ι → κ) (f : ι → ℝ) :
    (∑ j ∈ t, ∑ i ∈ s with k i = j, f i) = ∑ i ∈ s with k i ∈ t, f i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : k i ∈ t
  · rw [ite_eq_left h,sum_eq_single_of_mem (k i) h]
    · exact ite_eq_left rfl
    exact fun j _ hj => ite_eq_right (Ne.symm hj)
  rw [ite_eq_right h]
  refine sum_eq_zero fun j hj => ite_eq_right ?_
  rintro rfl
  exact h hj

theorem sum_fibers_eq {κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ) (k : ι → κ)
    (f : ι → ℝ) (h : ∀ i ∈ s, k i ∈ t) :
    (∑ j ∈ t, ∑ i ∈ s with k i = j, f i) = ∑ i ∈ s, f i := by
  rw [sum_fibers,filter_true_of_mem h]

theorem sum_fibers_le {κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ) (k : ι → κ)
    (f : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) :
    (∑ j ∈ t, ∑ i ∈ s with k i = j, f i) ≤ ∑ i ∈ s, f i := by
  rw [sum_fibers]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => h i hi

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

variable {k : ι → ℕ} {n : ℕ}

theorem pmf_bias [DecidableEq ι] (hg : Regular g s) (k : ι → ℕ) (n : ℕ) :
    (n:ℝ) * pmf g s k n =
    ∑ i ∈ s, (k i:ℝ) * (g i * avg g (s.erase i)
      (fun d => bit (idx k (insert i d) = n))) := by
  rw [← size_bias hg (fun i => (k i:ℝ)) (fun d => bit (idx k d = n))]
  rw [pmf,← avg_mul]
  have he (d : Finset ι) : wt (fun i => (k i:ℝ)) d = idx k d := by
    simp [wt,idx]
  simp_rw [he]
  unfold avg
  refine sum_congr rfl fun d hd => ?_
  dsimp only
  by_cases h : idx k d = n
  · rw [h]
  simp only [bit_no h,mul_zero]

theorem shift_bit [DecidableEq ι] (s : Finset ι) (g : ι → ℝ)
    (k : ι → ℕ) (i : ι) (hn : k i ≤ n) :
    avg g (s.erase i) (fun d => bit (idx k (insert i d) = n)) =
    pmf g (s.erase i) k (n-k i) := by
  unfold pmf avg
  refine sum_congr rfl fun d hd => ?_
  dsimp only
  have h : i ∉ d := fun h => notMem_erase _ _ (mem_powerset.mp hd h)
  rw [idx,idx,sum_insert h,show (k i + ∑ a ∈ d, k a = n) ↔ (∑ a ∈ d, k a = n-k i) by omega]

theorem pmf_lower (hg : Regular g s) (D : ℕ) (A : ℕ → ℝ)
    (ha : ∀ j < n, A j ≤ pmf g s k j) {δ : ℝ}
    (hs : ∀ i ∈ s, 0 < k i → g i ≤ δ) :
    (∑ j ∈ Icc 1 (min n D),
      (j:ℝ) * (∑ i ∈ s with k i = j, g i) * (A (n-j) - δ)) ≤ (n:ℝ) * pmf g s k n := by
  rw [pmf_bias hg]
  refine le_trans ?_ (sum_fibers_le s (Icc 1 (min n D)) k _ ?_)
  · apply sum_le_sum
    intro j hj
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i hm
    obtain ⟨hi,rfl⟩ := mem_filter.mp hm
    have hx := (le_min_iff.mp hj2).1
    rw [shift_bit _ _ _ _ hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((sub_le_sub (ha _ (by omega)) (hs i hi hj1)).trans (pmf_erase hg hi k _))
      (hg i hi).1) (Nat.cast_nonneg _)
  exact fun i hi => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hg i hi).1
    (avg_nonneg (hg.sub (erase_subset i s)) (fun _ _ => bit_nonneg _)))

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

variable {k : ι → ℕ} {n : ℕ}

theorem cdf_discrete (hg : Regular g s) {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ 1)
    (hc' : (∑ i ∈ s, g i * c i) ≤ 161/10)
    {D M u : ℝ} (hd : 0 < D) (hm : 0 ≤ M)
    (hw : ∀ i ∈ s, D * w i ≤ ((k i:ℝ) + c i) * M)
    (hn : ((n:ℝ)+39)*M ≤ D*u) :
    (∑ t ∈ range (n+1), pmf g s k t) - 1/10000 ≤ cdf g w s u := by
  rw [sub_le_iff_le_add,pmf_sum,cdf_avg]
  apply le_trans _ (add_le_add le_rfl (tail_exp hg hc hc'))
  rw [← avg_add]
  refine avg_mono hg fun d hs => ?_
  by_cases he : idx k d ≤ n
  · rw [bit_yes he]
    by_cases h : 39 < wt c d
    · rw [bit_yes h]
      exact le_add_of_nonneg_left (bit_nonneg _)
    have h₁ : D * wt w d ≤ ((idx k d:ℝ) + wt c d) * M := by
      rw [idx,Nat.cast_sum,wt,wt,mul_sum,← sum_add_distrib,sum_mul]
      exact sum_le_sum fun i hi => hw i (hs hi)
    have h₂ : wt w d ≤ u :=
      (mul_le_mul_iff_right₀ hd).mp (h₁.trans ((mul_le_mul_of_nonneg_right
        (add_le_add (Nat.cast_le.mpr he) (le_of_not_gt h)) hm).trans hn))
    rw [bit_yes h₂]
    exact le_add_of_nonneg_right (bit_nonneg _)
  rw [bit_no he]
  exact add_nonneg (bit_nonneg _) (bit_nonneg _)

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

open Filter Topology

def Minorant (D N : ℕ) (A : ℕ → ℝ) : Prop :=
  ∀ n ∈ Icc 1 N, 0 < A n →
    (n:ℝ)*A n < ∑ j ∈ Icc 1 (min n D), 2*A (n-j)

theorem pmf_eventually {D N : ℕ} {A : ℕ → ℝ}
    {S : ℝ → Finset ι} {K : ℝ → ι → ℕ} {δ : ℝ → ℝ}
    (ha : Minorant D N A)
    (hr : ∀ᶠ L in atTop, Regular g (S L))
    (hi : ∀ᶠ L in atTop, A 0 ≤ pmf g (S L) (K L) 0)
    (hp : ∀ j ∈ Icc 1 D,
        Tendsto (fun L => (j:ℝ)*(∑ i ∈ S L with K L i = j, g i)) atTop (𝓝 2))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ᶠ L in atTop, ∀ i ∈ S L, 0 < K L i → g i ≤ δ L) :
    ∀ᶠ L in atTop, ∀ n ≤ N, A n ≤ pmf g (S L) (K L) n := by
  have h : ∀ n ≤ N, ∀ᶠ L in atTop, A n ≤ pmf g (S L) (K L) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hz : n = 0
      · exact hz.symm ▸ hi
      by_cases hpos : 0 < A n
      · have ht : Tendsto (fun L => ∑ j ∈ Icc 1 (min n D),
              (j:ℝ) * (∑ i ∈ S L with K L i = j, g i) * (A (n-j) - δ L))
            atTop (𝓝 (∑ j ∈ Icc 1 (min n D), 2*A (n-j))) := by
          apply tendsto_finsetSum
          intro j hj
          have hj' : j ∈ Icc 1 D := by
            obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
            exact mem_Icc.mpr ⟨h₁,(le_min_iff.mp h₂).2⟩
          simpa only [sub_zero] using (hp j hj').mul (hδ.const_sub (A (n-j)))
        have hpast : ∀ᶠ L in atTop, ∀ j ∈ range n, A j ≤ pmf g (S L) (K L) j :=
          (eventually_all_finset _).mpr fun j hj => ih j (mem_range.mp hj) (by
            have := mem_range.mp hj
            omega)
        filter_upwards [hr,hs,hpast,ht.eventually_const_lt
          (ha n (mem_Icc.mpr ⟨by omega,hn⟩) hpos)] with L hreg small past hlt
        have hl := pmf_lower hreg D A (n := n) (fun j hj => past j (mem_range.mpr hj)) small
        exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : 0 < (n:ℝ))).mp
          (hlt.le.trans hl)
      filter_upwards [hr] with L hreg
      exact (not_lt.mp hpos).trans (pmf_nonneg hreg _ _)
  simpa only [mem_range,Nat.lt_succ_iff] using
    (eventually_all_finset (range (N+1)) (p := fun n L => A n ≤ pmf g (S L) (K L) n)).mpr
      (fun n hn => h n (by simpa using hn))

end Mine41
end
