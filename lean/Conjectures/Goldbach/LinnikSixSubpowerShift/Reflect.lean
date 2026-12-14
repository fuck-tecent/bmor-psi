import Conjectures.Goldbach.LinnikSixSubpowerShift.Base
import Conjectures.Goldbach.LinnikSixSubpowerShift.Moment

namespace LinnikShort
open Finset Filter
noncomputable section

def odds (n : ℕ) := (range (n+1)).filter Odd

lemma reflect_mem {n m : ℕ} (he : Even n) (hm : m ∈ odds n) :
    n-m ∈ odds n ∧ n-(n-m) = m := by
  obtain ⟨hl,ho⟩ := mem_filter.mp hm
  have := mem_range.mp hl
  rcases he with ⟨k,hk⟩
  rcases ho with ⟨j,hj⟩
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),⟨k-j-1,by omega⟩⟩,by omega⟩

lemma reflect_sum {n : ℕ} (he : Even n) (f : ℕ → ℝ) :
    ∑ m ∈ odds n, f (n-m) = ∑ m ∈ odds n, f m := by
  exact sum_bij' (fun m _ => n-m) (fun m _ => n-m)
    (fun _ hm => (reflect_mem he hm).1) (fun _ hm => (reflect_mem he hm).1)
    (fun _ hm => (reflect_mem he hm).2) (fun _ hm => (reflect_mem he hm).2) (fun _ _ => rfl)

lemma reflection {n : ℕ} (he : Even n) (f : ℕ → ℝ) (a : ℝ) :
    2*a*(∑ m ∈ odds n, f m) - (odds n).card*a^2 -
      (∑ m ∈ odds n, (f m-a)^2) ≤ ∑ m ∈ odds n, f m*f (n-m) := by
  have h := sum_nonneg (s := odds n) (f := fun m => (f m + f (n-m) - 2*a)^2)
    (fun m _ => sq_nonneg _)
  have e (m) : (f m + f (n-m) - 2*a)^2 =
      (f m-a)^2 + (f (n-m)-a)^2 + 2*(f m*f (n-m)) -
        2*a*(f m+f (n-m)) + 2*a^2 := by ring
  simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  rw [sum_const,nsmul_eq_mul,reflect_sum he f,reflect_sum he (fun m => (f m-a)^2)] at h
  linarith only [h]

def energy (n L : ℕ) :=
  ∑ m ∈ odds n, (rr L m-2*(L:ℝ)^3)^2

lemma reflected_mass {n L : ℕ} {δ : ℝ} (he : Even n)
    (h₁ : (1-δ/4)*(L:ℝ)^3*n ≤ ∑ m ∈ odds n, rr L m)
    (h₂ : energy n L ≤ (1-δ)*2*(n:ℝ)*(L:ℝ)^6) :
    δ*n*(L:ℝ)^6 ≤ ∑ m ∈ odds n, rr L m*rr L (n-m) := by
  have hcard : ((odds n).card:ℝ)*2 = n := by
    rcases he with ⟨m,rfl⟩
    unfold odds
    rw [← two_mul,card_odd_range]
    push_cast; ring
  refine le_trans ?_ (reflection he (rr L) (2*(L:ℝ)^3))
  unfold energy at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (L:ℝ)^3),h₂,
    congrArg (fun t : ℝ => t*(L:ℝ)^6) hcard]

lemma triple {L m : ℕ} (h : rr L m ≠ 0) :
    ∃ p a b c : ℕ, p.Prime ∧ a ∈ Icc 1 L ∧ b ∈ Icc 1 L ∧ c ∈ Icc 1 L ∧
      m = p+(2^a+2^b+2^c) := by
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c,hc,h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp : (m-(2^a+2^b+2^c)).Prime := by
    by_contra hn
    exact h (by simp [pw,hn])
  exact ⟨_,a,b,c,hp,ha,hb,hc,by have := hp.pos; omega⟩

lemma pair {n L : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 ≤ ε)
    (hk : (L:ℝ)+3 ≤ (Nat.log 2 n:ℝ)*ε)
    (h : (∑ m ∈ odds n, rr L m * rr L (n-m)) ≠ 0) : Represents n ε := by
  obtain ⟨m,hm,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  have hmn : m < n+1 := mem_range.mp (mem_filter.mp hm).1
  obtain ⟨p,a,b,c,hp',ha,hb,hc,hs⟩ := triple (left_ne_zero_of_mul hp)
  obtain ⟨q,d,e,f,hq,hd,he,hf,ht⟩ := triple (right_ne_zero_of_mul hp)
  simp only [mem_Icc] at ha hb hc hd he hf
  let v : Fin 6 → ℕ := ![a-1,b-1,c-1,d-1,e-1,f-1]
  have hv : ∀ i, v i + 1 ≤ L := by
    intro i
    fin_cases i <;> simp [v] <;> omega
  refine ⟨p,q,hp',hq,v,?_,binary_bound hn hε hk hv⟩
  simp [v,Fin.sum_univ_succ,Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,
    Nat.sub_add_cancel hc.1,Nat.sub_add_cancel hd.1,Nat.sub_add_cancel he.1,
    Nat.sub_add_cancel hf.1]
  omega

end
end LinnikShort
