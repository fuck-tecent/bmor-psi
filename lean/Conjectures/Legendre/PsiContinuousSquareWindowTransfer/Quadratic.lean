import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Sifting

noncomputable section
namespace WindowSieve
open Finset Real

def z (u d n : ℕ) := if d ∣ n then wt (sieve u) u d else 0

lemma div_err {d : ℕ} (hd : 0 < d) (A : ℕ) : (A:ℝ)/d - 1 ≤ (↑(A/d):ℝ) := by
  rw [sub_le_iff_le_add,div_le_iff₀ (show (0:ℝ) < d by exact_mod_cast hd), add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := A) hd).le

lemma count {A B d : ℕ} (hab : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun i => d ∣ i)).card:ℝ) - ((B:ℝ)-A)*(d:ℝ)⁻¹| ≤ 1 := by
  have he : ((Ioc A B).filter (fun i => d ∣ i)).card + A/d = B/d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← Nat.Ioc_filter_dvd_card_eq_div]
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_union,mem_filter,mem_Ioc]
      omega
    · refine disjoint_left.mpr fun i h h' => ?_
      exact (mem_Ioc.mp (mem_filter.mp h).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h').1).2
  have he' := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_add] at he'
  rw [← div_eq_mul_inv,sub_div,abs_le]
  have hA : (↑(A/d):ℝ) ≤ (A:ℝ)/d := Nat.cast_div_le
  have hB : (↑(B/d):ℝ) ≤ (B:ℝ)/d := Nat.cast_div_le
  constructor <;> linarith [div_err hd A,div_err hd B]

variable {u A B d e : ℕ}

lemma pairBound (hu : 1 ≤ u) (hab : A ≤ B) (hd : d ∈ D u) (he : e ∈ D u) :
    (∑ n ∈ Ioc A B, z u d n * z u e n) ≤
      ((B:ℝ)-A) * (wt (sieve u) u d * wt (sieve u) u e * (sieve u).nu (Nat.lcm d e)) + 1 := by
  let l := Nat.lcm d e
  have hl : l ∣ factors u := Nat.lcm_dvd (dvdP hd) (dvdP he)
  have hs := (smooth u).squarefree_of_dvd hl
  have hz (n : ℕ) : z u d n * z u e n =
      if l ∣ n then wt (sieve u) u d * wt (sieve u) u e else 0 := by
    by_cases h1 : d ∣ n <;> by_cases h2 : e ∣ n <;>
      simp [l,Nat.lcm_dvd_iff,z,h1,h2]
  simp_rw [hz]
  rw [← sum_filter, sum_const,nsmul_eq_mul,
    show (sieve u).nu (Nat.lcm d e) = (l:ℝ)⁻¹ from nuEval hs]
  have h := count hab (Nat.pos_of_ne_zero hs.ne_zero)
  have h' : |wt (sieve u) u d * wt (sieve u) u e| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (wt_bound hu hd) (abs_nonneg _) (wt_bound hu he)
  have hb := mul_le_one₀ h (abs_nonneg _) h'
  rw [← abs_mul] at hb
  linarith [(abs_le.mp hb).2]

lemma squareBound (hu : 1 ≤ u) (hab : A ≤ B) :
    (∑ n ∈ Ioc A B, (∑ d ∈ D u, z u d n)^2) ≤
      ((B:ℝ)-A) / total (sieve u) u + (u:ℝ)^2 := by
  have h (n : ℕ) : (∑ d ∈ D u, z u d n)^2 =
      ∑ d ∈ D u, ∑ e ∈ D u, z u d n * z u e n := by
    rw [sq,sum_mul]
    simp_rw [mul_sum]
  simp_rw [h]
  rw [sum_comm]
  have H := sum_le_sum (s := D u) fun d hd =>
    sum_le_sum (s := D u) fun e he => pairBound hu hab hd he
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at H
  refine le_trans ?_ (le_trans H ?_)
  · exact le_of_eq (sum_congr rfl fun d _ => sum_comm)
  · have ho := optimum (sieve u) hu
    change (∑ d ∈ D u, ∑ e ∈ D u, _) = _ at ho
    rw [ho,mul_one_div, sq]
    have hc : ((D u).card:ℝ) ≤ u := Nat.cast_le.mpr (cardD u)
    exact add_le_add le_rfl (mul_self_le_mul_self (by positivity) hc)

lemma primeBound (hu : 1 ≤ u) (ha : u ≤ A) (hab : A ≤ B) :
    (((Ioc A B).filter Nat.Prime).card:ℝ) ≤
      ((B:ℝ)-A) / total (sieve u) u + (u:ℝ)^2 := by
  rw [← sum_boole]
  refine le_trans (sum_le_sum ?_) (squareBound hu hab)
  intro n hn
  split
  · rename_i hp
    have he : (∑ d ∈ D u, z u d n) = 1 := by
      rw [sum_eq_single_of_mem 1 (show 1 ∈ D u from mem_one (sieve u) hu)]
      · rw [z,ite_eq_left (one_dvd _),wt_one _ hu]
      · intro d hd hne
        unfold z
        apply ite_eq_right
        intro h
        have he := (hp.dvd_iff_eq hne).mp h
        have hd' : d ≤ u := (mem_filter.mp hd).2
        exact (hd'.trans_lt (ha.trans_lt (mem_Ioc.mp hn).1)).ne he.symm
    rw [he,one_pow]
  · exact sq_nonneg _

end WindowSieve
