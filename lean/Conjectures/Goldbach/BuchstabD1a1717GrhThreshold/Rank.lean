import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Algebra
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Squares

open OC Finset ChenMass
open scoped Classical
namespace Wedge717

variable {N p m : ℕ}

theorem rank_bound (hn : 1 < N) (hm : 0 < m) (hu : m ≤ N)
    (hr : ∀ q ∈ m.primeFactorsList, (N:ℝ)^(9/100:ℝ) ≤ (q:ℝ)) :
    m.primeFactorsList.length ≤ 11 := by
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have aux (l : List ℕ) (hl : ∀ q ∈ l, (N:ℝ)^(9/100:ℝ) ≤ (q:ℝ)) :
      ((N:ℝ)^(9/100:ℝ))^l.length ≤ (l.prod:ℝ) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons,List.length_cons,pow_succ',Nat.cast_mul]
      exact mul_le_mul (hl a (by simp)) (ih (fun q hq => hl q (by simp [hq])))
        (by positivity) (by positivity)
  have h := aux _ hr
  rw [Nat.prod_primeFactorsList hm.ne', ← Real.rpow_mul_natCast (by positivity)] at h
  have h' := h.trans (Nat.cast_le.mpr hu)
  conv_rhs at h' => rw [← Real.rpow_one (N:ℝ)]
  have ht := (Real.rpow_le_rpow_left_iff h1).mp h'
  by_contra! hbad
  have : (12:ℝ) ≤ m.primeFactorsList.length := by exact_mod_cast hbad
  linarith

theorem info (he : Even N) (hp : p ∈ inputs N) :
    p < N ∧ p.Prime ∧ ¬p ∣ N ∧
    ∀ q ∈ (N-p).primeFactorsList, (N:ℝ)^(9/100:ℝ) ≤ (q:ℝ) := by
  obtain ⟨hp',hpq,hpn,h⟩ := mem_filter.mp (mem_picked he hp)
  exact ⟨mem_range.mp hp',hpq,hpn,fun q hq =>
    h q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)⟩

theorem regular (he : Even N) (hp : p ∈ inputs N) (hs : p ∉ squareCost N) :
    applies N p := by
  obtain ⟨hN,hq,hnd,hr⟩ := info he hp
  have hs' := fun h => hs (mem_filter.mpr ⟨mem_range.mpr hN,h⟩)
  refine ⟨hq,hnd,by have : N-p ≠ 1 := fun h => hs' (Or.inl h); omega,?_,hr⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hpr hd
  rw [← sq] at hd
  have hdiv := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
  exact hs' (.inr ⟨q, hr q ((Nat.mem_primeFactorsList (by omega : N-p ≠ 0)).mpr
    ⟨hpr,hdiv⟩),hd⟩)

theorem ordinary_of_short (hp : p < N) (hpr : p.Prime) (hm : 2 ≤ N-p)
    (hl : (N-p).primeFactorsList.length ≤ 2) : p ∈ ordinary N := by
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,?_⟩
  have hv := Nat.prod_primeFactorsList (by omega : N-p ≠ 0)
  have hq : ∀ q ∈ (N-p).primeFactorsList, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize (N-p).primeFactorsList = l at *
  match l with
  | [] => simp at hv; omega
  | [q] =>
    simp at hv
    exact ⟨1,q,.inl rfl,hq q (by simp),(hq q (by simp)).pos,by rw [one_mul]; omega⟩
  | [q,r] =>
    simp at hv
    have ha := hq q (by simp)
    have hb := hq r (by simp)
    rcases le_total q r with h|h
    · exact ⟨q,r,.inr ha,hb,h,by omega⟩
    · exact ⟨r,q,.inr hb,ha,h,by rw [mul_comm]; omega⟩
  | _::_::_::_ => simp at hl

end Wedge717
