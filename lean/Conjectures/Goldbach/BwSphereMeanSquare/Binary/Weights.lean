import Mathlib

namespace SpBW
open Finset
open scoped Classical
noncomputable section

def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def term (a : ℤ) (d : ℕ) (u : ℕ → ℤ) (j : ℕ) := e ((a : ℝ) * ((u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ))

def sym (z : ℕ → ℂ) (S : Finset ℕ) (k : ℕ) : ℂ := ∑ A ∈ S.powersetCard k, ∏ i ∈ A, z i

lemma e_add (x y : ℝ) : e (x+y) = e x * e y := by
  simp only [e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma e_norm (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e
  push_cast
  rw [show (2:ℂ)*Real.pi*n*Complex.I = n*(2*Real.pi*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

end
end SpBW

namespace SpBW
open Finset

private theorem sym_insert_succ (z : ℕ → ℂ) (S : Finset ℕ) (i k : ℕ) (hi : i ∉ S) :
    sym z (insert i S) (k+1) = sym z S (k+1) + z i * sym z S k := by
  have hout (A : Finset ℕ) (hA : A ∈ S.powersetCard k) : i ∉ A :=
    fun hin => hi ((mem_powersetCard.mp hA).1 hin)
  have hd : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert i)) := by
    apply disjoint_left.mpr
    intro A hA hA'
    obtain ⟨B, _, rfl⟩ := mem_image.mp hA'
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self i B))
  have he : Set.InjOn (insert i) (↑(S.powersetCard k) : Set (Finset ℕ)) := by
    intro A hA B hB h
    have he' := congrArg (fun T : Finset ℕ => T.erase i) h
    simpa [hout A hA, hout B hB] using he'
  unfold sym
  rw [powersetCard_succ_insert hi, sum_union hd, sum_image he, mul_sum]
  congr 1
  exact sum_congr rfl fun A hA => prod_insert (hout A hA)

theorem sym_rec (z : ℕ → ℂ) (S : Finset ℕ) (i j k : ℕ)
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    sym z (insert i (insert j S)) (k+1) = sym z S (k+1) + (z i + z j) * sym z S k +
      (if k = 0 then 0 else z i * z j * sym z S (k-1)) := by
  rw [sym_insert_succ z (insert j S) i k (by simp [hij, hi]), sym_insert_succ z S j k hj]
  cases k with
  | zero =>
    have hz (T : Finset ℕ) : sym z T 0 = 1 := by simp [sym]
    rw [ite_eq_left rfl, hz, hz]
    ring
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), sym_insert_succ z S j k hj, Nat.succ_sub_one]
    ring

theorem weight (n k : ℕ) (hk : k+1 ≤ n+2) :
    (Nat.choose n (k+1) : ℝ) + 2 * Nat.choose n k +
      (if k = 0 then 0 else (Nat.choose n (k-1) : ℝ)) = Nat.choose (n+2) (k+1) := by
  rw [Nat.choose_succ_succ' (n+1) k, Nat.choose_succ_succ' n k]
  cases k with
  | zero =>
    rw [ite_eq_left rfl, Nat.choose_zero_right, Nat.choose_zero_right]
    push_cast
    ring
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one, Nat.choose_succ_succ' n k]
    push_cast
    ring

private theorem first_choice (n k : ℕ) :
    ((n:ℝ)+2) * Nat.choose (n+1) k = (Nat.choose (n+2) (k+1) : ℝ) * (k+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq (n+1) k

theorem single_weight (n k : ℕ) (hk : k+1 ≤ n+2) :
    (Nat.choose n k : ℝ) * (n+2) * (n+1) =
      (Nat.choose (n+2) (k+1) : ℝ) * (k+1) * ((n:ℝ)+1-k) := by
  have hs := congrArg (fun m : ℕ => (m:ℝ)) (Nat.choose_mul_succ_eq n k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n+1)] at hs
  push_cast at hs
  rw [mul_comm (Nat.choose n k : ℝ), mul_assoc, hs, ← mul_assoc, first_choice]

theorem double_weight (n k : ℕ) (hk : k+1 ≤ n+2) :
    (if k = 0 then 0 else (Nat.choose n (k-1) : ℝ)) * ((n:ℝ)+2) * (n+1) =
      (Nat.choose (n+2) (k+1) : ℝ) * ((k:ℝ)+1) * k := by
  have hs : ((n:ℝ)+1) * (if k = 0 then 0 else (Nat.choose n (k-1) : ℝ)) =
      (Nat.choose (n+1) k : ℝ) * k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.succ_sub_one]
      exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [← first_choice, mul_assoc ((n:ℝ)+2), ← hs]
  ring

theorem zero_weight (n k : ℕ) (hk : k+1 ≤ n+2) :
    (Nat.choose n (k+1) : ℝ) * (n+2) * (n+1) =
      (Nat.choose (n+2) (k+1) : ℝ) * ((n:ℝ)+1-k) * ((n:ℝ)-k) := by
  linear_combination ((n:ℝ)+2) * ((n:ℝ)+1) * weight n k hk -
    2 * single_weight n k hk - double_weight n k hk

end SpBW

namespace SpBW
open Finset
open scoped Classical
noncomputable section

private lemma exp_short {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    Real.exp x ≤ 1+2*x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  apply (div_le_iff₀ (by linarith : 0 < 1-x)).mpr
  nlinarith

lemma cost {H c q m K L r : ℝ} (hH : 0 < H) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hcap : 16*c*H^2 ≤ 1-q) (hm : 0 ≤ m) (hmH : m ≤ H)
    (hk : 0 ≤ K) (hK : K ≤ H) (hl : 0 ≤ L) (hL : L ≤ H)
    (hr : 0 ≤ r) (hrH : r ≤ 2*H) :
    Real.exp (-c*m*(K*L-r)) ≤ Real.exp (-c*(m+1)*K*L) * (1+2*c*(K*L+m*r)) := by
  have hu : K*L+m*r ≤ 3*H^2 := by
    nlinarith only [mul_le_mul hK hL hl hH.le,mul_le_mul hmH hrH hr hH.le]
  have he : c*(K*L+m*r) ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left hu hc,hcap,hq]
  rw [show -c*m*(K*L-r) = -c*(m+1)*K*L + c*(K*L+m*r) by ring,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_assoc 2]
  exact exp_short (by positivity) he

lemma mass_estimate {H c q m K L A B C T : ℝ}
    (hH : 0 < H) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hcap : 16*c*H^2 ≤ 1-q) (hm : 0 ≤ m) (hmH : m ≤ H)
    (hk : 1 ≤ K) (hl : 0 ≤ L) (hn : K+L ≤ H)
    (hB : 0 ≤ B) (ht : A+2*B+C=T)
    (h₀ : A*K = B*(L-1)) (h₂ : C*L = B*(K-1))
    (h₁ : B*(K+L)*(K+L-1) = T*K*L) :
    A*(1+2*c*(K*L+m*(2*K))) + 2*q*B*(1+2*c*(K*L+m*(K+L-1))) +
      C*(1+2*c*(K*L+m*(2*L))) ≤ T := by
  have hx : (K+L)*(K+L-1)+m*(4*(K+L)-6) ≤ 5*H^2 := by
    have hu := mul_le_mul hn (show K+L-1 ≤ H by linarith) (by linarith) hH.le
    nlinarith only [hu,mul_le_mul hmH hn (by linarith) hH.le,hm]
  have hy : c*((K+L)*(K+L-1)+m*(4*(K+L)-6)) ≤ 1-q := by
    linarith only [mul_le_mul_of_nonneg_left hx hc,hcap,hq']
  have hz : A*(K*L+m*(2*K))+2*B*(K*L+m*(K+L-1))+C*(K*L+m*(2*L)) =
      B*((K+L)*(K+L-1)+m*(4*(K+L)-6)) := by
    linear_combination K*L*ht + (2*m)*h₀ + (2*m)*h₂ - h₁
  have ht' : 0 ≤ K*L+m*(K+L-1) := by
    have := show 0 ≤ K by linarith
    have := show 0 ≤ K+L-1 by linarith
    exact add_nonneg (by positivity) (mul_nonneg hm this)
  have hz' := mul_le_mul_of_nonneg_left hy hB
  have hqB := mul_le_mul_of_nonneg_right hq' (mul_nonneg (mul_nonneg hB hc) ht')
  linarith only [hz',congrArg (fun z => c*z) hz,ht,hqB]

end
end SpBW
