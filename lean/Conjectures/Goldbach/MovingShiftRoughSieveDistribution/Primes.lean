import Mathlib

namespace Rough

open Filter Finset ArithmeticFunction

noncomputable section

private def psiAP (q a X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), vonMangoldt k

private lemma dyadic (X q a : ℕ) :
    psiAP q a (2*X) - psiAP q a X =
      ∑ k ∈ (Ioc X (2*X)).filter (fun k => k % q = a % q), vonMangoldt k := by
  have hi : Ioc X (2*X) = Ico (X+1) (2*X+1) := by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  simp only [psiAP,hi,sum_filter]
  rw [sub_eq_iff_eq_add]
  conv_rhs => rw [add_comm]
  exact (sum_range_add_sum_Ico (fun k => if k % q = a % q then vonMangoldt k else 0)
    (show X+1 ≤ 2*X+1 by omega)).symm

private lemma powers (N X q u : ℕ) (hX : 2*X ≤ N) (hN : 2 ≤ N) :
    |(psiAP q u (2*X) - psiAP q u X) -
      (∑ p ∈ ((Ioc X (2*X)).filter Nat.Prime).filter (fun p => p % q = u % q),
        Real.log p)| ≤ 2 * Real.sqrt N * Real.log N := by
  let S := (Ioc X (2*X)).filter (fun k => k % q = u % q)
  have swap : ((Ioc X (2*X)).filter Nat.Prime).filter (fun p => p % q = u % q) =
      S.filter Nat.Prime := by
    ext p
    simp only [S,mem_filter]
    tauto
  have eq (T : Finset ℕ) : (∑ k ∈ T, vonMangoldt k) - (∑ p ∈ T.filter Nat.Prime, Real.log p) =
      ∑ k ∈ T.filter (fun k => ¬ k.Prime), vonMangoldt k := by
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [h,vonMangoldt_apply_prime]
  rw [dyadic,swap,eq S,abs_of_nonneg (sum_nonneg fun _ _ => by simp)]
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=(N:ℝ)) (by exact_mod_cast (show 1 ≤ N by omega)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [S,mem_filter,mem_Ioc] at hp ⊢
    exact ⟨by omega,hp.2⟩
  · intro p _ _
    simp

private lemma error_le (C : ℝ) (hc : 0 < C) (N q T : ℕ)
    (hq : 0 < q) (qN : q ≤ N) (t2 : 2 ≤ T) (tN : T ≤ N) :
    C * Real.sqrt T * Real.log (2 * (q:ℝ) * T) ^ 2 ≤
      9 * C * Real.sqrt N * Real.log N ^ 2 := by
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast (t2.trans tN)
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have t1 : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have a : (1:ℝ) ≤ 2*q*T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) q1) t1
  have b : (2:ℝ)*q*T ≤ (N:ℝ)^3 := by
    rw [pow_succ, sq]
    gcongr
  have d := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at d
  norm_num at d
  calc
    _ ≤ C * Real.sqrt N * (3 * Real.log N)^2 := by
      have z := Real.log_nonneg a
      gcongr
    _ = _ := by ring

theorem primes (C : ℝ) (hc : 0 < C)
    (h : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X+1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X:ℝ)/(Nat.totient q:ℝ)| ≤
        C * Real.sqrt (X:ℝ) * (Real.log (2 * (q:ℝ) * (X:ℝ))) ^ 2) :
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ X : ℕ, Y ≤ 5*X → 2*X ≤ Y →
      ∀ q u : ℕ, 0 < q → q ≤ Y → Nat.Coprime u q →
      let P := (Finset.Ioc X (2*X)).filter Nat.Prime
      |(∑ p ∈ P.filter (fun p => p % q = u % q), Real.log p) -
        (X:ℝ)/(Nat.totient q:ℝ)| ≤ (18*C+2) * Real.sqrt (Y:ℝ) * Real.log (Y:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with N hN hl
  intro X hsmall xN q u hq qN cop
  have x2 : 2 ≤ X := by omega
  have ap (T : ℕ) (t2 : 2 ≤ T) (tN : T ≤ N) :
      |psiAP q u T - (T:ℝ)/(Nat.totient q:ℝ)| ≤ 9*C*Real.sqrt N * Real.log N ^ 2 :=
    le_trans (h q u T hq cop t2) (error_le C hc N q T hq qN t2 tN)
  have lo := abs_le.mp (ap X x2 (by omega))
  have hi := abs_le.mp (ap (2*X) (by omega) xN)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at hi
  have pp := abs_le.mp (powers N X q u xN (by omega))
  change 1 ≤ Real.log (N:ℝ) at hl
  have hlog : 2 * Real.sqrt N * Real.log N ≤ 2 * Real.sqrt N * Real.log N^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  change |(∑ p ∈ ((Ioc X (2*X)).filter Nat.Prime).filter (fun p => p % q = u % q),
    Real.log p) - (X:ℝ)/(Nat.totient q:ℝ)| ≤ _
  exact abs_le.mpr ⟨by linarith only [pp,lo,hi,hlog], by linarith only [pp,lo,hi,hlog]⟩

end
end Rough

