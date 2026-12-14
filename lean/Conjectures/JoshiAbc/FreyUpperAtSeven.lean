import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

namespace FreyUpperAtSevenHeightProof
private theorem height {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      Real.log ((a : ℝ) + b) ≤ (1 + e) * Real.log (((a*b*(a+b)).primeFactors.prod id : ℕ) : ℝ) + C := by
  obtain ⟨K, hK⟩ := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul e he
  refine ⟨Real.log K, ?_⟩
  intro a b ha hb hab
  have hac : Nat.Coprime a (a+b) := Nat.coprime_self_add_right.mpr hab
  have hbc : Nat.Coprime b (a+b) := Nat.coprime_add_self_right.mpr hab.symm
  have hp : ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
    rw [Set.pairwise_insert]
    refine ⟨Set.pairwise_pair.mpr (fun _ => ⟨hbc,hbc.symm⟩), ?_⟩
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hab,hab.symm⟩
    · exact ⟨hac,hac.symm⟩
  have ht := hK a b (a+b) ha hb (by omega) hp rfl
  let R : ℝ := ((a*b*(a+b)).primeFactors.prod id : ℕ)
  have hr : 0 < R := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have hx : (0:ℝ) < ((a+b:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : 0 < K := pos_of_mul_pos_left (hx.trans ht) (Real.rpow_pos_of_pos hr (1+e)).le
  have hlog : Real.log (((a+b:ℕ):ℝ)) ≤ Real.log (K * R ^ (1+e)) :=
    Real.log_le_log hx ht.le
  rw [Nat.cast_add, Real.log_mul hk.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at hlog
  exact hlog.trans_eq (add_comm _ _)

private theorem frey {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2 ≤
        (1 + e) * Real.log (((a*b*(a+b)).primeFactors.prod id : ℕ) : ℝ) + C := by
  obtain ⟨C,hC⟩ := height he
  refine ⟨C + Real.log 16 / 2, ?_⟩
  intro a b ha hb hab
  have h : Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2)) ≤ Real.log (16*((a:ℝ)+b)^2) := by
    apply Real.log_le_log (by positivity)
    nlinarith [show 0 ≤ (a:ℝ)*b by positivity]
  rw [Real.log_mul (by norm_num : (16:ℝ) ≠ 0)
    (by positivity : ((a:ℝ)+b)^2 ≠ 0), Real.log_pow] at h
  push_cast at h
  linarith [hC a b ha hb hab]

end FreyUpperAtSevenHeightProof

open FreyUpperAtSevenHeightProof

theorem Conjectures.JoshiAbc.FreyUpperAtSeven : (let rad := fun (n : ℕ) => n.primeFactors.prod id; let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∃ K : ℝ, ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → Real.log (16*((a:ℝ)^2+a*b+(b:ℝ)^2))/2 ≤ (15/8 : ℝ)*r a b+K) := by
  intro rad r
  have h := frey (show (0:ℝ) < 7/8 by norm_num)
  rw [show (1:ℝ)+7/8=15/8 by norm_num] at h
  exact h
