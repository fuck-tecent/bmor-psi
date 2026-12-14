import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- Apply the constant form of abc proved by OpenAI and ported to this project
-- by aeterrno-amora (c469840e89). The logarithmic and height deductions are local.
private theorem log_bound_WeakAbc (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      Real.log ((a : ℝ) + b) ≤
        (1 + ε) * Real.log (((a*b*(a+b)).primeFactors.prod id : ℕ) : ℝ) + C := by
  obtain ⟨K, hk⟩ := Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul ε hε
  refine ⟨Real.log K, ?_⟩
  intro a b ha hb hab
  have hac : Nat.Coprime a (a+b) := Nat.coprime_self_add_right.mpr hab
  have hbc : Nat.Coprime b (a+b) := Nat.coprime_add_self_right.mpr hab.symm
  have hp : ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | exact hab | exact hab.symm | exact hac |
        exact hac.symm | exact hbc | exact hbc.symm
  have hc : 0 < a+b := by omega
  have h := hk a b (a+b) ha hb hc hp rfl
  let R : ℝ := (((a*b*(a+b)).primeFactors.prod id : ℕ) : ℝ)
  have hr : 0 < R := Nat.cast_pos.mpr (Finset.prod_pos fun _ ht => Nat.pos_of_mem_primeFactors ht)
  have hpow := Real.rpow_pos_of_pos hr (1+ε)
  have hc' : (0 : ℝ) < ↑(a+b : ℕ) := Nat.cast_pos.mpr hc
  have hkpos : 0 < K := pos_of_mul_pos_left (hc'.trans h) hpow.le
  have hlog := Real.log_le_log hc' h.le
  change Real.log (↑(a+b : ℕ)) ≤ Real.log (K * R ^ (1+ε)) at hlog
  rw [Nat.cast_add, Real.log_mul hkpos.ne' hpow.ne', Real.log_rpow hr, add_comm (Real.log K)] at hlog
  exact hlog

theorem Conjectures.JoshiAbc.WeakAbc : (let rad := fun (n : ℕ) => n.primeFactors.prod id; let h := fun (a b : ℕ) => Real.log ((a:ℝ)+b); let r := fun (a b : ℕ) => Real.log (rad (a*b*(a+b))); ∃ B C : ℝ, 1 < B ∧ ∀ a b : ℕ, 0<a → 0<b → Nat.Coprime a b → h a b ≤ B*r a b+C) := by
  intro rad h r
  obtain ⟨C, hC⟩ := log_bound_WeakAbc 1 zero_lt_one
  exact ⟨1+1, C, by norm_num, hC⟩
