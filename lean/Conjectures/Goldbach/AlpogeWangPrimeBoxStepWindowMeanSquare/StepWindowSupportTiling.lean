import Mathlib

open Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowSupportTiling

theorem sum_bands {M : Type*} [AddCommMonoid M] (r m : ℕ) (f : ℕ → M) :
    (∑ n ∈ Finset.Ico r (2^m*r), f n) =
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (2^j*r), f (2^j*r+i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have ha : r ≤ 2^m*r := le_mul_of_one_le_left r.zero_le (one_le_pow₀ (by decide))
    have hb : 2^m*r ≤ 2^(m+1)*r := Nat.mul_le_mul_right _ (pow_le_pow_right' (by decide : (1:ℕ)≤2) (by omega))
    rw [← Finset.sum_Ico_consecutive f ha hb]
    congr 1
    have he : 2^(m+1)*r = 2^m*r+2^m*r := by rw [pow_succ]; ring
    rw [Finset.sum_Ico_eq_sum_range, he, Nat.add_sub_cancel_left]

theorem band_base (X : ℕ) (hX : 64 ≤ X) :
    let R := X/32
    1 ≤ R ∧ X ≤ 64*R ∧ 64*R ≤ 2*X := by
  intro R
  have h1 : 32*R + (Nat.mod X 32) = X := Nat.div_add_mod X 32
  have hm := Nat.mod_lt X (by decide : 0 < 32)
  omega

theorem band_contains (X h : ℕ) (hX : 64 ≤ X) (hh : h ≤ X/32) (s : ℤ)
    (hW : ∃ j < h, ((X : ℝ)/4) ≤ (s+(j : ℤ) : ℤ) ∧
      ((s+(j : ℤ) : ℤ) : ℝ) ≤ X) :
    (X/32 : ℕ) ≤ s-1 ∧ s-1 < (64*(X/32) : ℕ) := by
  obtain ⟨j,hj,hlo,hhi⟩ := hW
  have hg : (s+(j : ℤ) : ℤ) ≤ (X : ℤ) := by exact_mod_cast hhi
  have hl : (X : ℤ) ≤ 4*(s+(j : ℤ)) := by
    have hp := (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp hlo
    have he : (X : ℝ) ≤ 4*((s+(j : ℤ) : ℤ) : ℝ) := by linarith
    exact_mod_cast he
  have h1 : 32*(X/32) + (Nat.mod X 32) = X := Nat.div_add_mod X 32
  have h2 := band_base X hX
  omega

theorem chunk_length (X d H : ℕ) (hX : 64 ≤ X) (hd : 0 < d) (hH : d*H ≤ X) :
    let R := X/32
    let K := max 1 (R/d)
    H ≤ 128*K ∧ ((d ≤ R ∧ d*K ≤ R) ∨ (R < d ∧ K = 1)) := by
  intro R K
  have hR := band_base X hX
  by_cases hh : d ≤ R
  · have hD : 1 ≤ R/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
    have hk : K = R/d := max_eq_right hD
    have hdiv := Nat.div_add_mod R d
    have hmod := Nat.mod_lt R hd
    have hdk : d*K ≤ R := by rw [hk]; omega
    have hR': R < (K+1)*d := by rw [hk,Nat.add_mul,one_mul,Nat.mul_comm (R/d) d]; omega
    have hK1 : 1 ≤ K := by rwa [hk]
    have hf : (K+1)*d ≤ (2*K)*d := Nat.mul_le_mul_right _ (by omega)
    have hbig : d*H ≤ d*(128*K) := calc
      _ ≤ X := hH
      _ ≤ 64*R := hR.2.1
      _ ≤ 64*((2*K)*d) := Nat.mul_le_mul_left 64 (hR'.le.trans hf)
      _ = _ := by ring
    exact ⟨(Nat.le_of_mul_le_mul_left hbig hd),Or.inl ⟨hh,hdk⟩⟩
  · have hr : R < d := lt_of_not_ge hh
    have hk : K=1 := by dsimp [K]; rw [Nat.div_eq_of_lt hr]; rfl
    have hbig : d*H ≤ d*(64*1) := calc
      _ ≤ X := hH
      _ ≤ 64*R := hR.2.1
      _ ≤ 64*d := Nat.mul_le_mul_left _ hr.le
      _ = _ := by ring
    have h64 := Nat.le_of_mul_le_mul_left hbig hd
    rw [hk]
    exact ⟨by omega, Or.inr ⟨hr,rfl⟩⟩

end StepWindowSupportTiling
end
