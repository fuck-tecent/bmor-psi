import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.SkolemSegreContactValuationAlgebra : ((∀ (N b : ℕ) (vz : Fin (N + 1) → ℤ) (vy : Fin (b + 1) → ℤ),
  let mz := Finset.univ.inf' Finset.univ_nonempty vz
  let my := Finset.univ.inf' Finset.univ_nonempty vy
  let Z := fun r i => (vz r - mz) + (vy i - my)
  (∀ r i, 0 ≤ Z r i) ∧ (∃ r i, Z r i = 0) ∧
  ((∀ r, 0 < Finset.univ.sum (Z r)) ↔ ∃ i j, vy i ≠ vy j)) ∧
(∀ (m : ℕ) (S : Finset ℕ) (Q : Fin m → Polynomial ℤ) (α : Fin m → ℤ) (n : ℕ),
  1 ≤ m → (∀ i, α i ≠ 0 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ (α i).natAbs → p ∈ S) →
  let P := fun i => Polynomial.eval (n : ℤ) (Q i)
  (∀ i, P i ≠ 0) →
  let y := fun i => P i * α i ^ n
  let B := Finset.univ.prod fun i => (P i).natAbs
  let contact := fun p : ℕ => Nat.Prime p ∧ p ∉ S ∧
    ∃ i j, padicValNat p (y i).natAbs ≠ padicValNat p (y j).natAbs
  let T := @Finset.filter ℕ contact (fun p => Classical.propDecidable (contact p)) B.primeFactors
  let H := Finset.univ.sum fun i => Real.log |(P i : ℝ)|
  (∀ p, contact p → p ∈ B.primeFactors) ∧ (∀ p, p ∈ T ↔ contact p) ∧
  (T.sum fun p => Real.log (p : ℝ)) ≤ H ∧
  H ≤ (Finset.univ.sum fun i => ((Q i).natDegree : ℝ)) * Real.log ((n : ℝ) + 2) +
    (Finset.univ.sum fun i => Real.log (max 1
      ((Finset.range ((Q i).natDegree + 1)).sum fun k => |((Q i).coeff k : ℝ)|))))) := by
  constructor
  · intro N b vz vy mz my Z
    obtain ⟨r₀, _, hr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty vz
    obtain ⟨i₀, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty vy
    change mz = vz r₀ at hr
    change my = vy i₀ at hi
    have hlo (r) (i) : 0 ≤ Z r i := by
      have h1 : mz ≤ vz r := Finset.inf'_le vz (Finset.mem_univ _)
      have h2 : my ≤ vy i := Finset.inf'_le vy (Finset.mem_univ _)
      dsimp only [Z]
      omega
    refine ⟨hlo, ⟨r₀, i₀, ?_⟩, ?_⟩
    · simp only [Z, hr, hi, sub_self, add_zero]
    constructor
    · intro h
      by_contra hnot
      have e (i) : vy i = vy i₀ := by
        by_contra ne
        exact hnot ⟨i,i₀,ne⟩
      have hz : ∑ i, Z r₀ i = 0 := Finset.sum_eq_zero fun i _ => by
        change vz r₀ - mz + (vy i - my) = 0
        rw [hr, hi, e i, sub_self, sub_self, add_zero]
      exact (h r₀).ne' hz
    · rintro ⟨i, j, ne⟩ r
      apply Finset.sum_pos' (fun k _ => hlo r k)
      have e : 0 < Z r i ∨ 0 < Z r j := by
        have p := hlo r i
        have q := hlo r j
        dsimp only [Z] at p q ⊢
        omega
      exact e.elim (fun h => ⟨i,Finset.mem_univ _,h⟩) (fun h => ⟨j,Finset.mem_univ _,h⟩)
  · intro m S Q α n _ hα P hP y B contact T H
    have hB : B ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Int.natAbs_ne_zero.mpr (hP i))
    have hin (p : ℕ) (h : contact p) : p ∈ B.primeFactors := by
      obtain ⟨hp,hs,i,j,hne⟩ := h
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hB⟩
      by_contra hd
      have hz (k) : padicValNat p (y k).natAbs = 0 := by
        rw [Nat.padicValNat_def]
        apply multiplicity_eq_zero_of_not_dvd
        dsimp only [y]
        rw [Int.natAbs_mul, Int.natAbs_pow]
        intro dvd
        rcases hp.dvd_mul.mp dvd with h1 | h2
        · exact hd (dvd_trans h1 (Finset.dvd_prod_of_mem
            (fun j => (P j).natAbs) (Finset.mem_univ k)))
        · exact hs ((hα k).2 p hp (hp.dvd_of_dvd_pow h2))
      exact hne ((hz i).trans (hz j).symm)
    let _ : DecidablePred contact := fun p => Classical.propDecidable (contact p)
    refine ⟨hin, ?_, ?_, ?_⟩
    · intro p
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨hin p h,h⟩⟩
    · have hs : T ⊆ B.primeFactors := Finset.filter_subset _ _
      have hd : (∏ p ∈ T, p) ∣ B :=
        (Finset.prod_dvd_prod_of_subset T B.primeFactors id hs).trans (Nat.prod_primeFactors_dvd B)
      have ht : ∀ p ∈ T, 0 < p := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1.pos
      have hpp (i) : 0 < |(P i : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (hP i))
      have hh : (B : ℝ) = ∏ i, |(P i : ℝ)| := by
        dsimp only [B]
        simp only [Nat.cast_prod, Nat.cast_natAbs, Int.cast_abs]
      have hp' : ∀ p ∈ T, 0 < (p : ℝ) := fun p hp => Nat.cast_pos.mpr (ht p hp)
      have hle : (∏ p ∈ T, (p : ℝ)) ≤ (B : ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hB) hd)
      have hl := Real.log_le_log (Finset.prod_pos hp') hle
      rw [hh, Real.log_prod (fun p hp => (hp' p hp).ne'),
        Real.log_prod (fun i _ => (hpp i).ne')] at hl
      exact hl
    · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      let d := (Q i).natDegree
      let c := fun k => |((Q i).coeff k : ℝ)|
      let L := (Finset.range (d+1)).sum c
      let x := (n : ℝ) + 2
      have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hx' : 0 < x := zero_lt_one.trans_le hx
      have hc : 0 < max 1 L := zero_lt_one.trans_le (le_max_left _ _)
      have hpow : 0 < x ^ d := pow_pos hx' d
      have hb : |(P i : ℝ)| ≤ x ^ d * max 1 L := by
        calc
          _ ≤ ∑ k ∈ Finset.range (d+1), c k * (n : ℝ)^k := by
            dsimp only [P]
            rw [Polynomial.eval_eq_sum_range]
            simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
            apply le_trans (Finset.abs_sum_le_sum_abs _ _)
            simp only [abs_mul, abs_pow, abs_of_nonneg hn, c,d,le_refl]
          _ ≤ L * x ^ d := by
            unfold L
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (pow_le_pow_left₀ hn (show (n:ℝ) ≤ x by dsimp [x]; linarith) k).trans
              (pow_le_pow_right₀ hx (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
          _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hpow.le
      have hlog := Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr (hP i))) hb
      rw [Real.log_mul hpow.ne' hc.ne', Real.log_pow] at hlog
      exact hlog
