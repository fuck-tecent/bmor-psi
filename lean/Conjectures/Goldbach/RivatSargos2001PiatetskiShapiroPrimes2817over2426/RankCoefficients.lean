import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankConvolution

/-! The grouped convolution coefficients have divisor size and remain
on a fixed multiple of the product of their coordinate heads. -/
namespace RivatSargos2001
open Finset ArithmeticFunction
open PSScratch.HeathBrown (shortMu shortMu_apply)
noncomputable section

def hbExp {r s : ℕ} (ef : FactorTuple r s) : Fin (r+s) → ℕ := Fin.append ef.1 ef.2

def hbHead {r s : ℕ} (ef : FactorTuple r s) (u : Finset (Fin (r+s))) : ℕ :=
  ∏ i ∈ u, 2^(hbExp ef i)

theorem hbHead_pos {r s : ℕ} (ef : FactorTuple r s) (u : Finset (Fin (r+s))) : 0 < hbHead ef u := by
  unfold hbHead
  positivity

theorem hb_atom_bin {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (i : Fin (r+s)) {n : ℕ}
    (hne : hbAtom z ef i n ≠ 0) :
    Nat.log 2 n = hbExp ef i ∧ (i.val < r → n ≤ z) := by
  revert hne
  refine Fin.addCases (motive := fun i => hbAtom z ef i n ≠ 0 →
    Nat.log 2 n = hbExp ef i ∧ (i.val < r → n ≤ z)) ?_ ?_ i
  · intro j hn
    simp only [hbAtom,hbExp,Fin.append_left] at hn ⊢
    change (if Nat.log 2 n=ef.1 j then shortMu z n else 0) ≠ 0 at hn
    by_cases h : Nat.log 2 n=ef.1 j
    · rw [ite_eq_left h,shortMu_apply] at hn
      exact ⟨h,fun _ => by by_contra h'; simp [h'] at hn⟩
    · simp [h] at hn
  · intro j hn
    simp only [hbAtom,hbExp,Fin.append_right] at hn ⊢
    change (if Nat.log 2 n=ef.2 j then hbFree j n else 0) ≠ 0 at hn
    refine ⟨by by_contra h; simp [h] at hn,?_⟩
    simp

private theorem hb_atom_abs {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (i : Fin (r+s))
    {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) : |hbAtom z ef i n| ≤ 1+Real.log k := by
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast hn.trans hnk
  have hlog := Real.log_nonneg hk0
  have hlogn := Real.log_nonneg hn0
  have hlognk := Real.log_le_log (zero_lt_one.trans_le hn0) (show (n:ℝ) ≤ k by exact_mod_cast hnk)
  refine Fin.addCases (motive := fun i => |hbAtom z ef i n| ≤ 1+Real.log k) ?_ ?_ i
  · intro j
    simp only [hbAtom,Fin.append_left]
    change |if Nat.log 2 n=ef.1 j then shortMu z n else 0| ≤ _
    rw [shortMu_apply]
    have hm : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
      change |if Squarefree n then (-1:ℤ)^_ else 0| ≤ 1
      split_ifs <;> simp
    have hm' : |((ArithmeticFunction.moebius n:ℤ):ℝ)| ≤ 1 := by exact_mod_cast hm
    split_ifs <;> simp_all <;> linarith
  · intro j
    simp only [hbAtom,Fin.append_right]
    change |if Nat.log 2 n=ef.2 j then hbFree j n else 0| ≤ _
    rw [hbFree_apply]
    unfold PSScratch.HeathBrownDyadic.vWeight
    split_ifs <;> simp_all [abs_of_nonneg hlogn] <;> linarith

private def hbFibre {r s : ℕ} (k : ℕ) := (Fintype.piFinset (fun _ : Fin (r+s) => k.divisors)).filter
  (fun y => (∏ i, y i) = k)

private def hbSelected {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (u : Finset (Fin (r+s))) (i : Fin (r+s)) :=
  if i ∈ u then hbAtom z ef i else (1:ArithmeticFunction ℝ)

private theorem hb_coeff_fibre {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (u : Finset (Fin (r+s)))
    {k : ℕ} (hk : 1 ≤ k) : hbCoeff z ef u k =
      ∑ y ∈ hbFibre (r := r) (s := s) k, ∏ i, hbSelected z ef u i (y i) := by
  have he : hbCoeff z ef u = ∏ i, hbSelected z ef u i := by
    simp [hbCoeff,hbSelected,prod_ite_mem]
  rw [he, PSScratch.HeathBrownDyadic.prod_conv_apply_Icc _ hk, ← sum_filter]
  congr 1
  ext y
  simp only [hbFibre,mem_filter,Fintype.mem_piFinset,mem_Icc]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun i => Nat.mem_divisors.mpr ⟨h ▸ dvd_prod_of_mem y (mem_univ i),by omega⟩,h⟩
  · rintro ⟨hs,h⟩
    exact ⟨fun i => ⟨Nat.pos_of_mem_divisors (hs i),Nat.le_of_dvd hk (Nat.mem_divisors.mp (hs i)).1⟩,h⟩

/-- An explicit uniform bound using the ordinary divisor function, valid for
all groups, including the empty group and the group containing the logarithm. -/
theorem hbCoeff_divisor {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (u : Finset (Fin (r+s)))
    {k : ℕ} (hk : 1 ≤ k) : |hbCoeff z ef u k| ≤ ((k.divisors.card:ℝ)*(1+Real.log k))^(r+s) := by
  rw [hb_coeff_fibre z ef u hk]
  let B := 1+Real.log (k:ℝ)
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)]
  have hcard : ((hbFibre (r := r) (s := s) k).card:ℝ) ≤ (k.divisors.card:ℝ)^(r+s) := by
    have h := card_filter_le (s := Fintype.piFinset (fun _ : Fin (r+s) => k.divisors)) (fun y => (∏ i, y i)=k)
    simp only [Fintype.card_piFinset,prod_const,card_fin] at h
    exact_mod_cast h
  have hprod (y) (hy : y ∈ hbFibre (r := r) (s := s) k) :
      |∏ i, hbSelected z ef u i (y i)| ≤ B^(r+s) := by
    rw [abs_prod]
    have hdiv := Fintype.mem_piFinset.mp (mem_filter.mp hy).1
    calc
      _ ≤ ∏ _i : Fin (r+s), B := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        by_cases hi : i ∈ u
        · simpa only [hbSelected,ite_eq_left hi] using hb_atom_abs z ef i (Nat.pos_of_mem_divisors (hdiv i)) (Nat.le_of_dvd hk (Nat.mem_divisors.mp (hdiv i)).1)
        · simp only [hbSelected,ite_eq_right hi,ArithmeticFunction.one_apply]
          split_ifs <;> simp_all; linarith
      _ = _ := by simp
  calc
    _ ≤ ∑ y ∈ hbFibre (r := r) (s := s) k, |∏ i, hbSelected z ef u i (y i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _y ∈ hbFibre (r := r) (s := s) k, B^(r+s) := sum_le_sum hprod
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_pow]; exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem hbCoeff_support {r s : ℕ} (z : ℕ) (ef : FactorTuple r s) (u : Finset (Fin (r+s)))
    {k : ℕ} (hn : hbCoeff z ef u k ≠ 0) :
    hbHead ef u ≤ k ∧ k ≤ 2^u.card*hbHead ef u ∧
      ∀ i ∈ u, i.val < r → 2^(hbExp ef i) ≤ z := by
  have hk : 1 ≤ k := by
    by_contra! h
    obtain rfl : k=0 := by omega
    exact hn ArithmeticFunction.map_zero
  rw [hb_coeff_fibre z ef u hk] at hn
  obtain ⟨y,hy,hp⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hne (i) : hbSelected z ef u i (y i) ≠ 0 := by
    intro h; exact hp (prod_eq_zero (mem_univ i) h)
  have hdiv := Fintype.mem_piFinset.mp (mem_filter.mp hy).1
  have hprod := (mem_filter.mp hy).2
  have hout (i) (hi : i ∉ u) : y i=1 := by
    have h := hne i
    simp only [hbSelected,ite_eq_right hi,ArithmeticFunction.one_apply] at h
    by_contra h'
    simp [h'] at h
  have hin (i) (hi : i ∈ u) := hb_atom_bin z ef i (show hbAtom z ef i (y i) ≠ 0 by
    simpa only [hbSelected,ite_eq_left hi] using hne i)
  have he : (∏ i ∈ u, y i)=k := by
    refine Eq.trans ?_ hprod
    exact prod_subset (subset_univ _) (fun i _ hi => hout i hi)
  have hlo (i) (hi : i ∈ u) : 2^(hbExp ef i) ≤ y i := by
    rw [←(hin i hi).1]
    exact Nat.pow_log_le_self _ (Nat.pos_of_mem_divisors (hdiv i)).ne'
  have hhi (i) (hi : i ∈ u) : y i ≤ 2*2^(hbExp ef i) := by
    rw [←(hin i hi).1,← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  refine ⟨he ▸ prod_le_prod hlo,?_,fun i hi hm => (hlo i hi).trans ((hin i hi).2 hm)⟩
  calc
    k = ∏ i ∈ u, y i := he.symm
    _ ≤ ∏ i ∈ u, (2*2^(hbExp ef i)) := prod_le_prod hhi
    _ = _ := by simp [hbHead,prod_mul_distrib]

end
end RivatSargos2001
