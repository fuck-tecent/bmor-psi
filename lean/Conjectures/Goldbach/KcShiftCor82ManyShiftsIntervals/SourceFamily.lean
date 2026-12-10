import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.FamilyAndSeries
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037

open scoped BigOperators

namespace KcShiftCor82

noncomputable def canonicalLam (B x : ℝ) (i : ℕ) : ℝ :=
  (7 : ℝ) ^ (i - 1) * B * Real.log (Real.log x)

theorem canonical_adm (k : ℕ) {B x : ℝ} (hB : 0 < B) (hL : 1 < Real.log x) :
    KcShiftP71.TypeI.Adm k (canonicalLam B x) := by
  constructor
  · simpa only [canonicalLam, Nat.sub_self, pow_zero, one_mul] using
      mul_pos hB (Real.log_pos hL)
  · intro i hi _
    have hp : (7 : ℝ) ^ i = (7 : ℝ) ^ (i - 1) * 7 := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      exact pow_succ _ _
    dsimp only [canonicalLam]
    simp only [Nat.add_sub_cancel]
    rw [hp]
    ring_nf <;> exact le_rfl

theorem exp_canonicalLam {k : ℕ} {B x : ℝ} (hL : 0 < Real.log x) (i : Fin k) :
    Real.exp (canonicalLam B x ((i : ℕ) + 1)) =
      (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
  simp only [canonicalLam, Nat.add_sub_cancel]
  rw [Real.rpow_def_of_pos hL]
  congr 1
  ring

theorem exp_twice_canonicalLam {k : ℕ} {B x : ℝ} (hL : 0 < Real.log x) (i : Fin k) :
    Real.exp (2 * canonicalLam B x ((i : ℕ) + 1)) =
      (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B) := by
  simp only [canonicalLam, Nat.add_sub_cancel]
  rw [Real.rpow_def_of_pos hL]
  congr 1
  ring

theorem sum_fin_shift (k : ℕ) (lam : ℕ → ℝ) :
    ∑ i : Fin k, lam ((i : ℕ) + 1) = ∑ i ∈ Finset.Icc 1 k, lam i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => lam (i + 1)) k]
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext y; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), add_comm]

theorem product_marks_inA {k : ℕ} {lam : ℕ → ℝ}
    (h : KcShiftP71.TypeI.Adm k lam) (f : Fin k → ℕ)
    (hf : ∀ i, f i ∈ KcShiftP71.markSet71 k lam i) :
    KcShiftP71.InA71 k lam (∏ i : Fin k, f i) := by
  classical
  have hprime (i : Fin k) : (f i).Prime := (Finset.mem_filter.mp (hf i)).2.1
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hbad := Finset.disjoint_left.mp (KcShiftP71.TypeI.markSet_disjoint h hne)
    exact hbad (hf i) (hij.symm ▸ hf j)
  let S := Finset.univ.image f
  have hSp (p : ℕ) (hp : p ∈ S) : p.Prime := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hprime i
  have hprod : (∏ p ∈ S, p) = ∏ i : Fin k, f i := by
    exact Finset.prod_image (fun i _ j _ hij => hinj hij)
  have hpf : (∏ i : Fin k, f i).primeFactors = S := by
    rw [← hprod, Nat.primeFactors_prod hSp]
  have hsq : Squarefree (∏ i : Fin k, f i) := by
    rw [← hprod]
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hSp p hp) (hSp q hq)).mpr hpq))
      (fun p hp => (hSp p hp).prime.squarefree)
  refine ⟨hsq, ?_, ?_⟩
  · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i
    have he : (∏ j : Fin k, f j).primeFactors.filter
        (fun p => p ∈ KcShiftP71.markSet71 k lam i) = {f i} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hpf ▸ hp.1)
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (KcShiftP71.TypeI.markSet_disjoint h hne)
            (hf j) (hj.symm ▸ hp.2)
        simpa only [hji] using hj.symm
      · intro hp
        subst p
        refine ⟨?_, hf i⟩
        rw [hpf]
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rw [he, Finset.card_singleton]

theorem mset_subset_source {k : ℕ} {B x : ℝ} (hB : 0 < B)
    (hL : 1 < Real.log x) :
    mset k B x ⊆ KcShiftP71.Aset71 k (canonicalLam B x) := by
  classical
  intro a ha
  obtain ⟨f, hf, hb, heq⟩ := (Finset.mem_filter.mp ha).2
  have hadm := canonical_adm k hB hL
  have hLp : 0 < Real.log x := lt_trans zero_lt_one hL
  have hm (i : Fin k) : f i ∈ KcShiftP71.markSet71 k (canonicalLam B x) i := by
    have hu : (f i : ℝ) ≤ Real.exp (2 * canonicalLam B x ((i : ℕ) + 1)) := by
      rw [exp_twice_canonicalLam hLp]
      exact (hb i).2
    have htop : (f i : ℝ) ≤ Real.exp (2 * canonicalLam B x k) :=
      hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (KcShiftP71.TypeI.lam_le_top hadm ((i : ℕ) + 1) (by omega) (by omega))
        (by norm_num)))
    have hc : f i ≤ Nat.ceil (Real.exp (2 * canonicalLam B x k)) := by
      exact_mod_cast htop.trans (Nat.le_ceil _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hf i).pos, hc⟩, hf i, ?_, hu⟩
    rw [exp_canonicalLam hLp]
    exact (hb i).1
  have hIn : KcShiftP71.InA71 k (canonicalLam B x) a := by
    rw [heq]
    exact product_marks_inA hadm f hm
  have hupper : (a : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, canonicalLam B x i) := by
    simpa only [sum_fin_shift] using KcShiftP71.TypeI.le_exp_Lam hadm hIn
  have hceil : a ≤ Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, canonicalLam B x i)) := by
    exact_mod_cast hupper.trans (Nat.le_ceil _)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨positive_of_mem_mset ha, hceil⟩, hIn⟩

theorem Ser_eq_source (N : ℤ) : Ser N = KcShiftP71.Ser N := rfl

theorem Sa_eq_source (N : ℤ) (a : ℕ) : Sa N a = KcShiftP71.Sa N a := rfl

end KcShiftCor82
