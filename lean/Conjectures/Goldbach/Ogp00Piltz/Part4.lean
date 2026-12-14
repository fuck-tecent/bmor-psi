import Conjectures.Goldbach.Ogp00Piltz.Proof461Base
open AllScalesEPSElliott Finset Filter
noncomputable section
namespace CL461
open scoped Classical
-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- ShiftedPiltzConstant and PiltzDivisorCore give the smooth split and k-adic specification.
private theorem core_eq461 {k z : ℕ} (hk : 2 ≤ k) (hz : z ≠ 0) :
    core k z = kCore k z := by
  obtain ⟨he,hd⟩ := kVal_spec hk hz
  have hv : padicValNat k z = kVal k z := by
    unfold padicValNat
    rw [Nat.maxPowDvdDiv_of_pow_mul_eq hz he hd]
  rw [core,hv,kCore]

private theorem raw_eq461 {m n : ℕ} (k : ℕ) (hn : n ≠ 0) (h : norm m n) :
    raw k m n = piltzDivisor k (smoothPart m n) := by
  let P := (Icc 2 m).filter Nat.Prime
  have hs : smoothPart m n = smoothPartOn P n := by
    unfold smoothPart smoothPartOn
    have he : (n.primeFactors.filter (fun p => p ≤ m)) = n.primeFactors ∩ P := by
      ext p
      simp only [P, mem_filter, mem_inter, mem_Icc]
      exact ⟨fun ⟨hp,hm⟩ => ⟨hp,⟨(Nat.mem_primeFactors.mp hp).1.two_le,hm⟩,
        (Nat.mem_primeFactors.mp hp).1⟩, fun ⟨hp,⟨_,hm⟩,_⟩ => ⟨hp,hm⟩⟩
    rw [he]
  rw [hs,piltzDivisor,ite_eq_right (smoothPartOn_pos' P n).ne']
  have hsub : (smoothPartOn P n).primeFactors ⊆ P := by
    intro p hp
    have hv : (smoothPartOn P n).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [smoothPartOn_factorization hn] at hv
    by_contra he
    simp [he] at hv
  rw [Finset.prod_subset hsub (fun p _ hp => by
    have hv : (smoothPartOn P n).factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hv])]
  unfold raw
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hl,hp'⟩ := mem_filter.mp hp
  rw [ite_eq_right (h p hp' (mem_Icc.mp hl).2),smoothPartOn_factorization hn,
    ite_eq_left (show p ∈ P from hp)]

theorem bridge (k l h m n : ℕ) (b : ℤ) (hk : 2 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h) (hm : l*h+2 ≤ m)
    (hn : n ∈ block l h m b) :
    (core k (raw k m n) = core k (raw k m (n+h))) ↔
      piltzGoodCoreMatch k l h (pat l h n) (shiftedSmoothPair m l h n) := by
  obtain ⟨hi,_,hn₀,hn₁⟩ := mem_filter.mp hn
  have hpos := (mem_Icc.mp hi).1
  have h0 : n ≠ 0 := by omega
  have h1 : n+h ≠ 0 := by omega
  have hw : l*h ≤ m := by omega
  have hk' : 1 ≤ k := by omega
  rw [raw_eq461 k h0 hn₀, raw_eq461 k h1 hn₁,
    core_eq461 hk (piltzDivisor_pos hk' (smoothPart_pos h0).ne').ne',
    core_eq461 hk (piltzDivisor_pos hk' (smoothPart_pos h1).ne').ne',
    piltzDivisor_smooth_bad_good hl hh hw h0 (pat l h n).1 (fun _ => rfl),
    piltzDivisor_smooth_bad_good hl hh hw h1 (pat l h n).2 (fun _ => rfl)]
  rfl

end CL461
end
