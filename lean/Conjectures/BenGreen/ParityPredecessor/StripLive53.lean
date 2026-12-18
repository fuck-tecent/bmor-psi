import Conjectures.BenGreen.ParityPredecessor.Weight53
import Conjectures.BenGreen.ParityPredecessor.Scale53
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuTypeI

open Filter Finset ArithmeticFunction ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace BG53

theorem strip_live53 (g : GoldbachQuasiRh.q7f (1/2 : ℝ)) (k : ℕ) (J : Finset ℕ)
    (hJ : J ∈ (range (10000000*k)).powersetCard (3*k)) :
    ∀ᶠ H : ℕ in atTop, Strip H (rough H) (fun n => masked (poolH (1/2) H) J (n-1)) := by
  obtain ⟨T,hT,h⟩ := CU.typeI_phiJ_liouville_bound g (ε := 1/2) (A_t := 20)
    (by norm_num) (by norm_num) (by norm_num) k
  obtain ⟨hJs, hJc⟩ := mem_powersetCard.mp hJ
  filter_upwards [eventually_ge_atTop T, bucket_big k] with H hHT hbig
  have hH : 1 ≤ H := by omega
  have hJp : J ⊆ range (poolB (1/2) H) := hJs.trans (range_mono hbig)
  intro q a b hq hq' hab hqb
  have hb := h H H 1 hHT (one_dvd _) le_rfl hH le_rfl (full_range H)
    J ∅ hJp hJc (empty_subset _) q a b hq (Nat.coprime_one_right _) hq' hab hqb
  have e (m : ℕ) : (if rough H m then masked (poolH (1/2) H) J (q*m-1) else 0) =
      (if m.Coprime 1 ∧ (∀ p ∈ (Icc 1 (zz H)).filter (fun p => p.Prime ∧ p.Coprime 1), ¬ p ∣ m) ∧
        ((∀ j ∈ J, hitH (1/2) H j (q*m-1)) ∧ (∀ j ∈ (∅ : Finset ℕ), ¬ hitH (1/2) H j (q*m-1)))
       then (liouville (q*m-1) : ℝ) else 0) := by
    simp [rough, masked, hitH_iff_exists_poolH, ite_and]
  rw [Finset.sum_congr rfl (fun m _ => e m)]
  convert hb using 1 <;> norm_num [zz]
end BG53
