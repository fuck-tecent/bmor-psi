import Conjectures.BenGreen.ParityPredecessor.Weight53
import Conjectures.BenGreen.ParityPredecessor.Scale53
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuPool

open Filter Finset ChowlaPoolTypeI ArithmeticFunction
open scoped Classical
noncomputable section
namespace BG53

structure Pack (k H : ℕ) (J : Finset ℕ) where
  P : GoldbachQuasiRh.PrimePoolData k
  lam : Fin k → ℝ
  Fq : ℕ → ℂ
  hpools : ∀ i : Fin k, ∃ j₀, P.pool i = poolH (1/2) H j₀
  hVeq : ∀ i : Fin k, P.V i = ∑ p ∈ P.pool i, (1:ℝ) / (p:ℝ)
  hVbd : ∀ i : Fin k, (1/8:ℝ) ≤ P.V i ∧ P.V i ≤ 3
  hpr : ∀ i : Fin k, ∀ p ∈ P.pool i,
    p.Coprime 1 ∧ Real.exp ((Real.log (H:ℝ)) ^ ((1/2:ℝ)/8)) < (p:ℝ) ∧
      (p:ℝ) ≤ Real.exp ((Real.log (H:ℝ)) ^ ((1/2:ℝ) - (1/2)/8))
  hlam : ∀ i : Fin k, (Real.log (H:ℝ)) ^ ((1/2:ℝ)/8) ≤ lam i
  hsep : ∀ i₁ i₂ : Fin k, i₁ < i₂ → 8 * lam i₁ ≤ lam i₂
  hcard : ∀ i : Fin k, ((P.pool i).card:ℝ) ≤ Real.exp (2 * lam i)
  hmin : ∀ i : Fin k, ∀ p ∈ P.pool i, Real.exp (lam i) ≤ (p:ℝ)
  hfq : ∀ q, ‖Fq q‖ ≤ 1
  hsupp : ∀ v, (masked (poolH (1/2) H) J v : ℂ) ≠ 0 →
    ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card
  hfac : ∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q →
    (masked (poolH (1/2) H) J (a*q) : ℂ) = Fq q

theorem pack53 (g : GoldbachQuasiRh.q7f (1/2 : ℝ)) (k : ℕ) (hk : 1 ≤ k)
    (J : Finset ℕ) (hJ : J ∈ (range (10000000*k)).powersetCard (3*k)) :
    ∀ᶠ H : ℕ in atTop, Nonempty (Pack k H J) := by
  classical
  obtain ⟨M,hM,hmert⟩ := poolH_mertens g (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop M, bucket_big k] with H hH hbig
  have hb : 10000000*k ≤ poolB (1/2) H := hbig
  have hJ' : J ∈ (range (poolB (1/2) H)).powersetCard (3*k) :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hJ).1.trans (range_mono hb),
      (mem_powersetCard.mp hJ).2⟩
  obtain ⟨P,lam,Jr,_,hp,hv,hv',hpr,hl,hs,hc,hm,hf⟩ :=
    CU.build_pool_data_of_3k (ε := (1/2:ℝ)) (h := 1) (by norm_num) (by norm_num)
      (hM.trans hH) (one_dvd H) hk J hJ' (hmert H hH)
  let f : ℕ → ℂ := fun v => if ∀ j ∈ J, hitH (1/2) H j v then
    ((liouville v : ℤ):ℂ) else 0
  let fq : ℕ → ℂ := fun q => if ∀ j ∈ J \ Jr, hitH (1/2) H j q then
    (-1:ℂ)^k * ((liouville q : ℤ):ℂ) else 0
  have hf' : (∀ v, ‖f v‖ ≤ 1) ∧ (∀ q, ‖fq q‖ ≤ 1) ∧
      (∀ v, f v ≠ 0 → ∀ i : Fin k, 1 ≤ ((P.pool i).filter (fun p => p ∣ v)).card) ∧
      (∀ a ∈ ChowlaMinor.prodSet P, ∀ q : ℕ, 1 ≤ q → a.Coprime q → f (a*q) = fq q) := by
    simpa [f,fq] using hf ∅ (by simp) ∅ (by simp)
  have he (v : ℕ) : (masked (poolH (1/2) H) J v : ℂ) = f v := by
    simp only [masked, f, hitH_iff_exists_poolH]
    split <;> simp
  refine ⟨⟨P,lam,fq,hp,hv,hv',hpr,hl,hs,hc,hm,hf'.2.1,?_,?_⟩⟩
  · intro v hn
    exact hf'.2.2.1 v (by rwa [←he])
  · intro a ha q hq hcop
    rw [he]
    exact hf'.2.2.2 a ha q hq hcop

end BG53
