import Conjectures.BenGreen.ParityPredecessor.Cells53
import Conjectures.BenGreen.ParityPredecessor.PoolBridge53
import Conjectures.BenGreen.ParityPredecessor.MajorBridge53
import Conjectures.BenGreen.ParityPredecessor.MinorBridge53
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuSingle

open Filter Finset ChowlaPoolTypeI
open scoped Classical

namespace BG53

theorem box_live53 (g : GoldbachQuasiRh.q7f (1/2:ℝ)) (k : ℕ) (hk : 1 ≤ k)
    (A0 : ℝ) (hA : 1 ≤ A0) (hminor : ∀ᶠ H : ℕ in atTop, MinorInput H k A0)
    (J : Finset ℕ) (hJ : J ∈ (range (10000000*k)).powersetCard (3*k)) :
    ∀ᶠ H : ℕ in atTop, Boxes H (rough H) (fun n => masked (poolH (1/2) H) J (n-1)) := by
  have hmajor := majorInput53 g k hk A0 hA
  filter_upwards [hminor, hmajor, pack53 g k hk J hJ, budget53 k, power100,
    prod_cells k, pool_lower, eventually_ge_atTop 100] with H hmn hmaj hpack hbudget h100 hprod hlower hH
  obtain ⟨pack⟩ := hpack
  intro M N hm hn hx b hβ hbc
  have hH1 : 1 ≤ H := by omega
  have hm1 := cell_pos hH1 hm
  have hn1 := cell_pos hH1 hn
  have hnorm : ∀ n ∈ Ioc N (2*N), ‖(b n : ℂ)‖ ≤ (Real.log (H:ℝ))^(1:ℝ) := by
    intro n h
    simpa only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one] using hβ n h
  have hpn : ∀ i : Fin k, ∀ p ∈ pack.P.pool i, p.Coprime 1 ∧
      Real.exp ((Real.log (H:ℝ))^((1/2:ℝ)/8)) < (p:ℝ) ∧ p^2 ≤ M := by
    intro i p hp
    obtain ⟨hcop,hlo,hhi⟩ := pack.hpr i p hp
    exact ⟨hcop,hlo,sq_cell (h100 p hhi) hm⟩
  have hprod' : ∀ a ∈ ChowlaMinor.prodSet pack.P,
      a < 2^(⌊2*Real.log (H:ℝ)⌋₊+1) := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact hprod f (fun i => (pack.hpr i (f i) (Fintype.mem_piFinset.mp hf i)).2.2)
  have hb := CU.typeII_single_dyadic_box_bound
    (ε := (1/2:ℝ)) (A0 := A0) (A_pos := (100:ℝ)) (C_beta := (1:ℝ))
    (H := H) (X := H) (h := 1) (M := M) (N := N) (k := k)
    (by norm_num) hH hH1 le_rfl hH1 hm1 hn1 hx (by norm_num) (by norm_num)
    pack.P pack.hVbd hpn hlower hprod'
    (fun n => (b n:ℂ)) (fun v => (masked (poolH (1/2) H) J v:ℂ)) pack.Fq
    hnorm (fun m h1 n h2 hb => hbc m h1 n h2 (fun h => hb (by simp [h])))
    (by simp only [masked_zero, Complex.ofReal_zero])
    (fun v => by simpa only [Complex.norm_real, Real.norm_eq_abs] using masked_bound (poolH (1/2) H) J v)
    pack.hfq pack.hsupp pack.hfac
    (fun hbig j _ => hmaj M N hm1 hn1 hx hm hn pack.P pack.hpools pack.hVeq
      (fun i => (pack.hVbd i).1) pack.hpr b hβ hbig j)
    (fun hbig j _ => hmn M N pack.P pack.lam b hm1 hn1 hm hn hx pack.hVeq pack.hVbd
      pack.hpr pack.hlam pack.hsep pack.hcard pack.hmin hβ hbig j)
  rw [lift_box H M N (poolH (1/2) H) J b]
  exact hb.trans hbudget

end BG53
