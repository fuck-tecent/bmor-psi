import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPack
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionSeed
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionBase

/-!
Adapted from CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
at c6a5a42cd0b842eec733443a0beacaa839792dba, under lean/Conjectures/Goldbach/
PortWangSieveS7ThirdBandSingleMarkUpper.Marked, Mark and Distribution.
The small-prime and mark bounds depend on the cell. Large marks that
are outside the packing range have a shorter sieve level. Their
convolution vanishes on the whole high-modulus interval.
-/
noncomputable section
namespace ChenMass
open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1 (RawSplit565)
open ChenMass.Pack (Frame raw)
open WangS1.Split (block_half rough_cut block_cost)

variable {N k : ℕ} {η z x y d t : ℝ}

private theorem frame_mark (h : Cell z x y d t) (hmrk : y ≤ 3328/10000)
    (η : ℝ) (h2 : 2 ≤ N) (hu : N ≤ 2^k) (hd : 2 ≤ ⌊(N:ℝ)^d⌋₊) :
    Frame z x y d t k ⌊(N:ℝ)^d⌋₊ (band η z N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have hle {a : ℝ} (ha : a ≤ 1) : (N:ℝ)^a ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  obtain ⟨hz,hy,hzd⟩ := cell_levels h
  refine ⟨h,hmrk,hd,?_,?_,fun p hp => (band_mem.mp hp).1,?_,?_⟩
  · exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^d)).trans
      (Real.rpow_le_rpow (by positivity) hm (hz.trans hzd).le)
  · exact (Nat.floor_le_of_le (hle (show d ≤ 1 by linarith only [hy,h.cost]))).trans hu
  · intro p hp
    exact (band_mem.mp hp).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm hz.le)
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp ((band_mem.mp hp).2.2.2.2.trans
    (hle (by linarith only [h.cap])))).trans hu

theorem window_data (h : Cell z x y d t) (hη : 0 < η) (hη' : η ≤ z) :
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ seed : ArithmeticFunction ℝ, Seed η N seed →
        RawSplit565 J k (↑(upperWeight η z x y d N seed) : ℕ → ℝ) := by
  obtain ⟨hz,hy,hzd⟩ := cell_levels h
  rcases h.mode with hmark|hshort
  · let R := ⌈1/(η/2)⌉₊
    obtain ⟨J,hJ,hcost⟩ := block_cost R
    refine ⟨J,?_⟩
    have hη2 := half_pos hη
    have hd := Point.level_ready hz.le hzd
    filter_upwards [hcost,rough_cut hη2, eventually_ge_atTop ((R+2)*100000),
      eventually_on_block hd] with k hc hr hk hd'
    intro N h2 hl hu seed hs
    have hD := (hd' N hl η d le_rfl).1
    have hp (p : ℕ) (hm : p ∈ band η z N) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
      (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
    rw [upperWeight,← mul_assoc]
    apply raw (frame_mark h hmark η h2 hu hD) hk hη2 (le_refl R)
      (fun p hm => (hp p hm).le) _ hJ hc
    · intro n
      change ‖((markWeight N x y * seed) n:ℂ)‖ ≤ _
      simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero] using
        mark_seed_bound h2 hη' hs h.low y n
    · exact mark_seed_length hu hs hy.le
    intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  refine ⟨1,Eventually.of_forall ?_⟩
  intro k N _ _ hu seed hs
  apply Progressions.raw_of_low
  exact low_support hu hy.le (hz.trans hzd).le hshort hs

/-- Transfer the dyadic distribution estimate to one concrete marked cell. -/
theorem weighted_cell (h : Cell z x y d t)
    (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (hh : WangS1.WindowHigh565)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      targetSum N z x y ≤ (rate0 z x y t + ε) * base N := by
  have he' := half_pos hε
  obtain ⟨η,hη,hη',hseed⟩ := cell_seed h he'
  obtain ⟨J,hsp⟩ := window_data h hη hη'
  obtain ⟨hz,hy,hzd⟩ := cell_levels h
  apply eventually_of_block
  filter_upwards [eventually_on_block hseed,
    Progressions.eventual_uniform hgrh hh J he', hsp,
    eventually_on_block (eventually_gt_atTop 1)]
    with k hseed' hup hsp' hn N hl hu hEven
  obtain ⟨aU,haU,hpoint,hm⟩ := hseed' N hl k hu
  have hN : 1 < N := hn N hl
  have hap := hsp' N hN hl hu aU haU
  have hsup := Ordinary.upper_support (x := x) (z := z) haU hu hy.le
    (hz.trans hzd).le h.cost
  have hs := hup N hEven hl hu (upperWeight η z x y d N aU) hsup
    (fun _ hnz => marked_coprime hN.le haU hη' hnz)
    (marked_divisors haU x y (rosserArithmeticWeight_abs_le_one _ _ _)) hap
  refine hpoint.trans (hs.trans ?_)
  refine (add_le_add_left hm _).trans_eq ?_
  ring

end ChenMass
end
