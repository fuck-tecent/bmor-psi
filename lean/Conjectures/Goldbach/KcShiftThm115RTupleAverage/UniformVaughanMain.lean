import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.MainB5
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.VaughanPair

open Finset Filter KcShiftP71 KcShiftP71.TypeI

namespace KcShiftTuple

/-- The normalized Vaughan divisor main term, uniformly in its argument.
In B5 take the auxiliary multiplier to contain every sieve prime prime to N;
its local product is exactly one. -/
theorem uniform_vaughan_main {ζ A : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1) (hA : 0 < A)
    {N : ℤ} (hN : N ≠ 0) (hne : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x →
      let z := Real.exp ((Real.log x)^ζ)
      let U := x^(1/10:ℝ)
      |(∑ i ∈ I12 U, κS z i*ωS i n/((hS i).totient : ℝ)) - EzM z N.natAbs| ≤ C*(Real.log x)^(-A) := by
  classical
  obtain ⟨C,hC,x₀,_,hB⟩ := B5.b5_proof ζ hζ hζ' A hA N hN hne
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop x₀, (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ).comp
    Real.tendsto_log_atTop)).eventually (eventually_ge_atTop (max 2 (N.natAbs : ℝ)))] with x hx hz
  intro n hn hnx z U
  change max 2 (N.natAbs : ℝ) ≤ z at hz
  have hz2 := (le_max_left _ _).trans hz
  let S := (Icc 1 ⌊z⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬p ∣ N.natAbs)
  let a := ∏ p ∈ S, p
  have hp (p : ℕ) (hs : p ∈ S) := (mem_filter.mp hs).2.1
  have hpos : 0 < a := prod_pos (fun p hs => (hp p hs).pos)
  have hpf : a.primeFactors = S := Nat.primeFactors_prod hp
  have hcop : a.Coprime N.natAbs := Nat.Coprime.prod_left
    (fun p hs => (hp p hs).coprime_iff_not_dvd.mpr (mem_filter.mp hs).2.2)
  have hsmall (p : ℕ) (hs : p ∈ a.primeFactors) : (p:ℝ) ≤ z := by
    rw [hpf] at hs
    exact (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp (mem_filter.mp hs).1).2
  have hmain := hB x hx a hpos hcop hsmall n hn hnx
  have hwide (p : ℕ) (hs : p ∈ (a*N.natAbs).primeFactors) : (p:ℝ) ≤ z := by
    have hpr := Nat.prime_of_mem_primeFactors hs
    rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hs) with h | h
    · exact hsmall p (Nat.mem_primeFactors.mpr ⟨hpr,h,hpos.ne'⟩)
    · exact (by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) h : (p:ℝ) ≤ N.natAbs).trans
        ((le_max_right _ _).trans hz)
  have hv : VaZ z N a = 1 := by
    unfold VaZ
    apply prod_eq_one
    intro p hs
    obtain ⟨hI,hpr,hnd⟩ := mem_filter.mp hs
    exfalso
    by_cases hpn : p ∣ N.natAbs
    · exact hnd (dvd_mul_of_dvd_right hpn a)
    · have hd : p ∣ a := dvd_prod_of_mem id (mem_filter.mpr ⟨hI,hpr,hpn⟩ : p ∈ S)
      exact hnd (dvd_mul_of_dvd_left hd _)
  have he := VaZ_mul_EzM z hz2 N hN hne a hpos.ne' hcop hwide
  rw [hv,one_mul] at he
  change |VaZ z N a*Bp z U n - Sa N a| ≤ _ at hmain
  rw [hv,one_mul,← he] at hmain
  simpa only [Bp_eq] using hmain

end KcShiftTuple
