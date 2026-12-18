import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Support
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointMarkedSharp

namespace SignedDebit
open Finset Filter MidpointRows MidpointWindow MidpointDebit
open scoped Topology Classical
noncomputable section

def scale (N q r : ℕ) [Fact q.Prime] : ℝ := bq N q * U N / r

theorem scale_nonneg {N q : ℕ} [Fact q.Prime] (hN : 2 ≤ N) (hq : 7 ≤ q) (r : ℕ) :
    0 ≤ scale N q r :=
  div_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 2/5).trans (bq_lower N q hq))
    (U_pos hN).le) (Nat.cast_nonneg r)

theorem sharp_cubic {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r ∈ outer N q, modified N r →
        cubeCount N q r ≤ (Real.log (z/u)^3/(6*area (exponent N r))+δ)*scale N q r := by
  let L := Real.log (z/u)
  have ht : Tendsto (fun t : ℝ => (1+t)*L^3) (𝓝[>] 0) (𝓝 (L^3)) := by
    have hc : ContinuousAt (fun t : ℝ => (1+t)*L^3) 0 := by fun_prop
    simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  obtain ⟨t,ht₁,ht₂⟩ := ((ht.eventually_lt_const
    (by linarith : L^3 < L^3 + δ/100)).and self_mem_nhdsWithin).exists
  obtain ⟨K,_,h⟩ := marked_row_cubic_upper hB (show 0 < t from ht₂)
  have hlim : Tendsto (fun N : ℕ => (1+t)*(L+K/Real.log N)^3) atTop (𝓝 ((1+t)*L^3)) := by
    have hz := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop K
    simpa using (((hz.const_add L).pow 3).const_mul (1+t))
  filter_upwards [h,hlim.eventually_lt_const ht₁,eventually_ge_atTop (2:ℕ)] with N hc he hn
  intro even q inst hq r hr hm
  let x := exponent N r
  have ha : 1/400 ≤ area x := area_lower hm.1 hm.2
  have ha₀ : 0 < 6*area x := by linarith
  have hb : (1+t)*(L+K/Real.log N)^3/(6*area x) ≤ L^3/(6*area x)+δ := by
    rw [← sub_le_iff_le_add',← sub_div]
    apply (div_le_iff₀ ha₀).mpr
    linarith only [he, hδ, mul_le_mul_of_nonneg_left ha hδ.le]
  have hid : rho N r - markExponent N r = side x := by
    unfold rho markExponent side
    dsimp [x,theta,c]
    ring
  have hd : (r:ℝ)*markExponent N r*(rho N r-markExponent N r) = r*area x := by
    rw [hid,mul_assoc]
    rfl
  have hp := (mem_filter.mp hr).2.1
  have hu := hc even q hq r hp hm
  dsimp only at hu
  rw [hd] at hu
  refine hu.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (scale_nonneg hn hq.1 r)))
  unfold scale
  dsimp [L]
  ring

end
end SignedDebit
