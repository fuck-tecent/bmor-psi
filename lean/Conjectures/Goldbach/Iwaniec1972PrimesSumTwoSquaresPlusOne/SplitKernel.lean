import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SplitPrimeIntegral
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.LogKernel

open Finset Set Real
namespace IwaniecShift

/-- Changing variables after splitting preserves a single continuous kernel integral. -/
theorem prime_kernel_split : ∃ C : ℝ, 0 < C ∧ ∀ (m k n : ℕ) (L : ℝ) (g : ℝ → ℝ),
    2 ≤ m → m ≤ k → k ≤ n → Real.log n < L → ContinuousOn g (Set.Ioi 0) →
    AntitoneOn g (Set.Ioi 0) → (∀ x : ℝ, 0 < x → 0 ≤ g x) →
    let W (t : ℝ) := g (sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p * W p) ≤
      (∫ v in sieveCoordinate L n..sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L +
        C / Real.log m * W k + C / Real.log k * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_integral_split
  refine ⟨C,hC,?_⟩
  intro m k n L g hm hmk hkn hn hc hmon hg
  have hmn := hmk.trans hkn
  let W (t : ℝ) := g (sieveCoordinate L t) / Real.sqrt (L-Real.log t)
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  let I := Set.Icc (m:ℝ) n
  have geo {x : ℝ} (hx : x ∈ I) : 0 < x ∧ 0 < Real.log x ∧ Real.log x < L := by
    have hx1 := hm1.trans_le hx.1
    exact ⟨zero_lt_one.trans hx1,Real.log_pos hx1,
      (Real.log_le_log (zero_lt_one.trans hx1) hx.2).trans_lt hn⟩
  have hgm := geo (show (m:ℝ) ∈ I from ⟨le_rfl,hmn'⟩)
  have hL := hgm.2.1.trans hgm.2.2
  have hv {x : ℝ} (hx : x ∈ I) : 0 < sieveCoordinate L x :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((one_lt_div (geo hx).2.1).mpr (geo hx).2.2))
  have hvc : ContinuousOn (sieveCoordinate L) I := by
    intro x hx
    obtain ⟨h1,h2,_⟩ := geo hx
    apply ContinuousAt.continuousWithinAt
    unfold sieveCoordinate
    fun_prop (disch := positivity)
  have hw : ContinuousOn W I := by
    apply (hc.comp hvc (fun _ hx => hv hx)).div
    · exact Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub
        (Real.continuousOn_log.mono fun x hx => (geo hx).1.ne')) (fun _ _ => Set.mem_univ _)
    · exact fun x hx => (Real.sqrt_pos.mpr (sub_pos.mpr (geo hx).2.2)).ne'
  have hwm : MonotoneOn W I := by
    intro x hx y hy hxy
    have ht := Real.log_le_log (geo hx).1 hxy
    have hV : sieveCoordinate L y ≤ sieveCoordinate L x := Real.sqrt_le_sqrt
      (sub_le_sub_right (div_le_div_of_nonneg_left hL.le (geo hx).2.1 ht) _)
    exact div_le_div₀ (hg _ (hv hy)) (hmon (hv hy) (hv hx) hV)
      (Real.sqrt_pos.mpr (sub_pos.mpr (geo hy).2.2)) (Real.sqrt_le_sqrt (by linarith))
  have h := hQ m k n hm hmk hkn W hw hwm (div_nonneg (hg _ (hv ⟨le_rfl,hmn'⟩)) (Real.sqrt_nonneg _))
  have hs := log_kernel_substitution (L:=L) hm1 hmn' hn g (hc.mono (by
    rintro _ ⟨x,hx,rfl⟩; exact hv hx))
  have he : (∫ t in (m:ℝ)..n, W t/(2*t*Real.log t)) =
      (∫ v in sieveCoordinate L n..sieveCoordinate L m, g v / Real.sqrt (1+v^2)) / Real.sqrt L := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hL).ne').mpr
    rw [mul_comm,←hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [W]; ring
  rwa [he] at h

end IwaniecShift
