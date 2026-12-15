import Conjectures.Goldbach.Ogp01Maass.CrtGrid
import Conjectures.Goldbach.Ogp01Maass.CrtBounds

noncomputable section
namespace MaassReduction.Harcos
open Finset
open scoped ComplexConjugate

namespace Crt
variable {N q d b : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
  {J : ℝ} {z w : ℂ}

def sample (f : ℂ → ℂ) (q d b : ℕ) (z w : ℂ) (m : ℕ) :=
  f ((m:ℂ)/q + (b:ℂ)/d + z) * conj (f ((m:ℂ)/q + w))

lemma zero_bound (hJ : 0 < J) (hj : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ J)
    (q d b : ℕ) (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖sample f q d b z w 0‖ ≤ J^2 := by
  rw [sample,norm_mul,Complex.norm_conj,sq J]
  refine mul_le_mul (hj _ ?_) (hj _ ?_) (norm_nonneg _) hJ.le
  · rw [← Complex.ofReal_natCast (n := d)]
    simpa [Complex.div_ofReal_im] using hz
  · simpa using hw

lemma as_grid (H : Form χ f a) [Fact q.Prime] (hq : 0 < q) (hd : 0 < d)
    (hc : d.Coprime N) (hqd : q.Coprime d) (hb : b.Coprime d)
    (hz : 0 < z.im) (hw : 0 < w.im) {e : Equiv.Perm (ZMod q)}
    (he : ∀ x : ZMod q, x ≠ 0 → (N:ZMod q)*d^2*x*e x = -1) :
    ∃ x : ℝ, ∀ m ∈ range q, m ≠ 0 →
      sample f q d b z w m = product χ f q d z w ((e m).val/(q:ℝ) + x) := by
  obtain ⟨A,hA⟩ := choose_shift hd hc hqd hb
  refine ⟨(A:ℝ)/d,fun m hm hm' => transport H hq hd hqd hA ?_ hz hw⟩
  rw [ZMod.natCast_val,ZMod.cast_id]
  apply he
  intro he'
  have hv := ZMod.val_natCast_of_lt (mem_range.mp hm)
  rw [he',ZMod.val_zero] at hv
  exact hm' hv.symm

lemma absorb_zero (hq : 0 < q) (hd : 0 < d) (J K : ℝ) (z w : ℂ) :
    4*J^2/q + K*d/Real.sqrt q * (cost q 1 z + cost q 1 w) ≤
      (4*J^2+K)*d/Real.sqrt q * (cost q 1 z + cost q 1 w) := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hs : Real.sqrt q ≤ q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,le_self_pow₀ hq1 (by decide)⟩
  have hc : 1 ≤ cost q 1 z + cost q 1 w := by
    unfold cost
    linarith [Real.sqrt_nonneg (1 / (cuspZero q 1 0 z).im),
      Real.sqrt_nonneg (1 / (cuspZero q 1 0 w).im)]
  rw [add_mul,add_div,add_mul]
  apply add_le_add_left
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hc)
  exact div_le_div₀ (by positivity) (le_mul_of_one_le_right (by positivity) hd1) (by positivity) hs

end Crt

open Crt in
theorem crt_average {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : Form χ f a) (hl : CuspLipschitz f) :
    ∃ K : ℝ, 0 < K ∧ ∀ q d : ℕ, q.Prime → N < q → d < q → 0 < d → d.Coprime N →
      ∀ b c : ℕ, b.Coprime d → c.Coprime d → ∀ z w : ℂ, 0 < z.im → 0 < w.im →
      ‖DeltaShift.average q (fun m => (f ((m:ℂ)/q + (b:ℂ)/d + z) -
        f ((m:ℂ)/q + (c:ℂ)/d + z)) * conj (f ((m:ℂ)/q + w)))‖ ≤
        K * d / Real.sqrt q * (cost q 1 z + cost q 1 w) := by
  obtain ⟨L,hL,hl⟩ := hl
  obtain ⟨J,hj⟩ := MaassMode.globalBound H.level H.smooth.continuousOn H.modular
  have hJ : 0 < J := by
    obtain ⟨z,hz,hne⟩ := H.nonzero
    exact (norm_pos_iff.mpr hne).trans_le (hj z hz)
  refine ⟨4*J^2+J*Real.sqrt (2*J*L*N),by positivity,?_⟩
  intro q d hq hn hd hd0 hc b c hb hc' z w hz hw
  let : Fact q.Prime := ⟨hq⟩
  have hqd := prime_coprime hq hd0 hd
  obtain ⟨e,he⟩ := permutation (prime_coprime hq H.level hn) hqd
  obtain ⟨x,hx⟩ := as_grid H hq.pos hd0 hc hqd hb hz hw he
  obtain ⟨y,hy⟩ := as_grid H hq.pos hd0 hc hqd hc' hz hw he
  simp_rw [sub_mul]
  exact (discrepancy e x y (sample f q d b z w) (sample f q d c z w)
    (product_bound χ hJ hj hq.pos hd0 hz hw)
    (zero_bound hJ hj q d b hz hw) (zero_bound hJ hj q d c hz hw) hx hy
    (product_period H hq.pos hd0 hz hw)
    (product_lip χ hJ hL hj hl hq.pos hd0 hz hw)).trans (absorb_zero hq.pos hd0 _ _ z w)

end MaassReduction.Harcos
end
