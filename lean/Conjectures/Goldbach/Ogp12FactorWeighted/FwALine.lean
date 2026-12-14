import Conjectures.Goldbach.Ogp12FactorWeighted.FwALattice
import Conjectures.Goldbach.Ogp12FiWeighted.LineAverage

/- Adapted from LineAverage and Energy in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwGrouped (X α : ℝ) (Q : Finset ℕ) (c : ℕ) (η : ℕ → ℂ)
    (R : ℤ × ℤ → ℕ → ℕ) (r : ℕ) (w z : ℤ × ℤ) :=
  ∑ q ∈ Q with R w q = r, η q * mask q c w (fwAmplitude X α w) z

def fwAverage (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :=
  ∑' k, p k * f (shift q w k z)

def fwEnergy (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) :=
  ∑' z, ‖fwAverage q w p f z‖ ^ 2

def FwSupport (X : ℝ) (q c : ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) : Prop :=
  ∀ z, f z ≠ 0 → rad w * rad z ≤ ⌊X⌋₊ ∧ rad w * rad z % q = c % q

lemma fwGrouped_support {X α : ℝ} {Q : Finset ℕ} {c : ℕ} {η : ℕ → ℂ}
    {R : ℤ × ℤ → ℕ → ℕ} {r : ℕ} {w : ℤ × ℤ}
    (hR : ∀ q ∈ Q, 1 ≤ R w q ∧ R w q ∣ q) :
    FwSupport X r c w (fwGrouped X α Q c η R r w) := by
  intro z hz
  obtain ⟨q, hq, hn⟩ := exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hm, ha⟩ := mask_ne (mul_ne_zero_iff.mp hn).2
  obtain ⟨hq, hr⟩ := mem_filter.mp hq
  have hd := (hR q hq).2
  rw [hr] at hd
  exact ⟨(fwAmplitude_bound ha).2.2.1, Nat.ModEq.of_dvd hd hm⟩

lemma fwAverage_support {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) {z : ℤ × ℤ} (hz : fwAverage q w p f z ≠ 0) :
    rad w * rad z ≤ ⌊4 * X⌋₊ ∧ rad w * rad z % q = c % q := by
  have hex : ∃ k : ℤ, p k * f (shift q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [fwAverage, h])
  obtain ⟨k, hk⟩ := hex
  obtain ⟨hpk, hm⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨hn, hmod⟩ := hf _ hm
  have hn' : (rad w : ℝ) * rad (shift q w k z) ≤ X := by
    rw [← Nat.cast_mul]; exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (by linarith))
  refine ⟨Nat.le_floor ?_, ?_⟩
  · rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left (shift_size q w k z) (Nat.cast_nonneg (α := ℝ) (rad w)),
      hp.2.2 k hpk, hn']
  · exact ((shift_invariants hq w k z).2.symm.mul_left (rad w)).trans hmod

lemma fwCoefficient_pos_norm {X β : ℝ} {w z : ℤ × ℤ} (hc : fwCoefficient X β w z ≠ 0) :
    0 < rad z := by
  classical
  by_contra! h
  have hn : (rad z : ℤ) = 0 := by omega
  rw [rad_int] at hn
  have h₁ : z.1 = 0 := by nlinarith [sq_nonneg z.2]
  have h₂ : z.2 = 0 := by nlinarith [sq_nonneg z.1]
  exact hc (by simp [fwCoefficient, proj, h₁, h₂, fwActiveAxis])

lemma fwAverage_summable {X : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    Summable fun z => ‖fwAverage q w p f z‖ ^ 2 := by
  apply summable_of_ne_finset_zero (s := disc (4 * X))
  intro z hz
  have h : fwAverage q w p f z = 0 := by
    by_contra hne
    exact hz (mem_disc.mpr ((Nat.le_mul_of_pos_left _ hw).trans (fwAverage_support hx hq c hf hp hne).1))
  simp [h]

lemma fwLine_summable {X β : ℝ} (q c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w)
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) :
    Summable fun z => fwCoefficient X β w z * f z := by
  refine summable_of_ne_finset_zero (s := disc X) fun z hz => ?_
  exact of_not_not fun h => hz (mem_disc.mpr
    ((Nat.le_mul_of_pos_left _ hw).trans (hf z (mul_ne_zero_iff.mp h).2).1))

theorem fwAverage_pairing {X β : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ}
    (hw : 0 < rad w) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    (∑' z, fwCoefficient X β w z * fwAverage q w p f z) =
      ∑' z, fwCoefficient X β w z * f z := by
  let F := fun z => fwCoefficient X β w z * f z
  let K := hp.1.toFinset
  have hp0 : ∀ k ∉ K, p k = 0 := fun k hk => not_ne_iff.mp fun h => hk (hp.1.mem_toFinset.mpr h)
  have hsum : ∑ k ∈ K, p k = 1 := (tsum_eq_sum hp0).symm.trans hp.2.1
  have he (z : ℤ × ℤ) : fwCoefficient X β w z * fwAverage q w p f z =
      ∑ k ∈ K, p k * F (shift q w k z) := by
    rw [fwAverage, tsum_eq_sum (s := K) (fun k hk => by rw [hp0 k hk, zero_mul]), mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hcoeff : fwCoefficient X β w (shift q w k z) = fwCoefficient X β w z := by
      unfold fwCoefficient; rw [(shift_invariants hq w k z).1]
    unfold F; rw [hcoeff, mul_left_comm]
  have hfin : ∀ k ∈ K, Summable fun z => p k * F (shift q w k z) := by
    intro k _
    have hs : Summable F := fwLine_summable q c hw hf
    exact (hs.comp_injective (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective).mul_left (p k)
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin]
  calc
    _ = ∑ k ∈ K, p k * (∑' z, F z) := by
      refine sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left]
      exact congrArg (p k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turn w)).tsum_eq F)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

theorem fwAverage_window {X β : ℝ} (hx : 1 ≤ X) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : 0 < rad w) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    (∑' z, fwCoefficient X β w z * f z) =
      ∑ z ∈ window (4 * X) q c w, fwCoefficient X β w z * fwAverage q w p f z := by
  rw [← fwAverage_pairing hq c hw hf hp]
  apply tsum_eq_sum
  intro z hz
  by_contra h
  obtain ⟨hc, ha⟩ := mul_ne_zero_iff.mp h
  exact hz (mem_window.mpr ⟨Nat.mul_pos hw (fwCoefficient_pos_norm hc), fwAverage_support hx hq c hf hp ha⟩)

theorem fwLine_cost {X α β T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : w ∈ fwDirections X α β) {p : ℤ → ℂ}
    {f : ℤ × ℤ → ℂ} (hf : FwSupport X q c w f) (hp : Kernel X q w p) :
    ‖∑' z, fwCoefficient X β w z * f z‖ ≤
      ((window (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * fwEnergy q w p f := by
  have hw' := (fwDirection_size hw).1
  rw [fwAverage_window hx hq c hw' hf hp, fwEnergy]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ window (4 * X) q c w, (Real.log X ^ 4 / T + T * ‖fwAverage q w p f z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (fwCoefficient_le hx hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖fwAverage q w p f z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖fwAverage q w p f z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((fwAverage_summable hx hq c hw' hf hp).sum_le_tsum
        _ (fun _ _ => sq_nonneg _)) ht.le) _

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
