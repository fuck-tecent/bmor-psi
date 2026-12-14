import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeILargeSieve
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.SawtoothVaaler

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
open Gallagher (phase)
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open scoped ComplexConjugate
noncomputable section

def center (q : ℕ) (p : ℕ × ℕ) (n v : ℕ) : ℝ :=
  n * rootSample p - (((p.1 : ZMod q)⁻¹).val : ℝ) * v / q

lemma center_phase {q : ℕ} [NeZero q] (p : ℕ × ℕ) (n v k : ℕ) :
    ePhase (k * center q p n v) =
      ZMod.stdAddChar (-((p.1 : ZMod q)⁻¹) * ((k : ZMod q) * (v : ZMod q))) *
        phase (harmonicIndex (k, n)) (rootSample p) := by
  let t := ((p.1 : ZMod q)⁻¹).val
  have he : -((p.1 : ZMod q)⁻¹) * ((k : ZMod q) * (v : ZMod q)) =
      ((-((t : ℤ) * k * v) : ℤ) : ZMod q) := by
    push_cast; unfold t; rw [ZMod.natCast_zmod_val]; ring
  rw [he, ZMod.stdAddChar_coe, phase, ePhase, ← Complex.exp_add]
  congr 1
  unfold center harmonicIndex t
  push_cast; ring

def rootPacket (a b q c K : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (w : ℕ × ℕ → ℂ) : ℂ :=
  ∑ i ∈ Icc 1 K ×ˢ P, ∑ v ∈ conicSection a b q c i.2, w i * ePhase (i.1 * center q p i.2 v)

def packetCost (a b q T K Y : ℕ) : ℝ :=
  Real.sqrt (40 * (a : ℝ) * b * T *
    ((2 * (a : ℝ)) * (4 * (b : ℝ) * (q : ℝ) * T + 4 * Real.pi * (K * (Y : ℝ))) *
      (2 * q * K * Y * tau q ^ 2)))

theorem packet_bound {a b q c T K Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {B : ℝ} (hB : 0 ≤ B) {w : ℕ × ℕ → ℂ} (hw : ∀ i ∈ Icc 1 K ×ˢ P, ‖w i‖ ≤ B) :
    (∑ p ∈ S, ‖rootPacket a b q c K P p w‖) ≤ packetCost a b q T K Y * B := by
  let : NeZero q := ⟨hq.ne'⟩
  let idx := fun p : ℕ × ℕ => -((p.1 : ZMod q)⁻¹)
  have he (p : ℕ × ℕ) : rootPacket a b q c K P p w = ∑ i ∈ Icc 1 K ×ˢ P,
      blockWave a b c w (idx p) i * phase (harmonicIndex i) (rootSample p) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [center_phase, blockWave, localWave, mul_sum, sum_mul, mul_assoc, idx]
  simp_rw [he]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by unfold packetCost; positivity) hB)
  rw [packetCost, mul_pow, Real.sq_sqrt (by positivity)]
  exact (conic_large_sieve ha hb hab ht hs hk hy hc hp idx hw).trans_eq (by ring)

theorem packet_variation {a b q c T K Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {B : ℝ} (hB : 0 ≤ B) {w : ℕ → ℕ × ℕ → ℂ} (hw : ∀ i ∈ Icc 1 K ×ˢ P, ‖w T i‖ ≤ B)
    (hd : ∀ d ∈ Ico T (2 * T), ∀ i ∈ Icc 1 K ×ˢ P, ‖w (d + 1) i - w d i‖ ≤ B / T) :
    (∑ p ∈ S, ‖rootPacket a b q c K P p (w p.1)‖) ≤ 2 * packetCost a b q T K Y * B := by
  let R := rootPacket a b q c K P
  let D := fun d i => w (d + 1) i - w d i
  have he (p : ℕ × ℕ) (h : p ∈ S) :
      R p (w p.1) = R p (w T) + ∑ d ∈ Ico T p.1, R p (D d) := by
    have hi (d : ℕ) : R p (D d) = R p (w (d + 1)) - R p (w d) := by
      simp only [R, D, rootPacket, sub_mul, sum_sub_distrib]
    simp_rw [hi]
    rw [sum_Ico_sub (fun d => R p (w d)) (mem_Icc.mp (hs p h).1).1]
    abel
  calc
    _ ≤ ∑ p ∈ S, (‖R p (w T)‖ + ∑ d ∈ Ico T (2 * T), ‖R p (D d)‖) := by
      refine sum_le_sum fun p h => ?_
      change ‖R p (w p.1)‖ ≤ _
      rw [he p h]
      exact (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans
        (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (mem_Icc.mp (hs p h).1).2)
          (fun _ _ _ => norm_nonneg _))) _)
    _ ≤ packetCost a b q T K Y * B + ∑ _d ∈ Ico T (2 * T), packetCost a b q T K Y * (B / T) := by
      rw [sum_add_distrib, sum_comm (s := S) (t := Ico _ _)]
      exact add_le_add (packet_bound ha hb hab hq ht hs hk hy hc hp hB hw) (sum_le_sum fun d h =>
        packet_bound ha hb hab hq ht hs hk hy hc hp (by positivity) (hd d h))
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2 * T - T = T by omega]
      field_simp; ring

def signedPacket (a b q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (A : Finset ℤ)
    (w : ℕ → ℤ → ℕ → ℂ) : ℂ :=
  ∑ h ∈ A, ∑ n ∈ P, ∑ v ∈ conicSection a b q c n, w p.1 h n * ePhase (h * center q p n v)

lemma split_signed (K : ℕ) (A : Finset ℤ) (hA : ∀ h ∈ A, h ≠ 0 ∧ h.natAbs ≤ K) (f : ℤ → ℂ) :
    ∑ h ∈ A, f h = (∑ k ∈ Icc 1 K, if (k : ℤ) ∈ A then f k else 0) +
      ∑ k ∈ Icc 1 K, if -(k : ℤ) ∈ A then f (-k) else 0 := by
  rw [← sum_filter, ← sum_filter, ← sum_filter_add_sum_filter_not A (fun h => 0 < h)]
  congr 1
  · refine sum_bij' (fun h _ => h.natAbs) (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hh, h0⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (hA h hh).2⟩, by rwa [show (h.natAbs : ℤ) = h by omega]⟩
    · intro k hk; exact mem_filter.mpr ⟨(mem_filter.mp hk).2, by have := (mem_Icc.mp (mem_filter.mp hk).1).1; omega⟩
    · intro h hh; have := (mem_filter.mp hh).2; omega
    · intro k _; simp
    · intro h hh; have := (mem_filter.mp hh).2; congr 1; omega
  · refine sum_bij' (fun h _ => h.natAbs) (fun k _ => -(k : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨hh, h0⟩ := mem_filter.mp hh
      have hne := (hA h hh).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (hA h hh).2⟩, by rwa [show -(h.natAbs : ℤ) = h by omega]⟩
    · intro k hk; exact mem_filter.mpr ⟨(mem_filter.mp hk).2, by omega⟩
    · intro h hh; have := (mem_filter.mp hh).2; omega
    · intro k _; simp
    · intro h hh; have := (mem_filter.mp hh).2; congr 1; omega

theorem signed_variation {a b q c T K Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hq : 0 < q) (ht : 0 < T)
    {S : Finset (ℕ × ℕ)} (hs : RootBlock a b T q S) (hk : 0 < K)
    (hy : q ≤ Y) (hc : c.Coprime q) {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ K < n ∧ n ≤ Y)
    {A : Finset ℤ} (hA : ∀ h ∈ A, h ≠ 0 ∧ h.natAbs ≤ K) {B : ℝ} (hB : 0 ≤ B)
    {w : ℕ → ℤ → ℕ → ℂ} (hw : ∀ h ∈ A, ∀ n ∈ P, ‖w T h n‖ ≤ B)
    (hd : ∀ d ∈ Ico T (2 * T), ∀ h ∈ A, ∀ n ∈ P, ‖w (d + 1) h n - w d h n‖ ≤ B / T) :
    (∑ p ∈ S, ‖signedPacket a b q c P p A w‖) ≤ 4 * packetCost a b q T K Y * B := by
  let wp := fun (d : ℕ) (i : ℕ × ℕ) => if (i.1 : ℤ) ∈ A then w d i.1 i.2 else 0
  let wm := fun (d : ℕ) (i : ℕ × ℕ) => if -(i.1 : ℤ) ∈ A then conj (w d (-i.1 : ℤ) i.2) else 0
  let R := rootPacket a b q c K P
  have he (p : ℕ × ℕ) : signedPacket a b q c P p A w = R p (wp p.1) + conj (R p (wm p.1)) := by
    unfold R
    rw [signedPacket, split_signed K A hA, rootPacket, rootPacket, sum_product, sum_product, map_sum]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      by_cases h : (k : ℤ) ∈ A <;> simp [wp, h]
    · refine sum_congr rfl fun k _ => ?_
      by_cases h : -(k : ℤ) ∈ A <;> simp [wm, h, map_sum, star_ePhase, neg_mul]
  simp_rw [he]
  refine (sum_le_sum fun p _ => norm_add_le _ _).trans ?_
  rw [sum_add_distrib, show (4 : ℝ) = 2 + 2 by norm_num, add_mul, add_mul]
  simp only [R, Complex.norm_conj]
  apply add_le_add
  · refine packet_variation ha hb hab hq ht hs hk hy hc hp hB ?_ ?_
    · intro i hi; unfold wp; split
      next h => exact hw _ h _ (mem_product.mp hi).2
      next => simpa using hB
    · intro d hd' i hi; unfold wp; split
      next h => exact hd _ hd' _ h _ (mem_product.mp hi).2
      next => simp; positivity
  · refine packet_variation ha hb hab hq ht hs hk hy hc hp hB ?_ ?_
    · intro i hi; unfold wm; split
      next h => rw [Complex.norm_conj]; exact hw _ h _ (mem_product.mp hi).2
      next => simpa using hB
    · intro d hd' i hi; unfold wm; split
      next h => rw [← map_sub, Complex.norm_conj]; exact hd _ hd' _ h _ (mem_product.mp hi).2
      next => simp; positivity

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
