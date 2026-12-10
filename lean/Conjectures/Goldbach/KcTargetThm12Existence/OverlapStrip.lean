import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapFrame
import Conjectures.Goldbach.KcTargetThm12Existence.PrimitiveStrip
import Conjectures.Goldbach.KcTargetThm12Existence.DeterminantFrame

open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KCSevenOverlap

theorem frameHeight_det {w z : Point} {g : ℕ} (hd : (g : ℤ) ∣ det w z) :
    det w z = -(g : ℤ) * frameHeight w z (g : ℤ) := by
  have h : (g : ℤ) ∣ -det w z := dvd_neg.mpr hd
  rw [frameHeight, neg_mul, Int.mul_ediv_cancel' h, neg_neg]

/-- Stored lines over a squarefree product constrain the positions in the common strip. -/
theorem matched_positions_card (S : Finset Point) {r s : ℝ} (hs : 0 < s)
    (w : Point) (hw : Int.gcd w.1 w.2 = 1)
    (hws : 1 ≤ s * tau r w) (hws' : s * tau r w ≤ 16)
    (g p : ℕ) (hg : 0 < g) (hp : Squarefree p) (hcop : p.Coprime g)
    (U : ℝ) (hU : 0 ≤ U)
    (hS : ∀ z ∈ S, Int.gcd z.1 z.2 = 1 ∧ 1 ≤ s * tau r z ∧ s * tau r z ≤ 16 ∧
      (g : ℤ) ∣ det w z ∧ |(frameHeight w z (g : ℤ) : ℝ)| ≤ U)
    (hline : ∀ l ∈ p.primeFactors, ∀ z ∈ S, ∀ z' ∈ S, line l z = line l z') :
    (S.card : ℝ) ≤ 1 + 8192 * U / (p : ℝ) := by
  let f : Point → ℤ × ℤ := fun z => (coord w z, frameHeight w z g)
  have hdet (z) (hz : z ∈ S) : det w z = -(g : ℤ) * (f z).2 :=
    frameHeight_det (hS z hz).2.2.2.1
  have hmap : Set.InjOn f (S : Set Point) := by
    intro z hz z' hz' he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply coord_injective hw h1
    rw [hdet z hz, hdet z' hz', h2]
  rw [← Finset.card_image_of_injOn hmap]
  apply KCSevenMinor.primitive_strip_card _ (-(g : ℝ) * rrel r w) U hU p
    (Nat.pos_of_ne_zero hp.ne_zero)
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact coord_gcd_one hw (hS z hz).1 (-(g : ℤ)) _ (hdet z hz)
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hb := tau_ratio hw hs hws hws' (hS z hz).2.1 (hS z hz).2.2.1
    rw [hdet z hz, Int.cast_mul, Int.cast_neg, Int.cast_natCast] at hb
    constructor
    · dsimp [f]
      linarith only [hb.1]
    · dsimp [f]
      linarith only [hb.2]
  · intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact (hS z hz).2.2.2.2
  · intro a ha b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hb
    have hdiv := KCSevenMinor.primeFactors_dvd_int hp (z := det z z') (fun l hl => by
      let : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
      exact (line_eq_iff (hS z hz).1 (hS z' hz').1).mp (hline l hl z hz z' hz'))
    have he : det z z' = -(g : ℤ) * ((f z).1 * (f z').2 - (f z).2 * (f z').1) := by
      rw [det_in_basis hw z z', hdet z hz, hdet z' hz']
      dsimp [f]
      ring
    have hc : IsCoprime (p : ℤ) (-(g : ℤ)) :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)).neg_right
    rw [he] at hdiv
    exact hc.dvd_of_dvd_mul_left hdiv

end KCSevenOverlap
