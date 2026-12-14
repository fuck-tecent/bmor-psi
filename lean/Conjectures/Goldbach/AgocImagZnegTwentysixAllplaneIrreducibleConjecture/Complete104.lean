import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Minimal104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Even104

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/
open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {a : R}

theorem size_criterion (hn : 1 < (prin a).absNorm) (he : ell (prin a) ≤ 106/10*L)
    (h : ∀ I : Idl, I ∣ prin a → I ≠ 1 → ell I ≤ 53/10*L → cl I = 1 → False) :
    Irreducible a := by
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  constructor
  · intro hu
    rw [(prin_unit _).mpr hu,map_one] at hn
    exact lt_irrefl _ hn
  intro x y hxy
  have h₁ : prin a = prin x * prin y := by rw [hxy,prin_mul]
  have hd : prin x ∣ prin a := ⟨prin y,h₁⟩
  have hd' : prin y ∣ prin a := h₁.symm ▸ dvd_mul_left _ _
  have hx := ne_zero_of_dvd_ne_zero hp hd
  have hy := ne_zero_of_dvd_ne_zero hp hd'
  rw [h₁,ell_mul hx hy] at he
  by_contra! hbad
  rcases le_total (ell (prin x)) (ell (prin y)) with hle | hle
  · exact h _ hd (mt (prin_unit x).mp hbad.1) (by linarith) (cl_span _)
  exact h _ hd' (mt (prin_unit y).mp hbad.2) (by linarith) (cl_span _)

theorem rich_of_screen (hn : J ≠ 0)
    (h₁ : ¬ ram ∣ J)
    (h₂ : ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → ¬p ∣ J)
    (hd : I ∣ J) (he : ell I ≤ 53/10*L) : Rich L I := by
  refine ⟨⟨ne_zero_of_dvd_ne_zero hn hd,fun p hp hv => ?_⟩,he⟩
  apply lt_of_not_ge
  intro hl
  have hw := dvd_trans hv hd
  by_cases hh : p = ram
  · exact h₁ (hh ▸ hw)
  exact h₂ p hp hh hl hw

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

theorem strip_ram {A I : Idl} (hn : A ≠ 0)
    (hr : ¬ram^2 ∣ A)
    (hs : ∀ p : Idl, Prime p → p ≠ ram → ell p ≤ L → ¬p ∣ A)
    (hd : I ∣ A) (hne : I ≠ 1) (he : ell I ≤ 53/10*L) (hc : cl I = 1) :
    ∃ J : Idl, J ∣ A ∧ J ≠ 1 ∧ Rich L J ∧ (cl J = 1 ∨ cl J = (cl ram)⁻¹) := by
  have hi := ne_zero_of_dvd_ne_zero hn hd
  have key (J : Idl) (hJ : J ∣ I) (h₀ : ¬ram ∣ J) : Rich L J :=
    rich_of_screen (ne_zero_of_dvd_ne_zero hi hJ) h₀
      (fun p hp hu hw hv => hs p hp hu hw (dvd_trans (dvd_trans hv hJ) hd))
      (dvd_refl J) ((ell_mono hJ hi).trans he)
  by_cases hx : ram ∣ I
  · obtain ⟨J,hJ⟩ := hx
    have hu : J ∣ I := by rw [hJ];exact dvd_mul_left _ _
    have hv : J ≠ 1 := by
      intro h
      rw [hJ,h,mul_one] at hc
      exact ram_nonprincipal hc
    have hw : ¬ram ∣ J := by
      intro hf
      apply hr
      apply dvd_trans _ hd
      rw [hJ,sq]
      exact mul_dvd_mul_left _ hf
    refine ⟨J,dvd_trans hu hd,hv,key J hu hw,Or.inr ?_⟩
    rw [hJ,cl_mul ram_nz (ne_zero_of_dvd_ne_zero hi hu)] at hc
    exact (eq_inv_mul_iff_mul_eq.mpr hc).trans (mul_one _)
  exact ⟨I,hd,hne,key I (dvd_refl _) hx,Or.inl hc⟩

theorem principal_height {a : R} (hl : 100000000 ≤ L) (ha : a ∈ space L) :
    1 < (prin a).absNorm ∧ ell (prin a) ≤ 106/10*L := by
  have ht := height hl ha (z := 0) (by simp) (by
    simpa using (show 0 < side L from (side_height (by linarith : 1024 ≤ L)).1))
  rw [zero_sub,prin_neg] at ht
  exact ⟨ht.1,(ell_le (nonzero_of_norm (by linarith [ht.1] : 0 < (prin a).absNorm))).mpr ht.2⟩

variable {z a : R}

namespace Stage
variable (S : Stage z B)

theorem first_irreducible (h : S.Sound L) (ha : a ∈ S.simple L 1325)
    (hb : a ∉ S.bad L true) : Irreducible a := by
  have hl : 0 < L := by linarith [h.fit.window.1]
  have hx := (mem_pool.mp (mem_filter.mp ha).1).1
  obtain ⟨hn,he⟩ := principal_height h.fit.window.1 hx
  obtain ⟨hr,_,hs⟩ := S.low_primes ha
  apply size_criterion hn he
  intro I hd hne hi hc
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  obtain ⟨J,hJ,hJ₁,hJ₂,hJ₃⟩ := strip_ram hp hr (fun p h hp' ht => (hs p h hp' ht).1)
    hd hne hi hc
  apply S.impossible hl ha hb hJ₂ hJ₁
  · rw [ram_inv] at hJ₃
    simpa [neutral] using hJ₃
  rw [show anchor z true = 0 from rfl,map_zero,red_iff_dvd]
  exact hJ

theorem second_irreducible (h : S.Sound L) (ha : a ∈ S.simple L 1325)
    (hb : a ∉ S.bad L false)
    (hz : |z.re| ≤ (side L:ℤ)) (hz' : |z.im| < (side L:ℤ)) :
    Irreducible (z-a) := by
  have hl : 0 < L := by linarith [h.fit.window.1]
  have hx := (mem_pool.mp (mem_filter.mp ha).1).1
  obtain ⟨hn,he⟩ := height h.fit.window.1 hx hz hz'
  have hp := nonzero_of_norm (Nat.lt_trans (by decide : 0 < 1) hn)
  obtain ⟨_,hr,hs⟩ := S.low_primes ha
  apply size_criterion hn ((ell_le hp).mpr he)
  intro I hd hne hi hc
  have hu := rich_of_screen hp hr (fun p h hp' ht => (hs p h hp' ht).2) hd hi
  apply S.impossible hl ha hb hu hne
  · simpa [neutral] using hc
  rw [← red_iff_dvd,map_sub,sub_eq_zero] at hd
  exact hd.symm

end Stage

theorem room_for (z : R) :
    ∀ᶠ L in atTop, |z.re| ≤ (side L:ℤ) ∧ |z.im| < (side L:ℤ) := by
  filter_upwards [side_unbounded.eventually (eventually_ge_atTop z.re.natAbs),
    side_unbounded.eventually (eventually_gt_atTop z.im.natAbs)] with L hr hi
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact ⟨by exact_mod_cast hr,by exact_mod_cast hi⟩

theorem all_six (h6 : Six) (z : R) (hz : z ≠ 0) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u + v = z := by
  obtain ⟨B,hb,hs,he⟩ :=
    (base_large.and (stable_large.and (eventually_ge_atTop (ell (prin z))))).exists
  obtain ⟨S₀⟩ := setup_exists (prin_nz hz) (by linarith [hb.big] : 2 ≤ B) he
  let S : Stage z B := ⟨S₀⟩
  obtain ⟨L,hl,hsp,hsq,h₁,h₂,h₃⟩ :=
    ((S.sound hb h6).and (sparse.and (noSquares.and ((S.lower hb hs).and (room_for z))))).exists
  obtain ⟨a,ha,hu,hv⟩ := S.exists_good hl h6 hsp hsq h₁
  exact ⟨a,z-a,S.first_irreducible hl ha hu,S.second_irreducible hl ha hv h₂ h₃,
    by rw [add_sub_cancel]⟩

theorem complete (z : R) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u + v = z := by
  by_cases hz : z = 0
  · exact representation_even z (by simp [hz])
  rcases six_or_small with h6|h8
  · exact all_six h6 z hz
  exact represent_nonzero z hz (.inr h8)


end Disc104.Fine
end
