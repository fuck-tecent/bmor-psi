import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveCertificates

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

open AdditiveCertificates

variable {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ₀]

theorem fixes_sqrt_of_near_square [CharZero K] (v : Valuation K Γ₀) (h2 : v 2 < 1) (g : K ≃ₐ[k] K)
    (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1) {r a : K}
    (ha : v a = 1) (hga : g a = a) (hgr : g (r ^ 2) = r ^ 2)
    (h : v (r ^ 2 - a ^ 2) ≤ v (2 : K) ^ 2) : g r = r := by
  have ha₀ : a ≠ 0 := by
    intro hh
    rw [hh, map_zero] at ha
    exact zero_ne_one ha
  have he : (r / a) ^ 2 - 1 = (r ^ 2 - a ^ 2) / a ^ 2 := by field_simp
  have hval : v ((r / a) ^ 2 - 1) ≤ v (2 : K) ^ 2 := by
    rwa [he, v.map_div, map_pow, ha, one_pow, div_one]
  have hsq : g ((r / a) ^ 2) = (r / a) ^ 2 := by
    simp only [div_pow, map_div₀, hgr, map_pow, hga]
  have hres' (z : K) (hz : v z ≤ 1) : v (z - g z) < 1 := by
    rw [← neg_sub (g z) z, v.map_neg]
    exact hres z hz
  have hfix := fixes_near_one_root (v := v) g.toRingEquiv hres' h2 hval hsq
  change g (r / a) = r / a at hfix
  rw [map_div₀, hga] at hfix
  exact (div_left_inj₀ ha₀).mp hfix

theorem fixes_sqrt_ratio_trans [IsAlgClosed K] (g : K ≃ₐ[k] K) {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ∀ r, r ^ 2 = a / b → g r = r) (hbc : ∀ r, r ^ 2 = b / c → g r = r)
    (r : K) (hr : r ^ 2 = a / c) : g r = r := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b / c) (n := 2) (by decide)
  have hs₀ : s ≠ 0 := by
    intro he
    rw [he, zero_pow two_ne_zero] at hs
    exact div_ne_zero hb hc hs.symm
  have hrs : (r / s) ^ 2 = a / b := by rw [div_pow, hr, hs]; field_simp
  have hgs := hbc s hs
  have hgr := hab _ hrs
  rw [map_div₀, hgs] at hgr
  exact (div_left_inj₀ hs₀).mp hgr

theorem fixes_sqrt_mul_square (g : K ≃ₐ[k] K) {d s : K} (hs : s ≠ 0) (hgs : g s = s)
    (hd : ∀ r, r ^ 2 = d → g r = r) {r : K} (hr : r ^ 2 = d * s ^ 2) : g r = r := by
  have hh : (r / s) ^ 2 = d := by rw [div_pow, hr, mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]
  have ht := hd _ hh
  rw [map_div₀, hgs] at ht
  exact (div_left_inj₀ hs).mp ht

theorem fixes_sqrt_ratio_of_close [CharZero K] (v : Valuation K Γ₀) (h2 : v 2 < 1) (g : K ≃ₐ[k] K)
    (hres : ∀ z, v z ≤ 1 → v (g z - z) < 1) {x y : K} (hy : y ≠ 0)
    (hgx : g x = x) (hgy : g y = y) (h : v (x - y) ≤ v (2 : K) ^ 2 * v y)
    (r : K) (hr : r ^ 2 = x / y) : g r = r := by
  have hv : v (r ^ 2 - 1) ≤ v (2 : K) ^ 2 := by
    rw [hr, show x / y - 1 = (x - y) / y by field_simp, v.map_div,
      div_le_iff₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hy))]
    exact h
  have hh : g (r ^ 2) = r ^ 2 := by rw [hr, map_div₀, hgx, hgy]
  apply fixes_sqrt_of_near_square v h2 g hres (a := 1) v.map_one (map_one g) hh
  simpa only [one_pow] using hv

end Conjectures.Goldbach.FnsTwistsAtTwoAux
