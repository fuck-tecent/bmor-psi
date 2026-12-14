import Conjectures.Goldbach.Ogp12SmallPrimes.Translations

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset
open scoped Classical
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (unitModuli moduli tau harmonic_majorant)
open Gaussian (typeICode)
noncomputable section

def extent (X : ℝ) (d : ℕ) := Real.sqrt (8 * X / d)

def spanBox (Y : ℝ) := Icc (-(⌊Y⌋₊ : ℤ)) (⌊Y⌋₊ : ℤ)

def window (F : Form) (X : ℝ) (w : Point) (q c : ℕ) :=
  let S := spanBox (extent X (F.size w))
  (S ×ˢ S).filter fun z => axisTest X (project F w z).1 ∧ F.size z * F.size w % q = c % q

def tile (q : ℕ) (Y : ℝ) := Icc (-(⌊Y / q⌋₊ : ℤ) - 1) (⌊Y / q⌋₊ : ℤ)

variable {X θ Y : ℝ} {b q c d : ℕ} {F : Form} {w z t : Point}

lemma mem_spanBox {m : ℤ} (hy : 0 ≤ Y) : m ∈ spanBox Y ↔ (m.natAbs : ℝ) ≤ Y := by
  rw [spanBox, mem_Icc, ← Nat.le_floor_iff hy]
  omega

lemma quotient_mem (hq : 1 ≤ q) (hy : 0 ≤ Y) {m : ℤ} (hm : m ∈ spanBox Y) :
    m / q ∈ tile q Y := by
  have hq' : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  have hq'' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hh : m.natAbs < (⌊Y / q⌋₊ + 1) * q := by
    have hl := ((mem_spanBox hy).mp hm).trans_lt ((div_lt_iff₀ hq'').mp (Nat.lt_floor_add_one (Y / q)))
    exact_mod_cast hl
  have hh' : (m.natAbs : ℤ) < ((⌊Y / q⌋₊ : ℤ) + 1) * q := by exact_mod_cast hh
  rw [tile, mem_Icc, Int.le_ediv_iff_mul_le hq', ← Int.lt_add_one_iff (a := m / (q : ℤ)), Int.ediv_lt_iff_lt_mul hq',
    show (-(⌊Y / q⌋₊ : ℤ) - 1) * q = -(((⌊Y / q⌋₊ : ℤ) + 1) * q) by ring]
  omega

lemma tile_size (hq : 1 ≤ q) (hy : (q : ℝ) ≤ Y) : ((tile q Y).card : ℝ) ≤ 4 * Y / q := by
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hh : 1 ≤ Y / q := (one_le_div hp).mpr hy
  rw [show (tile q Y).card = 2 * ⌊Y / q⌋₊ + 2 by unfold tile; rw [Int.card_Icc]; omega]
  push_cast
  rw [mul_div_assoc]
  linarith [Nat.floor_le (zero_le_one.trans hh)]

lemma code_eq (hq : 1 ≤ q) (hz : 0 < (project F w z).1) (ht : 0 < (project F w t).1)
    (he : typeICode q (project F w z) = typeICode q (project F w t)) :
    (F.pair z w : ZMod q) = F.pair t w ∧ (wedge w z : ZMod q) = wedge w t := by
  let : NeZero q := ⟨by omega⟩
  have hpz : 0 ≤ F.pair z w := by simp only [project] at hz; omega
  have hpt : 0 ≤ F.pair t w := by simp only [project] at ht; omega
  simp only [typeICode, project, Prod.mk.injEq] at he
  refine ⟨?_, ZMod.val_injective _ he.2⟩
  rw [ZMod.intCast_eq_intCast_iff, ← Int.toNat_of_nonneg hpz, ← Int.toNat_of_nonneg hpt,
    Int.natCast_modEq_iff]
  exact he.1

lemma invert_code (hf : F.Reduced b) (hd : (F.size w).Coprime q)
    (hp : (F.pair z w : ZMod q) = F.pair t w) (hv : (wedge w z : ZMod q) = wedge w t) :
    Int.ModEq q z.1 t.1 ∧ Int.ModEq q z.2 t.2 := by
  have hu : IsUnit (F.size w : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hd
  have he (x : Point) : (F.size w : ℤ) * x.1 = w.1 * F.pair x w + (F.orthogonal w).1 * wedge w x ∧
      (F.size w : ℤ) * x.2 = w.2 * F.pair x w + (F.orthogonal w).2 * wedge w x := by
    rw [hf.cast_size]
    simp only [Form.quad, Form.pair, Form.orthogonal, wedge]
    constructor <;> ring
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  constructor <;> apply hu.mul_left_cancel <;> rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_mul]
  · rw [(he z).1, (he t).1]; simp only [Int.cast_add, Int.cast_mul, hp, hv]
  · rw [(he z).2, (he t).2]; simp only [Int.cast_add, Int.cast_mul, hp, hv]

lemma tile_inj {x y : ℤ} (hc : Int.ModEq q x y) (he : x / q = y / q) : x = y := by
  have hx := Int.emod_add_mul_ediv x q
  rw [show x % (q : ℤ) = y % q from hc, he, Int.emod_add_mul_ediv] at hx
  exact hx.symm

lemma window_inj (hf : F.Reduced b) (hq : 1 ≤ q) (hc : c.Coprime q) :
    Set.InjOn (fun z : Point => (typeICode q (project F w z), z.1 / (q : ℤ), z.2 / (q : ℤ)))
      (window F X w q c) := by
  intro z hz t ht he
  obtain ⟨_, ⟨hp, _⟩, hm⟩ := mem_filter.mp hz
  have hprod : (F.size z * F.size w).Coprime q := (show Nat.ModEq q _ _ from hm).gcd_eq.trans hc
  have hd := hprod.of_dvd_left (dvd_mul_left (F.size w) (F.size z))
  obtain ⟨_, ⟨hp', _⟩, _⟩ := mem_filter.mp ht
  simp only [Prod.mk.injEq] at he
  obtain ⟨hpair, hwedge⟩ := code_eq hq hp.pos hp'.pos he.1
  obtain ⟨h₁, h₂⟩ := invert_code hf hd hpair hwedge
  exact Prod.ext (tile_inj h₁ he.2.1) (tile_inj h₂ he.2.2)

lemma extent_lower (hx : 1 ≤ X) (hd : 1 ≤ d) (hd' : (d : ℝ) < X ^ (3 / 8 : ℝ))
    (hq : (q : ℝ) ≤ X ^ (1 / 8 : ℝ)) : (q : ℝ) ≤ extent X d := by
  have hx' : 0 < X := by linarith
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hp).mpr ?_)
  calc
    _ ≤ (X ^ (1 / 8 : ℝ)) ^ 2 * X ^ (3 / 8 : ℝ) := by gcongr
    _ = X ^ (5 / 8 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_add hx']; norm_num
    _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ ≤ _ := by rw [Real.rpow_one]; linarith

theorem window_card (hx : 1 ≤ X) (hf : F.Reduced b) (hw : usable b X θ (F.size w))
    (hq : 1 ≤ q) (hc : c.Coprime q) (hqx : (q : ℝ) ≤ X ^ (1 / 8 : ℝ)) :
    ((window F X w q c).card : ℝ) ≤ 256 * X / F.size w * (tau q / q) := by
  let Y := extent X (F.size w)
  let R := tile q Y
  let : NeZero q := ⟨by omega⟩
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : 1 ≤ F.size w := (Nat.zero_le _).trans_lt hw.2.2.1
  have hy : (q : ℝ) ≤ Y := extent_lower hx hd hw.2.2.2 hqx
  have hy' : 0 ≤ Y := hp.le.trans hy
  have hc' : (window F X w q c).card ≤ (conic b q c ×ˢ (R ×ˢ R)).card := by
    refine card_le_card_of_injOn _ ?_ (window_inj hf hq hc)
    intro z hz
    obtain ⟨hz, ⟨hpr, hcut⟩, hm⟩ := mem_filter.mp hz
    obtain ⟨h₁, h₂⟩ := mem_product.mp hz
    refine mem_product.mpr ⟨?_, mem_product.mpr ⟨quotient_mem hq hy' h₁, quotient_mem hq hy' h₂⟩⟩
    have hlt : q < (project F w z).1 := Nat.cast_lt.mp
      ((hqx.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))).trans_lt hcut)
    have hcop := Nat.coprime_of_lt_prime (by omega : q ≠ 0) hlt hpr
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      mem_range.mpr (ZMod.val_lt _)⟩, (Nat.mod_modEq _ _).gcd_eq.trans hcop, ?_⟩
    rw [typeICode_value, hf.product hpr.pos, hm]
  rw [card_product, card_product] at hc'
  have hcon : ((conic b q c).card : ℝ) ≤ q * (2 * tau q) := by
    unfold tau; exact_mod_cast conic_bound b c hq
  have hr : (R.card : ℝ) ≤ 4 * Y / q := tile_size hq hy
  have hx' : 0 < X := by linarith
  have hs : Y ^ 2 = 8 * X / F.size w := Real.sq_sqrt (by positivity)
  have hd' : (0 : ℝ) < F.size w := Nat.cast_pos.mpr hd
  have ht : 0 ≤ tau q := Nat.cast_nonneg _
  refine (Nat.cast_le.mpr hc').trans ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ q * (2 * tau q) * (4 * Y / q * (4 * Y / q)) := by gcongr
    _ = 32 * Y ^ 2 * (tau q / q) := by field_simp; ring
    _ = _ := by rw [hs]; ring

theorem windows_total (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hf : F.Reduced b) (hw : usable b X θ (F.size w)) (c : ℕ → ℕ) :
    ∑ q ∈ unitModuli X θ c, ((window F X w q (c q)).card : ℝ) ≤
      1024 * X / F.size w * Real.log X ^ 2 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, hr'⟩ := modulus_range hx hθ (by linarith)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hr) hr'
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, 256 * X / F.size w * (tau q / q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hu, hc⟩ := mem_filter.mp hq
      obtain ⟨hp, hq'⟩ := mem_Icc.mp hu
      exact window_card hx hf hw hp hc ((Nat.le_floor_iff (by positivity)).mp hq' |>.trans
        (Real.rpow_le_rpow_of_exponent_le hx hθ'.le))
    _ ≤ ∑ q ∈ moduli X θ, 256 * X / F.size w * (tau q / q) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => ?_
      unfold tau; positivity
    _ ≤ 256 * X / F.size w * (1 + Real.log ⌊X ^ θ⌋₊) ^ 2 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_one, moduli] using harmonic_majorant hr 1
    _ ≤ 256 * X / F.size w * (2 * Real.log X) ^ 2 := by
      have ht : 0 ≤ Real.log ⌊X ^ θ⌋₊ := Real.log_nonneg (Nat.one_le_cast.mpr hr)
      gcongr; linarith
    _ = _ := by ring

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
