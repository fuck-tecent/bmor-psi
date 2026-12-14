import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileDefs
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriOneBase
import Main
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRectBoundCore

/- TriTileCloseLabel -/
section

/-! A common logarithmic label gives a uniform bound for quotients. -/

namespace Tri
open Finset Filter Real

variable {x k : ℕ} {a b r u : Fin k → ℕ}

theorem tile_prime (hu : u ∈ tile x a b r) (i : Fin k) : (u i).Prime := by
  have h := Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i
  exact (mem_filter.mp (mem_filter.mp h).1).2

theorem tile_val_pos (hu : u ∈ tile x a b r) : 0 < val u :=
  Finset.prod_pos fun i _ => (tile_prime hu i).pos

theorem tile_le_val (hu : u ∈ tile x a b r) (i : Fin k) : u i ≤ val u :=
  Nat.le_of_dvd (tile_val_pos hu) (dvd_prod_of_mem u (mem_univ i))

namespace TileClose

private theorem floor_gap {A s t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (he : ⌊A*s⌋₊ = ⌊A*t⌋₊) :
    s - t ≤ 1 / A := by
  have hp := Nat.lt_floor_add_one (A*s)
  rw [he] at hp
  have hf := Nat.floor_le (mul_nonneg hA.le ht)
  rw [le_div_iff₀ hA]
  linarith

set_option maxRecDepth 3000 in
theorem label_gap {p t : ℕ} (hL : 0 < L x) (he : label x p = label x t) :
    log p - log t ≤ 1 / L x ^ 100 := by
  unfold label at he
  exact @floor_gap (L x ^ 100) (log p) (log t) (pow_pos hL 100) (log_natCast_nonneg t) he

theorem defect {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : log n - log m ≤ c) :
    n - m ≤ c * n := by
  have he := Real.log_le_sub_one_of_pos (div_pos hm hn)
  rw [Real.log_div hm.ne' hn.ne'] at he
  have h : 1 - c ≤ m / n := by linarith
  linarith [(le_div_iff₀ hn).mp h]

end TileClose

theorem label_le_two : ∀ᶠ x : ℕ in atTop, ∀ {p r : ℕ}, 0 < p → 0 < r →
    label x p = label x r → p ≤ 2*r := by
  filter_upwards [l_big 2] with x hx
  intro p r hp hr h
  have hl : 2 ≤ L x ^ 100 := hx.trans (le_self_pow₀ (by linarith) (by decide))
  have he := TileClose.label_gap (by linarith : 0 < L x) h
  have he' : log p - log r ≤ 1 / 2 := he.trans (one_div_le_one_div_of_le (by norm_num) hl)
  have hd := TileClose.defect (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hr) he'
  exact_mod_cast (show (p:ℝ) ≤ 2*r by linarith)

end Tri

end

/- TriRectChar -/
section

/-! The character-product argument adapts OC.Brick.char_bound_grh in
PortWangRefinedOccupationAsymptoticUpperPremise.BrickChar, using logtrusoul's
prime-interval estimate in Dyadic2kLitHighModulusGhClosure.Part007
(Apache-2.0). Each occupied side is precisely a prime interval, since
both height and label are monotone on positive integers. -/

namespace Tri
open Finset Filter
open scoped Classical
noncomputable section

private def slice (x a b r : ℕ) := (side x a b).filter fun p => label x p = r

private theorem mem_slice {x a b r p : ℕ} :
    p ∈ slice x a b r ↔ (a ≤ p ∧ p < b) ∧ p.Prime ∧
      676/10000 ≤ height x p ∧ label x p = r := by
  simp only [slice, side, primes, mem_filter, mem_Ico, and_assoc]

private theorem tile_split (x : ℕ) {k : ℕ} (a b r : Fin k → ℕ) :
    tile x a b r = Fintype.piFinset (fun i => slice x (a i) (b i) (r i)) := by
  ext u
  simp only [tile, tuples, slice, mem_filter, Fintype.mem_piFinset, tag, funext_iff,
    forall_and]

private theorem label_mono {x p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    label x p ≤ label x q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast hpq)) (by positivity))

private theorem height_mono {x p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    height x p ≤ height x q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hpq))
    (Real.log_natCast_nonneg x)

private theorem slice_interval {x a b r u : ℕ} (hx : 100 ≤ Real.log x)
    (hu : u ∈ slice x a b r) :
    ∃ l v : ℕ, 2 ≤ l ∧ l ≤ v ∧ v ∈ slice x a b r ∧
      slice x a b r = Dyadic2k.P3star.primeInterval l v := by
  let I := slice x a b r
  have hn : I.Nonempty := ⟨u,hu⟩
  let m := I.min' hn
  let v := I.max' hn
  obtain ⟨⟨hma,_⟩,hm,hheight,hlabel⟩ := mem_slice.mp (show m ∈ I from I.min'_mem hn)
  have hv : v ∈ I := I.max'_mem hn
  obtain ⟨⟨_,hvb⟩,_,_,hr⟩ := mem_slice.mp hv
  have hmv : m ≤ v := I.min'_le v hv
  have hm3 : 3 ≤ m := by
    by_contra! h
    have he : m = 2 := by have := hm.two_le; omega
    rw [height, le_div_iff₀ (by linarith only [hx]), he, Nat.cast_ofNat] at hheight
    linarith only [hheight, hx, Real.log_two_lt_d9]
  refine ⟨m - 1, v, by omega, by omega, hv, ?_⟩
  ext p
  rw [Dyadic2k.P3star.primeInterval, mem_filter, mem_Ioc]
  constructor
  · intro hp
    have hmp : m ≤ p := I.min'_le p hp
    exact ⟨⟨by omega, I.le_max' p hp⟩,(mem_slice.mp hp).2.1⟩
  · rintro ⟨⟨hl,hp⟩,hprim⟩
    have hmp : m ≤ p := by omega
    exact mem_slice.mpr ⟨⟨hma.trans hmp, hp.trans_lt hvb⟩, hprim,
      hheight.trans (height_mono hm.pos hmp), le_antisymm
        ((label_mono hprim.pos hp).trans_eq hr) (hlabel ▸ label_mono hm.pos hmp)⟩

private theorem log_price (C : ℝ) :
    ∀ᶠ x : ℕ in atTop, 18*C*Real.log x ^ 2 ≤ (L x)^4 := by
  have hlim : Tendsto (fun x : ℕ => Real.log x ^ 2 / (L x)^4) atTop (nhds 0) := by
    simp only [l_pow, Nat.cast_ofNat]
    simpa only [Function.comp_def, Real.rpow_two] using
      (isLittleO_log_rpow_rpow_atTop (2:ℝ)
        (by norm_num : (0:ℝ) < 0.000001 * 4)).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := hlim.const_mul (18*C)
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, l_big 1] with x hx hl
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hl) _), one_mul] at hx
  exact hx

private theorem log_square {x q v : ℕ} [NeZero q] (hx : 32 ≤ x) (hq : q ≤ 4*x)
    (hv : 2 ≤ v) (hvx : v ≤ 4*x) :
    Real.log (2 * (q:ℝ) * v) ^ 2 ≤ (3 * Real.log x)^2 := by
  have hq1 := NeZero.pos q
  have h₁ : 1 ≤ 2 * (q:ℝ) * v := by
    have hh : 0 < 2*q*v := by positivity
    exact_mod_cast (show 1 ≤ 2*q*v from hh)
  have h₂ : 2 * (q:ℝ) * v ≤ (x:ℝ)^3 := by
    norm_cast
    calc
      _ ≤ 2 * (4*x) * (4*x) := by gcongr
      _ = 32 * x^2 := by ring
      _ ≤ x*x^2 := by gcongr
      _ = _ := by ring
  have hh := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  exact pow_le_pow_left₀ (Real.log_nonneg h₁) hh _

private theorem char_side :
    ∀ᶠ x : ℕ in atTop, ∀ {q : ℕ} [NeZero q], q ≤ 4*x →
    ∀ {a b r u : ℕ}, u ∈ slice x a b r → u ≤ 2*x →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ slice x a b r, χ (p : ZMod q)‖ ≤ Real.sqrt u * (L x)^4 := by
  obtain ⟨C,hC,hh⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal LFunction_eq_zero_re
  filter_upwards [eventually_ge_atTop (32 : ℕ), log_price C, label_le_two,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100]
    with x hx hcost htwo hxlog
  intro q _ hq a b r u hu hux χ hχ
  obtain ⟨l,v,hl,hlv,hv,hI⟩ := slice_interval hxlog hu
  have hle : v ≤ 2*u := htwo (mem_slice.mp hv).2.1.pos (mem_slice.mp hu).2.1.pos
    ((mem_slice.mp hv).2.2.2.trans (mem_slice.mp hu).2.2.2.symm)
  have hs : Real.sqrt v ≤ 2 * Real.sqrt u := by
    refine (Real.sqrt_le_sqrt (show (v:ℝ) ≤ 2*u by exact_mod_cast hle)).trans ?_
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hlog := log_square hx hq (hl.trans hlv) (by omega)
  rw [hI]
  refine (hh q χ hχ l v hl hlv).trans ?_
  calc
    _ ≤ C * (2 * Real.sqrt u) * (3 * Real.log x)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hC.le) hlog (by positivity) (by positivity)
    _ = Real.sqrt u * (18*C*Real.log x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)

theorem rect_char : ∀ᶠ x : ℕ in atTop, ∀ {q k : ℕ} [NeZero q], q ≤ 4*x → k ≤ 7 →
    ∀ (a b r u : Fin k → ℕ), u ∈ tile x a b r → val u ≤ 2*x →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ v ∈ tile x a b r, χ (val v : ZMod q)‖ ≤ Real.sqrt (val u:ℝ) * (L x)^30 := by
  filter_upwards [char_side, l_big 1] with x hside hL
  intro q k _ hq hk a b r u hu hux χ hχ
  let I := fun i => slice x (a i) (b i) (r i)
  have hprod : (∑ v ∈ tile x a b r, χ (val v : ZMod q)) =
      ∏ i, ∑ p ∈ I i, χ (p : ZMod q) := by
    rw [prod_univ_sum I (fun _ n => χ (n : ZMod q)), tile_split]
    simp only [val, Nat.cast_prod, map_prod, I]
  have hui : ∀ i, u i ∈ I i := Fintype.mem_piFinset.mp ((tile_split x a b r) ▸ hu)
  rw [hprod, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hside hq (hui i) ((tile_le_val hu i).trans hux) χ hχ)).trans ?_
  rw [prod_mul_distrib, ← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (u i)),
    ← Nat.cast_prod, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)

end
end Tri

end

/- TriRectBound -/
section

/-! The contribution of one active rectangle in the small-modulus estimate. -/

namespace Tri
open Filter

theorem rect_bound : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y q i j : ℕ}
    {a b : Fin i → ℕ} {c d : Fin j → ℕ} {r : Fin i → ℕ} {s : Fin j → ℕ},
    Scale x D Q U → Window x y → q ∈ qset x Q → i+j ≤ 7 → active x y U a b c d r s →
    ‖rect x q a b c d r s‖ ≤ Real.sqrt (x:ℝ) * (L x)^65 :=
  rect_bound_of rect_char

end Tri

end
