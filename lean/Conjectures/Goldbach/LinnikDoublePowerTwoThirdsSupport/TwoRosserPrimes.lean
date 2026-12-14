import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserMass
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoBricksUpper

/- TwoRosserNorm -/
section

/-! Two normalizations for the enlarged box. In the first moment the
sieving set is empty. For a pair, the level and cutoff come from
TwoRosserMass independently of the excluded prime factors. -/

open Finset Filter Dyadic2k.RI
open scoped Classical Topology

namespace Lin2.Rosser

private theorem growth {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c < (N : ℝ)^t :=
  ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop c)

private theorem error_small {δ ε C : ℝ} (hδ : 0 < δ) (he : 0 < ε) (hC : 1 ≤ C)
    (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(1 / 2 - δ) →
      Real.log N / N * (Real.log N / 2) *
        (C * D * Real.sqrt N * Real.log N ^ (3*r)) ≤ ε := by
  have hlim : Tendsto (fun N : ℕ =>
      (C/2) * (Real.log N ^ (3*r+2) / (N:ℝ)^δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using
      ((isLittleO_log_rpow_rpow_atTop (↑(3*r+2 : ℕ)) hδ).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C/2)
  filter_upwards [hlim.eventually_le_const he, eventually_ge_atTop (1 : ℕ)] with N h hN
  intro D hd
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hc := zero_lt_one.trans_le hC
  refine le_trans ?_ h
  calc
    _ ≤ Real.log N / N * (Real.log N / 2) *
        (C * (N : ℝ)^(1 / 2 - δ) * Real.sqrt N * Real.log N ^ (3*r)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_assoc C, ← Real.rpow_add hn,
        show 1/2 - δ + 1/2 = 1 - δ by ring, Real.rpow_sub hn, Real.rpow_one, pow_add]
      field_simp

private theorem level_small (H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, H * ⌊(N : ℝ)^(1 / 2 - δ)⌋₊ ≤ 2*N := by
  filter_upwards [growth (by norm_num : (0 : ℝ) < 1/2) H,
    eventually_ge_atTop (1 : ℕ)] with N h hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0 : ℝ) < N := by linarith
  have hd : (⌊(N : ℝ)^(1/2 - δ)⌋₊ : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hn (sub_le_self _ hδ.le))
  have hm := mul_le_mul h.le hd (by positivity) (by positivity)
  rw [← Real.rpow_add hx, show (1/2:ℝ) + 1/2 = 1 by norm_num, Real.rpow_one] at hm
  exact le_trans (by exact_mod_cast hm : H * ⌊(N : ℝ)^(1 / 2 - δ)⌋₊ ≤ N) (by omega)

private theorem plain_mass {P : Finset ℕ} :
    oddTotientMass 2 (rosserArithmeticWeight P 2 true) ≤ 1 := by
  have hm : oddModuli 2 = {1} := by decide
  rw [oddTotientMass, hm, sum_singleton, Nat.totient_one, Nat.cast_one, div_one]
  exact (le_abs_self _).trans (rosserArithmeticWeight_abs_le_one ..)

theorem one (r : ℕ) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {α u ε : ℝ} (hα : 0 < α) (hu : 1 < u) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a →
      ∀ S U : Finset (Fin r → ℕ),
      (∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ (N : ℝ)^α ≤ p i) →
      (∀ p : Fin r → ℕ, (∏ i, (p i : ℝ)) ≤ u*N →
        (∀ i, (p i).Prime ∧ ∃ x ∈ S, ∃ y ∈ S, x i ≤ p i ∧ p i ≤ y i) → p ∈ U) →
      Real.log N / N * ((S.filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a)).card : ℝ) ≤
        1 / (H.totient : ℝ) * u * (Real.log N / N * U.card) + ε := by
  obtain ⟨C,hC,hb⟩ := Bricks.upper (r := r) hu
  filter_upwards [growth hα H, eventually_ge_atTop H, eventually_ge_atTop (2 : ℕ),
    growth (by norm_num : (0 : ℝ) < 1/2 - 1/4) 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2,
    error_small (by norm_num : (0 : ℝ) < 1/4) he hC r] with N hbnd hHN hn hD hl herr
  intro a ha S U hS hU
  have hS' (p) (hp : p ∈ S) : (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ H < p i ∧ 0 < p i := by
    refine ⟨(hS p hp).1, fun i => ?_⟩
    obtain ⟨hpi,hli⟩ := (hS p hp).2 i
    exact ⟨hpi, by exact_mod_cast hbnd.trans_le hli, hpi.pos⟩
  have h := hb (D := 2) (z := 0) hn hH (by decide) (by decide) (by omega)
    a ha 0 S U hS' hU (1 / (H.totient : ℝ)) (by positivity)
    (div_le_div_of_nonneg_right plain_mass (by positivity))
  have hempty : allowed (H * (0 : ℤ).natAbs) 0 = ∅ := by
    ext q
    simp [allowed]
  simp only [hempty, notMem_empty, false_implies, implies_true, and_true, Nat.cast_ofNat] at h
  change 2 ≤ Real.log N at hl
  have hlog : 0 ≤ Real.log N := by linarith only [hl]
  have hc := zero_lt_one.trans_le hC
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.log N / N))
  rw [mul_add, show Real.log N / N * (1 / (H.totient : ℝ) * u * U.card) =
    1 / (H.totient : ℝ) * u * (Real.log N / N * U.card) by ring]
  refine add_le_add le_rfl (le_trans ?_ (herr 2 (by simpa using hD.le)))
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by linarith only [hl])) (by positivity)

theorem two (r : ℕ) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {α s u ε : ℝ} (hα : 0 < α) (hl : 3 ≤ s) (hs : s ≤ 4) (hu : 1 < u) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ, Δ ≠ 0 →
      ∀ S U : Finset (Fin r → ℕ),
      (∀ p ∈ S, (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ (N : ℝ)^α ≤ p i) →
      (∀ p : Fin r → ℕ, (∏ i, (p i : ℝ)) ≤ u*N →
        (∀ i, (p i).Prime ∧ ∃ x ∈ S, ∃ y ∈ S, x i ≤ p i ∧ p i ≤ y i) → p ∈ U) →
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        ((S.filter (fun p => ((∏ i, p i : ℕ) : ZMod H) = a ∧
           ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^α → ¬ (q : ℤ) ∣ ((∏ i, p i : ℕ) : ℤ) + Δ)).card : ℝ) ≤
        (cost α s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) * u *
          (Real.log N / N * U.card) + ε := by
  obtain ⟨C,hC,hb⟩ := Bricks.upper (r := r) hu
  obtain ⟨δ, θ, hδ, _, _, _, hmass⟩ := mass_bound hα hl hs he
  filter_upwards [growth hα H, eventually_ge_atTop (2 : ℕ), hmass,
    level_small H hδ, error_small hδ he hC r] with N hbnd hn hm hlevel herr
  intro a ha Δ hΔ S U hS hU
  let B := H * Δ.natAbs
  let D := ⌊(N : ℝ)^(1/2 - δ)⌋₊
  let z := ⌊(N : ℝ)^θ⌋₊
  have hB : 0 < B := Nat.mul_pos (NeZero.pos H) (Int.natAbs_pos.mpr hΔ)
  have hg := hm.2.2.2 B hB (dvd_mul_of_dvd_left hH _)
  have hcut : (z : ℝ) < (N : ℝ)^α := hm.2.2.1
  have hS' (p) (hp : p ∈ S) : (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ H < p i ∧ z < p i := by
    refine ⟨(hS p hp).1, fun i => ?_⟩
    obtain ⟨hpi,hli⟩ := (hS p hp).2 i
    exact ⟨hpi, by exact_mod_cast hbnd.trans_le hli, by exact_mod_cast hcut.trans_le hli⟩
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have hc : 0 < cost α s := mul_pos (lt_max_of_lt_left (by norm_num)) (price_pos hl)
  let M := (cost α s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient)
  have hmain : oddTotientMass D (weight B z D) / (H.totient : ℝ) ≤ M / (Real.log N / 2) := by
    rw [le_div_iff₀ (by positivity : 0 < Real.log N / 2)]
    calc
      _ = (Real.log N / 2 * oddTotientMass D (weight B z D)) / H.totient := by ring
      _ ≤ _ := (div_le_div_of_nonneg_right hg (by positivity : (0 : ℝ) ≤ H.totient)).trans_eq
        (by unfold M; ring)
  have h := hb hn hH hm.1 hm.2.1 hlevel a ha Δ S U hS' hU
    (M / (Real.log N / 2)) (by unfold M; positivity) hmain
  have hj := mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ Real.log N / N * (Real.log N / 2))
  refine le_trans ?_ (hj.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hp,hp₁,hp₂⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,hp₁,fun q hq => hp₂ q (mem_filter.mp hq).2.1 ?_⟩
    exact lt_of_le_of_lt (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2 : (q:ℝ) ≤ z)
      hcut
  rw [mul_add]
  refine add_le_add ?_ (herr D (Nat.floor_le (by positivity)))
  change _ ≤ M * u * (Real.log N / N * U.card)
  field_simp
  exact le_rfl

end Lin2.Rosser

end

/- TwoRosserPrimes -/
section

/-! The one-prime case. Enlarging the single coordinate does not introduce
primes beyond the largest prime in the original set. -/

open Finset Filter
open scoped Classical Topology
namespace Lin2.Rosser

private theorem ap_limit {H : ℕ} [NeZero H] {a : ZMod H} (ha : IsUnit a) :
    Tendsto (fun N : ℕ => Real.log N / N *
      ((N.primesLE.filter (fun (p : ℕ) => (p : ZMod H) = a)).card : ℝ))
      atTop (𝓝 (1 / (H.totient : ℝ))) := by
  have hac : a.val.Coprime H := (ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using ha)
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hac).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [one_div]
  refine h.congr' (Eventually.of_forall fun N => ?_)
  have hf (p : ℕ) : p ≡ a.val [MOD H] ↔ (p : ZMod H) = a := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.primesLE_eq_filter_Ioc_zero,
    filter_filter, hf]
  ring

theorem prime_one {H : ℕ} [NeZero H] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a →
      Real.log N / N * ((N.primesLE.filter (fun (p : ℕ) => (p : ZMod H) = a)).card : ℝ) ≤
        1 / (H.totient : ℝ) + ε := by
  refine eventually_all.mpr fun a => ?_
  by_cases ha : IsUnit a
  · exact ((ap_limit ha).eventually_le_const (lt_add_of_pos_right _ he)).mono fun _ h _ => h
  exact Eventually.of_forall fun _ ha' => (ha ha').elim

private theorem prime_limit :
    Tendsto (fun N : ℕ => Real.log N / N * (N.primesLE.card : ℝ)) atTop (𝓝 1) := by
  have h := ap_limit (isUnit_one : IsUnit (1 : ZMod 1))
  simpa [Subsingleton.elim (α := ZMod 1) _ (1 : ZMod 1),
    Nat.totient_one] using h

private theorem margin {c ε : ℝ} (he : 0 < ε) :
    ∃ u : ℝ, 1 < u ∧ (c + ε/2) * u * u ≤ c + ε := by
  have ht : ContinuousAt (fun x : ℝ => (c + ε/2) * x * x) 1 := by fun_prop
  have h : ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u ∧ (c + ε/2) * u * u ≤ c + ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (ht.tendsto.eventually_le_const (by linarith : (c + ε/2) * 1 * 1 < c + ε)).filter_mono
        nhdsWithin_le_nhds] with u hu h
    exact ⟨hu,h⟩
  exact h.exists

private theorem low_error {α ε : ℝ} (hα : α < 1) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.log N / N * (Real.log N / 2) * (N:ℝ)^α ≤ ε := by
  have hlim : Tendsto (fun N : ℕ =>
      (Real.log N ^ 2 / (N:ℝ)^(1 - α)) / 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, zero_div] using
      ((isLittleO_log_rpow_rpow_atTop (↑(2 : ℕ)) (sub_pos.mpr hα)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).div_const 2
  filter_upwards [hlim.eventually_le_const he, eventually_gt_atTop (0 : ℕ)] with N h hN
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_sub (by positivity : (0:ℝ) < N), Real.rpow_one, div_div_eq_mul_div]
  ring

private theorem split_low (N : ℕ) (α : ℝ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((N.primesLE.filter Q).card : ℝ) ≤
      (((N.primesLE.filter (fun p : ℕ => (N:ℝ)^α ≤ p)).filter Q).card : ℝ) + (N:ℝ)^α := by
  let T := (N.primesLE.filter (fun p : ℕ => (N:ℝ)^α ≤ p)).filter Q
  have hs : N.primesLE.filter Q ⊆ T ∪ Icc 1 ⌊(N:ℝ)^α⌋₊ := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    by_cases h : (N:ℝ)^α ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,h⟩,hq⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,
      Nat.le_floor (le_of_not_ge h)⟩)
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact le_trans (by exact_mod_cast h : ((N.primesLE.filter Q).card : ℝ) ≤ (T.card : ℝ) +
    (⌊(N:ℝ)^α⌋₊ : ℝ)) (add_le_add le_rfl (Nat.floor_le (by positivity)))

private def const_tuple (n : ℕ) : Fin 1 → ℕ := fun _ => n

private theorem const_injective : Function.Injective const_tuple :=
  fun _ _ h => congrFun h 0

private theorem prime_range {N : ℕ} {α : ℝ} :
    ∀ p ∈ (N.primesLE.filter (fun t : ℕ => (N:ℝ)^α ≤ t)).image const_tuple,
      (∏ i, p i) ≤ N ∧ ∀ i, (p i).Prime ∧ (N:ℝ)^α ≤ p i := by
  intro p hp
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
  obtain ⟨hp,hα⟩ := mem_filter.mp ht
  rw [Fintype.prod_unique]
  exact ⟨Nat.le_of_mem_primesLE hp, fun _ => ⟨Nat.prime_of_mem_primesLE hp,hα⟩⟩

private theorem prime_close {N : ℕ} {α u : ℝ} (p : Fin 1 → ℕ)
    (_ : (∏ i, (p i : ℝ)) ≤ u * N)
    (h : ∀ i, (p i).Prime ∧
      ∃ x ∈ (N.primesLE.filter (fun t : ℕ => (N:ℝ)^α ≤ t)).image const_tuple,
      ∃ y ∈ (N.primesLE.filter (fun t : ℕ => (N:ℝ)^α ≤ t)).image const_tuple,
        x i ≤ p i ∧ p i ≤ y i) : p ∈ N.primesLE.image const_tuple := by
  obtain ⟨hp,_,_,y,hy,_,hle⟩ := h 0
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
  have hN := Nat.le_of_mem_primesLE (mem_filter.mp ht).1
  refine mem_image.mpr ⟨p 0, Nat.mem_primesLE.mpr ⟨hle.trans hN,hp⟩,?_⟩
  exact funext fun i => congrArg p (Subsingleton.elim 0 i)

theorem prime_two {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {α s ε : ℝ} (hα : 0 < α) (hα' : α < 1) (hl : 3 ≤ s) (hs : s ≤ 4) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ, Δ ≠ 0 →
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        ((N.primesLE.filter (fun (p : ℕ) => (p : ZMod H) = a ∧
           ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^α → ¬ (q : ℤ) ∣ (p : ℤ) + Δ)).card : ℝ) ≤
        (cost α s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) + ε := by
  have he₂ : 0 < ε / 2 := by positivity
  obtain ⟨u,hu,hcu⟩ := margin (c := cost α s) he
  filter_upwards [Rosser.two 1 hH hα hl hs hu he₂,
    prime_limit.eventually_le_const hu, low_error hα' he₂] with N h hpi herr
  intro a ha Δ hΔ
  let Q := fun p : ℕ => (p : ZMod H) = a ∧
    ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^α → ¬ (q : ℤ) ∣ (p : ℤ) + Δ
  let S := N.primesLE.filter (fun p : ℕ => (N:ℝ)^α ≤ p)
  let B := H * Δ.natAbs
  have hb := h a ha Δ hΔ (S.image const_tuple) (N.primesLE.image const_tuple)
    prime_range prime_close
  simp only [filter_image, Fintype.prod_unique, card_image_of_injective _ const_injective] at hb
  have hlog := Real.log_natCast_nonneg N
  have hc : 0 < cost α s := mul_pos (lt_max_of_lt_left (by norm_num)) (price_pos hl)
  refine le_trans (mul_le_mul_of_nonneg_left (split_low N α Q) (by positivity)) ?_
  rw [mul_add]
  refine (add_le_add hb herr).trans ?_
  rw [add_assoc, add_halves]
  refine add_le_add ?_ le_rfl
  have hu₀ := zero_lt_one.trans hu
  calc
    _ ≤ (cost α s + ε/2) * ((B : ℝ) / B.totient) / (2 * H.totient) * u * u :=
      mul_le_mul_of_nonneg_left hpi (by positivity)
    _ = ((cost α s + ε/2) * u * u) * ((B : ℝ) / B.totient) / (2 * H.totient) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcu (by positivity)) (by positivity)

end Lin2.Rosser

end
