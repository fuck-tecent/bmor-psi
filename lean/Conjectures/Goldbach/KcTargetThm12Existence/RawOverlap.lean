import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.StoreAllCounts
import Conjectures.Goldbach.KcTargetThm12Existence.OverlapStrip
import Conjectures.Goldbach.KcTargetThm12Existence.SamePadAffine

open scoped BigOperators
open ChowlaRUON ChowlaRMC Classical

noncomputable section

namespace KcThm26.CM.MomentParams

variable (P : MomentParams)

theorem position_strip (v : P.states) :
    1 ≤ P.s * tau P.r v.val.1 ∧ P.s * tau P.r v.val.1 ≤ 16 :=
  ⟨(Finset.mem_filter.mp (P.state_props v.property).2.2.1).2.2.1,
   (Finset.mem_filter.mp (P.state_props v.property).2.2.1).2.2.2.1⟩

theorem liveLabel_product {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (h : P.liveInBlock m n r v) :
    r.1.1.val.2 = r.2.val * departing r.1.1.val v.val ∧
      v.val.2 = r.2.val * incoming r.1.1.val v.val := by
  rw [h.1]
  exact ⟨(Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm⟩

theorem live_det_eq {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (h : P.liveInBlock m n r v) :
    det r.1.1.val.1 v.val.1 = (r.2.val : ℤ) *
      ((incoming r.1.1.val v.val : ℤ) - (departing r.1.1.val v.val : ℤ)) := by
  calc
    _ = (v.val.2 : ℤ) - (r.1.1.val.2 : ℤ) := h.2.2.1
    _ = _ := by
      have hv : (v.val.2 : ℤ) = (r.2.val : ℤ) * (incoming r.1.1.val v.val : ℤ) := by
        exact_mod_cast (P.liveLabel_product h).2
      have hu : (r.1.1.val.2 : ℤ) = (r.2.val : ℤ) * (departing r.1.1.val v.val : ℤ) := by
        exact_mod_cast (P.liveLabel_product h).1
      linear_combination hv - hu

theorem live_det_height {m : ℕ} {n : P.Memory} {r : P.StoreRow} {v : P.states}
    (h : P.liveInBlock m n r v) :
    |(det r.1.1.val.1 v.val.1 : ℝ)| ≤ 3 * (r.2.val : ℝ) * (P.Y : ℝ) := by
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp h.2.1.1).1
  have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp h.2.1.2.1).1
  rw [P.live_det_eq h, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have ht : |(incoming r.1.1.val v.val : ℝ) - (departing r.1.1.val v.val : ℝ)| ≤ 3 * (P.Y : ℝ) := by
    have hbl : (P.Y : ℝ) ≤ (departing r.1.1.val v.val : ℝ) := by exact_mod_cast hb.1
    have hbh : (departing r.1.1.val v.val : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast hb.2
    have hal : (P.Y : ℝ) ≤ (incoming r.1.1.val v.val : ℝ) := by exact_mod_cast ha.1
    have hah : (incoming r.1.1.val v.val : ℝ) ≤ 4 * (P.Y : ℝ) := by exact_mod_cast ha.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ (r.2.val : ℝ) * (3 * (P.Y : ℝ)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

theorem live_shared_diff {m : ℕ} {n : P.Memory} {r r' : P.StoreRow} {v : P.states}
    (h : P.liveInBlock m n r v) (h' : P.liveInBlock m n r' v) (hd : r'.2.val = r.2.val) :
    det r.1.1.val.1 v.val.1 - det r'.1.1.val.1 v.val.1 = (r.2.val : ℤ) *
      ((departing r'.1.1.val v.val : ℤ) - (departing r.1.1.val v.val : ℤ)) := by
  have hL := (P.liveLabel_product h).1
  have hR := (P.liveLabel_product h').1
  have hdet := h.2.2.1
  have hdet' := h'.2.2.1
  unfold rawDet at hdet hdet'
  rw [hd] at hR
  have hl : (r.1.1.val.2 : ℤ) = (r.2.val : ℤ) * (departing r.1.1.val v.val : ℤ) := by
    exact_mod_cast hL
  have hr : (r'.1.1.val.2 : ℤ) = (r.2.val : ℤ) * (departing r'.1.1.val v.val : ℤ) := by
    exact_mod_cast hR
  linear_combination hdet - hdet' + hr - hl

theorem same_pad_card {m : ℕ} {n : P.Memory} (r : P.StoreRow)
    (T : Finset (P.states × P.StoreRow)) (Y1 : 1 ≤ P.Y) (hH : 4 ≤ P.H) (hs : 0 < P.s)
    (hp : 0 < r.2.val) (b' : ℕ) (hb' : b' ≠ r.1.1.val.2 / r.2.val)
    (hT : ∀ v ∈ T, P.liveInBlock m n r v.1 ∧ P.liveInBlock m n v.2 v.1 ∧
      v.2.2.val = r.2.val ∧ departing v.2.1.1.val v.1.val = b') :
    (T.card : ℝ) ≤ (1 + 8192 * 96) * ((2 * 10 ^ 12 + 1) * (P.Y : ℝ) ^ (4 / 5 : ℝ)) := by
  classical
  obtain hEmpty | ⟨v₀, hv₀⟩ := T.eq_empty_or_nonempty
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  let w := r.1.1.val.1
  let d := r.2.val
  let b := r.1.1.val.2 / d
  let z (v : P.states × P.StoreRow) := v.2.1.1.val.1
  let Z := T.image z
  have hw := (P.state_props r.1.1.property).1
  have hW := P.position_strip r.1.1
  have hY₀ : 0 ≤ (P.Y : ℝ) := by positivity
  have hd₀ : (d : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hG (v) (hv : v ∈ T) : departing r.1.1.val v.1.val = b := by
    dsimp [b, d, departing]
    rw [(hT v hv).1.1]
  have hL (v) (hv : v ∈ T) : (d : ℤ) ∣ det w v.1.val.1 := ⟨_, P.live_det_eq (hT v hv).1⟩
  have hR (v) (hv : v ∈ T) : (d : ℤ) ∣ det (z v) v.1.val.1 := ⟨_, by
    have h := P.live_det_eq (hT v hv).2.1
    rwa [(hT v hv).2.2.1] at h⟩
  have hZdiv (v) (hv : v ∈ T) : (d : ℤ) ∣ det w (z v) :=
    KCSevenOverlap.det_dvd_of_common_frame (P.state_props v.1.property).1 (hL v hv) (hR v hv)
  have hEq (v) (hv : v ∈ T) :
      det w v.1.val.1 - det (z v) v.1.val.1 = (d : ℤ) * ((b' : ℤ) - (b : ℤ)) := by
    simpa only [(hT v hv).2.2.2, hG v hv] using
      P.live_shared_diff (hT v hv).1 (hT v hv).2.1 (hT v hv).2.2.1
  have hz_ne (v) (hv : v ∈ T) : z v ≠ w := by
    intro he
    have h := hEq v hv
    rw [he, sub_self, eq_comm, mul_eq_zero] at h
    exact hb' (by exact_mod_cast sub_eq_zero.mp (h.resolve_left hd₀))
  have hbY : P.Y ≤ b' := by
    have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hT v₀ hv₀).2.1.2.1.1).1).1
    exact (hT v₀ hv₀).2.2.2 ▸ ht
  have hActive : IsActiveProd P.lam P.H P.Jp b' := by
    exact (hT v₀ hv₀).2.2.2 ▸ (Finset.mem_filter.mp (hT v₀ hv₀).2.1.2.1.1).2
  have hSq : Squarefree b' := by
    have hf := factors_spec hActive
    rw [hf.2]
    exact (ADPARAMS_sqfree_prod _ _ (fun i hi => (hf.1 i hi).1) (factors_inj hH hActive)).1
  have hCop : b'.Coprime d := by
    have h0 := (P.allowed_arithmetic hH v₀.1.property v₀.2.1.1.property
      (P.allowed_symm (hT v₀ hv₀).2.1.2.1)).2.2.1
    have he : incoming v₀.1.val v₀.2.1.1.val = b' := by
      simpa only [incoming, departing, divisor, Nat.gcd_comm] using (hT v₀ hv₀).2.2.2
    rw [he] at h0
    refine h0.coprime_dvd_right ?_
    change r.2.val ∣ v₀.1.val.2
    rw [← (hT v₀ hv₀).2.2.1, (hT v₀ hv₀).2.1.1]
    exact Nat.gcd_dvd_right _ _
  have hLines (l : ℕ) (hl : l ∈ b'.primeFactors) (v : P.states × P.StoreRow) (hv : v ∈ T) :
      P.atPrime n l = some (line l (z v)) := by
    have hb := (hT v hv).2.2.2
    have hld : l ∣ departing v.2.1.1.val v.1.val := hb.symm ▸ Nat.dvd_of_mem_primeFactors hl
    have hlu : l ∣ v.2.1.1.val.2 := hld.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hmem : l ∈ P.primes := Finset.mem_biUnion.mpr ⟨v.2.1.1.val, v.2.1.1.property,
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl, hlu, (P.state_props v.2.1.1.property).2.1⟩⟩
    have h := P.storeAllLive_departing_line hH (hT v hv).2.1.2 ⟨l, hmem⟩ hld
    simpa [atPrime, hmem, z] using h
  have hZBound : (Z.card : ℝ) ≤ 1 + 8192 * 96 := by
    have hFrame := KCSevenOverlap.matched_positions_card Z hs w hw hW.1 hW.2 d b' hp hSq hCop
      (96 * (P.Y : ℝ)) (by positivity)
    refine (hFrame ?_ ?_).trans ?_
    · intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      have ht := P.position_strip v.2.1.1
      have hDet := KCSevenOverlap.overlap_det_bound (w := w) (z := z v) (v := v.1.val.1)
        (r := P.r) (s₀ := P.s) (Y := (P.Y : ℝ)) (e := 1) (e' := 1) hY₀
        zero_le_one zero_le_one (by exact_mod_cast hp) hW.1 hW.2 (P.position_strip v.1).1 ht.1 ht.2
        (by simpa only [w, d, Int.cast_natCast, mul_one] using P.live_det_height (hT v hv).1)
        (by simpa only [z, d, Int.cast_natCast, (hT v hv).2.2.1, mul_one] using P.live_det_height (hT v hv).2.1)
        (KCSevenOverlap.frameHeight_det (hZdiv v hv))
      exact ⟨(P.state_props v.2.1.1.property).1, ht.1, ht.2, hZdiv v hv, by linarith only [hDet]⟩
    · intro l hl q hq q' hq'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hq'
      exact Option.some.inj ((hLines l hl v hv).symm.trans (hLines l hl v' hv'))
    · have hbY' : (P.Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hbY
      have hbpos : 0 < (b' : ℝ) := by exact_mod_cast (one_pos.trans_le (Y1.trans hbY))
      have hq : (8192 : ℝ) * (96 * (P.Y : ℝ)) / (b' : ℝ) ≤ 8192 * 96 :=
        (div_le_iff₀ hbpos).mpr (by nlinarith only [hbY'])
      linarith only [hq]
  have hBmem : b ∈ P.divisors r.1.1.val.2 := hG v₀ hv₀ ▸
    (P.admissible_divisor r.1.1.property (hT v₀ hv₀).1.2.1).1
  have hBdiv : r.1.1.val.2 / b = d := by
    rw [← hG v₀ hv₀]
    change r.1.1.val.2 / (r.1.1.val.2 / divisor r.1.1.val v₀.1.val) = r.2.val
    exact (Nat.div_div_self (Nat.gcd_dvd_left r.1.1.val.2 v₀.1.val.2)
      (P.state_props r.1.1.property).2.1).trans (hT v₀ hv₀).1.1.symm
  have hGood (l : ℕ) (hl : l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ (1 / 5 : ℝ)⌋₊) :
      (P.Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel P.r w)) := by
    have h := (P.state_props r.1.1.property).2.2.2.2.1 b hBmem l hl
    rw [hBdiv] at h
    simpa only [w, mul_assoc] using h
  have hF (q : Point) (hq : q ∈ Z) :
      ((T.filter (fun v => z v = q)).card : ℝ) ≤
        (2 * 10 ^ 12 + 1) * (P.Y : ℝ) ^ (4 / 5 : ℝ) := by
    let S := T.filter (fun v => z v = q)
    let f : (P.states × P.StoreRow) → Point := fun v => v.1.val.1
    have hMap : Set.InjOn f (S : Set (P.states × P.StoreRow)) := by
      intro v hv u hu he
      obtain ⟨hvT, hvz⟩ := Finset.mem_filter.mp hv
      obtain ⟨huT, huz⟩ := Finset.mem_filter.mp hu
      have hpos : v.1.val.1 = u.1.val.1 := he
      have hdv := (hT v hvT).1.2.2.1
      have hdu := (hT u huT).1.2.2.1
      change det r.1.1.val.1 v.1.val.1 = (v.1.val.2 : ℤ) - r.1.1.val.2 at hdv
      change det r.1.1.val.1 u.1.val.1 = (u.1.val.2 : ℤ) - r.1.1.val.2 at hdu
      rw [hpos] at hdv
      have hci : (v.1.val.2 : ℤ) = (u.1.val.2 : ℤ) := by linear_combination hdu - hdv
      have hc : v.1.val.2 = u.1.val.2 := by exact_mod_cast hci
      have hcol : v.1 = u.1 := Subtype.ext (Prod.ext hpos hc)
      have hl' := (hT v hvT).2.1
      have hr' := (hT u huT).2.1
      rw [← hcol] at hr'
      have hz' : v.2.1.1.val.1 = u.2.1.1.val.1 := hvz.trans huz.symm
      have hl := (P.liveLabel_product hl').1
      have hr := (P.liveLabel_product (hT u huT).2.1).1
      rw [(hT v hvT).2.2.1, (hT v hvT).2.2.2] at hl
      rw [(hT u huT).2.2.1, (hT u huT).2.2.2] at hr
      exact Prod.ext hcol (P.liveRow_inj_vertex hl' hr' (Prod.ext hz' (hl.trans hr.symm)))
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hq
    have hq_ne : q ≠ w := he ▸ hz_ne a ha
    have hq_div : (d : ℤ) ∣ det w q := he ▸ hZdiv a ha
    rw [← Finset.card_image_of_injOn hMap]
    refine KCSevenMinor.same_pad_fixed_second_card P.Y Y1 hp hs hw hq_ne hW hq_div hGood (S.image f)
      (C := (b' : ℤ) - (b : ℤ)) ?_
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hyT, hyz⟩ := Finset.mem_filter.mp hy
    have hdv := P.live_det_eq (hT y hyT).1
    have hHeight : |((det w (f y) / (d : ℤ) : ℤ) : ℝ)| ≤ 17280 * (P.Y : ℝ) := by
      have hdv' : det w (f y) / (d : ℤ) =
          (incoming r.1.1.val y.1.val : ℤ) - (departing r.1.1.val y.1.val : ℤ) := by
        rw [show det w (f y) = _ from hdv, Int.mul_ediv_cancel_left _ hd₀]
      have hbound := P.live_det_height (hT y hyT).1
      rw [hdv, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity)] at hbound
      rw [hdv']
      apply (le_of_mul_le_mul_left (a := (d : ℝ)) ?_ (by exact_mod_cast hp))
      nlinarith only [hbound, show 0 ≤ (d : ℝ) * (P.Y : ℝ) by positivity]
    exact ⟨hL y hyT, hHeight, (P.position_strip y.1).1, (P.position_strip y.1).2,
      hyz ▸ hEq y hyT⟩
  have ht : (T.card : ℝ) = ∑ q ∈ Z, ((T.filter (fun v => z v = q)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image z T
  rw [ht]
  calc
    _ ≤ ∑ _q ∈ Z, ((2 * 10 ^ 12 + 1) * (P.Y : ℝ) ^ (4 / 5 : ℝ)) := Finset.sum_le_sum hF
    _ = (Z.card : ℝ) * ((2 * 10 ^ 12 + 1) * (P.Y : ℝ) ^ (4 / 5 : ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hZBound (by positivity)

end KcThm26.CM.MomentParams
