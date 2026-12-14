import Mathlib

namespace Sieved

open Finset

lemma card_Icc_filter_modEq (l q c : ℕ) (hl : 0 < l) (hc : c < l) :
    ((Finset.Icc 1 (q * l)).filter (fun x => x ≡ c [MOD l])).card = q := by
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    have himg : ((Finset.Icc 1 (q * l)).filter (fun x => x ≡ 0 [MOD l]))
        = (Finset.range q).image (fun j => (j + 1) * l) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hmod⟩
        rw [Nat.modEq_zero_iff_dvd] at hmod
        obtain ⟨k, hk⟩ := hmod
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · rw [hk0, mul_zero] at hk
            omega
          · exact hk0
        have hkq : k ≤ q := by
          have h2 : l * k ≤ l * q := by
            rw [← hk]; simpa [mul_comm] using hx2
          exact Nat.le_of_mul_le_mul_left h2 hl
        refine ⟨k - 1, by omega, ?_⟩
        rw [Nat.sub_add_cancel hk1]
        exact (mul_comm k l).trans hk.symm
      · rintro ⟨j, hj, rfl⟩
        have h1 : 1 ≤ (j + 1) * l := by
          have : 0 < (j + 1) * l := Nat.mul_pos (by omega) hl
          omega
        have h2 : (j + 1) * l ≤ q * l := Nat.mul_le_mul_right l (by omega)
        refine ⟨⟨h1, h2⟩, ?_⟩
        rw [Nat.modEq_zero_iff_dvd]
        exact ⟨j + 1, mul_comm (j + 1) l⟩
    rw [himg, Finset.card_image_of_injective _ (fun j1 j2 h => by
      have h2 : j1 + 1 = j2 + 1 := Nat.mul_right_cancel hl h
      omega)]
    simp
  · have himg : ((Finset.Icc 1 (q * l)).filter (fun x => x ≡ c [MOD l]))
        = (Finset.range q).image (fun j => c + j * l) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hmod⟩
        have hxmod : x % l = c := by rw [hmod, Nat.mod_eq_of_lt hc]
        have hdiv := Nat.div_add_mod x l
        rw [hxmod] at hdiv
        have hxeq : x = c + x / l * l := by
          calc x = l * (x / l) + c := hdiv.symm
            _ = c + x / l * l := by rw [mul_comm l (x / l), add_comm]
        have hxq : x / l < q := by
          by_contra h
          have hle : q ≤ x / l := Nat.le_of_not_lt h
          have h1 : q * l ≤ x / l * l := Nat.mul_le_mul_right l hle
          have h2 : c + x / l * l ≤ q * l := by rw [← hxeq]; exact hx2
          have h3 : q * l < c + x / l * l := by
            have : 1 + q * l ≤ c + x / l * l := Nat.add_le_add hcpos h1
            omega
          omega
        exact ⟨x / l, hxq, hxeq.symm⟩
      · rintro ⟨j, hj, rfl⟩
        have h1 : 1 ≤ c + j * l := by omega
        have h2 : c + j * l ≤ q * l := by
          have h2a : c + j * l < (j + 1) * l := by
            have hh : c + j * l < l + j * l := Nat.add_lt_add_right hc (j * l)
            simpa [Nat.succ_mul, add_comm] using hh
          have h2b : (j + 1) * l ≤ q * l := Nat.mul_le_mul_right l (by omega)
          omega
        refine ⟨⟨h1, h2⟩, ?_⟩
        rw [Nat.ModEq]
        exact Nat.add_mul_mod_self_right c j l
    rw [himg, Finset.card_image_of_injective _ (fun j1 j2 h => by
      have h2 : j1 * l = j2 * l := Nat.add_left_cancel h
      exact Nat.mul_right_cancel hl h2)]
    simp

lemma card_Icc_filter_two_modEq (W M a b : ℕ) (hW : 0 < W) (hM : 0 < M) :
    ((Finset.Icc 1 (W * M)).filter (fun x => x ≡ a [MOD W] ∧ x ≡ b [MOD M])).card =
      if a ≡ b [MOD W.gcd M] then W.gcd M else 0 := by
  by_cases h : a ≡ b [MOD W.gcd M]
  · rw [ite_eq_left h]
    let c := (Nat.chineseRemainder' h).val
    have hc1 : c ≡ a [MOD W] := (Nat.chineseRemainder' h).property.1
    have hc2 : c ≡ b [MOD M] := (Nat.chineseRemainder' h).property.2
    have hc_lt : c < W.lcm M := Nat.chineseRemainder'_lt_lcm h hW.ne' hM.ne'
    have hset : ((Finset.Icc 1 (W * M)).filter (fun x => x ≡ a [MOD W] ∧ x ≡ b [MOD M]))
        = ((Finset.Icc 1 (W * M)).filter (fun x => x ≡ c [MOD W.lcm M])) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxW, hxM⟩
        exact ⟨hx, Nat.mod_lcm (hxW.trans hc1.symm) (hxM.trans hc2.symm)⟩
      · rintro ⟨hx, hxl⟩
        exact ⟨hx, (hxl.of_dvd (Nat.dvd_lcm_left W M)).trans hc1,
          (hxl.of_dvd (Nat.dvd_lcm_right W M)).trans hc2⟩
    rw [hset, show W * M = W.gcd M * W.lcm M from (Nat.gcd_mul_lcm W M).symm]
    exact card_Icc_filter_modEq (W.lcm M) (W.gcd M) c (Nat.lcm_pos hW hM) hc_lt
  · rw [ite_eq_right h]
    have hempty : ((Finset.Icc 1 (W * M)).filter (fun x => x ≡ a [MOD W] ∧ x ≡ b [MOD M])) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact h ((hx.1.of_dvd (Nat.gcd_dvd_left W M)).symm.trans
        (hx.2.of_dvd (Nat.gcd_dvd_right W M)))
    rw [hempty]
    simp

lemma card_unitsMap_fiber {W d : ℕ} [NeZero W] [NeZero d] (h : d ∣ W) (t : (ZMod d)ˣ) :
    ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = t)).card =
      W.totient / d.totient := by
  classical
  have hsurj : Function.Surjective (ZMod.unitsMap h) := ZMod.unitsMap_surjective h
  have hfiber : ∀ u : (ZMod d)ˣ,
      ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = u)).card
        = ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = t)).card := by
    intro u
    exact MonoidHom.card_fiber_eq_of_mem_range (ZMod.unitsMap h) (hsurj u) (hsurj t)
  have hsum : Fintype.card (ZMod W)ˣ =
      ∑ u : (ZMod d)ˣ,
        ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = u)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := ZMod.unitsMap h) (s := (Finset.univ : Finset (ZMod W)ˣ))
      (t := (Finset.univ : Finset (ZMod d)ˣ)) (fun a _ => Finset.mem_univ _)
    simpa using h1
  have hsum2 : (∑ u : (ZMod d)ˣ,
        ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = u)).card)
      = d.totient * ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = t)).card := by
    rw [Finset.sum_congr rfl (fun u _ => hfiber u)]
    simp [Finset.sum_const, ZMod.card_units_eq_totient]
  rw [hsum2, ZMod.card_units_eq_totient W] at hsum
  have hdtot : 0 < d.totient := Nat.totient_pos.mpr (NeZero.pos d)
  exact (Nat.div_eq_of_eq_mul_left hdtot (by rw [hsum, mul_comm])).symm

lemma card_unitsMap_compat {W d : ℕ} [NeZero W] [NeZero d] (h : d ∣ W) (z : ZMod d) :
    ((Finset.univ : Finset (ZMod W)ˣ).filter
      (fun v => (ZMod.unitsMap h v : ZMod d) = z)).card =
      if IsUnit z then W.totient / d.totient else 0 := by
  classical
  by_cases hz : IsUnit z
  · rw [ite_eq_left hz]
    have hzt : ((hz.unit : (ZMod d)ˣ) : ZMod d) = z := IsUnit.unit_spec hz
    have hset : ((Finset.univ : Finset (ZMod W)ˣ).filter
          (fun v => (ZMod.unitsMap h v : ZMod d) = z))
        = ((Finset.univ : Finset (ZMod W)ˣ).filter (fun v => ZMod.unitsMap h v = hz.unit)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hh => Units.ext (hh.trans hzt.symm), fun hh => by rw [hh]; exact hzt⟩
    rw [hset]
    exact card_unitsMap_fiber h hz.unit
  · rw [ite_eq_right hz]
    have hempty : ((Finset.univ : Finset (ZMod W)ˣ).filter
        (fun v => (ZMod.unitsMap h v : ZMod d) = z)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hv
      exact hz (hv ▸ (ZMod.unitsMap h v).isUnit)
    rw [hempty]
    simp

lemma lift_card (M W : ℕ) [NeZero M] (hW : 0 < W) (r : ZMod M) :
    ((Finset.Icc 1 (M * W)).filter
      (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card =
    if r.val.Coprime (M.gcd W) then
      (M.gcd W) * W.totient / (M.gcd W).totient
    else 0 := by
  classical
  have hM : 0 < M := NeZero.pos M
  haveI : NeZero W := ⟨hW.ne'⟩
  rw [Nat.mul_comm M W]
  set d := M.gcd W with hd
  have hdvdM : d ∣ M := by rw [hd]; exact Nat.gcd_dvd_left M W
  have hdvdW : d ∣ W := by rw [hd]; exact Nat.gcd_dvd_right M W
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvdW hW
  haveI : NeZero d := ⟨hdpos.ne'⟩
  set g : (ZMod W)ˣ → ℕ := fun v => (v : ZMod W).val with hg_def
  have hgc : ∀ v : (ZMod W)ˣ, ((g v : ZMod W) = (v : ZMod W)) := by
    intro v
    exact ZMod.natCast_zmod_val (v : ZMod W)
  let f : ℕ → (ZMod W)ˣ := fun b => if h : b.Coprime W then ZMod.unitOfCoprime b h else 1
  have hf_apply : ∀ (b : ℕ) (h : b.Coprime W), f b = ZMod.unitOfCoprime b h := by
    intro b h; simp only [f, dite_eq_left h]
  -- Step 1: decompose the count over the unit group
  have hstep1 : ((Finset.Icc 1 (W * M)).filter (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card
      = ∑ v : (ZMod W)ˣ, ((Finset.Icc 1 (W * M)).filter
          (fun b : ℕ => b ≡ g v [MOD W] ∧ b ≡ r.val [MOD M])).card := by
    have hmap : Set.MapsTo f ↑((Finset.Icc 1 (W * M)).filter
        (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)) ↑(Finset.univ : Finset (ZMod W)ˣ) :=
      fun b _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise (f := f)
      (s := (Finset.Icc 1 (W * M)).filter (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r))
      (t := Finset.univ) hmap]
    refine Finset.sum_congr rfl ?_
    intro v _
    have hfib : (((Finset.Icc 1 (W * M)).filter
          (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).filter (fun b => f b = v))
        = (Finset.Icc 1 (W * M)).filter (fun b : ℕ => b ≡ g v [MOD W] ∧ b ≡ r.val [MOD M]) := by
      ext b
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hb, hcop, hbM⟩, hfv⟩
        have hcoe : (b : ZMod W) = (v : ZMod W) := by
          have h1 := congrArg (fun u : (ZMod W)ˣ => (u : ZMod W)) hfv
          rw [hf_apply b hcop, ZMod.coe_unitOfCoprime] at h1
          exact h1
        refine ⟨hb, ?_, ?_⟩
        · have h2 : (b : ZMod W) = (g v : ZMod W) := by rw [hcoe, hgc v]
          exact (ZMod.natCast_eq_natCast_iff b (g v) W).mp h2
        · have h2 : (b : ZMod M) = (r.val : ZMod M) := by rw [hbM, ZMod.natCast_zmod_val]
          exact (ZMod.natCast_eq_natCast_iff b r.val M).mp h2
      · rintro ⟨hb, hbW, hbM⟩
        have hbZ : (b : ZMod W) = (v : ZMod W) := by
          rw [← hgc v]
          exact (ZMod.natCast_eq_natCast_iff b (g v) W).mpr hbW
        have hunit : IsUnit (b : ZMod W) := hbZ ▸ (v : (ZMod W)ˣ).isUnit
        have hcop : b.Coprime W := (ZMod.isUnit_iff_coprime b W).mp hunit
        have hbM' : (b : ZMod M) = r := by
          have h2 : (b : ZMod M) = (r.val : ZMod M) :=
            (ZMod.natCast_eq_natCast_iff b r.val M).mpr hbM
          rwa [ZMod.natCast_zmod_val] at h2
        exact ⟨⟨hb, hcop, hbM'⟩, by rw [hf_apply b hcop]; exact Units.ext hbZ⟩
    rw [hfib]
  -- Step 2: each fiber has d or 0 elements
  have hstep2 : (∑ v : (ZMod W)ˣ, ((Finset.Icc 1 (W * M)).filter
        (fun b : ℕ => b ≡ g v [MOD W] ∧ b ≡ r.val [MOD M])).card)
      = ∑ v : (ZMod W)ˣ, (if g v ≡ r.val [MOD d] then d else 0) := by
    refine Finset.sum_congr rfl ?_
    intro v _
    rw [card_Icc_filter_two_modEq W M (g v) r.val hW hM]
    have hgcd : W.gcd M = d := by rw [hd, Nat.gcd_comm]
    rw [hgcd]
  -- Step 3: count the compatible units
  have hcond : ∀ v : (ZMod W)ˣ, ((g v ≡ r.val [MOD d]) ↔
      (ZMod.unitsMap hdvdW v : ZMod d) = ZMod.castHom hdvdM (ZMod d) r) := by
    intro v
    have hu : (ZMod.unitsMap hdvdW v : ZMod d) = (g v : ZMod d) := by
      rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
    have hr : (ZMod.castHom hdvdM (ZMod d) r) = (r.val : ZMod d) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hu, hr]
    exact (ZMod.natCast_eq_natCast_iff (g v) r.val d).symm
  have hstep3 : (∑ v : (ZMod W)ˣ, (if g v ≡ r.val [MOD d] then d else 0))
      = d * (if IsUnit (ZMod.castHom hdvdM (ZMod d) r) then W.totient / d.totient else 0) := by
    simp only [hcond]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const_nat (fun v _ => rfl)]
    rw [card_unitsMap_compat hdvdW, mul_comm]
  have hmain : ((Finset.Icc 1 (W * M)).filter
      (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card
      = d * (if IsUnit (ZMod.castHom hdvdM (ZMod d) r) then W.totient / d.totient else 0) := by
    rw [hstep1, hstep2, hstep3]
  have hunit : IsUnit (ZMod.castHom hdvdM (ZMod d) r) ↔ r.val.Coprime d := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    exact ZMod.isUnit_iff_coprime r.val d
  by_cases hcomp : r.val.Coprime d
  · rw [hmain, ite_eq_left (hunit.mpr hcomp), ite_eq_left hcomp]
    rw [Nat.mul_div_assoc d (Nat.totient_dvd_of_dvd hdvdW)]
  · rw [hmain, ite_eq_right (fun hA => hcomp (hunit.mp hA)), ite_eq_right hcomp]
    simp

/-- The membership form matching the frozen task statement: the count is the formula
exactly on the set of residues whose value is coprime to `M.gcd W`, and zero otherwise. -/
lemma lift_card_mem (M W : ℕ) [NeZero M] (hW : 0 < W) (r : ZMod M) :
    ((Finset.Icc 1 (M * W)).filter
      (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card =
    if r ∈ (Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))) then
      (M.gcd W) * W.totient / (M.gcd W).totient
    else 0 := by
  rw [lift_card M W hW r]
  by_cases h : r.val.Coprime (M.gcd W)
  · rw [ite_eq_left h, ite_eq_left (by simpa using h)]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h)]

end Sieved

open Filter
open scoped BigOperators

namespace SievedPartB

noncomputable def hw (b L : ℕ) (i : ℕ) : ℝ := 1 / ((b + i * L : ℕ) : ℝ)

lemma hw_pos {b L : ℕ} (hb : 0 < b) (i : ℕ) : 0 < hw b L i := by
  have h : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) := by
    have h0 : 0 < b + i * L := lt_of_lt_of_le hb (Nat.le_add_right b (i * L))
    exact_mod_cast h0
  exact one_div_pos.mpr h

lemma hw_nonneg {b L : ℕ} (hb : 0 < b) (i : ℕ) : 0 ≤ hw b L i := le_of_lt (hw_pos hb i)

lemma hw_le_inv_b {b L : ℕ} (hb : 0 < b) (i : ℕ) : hw b L i ≤ 1 / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hle : (b : ℝ) ≤ ((b + i * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right b (i * L)
  exact one_div_le_one_div_of_le hbR hle

lemma hw_anti {b L : ℕ} (hb : 0 < b) (i : ℕ) : hw b L (i + 1) ≤ hw b L i := by
  have hpos : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) := by
    have h0 : 0 < b + i * L := lt_of_lt_of_le hb (Nat.le_add_right b (i * L))
    exact_mod_cast h0
  have hle : ((b + i * L : ℕ) : ℝ) ≤ ((b + (i + 1) * L : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  exact one_div_le_one_div_of_le hpos hle

lemma harmonic_cast_eq (K : ℕ) :
    ((harmonic K : ℚ) : ℝ) = ∑ i ∈ Finset.range K, 1 / (i + 1 : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_div]
  norm_num

lemma harmonic_tendsto_atTop : Tendsto (fun K : ℕ => ((harmonic K : ℚ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hshift : Tendsto (fun K : ℕ => (K : ℝ) + 1) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro C
    filter_upwards [Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop C] with K hK
    linarith
  have hlog : Tendsto (fun K : ℕ => Real.log ((K : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  filter_upwards [Filter.tendsto_atTop.1 hlog B] with K hK
  refine le_trans hK ?_
  have h := log_add_one_le_harmonic K
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma inv_mul_le_hw {b L : ℕ} (hb : 0 < b) (i : ℕ) :
    (1 / ((b + L : ℕ) : ℝ)) * (1 / (i + 1 : ℝ)) ≤ hw b L i := by
  rw [hw]
  have hden_pos : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) := by
    have h0 : 0 < b + i * L := lt_of_lt_of_le hb (Nat.le_add_right b (i * L))
    exact_mod_cast h0
  have hden_le : ((b + i * L : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ((b + L : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) i]
  have hstep : 1 / (((i + 1 : ℕ) : ℝ) * ((b + L : ℕ) : ℝ)) ≤ 1 / ((b + i * L : ℕ) : ℝ) :=
    one_div_le_one_div_of_le hden_pos hden_le
  have heq : (1 / ((b + L : ℕ) : ℝ)) * (1 / (i + 1 : ℝ))
      = 1 / (((i + 1 : ℕ) : ℝ) * ((b + L : ℕ) : ℝ)) := by
    field_simp
    push_cast
    ring
  rw [heq]
  exact hstep

lemma harmonic_mul_le_hw_sum {b L : ℕ} (hb : 0 < b) (K : ℕ) :
    (1 / ((b + L : ℕ) : ℝ)) * ((harmonic K : ℚ) : ℝ) ≤ ∑ i ∈ Finset.range K, hw b L i := by
  rw [harmonic_cast_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact inv_mul_le_hw hb i

lemma hw_sum_tendsto_atTop {b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun K : ℕ => ∑ i ∈ Finset.range K, hw b L i) atTop atTop := by
  have hc : (0 : ℝ) < 1 / ((b + L : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) < ((b + L : ℕ) : ℝ) := by
      have h : 0 < b + L := lt_of_lt_of_le hb (Nat.le_add_right b L)
      exact_mod_cast h
    positivity
  have hmain : Tendsto (fun K : ℕ => (1 / ((b + L : ℕ) : ℝ)) * ((harmonic K : ℚ) : ℝ))
      atTop atTop := harmonic_tendsto_atTop.const_mul_atTop hc
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.tendsto_atTop.1 hmain B] with K hK
  exact le_trans hK (harmonic_mul_le_hw_sum hb K)

lemma sum_range_weighted_telescope (a : ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ Finset.range M, (i + 1 : ℝ) * (a i - a (i + 1))
      = (∑ i ∈ Finset.range M, a i) - (M : ℝ) * a M := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring

lemma hw_weighted_telescope_le {b L : ℕ} (hb : 0 < b) (K : ℕ) :
    ∑ i ∈ Finset.range (K - 1), (i + 1 : ℝ) * (hw b L i - hw b L (i + 1))
      ≤ ∑ i ∈ Finset.range K, hw b L i := by
  have htel := sum_range_weighted_telescope (hw b L) (K - 1)
  have hnonneg : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * hw b L (K - 1) := by
    apply mul_nonneg (by positivity)
    exact hw_nonneg (L := L) hb (K - 1)
  have hmono : (∑ i ∈ Finset.range (K - 1), hw b L i) ≤ ∑ i ∈ Finset.range K, hw b L i := by
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp
    · have hsub : K - 1 + 1 = K := Nat.sub_add_cancel hK
      have hsum := Finset.sum_range_succ (fun i => hw b L i) (K - 1)
      rw [hsub] at hsum
      have h := hw_nonneg (L := L) hb (K - 1)
      linarith
  linarith [htel]

lemma sum_inv_sq_aux (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), 1 / (((i : ℝ) + 1) ^ 2)
      ≤ 2 - 1 / ((M : ℝ) + 1) := by
  induction M with
  | zero => norm_num
  | succ M ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      have hstep : 1 / ((M : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + 1) := by
        have heq : 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + 1)
            = 1 / (((M : ℝ) + 1) * ((M : ℝ) + 1 + 1)) := by
          field_simp
          ring
        rw [heq]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith : ((M : ℝ) + 1) * ((M : ℝ) + 1 + 1) ≤ ((M : ℝ) + 1 + 1) ^ 2)
      linarith

lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ i ∈ Finset.range M, 1 / (((i : ℝ) + 1) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have h := sum_inv_sq_aux M'
    have hpos : (0 : ℝ) < 1 / ((M' : ℝ) + 1) := by positivity
    linarith

-- pointwise bound for the difference of two weights
lemma hw_diff_le {b b' L : ℕ} (hb : 0 < b) (hb' : 0 < b') (hL : 0 < L)
    (hbL : b ≤ L) (hb'L : b' ≤ L) (i : ℕ) (hi : 0 < i) :
    |hw b L i - hw b' L i| ≤ 1 / ((i : ℝ) ^ 2 * (L : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hden : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) := by
      have h0 : 0 < b + i * L := lt_of_lt_of_le hb (Nat.le_add_right b (i * L))
      exact_mod_cast h0
    have h2 : (0 : ℝ) < ((b' + i * L : ℕ) : ℝ) := by
      have h0 : 0 < b' + i * L := lt_of_lt_of_le hb' (Nat.le_add_right b' (i * L))
      exact_mod_cast h0
    exact mul_pos h1 h2
  have hkey : hw b L i - hw b' L i
      = ((b' : ℝ) - (b : ℝ)) / (((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ)) := by
    rw [hw, hw]
    push_cast
    field_simp
    ring
  have hnum : |(b' : ℝ) - (b : ℝ)| ≤ (L : ℝ) := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      have h2 : (b' : ℝ) ≤ (L : ℝ) := by exact_mod_cast hb'L
      linarith
    · have h1 : (b : ℝ) ≤ (L : ℝ) := by exact_mod_cast hbL
      have h2 : (0 : ℝ) ≤ (b' : ℝ) := by positivity
      linarith
  have hb_ge : ((i : ℝ) * (L : ℝ)) ≤ ((b + i * L : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have hb'_ge : ((i : ℝ) * (L : ℝ)) ≤ ((b' + i * L : ℕ) : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) b']
  have hprod : ((i : ℝ) * (L : ℝ)) * ((i : ℝ) * (L : ℝ))
      ≤ ((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (i : ℝ) * (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((b + i * L : ℕ) : ℝ) := by
      have h0 : 0 < b + i * L := lt_of_lt_of_le hb (Nat.le_add_right b (i * L))
      exact_mod_cast h0
    exact mul_le_mul hb_ge hb'_ge h1 (le_of_lt h2)
  have hdenlb : (i : ℝ) ^ 2 * (L : ℝ) ^ 2
      ≤ ((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ) := by
    have hEq : (i : ℝ) ^ 2 * (L : ℝ) ^ 2 = ((i : ℝ) * (L : ℝ)) * ((i : ℝ) * (L : ℝ)) := by ring
    exact hEq.trans_le hprod
  calc |hw b L i - hw b' L i|
      = |(b' : ℝ) - (b : ℝ)| / (((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ)) := by
        rw [hkey, abs_div, abs_of_pos hden]
    _ ≤ (L : ℝ) / (((b + i * L : ℕ) : ℝ) * ((b' + i * L : ℕ) : ℝ)) := by
        apply div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ ≤ (L : ℝ) / ((i : ℝ) ^ 2 * (L : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hdenlb
    _ = 1 / ((i : ℝ) ^ 2 * (L : ℝ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring

lemma hw_sum_diff_bounded {b b' L : ℕ} (hb : 0 < b) (hb' : 0 < b') (hL : 0 < L)
    (hbL : b ≤ L) (hb'L : b' ≤ L) :
    ∃ C : ℝ, ∀ K : ℕ,
      |(∑ i ∈ Finset.range K, hw b L i) - (∑ i ∈ Finset.range K, hw b' L i)| ≤ C := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine ⟨1 + 2 / (L : ℝ), fun K => ?_⟩
  have hf0 : |hw b L 0 - hw b' L 0| ≤ 1 := by
    have h0 : hw b L 0 = 1 / (b : ℝ) := by simp [hw]
    have h0' : hw b' L 0 = 1 / (b' : ℝ) := by simp [hw]
    rw [h0, h0']
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hb'pos : (0 : ℝ) < (b' : ℝ) := by exact_mod_cast hb'
    have hle1 : 1 / (b : ℝ) ≤ 1 := by
      rw [div_le_one hbpos]
      exact_mod_cast hb
    have hle2 : 1 / (b' : ℝ) ≤ 1 := by
      rw [div_le_one hb'pos]
      exact_mod_cast hb'
    have hge1 : (0 : ℝ) ≤ 1 / (b : ℝ) := le_of_lt (one_div_pos.mpr hbpos)
    have hge2 : (0 : ℝ) ≤ 1 / (b' : ℝ) := le_of_lt (one_div_pos.mpr hb'pos)
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hdiffsum : (∑ i ∈ Finset.range K, hw b L i) - (∑ i ∈ Finset.range K, hw b' L i)
      = ∑ i ∈ Finset.range K, (hw b L i - hw b' L i) := by
    rw [Finset.sum_sub_distrib]
  rw [hdiffsum]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
    positivity
  · have hsplit : (∑ i ∈ Finset.range K, (hw b L i - hw b' L i))
        = (hw b L 0 - hw b' L 0) + ∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1)) := by
      have h := Finset.sum_range_succ' (fun i => (hw b L i - hw b' L i)) (K - 1)
      rw [Nat.sub_add_cancel hK] at h
      rw [h]
      ring
    rw [hsplit]
    have htail : |∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1))| ≤ 2 / (L : ℝ) := by
      have h1 : |∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1))|
          ≤ ∑ i ∈ Finset.range (K - 1), |hw b L (i + 1) - hw b' L (i + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ i ∈ Finset.range (K - 1), |hw b L (i + 1) - hw b' L (i + 1)|)
          ≤ ∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2 * (L : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have h := hw_diff_le hb hb' hL hbL hb'L (i + 1) (Nat.succ_pos i)
        simpa using h
      have h3 : (∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2 * (L : ℝ)))
          = (1 / (L : ℝ)) * ∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp
      have h4 : (∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2)) ≤ 2 :=
        sum_inv_sq_le_two (K - 1)
      have h5 : (1 / (L : ℝ)) * (∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2))
          ≤ (1 / (L : ℝ)) * 2 := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
      calc |∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1))|
          ≤ ∑ i ∈ Finset.range (K - 1), |hw b L (i + 1) - hw b' L (i + 1)| := h1
        _ ≤ ∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2 * (L : ℝ)) := h2
        _ = (1 / (L : ℝ)) * ∑ i ∈ Finset.range (K - 1), 1 / (((i : ℝ) + 1) ^ 2) := h3
        _ ≤ (1 / (L : ℝ)) * 2 := h5
        _ = 2 / (L : ℝ) := by ring
    calc |(hw b L 0 - hw b' L 0) + ∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1))|
        ≤ |hw b L 0 - hw b' L 0| + |∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b' L (i + 1))| := abs_add_le _ _
      _ ≤ 1 + 2 / (L : ℝ) := by linarith


lemma hw_antitone {b L : ℕ} (hb : 0 < b) : Antitone (hw b L) := by
  intro i j hij
  induction j with
  | zero =>
      have h0 : i = 0 := Nat.le_zero.mp hij
      subst h0
      exact le_rfl
  | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact le_rfl
      · exact le_trans (hw_anti hb j) (ih (Nat.le_of_lt_succ h))

lemma mul_hw_pred_le_sum {b L : ℕ} (hb : 0 < b) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * hw b L (K - 1) ≤ ∑ i ∈ Finset.range K, hw b L i := by
  have hanti := hw_antitone (L := L) hb
  have hK' : K - 1 + 1 = K := Nat.sub_add_cancel hK
  have hT : (∑ i ∈ Finset.range K, hw b L i)
      = (∑ i ∈ Finset.range (K - 1), hw b L i) + hw b L (K - 1) := by
    have h := Finset.sum_range_succ (fun i => hw b L i) (K - 1)
    rw [hK'] at h
    exact h
  have hconst : ((K - 1 : ℕ) : ℝ) * hw b L (K - 1)
      ≤ ∑ i ∈ Finset.range (K - 1), hw b L i := by
    have h1 : (∑ i ∈ Finset.range (K - 1), hw b L (K - 1))
        = ((K - 1 : ℕ) : ℝ) * hw b L (K - 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← h1]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact hanti (le_of_lt hi)
  have hcast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
    have hsub := Nat.cast_sub hK (R := ℝ)
    push_cast at hsub
    linarith
  rw [hcast, add_mul, one_mul, hT]
  linarith

lemma harmonic_cesaro_zero (v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C)
    (hces : Tendsto (fun K : ℕ => (∑ i ∈ Finset.range K, v i) / K) atTop (nhds 0))
    {b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun K : ℕ =>
      (∑ i ∈ Finset.range K, v i * hw b L i) / (∑ i ∈ Finset.range K, hw b L i))
      atTop (nhds 0) := by
  set T : ℕ → ℝ := fun K => ∑ i ∈ Finset.range K, hw b L i with hT
  set W : ℕ → ℝ := fun K => ∑ i ∈ Finset.range K, v i * hw b L i with hW
  set E : ℕ → ℝ := fun K => ∑ i ∈ Finset.range K, v i with hE
  change Tendsto (fun K => W K / T K) atTop (nhds 0)
  have hTtop : Tendsto T atTop atTop := hw_sum_tendsto_atTop hb hL
  have hEbd : ∀ K : ℕ, |E K| ≤ C * (K : ℝ) := by
    intro K
    calc |E K| ≤ ∑ i ∈ Finset.range K, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range K, C := by
          apply Finset.sum_le_sum
          intro i _
          exact hv i
      _ = C * (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hEeps : ∀ ε > 0, ∀ᶠ K : ℕ in atTop, |E K| ≤ ε * (K : ℝ) := by
    intro ε hε
    have h2 : ∀ᶠ K : ℕ in atTop, |E K / K| < ε := by
      have h := (Metric.tendsto_nhds.1 hces) ε hε
      refine h.mono (fun K hK => ?_)
      rw [Real.dist_eq, sub_zero] at hK
      exact hK
    filter_upwards [h2, Filter.eventually_ge_atTop 1] with K hK hK1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    rw [abs_div, abs_of_pos hKpos, div_lt_iff₀ hKpos] at hK
    linarith
  have hTpos : ∀ K : ℕ, 1 ≤ K → 0 < T K := by
    intro K hK
    have hmem : 0 ∈ Finset.range K := by
      rw [Finset.mem_range]
      omega
    have hle : hw b L 0 ≤ T K :=
      Finset.single_le_sum (f := fun i => hw b L i) (fun i _ => hw_nonneg hb i) hmem
    exact lt_of_lt_of_le (hw_pos hb 0) hle
  have hmain : ∀ ε > 0, ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ K : ℕ, 1 ≤ K →
      |W K| ≤ 2 * (ε / 3) * T K + C2 := by
    intro ε hε
    have hε3 : (0 : ℝ) < ε / 3 := by linarith
    obtain ⟨I, hI⟩ := Filter.eventually_atTop.1 (hEeps (ε / 3) hε3)
    set Cp : ℝ := C * ((max I 1 : ℕ) : ℝ) with hCp
    have hCp_nonneg : 0 ≤ Cp := by
      rw [hCp]
      exact mul_nonneg hC (by positivity)
    refine ⟨2 * (Cp / b), ?_, fun K hK => ?_⟩
    · exact mul_nonneg (by norm_num) (div_nonneg hCp_nonneg (le_of_lt (by exact_mod_cast hb)))
    · have hEpoint : ∀ k : ℕ, |E k| ≤ (ε / 3) * (k : ℝ) + Cp := by
        intro k
        rcases Nat.lt_or_ge k I with hk | hk
        · have h1 : C * (k : ℝ) ≤ Cp := by
            rw [hCp]
            have hkI : (k : ℝ) ≤ ((max I 1 : ℕ) : ℝ) := by
              have hle : k ≤ max I 1 := le_trans (le_of_lt hk) (le_max_left I 1)
              exact_mod_cast hle
            calc C * (k : ℝ) ≤ C * ((max I 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hkI hC
              _ = Cp := by rw [hCp]
          have h2 : (0 : ℝ) ≤ (ε / 3) * (k : ℝ) := by positivity
          linarith [hEbd k]
        · have h1 := hI k hk
          have h2 : (0 : ℝ) ≤ Cp := hCp_nonneg
          linarith
      have hbp := Finset.sum_range_by_parts (hw b L) v K
      simp only [smul_eq_mul] at hbp
      have hbp' : W K = hw b L (K - 1) * E K
          - ∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b L i) * E (i + 1) := by
        have hW' : W K = ∑ i ∈ Finset.range K, hw b L i * v i := by
          rw [hW]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hW', hbp]
      have hD : ∀ i : ℕ, 0 ≤ hw b L i - hw b L (i + 1) := fun i => sub_nonneg.mpr (hw_anti hb i)
      have habs : |W K| ≤ hw b L (K - 1) * |E K|
          + ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * |E (i + 1)| := by
        rw [hbp']
        have hneg : -(∑ i ∈ Finset.range (K - 1), (hw b L (i + 1) - hw b L i) * E (i + 1))
            = ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * E (i + 1) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [sub_eq_add_neg, hneg]
        calc |hw b L (K - 1) * E K + ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * E (i + 1)|
            ≤ |hw b L (K - 1) * E K|
              + |∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * E (i + 1)| := abs_add_le _ _
          _ ≤ hw b L (K - 1) * |E K|
              + ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * |E (i + 1)| := by
              have h1 : |hw b L (K - 1) * E K| = hw b L (K - 1) * |E K| := by
                rw [abs_mul, abs_of_pos (hw_pos hb (K - 1))]
              have h2 : |∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * E (i + 1)|
                  ≤ ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * |E (i + 1)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                apply Finset.sum_le_sum
                intro i _
                rw [abs_mul, abs_of_nonneg (hD i)]
              linarith

      have hbound1 : hw b L (K - 1) * |E K| ≤ (ε / 3) * T K + Cp / b := by
        have h1 : hw b L (K - 1) * |E K| ≤ hw b L (K - 1) * ((ε / 3) * (K : ℝ) + Cp) :=
          mul_le_mul_of_nonneg_left (hEpoint K) (le_of_lt (hw_pos hb (K - 1)))
        have h2 : hw b L (K - 1) * ((ε / 3) * (K : ℝ) + Cp)
            = (ε / 3) * ((K : ℝ) * hw b L (K - 1)) + Cp * hw b L (K - 1) := by ring
        have h3 : (ε / 3) * ((K : ℝ) * hw b L (K - 1)) ≤ (ε / 3) * T K :=
          mul_le_mul_of_nonneg_left (mul_hw_pred_le_sum hb hK) (le_of_lt hε3)
        have h4 : Cp * hw b L (K - 1) ≤ Cp / b := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left ?_ hCp_nonneg
          rw [← one_div]
          exact hw_le_inv_b hb (K - 1)
        linarith
      have hbound2 : (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * |E (i + 1)|)
          ≤ (ε / 3) * T K + Cp / b := by
        have hstep : ∀ i : ℕ, (hw b L i - hw b L (i + 1)) * |E (i + 1)|
            ≤ (hw b L i - hw b L (i + 1)) * ((ε / 3) * ((i : ℝ) + 1) + Cp) := by
          intro i
          apply mul_le_mul_of_nonneg_left ?_ (hD i)
          have hh := hEpoint (i + 1)
          push_cast at hh ⊢
          linarith
        have hsum1 : (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * |E (i + 1)|)
            ≤ ∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * ((ε / 3) * ((i : ℝ) + 1) + Cp) :=
          Finset.sum_le_sum (fun i _ => hstep i)
        have hsum2 : (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * ((ε / 3) * ((i : ℝ) + 1) + Cp))
            = (ε / 3) * (∑ i ∈ Finset.range (K - 1), ((i : ℝ) + 1) * (hw b L i - hw b L (i + 1)))
              + Cp * (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1))) := by
          have h1 : (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1)) * ((ε / 3) * ((i : ℝ) + 1) + Cp))
              = ∑ i ∈ Finset.range (K - 1), ((hw b L i - hw b L (i + 1)) * ((ε / 3) * ((i : ℝ) + 1))
                  + (hw b L i - hw b L (i + 1)) * Cp) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [h1, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        have hA : (∑ i ∈ Finset.range (K - 1), ((i : ℝ) + 1) * (hw b L i - hw b L (i + 1))) ≤ T K :=
          hw_weighted_telescope_le hb K
        have hB : (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1))) ≤ 1 / (b : ℝ) := by
          rw [Finset.sum_range_sub' (fun i => hw b L i) (K - 1)]
          have h0 : hw b L 0 = 1 / (b : ℝ) := by simp [hw]
          rw [h0]
          have hnon := hw_nonneg (L := L) hb (K - 1)
          linarith
        have hA' : (ε / 3) * (∑ i ∈ Finset.range (K - 1), ((i : ℝ) + 1) * (hw b L i - hw b L (i + 1)))
            ≤ (ε / 3) * T K := mul_le_mul_of_nonneg_left hA (le_of_lt hε3)
        have hB' : Cp * (∑ i ∈ Finset.range (K - 1), (hw b L i - hw b L (i + 1))) ≤ Cp / b := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul_of_nonneg_left hB hCp_nonneg
        linarith
      linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C2, hC2nonneg, hC2⟩ := hmain ε hε
  have hdiv : Tendsto (fun K : ℕ => C2 / T K) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hTtop
  have hev : ∀ᶠ K : ℕ in atTop, C2 / T K < ε / 3 := by
    have h := (Metric.tendsto_nhds.1 hdiv) (ε / 3) (by linarith)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with K hK hK1
    have hTp := hTpos K hK1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC2nonneg (le_of_lt hTp))] at hK
    exact hK
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with K hK hK1
  have hTp := hTpos K hK1
  have hW := hC2 K hK1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hTp]
  have h3 : |W K| / T K ≤ (2 * (ε / 3) * T K + C2) / T K :=
    div_le_div_of_nonneg_right hW (le_of_lt hTp)
  have h4 : (2 * (ε / 3) * T K + C2) / T K = 2 * (ε / 3) + C2 / T K := by
    field_simp
  rw [h4] at h3
  linarith


lemma tendsto_finset_sum {ι : Type*} [DecidableEq ι] (B : Finset ι) (f : ι → ℕ → ℝ) (lim : ι → ℝ)
    (h : ∀ b ∈ B, Tendsto (fun K : ℕ => f b K) atTop (nhds (lim b))) :
    Tendsto (fun K : ℕ => ∑ b ∈ B, f b K) atTop (nhds (∑ b ∈ B, lim b)) := by
  induction B using Finset.induction with
  | empty => simp
  | insert a B ha ih =>
      simp only [Finset.sum_insert ha]
      have ha' : Tendsto (fun K : ℕ => f a K) atTop (nhds (lim a)) :=
        h a (Finset.mem_insert_self a B)
      have hB : ∀ b ∈ B, Tendsto (fun K : ℕ => f b K) atTop (nhds (lim b)) :=
        fun b hb => h b (Finset.mem_insert_of_mem hb)
      exact ha'.add (ih hB)

/-- Finite combination: if each weight sum diverges and pairwise differences are bounded,
the weighted average converges to the average of the individual limits. -/
lemma finite_combination (B : Finset ℕ) (hB : B.Nonempty)
    (V Wt : ℕ → ℕ → ℝ) (lim : ℕ → ℝ)
    (hWt_nonneg : ∀ b ∈ B, ∀ K : ℕ, 0 ≤ Wt b K)
    (hWt_pos : ∀ b ∈ B, ∀ K : ℕ, 1 ≤ K → 0 < Wt b K)
    (hWt_top : ∀ b ∈ B, Tendsto (fun K : ℕ => Wt b K) atTop atTop)
    (hWt_diff : ∀ b ∈ B, ∀ b' ∈ B, ∃ C : ℝ, ∀ K : ℕ, |Wt b K - Wt b' K| ≤ C)
    (hquot : ∀ b ∈ B, Tendsto (fun K : ℕ => V b K / Wt b K) atTop (nhds (lim b))) :
    Tendsto (fun K : ℕ => (∑ b ∈ B, V b K) / (∑ b ∈ B, Wt b K)) atTop
      (nhds ((∑ b ∈ B, lim b) / (B.card : ℝ))) := by
  classical
  have hcard_pos : 0 < B.card := Finset.card_pos.mpr hB
  have hcard_ne : (B.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hcard_pos
    linarith
  set S : ℕ → ℝ := fun K => ∑ b ∈ B, Wt b K with hS
  have hS_pos : ∀ K : ℕ, 1 ≤ K → 0 < S K := by
    intro K hK
    obtain ⟨b0, hb0⟩ := hB
    have hle : Wt b0 K ≤ S K :=
      Finset.single_le_sum (f := fun b => Wt b K) (fun b hb => hWt_nonneg b hb K) hb0
    exact lt_of_lt_of_le (hWt_pos b0 hb0 K hK) hle
  have hStop : Tendsto S atTop atTop := by
    obtain ⟨b0, hb0⟩ := hB
    have hle : ∀ K : ℕ, Wt b0 K ≤ S K := fun K =>
      Finset.single_le_sum (f := fun b => Wt b K) (fun b hb => hWt_nonneg b hb K) hb0
    rw [Filter.tendsto_atTop]
    intro a
    filter_upwards [Filter.tendsto_atTop.1 (hWt_top b0 hb0) a] with K hK
    exact le_trans hK (hle K)
  -- pairwise ratio of weight sums tends to 1
  have hratio_pair : ∀ b ∈ B, ∀ b' ∈ B,
      Tendsto (fun K : ℕ => Wt b' K / Wt b K) atTop (nhds 1) := by
    intro b hb b' hb'
    obtain ⟨C, hC⟩ := hWt_diff b hb b' hb'
    have hCnonneg : 0 ≤ max C 0 := le_max_right C 0
    have h2 : Tendsto (fun K : ℕ => max C 0 / Wt b K) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (hWt_top b hb)
    have h1 : Tendsto (fun K : ℕ => |Wt b' K / Wt b K - 1|) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall (fun K => abs_nonneg _)) ?_ h2
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hbK : 0 < Wt b K := hWt_pos b hb K hK
      have hdiff : |Wt b' K - Wt b K| ≤ C := by
        rw [abs_sub_comm]
        exact hC K
      have hdiff' : |Wt b' K - Wt b K| ≤ max C 0 := le_trans hdiff (le_max_left C 0)
      have hle : |Wt b' K / Wt b K - 1| = |Wt b' K - Wt b K| / Wt b K := by
        rw [show Wt b' K / Wt b K - 1 = (Wt b' K - Wt b K) / Wt b K by field_simp]
        rw [abs_div, abs_of_pos hbK]
      rw [hle]
      apply div_le_div_of_nonneg_right hdiff' (le_of_lt hbK)
    have h1' : Tendsto (fun K : ℕ => Wt b' K / Wt b K - 1) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Real.norm_eq_abs] using h1
    have h3 : Tendsto (fun K : ℕ => (Wt b' K / Wt b K - 1) + 1) atTop (nhds (0 + 1)) :=
      h1'.add tendsto_const_nhds
    rw [zero_add] at h3
    exact h3.congr (fun K => by ring)
  -- the total ratio S K / Wt b K tends to the cardinality
  have hD : ∀ b ∈ B, Tendsto (fun K : ℕ => S K / Wt b K) atTop (nhds (B.card : ℝ)) := by
    intro b hb
    have hsum : Tendsto (fun K : ℕ => ∑ b' ∈ B, Wt b' K / Wt b K) atTop (nhds (∑ _b' ∈ B, (1 : ℝ))) :=
      tendsto_finset_sum B (fun b' K => Wt b' K / Wt b K) (fun _ => 1)
        (fun b' hb' => hratio_pair b hb b' hb')
    have hval : (∑ _b' ∈ B, (1 : ℝ)) = (B.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hval] at hsum
    refine hsum.congr (fun K => ?_)
    rw [hS]
    exact (Finset.sum_div B (fun b' => Wt b' K) (Wt b K)).symm
  -- therefore Wt b K / S K tends to 1 / card
  have hratio : ∀ b ∈ B, Tendsto (fun K : ℕ => Wt b K / S K) atTop (nhds ((B.card : ℝ)⁻¹)) := by
    intro b hb
    have hinv : Tendsto (fun K : ℕ => (S K / Wt b K)⁻¹) atTop (nhds ((B.card : ℝ)⁻¹)) :=
      (hD b hb).inv₀ hcard_ne
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hbK : 0 < Wt b K := hWt_pos b hb K hK
    have hSK : 0 < S K := hS_pos K hK
    rw [inv_div]
  -- termwise convergence
  have hterm : ∀ b ∈ B, Tendsto (fun K : ℕ => V b K / S K) atTop
      (nhds ((B.card : ℝ)⁻¹ * lim b)) := by
    intro b hb
    have hprod : Tendsto (fun K : ℕ => (Wt b K / S K) * (V b K / Wt b K)) atTop
        (nhds ((B.card : ℝ)⁻¹ * lim b)) := (hratio b hb).mul (hquot b hb)
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hbK : 0 < Wt b K := hWt_pos b hb K hK
    have hSK : 0 < S K := hS_pos K hK
    field_simp
  have hsumterm : Tendsto (fun K : ℕ => ∑ b ∈ B, V b K / S K) atTop
      (nhds (∑ b ∈ B, (B.card : ℝ)⁻¹ * lim b)) :=
    tendsto_finset_sum B (fun b K => V b K / S K) (fun b => (B.card : ℝ)⁻¹ * lim b) hterm
  have hvalue : (∑ b ∈ B, (B.card : ℝ)⁻¹ * lim b) = (∑ b ∈ B, lim b) / (B.card : ℝ) := by
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  rw [hvalue] at hsumterm
  refine hsumterm.congr (fun K => ?_)
  exact (Finset.sum_div B (fun b => V b K) (S K)).symm


/-- General weighted Cesaro lemma (nonzero limit version). -/
lemma harmonic_cesaro (u : ℕ → ℝ) (A C : ℝ) (hC : 0 ≤ C) (hu : ∀ i, |u i| ≤ C)
    (hces : Tendsto (fun K : ℕ => (∑ i ∈ Finset.range K, u i) / K) atTop (nhds A))
    {b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    Tendsto (fun K : ℕ =>
      (∑ i ∈ Finset.range K, u i * hw b L i) / (∑ i ∈ Finset.range K, hw b L i))
      atTop (nhds A) := by
  have hC' : 0 ≤ C + |A| := by positivity
  have hv : ∀ i, |u i - A| ≤ C + |A| := by
    intro i
    have h1 := hu i
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [le_abs_self A, neg_abs_le A]
  have hces' : Tendsto (fun K : ℕ => (∑ i ∈ Finset.range K, (u i - A)) / K) atTop (nhds 0) := by
    have h := hces.sub_const A
    simp only [sub_self] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKne : (K : ℝ) ≠ 0 := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      linarith
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ i ∈ Finset.range K, A) = A * (K : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hconst]
    field_simp
  have hz := harmonic_cesaro_zero (fun i => u i - A) (C + |A|) hC' hv hces' hb hL
  have hgoal : Tendsto (fun K : ℕ =>
      (∑ i ∈ Finset.range K, u i * hw b L i) / (∑ i ∈ Finset.range K, hw b L i) - A)
      atTop (nhds 0) := by
    refine hz.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hTpos : (0 : ℝ) < ∑ i ∈ Finset.range K, hw b L i := by
      have hmem : 0 ∈ Finset.range K := by
        rw [Finset.mem_range]
        omega
      have hle := Finset.single_le_sum (f := fun i => hw b L i) (fun i _ => hw_nonneg hb i) hmem
      exact lt_of_lt_of_le (hw_pos hb 0) hle
    have hsplit : (∑ i ∈ Finset.range K, (u i - A) * hw b L i)
        = (∑ i ∈ Finset.range K, u i * hw b L i) - A * (∑ i ∈ Finset.range K, hw b L i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit]
    field_simp
  have h2 := hgoal.add_const A
  rw [zero_add] at h2
  exact h2.congr (fun K => by ring)

/-- The single progression lemma in the exact requested form. -/
lemma single_progression_harmonic (b L : ℕ) (hb : 0 < b) (hL : 0 < L) (u : ℕ → ℝ) (A : ℝ)
    (hbound : ∀ i, |u i| ≤ 1)
    (hu : Tendsto (fun K : ℕ => (∑ i ∈ Finset.range K, u i) / K) atTop (nhds A)) :
    Tendsto (fun K : ℕ =>
      (∑ i ∈ Finset.range K, u i / ((b + i * L : ℕ) : ℝ))
        / (∑ i ∈ Finset.range K, 1 / ((b + i * L : ℕ) : ℝ))) atTop (nhds A) := by
  have h := harmonic_cesaro u A 1 zero_le_one hbound hu hb hL
  refine h.congr (fun K => ?_)
  simp only [hw, div_eq_mul_inv, one_mul]

/-- Coprimality is unaffected by adding multiples of a multiple of W. -/
lemma coprime_add_mul_of_dvd {W L : ℕ} (hWL : W ∣ L) (i y : ℕ) :
    Nat.Coprime (i * L + y) W ↔ Nat.Coprime y W := by
  obtain ⟨k, hk⟩ := hWL
  have h1 : i * L + y = y + W * (i * k) := by
    rw [hk]
    ring
  rw [h1, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_left]

/-- The integers in `[1,N]` coprime to `W`. -/
def SN (W N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (fun n => Nat.Coprime n W)

lemma mem_SN {W N n : ℕ} : n ∈ SN W N ↔ 1 ≤ n ∧ n ≤ N ∧ Nat.Coprime n W := by
  rw [SN, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma sum_SN_eq_range (W : ℕ) (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ SN W N, g n)
      = ∑ m ∈ Finset.range N, (if Nat.Coprime (m + 1) W then g (m + 1) else 0) := by
  rw [SN, Finset.sum_filter]
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  rw [show N + 1 - 1 = N by omega]
  apply Finset.sum_congr rfl
  intro m _
  rw [Nat.add_comm 1 m]

lemma sum_range_blocks {W L : ℕ} (hWL : W ∣ L) (g : ℕ → ℝ) (q : ℕ) :
    (∑ m ∈ Finset.range (q * L), (if Nat.Coprime (m + 1) W then g (m + 1) else 0))
      = ∑ i ∈ Finset.range q,
          ∑ b ∈ (Finset.Icc 1 L).filter (fun b => Nat.Coprime b W), g (i * L + b) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show (q + 1) * L = q * L + L by ring, Finset.sum_range_add, ih]
      rw [Finset.sum_range_succ]
      congr 1
      rw [Finset.sum_filter]
      rw [← Finset.Ico_add_one_right_eq_Icc (1 : ℕ) L, Finset.sum_Ico_eq_sum_range]
      rw [show L + 1 - 1 = L by omega]
      apply Finset.sum_congr rfl
      intro x _
      rw [show q * L + x + 1 = q * L + (1 + x) by omega]
      simp only [coprime_add_mul_of_dvd hWL q (1 + x)]

lemma sum_SN_blocks {W L : ℕ} (hWL : W ∣ L) (g : ℕ → ℝ) (q : ℕ) :
    (∑ n ∈ SN W (q * L), g n)
      = ∑ b ∈ (Finset.Icc 1 L).filter (fun b => Nat.Coprime b W),
          ∑ i ∈ Finset.range q, g (i * L + b) := by
  rw [sum_SN_eq_range, sum_range_blocks hWL]
  exact Finset.sum_comm

lemma sum_SN_split {W L : ℕ} (g : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ SN W N, g n)
      = (∑ n ∈ SN W ((N / L) * L), g n)
        + ∑ m ∈ Finset.range (N - (N / L) * L),
            (if Nat.Coprime (((N / L) * L) + m + 1) W then g (((N / L) * L) + m + 1) else 0) := by
  have hq : (N / L) * L ≤ N := Nat.div_mul_le_self N L
  rw [sum_SN_eq_range, sum_SN_eq_range]
  conv_lhs => rw [← Nat.add_sub_cancel' hq]
  rw [Finset.sum_range_add]

lemma sum_SN_diff_bounds {W L : ℕ} (g : ℕ → ℝ)
    (hg0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ g k) (hg1 : ∀ k : ℕ, 1 ≤ k → g k ≤ 1) (N : ℕ) :
    0 ≤ (∑ n ∈ SN W N, g n) - (∑ n ∈ SN W ((N / L) * L), g n) ∧
      (∑ n ∈ SN W N, g n) - (∑ n ∈ SN W ((N / L) * L), g n) ≤ ((N % L : ℕ) : ℝ) := by
  rw [sum_SN_split g N]
  have hq : (N / L) * L ≤ N := Nat.div_mul_le_self N L
  have hmod : N - (N / L) * L = N % L := by
    have h2 : (N / L) * L + N % L = N := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod N L
    omega
  rw [hmod]
  set R : ℕ := N % L with hR
  have hterm : ∀ m ∈ Finset.range R,
      (0 : ℝ) ≤ (if Nat.Coprime (((N / L) * L) + m + 1) W then g (((N / L) * L) + m + 1) else 0)
      ∧ (if Nat.Coprime (((N / L) * L) + m + 1) W then g (((N / L) * L) + m + 1) else 0) ≤ 1 := by
    intro m _
    have hk : 1 ≤ ((N / L) * L) + m + 1 := by omega
    split_ifs with h
    · exact ⟨hg0 _ hk, hg1 _ hk⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hR' : (R : ℝ) = ((N % L : ℕ) : ℝ) := by rw [hR]
  have hsum : (∑ m ∈ Finset.range R, (if Nat.Coprime (((N / L) * L) + m + 1) W then g (((N / L) * L) + m + 1) else 0))
      ≤ ((N % L : ℕ) : ℝ) := by
    have h1 : (∑ m ∈ Finset.range R, (if Nat.Coprime (((N / L) * L) + m + 1) W then g (((N / L) * L) + m + 1) else 0))
        ≤ ∑ _m ∈ Finset.range R, (1 : ℝ) := Finset.sum_le_sum (fun m hm => (hterm m hm).2)
    have h2 : (∑ _m ∈ Finset.range R, (1 : ℝ)) = (R : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  constructor
  · have h0 := Finset.sum_nonneg (fun m hm => (hterm m hm).1)
    linarith
  · linarith


/-- The value identity: averaging `j` over the lifts equals averaging over `D`. -/
lemma value_eq_of_counts {M W : ℕ} [NeZero M] (hW : 0 < W) (c : ℕ) (hc : 0 < c)
    (j : ZMod M → ℝ)
    (hcount : ∀ r : ZMod M,
      (((Finset.Icc 1 (M * W)).filter
        (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card =
       if r ∈ Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)) then c else 0)) :
    (∑ b ∈ (Finset.Icc 1 (M * W)).filter (fun b => Nat.Coprime b W), j (b : ZMod M))
        / (((Finset.Icc 1 (M * W)).filter (fun b => Nat.Coprime b W)).card : ℝ)
      = (∑ r ∈ Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)), j r)
        / ((Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))).card : ℝ) := by
  classical
  set L : ℕ := M * W with hLdef
  set B : Finset ℕ := (Finset.Icc 1 L).filter (fun b => Nat.Coprime b W) with hBdef
  set D : Finset (ZMod M) := Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)) with hDdef
  set lifts : ZMod M → Finset ℕ :=
    fun r => (Finset.Icc 1 L).filter (fun b => Nat.Coprime b W ∧ (b : ZMod M) = r) with hlifts
  have hfiber : ∀ r : ZMod M, lifts r = B.filter (fun b : ℕ => (b : ZMod M) = r) := by
    intro r
    rw [hlifts, hBdef]
    ext b
    simp only [Finset.mem_filter]
    tauto
  have hBcard : B.card = c * D.card := by
    have h1 : B.card = ∑ r : ZMod M, (lifts r).card := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun b : ℕ => (b : ZMod M)) (s := B) (t := Finset.univ)
        (fun b _ => Finset.mem_univ _)
      rw [h]
      apply Finset.sum_congr rfl
      intro r _
      rw [hfiber r]
    rw [h1, Finset.sum_congr rfl (fun r _ => hcount r)]
    rw [Finset.sum_ite_mem]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsumj : (∑ b ∈ B, j (b : ZMod M)) = (c : ℝ) * (∑ r ∈ D, j r) := by
    have h1 : (∑ b ∈ B, j (b : ZMod M))
        = ∑ r : ZMod M, ((lifts r).card : ℝ) * j r := by
      rw [← Finset.sum_fiberwise B (fun b : ℕ => (b : ZMod M)) (fun b => j (b : ZMod M))]
      apply Finset.sum_congr rfl
      intro r _
      rw [hfiber r]
      have hmem : ∀ b ∈ B.filter (fun b : ℕ => (b : ZMod M) = r), j (b : ZMod M) = j r := by
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [hb.2]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    have h2 : (∑ r : ZMod M, ((lifts r).card : ℝ) * j r)
        = ∑ r : ZMod M, ((if r ∈ D then c else 0 : ℕ) : ℝ) * j r := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hcount r]
    rw [h2]
    have h3 : (∑ r : ZMod M, ((if r ∈ D then c else 0 : ℕ) : ℝ) * j r)
        = (c : ℝ) * (∑ r ∈ D, j r) := by
      have h4 : ∀ r : ZMod M, ((if r ∈ D then c else 0 : ℕ) : ℝ) * j r
          = if r ∈ D then (c : ℝ) * j r else 0 := by
        intro r
        by_cases h : r ∈ D <;> simp [h]
      rw [Finset.sum_congr rfl (fun r _ => h4 r), Finset.sum_ite_mem, ← Finset.mul_sum]
      simp
    rw [h3]
  have hBpos : 0 < B.card := by
    have hLpos : 0 < L := by
      rw [hLdef]
      exact Nat.mul_pos (Nat.pos_of_neZero M) hW
    have h1 : 1 ∈ B := by
      rw [hBdef, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hLpos⟩, Nat.coprime_iff_gcd_eq_one.mpr (Nat.gcd_one_left W)⟩
    exact Finset.card_pos.mpr ⟨1, h1⟩
  have hDpos : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h | h
    · rw [h, Nat.mul_zero] at hBcard
      omega
    · exact h
  have hcR : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hDne : (D.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
    linarith
  have hBcardR : (B.card : ℝ) = (c : ℝ) * (D.card : ℝ) := by
    rw [hBcard]
    push_cast
    ring
  rw [hsumj, hBcardR]
  field_simp


/-- Main lemma: the harmonic-weighted average tends to the average of `j` over `D`. -/
theorem weighted_average_of_counts
    (M W : ℕ) [NeZero M] (hW : 0 < W) (c : ℕ) (hc : 0 < c)
    (f : ℕ → ℝ) (j : ZMod M → ℝ)
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1)
    (hcount : ∀ r : ZMod M,
      (((Finset.Icc 1 (M * W)).filter
        (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)).card =
       if r ∈ Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)) then c else 0))
    (hj : ∀ b : ℕ, b ∈ Finset.Icc 1 (M * W) → b.Coprime W →
      Filter.Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f (b + i*(M * W))) / N)
        Filter.atTop (nhds (j (b : ZMod M)))) :
    Filter.Tendsto (fun N : ℕ =>
      let S := (Finset.Icc 1 N).filter (fun n : ℕ => n.Coprime W)
      (∑ n ∈ S, f n / n) / (∑ n ∈ S, (1:ℝ) / n))
      Filter.atTop (nhds ((∑ r ∈ Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)), j r) /
        (Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))).card)) := by
  classical
  have hMpos : 0 < M := Nat.pos_of_neZero M
  set L : ℕ := M * W with hLdef
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Nat.mul_pos hMpos hW
  have hWL : W ∣ L := ⟨M, by rw [hLdef]; ring⟩
  set B : Finset ℕ := (Finset.Icc 1 L).filter (fun b => Nat.Coprime b W) with hBdef
  set DD : Finset (ZMod M) := Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W)) with hDDdef
  have hBmem : ∀ b : ℕ, b ∈ B ↔ (1 ≤ b ∧ b ≤ L ∧ Nat.Coprime b W) := by
    intro b
    rw [hBdef, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hB1 : (1 : ℕ) ∈ B := by
    rw [hBmem]
    exact ⟨le_rfl, hLpos, Nat.coprime_iff_gcd_eq_one.mpr (Nat.gcd_one_left W)⟩
  have hBne : B.Nonempty := ⟨1, hB1⟩
  set V : ℕ → ℕ → ℝ := fun b K => ∑ i ∈ Finset.range K, f (b + i * L) * hw b L i with hVdef
  set Wt : ℕ → ℕ → ℝ := fun b K => ∑ i ∈ Finset.range K, hw b L i with hWtdef
  set G : ℕ → ℝ := fun K => (∑ b ∈ B, V b K) / (∑ b ∈ B, Wt b K) with hGdef
  have hWt_nonneg : ∀ b ∈ B, ∀ K : ℕ, 0 ≤ Wt b K := by
    intro b hb K
    rw [hWtdef]
    apply Finset.sum_nonneg
    intro i _
    exact hw_nonneg (by have := (hBmem b).mp hb; omega) i
  have hWt_pos : ∀ b ∈ B, ∀ K : ℕ, 1 ≤ K → 0 < Wt b K := by
    intro b hb K hK
    have hbpos : 0 < b := by have := (hBmem b).mp hb; omega
    have hmem : 0 ∈ Finset.range K := by
      rw [Finset.mem_range]
      omega
    have hle : hw b L 0 ≤ Wt b K := by
      rw [hWtdef]
      exact Finset.single_le_sum (f := fun i => hw b L i) (fun i _ => hw_nonneg hbpos i) hmem
    exact lt_of_lt_of_le (hw_pos hbpos 0) hle
  have hWt_top : ∀ b ∈ B, Tendsto (fun K => Wt b K) atTop atTop := by
    intro b hb
    have hbpos : 0 < b := by have := (hBmem b).mp hb; omega
    rw [hWtdef]
    exact hw_sum_tendsto_atTop hbpos hLpos
  have hWt_diff : ∀ b ∈ B, ∀ b' ∈ B, ∃ C : ℝ, ∀ K : ℕ, |Wt b K - Wt b' K| ≤ C := by
    intro b hb b' hb'
    obtain ⟨hb1, hb2, _⟩ := (hBmem b).mp hb
    obtain ⟨hb'1, hb'2, _⟩ := (hBmem b').mp hb'
    rw [hWtdef]
    exact hw_sum_diff_bounded hb1 hb'1 hLpos hb2 hb'2
  have hquot : ∀ b ∈ B, Tendsto (fun K => V b K / Wt b K) atTop (nhds (j (b : ZMod M))) := by
    intro b hb
    obtain ⟨hb1, hb2, hbc⟩ := (hBmem b).mp hb
    have hbpos : 0 < b := by omega
    have hbIcc : b ∈ Finset.Icc 1 (M * W) := by
      rw [Finset.mem_Icc]
      exact ⟨hb1, by rw [← hLdef]; exact hb2⟩
    have hces : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f (b + i * L)) / N)
        atTop (nhds (j (b : ZMod M))) := by
      have h := hj b hbIcc hbc
      simpa [hLdef] using h
    have hu : ∀ i, |f (b + i * L)| ≤ 1 := by
      intro i
      have h := hf (b + i * L)
      rw [abs_le]
      exact ⟨by linarith [h.1], h.2⟩
    have h := harmonic_cesaro (fun i => f (b + i * L)) (j (b : ZMod M)) 1 zero_le_one hu hces hbpos hLpos
    simpa only [hVdef, hWtdef] using h
  have hG := finite_combination B hBne V Wt (fun b => j (b : ZMod M))
    hWt_nonneg hWt_pos hWt_top hWt_diff hquot
  have hval : (∑ b ∈ B, j (b : ZMod M)) / (B.card : ℝ)
      = (∑ r ∈ DD, j r) / (DD.card : ℝ) := by
    simpa [hBdef, hDDdef, hLdef] using value_eq_of_counts hW c hc j hcount
  rw [hval] at hG
  set H : ℕ → ℝ := fun N => (∑ n ∈ SN W N, f n / n) / (∑ n ∈ SN W N, (1:ℝ) / n) with hHdef
  change Tendsto H atTop (nhds ((∑ r ∈ DD, j r) / (DD.card : ℝ)))
  have hAb : ∀ q : ℕ, (∑ n ∈ SN W (q * L), f n / n) = ∑ b ∈ B, V b q := by
    intro q
    rw [sum_SN_blocks hWL (fun n => f n / n) q, hVdef]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro i _
    rw [show i * L + b = b + i * L by omega, div_eq_mul_inv, hw, one_div]
  have hDb : ∀ q : ℕ, (∑ n ∈ SN W (q * L), (1:ℝ) / n) = ∑ b ∈ B, Wt b q := by
    intro q
    rw [sum_SN_blocks hWL (fun n => (1:ℝ) / n) q, hWtdef]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro i _
    rw [show i * L + b = b + i * L by omega, hw, one_div]
  have hHL : ∀ q : ℕ, H (q * L) = G q := by
    intro q
    simp only [hHdef, hGdef, hAb q, hDb q]
  have hqtop : Tendsto (fun N : ℕ => N / L) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    filter_upwards [Filter.eventually_ge_atTop (a * L)] with N hN
    exact (Nat.le_div_iff_mul_le hLpos).mpr hN
  have hStop : Tendsto (fun q : ℕ => ∑ b ∈ B, Wt b q) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    have h1 : Tendsto (fun q : ℕ => Wt 1 q) atTop atTop := hWt_top 1 hB1
    filter_upwards [Filter.tendsto_atTop.1 h1 a] with q hq
    have hle : Wt 1 q ≤ ∑ b ∈ B, Wt b q :=
      Finset.single_le_sum (f := fun b => Wt b q) (fun b hb => hWt_nonneg b hb q) hB1
    exact le_trans hq hle
  have hDq_top : Tendsto (fun N : ℕ => ∑ n ∈ SN W ((N / L) * L), (1:ℝ) / n) atTop atTop := by
    refine (hStop.comp hqtop).congr (fun N => ?_)
    exact (hDb (N / L)).symm
  have hHcomp : Tendsto (fun N : ℕ => H ((N / L) * L)) atTop
      (nhds ((∑ r ∈ DD, j r) / (DD.card : ℝ))) := by
    refine (hG.comp hqtop).congr (fun N => ?_)
    exact (hHL (N / L)).symm
  have hDsum_pos : ∀ N : ℕ, 1 ≤ N / L → 0 < ∑ n ∈ SN W ((N / L) * L), (1:ℝ) / n := by
    intro N hN
    have hmem1 : 1 ∈ SN W ((N / L) * L) := by
      rw [SN, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Nat.succ_le_of_lt (Nat.mul_pos (by omega) hLpos)⟩,
        Nat.coprime_iff_gcd_eq_one.mpr (Nat.gcd_one_left W)⟩
    have hle : (1 : ℝ) / 1 ≤ ∑ n ∈ SN W ((N / L) * L), (1:ℝ) / n :=
      Finset.single_le_sum (s := SN W ((N / L) * L)) (f := fun n : ℕ => (1:ℝ) / n)
        (fun n hn => by
          have hn1 : 1 ≤ n := (mem_SN.mp hn).1
          have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
          exact div_nonneg zero_le_one (le_of_lt hnpos))
        hmem1
    have h1 : (1 : ℝ) / 1 = 1 := by norm_num
    rw [h1] at hle
    linarith
  have hAq_nonneg : ∀ N q : ℕ, 0 ≤ (∑ n ∈ SN W (q * L), f n / n) := by
    intro N q
    apply Finset.sum_nonneg
    intro n hn
    have hn1 : 1 ≤ n := (mem_SN.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
    exact div_nonneg (hf n).1 (le_of_lt hnpos)
  have hAq_le : ∀ N q : ℕ, (∑ n ∈ SN W (q * L), f n / n) ≤ (∑ n ∈ SN W (q * L), (1:ℝ) / n) := by
    intro N q
    apply Finset.sum_le_sum
    intro n hn
    have hn1 : 1 ≤ n := (mem_SN.mp hn).1
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
    exact div_le_div_of_nonneg_right (hf n).2 (le_of_lt hnpos)
  have herr : Tendsto (fun N : ℕ => H N - H ((N / L) * L)) atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ N : ℕ in atTop,
        ‖H N - H ((N / L) * L) - 0‖ ≤ 2 * (L : ℝ) / (∑ n ∈ SN W ((N / L) * L), (1:ℝ) / n) := by
      filter_upwards [Filter.eventually_ge_atTop L] with N hN
      rw [sub_zero, Real.norm_eq_abs]
      have hq1 : 1 ≤ N / L := (Nat.one_le_div_iff hLpos).mpr hN
      have hgA0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ f k / k := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        exact div_nonneg (hf k).1 (le_of_lt hkpos)
      have hgA1 : ∀ k : ℕ, 1 ≤ k → f k / k ≤ 1 := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [div_le_one hkpos]
        have h2 : f k ≤ 1 := (hf k).2
        linarith
      have hgD0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ (1 : ℝ) / k := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        positivity
      have hgD1 : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / k ≤ 1 := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [div_le_one hkpos]
        exact hk1
      obtain ⟨hA0, hA1⟩ := sum_SN_diff_bounds (fun n => f n / n) hgA0 hgA1 N
      obtain ⟨hD0, hD1⟩ := sum_SN_diff_bounds (fun n => (1 : ℝ) / n) hgD0 hgD1 N
      have hmod_lt : N % L < L := Nat.mod_lt N hLpos
      have hmodL : ((N % L : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast hmod_lt
      have heAL : (∑ n ∈ SN W N, f n / n) - (∑ n ∈ SN W ((N / L) * L), f n / n) < (L : ℝ) := by
        linarith
      have heDL : (∑ n ∈ SN W N, (1 : ℝ) / n) - (∑ n ∈ SN W ((N / L) * L), (1 : ℝ) / n) < (L : ℝ) := by
        linarith
      set eA : ℝ := (∑ n ∈ SN W N, f n / n) - (∑ n ∈ SN W ((N / L) * L), f n / n) with heA
      set eD : ℝ := (∑ n ∈ SN W N, (1 : ℝ) / n) - (∑ n ∈ SN W ((N / L) * L), (1 : ℝ) / n) with heD
      set Aq : ℝ := ∑ n ∈ SN W ((N / L) * L), f n / n with hAq
      set Dq : ℝ := ∑ n ∈ SN W ((N / L) * L), (1 : ℝ) / n with hDq
      have heA0 : 0 ≤ eA := by rw [heA]; exact hA0
      have heD0 : 0 ≤ eD := by rw [heD]; exact hD0
      have heALe : eA ≤ (L : ℝ) := le_of_lt (by rw [heA]; exact heAL)
      have heDLe : eD ≤ (L : ℝ) := le_of_lt (by rw [heD]; exact heDL)
      have hDq_pos : 0 < Dq := by
        rw [hDq]
        exact hDsum_pos N hq1
      have hAq_le : Aq ≤ Dq := by
        rw [hAq, hDq]
        exact hAq_le N (N / L)
      have hAq0 : 0 ≤ Aq := by
        rw [hAq]
        exact hAq_nonneg N (N / L)
      have hDNeq : (∑ n ∈ SN W N, (1 : ℝ) / n) = Dq + eD := by
        rw [heD]
        ring
      have hDN_pos : 0 < ∑ n ∈ SN W N, (1 : ℝ) / n := by
        rw [hDNeq]
        linarith
      have hkey : H N - H ((N / L) * L) = (eA * Dq - Aq * eD) / ((Dq + eD) * Dq) := by
        have hAN : (∑ n ∈ SN W N, f n / n) = Aq + eA := by rw [heA]; ring
        have hHN : H N = (Aq + eA) / (Dq + eD) := by
          simp only [hHdef, hAN, hDNeq]
        have hHq : H ((N / L) * L) = Aq / Dq := by
          simp only [hHdef, hAq, hDq]
        have h1 : Dq + eD ≠ 0 := by
          have : 0 < Dq + eD := by linarith
          linarith
        have h2 : Dq ≠ 0 := ne_of_gt hDq_pos
        rw [hHN, hHq]
        field_simp
        try ring
      have hnum : |eA * Dq - Aq * eD| ≤ 2 * (L : ℝ) * Dq := by
        have h1 : |eA * Dq| ≤ (L : ℝ) * Dq := by
          rw [abs_mul, abs_of_nonneg heA0, abs_of_nonneg (le_of_lt hDq_pos)]
          exact mul_le_mul_of_nonneg_right heALe (le_of_lt hDq_pos)
        have h2 : |Aq * eD| ≤ Dq * (L : ℝ) := by
          rw [abs_mul, abs_of_nonneg hAq0, abs_of_nonneg heD0]
          exact le_trans (mul_le_mul_of_nonneg_right hAq_le heD0)
            (mul_le_mul_of_nonneg_left heDLe (le_of_lt hDq_pos))
        have h3 : |eA * Dq - Aq * eD| ≤ |eA * Dq| + |Aq * eD| := by
          have h := abs_add_le (eA * Dq) (-(Aq * eD))
          simpa [sub_eq_add_neg] using h
        nlinarith
      have hdenlb : Dq * Dq ≤ (Dq + eD) * Dq := by
        have hle : Dq ≤ Dq + eD := by linarith
        have := mul_le_mul_of_nonneg_right hle (le_of_lt hDq_pos)
        linarith
      have hdenpos : 0 < (Dq + eD) * Dq := by
        have hpos : 0 < Dq + eD := by linarith
        exact mul_pos hpos hDq_pos
      have hfin : |H N - H ((N / L) * L)| ≤ 2 * (L : ℝ) / Dq := by
        rw [hkey, abs_div, abs_of_pos hdenpos]
        calc |eA * Dq - Aq * eD| / ((Dq + eD) * Dq)
            ≤ (2 * (L : ℝ) * Dq) / ((Dq + eD) * Dq) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hdenpos)
          _ ≤ (2 * (L : ℝ) * Dq) / (Dq * Dq) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hdenlb
          _ = 2 * (L : ℝ) / Dq := by
              rw [div_eq_div_iff (by positivity) (by positivity)]
              ring
      rw [hDq] at hfin
      exact hfin
    exact squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _)) hbound
      (tendsto_const_nhds.div_atTop hDq_top)
  have hfin2 := hHcomp.add herr
  rw [add_zero] at hfin2
  exact hfin2.congr (fun N => by ring)

end SievedPartB



theorem Conjectures.Erdos.SmoothTriplesSievedLiftsLogAverage : (
by
  classical
  exact ∀ (M W : ℕ) [NeZero M], 0 < W →
    let D := Finset.univ.filter (fun r : ZMod M => r.val.Coprime (M.gcd W))
    let lifts := fun r : ZMod M => (Finset.Icc 1 (M*W)).filter
      (fun b : ℕ => b.Coprime W ∧ (b : ZMod M) = r)
    (∀ r, (lifts r).card = if r ∈ D then M.gcd W * W.totient / (M.gcd W).totient else 0) ∧
    ∀ (f : ℕ → ℝ) (j : ZMod M → ℝ),
    (∀ n, f n ∈ Set.Icc (0 : ℝ) 1) →
    (∀ b : ℕ, b ∈ Finset.Icc 1 (M*W) → b.Coprime W →
      Filter.Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f (b + i*(M*W))) / N)
        Filter.atTop (nhds (j (b : ZMod M)))) →
    Filter.Tendsto (fun N : ℕ =>
      let S := (Finset.Icc 1 N).filter (fun n : ℕ => n.Coprime W)
      (∑ n ∈ S, f n / n) / (∑ n ∈ S, (1:ℝ) / n))
      Filter.atTop (nhds ((∑ r ∈ D, j r) / D.card))) := by
  classical
  intro M W hM hW
  dsimp only
  constructor
  · intro r
    exact Sieved.lift_card_mem M W hW r
  · intro f j hf hj
    let c : ℕ := (M.gcd W) * W.totient / (M.gcd W).totient
    have hdpos : 0 < M.gcd W := Nat.gcd_pos_of_pos_left W (Nat.pos_of_neZero M)
    have hWtot : 0 < W.totient := Nat.totient_pos.mpr hW
    have hdtot : 0 < (M.gcd W).totient := Nat.totient_pos.mpr hdpos
    have hle1 : (M.gcd W).totient ≤ (M.gcd W) * W.totient := by
      calc (M.gcd W).totient ≤ M.gcd W := Nat.totient_le _
        _ = (M.gcd W) * 1 := by ring
        _ ≤ (M.gcd W) * W.totient := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hWtot)
    have hc : 0 < c := Nat.div_pos hle1 hdtot
    exact SievedPartB.weighted_average_of_counts M W hW c hc f j hf
      (fun r => Sieved.lift_card_mem M W hW r) hj
