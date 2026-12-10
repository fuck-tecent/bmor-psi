import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.GramBaseS

/-!
Appendix C (Karalis-Cleveland Zenodo v4), Section C.5:
Lemma C.4 when the largest interval is not changed (`gram_diff_not_top_le`).
-/

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC Classical KcThm16.LatticeStrip

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Extract `(G1#)` at `r.1` for the cofactor `d = r.2` whenever `rowColLive n r v`. -/
theorem rowColLive_G1sharp {n : P.Memory} {r : ↥P.states × ℕ} {v : P.states}
    (hH : 4 ≤ P.H) (hlr : P.rowColLive n r v) :
    ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (P.Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * (r.2 : ℝ) * rrel P.r r.1.val.1) := by
  have hfr := P.rowColLive_data hH hlr
  have hb_div : r.1.val.2 / r.2 ∈ P.divisors r.1.val.2 := by
    have h1 := (P.admissible_divisor r.1.property hlr.2.1).1
    rwa [← hfr.hd_gcd] at h1
  have hb_pos : 0 < r.1.val.2 / r.2 := Nat.pos_of_ne_zero fun h => by
    have hu : r.1.val.2 = (r.1.val.2 / r.2) * r.2 := hfr.hu_eq
    rw [h, zero_mul] at hu; exact (P.state_props r.1.property).2.1 hu
  have hdiv_eq : r.1.val.2 / (r.1.val.2 / r.2) = r.2 := by
    conv_lhs => arg 1; rw [hfr.hu_eq]
    exact Nat.mul_div_cancel_left r.2 hb_pos
  intro l hl
  have h := (P.state_props r.1.property).2.2.2.2.1 (r.1.val.2 / r.2) hb_div l hl
  rwa [hdiv_eq] at h

set_option maxHeartbeats 800000 in
/-- Subcase A1 (Equation (C.26)): pairs in `G` with `|u| ≤ Y^0.39` contribute at most
`4 * e + 128 * Y^(9/10)`. -/
private theorem gram_diff_small_u_le (n : P.Memory) (r : ↥P.states × ℕ) (b' e : ℕ)
    (hH : 4 ≤ P.H) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hYbig : 10 ^ 6 ≤ P.Y)
    (G : Finset (↥P.states × (↥P.states × ℕ)))
    (hGdef : G = (P.gramPairs n r).filter fun cr' =>
      cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e)
    (hGe : G.Nonempty)
    (he_pos : 0 < e) (hge_eq : (r.2 / e) * e = r.2)
    (hg_eq_of : ∀ cr' ∈ G, r.2.gcd cr'.2.2 = r.2 / e)
    (hG1sharp : ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (P.Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * (r.2 : ℝ) * rrel P.r r.1.val.1))
    (hC25 : ∀ (U₁ : ℝ), 0 < U₁ →
      ((((G.image fun cr' => cr'.2.1.val.1).filter fun z =>
          |((det r.1.val.1 z / ((r.2 / e : ℕ) : ℤ) : ℤ) : ℝ)| ≤ U₁).card : ℝ) ≤
        2 + 512 * U₁ / (P.Y : ℝ))) :
    let g := r.2 / e
    ((G.filter fun cr' =>
        |((det r.1.val.1 cr'.2.1.val.1 / (g : ℤ) : ℤ) : ℝ)| ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100)).card : ℝ) ≤
      4 * (e : ℝ) + 128 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
  intro g
  set w : Point := r.1.val.1
  set d : ℕ := r.2
  set b : ℕ := r.1.val.2 / d
  have hs : 0 < P.s := by linarith [sc.sRange.1]
  have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
  have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
  have hYbigR : (10 : ℝ) ^ 6 ≤ (P.Y : ℝ) := by exact_mod_cast hYbig
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hw_prim := (P.state_props r.1.property).1
  have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
  set isSmall : Point → Prop := fun z =>
    |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100)
  set G_small := G.filter fun cr' => isSmall cr'.2.1.val.1
  set Zs := (G.image fun cr' => cr'.2.1.val.1).filter isSmall
  have hZs_le2 : Zs.card ≤ 2 := by
    have h1 := hC25 ((P.Y : ℝ) ^ ((39 : ℝ) / 100)) (by positivity)
    have hlt : 512 * (P.Y : ℝ) ^ ((39 : ℝ) / 100) / (P.Y : ℝ) < 1 := by
      rw [div_lt_one hYpos]
      have hpow : (P.Y : ℝ) ^ ((61 : ℝ) / 100) * (P.Y : ℝ) ^ ((39 : ℝ) / 100) = (P.Y : ℝ) := by
        rw [← Real.rpow_add hYpos]; norm_num
      have h512 : (512 : ℝ) < (P.Y : ℝ) ^ ((61 : ℝ) / 100) := by
        have h1000 : (1000 : ℝ) = ((10 : ℝ) ^ 6) ^ ((1 : ℝ) / 2) := by
          rw [show ((10 : ℝ) ^ 6) = (1000 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have h2 : ((10 : ℝ) ^ 6) ^ ((1 : ℝ) / 2) ≤ (P.Y : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hYbigR (by norm_num)
        have h3 : (P.Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (P.Y : ℝ) ^ ((61 : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        linarith
      nlinarith [Real.rpow_pos_of_pos hYpos ((39 : ℝ) / 100)]
    have hlt3 : (Zs.card : ℝ) < 3 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt3)
  let pairOf : ↥P.states × (↥P.states × ℕ) → ℕ × ℕ :=
    fun cr' => (cr'.2.2 / g, (cr'.1.val.2 / cr'.2.2) / e)
  have hmaps_s : ∀ cr' ∈ G_small, cr'.2.1.val.1 ∈ Zs := fun cr' h =>
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp h).1,
      (Finset.mem_filter.mp h).2⟩
  have hfib_s := Finset.sum_fiberwise_of_maps_to hmaps_s (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_s
  have hper_z : ∀ z ∈ Zs, ((G_small.filter fun cr' => cr'.2.1.val.1 = z).card : ℝ) ≤
      2 * (e : ℝ) + 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
    intro z _
    set F := G_small.filter fun cr' => cr'.2.1.val.1 = z
    by_cases hFe : F.Nonempty
    · obtain ⟨cr₁, hcr₁⟩ := hFe
      obtain ⟨hcr₁S, hcr₁z⟩ := Finset.mem_filter.mp hcr₁
      obtain ⟨hcr₁G, hu_sm⟩ := Finset.mem_filter.mp hcr₁S
      have hcr₁G' := hGdef ▸ hcr₁G
      obtain ⟨hcr₁m, hne₁, _, _⟩ := Finset.mem_filter.mp hcr₁G'
      obtain ⟨_, hlr₁, hlr₁'⟩ := P.mem_gramPairs.mp hcr₁m
      have hd₁ := P.diff_shared_data hH hs hlr₁ hlr₁' hne₁
      have hgeq₁ := hg_eq_of cr₁ hcr₁G
      set u : ℤ := det w z / (g : ℤ)
      set j : ℤ := coord w z
      have hu_sm' : |(u : ℝ)| ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100) := by
        dsimp only [isSmall] at hu_sm; rwa [hcr₁z] at hu_sm
      have hu_ne : u ≠ 0 := by have := hd₁.hu_ne; rwa [hcr₁z, hgeq₁] at this
      have hgd_wz : (g : ℤ) ∣ det w z := by have := hd₁.hgd_wz; rwa [hcr₁z, hgeq₁] at this
      have hzs := P.wbox_tau_mem (P.state_props cr₁.2.1.property).2.2.1
      rw [hcr₁z] at hzs
      have htz_eq := (frame_tau_ratio hs hw_prim hws hzs hgd_wz).1
      have hl_mem : u.natAbs ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ := by
        refine Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hu_ne, Nat.le_floor ?_⟩
        have h1 : (u.natAbs : ℝ) ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100) := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; exact hu_sm'
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      have hG1 := hG1sharp u.natAbs hl_mem
      set τz : ℝ := tau P.r z / tau P.r w
      have hτz_sep : (P.Y : ℝ) ^ (-(51 : ℝ) / 100) / (e : ℝ) < |τz - 1| := by
        rw [div_lt_iff₀ he_posR]
        have hd_geR : (d : ℝ) = (e : ℝ) * (g : ℝ) := by
          have : d = e * g := by rw [Nat.mul_comm]; exact hge_eq.symm
          exact_mod_cast this
        have hu_r : (u : ℝ) * ((g : ℝ) * rrel P.r w) = τz - (j : ℝ) := by linarith [htz_eq]
        have hdu : (u.natAbs : ℝ) * (d : ℝ) * rrel P.r w =
            if 0 ≤ u then (e : ℝ) * (τz - (j : ℝ)) else -((e : ℝ) * (τz - (j : ℝ))) := by
          have habs_u : (u.natAbs : ℝ) = if 0 ≤ u then (u : ℝ) else -(u : ℝ) := by
            split_ifs with h0
            · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h0]
            · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (not_le.mp h0), Int.cast_neg]
          rw [habs_u, hd_geR]
          split_ifs
          · linear_combination (e : ℝ) * hu_r
          · linear_combination -(e : ℝ) * hu_r
        have hdist_eq : distInt ((u.natAbs : ℝ) * (d : ℝ) * rrel P.r w) =
            distInt ((e : ℝ) * (τz - 1)) := by
          rw [hdu]
          have hsign : distInt (if 0 ≤ u then (e : ℝ) * (τz - (j : ℝ))
              else -((e : ℝ) * (τz - (j : ℝ)))) = distInt ((e : ℝ) * (τz - (j : ℝ))) := by
            split_ifs
            · rfl
            · exact distInt_neg _
          rw [hsign, show (e : ℝ) * (τz - (j : ℝ)) =
            (e : ℝ) * (τz - 1) + (((e : ℤ) * (1 - j) : ℤ) : ℝ) by push_cast; ring, distInt_add_int]
        have hdist_le : distInt ((e : ℝ) * (τz - 1)) ≤ |τz - 1| * (e : ℝ) := by
          have h := distInt_le_abs_sub_int ((e : ℝ) * (τz - 1)) 0
          simp only [Int.cast_zero, sub_zero, abs_mul, abs_of_pos he_posR] at h; linarith
        linarith [hG1, hdist_eq, hdist_le]
      let Pset := F.image pairOf
      have hpair_inj : Set.InjOn pairOf (F : Set _) := by
        intro a ha b_pt hb heq
        have haF := Finset.mem_filter.mp ha; have hbF := Finset.mem_filter.mp hb
        have haG := (Finset.mem_filter.mp haF.1).1; have hbG := (Finset.mem_filter.mp hbF.1).1
        refine P.diff_shared_inj_zes hH hs (hGdef ▸ haG) (hGdef ▸ hbG) ?_
        dsimp only
        have hfst : a.2.2 / g = b_pt.2.2 / g := congrArg Prod.fst heq
        have hsnd : (a.1.val.2 / a.2.2) / e = (b_pt.1.val.2 / b_pt.2.2) / e := congrArg Prod.snd heq
        refine Prod.ext (haF.2.trans hbF.2.symm) (Prod.ext ?_ hsnd)
        change a.2.2 / d.gcd a.2.2 = b_pt.2.2 / d.gcd b_pt.2.2
        rw [hg_eq_of a haG, hg_eq_of b_pt hbG]; exact hfst
      rw [← Finset.card_image_of_injOn hpair_inj]
      let Eset := Finset.Icc 1 (2 * e)
      have hmaps_e' : ∀ pe ∈ Pset, pe.1 ∈ Eset := by
        intro pe hpe
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hpe
        have hcr'G := (Finset.mem_filter.mp (Finset.mem_filter.mp hcr').1).1
        obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne'
        have h1 := hd'.he_lt_2e'; have h2 := hd'.he'_lt_2e
        have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'
        have hgr : r.2.gcd cr'.2.2 = g := hg_eq_of cr' hcr'G
        rw [he'r, hgr] at h1 h2
        dsimp only [pairOf]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hfib_e' := Finset.sum_fiberwise_of_maps_to hmaps_e' (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_e'
      have hper_e' : ∀ e' ∈ Eset, ((Pset.filter fun pe => pe.1 = e').card : ℝ) ≤
          1 + 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ) := by
        intro e' _
        set Fe' := Pset.filter fun pe => pe.1 = e'
        by_cases hFe' : Fe'.Nonempty
        · obtain ⟨pe₀, hpe₀⟩ := hFe'
          obtain ⟨hpe₀P, hpe₀1⟩ := Finset.mem_filter.mp hpe₀
          obtain ⟨cr₂, hcr₂, hpair₂⟩ := Finset.mem_image.mp hpe₀P
          have hcr₂G := (Finset.mem_filter.mp (Finset.mem_filter.mp hcr₂).1).1
          obtain ⟨hcr₂m, hne₂, _, he₂⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₂G)
          obtain ⟨_, hlr₂, hlr₂'⟩ := P.mem_gramPairs.mp hcr₂m
          have hd₂ := P.diff_shared_data hH hs hlr₂ hlr₂' hne₂
          have he'eq2 : cr₂.2.2 / g = e' := by
            have := congrArg Prod.fst hpair₂; simpa [pairOf, hpe₀1] using this
          have he'_gt : (e : ℝ) < 2 * (e' : ℝ) := by
            have he2r : r.2 / r.2.gcd cr₂.2.2 = e := he₂
            have hg2r : r.2.gcd cr₂.2.2 = g := hg_eq_of cr₂ hcr₂G
            have := hd₂.he_lt_2e'; rw [he2r, hg2r, he'eq2] at this
            exact_mod_cast this
          have he'_posR : (0 : ℝ) < (e' : ℝ) := by linarith
          let Sints : Finset ℤ := Fe'.image fun pe => (pe.2 : ℤ)
          have hS_card : Fe'.card = Sints.card := by
            refine (Finset.card_image_of_injOn fun x hx y hy hxy => ?_).symm
            exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
              (by exact_mod_cast hxy)
          rw [hS_card]
          set c0 : ℝ := τz * (e : ℝ) * (b : ℝ) - (e' : ℝ) * (b' : ℝ)
          set denom : ℝ := (τz - 1) * (e : ℝ) * (e' : ℝ)
          have hdenom_pos : (P.Y : ℝ) ^ (-(51 : ℝ) / 100) * (e' : ℝ) < |denom| := by
            dsimp only [denom]
            rw [abs_mul, abs_mul, abs_of_pos he_posR, abs_of_pos he'_posR]
            have hmul := mul_lt_mul_of_pos_right hτz_sep (mul_pos he_posR he'_posR)
            have hsimp : (P.Y : ℝ) ^ (-(51 : ℝ) / 100) / (e : ℝ) * ((e : ℝ) * (e' : ℝ)) =
                (P.Y : ℝ) ^ (-(51 : ℝ) / 100) * (e' : ℝ) := by field_simp [he_posR.ne']
            linarith
          have hdenom_abs_pos : 0 < |denom| := lt_trans (by positivity) hdenom_pos
          have hS_tight : ∀ sZ ∈ Sints,
              (if 0 ≤ (u : ℝ) / denom then c0 / denom else c0 / denom - 16 * |(u : ℝ)| / |denom|) ≤
                (sZ : ℝ) ∧
              (sZ : ℝ) ≤
                (if 0 ≤ (u : ℝ) / denom then c0 / denom + 16 * |(u : ℝ)| / |denom| else c0 / denom) := by
            intro sZ hsZ
            obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp hsZ
            obtain ⟨hpeP, hpe1⟩ := Finset.mem_filter.mp hpe
            obtain ⟨cr', hcr', hpe_eq⟩ := Finset.mem_image.mp hpeP
            obtain ⟨hcr'S, hcr'z⟩ := Finset.mem_filter.mp hcr'
            have hcr'G := (Finset.mem_filter.mp hcr'S).1
            obtain ⟨hcr'm, hne', hb'e, he'e⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
            obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
            have hd' := P.diff_shared_data hH hs hlr hlr' hne'
            have hgeq' := hg_eq_of cr' hcr'G
            have he'eq' : cr'.2.2 / g = e' := by
              have := congrArg Prod.fst hpe_eq; simpa [pairOf, hpe1] using this
            have hseq' : (cr'.1.val.2 / cr'.2.2) / e = pe.2 := by
              have := congrArg Prod.snd hpe_eq; simpa [pairOf] using this
            have hC21 := hd'.hC21
            have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'e
            have hgr : r.2.gcd cr'.2.2 = g := hgeq'
            rw [hcr'z, he'r, hgr, he'eq', hseq', hb'e] at hC21
            have hvs := P.wbox_tau_mem (P.state_props cr'.1.property).2.2.1
            have htv_eq := (frame_tau_ratio hs hw_prim hws hvs (hgeq' ▸ hd'.hgd_wv)).1
            have htv_bd := (frame_tau_ratio hs hw_prim hws hvs (hgeq' ▸ hd'.hgd_wv)).2
            have htv0 : 0 ≤ tau P.r cr'.1.val.1 / tau P.r w := by linarith [htv_bd.1, htv_eq]
            have htv16 : tau P.r cr'.1.val.1 / tau P.r w ≤ 16 := by linarith [htv_bd.2, htv_eq]
            have hne_d : denom ≠ 0 := abs_pos.mp hdenom_abs_pos
            have hpe_eq' : (pe.2 : ℝ) =
                c0 / denom + ((u : ℝ) / denom) * (tau P.r cr'.1.val.1 / tau P.r w) := by
              have hmul : (pe.2 : ℝ) * denom = c0 + (u : ℝ) * (tau P.r cr'.1.val.1 / tau P.r w) := by
                dsimp only [denom, c0, τz, u, b, w, d] at *
                linarith only [hC21]
              apply mul_right_cancel₀ hne_d
              rw [add_mul, div_mul_cancel₀ _ hne_d, mul_right_comm, div_mul_cancel₀ _ hne_d]
              exact hmul
            have hdiv_abs : |(u : ℝ) / denom| = |(u : ℝ)| / |denom| := abs_div _ _
            have hq_nn : 0 ≤ |(u : ℝ)| / |denom| := div_nonneg (abs_nonneg _) hdenom_abs_pos.le
            have h16_eq : (|(u : ℝ)| / |denom|) * 16 = 16 * |(u : ℝ)| / |denom| := by ring
            have hmul0 : 0 ≤ (|(u : ℝ)| / |denom|) * (tau P.r cr'.1.val.1 / tau P.r w) :=
              mul_nonneg hq_nn htv0
            have hmul16 : (|(u : ℝ)| / |denom|) * (tau P.r cr'.1.val.1 / tau P.r w) ≤
                16 * |(u : ℝ)| / |denom| := by
              have := mul_le_mul_of_nonneg_left htv16 hq_nn
              linarith only [this, h16_eq]
            push_cast
            split_ifs with hsign
            · have h1 : (u : ℝ) / denom = |(u : ℝ)| / |denom| := by
                rw [← hdiv_abs, abs_of_nonneg hsign]
              rw [hpe_eq', h1]
              constructor <;> linarith only [hmul0, hmul16]
            · push Not at hsign
              have h1 : (u : ℝ) / denom = -(|(u : ℝ)| / |denom|) := by
                have := abs_of_neg hsign; rw [hdiv_abs] at this; linarith only [this]
              rw [hpe_eq', h1]
              constructor <;> linarith only [hmul0, hmul16]
          have hint := card_real_interval_le Sints hS_tight
          have hwidth : max 0
              ((if 0 ≤ (u : ℝ) / denom then c0 / denom + 16 * |(u : ℝ)| / |denom| else c0 / denom) -
               (if 0 ≤ (u : ℝ) / denom then c0 / denom else c0 / denom - 16 * |(u : ℝ)| / |denom|)) =
              16 * |(u : ℝ)| / |denom| := by
            split_ifs <;> simp [max_eq_right (by positivity : (0 : ℝ) ≤ 16 * |(u : ℝ)| / |denom|)]
          rw [hwidth] at hint
          have hden_lo : (P.Y : ℝ) ^ (-(51 : ℝ) / 100) * ((e : ℝ) / 2) ≤ |denom| :=
            (mul_le_mul_of_nonneg_left (by linarith : (e : ℝ) / 2 ≤ (e' : ℝ)) (by positivity)).trans
              hdenom_pos.le
          have hbound_w : 16 * |(u : ℝ)| / |denom| ≤ 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ) := by
            calc 16 * |(u : ℝ)| / |denom|
                ≤ 16 * (P.Y : ℝ) ^ ((39 : ℝ) / 100) /
                    ((P.Y : ℝ) ^ (-(51 : ℝ) / 100) * ((e : ℝ) / 2)) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hu_sm' (by norm_num))
                    (by positivity) hden_lo
              _ = 32 * ((P.Y : ℝ) ^ ((39 : ℝ) / 100) / (P.Y : ℝ) ^ (-(51 : ℝ) / 100)) / (e : ℝ) := by
                  field_simp [he_posR.ne']; ring
              _ = 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ) := by
                  rw [← Real.rpow_sub hYpos]; norm_num
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hFe', Finset.card_empty, Nat.cast_zero]; positivity
      have hP_le : (Pset.card : ℝ) ≤ (Eset.card : ℝ) * (1 + 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) := by
        rw [← hfib_e', Nat.cast_sum]
        calc ∑ e' ∈ Eset, ((Pset.filter fun pe => pe.1 = e').card : ℝ)
            ≤ ∑ _e' ∈ Eset, (1 + 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) :=
              Finset.sum_le_sum hper_e'
          _ = (Eset.card : ℝ) * (1 + 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hE_card : (Eset.card : ℝ) = 2 * (e : ℝ) := by
        dsimp only [Eset]; rw [Nat.card_Icc]; push_cast; ring
      rw [hE_card] at hP_le
      have hsimp : 2 * (e : ℝ) * (1 + 32 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) =
          2 * (e : ℝ) + 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
        field_simp [he_posR.ne']; ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, Nat.cast_zero]; positivity
  rw [← hfib_s, Nat.cast_sum]
  calc ∑ z ∈ Zs, ((G_small.filter fun cr' => cr'.2.1.val.1 = z).card : ℝ)
      ≤ ∑ _z ∈ Zs, (2 * (e : ℝ) + 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10)) := Finset.sum_le_sum hper_z
    _ = (Zs.card : ℝ) * (2 * (e : ℝ) + 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * (e : ℝ) + 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hZs_le2) (by positivity)
    _ = 4 * (e : ℝ) + 128 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by ring

set_option maxHeartbeats 800000 in
/-- Per-position fiber bound in Section C.5 for `|u| > Y^0.39`. -/
private theorem gram_diff_large_u_per_z (n : P.Memory) (r : ↥P.states × ℕ) (b' e : ℕ) (z : Point)
    (hH : 4 ≤ P.H) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (G : Finset (↥P.states × (↥P.states × ℕ)))
    (hGdef : G = (P.gramPairs n r).filter fun cr' =>
      cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e)
    (he_pos : 0 < e) (hb'_pos : 1 ≤ b') (hb'_sqf : Squarefree b')
    (hg_eq_of : ∀ cr' ∈ G, r.2.gcd cr'.2.2 = r.2 / e) :
    let g := r.2 / e
    let u := det r.1.val.1 z / (g : ℤ)
    let j := coord r.1.val.1 z
    let mz := Int.gcd u (j - 1)
    ((G.filter fun cr' => cr'.2.1.val.1 = z).card : ℝ) ≤
      1 + 2 * (e : ℝ) + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|) +
        8 * (P.Y : ℝ) * ((Nat.gcd (r.1.val.2 / r.2) b' : ℕ) : ℝ) / |(u : ℝ)| := by
  intro g u j mz
  set w := r.1.val.1; set d := r.2; set b := r.1.val.2 / d
  have hs : 0 < P.s := by linarith [sc.sRange.1]
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  set F := G.filter fun cr' => cr'.2.1.val.1 = z
  by_cases hFe : F.Nonempty
  · obtain ⟨cr₁, hcr₁⟩ := hFe
    obtain ⟨hcr₁G, hcr₁z⟩ := Finset.mem_filter.mp hcr₁
    obtain ⟨hcr₁m, hne₁, hb'₁, he₁⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₁G)
    obtain ⟨_, hlr₁, hlr₁'⟩ := P.mem_gramPairs.mp hcr₁m
    have hd₁ := P.diff_shared_data hH hs hlr₁ hlr₁' hne₁
    have hgeq₁ := hg_eq_of cr₁ hcr₁G
    have hu_ne : u ≠ 0 := by have := hd₁.hu_ne; rwa [hcr₁z, hgeq₁] at this
    have hgcd_ju : Int.gcd j u = 1 := by have := hd₁.hgcd_ju; rwa [hcr₁z, hgeq₁] at this
    have hu_abs_pos : 0 < u.natAbs := Int.natAbs_pos.mpr hu_ne
    have hu_abs_posR : (0 : ℝ) < |(u : ℝ)| := abs_pos.mpr (by exact_mod_cast hu_ne)
    have hmz_dvd_u : mz ∣ u.natAbs := Nat.gcd_dvd_left _ _
    have hmz_pos : 1 ≤ mz := Nat.pos_of_ne_zero fun h => by
      rw [h] at hmz_dvd_u; exact hu_abs_pos.ne' (zero_dvd_iff.mp hmz_dvd_u)
    have hmz_posR : (0 : ℝ) < (mz : ℝ) := by exact_mod_cast hmz_pos
    let h := Nat.gcd b' mz
    have hh_pos : 1 ≤ h := Nat.gcd_pos_of_pos_left mz hb'_pos
    have hmz_cong : ∀ cr' ∈ F, ((mz : ℤ) ∣ ((cr'.2.2 / g : ℕ) : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ)) ∧
        Nat.Coprime u.natAbs (e * (cr'.2.2 / g)) := by
      intro cr' hcr'
      obtain ⟨hcr'G, hcr'z⟩ := Finset.mem_filter.mp hcr'
      obtain ⟨hcr'm, hne', hb'e, he'⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
      have hd' := P.diff_shared_data hH hs hlr hlr' hne'
      have hgeq' := hg_eq_of cr' hcr'G
      have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'
      have hgr : r.2.gcd cr'.2.2 = g := hgeq'
      have hC20 := hd'.hC20
      rw [hcr'z, he'r, hgr, hb'e] at hC20
      set e' := cr'.2.2 / g; set s := (cr'.1.val.2 / cr'.2.2) / e
      have hcop_u_ee' : Nat.Coprime u.natAbs (e * e') := by
        rw [Nat.coprime_mul_iff_right]
        constructor
        · refine Nat.coprime_of_dvd fun p hp hpu hpe => ?_
          have hpZ : (p : ℤ) ∣ u := Int.ofNat_dvd_left.mpr hpu
          have hpeZ : (p : ℤ) ∣ (e : ℤ) := Int.ofNat_dvd.mpr hpe
          have hdvd_eb' : (p : ℤ) ∣ (e' : ℤ) * (b' : ℤ) := by
            have : (e' : ℤ) * (b' : ℤ) = u * coord w cr'.1.val.1 -
                (j - 1) * (e : ℤ) * (e' : ℤ) * (s : ℤ) + j * (e : ℤ) * (b : ℤ) := by linarith [hC20]
            rw [this]
            exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hpZ _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpeZ _) _) _))
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpeZ _) _)
          have hcop_e_e'b' : Nat.Coprime e (e' * b') := by
            have h1 := hd'.hcop_ee'; have h2 := hd'.hcop_eb'
            rw [he'r, hgr] at h1; rw [he'r, hb'e] at h2; exact h1.mul_right h2
          exact hp.not_dvd_one (hcop_e_e'b' ▸ Nat.dvd_gcd hpe (Int.ofNat_dvd.mp (by exact_mod_cast hdvd_eb')))
        · refine Nat.coprime_of_dvd fun p hp hpu hpe' => ?_
          have hpZ : (p : ℤ) ∣ u := Int.ofNat_dvd_left.mpr hpu
          have hpe'Z : (p : ℤ) ∣ (e' : ℤ) := Int.ofNat_dvd.mpr hpe'
          have hdvd_jeb : (p : ℤ) ∣ j * ((e : ℤ) * (b : ℤ)) := by
            have : j * ((e : ℤ) * (b : ℤ)) =
                (j - 1) * (e : ℤ) * (e' : ℤ) * (s : ℤ) + (e' : ℤ) * (b' : ℤ) -
                  u * coord w cr'.1.val.1 := by linarith [hC20]
            rw [this]
            exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpe'Z _) _)
              (dvd_mul_of_dvd_left hpe'Z _)) (dvd_mul_of_dvd_left hpZ _)
          have hcop_e'_eb : Nat.Coprime e' (e * b) := by
            have h1 := hd'.hcop_ee'.symm; have h2 := hd'.hcop_e'b
            rw [he'r, hgr] at h1; rw [hgr] at h2; exact h1.mul_right h2
          have hp_ndvd_eb : ¬ ((p : ℤ) ∣ (e : ℤ) * (b : ℤ)) := fun h =>
            hp.not_dvd_one (hcop_e'_eb ▸ Nat.dvd_gcd hpe' (Int.ofNat_dvd.mp (by exact_mod_cast h)))
          have hp_dvd_j : (p : ℤ) ∣ j :=
            ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd_jeb).resolve_right hp_ndvd_eb
          have hp_gcd : p ∣ Int.gcd j u := Int.dvd_gcd hp_dvd_j hpZ
          rw [hgcd_ju] at hp_gcd; exact hp.not_dvd_one hp_gcd
      have hmz_u : (mz : ℤ) ∣ u := Int.gcd_dvd_left u (j - 1)
      have hmz_j1 : (mz : ℤ) ∣ j - 1 := Int.gcd_dvd_right u (j - 1)
      have hmz_diff : (mz : ℤ) ∣ (e' : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ) := by
        have : (e' : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ) =
            u * coord w cr'.1.val.1 - (j - 1) * (e : ℤ) * (e' : ℤ) * (s : ℤ) +
              (j - 1) * ((e : ℤ) * (b : ℤ)) := by linarith [hC20]
        rw [this]
        exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hmz_u _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hmz_j1 _) _) _))
          (dvd_mul_of_dvd_left hmz_j1 _)
      exact ⟨hmz_diff, hcop_u_ee'⟩
    have hh_le_bb' : h ≤ Nat.gcd b b' := by
      have hh_dvd_b' : h ∣ b' := Nat.gcd_dvd_left b' mz
      have hh_dvd_eb : h ∣ e * b := by
        have h1 := (hmz_cong cr₁ hcr₁).1
        have h2 : (h : ℤ) ∣ ((cr₁.2.2 / g : ℕ) : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ) :=
          (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right b' mz)).trans h1
        have h3 : (h : ℤ) ∣ ((cr₁.2.2 / g : ℕ) : ℤ) * (b' : ℤ) :=
          dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hh_dvd_b') _
        exact Int.ofNat_dvd.mp (by exact_mod_cast (by simpa using dvd_sub h3 h2 : (h : ℤ) ∣ (e : ℤ) * (b : ℤ)))
      have hcop_eh : Nat.Coprime e h := by
        have h1 := hd₁.hcop_eb'
        have he1r : r.2 / r.2.gcd cr₁.2.2 = e := he₁
        rw [he1r, hb'₁] at h1; exact h1.coprime_dvd_right hh_dvd_b'
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right b hb'_pos)
        (Nat.dvd_gcd (hcop_eh.symm.dvd_of_dvd_mul_left hh_dvd_eb) hh_dvd_b')
    let pairOf : ↥P.states × (↥P.states × ℕ) → ℕ × ℕ :=
      fun cr' => (cr'.2.2 / g, (cr'.1.val.2 / cr'.2.2) / e)
    have hpair_inj : Set.InjOn pairOf (F : Set _) := by
      intro a ha b_pt hb heq
      have haF := Finset.mem_filter.mp ha; have hbF := Finset.mem_filter.mp hb
      refine P.diff_shared_inj_zes hH hs (hGdef ▸ haF.1) (hGdef ▸ hbF.1) ?_
      dsimp only
      have hfst : a.2.2 / g = b_pt.2.2 / g := congrArg Prod.fst heq
      have hsnd : (a.1.val.2 / a.2.2) / e = (b_pt.1.val.2 / b_pt.2.2) / e := congrArg Prod.snd heq
      refine Prod.ext (haF.2.trans hbF.2.symm) (Prod.ext ?_ hsnd)
      change a.2.2 / d.gcd a.2.2 = b_pt.2.2 / d.gcd b_pt.2.2
      rw [hg_eq_of a haF.1, hg_eq_of b_pt hbF.1]; exact hfst
    let Pset := F.image pairOf
    rw [← Finset.card_image_of_injOn hpair_inj]
    -- Bound #(e') via congruence mod mz / h
    let Evals : Finset ℤ := (Pset.image Prod.fst).image Nat.cast
    have hE_card : ((Pset.image Prod.fst).card : ℝ) ≤ 1 + 2 * (e : ℝ) * (h : ℝ) / (mz : ℝ) := by
      rw [← Finset.card_image_of_injective (Pset.image Prod.fst) (Nat.cast_injective (R := ℤ))]
      have hq_pos : 1 ≤ mz / h := Nat.div_pos (Nat.le_of_dvd hmz_pos (Nat.gcd_dvd_right b' mz)) hh_pos
      have hcc := card_Icc_cong_le (a := 0) (b := 2 * (e : ℤ)) (q := mz / h) hq_pos Evals ?_ ?_
      · have hdiv : ((mz / h : ℕ) : ℝ) = (mz : ℝ) / (h : ℝ) :=
          Nat.cast_div (Nat.gcd_dvd_right b' mz) (by exact_mod_cast (by omega : h ≠ 0))
        have hcast : ((2 * (e : ℤ) : ℤ) : ℝ) = 2 * (e : ℝ) := by push_cast; ring
        rw [hcast, Int.cast_zero, sub_zero, max_eq_right (by positivity), hdiv, div_div_eq_mul_div] at hcc
        exact hcc
      · intro x hx
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hpe
        have hcr'G := (Finset.mem_filter.mp hcr').1
        obtain ⟨hcr'm, hne', _, he'e⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne'
        have he'r : r.2 / r.2.gcd cr'.2.2 = e := he'e
        have hgr : r.2.gcd cr'.2.2 = g := hg_eq_of cr' hcr'G
        have hlt := hd'.he'_lt_2e; rw [he'r, hgr] at hlt
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast hlt.le⟩
      · intro x hx y hy
        obtain ⟨e₁, he₁', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨pe₁, hpe₁, rfl⟩ := Finset.mem_image.mp he₁'
        obtain ⟨cr₁', hcr₁', rfl⟩ := Finset.mem_image.mp hpe₁
        obtain ⟨e₂, he₂', rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨pe₂, hpe₂, rfl⟩ := Finset.mem_image.mp he₂'
        obtain ⟨cr₂', hcr₂', rfl⟩ := Finset.mem_image.mp hpe₂
        have hd1 := (hmz_cong cr₁' hcr₁').1; have hd2 := (hmz_cong cr₂' hcr₂').1
        have hdiff : (mz : ℤ) ∣ (((cr₁'.2.2 / g : ℕ) : ℤ) - ((cr₂'.2.2 / g : ℕ) : ℤ)) * (b' : ℤ) := by
          have : (((cr₁'.2.2 / g : ℕ) : ℤ) - ((cr₂'.2.2 / g : ℕ) : ℤ)) * (b' : ℤ) =
              ((cr₁'.2.2 / g : ℕ) : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ) -
                (((cr₂'.2.2 / g : ℕ) : ℤ) * (b' : ℤ) - (e : ℤ) * (b : ℤ)) := by ring
          rw [this]; exact dvd_sub hd1 hd2
        have hmzeq : (mz : ℤ) = (h : ℤ) * ((mz / h : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right b' mz)).symm
        have hb'eq : (b' : ℤ) = (h : ℤ) * ((b' / h : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left b' mz)).symm
        rw [hmzeq, hb'eq] at hdiff
        obtain ⟨k, hk⟩ := hdiff
        have hdiff' : ((mz / h : ℕ) : ℤ) ∣
            (((cr₁'.2.2 / g : ℕ) : ℤ) - ((cr₂'.2.2 / g : ℕ) : ℤ)) * ((b' / h : ℕ) : ℤ) :=
          ⟨k, mul_left_cancel₀ (by exact_mod_cast (by omega : h ≠ 0) : (h : ℤ) ≠ 0)
            (by linear_combination hk)⟩
        have hcop_mh : IsCoprime ((mz / h : ℕ) : ℤ) ((b' / h : ℕ) : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          exact_mod_cast (Nat.coprime_div_gcd_div_gcd hh_pos).symm
        exact hcop_mh.dvd_of_dvd_mul_right hdiff'
    -- Bound #(s) for each fixed e' via congruence mod |u| / mz
    have hS_per_e' : ∀ e' ∈ Pset.image Prod.fst,
        ((Pset.filter fun pe => pe.1 = e').card : ℝ) ≤
          1 + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|) := by
      intro e' _
      let Fe' := Pset.filter fun pe => pe.1 = e'
      let Svals : Finset ℤ := Fe'.image fun pe => (pe.2 : ℤ)
      have hS_eq : Fe'.card = Svals.card := by
        refine (Finset.card_image_of_injOn fun x hx y hy hxy => ?_).symm
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          (by exact_mod_cast hxy)
      rw [hS_eq]
      have hq_pos : 1 ≤ u.natAbs / mz :=
        Nat.div_pos (Nat.le_of_dvd hu_abs_pos hmz_dvd_u) hmz_pos
      have hcc := card_Icc_cong_le (a := 0) (b := ((4 * P.Y / e : ℕ) : ℤ)) (q := u.natAbs / mz)
        hq_pos Svals ?_ ?_
      · have hdiv : ((u.natAbs / mz : ℕ) : ℝ) = |(u : ℝ)| / (mz : ℝ) := by
          rw [Nat.cast_div hmz_dvd_u hmz_posR.ne', ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h4Ye : ((4 * P.Y / e : ℕ) : ℝ) ≤ 4 * (P.Y : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_posR]; exact_mod_cast Nat.div_mul_le_self (4 * P.Y) e
        simp only [Int.cast_natCast, Int.cast_zero, sub_zero, max_eq_right (Nat.cast_nonneg _)] at hcc
        rw [hdiv, div_div_eq_mul_div] at hcc
        have hstep : ((4 * P.Y / e : ℕ) : ℝ) * (mz : ℝ) / |(u : ℝ)| ≤
            4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|) := by
          calc ((4 * P.Y / e : ℕ) : ℝ) * (mz : ℝ) / |(u : ℝ)|
              ≤ (4 * (P.Y : ℝ) / (e : ℝ)) * (mz : ℝ) / |(u : ℝ)| := by gcongr
            _ = 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|) := by
                field_simp [he_posR.ne', hu_abs_posR.ne']
        linarith
      · intro sZ hsZ
        obtain ⟨pe, hpe, rfl⟩ := Finset.mem_image.mp hsZ
        obtain ⟨hpeP, _⟩ := Finset.mem_filter.mp hpe
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hpeP
        have hcr'G := (Finset.mem_filter.mp hcr').1
        obtain ⟨hcr'm, hne', _, he'e⟩ := Finset.mem_filter.mp (hGdef ▸ hcr'G)
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hd' := P.diff_shared_data hH hs hlr hlr' hne'
        have hes := hd'.hes_le; rw [show r.2 / r.2.gcd cr'.2.2 = e from he'e] at hes
        have hes' : (pairOf cr').2 * e ≤ 4 * P.Y := by
          dsimp only [pairOf]; rw [Nat.mul_comm]; exact hes
        exact ⟨Int.natCast_nonneg _, by exact_mod_cast (Nat.le_div_iff_mul_le he_pos).mpr hes'⟩
      · intro s₁ hs₁ s₂ hs₂
        obtain ⟨pe₁, hpe₁, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨hpe₁P, hpe₁1⟩ := Finset.mem_filter.mp hpe₁
        obtain ⟨cr₁', hcr₁', hpe₁eq⟩ := Finset.mem_image.mp hpe₁P
        obtain ⟨pe₂, hpe₂, rfl⟩ := Finset.mem_image.mp hs₂
        obtain ⟨hpe₂P, hpe₂1⟩ := Finset.mem_filter.mp hpe₂
        obtain ⟨cr₂', hcr₂', hpe₂eq⟩ := Finset.mem_image.mp hpe₂P
        obtain ⟨hcr₁'G, h1z⟩ := Finset.mem_filter.mp hcr₁'
        obtain ⟨hcr₂'G, h2z⟩ := Finset.mem_filter.mp hcr₂'
        obtain ⟨h1m, h1ne, h1b', h1e⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₁'G)
        obtain ⟨h2m, h2ne, h2b', h2e⟩ := Finset.mem_filter.mp (hGdef ▸ hcr₂'G)
        have hd1 := P.diff_shared_data hH hs (P.mem_gramPairs.mp h1m).2.1 (P.mem_gramPairs.mp h1m).2.2 h1ne
        have hd2 := P.diff_shared_data hH hs (P.mem_gramPairs.mp h2m).2.1 (P.mem_gramPairs.mp h2m).2.2 h2ne
        have he'1 : cr₁'.2.2 / g = e' := by have := congrArg Prod.fst hpe₁eq; simpa [pairOf, hpe₁1] using this
        have he'2 : cr₂'.2.2 / g = e' := by have := congrArg Prod.fst hpe₂eq; simpa [pairOf, hpe₂1] using this
        have hs1 : (cr₁'.1.val.2 / cr₁'.2.2) / e = pe₁.2 := by
          have := congrArg Prod.snd hpe₁eq; simpa [pairOf] using this
        have hs2 : (cr₂'.1.val.2 / cr₂'.2.2) / e = pe₂.2 := by
          have := congrArg Prod.snd hpe₂eq; simpa [pairOf] using this
        have hC20_1 := hd1.hC20; have hC20_2 := hd2.hC20
        have h1er : r.2 / r.2.gcd cr₁'.2.2 = e := h1e
        have h1gr : r.2.gcd cr₁'.2.2 = g := hg_eq_of cr₁' hcr₁'G
        have h2er : r.2 / r.2.gcd cr₂'.2.2 = e := h2e
        have h2gr : r.2.gcd cr₂'.2.2 = g := hg_eq_of cr₂' hcr₂'G
        rw [h1z, h1er, h1gr, he'1, hs1, h1b'] at hC20_1
        rw [h2z, h2er, h2gr, he'2, hs2, h2b'] at hC20_2
        have hu_dvd : (u.natAbs : ℤ) ∣
            (j - 1) * (e : ℤ) * (e' : ℤ) * ((pe₁.2 : ℤ) - (pe₂.2 : ℤ)) := by
          have hsub : (j - 1) * (e : ℤ) * (e' : ℤ) * ((pe₁.2 : ℤ) - (pe₂.2 : ℤ)) =
              u * (coord w cr₁'.1.val.1 - coord w cr₂'.1.val.1) := by
            dsimp only [u, j, w]; linear_combination hC20_2 - hC20_1
          rw [hsub]; exact dvd_mul_of_dvd_left (Int.natAbs_dvd.mpr dvd_rfl) _
        have hcop_u_ee' : Nat.Coprime u.natAbs (e * e') := by
          have := (hmz_cong cr₁' hcr₁').2; rwa [he'1] at this
        have hu_eq : (u.natAbs : ℤ) = (mz : ℤ) * ((u.natAbs / mz : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hmz_dvd_u).symm
        obtain ⟨j', hj'⟩ := Int.gcd_dvd_right u (j - 1)
        change j - 1 = (mz : ℤ) * j' at hj'
        rw [hu_eq, hj'] at hu_dvd
        obtain ⟨k, hk⟩ := hu_dvd
        have hdvd' : ((u.natAbs / mz : ℕ) : ℤ) ∣
            (j' * ((e : ℤ) * (e' : ℤ))) * ((pe₁.2 : ℤ) - (pe₂.2 : ℤ)) :=
          ⟨k, mul_left_cancel₀ (by exact_mod_cast (by omega : mz ≠ 0) : (mz : ℤ) ≠ 0)
            (by linear_combination hk)⟩
        have hcop1 : IsCoprime ((u.natAbs / mz : ℕ) : ℤ) j' := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hcop_nat := Nat.coprime_div_gcd_div_gcd hmz_pos (m := u.natAbs) (n := (j - 1).natAbs)
          have hgj : (j - 1).natAbs / mz = j'.natAbs := by
            have h1 : (j - 1).natAbs = mz * j'.natAbs := by rw [hj', Int.natAbs_mul, Int.natAbs_natCast]
            rw [h1, Nat.mul_div_cancel_left _ hmz_pos]
          have hgc : Nat.gcd u.natAbs (j - 1).natAbs = mz := rfl
          rw [hgc, hgj] at hcop_nat
          unfold Int.gcd
          rw [Int.natAbs_natCast]
          exact hcop_nat
        have hcop2 : IsCoprime ((u.natAbs / mz : ℕ) : ℤ) ((e : ℤ) * (e' : ℤ)) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hc : Nat.Coprime (u.natAbs / mz) (e * e') :=
            hcop_u_ee'.coprime_dvd_left (Nat.div_dvd_of_dvd hmz_dvd_u)
          rw [← Int.natCast_mul, Int.gcd_natCast_natCast]; exact hc
        exact (hcop1.mul_right hcop2).dvd_of_dvd_mul_left hdvd'
    have hfib_p := Finset.sum_fiberwise_of_maps_to
      (g := Prod.fst) (s := Pset) (t := Pset.image Prod.fst)
      (fun pe h => Finset.mem_image_of_mem _ h) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_p
    have hP_le : (Pset.card : ℝ) ≤
        (1 + 2 * (e : ℝ) * (h : ℝ) / (mz : ℝ)) *
          (1 + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|)) := by
      rw [← hfib_p, Nat.cast_sum]
      calc ∑ e' ∈ Pset.image Prod.fst, ((Pset.filter fun pe => pe.1 = e').card : ℝ)
          ≤ ∑ _e' ∈ Pset.image Prod.fst, (1 + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|)) :=
            Finset.sum_le_sum hS_per_e'
        _ = ((Pset.image Prod.fst).card : ℝ) *
              (1 + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hE_card (by positivity)
    have hh_le_mz : (h : ℝ) ≤ (mz : ℝ) := by
      exact_mod_cast Nat.le_of_dvd hmz_pos (Nat.gcd_dvd_right b' mz)
    have hh_le_bb'R : (h : ℝ) ≤ ((Nat.gcd b b' : ℕ) : ℝ) := by exact_mod_cast hh_le_bb'
    have hexp : (1 + 2 * (e : ℝ) * (h : ℝ) / (mz : ℝ)) *
        (1 + 4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|)) =
        1 + 2 * (e : ℝ) * ((h : ℝ) / (mz : ℝ)) +
          4 * (P.Y : ℝ) * (mz : ℝ) / ((e : ℝ) * |(u : ℝ)|) +
          8 * (P.Y : ℝ) * (h : ℝ) / |(u : ℝ)| := by
      field_simp [hmz_posR.ne', he_posR.ne', hu_abs_posR.ne']; ring
    have hdiv1 : (h : ℝ) / (mz : ℝ) ≤ 1 := (div_le_one hmz_posR).mpr hh_le_mz
    have h1 : 2 * (e : ℝ) * ((h : ℝ) / (mz : ℝ)) ≤ 2 * (e : ℝ) := by nlinarith
    have h2 : 8 * (P.Y : ℝ) * (h : ℝ) / |(u : ℝ)| ≤
        8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) / |(u : ℝ)| := by gcongr
    linarith [hP_le, hexp, h1, h2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, Nat.cast_zero]; positivity

/-- Equation (C.27): for `|u| > e * Y^0.85`, `gcd(u, j - 1) / |u| ≤ 16 * Y^(-1/10)`. -/
private theorem gram_diff_C27 {w z : Point} {d e g : ℕ}
    (hs : 0 < P.s) (hY1 : 1 ≤ P.Y) (he_pos : 0 < e) (hge_eq : g * e = d)
    (hw_prim : Int.gcd w.1 w.2 = 1)
    (hws : P.s * tau P.r w ∈ Set.Icc (1 : ℝ) 16)
    (hzs : P.s * tau P.r z ∈ Set.Icc (1 : ℝ) 16)
    (hgd_wz : (g : ℤ) ∣ det w z)
    (hgt : (e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100) < |((det w z / (g : ℤ) : ℤ) : ℝ)|)
    (hG1sharp : ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (P.Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * (d : ℝ) * rrel P.r w)) :
    (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
      |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ 16 * (P.Y : ℝ) ^ (-(1 : ℝ) / 10) := by
  set u := det w z / (g : ℤ); set j := coord w z; set mz := Int.gcd u (j - 1)
  have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hY1
  have hY1R : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hY1
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hu_pos : (0 : ℝ) < |(u : ℝ)| := lt_trans (by positivity) hgt
  have hu_ne : u ≠ 0 := by intro h0; simp [h0] at hu_pos
  have hmz_dvd : mz ∣ u.natAbs := Nat.gcd_dvd_left _ _
  have hmz_pos : 1 ≤ mz := Nat.pos_of_ne_zero fun h => by
    rw [h] at hmz_dvd; exact (Int.natAbs_pos.mpr hu_ne).ne' (zero_dvd_iff.mp hmz_dvd)
  have hmz_posR : (0 : ℝ) < (mz : ℝ) := by exact_mod_cast hmz_pos
  set l : ℕ := u.natAbs / mz
  have hl_pos : 1 ≤ l := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hu_ne) hmz_dvd) hmz_pos
  have hl_eq : (l : ℝ) * (mz : ℝ) = |(u : ℝ)| := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hmz_dvd, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  by_cases hl_big : (P.Y : ℝ) ^ ((1 : ℝ) / 10) < (l : ℝ)
  · rw [div_le_iff₀ hu_pos]
    have hinv : (P.Y : ℝ) ^ (-(1 : ℝ) / 10) * (P.Y : ℝ) ^ ((1 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hYpos]; norm_num
    have h1 : (mz : ℝ) ≤ (P.Y : ℝ) ^ (-(1 : ℝ) / 10) * |(u : ℝ)| := by
      rw [← hl_eq]
      have := mul_le_mul_of_nonneg_left hl_big.le (Real.rpow_pos_of_pos hYpos (-(1 : ℝ) / 10)).le
      nlinarith
    nlinarith [Real.rpow_pos_of_pos hYpos (-(1 : ℝ) / 10)]
  · push Not at hl_big
    have hl_mem : l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hl_pos, Nat.le_floor
        (hl_big.trans (Real.rpow_le_rpow_of_exponent_le hY1R (by norm_num)))⟩
    have hG1 := hG1sharp l hl_mem
    have htz_eq := (frame_tau_ratio hs hw_prim hws hzs hgd_wz).1
    have htz_bd := (frame_tau_ratio hs hw_prim hws hzs hgd_wz).2
    set τz : ℝ := tau P.r z / tau P.r w
    have hτz_le16 : |τz - 1| ≤ 16 := by
      rw [abs_le]; constructor <;> linarith [htz_bd.1, htz_bd.2, htz_eq]
    obtain ⟨k_int, hk_int⟩ := Int.gcd_dvd_right u (j - 1)
    change j - 1 = (mz : ℤ) * k_int at hk_int
    have hld_eq : (l : ℝ) * (d : ℝ) * rrel P.r w =
        if 0 ≤ u then (e : ℝ) * (τz - 1) / (mz : ℝ) + (((-(e : ℤ) * k_int : ℤ)) : ℝ)
        else -((e : ℝ) * (τz - 1) / (mz : ℝ)) + (((e : ℤ) * k_int : ℤ) : ℝ) := by
      have hd_geR : (d : ℝ) = (e : ℝ) * (g : ℝ) := by
        have : d = e * g := by rw [Nat.mul_comm]; exact hge_eq.symm
        exact_mod_cast this
      have hu_r : (u : ℝ) * ((g : ℝ) * rrel P.r w) = τz - (j : ℝ) := by linarith [htz_eq]
      have hj1R : (j : ℝ) - 1 = (mz : ℝ) * (k_int : ℝ) := by exact_mod_cast hk_int
      have hl_r : (l : ℝ) = (if 0 ≤ u then (u : ℝ) else -(u : ℝ)) / (mz : ℝ) := by
        rw [eq_div_iff hmz_posR.ne', hl_eq]
        split_ifs with h0
        · exact abs_of_nonneg (by exact_mod_cast h0)
        · exact abs_of_neg (by exact_mod_cast not_le.mp h0)
      rw [hl_r, hd_geR]
      split_ifs <;> push_cast
      · apply mul_right_cancel₀ hmz_posR.ne'
        have h1 : (u : ℝ) / (mz : ℝ) * ((e : ℝ) * (g : ℝ)) * rrel P.r w * (mz : ℝ) =
            (e : ℝ) * ((u : ℝ) * ((g : ℝ) * rrel P.r w)) := by field_simp [hmz_posR.ne']
        have h2 : ((e : ℝ) * (τz - 1) / (mz : ℝ) + -(e : ℝ) * (k_int : ℝ)) * (mz : ℝ) =
            (e : ℝ) * (τz - 1) - (e : ℝ) * ((mz : ℝ) * (k_int : ℝ)) := by
          field_simp [hmz_posR.ne']; ring
        rw [h1, h2, hu_r, ← hj1R]; ring
      · apply mul_right_cancel₀ hmz_posR.ne'
        have h1 : -(u : ℝ) / (mz : ℝ) * ((e : ℝ) * (g : ℝ)) * rrel P.r w * (mz : ℝ) =
            -(e : ℝ) * ((u : ℝ) * ((g : ℝ) * rrel P.r w)) := by field_simp [hmz_posR.ne']
        have h2 : (-((e : ℝ) * (τz - 1) / (mz : ℝ)) + (e : ℝ) * (k_int : ℝ)) * (mz : ℝ) =
            -(e : ℝ) * (τz - 1) + (e : ℝ) * ((mz : ℝ) * (k_int : ℝ)) := by
          field_simp [hmz_posR.ne']
        rw [h1, h2, hu_r, ← hj1R]; ring
    have hdist_le : distInt ((l : ℝ) * (d : ℝ) * rrel P.r w) ≤ 16 * (e : ℝ) / (mz : ℝ) := by
      rw [hld_eq]
      have h1 : distInt (if 0 ≤ u then (e : ℝ) * (τz - 1) / (mz : ℝ) + (((-(e : ℤ) * k_int : ℤ)) : ℝ)
          else -((e : ℝ) * (τz - 1) / (mz : ℝ)) + (((e : ℤ) * k_int : ℤ) : ℝ)) =
          distInt ((e : ℝ) * (τz - 1) / (mz : ℝ)) := by
        split_ifs
        · exact distInt_add_int _ _
        · rw [distInt_add_int, distInt_neg]
      rw [h1]
      have h2 := distInt_le_abs_sub_int ((e : ℝ) * (τz - 1) / (mz : ℝ)) 0
      simp only [Int.cast_zero, sub_zero, abs_div, abs_mul, abs_of_pos he_posR,
        abs_of_pos hmz_posR] at h2
      exact h2.trans (div_le_div_of_nonneg_right (by nlinarith [hτz_le16]) hmz_posR.le)
    have hmz_lt : (mz : ℝ) < 16 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) := by
      have h1 : (P.Y : ℝ) ^ (-(51 : ℝ) / 100) < 16 * (e : ℝ) / (mz : ℝ) :=
        lt_of_lt_of_le hG1 hdist_le
      rw [lt_div_iff₀ hmz_posR] at h1
      have hinv : (P.Y : ℝ) ^ ((51 : ℝ) / 100) * (P.Y : ℝ) ^ (-(51 : ℝ) / 100) = 1 := by
        rw [← Real.rpow_add hYpos]; norm_num
      have h2 := mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hYpos ((51 : ℝ) / 100))
      nlinarith
    rw [div_le_iff₀ hu_pos]
    have h34 : (P.Y : ℝ) ^ ((51 : ℝ) / 100) ≤
        (P.Y : ℝ) ^ (-(1 : ℝ) / 10) * (P.Y : ℝ) ^ ((85 : ℝ) / 100) := by
      rw [← Real.rpow_add hYpos]
      exact Real.rpow_le_rpow_of_exponent_le hY1R (by norm_num)
    have hstep : 16 * (e : ℝ) * (P.Y : ℝ) ^ ((51 : ℝ) / 100) ≤
        16 * (P.Y : ℝ) ^ (-(1 : ℝ) / 10) * ((e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100)) := by
      nlinarith [he_posR]
    nlinarith [Real.rpow_pos_of_pos hYpos (-(1 : ℝ) / 10)]

set_option maxHeartbeats 1600000 in
/-- Lemma C.4, Case A (Section C.5): when `e` and `gcd(b, b')` are both `< (4 * Y)^(1/3)`,
the number of pairs `(v, r') ∈ gramPairs n r` with `d' ≠ d`, departing product `b'`, and
`d / gcd(d, d') = e` is at most `10^8 * (Y^(199/200) + Y / e)`. -/
theorem gram_diff_not_top_le (n : P.Memory) (r : ↥P.states × ℕ) (b' e : ℕ)
    (hH : 4 ≤ P.H) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hYbig : 10 ^ 6 ≤ P.Y)
    (he_small : (e : ℝ) < (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3))
    (hbb'_small : ((Nat.gcd (r.1.val.2 / r.2) b' : ℕ) : ℝ) < (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3)) :
    (((P.gramPairs n r).filter fun cr' =>
        cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e).card : ℝ) ≤
      10 ^ 8 * ((P.Y : ℝ) ^ ((199 : ℝ) / 200) + (P.Y : ℝ) / (e : ℝ)) := by
  set G := (P.gramPairs n r).filter fun cr' =>
    cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e
  by_cases hGe : G.Nonempty
  · obtain ⟨cr₀, hcr₀⟩ := hGe
    obtain ⟨hcr₀m, hne0, hb'0, he0⟩ := Finset.mem_filter.mp hcr₀
    obtain ⟨_, hlr0, hlr0'⟩ := P.mem_gramPairs.mp hcr₀m
    have hfr0' := P.rowColLive_data hH hlr0'
    have hd0 := P.diff_shared_data hH (by linarith [sc.sRange.1]) hlr0 hlr0' hne0
    set w : Point := r.1.val.1; set d : ℕ := r.2; set b : ℕ := r.1.val.2 / d; set g : ℕ := d / e
    have hs : 0 < P.s := by linarith [sc.sRange.1]
    have hYpos : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hw_prim := (P.state_props r.1.property).1
    have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
    have he_gt1 : 1 < e := he0 ▸ hd0.he_gt1
    have he_pos : 0 < e := by omega
    have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hge_eq : g * e = d := Nat.div_mul_cancel (he0 ▸ hd0.he_dvd_d)
    have hg_eq_of : ∀ cr' ∈ G, d.gcd cr'.2.2 = g := by
      intro cr' hcr'
      obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp hcr'
      obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
      have h1 : d.gcd cr'.2.2 * e = d := by
        rw [← he']; exact (P.diff_shared_data hH hs hlr hlr' hne').hd_eq.symm
      exact Nat.eq_of_mul_eq_mul_right he_pos (h1.trans hge_eq.symm)
    have hb'_sqf : Squarefree b' := hb'0 ▸ hfr0'.hb_sqf
    have hb'_geY : P.Y ≤ b' := hb'0 ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr0'.hb_mem).1).1
    have hb'_pos : 1 ≤ b' := sc.yOne.trans hb'_geY
    have hcop_b'g : Nat.Coprime b' g := by
      have hg_dvd : r.2.gcd cr₀.2.2 ∣ cr₀.1.val.2 := by
        rw [hd0.hc'_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
      have h2 := hfr0'.hcop_bv.coprime_dvd_right hg_dvd
      rwa [hb'0, show r.2.gcd cr₀.2.2 = g from hg_eq_of cr₀ hcr₀] at h2
    have hG1sharp := P.rowColLive_G1sharp hH hlr0
    let Zset : Finset Point := G.image fun cr' => cr'.2.1.val.1
    have hC25 : ∀ (U₁ : ℝ), 0 < U₁ →
        (((Zset.filter fun z => |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ U₁).card : ℝ) ≤
          2 + 512 * U₁ / (P.Y : ℝ)) := by
      intro U₁ hU₁
      have hstrip := P.strip_count_positions (w := w) (g := g) (b' := b') (U₁ := U₁)
        n hs hw_prim hws hb'_sqf hb'_pos hcop_b'g hU₁
        (Zset.filter fun z => |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ U₁) ?_
      · exact hstrip.trans (add_le_add le_rfl
          (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 512 * U₁ by positivity)
            hYpos (show (P.Y : ℝ) ≤ (b' : ℝ) by exact_mod_cast hb'_geY)))
      · intro z hz
        obtain ⟨hzZ, hu_le⟩ := Finset.mem_filter.mp hz
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hzZ
        obtain ⟨hcr'm, hne', hb'e, _⟩ := Finset.mem_filter.mp hcr'
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hfr' := P.rowColLive_data hH hlr'
        have hd' := P.diff_shared_data hH hs hlr hlr' hne'
        exact ⟨(P.state_props cr'.2.1.property).1,
          P.wbox_tau_mem (P.state_props cr'.2.1.property).2.2.1,
          (show r.2.gcd cr'.2.2 = g from hg_eq_of cr' hcr') ▸ hd'.hgd_wz, hu_le,
          fun p hp => (hfr'.hlines p (hb'e.symm ▸ hp)).1⟩
    have hZ_all : (Zset.card : ℝ) ≤ 73730 * (e : ℝ) := by
      have hsub : Zset ⊆ Zset.filter fun z => |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ 144 * (e : ℝ) * (P.Y : ℝ) := by
        intro z hz; refine Finset.mem_filter.mpr ⟨hz, ?_⟩
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp hcr'
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hult := (P.diff_shared_data hH hs hlr hlr' hne').hu_lt
        have hgr : r.2.gcd cr'.2.2 = g := hg_eq_of cr' hcr'
        rw [he', hgr] at hult; exact_mod_cast hult.le
      have h1 : (Zset.card : ℝ) ≤ 2 + 512 * (144 * (e : ℝ) * (P.Y : ℝ)) / (P.Y : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub : (Zset.card : ℝ) ≤ _).trans
          (hC25 (144 * (e : ℝ) * (P.Y : ℝ)) (by positivity))
      have hsimp : 512 * (144 * (e : ℝ) * (P.Y : ℝ)) / (P.Y : ℝ) = 73728 * (e : ℝ) := by
        field_simp [hYpos.ne']; ring
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      linarith only [h1, hsimp, he1]
    let isSmall : Point → Prop := fun z =>
      |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100)
    let G_small := G.filter fun cr' => isSmall cr'.2.1.val.1
    let G_large := G.filter fun cr' => ¬ isSmall cr'.2.1.val.1
    have hG_split : (G.card : ℝ) = (G_small.card : ℝ) + (G_large.card : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := G)
        (p := fun cr' => isSmall cr'.2.1.val.1)).symm
    have hSmall_bound : (G_small.card : ℝ) ≤ 4 * (e : ℝ) + 128 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) :=
      P.gram_diff_small_u_le n r b' e hH sc hYbig G rfl ⟨cr₀, hcr₀⟩ he_pos hge_eq hg_eq_of
        hG1sharp hC25
    let Zl := Zset.filter fun z => ¬ isSmall z
    have hmaps_l : ∀ cr' ∈ G_large, cr'.2.1.val.1 ∈ Zl := fun cr' h =>
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp h).1,
        (Finset.mem_filter.mp h).2⟩
    have hfib_l := Finset.sum_fiberwise_of_maps_to hmaps_l (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_l
    have hLarge_sum : (G_large.card : ℝ) ≤
        (∑ _z ∈ Zl, (1 + 2 * (e : ℝ))) +
        (∑ z ∈ Zl, 4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
          ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|)) +
        (∑ z ∈ Zl, 8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
          |((det w z / (g : ℤ) : ℤ) : ℝ)|) := by
      rw [← hfib_l, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      have hsub : G_large.filter (fun cr' => cr'.2.1.val.1 = z) ⊆ G.filter (fun cr' => cr'.2.1.val.1 = z) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (by exact_mod_cast Finset.card_le_card hsub :
          ((G_large.filter _).card : ℝ) ≤ ((G.filter _).card : ℝ)).trans
        (P.gram_diff_large_u_per_z n r b' e z hH sc G rfl he_pos hb'_pos hb'_sqf hg_eq_of)
    have h4_13 : (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
      have h1 := Real.rpow_le_rpow (by norm_num) (show (4 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) by norm_num)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
    have h4Y_13 : (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by norm_num) hYpos.le]
      exact mul_le_mul_of_nonneg_right h4_13 (by positivity)
    -- Term 1: ∑ (1 + 2e) ≤ 10^6 * Y^(2/3)
    have hTerm1 : ∑ _z ∈ Zl, (1 + 2 * (e : ℝ)) ≤ 10 ^ 6 * (P.Y : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hZl_le : (Zl.card : ℝ) ≤ 73730 * (e : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (Zl.card : ℝ) ≤ (Zset.card : ℝ)).trans hZ_all
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      have he_le2 : (e : ℝ) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 3) := he_small.le.trans h4Y_13
      have he2 : (e : ℝ) * (e : ℝ) ≤ 4 * (P.Y : ℝ) ^ ((2 : ℝ) / 3) := by
        have hsq : ((P.Y : ℝ) ^ ((1 : ℝ) / 3)) * ((P.Y : ℝ) ^ ((1 : ℝ) / 3)) = (P.Y : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← Real.rpow_add hYpos]; norm_num
        nlinarith only [he_le2, hsq, he_posR, Real.rpow_pos_of_pos hYpos ((1 : ℝ) / 3)]
      have hstep : 73730 * (e : ℝ) * (1 + 2 * (e : ℝ)) ≤ 10 ^ 6 * (P.Y : ℝ) ^ ((2 : ℝ) / 3) := by
        nlinarith only [he1, he2, he_posR]
      exact (mul_le_mul_of_nonneg_right hZl_le (by positivity)).trans hstep
    -- Term 2: split by |u| ≤ e * Y^0.85 vs |u| > e * Y^0.85
    let isMid : Point → Prop := fun z =>
      |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ (e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100)
    have hTerm2 : ∑ z ∈ Zl, 4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
        ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) ≤
        8 * (P.Y : ℝ) / (e : ℝ) + 5 * 10 ^ 6 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [← Finset.sum_filter_add_sum_filter_not Zl isMid]
      have hMid : ∑ z ∈ Zl.filter isMid,
          4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
            ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) ≤
          8 * (P.Y : ℝ) / (e : ℝ) + 2048 * (P.Y : ℝ) ^ ((85 : ℝ) / 100) := by
        have hsub_m : Zl.filter isMid ⊆ Zset.filter isMid :=
          Finset.filter_subset_filter isMid (Finset.filter_subset _ _)
        have hcard_m : ((Zl.filter isMid).card : ℝ) ≤
            2 + 512 * ((e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100)) / (P.Y : ℝ) :=
          (by exact_mod_cast Finset.card_le_card hsub_m :
            ((Zl.filter isMid).card : ℝ) ≤ ((Zset.filter isMid).card : ℝ)).trans
            (hC25 ((e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100)) (by positivity))
        have hterm : ∀ z ∈ Zl.filter isMid,
            4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
              ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) ≤ 4 * (P.Y : ℝ) / (e : ℝ) := by
          intro z hz
          have hu_pos : (0 : ℝ) < |((det w z / (g : ℤ) : ℤ) : ℝ)| :=
            lt_of_lt_of_le (by positivity) (not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).le
          have hu_ne : det w z / (g : ℤ) ≠ 0 := by intro h0; simp [h0] at hu_pos
          have hmz_le : (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) ≤
              |((det w z / (g : ℤ) : ℤ) : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs]
            exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hu_ne) (Nat.gcd_dvd_left _ _)
          rw [div_le_div_iff₀ (mul_pos he_posR hu_pos) he_posR]
          have h4Ye : 0 ≤ 4 * (P.Y : ℝ) * (e : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hmz_le h4Ye
          linarith only [hmul]
        calc ∑ z ∈ Zl.filter isMid, _
            ≤ ∑ _z ∈ Zl.filter isMid, (4 * (P.Y : ℝ) / (e : ℝ)) := Finset.sum_le_sum hterm
          _ = ((Zl.filter isMid).card : ℝ) * (4 * (P.Y : ℝ) / (e : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 + 512 * ((e : ℝ) * (P.Y : ℝ) ^ ((85 : ℝ) / 100)) / (P.Y : ℝ)) *
                (4 * (P.Y : ℝ) / (e : ℝ)) := mul_le_mul_of_nonneg_right hcard_m (by positivity)
          _ = 8 * (P.Y : ℝ) / (e : ℝ) + 2048 * (P.Y : ℝ) ^ ((85 : ℝ) / 100) := by
              field_simp [hYpos.ne', he_posR.ne']; ring
      have hHigh : ∑ z ∈ Zl.filter (fun z => ¬ isMid z),
          4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
            ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) ≤
          4800000 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
        have hterm_h : ∀ z ∈ Zl.filter (fun z => ¬ isMid z),
            4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
              ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) ≤
            64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ) := by
          intro z hz
          obtain ⟨hzZl, hgt_mid⟩ := Finset.mem_filter.mp hz
          obtain ⟨cr', hcr', hcr'z⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hzZl).1
          obtain ⟨hcr'm, hne', _, _⟩ := Finset.mem_filter.mp hcr'
          obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
          have hd' := P.diff_shared_data hH hs hlr hlr' hne'
          have hzs := P.wbox_tau_mem (P.state_props cr'.2.1.property).2.2.1
          rw [hcr'z] at hzs
          have h1 := P.gram_diff_C27 hs sc.yOne he_pos hge_eq hw_prim hws hzs
            (by have := hd'.hgd_wz; rwa [hcr'z, show r.2.gcd cr'.2.2 = g from hg_eq_of cr' hcr'] at this)
            (not_le.mp hgt_mid) hG1sharp
          have hrw : 4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
              ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|) =
              (4 * (P.Y : ℝ) / (e : ℝ)) * ((Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
                |((det w z / (g : ℤ) : ℤ) : ℝ)|) := by ring
          rw [hrw]
          calc (4 * (P.Y : ℝ) / (e : ℝ)) * _
              ≤ (4 * (P.Y : ℝ) / (e : ℝ)) * (16 * (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 64 * ((P.Y : ℝ) ^ (1 : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 10)) / (e : ℝ) := by
                rw [Real.rpow_one]; ring
            _ = 64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ) := by rw [← Real.rpow_add hYpos]; norm_num
        have hsub_h : Zl.filter (fun z => ¬ isMid z) ⊆ Zset :=
          (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
        have hcard_h : ((Zl.filter (fun z => ¬ isMid z)).card : ℝ) ≤ 73730 * (e : ℝ) :=
          (by exact_mod_cast Finset.card_le_card hsub_h :
            ((Zl.filter (fun z => ¬ isMid z)).card : ℝ) ≤ (Zset.card : ℝ)).trans hZ_all
        calc ∑ z ∈ Zl.filter (fun z => ¬ isMid z), _
            ≤ ∑ _z ∈ Zl.filter (fun z => ¬ isMid z), (64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) :=
              Finset.sum_le_sum hterm_h
          _ = ((Zl.filter (fun z => ¬ isMid z)).card : ℝ) * (64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (73730 * (e : ℝ)) * (64 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) / (e : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_h (by positivity)
          _ = 4718720 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by field_simp [he_posR.ne']; ring
          _ ≤ 4800000 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
              have hY90nn : 0 ≤ (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by positivity
              linarith only [hY90nn]
      have h85 : (P.Y : ℝ) ^ ((85 : ℝ) / 100) ≤ (P.Y : ℝ) ^ ((9 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have hY90nn : 0 ≤ (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by positivity
      have hadd : (∑ z ∈ Zl with isMid z,
            4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
              ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|)) +
          (∑ z ∈ Zl with ¬isMid z,
            4 * (P.Y : ℝ) * (Int.gcd (det w z / (g : ℤ)) (coord w z - 1) : ℝ) /
              ((e : ℝ) * |((det w z / (g : ℤ) : ℤ) : ℝ)|)) ≤
          (8 * (P.Y : ℝ) / (e : ℝ) + 2048 * (P.Y : ℝ) ^ ((85 : ℝ) / 100)) +
            4800000 * (P.Y : ℝ) ^ ((9 : ℝ) / 10) := by
        exact add_le_add (by convert hMid using 2) (by convert hHigh using 2)
      exact hadd.trans (by linarith only [h85, hY90nn])
    -- Term 3: dyadic sum for ∑ 8 * Y * gcd(b,b') / |u|
    have hTerm3 : ∑ z ∈ Zl, 8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
        |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ 2 * 10 ^ 7 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
      let K : ℕ := Nat.log 2 (576 * P.Y * P.Y) + 2
      let bin : ℕ → Finset Point := fun i =>
        Zl.filter fun z =>
          (2 : ℝ) ^ i * (P.Y : ℝ) ^ ((39 : ℝ) / 100) ≤ |((det w z / (g : ℤ) : ℤ) : ℝ)| ∧
          |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (i + 1) * (P.Y : ℝ) ^ ((39 : ℝ) / 100)
      have hcov : Zl ⊆ (Finset.range K).biUnion bin := by
        intro z hz
        obtain ⟨hzZ, hgt⟩ := Finset.mem_filter.mp hz
        have hgt' : (P.Y : ℝ) ^ ((39 : ℝ) / 100) < |((det w z / (g : ℤ) : ℤ) : ℝ)| := not_le.mp hgt
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hzZ
        obtain ⟨hcr'm, hne', _, he'⟩ := Finset.mem_filter.mp hcr'
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hult : |((det w cr'.2.1.val.1 / (g : ℤ) : ℤ) : ℝ)| < 144 * (e : ℝ) * (P.Y : ℝ) := by
          have := (P.diff_shared_data hH hs hlr hlr' hne').hu_lt
          have hgr : r.2.gcd cr'.2.2 = g := hg_eq_of cr' hcr'
          rw [he', hgr] at this; exact_mod_cast this
        have he_le_4Y : (e : ℝ) ≤ 4 * (P.Y : ℝ) := by
          have h1 : (4 * (P.Y : ℝ)) ^ ((1 : ℝ) / 3) ≤ (4 * (P.Y : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hY1]) (by norm_num)
          rw [Real.rpow_one] at h1; linarith only [he_small, h1]
        have hu_lt_576 : |((det w cr'.2.1.val.1 / (g : ℤ) : ℤ) : ℝ)| < 576 * (P.Y : ℝ) * (P.Y : ℝ) := by
          nlinarith only [hult, he_le_4Y, hYpos]
        set ratio : ℝ := |((det w cr'.2.1.val.1 / (g : ℤ) : ℤ) : ℝ)| / (P.Y : ℝ) ^ ((39 : ℝ) / 100)
        have hrat_gt1 : 1 < ratio := (one_lt_div (by positivity)).mpr hgt'
        set i : ℕ := ⌊Real.log ratio / Real.log 2⌋₊
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h2i : (2 : ℝ) ^ i ≤ ratio := by
          have hfl : (i : ℝ) * Real.log 2 ≤ Real.log ratio :=
            (le_div_iff₀ hlog2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hrat_gt1.le) hlog2.le))
          calc (2 : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log 2) := by
                rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
            _ ≤ Real.exp (Real.log ratio) := Real.exp_le_exp.mpr hfl
            _ = ratio := Real.exp_log (by linarith only [hrat_gt1])
        have h2i_succ : ratio ≤ (2 : ℝ) ^ (i + 1) := by
          have hlt : Real.log ratio < ((i : ℝ) + 1) * Real.log 2 :=
            (div_lt_iff₀ hlog2).mp (Nat.lt_floor_add_one _)
          calc ratio = Real.exp (Real.log ratio) := (Real.exp_log (by linarith only [hrat_gt1])).symm
            _ ≤ Real.exp (((i : ℝ) + 1) * Real.log 2) := Real.exp_le_exp.mpr hlt.le
            _ = (2 : ℝ) ^ (i + 1) := by
                rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
                  ← Nat.cast_succ, Real.rpow_natCast]
        have hi_lt : i < K := by
          have hY39 : (1 : ℝ) ≤ (P.Y : ℝ) ^ ((39 : ℝ) / 100) := Real.one_le_rpow hY1 (by norm_num)
          have h2i_nat : 2 ^ i < 576 * P.Y * P.Y := by
            exact_mod_cast (h2i.trans_lt ((div_le_self (by positivity) hY39).trans_lt hu_lt_576))
          have := Nat.le_log_of_pow_le (by norm_num) h2i_nat.le; omega
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt,
          Finset.mem_filter.mpr ⟨hz, (le_div_iff₀ (by positivity)).mp h2i,
            (div_le_iff₀ (by positivity)).mp h2i_succ⟩⟩
      have hbiUnion_le : ∀ (s : Finset ℕ) (t : ℕ → Finset Point) (f : Point → ℝ),
          (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
        intro s t f hf
        induction s using Finset.induction with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
          have hi : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
          linarith only [hu, hi, ih]
      have hbin_le : ∀ i ∈ Finset.range K,
          ∑ z ∈ bin i, 8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
            |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤
          16 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ i +
            8192 * ((Nat.gcd b b' : ℕ) : ℝ) := by
        intro i _
        have hsub : bin i ⊆ Zset.filter fun z =>
            |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (i + 1) * (P.Y : ℝ) ^ ((39 : ℝ) / 100) :=
          fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1,
            (Finset.mem_filter.mp hz).2.2⟩
        have hcard_i : ((bin i).card : ℝ) ≤
            2 + 512 * ((2 : ℝ) ^ (i + 1) * (P.Y : ℝ) ^ ((39 : ℝ) / 100)) / (P.Y : ℝ) :=
          (by exact_mod_cast Finset.card_le_card hsub : ((bin i).card : ℝ) ≤ _).trans
            (hC25 ((2 : ℝ) ^ (i + 1) * (P.Y : ℝ) ^ ((39 : ℝ) / 100)) (by positivity))
        have hY61 : (P.Y : ℝ) / (P.Y : ℝ) ^ ((39 : ℝ) / 100) = (P.Y : ℝ) ^ ((61 : ℝ) / 100) := by
          symm
          rw [show (61 : ℝ) / 100 = 1 - (39 : ℝ) / 100 by norm_num, Real.rpow_sub hYpos, Real.rpow_one]
        calc ∑ z ∈ bin i, _
            ≤ ((bin i).card : ℝ) * (8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
                ((2 : ℝ) ^ i * (P.Y : ℝ) ^ ((39 : ℝ) / 100))) := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              exact Finset.sum_le_sum fun z hz => div_le_div_of_nonneg_left (by positivity)
                (by positivity) (Finset.mem_filter.mp hz).2.1
          _ ≤ (2 + 512 * ((2 : ℝ) ^ (i + 1) * (P.Y : ℝ) ^ ((39 : ℝ) / 100)) / (P.Y : ℝ)) *
                (8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
                  ((2 : ℝ) ^ i * (P.Y : ℝ) ^ ((39 : ℝ) / 100))) :=
              mul_le_mul_of_nonneg_right hcard_i (by positivity)
          _ = 16 * ((P.Y : ℝ) / (P.Y : ℝ) ^ ((39 : ℝ) / 100)) * ((Nat.gcd b b' : ℕ) : ℝ) *
                (1 / (2 : ℝ) ^ i) + 8192 * ((Nat.gcd b b' : ℕ) : ℝ) := by
              have h2p : ((2 : ℝ) ^ i) ≠ 0 := by positivity
              have hY39 : (P.Y : ℝ) ^ ((39 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
              rw [pow_succ]; field_simp [hYpos.ne', h2p, hY39]; ring
          _ = _ := by rw [hY61, one_div_pow]
      have hgeom : ∑ i ∈ Finset.range K, ((1 : ℝ) / 2) ^ i ≤ 2 := by
        rw [geom_sum_eq (show (1 : ℝ) / 2 ≠ 1 by norm_num)]
        have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
        rw [div_le_iff_of_neg (by norm_num : (1 : ℝ) / 2 - 1 < 0)]
        linarith only [hnn]
      have hK_le : (K : ℝ) ≤ 1000 * (P.Y : ℝ) ^ ((1 : ℝ) / 50) := by
        have hM_ge1 : (1 : ℝ) ≤ 576 * (P.Y : ℝ) * (P.Y : ℝ) := by nlinarith only [hY1]
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hnat_log : (Nat.log 2 (576 * P.Y * P.Y) : ℝ) ≤
            Real.log (576 * (P.Y : ℝ) * (P.Y : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ (by linarith only [hlog2])]
          have hpow : (2 : ℝ) ^ (Nat.log 2 (576 * P.Y * P.Y)) ≤ 576 * (P.Y : ℝ) * (P.Y : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by positivity : 576 * P.Y * P.Y ≠ 0)
          have hl := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at hl
        have hlog_rpow : Real.log (576 * (P.Y : ℝ) * (P.Y : ℝ)) ≤
            100 * (576 * (P.Y : ℝ) * (P.Y : ℝ)) ^ ((1 : ℝ) / 100) := by
          have h1 := (Real.log_le_sub_one_of_pos (by positivity :
            0 < (576 * (P.Y : ℝ) * (P.Y : ℝ)) ^ ((1 : ℝ) / 100))).trans (sub_le_self _ zero_le_one)
          rw [Real.log_rpow (by positivity)] at h1; linarith only [h1]
        have h576 : (576 * (P.Y : ℝ) * (P.Y : ℝ)) ^ ((1 : ℝ) / 100) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 50) := by
          rw [show 576 * (P.Y : ℝ) * (P.Y : ℝ) = 576 * (P.Y : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
            Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hYpos.le,
            show (2 : ℝ) * ((1 : ℝ) / 100) = (1 : ℝ) / 50 by norm_num]
          have h576_le : (576 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 := by
            have h1 := Real.rpow_le_rpow (by norm_num) (show (576 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) by norm_num)
              (by norm_num : (0 : ℝ) ≤ 1 / 100)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
          exact mul_le_mul_of_nonneg_right h576_le (by positivity)
        have hdiv2 : Real.log (576 * (P.Y : ℝ) * (P.Y : ℝ)) / Real.log 2 ≤
            2 * Real.log (576 * (P.Y : ℝ) * (P.Y : ℝ)) := by
          rw [div_le_iff₀ (by linarith only [hlog2])]
          nlinarith only [hlog2, Real.log_nonneg hM_ge1]
        have hKcast : (K : ℝ) = (Nat.log 2 (576 * P.Y * P.Y) : ℝ) + 2 := by
          dsimp only [K]; push_cast; ring
        have hY50 : (1 : ℝ) ≤ (P.Y : ℝ) ^ ((1 : ℝ) / 50) := Real.one_le_rpow hY1 (by norm_num)
        linarith only [hKcast, hnat_log, hdiv2, hlog_rpow, h576, hY50]
      have hbb'_le : ((Nat.gcd b b' : ℕ) : ℝ) ≤ 2 * (P.Y : ℝ) ^ ((1 : ℝ) / 3) :=
        hbb'_small.le.trans h4Y_13
      have hsum_all : ∑ z ∈ Zl, 8 * (P.Y : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) /
          |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤
          32 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ) +
            8192 * (K : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) := by
        calc ∑ z ∈ Zl, _
            ≤ ∑ z ∈ (Finset.range K).biUnion bin, _ :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => by positivity
          _ ≤ ∑ i ∈ Finset.range K, ∑ z ∈ bin i, _ := hbiUnion_le _ _ _ (fun _ => by positivity)
          _ ≤ ∑ i ∈ Finset.range K, (16 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) *
                ((Nat.gcd b b' : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ i + 8192 * ((Nat.gcd b b' : ℕ) : ℝ)) :=
              Finset.sum_le_sum hbin_le
          _ = 16 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ) *
                (∑ i ∈ Finset.range K, ((1 : ℝ) / 2) ^ i) +
                (K : ℝ) * (8192 * ((Nat.gcd b b' : ℕ) : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul]
          _ ≤ 16 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ) * 2 +
                (K : ℝ) * (8192 * ((Nat.gcd b b' : ℕ) : ℝ)) := by
              have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity :
                0 ≤ 16 * (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ))
              linarith only [h1]
          _ = _ := by ring
      have hp1 : (P.Y : ℝ) ^ ((61 : ℝ) / 100) * ((Nat.gcd b b' : ℕ) : ℝ) ≤
          2 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
        calc _ ≤ (P.Y : ℝ) ^ ((61 : ℝ) / 100) * (2 * (P.Y : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hbb'_le (by positivity)
          _ = 2 * ((P.Y : ℝ) ^ ((61 : ℝ) / 100) * (P.Y : ℝ) ^ ((1 : ℝ) / 3)) := by ring
          _ = 2 * (P.Y : ℝ) ^ ((61 : ℝ) / 100 + (1 : ℝ) / 3) := by rw [← Real.rpow_add hYpos]
          _ ≤ 2 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by norm_num)
      have hp2 : (K : ℝ) * ((Nat.gcd b b' : ℕ) : ℝ) ≤ 2000 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by
        calc _ ≤ (1000 * (P.Y : ℝ) ^ ((1 : ℝ) / 50)) * (2 * (P.Y : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul hK_le hbb'_le (Nat.cast_nonneg _) (by positivity)
          _ = 2000 * ((P.Y : ℝ) ^ ((1 : ℝ) / 50) * (P.Y : ℝ) ^ ((1 : ℝ) / 3)) := by ring
          _ = 2000 * (P.Y : ℝ) ^ ((1 : ℝ) / 50 + (1 : ℝ) / 3) := by rw [← Real.rpow_add hYpos]
          _ ≤ 2000 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by norm_num)
      have hY199_nn : 0 ≤ (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by positivity
      linarith only [hsum_all, hp1, hp2, hY199_nn]
    have he_le_Y : (e : ℝ) ≤ 2 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
      (he_small.le.trans h4Y_13).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by norm_num))
    have hY23 : (P.Y : ℝ) ^ ((2 : ℝ) / 3) ≤ (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hY90 : (P.Y : ℝ) ^ ((9 : ℝ) / 10) ≤ (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hY199_nn : 0 ≤ (P.Y : ℝ) ^ ((199 : ℝ) / 200) := by positivity
    have hYe_nn : 0 ≤ (P.Y : ℝ) / (e : ℝ) := by positivity
    rw [mul_div_assoc] at hTerm2
    have hLarge_le : (G_large.card : ℝ) ≤
        10 ^ 6 * (P.Y : ℝ) ^ ((2 : ℝ) / 3) +
          (8 * ((P.Y : ℝ) / (e : ℝ)) + 5 * 10 ^ 6 * (P.Y : ℝ) ^ ((9 : ℝ) / 10)) +
          2 * 10 ^ 7 * (P.Y : ℝ) ^ ((199 : ℝ) / 200) :=
      hLarge_sum.trans (add_le_add (add_le_add hTerm1 hTerm2) hTerm3)
    linarith only [hG_split, hSmall_bound, hLarge_le, he_le_Y, hY23, hY90, hY199_nn, hYe_nn]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.card_empty, Nat.cast_zero]; positivity

end SMP

end

end KcThm26.CM.KcShiftSharp
