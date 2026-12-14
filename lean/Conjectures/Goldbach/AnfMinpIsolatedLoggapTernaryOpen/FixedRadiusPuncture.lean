import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PunctureExposure
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PunctureSieve
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PunctureSize

namespace Goldbach.IsolatedLoggap

open Finset Filter ErdosStraus.PrimeEstimates.Mertens
open scoped Classical Topology

private noncomputable def fixedPunctureSieveCutoff (A x : ℝ) : ℕ :=
  ⌊(Real.log (min (A / 2) 1 * x)) ^ 10⌋₊

private theorem protectedShifts_mono_window (b N : ℤ) (z : ℕ) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) : protectedShifts b N L₁ z ⊆ protectedShifts b N L₂ z := by
  intro t ht
  obtain ⟨ht, hgood⟩ := mem_filter.mp ht
  obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ht₁, ht₂.trans hL⟩, hgood⟩

private theorem eventually_fixedPunctureBudget {A : ℝ} (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop,
      let y := ⌊A * x⌋₊
      let z := fixedPunctureSieveCutoff A x
      0 < z ∧ (y : ℝ) ≤ x ^ 2 ∧
      ∀ b N : ℤ, Even N →
        let S := protectedShifts b N (y / 4) z
        S.Nonempty ∧ ∀ m : ℕ, (m : ℝ) ≤ 2 * x →
          8 * ((y : ℝ) ^ 2 / (z : ℝ) + (m : ℝ)) ≤
            (S.card : ℝ) * (x / Real.log x) := by
  let c : ℝ := min (A / 2) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hcA : c ≤ A / 2 := min_le_left _ _
  have hc₁ : c ≤ 1 := min_le_right _ _
  have hscale : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hlogScale := Real.tendsto_log_atTop.comp hscale
  filter_upwards [hscale.eventually (eventually_protectedShifts_card (δ := 0) le_rfl (by norm_num)),
    hscale.eventually (eventually_puncture_exposure_budget
      (c := c / (16 * A)) (C := 2 / c) (ε := 1 / 2) (by positivity) (by positivity)
      (by norm_num)),
    hscale.eventually_ge_atTop 1, hlogScale.eventually_ge_atTop (A / (2 * c)),
    Real.tendsto_log_atTop.eventually_ge_atTop (-2 * Real.log c),
    eventually_ge_atTop (max 2 A)] with x hsieve hbudget hcx hlogc hlogx hx
  let y := ⌊A * x⌋₊
  let z := fixedPunctureSieveCutoff A x
  let u := c * x
  change A / (2 * c) ≤ Real.log u at hlogc
  have hx₂ : 2 ≤ x := (le_max_left _ _).trans hx
  have hx₀ : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hu : 0 < u := zero_lt_one.trans_le hcx
  have hℓ : 0 < Real.log u := lt_of_lt_of_le (by positivity) hlogc
  have hu_le : u ≤ x := mul_le_of_le_one_left hx₀.le hc₁
  have hy_le : (y : ℝ) ≤ A * x := Nat.floor_le (by positivity)
  have hufloor : u ≤ (y : ℝ) := by
    have hAx : 2 * u ≤ A * x := by
      have h := mul_le_mul_of_nonneg_right hcA hx₀.le
      linarith only [h]
    have hfloor := Nat.lt_floor_add_one (A * x)
    linarith only [hfloor, hAx, hcx]
  have hylog : (y : ℝ) ≤ 2 * u * Real.log u := by
    refine hy_le.trans ?_
    have h := (div_le_iff₀ (show 0 < 2 * c by positivity)).mp hlogc
    convert mul_le_mul_of_nonneg_right h hx₀.le using 1
    dsimp only [u]
    ring
  have hySq : (y : ℝ) ≤ x ^ 2 := hy_le.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hx) hx₀.le)
  have hlog_compare : Real.log x ≤ 2 * Real.log u := by
    rw [show u = c * x from rfl, Real.log_mul hc.ne' hx₀.ne']
    linarith only [hlogx]
  have hratio : (1 / 2 : ℝ) * u / Real.log u ≤ x / Real.log x := by
    apply (div_le_div_iff₀ hℓ hL).mpr
    calc
      _ ≤ (1 / 2 : ℝ) * u * (2 * Real.log u) :=
        mul_le_mul_of_nonneg_left hlog_compare (by positivity)
      _ = u * Real.log u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu_le hℓ.le
  refine ⟨hbudget.1, hySq, ?_⟩
  intro b N hN
  let S := protectedShifts b N (y / 4) z
  have hsize : u / (16 * Real.log u) ≤ (S.card : ℝ) := by
    have hs := hsieve b N hN
    simp only [Real.rpow_zero, mul_one] at hs
    have hmono : protectedShifts b N (⌈u⌉₊ / 4) z ⊆ S :=
      protectedShifts_mono_window b N z (Nat.div_le_div_right (Nat.ceil_le.mpr hufloor))
    calc
      _ ≤ (⌈u⌉₊ : ℝ) / (16 * Real.log u) :=
        div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
      _ ≤ _ := hs
      _ ≤ _ := Nat.cast_le.mpr (card_le_card hmono)
  have hnonempty : S.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((show 0 < u / (16 * Real.log u) by positivity).trans_le hsize))
  refine ⟨hnonempty, fun m hm => ?_⟩
  have hcount : c / (16 * A) * (y : ℝ) / Real.log u ≤ (S.card : ℝ) := by
    refine le_trans ?_ hsize
    calc
      _ ≤ c / (16 * A) * (A * x) / Real.log u := by gcongr
      _ = _ := by dsimp only [u]; field_simp
  have hm' : (m : ℝ) ≤ 2 / c * u := by
    convert hm using 1
    dsimp only [u]
    field_simp
  have hcost := hbudget.2 (y : ℝ) y m S.card hufloor hylog le_rfl hm' hcount
  exact hcost.trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))

set_option maxHeartbeats 800000 in



theorem eventually_fixed_radius_punctured_double_cover {A K : ℝ}
    (hA : 0 < A) (hK : 0 < K)
    (hbase : ∀ᶠ x : ℝ in atTop, ∀ N : ℤ, ∃ (P : Finset ℕ) (b : ℤ),
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ x) ∧
        ∀ v : ℤ, -(⌊A * x⌋₊ : ℤ) ≤ v → v ≤ ⌊A * x⌋₊ →
          (∃ p ∈ P, (p : ℤ) ∣ b + v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N - b + v)) :
    ∀ᶠ x : ℝ in atTop, ∀ N : ℤ, Even N → Real.exp (x / K) ≤ (N : ℝ) →
      (N : ℝ) ≤ Real.exp (K * x) →
      let h := ⌊A * x⌋₊ / 2
      ∃ (U : Finset ℕ) (a : ℕ), (∀ p ∈ U, p.Prime ∧ (p : ℝ) ≤ 2 * x ^ 2) ∧
        let W := ∏ p ∈ U, p
        0 < W ∧ Squarefree W ∧ a < W ∧ Real.log (W : ℝ) ≤ (Real.log 4 + 3) * x ∧
        ∀ k : ℤ, let B := (a : ℤ) + k * (W : ℤ)
          Int.gcd B W = 1 ∧ Int.gcd (N - B) W = 1 ∧
          ∀ v : ℤ, -(h : ℤ) ≤ v → v ≤ h → v ≠ 0 →
            1 < Int.gcd (B + v) W ∧ 1 < Int.gcd (N - B + v) W := by
  filter_upwards [hbase, eventually_fixedPunctureBudget hA,
    eventually_square_lt_puncture_target hK, eventually_puncturePatch_stock K 1,
    eventually_ge_atTop (2 : ℝ)] with x hbase hbudget htarget hstock hx
  intro N hN hn₁ hn₂
  obtain ⟨P, b, hP, hcover⟩ := hbase N
  let y := ⌊A * x⌋₊
  let h := y / 2
  let L := y / 4
  let z := fixedPunctureSieveCutoff A x
  let S₀ := protectedShifts b N L z
  let S := S₀.image (fun t : ℕ => (t : ℤ))
  let V := Icc (-(h : ℤ)) (h : ℤ)
  let R := puncturePatchStock x
  obtain ⟨hz, hySq, hbudget⟩ := hbudget
  obtain ⟨hS₀, hbudget⟩ := hbudget b N hN
  have hS : S.Nonempty := hS₀.image _
  have hScard : S.card = S₀.card := card_image_of_injective _ (fun _ _ ht => Int.natCast_inj.mp ht)
  have hSloc (t : ℤ) (ht : t ∈ S) : 0 ≤ t ∧ t ≤ (L : ℤ) := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    have hbound : u ≤ L := (mem_Icc.mp (mem_filter.mp hu).1).2
    exact ⟨Int.natCast_nonneg u, by exact_mod_cast hbound⟩
  have hSw (t : ℤ) (ht : t ∈ S) : 0 ≤ t ∧ t ≤ 0 + (y : ℤ) := by
    obtain ⟨ht₀, htL⟩ := hSloc t ht
    have hLy : (L : ℤ) ≤ (y : ℤ) := by exact_mod_cast (Nat.div_le_self y 4)
    exact ⟨ht₀, by simpa only [zero_add] using htL.trans hLy⟩
  have hVw (v : ℤ) (hv : v ∈ V) : -(h : ℤ) ≤ v ∧ v ≤ -(h : ℤ) + (y : ℤ) := by
    obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
    have hh : 2 * (h : ℤ) ≤ (y : ℤ) := by
      exact_mod_cast (show 2 * h ≤ y by dsimp [h]; omega)
    exact ⟨hv₁, by omega⟩
  have hsmall (t : ℤ) (ht : t ∈ S) (p : ℕ) (hp : p ∈ badCenterPrimes P (b+t) N) : z < p := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨hpP, hpbad⟩ := mem_filter.mp hp
    apply lt_of_not_ge
    intro hpz
    have hpZ := mem_primesUpTo.mpr ⟨(hP p hpP).1, hpz⟩
    have hgood : ∀ q ∈ primesUpTo z, (u : ZMod q) ∉ centerRoots b N q :=
      (mem_filter.mp hu).2
    exact hgood p hpZ ((mem_centerRoots_iff b N p u).mpr
      (by simpa only [sub_add_eq_sub_sub] using hpbad))
  have hshiftCover (t : ℤ) (ht : t ∈ S) (v : ℤ) (hv : v ∈ V) (_hv₀ : v ≠ 0) :
      (∃ p ∈ P, (p : ℤ) ∣ b + t + v) ∧ (∃ p ∈ P, (p : ℤ) ∣ N - (b + t) + v) := by
    obtain ⟨ht₁, ht₂⟩ := hSloc t ht
    obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
    have hh : (h : ℤ) + (L : ℤ) ≤ (y : ℤ) := by
      exact_mod_cast (show h+L ≤ y by dsimp [h,L]; omega)
    rw [show b + t + v = b + (t + v) by ring, show N - (b + t) + v = N - b + (v - t) by ring]
    exact ⟨(hcover (t + v) (by omega) (by omega)).1, (hcover (v - t) (by omega) (by omega)).2⟩
  have hPcard : (P.card : ℝ) ≤ 2 * x := by
    have hPs : P ⊆ range (⌊x⌋₊+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hP p hp).2))
    have hc : (P.card : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1 := by
      exact_mod_cast ((card_le_card hPs).trans_eq (card_range _))
    linarith only [hc, Nat.floor_le (show 0 ≤ x by linarith), hx]
  have hcost : 8 * ((y : ℝ) ^ 2 / (z : ℝ) + P.card) ≤
      (S.card : ℝ) * (1 * x / Real.log x) := by
    simpa only [hScard, one_mul] using hbudget P.card hPcard
  obtain ⟨t, _, hholes⟩ :=
    exists_shift_punctureHoles_card_le hS hz hSw hVw hsmall hshiftCover hcost
  let T := P \ badCenterPrimes P (b + t) N
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ (p : ℝ) ≤ x := hP p (mem_sdiff.mp hp).1
  have hdis : Disjoint T R := by
    refine disjoint_left.mpr (fun p hp hR => ?_)
    have pp := (bounds_of_mem_puncturePatchStock hR).2.1
    nlinarith only [(hT p hp).2, pp, sq_nonneg (x-1), hx]
  have hcenters (p : ℕ) (hp : p ∈ T) : ¬(p : ℤ) ∣ b+t ∧ ¬(p : ℤ) ∣ N-(b+t) :=
    (mem_sdiff_badCenterPrimes.mp hp).2
  have hprime (p : ℕ) (hp : p ∈ T ∪ R) : p.Prime :=
    (mem_union.mp hp).elim (fun h => (hT p h).1) (fun h => (bounds_of_mem_puncturePatchStock h).1)
  have hN₀ : 0 < (N : ℝ) := (Real.exp_pos _).trans_le hn₁
  have hN₁ : 1 ≤ N := by
    have h : 0 < N := by exact_mod_cast hN₀
    omega
  have hNlog := (Real.log_le_iff_le_exp hN₀).2 hn₂
  have hrows (v : ℤ) (hv : v ∈ V) (hv₀ : v ≠ 0) :
      (punctureHoles T V (b + t)).card + (punctureHoles T V (N - (b + t))).card ≤
        (puncturePatchPrimes R N v).card := by
    obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
    have hva : |(v : ℝ)| ≤ (y : ℝ) := by
      have hhy : h ≤ y := Nat.div_le_self _ _
      exact abs_le.mpr ⟨by exact_mod_cast (show -(y : ℤ) ≤ v by omega),
        by exact_mod_cast (show v ≤ (y : ℤ) by omega)⟩
    have hfresh := hstock N v hN₁ hv₀ (hva.trans hySq)
      ((hva.trans hySq).trans_lt (htarget.trans_le hn₁)) hNlog
    have hh : ((punctureHoles T V (b + t)).card : ℝ) +
        (punctureHoles T V (N - (b + t))).card ≤ x / Real.log x := by
      simpa only [one_mul] using hholes
    have hfresh' : x / Real.log x ≤ ((puncturePatchPrimes R N v).card : ℝ) := by
      simpa only [one_mul, R] using hfresh
    exact_mod_cast (hh.trans hfresh')
  obtain ⟨Q, hQR, hQ, a, ha, hspec⟩ :=
    exists_punctured_cover_patch T R V (b + t) N hdis hprime hcenters hrows
  have hcard : (Q.card : ℝ) ≤ 1 * x / Real.log x := by
    rw [hQ, Nat.cast_add]
    exact hholes
  have hQ' (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ (p : ℝ) ≤ 2 * x ^ 2 := by
    have h := bounds_of_mem_puncturePatchStock (hQR hp)
    exact ⟨h.1, h.2.2⟩
  have hU (p : ℕ) (hp : p ∈ T ∪ Q) : p.Prime ∧ (p : ℝ) ≤ 2 * x ^ 2 := by
    rcases mem_union.mp hp with hp | hp
    · exact ⟨(hT p hp).1, (hT p hp).2.trans (by nlinarith only [hx, sq_nonneg (x - 1)])⟩
    · exact hQ' p hp
  have hlogW := log_puncture_modulus_le hx hT hQ' (hdis.mono_right hQR) hcard
  have hprimeW (p : ℕ) (hp : p ∈ T ∪ Q) := (hU p hp).1
  refine ⟨T ∪ Q, a, hU, prod_pos (fun p hp => (hprimeW p hp).pos),
    squarefree_prime_finset_product hprimeW, ha, by simpa using hlogW, ?_⟩
  intro k
  obtain ⟨_, hb₀, hv⟩ := hspec k
  refine ⟨int_gcd_prime_product_eq_one _ _ hprimeW (fun p hp => (hb₀ p hp).1),
    int_gcd_prime_product_eq_one _ _ hprimeW (fun p hp => (hb₀ p hp).2), ?_⟩
  intro v hv₁ hv₂ hv₀
  obtain ⟨hl,hr⟩ := hv v (mem_Icc.mpr ⟨hv₁, hv₂⟩) hv₀
  exact ⟨one_lt_int_gcd_prime_product _ _ hprimeW hl, one_lt_int_gcd_prime_product _ _ hprimeW hr⟩

end Goldbach.IsolatedLoggap
