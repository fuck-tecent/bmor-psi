import Conjectures.BenGreen.PyjamaDouble.Part003

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)

















namespace OMA.Port25

open Complex ComplexConjugate




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def size5 (q : GaussianInt) : ℝ :=
  if q = 0 then 0 else (5 : ℝ) ^ (-(multiplicity gPb q : ℝ))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def size13 (q : GaussianInt) : ℝ :=
  if q = 0 then 0 else (13 : ℝ) ^ (-(multiplicity gQb q : ℝ))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size5_nonneg (q : GaussianInt) : 0 ≤ size5 q := by
  unfold size5; split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size13_nonneg (q : GaussianInt) : 0 ≤ size13 q := by
  unfold size13; split_ifs <;> positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gPb_not_isUnit : ¬ IsUnit gPb := by
  rw [← Zsqrtd.norm_eq_one_iff, norm_gPb]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQb_not_isUnit : ¬ IsUnit gQb := by
  rw [← Zsqrtd.norm_eq_one_iff, norm_gQb]; decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size5_le_of_dvd {q : GaussianInt} {u : ℕ} (h : gPb ^ u ∣ q) :
    size5 q ≤ 1 / (5 : ℝ) ^ u := by
  unfold size5
  split_ifs with hq
  · positivity
  · have hf : FiniteMultiplicity gPb q := FiniteMultiplicity.of_not_isUnit gPb_not_isUnit hq
    have hu : u ≤ multiplicity gPb q := hf.le_multiplicity_of_pow_dvd h
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (u : ℝ) ≤ (multiplicity gPb q : ℝ) := by exact_mod_cast hu
    linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma size13_le_of_dvd {q : GaussianInt} {u : ℕ} (h : gQb ^ u ∣ q) :
    size13 q ≤ 1 / (13 : ℝ) ^ u := by
  unfold size13
  split_ifs with hq
  · positivity
  · have hf : FiniteMultiplicity gQb q := FiniteMultiplicity.of_not_isUnit gQb_not_isUnit hq
    have hu : u ≤ multiplicity gQb q := hf.le_multiplicity_of_pow_dvd h
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (u : ℝ) ≤ (multiplicity gQb q : ℝ) := by exact_mod_cast hu
    linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma dvd_of_size5_lt {q : GaussianInt} {h : ℕ} (hs : size5 q < 1 / (5 : ℝ) ^ h) :
    gPb ^ h ∣ q := by
  unfold size5 at hs
  split_ifs at hs with hq
  · rw [hq]; exact dvd_zero _
  · apply pow_dvd_of_le_multiplicity
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)] at hs
    have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 5)).mp hs
    have : (h : ℝ) < (multiplicity gPb q : ℝ) := by linarith
    exact_mod_cast this.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma dvd_of_size13_lt {q : GaussianInt} {h : ℕ} (hs : size13 q < 1 / (13 : ℝ) ^ h) :
    gQb ^ h ∣ q := by
  unfold size13 at hs
  split_ifs at hs with hq
  · rw [hq]; exact dvd_zero _
  · apply pow_dvd_of_le_multiplicity
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)] at hs
    have h2 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 13)).mp hs
    have : (h : ℝ) < (multiplicity gQb q : ℝ) := by linarith
    exact_mod_cast this.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma five_eq : (5 : GaussianInt) = gP * gPb := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma thirteen_eq : (13 : GaussianInt) = gQ * gQb := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isCoprime_gPb_gQb : IsCoprime gPb gQb := ⟨-5 * gP, 2 * gQ, by decide⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gD (h : ℕ) : GaussianInt := gPb ^ h * gQb ^ h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gD_dvd_of_size_lt {q : GaussianInt} {h : ℕ}
    (hs : size5 q + size13 q < 1 / (13 : ℝ) ^ h) : gD h ∣ q := by
  have h5 : size5 q < 1 / (5 : ℝ) ^ h := by
    have h13 : 1 / (13 : ℝ) ^ h ≤ 1 / (5 : ℝ) ^ h := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) h
    linarith [size13_nonneg q]
  have h13 : size13 q < 1 / (13 : ℝ) ^ h := by linarith [size5_nonneg q]
  exact (isCoprime_gPb_gQb.pow).mul_dvd (dvd_of_size5_lt h5) (dvd_of_size13_lt h13)




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def ηKL (c ε : ℝ) : ℝ := (5 : ℝ) ^ (-(ε ^ (-c)))


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def δKL (c ε : ℝ) : ℝ := (13 : ℝ) ^ (-(c * ηKL c ε ^ (-5 : ℝ)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma ηKL_pos (c ε : ℝ) : 0 < ηKL c ε := by unfold ηKL; positivity
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma δKL_pos (c ε : ℝ) : 0 < δKL c ε := by unfold δKL; positivity



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def KL57With (c : ℝ) : Prop :=
  ∀ ε ϖ : ℝ, 0 < ε → ε < 1 / 10 → 0 < ϖ → ϖ < 1 / 10 →
    ∀ (N₀ s₁ t₁ s₂ t₂ : ℕ) (w : ℂ) (q : GaussianInt),
      s₁ ≤ N₀ → t₁ ≤ N₀ → s₂ ≤ N₀ → t₂ ≤ N₀ →
      2 * ϖ ≤ size5 q + size13 q → size5 q + size13 q ≤ δKL c ε →
      ‖(q : ℂ) - (rot s₁ t₁ - rot s₂ t₂) * w‖ ≤ ηKL c ε / 10 →
      ∃ s t : ℕ, (s : ℝ) ≤ N₀ + Real.logb 5 ϖ⁻¹ + c * ηKL c ε ^ (-5 : ℝ) ∧
        (t : ℝ) ≤ N₀ + Real.logb 5 ϖ⁻¹ + c * ηKL c ε ^ (-5 : ℝ) ∧ InStripe ε (rot s t) w


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def KL57 : Prop := ∃ c : ℝ, 0 < c ∧ KL57With c




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def gRound (x : ℂ) : GaussianInt := ⟨round x.re, round x.im⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRound_re (x : ℂ) : ((gRound x : ℂ)).re = (round x.re : ℝ) := by
  simp [gRound, GaussianInt.toComplex_def]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gRound_im (x : ℂ) : ((gRound x : ℂ)).im = (round x.im : ℝ) := by
  simp [gRound, GaussianInt.toComplex_def]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma frac_mem (y : ℝ) : -(1 / 2) ≤ y - round y ∧ y - round y < 1 / 2 := by
  rw [round_eq]
  constructor
  · have := Int.floor_le (y + 1 / 2); linarith
  · have := Int.lt_floor_add_one (y + 1 / 2); linarith


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def cell (G : ℕ) (y : ℝ) : ℤ := ⌊(y - round y + 1 / 2) * G⌋

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cell_mem {G : ℕ} (hG : 0 < G) (y : ℝ) : 0 ≤ cell G y ∧ cell G y < G := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  obtain ⟨h1, h2⟩ := frac_mem y
  constructor
  · apply Int.floor_nonneg.mpr
    have : 0 ≤ y - round y + 1 / 2 := by linarith
    positivity
  · rw [cell, Int.floor_lt]
    push_cast
    have : y - round y + 1 / 2 < 1 := by linarith
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma close_of_cell_eq {G : ℕ} (hG : 0 < G) {y₁ y₂ : ℝ} (h : cell G y₁ = cell G y₂) :
    |(y₁ - round y₁) - (y₂ - round y₂)| < 1 / G := by
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  unfold cell at h
  have a1 := Int.floor_le ((y₁ - round y₁ + 1 / 2) * G)
  have a2 := Int.lt_floor_add_one ((y₁ - round y₁ + 1 / 2) * G)
  have b1 := Int.floor_le ((y₂ - round y₂ + 1 / 2) * G)
  have b2 := Int.lt_floor_add_one ((y₂ - round y₂ + 1 / 2) * G)
  rw [h] at a1 a2
  have e : ((y₁ - round y₁) - (y₂ - round y₂)) * G =
      (y₁ - round y₁ + 1 / 2) * G - (y₂ - round y₂ + 1 / 2) * G := by ring
  have hAB : |((y₁ - round y₁) - (y₂ - round y₂)) * G| < 1 := by
    rw [e, abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hG'] at hAB
  rw [lt_div_iff₀ hG']
  exact hAB


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def box (M G : ℕ) (x : ℂ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((round x.re % (M : ℤ), round x.im % (M : ℤ)), (cell G x.re, cell G x.im))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pigeonhole {K M G : ℕ} (hM : 0 < M) (hG : 0 < G) (hK : M ^ 2 * G ^ 2 < (K + 1) ^ 2)
    (w : ℂ) : ∃ p ∈ labelPairs K, box M G (rot p.1.1 p.1.2 * w) = box M G (rot p.2.1 p.2.2 * w) := by
  classical
  set t : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) M) ×ˢ (Finset.Ico (0 : ℤ) G ×ˢ Finset.Ico (0 : ℤ) G)
  have ht : t.card = M ^ 2 * G ^ 2 := by
    simp only [t, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]
    ring
  have hc : t.card < (labels K).card := by rw [ht, card_labels]; exact hK
  have hmaps : ∀ x ∈ labels K, box M G (rot x.1 x.2 * w) ∈ t := by
    intro x _
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have c1 := cell_mem hG (rot x.1 x.2 * w).re
    have c2 := cell_mem hG (rot x.1 x.2 * w).im
    simp only [t, box, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩,
      ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM'⟩⟩, ⟨c1, c2⟩⟩
  obtain ⟨x, hx, y, hy, hxy, hbox⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  refine ⟨(x, y), ?_, hbox⟩
  simp only [labelPairs, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨hx, hy⟩, hxy⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma box_eq_consequences {M G : ℕ} (hG : 0 < G) {x y : ℂ} (h : box M G x = box M G y) :
    (M : GaussianInt) ∣ gRound x - gRound y ∧
      ‖((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)‖ < 2 / G := by
  simp only [box, Prod.mk.injEq] at h
  obtain ⟨⟨hre, him⟩, ⟨cre, cim⟩⟩ := h
  constructor
  · have h1 : (M : ℤ) ∣ round x.re - round y.re := (Int.ModEq.dvd hre.symm)
    have h2 : (M : ℤ) ∣ round x.im - round y.im := (Int.ModEq.dvd him.symm)
    have : ((M : ℤ) : GaussianInt) ∣ gRound x - gRound y := by
      rw [Zsqrtd.intCast_dvd]
      exact ⟨h1, h2⟩
    simpa using this
  · have e1 := close_of_cell_eq hG cre
    have e2 := close_of_cell_eq hG cim
    have hre' : (((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)).re =
        -((x.re - round x.re) - (y.re - round y.re)) := by
      rw [Complex.sub_re, Complex.sub_re, GaussianInt.toComplex_sub, Complex.sub_re, gRound_re,
        gRound_re]
      ring
    have him' : (((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)).im =
        -((x.im - round x.im) - (y.im - round y.im)) := by
      rw [Complex.sub_im, Complex.sub_im, GaussianInt.toComplex_sub, Complex.sub_im, gRound_im,
        gRound_im]
      ring
    calc ‖((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)‖
        ≤ |(((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)).re| +
          |(((gRound x - gRound y : GaussianInt) : ℂ) - (x - y)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < 1 / G + 1 / G := by
          rw [hre', him', abs_neg, abs_neg]
          exact add_lt_add e1 e2
      _ = 2 / G := by ring




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem confinement {c ε : ℝ} (hKL : KL57With c) (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    {K G u v h T : ℕ} (hGη : 20 / ηKL c ε ≤ G) (hGδ : 2 / δKL c ε ≤ G) (hG2 : 2 ≤ G)
    (hu : G ≤ 5 ^ u) (hv : G ≤ 13 ^ v)
    (hK : (5 ^ u * 13 ^ v) ^ 2 * G ^ 2 < (K + 1) ^ 2) (hh : 1 ≤ h)
    (hT : (K : ℝ) + Real.logb 5 (2 * 13 ^ h) + c * ηKL c ε ^ (-5 : ℝ) ≤ T) (w : ℂ)
    (hw : ∀ s t : ℕ, s ≤ T → t ≤ T → ¬ InStripe ε (rot s t) w) :
    ∃ k : GaussianInt, ‖w - (gD h : ℂ) / (commonDen K : ℂ) * k‖ ≤ Real.sqrt 65 ^ K := by
  have hG0 : 0 < G := by omega
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG0
  set M : ℕ := 5 ^ u * 13 ^ v with hMdef
  have hM : 0 < M := by positivity
  obtain ⟨p, hp, hbox⟩ := pigeonhole hM hG0 hK w
  obtain ⟨hMdvd, hclose⟩ := box_eq_consequences hG0 hbox
  set x := rot p.1.1 p.1.2 * w
  set y := rot p.2.1 p.2.2 * w
  set q : GaussianInt := gRound x - gRound y
  have hxy : x - y = (rot p.1.1 p.1.2 - rot p.2.1 p.2.2) * w := by simp only [x, y]; ring
  have hq_close : ‖(q : ℂ) - (rot p.1.1 p.1.2 - rot p.2.1 p.2.2) * w‖ < 2 / G := by
    rw [← hxy]; exact hclose
  
  have h5u : gPb ^ u ∣ q := by
    have : (5 : GaussianInt) ^ u ∣ (M : GaussianInt) := by
      rw [hMdef]; push_cast; exact dvd_mul_right _ _
    have hPb5 : gPb ^ u ∣ (5 : GaussianInt) ^ u := pow_dvd_pow_of_dvd ⟨gP, by rw [five_eq]; ring⟩ u
    exact hPb5.trans (this.trans hMdvd)
  have h13v : gQb ^ v ∣ q := by
    have : (13 : GaussianInt) ^ v ∣ (M : GaussianInt) := by
      rw [hMdef]; push_cast; exact dvd_mul_left _ _
    have hQb13 : gQb ^ v ∣ (13 : GaussianInt) ^ v :=
      pow_dvd_pow_of_dvd ⟨gQ, by rw [thirteen_eq]; ring⟩ v
    exact hQb13.trans (this.trans hMdvd)
  have hs5 : size5 q ≤ 1 / G := by
    refine (size5_le_of_dvd h5u).trans ?_
    apply one_div_le_one_div_of_le hGr
    exact_mod_cast hu
  have hs13 : size13 q ≤ 1 / G := by
    refine (size13_le_of_dvd h13v).trans ?_
    apply one_div_le_one_div_of_le hGr
    exact_mod_cast hv
  have hη := ηKL_pos c ε
  have hδ := δKL_pos c ε
  by_cases hbig : 1 / (13 : ℝ) ^ h ≤ size5 q + size13 q
  · 
    exfalso
    have hp' := hp
    simp only [labelPairs, Finset.mem_filter, Finset.mem_product, mem_labels] at hp'
    set ϖ : ℝ := 1 / (2 * 13 ^ h) with hϖ
    have hϖ0 : 0 < ϖ := by positivity
    have hϖ1 : ϖ < 1 / 10 := by
      rw [hϖ]
      have : (13 : ℝ) ≤ 13 ^ h := by
        calc (13 : ℝ) = 13 ^ 1 := by ring
          _ ≤ 13 ^ h := pow_le_pow_right₀ (by norm_num) hh
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2ϖ : 2 * ϖ ≤ size5 q + size13 q := by
      rw [hϖ]
      calc 2 * (1 / (2 * (13 : ℝ) ^ h)) = 1 / 13 ^ h := by field_simp
        _ ≤ _ := hbig
    have hsizeδ : size5 q + size13 q ≤ δKL c ε := by
      have : 2 / (G : ℝ) ≤ δKL c ε := by
        rw [div_le_iff₀ hGr]
        rw [div_le_iff₀ hδ] at hGδ
        linarith
      have h12 : (1 : ℝ) / G + 1 / G = 2 / G := by ring
      linarith
    have hcloseη : ‖(q : ℂ) - (rot p.1.1 p.1.2 - rot p.2.1 p.2.2) * w‖ ≤ ηKL c ε / 10 := by
      have : 2 / (G : ℝ) ≤ ηKL c ε / 10 := by
        rw [div_le_iff₀ hGr]
        rw [div_le_iff₀ hη] at hGη
        linarith
      linarith
    obtain ⟨s, t, hs, ht, hst⟩ := hKL ε ϖ hε0 hε1 hϖ0 hϖ1 K p.1.1 p.1.2 p.2.1 p.2.2 w q
      hp'.1.1.1 hp'.1.1.2 hp'.1.2.1 hp'.1.2.2 h2ϖ hsizeδ hcloseη
    have hlog : Real.logb 5 ϖ⁻¹ = Real.logb 5 (2 * 13 ^ h) := by
      rw [hϖ, one_div, inv_inv]
    rw [hlog] at hs ht
    have hsT : s ≤ T := by exact_mod_cast hs.trans hT
    have htT : t ≤ T := by exact_mod_cast ht.trans hT
    exact hw s t hsT htT hst
  · 
    push Not at hbig
    obtain ⟨k₁, hk₁⟩ := gD_dvd_of_size_lt hbig
    obtain ⟨cr, hcr⟩ := commonDen_div hp
    refine ⟨cr * k₁, ?_⟩
    have hr0 : rot p.1.1 p.1.2 - rot p.2.1 p.2.2 ≠ 0 := by
      intro h0
      have := norm_rot_sub_ge hp
      rw [h0, norm_zero] at this
      have : (0 : ℝ) < 1 / Real.sqrt 65 ^ K := by positivity
      linarith
    have hL0 : (commonDen K : ℂ) ≠ 0 := by exact_mod_cast (commonDen_pos K).ne'
    set rr := rot p.1.1 p.1.2 - rot p.2.1 p.2.2 with hrr
    have hkey : w - (gD h : ℂ) / (commonDen K : ℂ) * ((cr * k₁ : GaussianInt) : ℂ) =
        -(((q : ℂ) - rr * w) / rr) := by
      have hq' : (q : ℂ) = (gD h : ℂ) * (k₁ : ℂ) := by
        rw [hk₁, GaussianInt.toComplex_mul]
      have hcr0 : (cr : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hcr
        exact hL0 hcr.symm
      rw [GaussianInt.toComplex_mul, hq', ← hcr]
      field_simp
      ring
    rw [hkey, norm_neg, norm_div]
    have hrr_ge := norm_rot_sub_ge hp
    have hrr_pos : 0 < ‖rr‖ := norm_pos_iff.mpr hr0
    rw [div_le_iff₀ hrr_pos]
    have hsq : 0 < Real.sqrt 65 ^ K := by positivity
    have h1 : 1 ≤ Real.sqrt 65 ^ K * ‖rr‖ := by
      rw [div_le_iff₀ hsq] at hrr_ge
      linarith
    have h2 : 2 / (G : ℝ) ≤ 1 := by
      rw [div_le_one hGr]; exact_mod_cast hG2
    calc ‖(q : ℂ) - rr * w‖ ≤ 2 / G := hq_close.le
      _ ≤ 1 := h2
      _ ≤ Real.sqrt 65 ^ K * ‖rr‖ := h1

end OMA.Port25
