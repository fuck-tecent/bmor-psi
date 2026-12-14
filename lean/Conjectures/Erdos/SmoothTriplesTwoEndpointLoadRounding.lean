import Mathlib

open scoped BigOperators

namespace SmoothTriplesTwoEndpointLoadRoundingAux

section Setup

variable {n m : ℕ}

private def loadSum (U : Fin n → Finset (Fin m)) (load : Fin n → Fin m → Fin n → ℕ)
    (w : Fin n → Fin m → ℝ) (v : Fin n) : ℝ :=
  ∑ a : Fin n, ∑ i ∈ U a, w a i * (load a i v : ℝ)

private def undecided (U : Fin n → Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => 2 ≤ (U a).card)

private def fracVars (U : Fin n → Finset (Fin m)) : Finset (Fin n × Fin m) :=
  Finset.univ.filter (fun p => p.1 ∈ undecided U ∧ p.2 ∈ U p.1)

private noncomputable def tightRows (U : Fin n → Finset (Fin m))
    (load : Fin n → Fin m → Fin n → ℕ) (B : Finset (Fin n))
    (w : Fin n → Fin m → ℝ) : Finset (Fin n) := by
  classical
  exact B.filter (fun v => loadSum U load w v = 8)

private lemma mem_tightRows {U : Fin n → Finset (Fin m)}
    {load : Fin n → Fin m → Fin n → ℕ} {B : Finset (Fin n)}
    {w : Fin n → Fin m → ℝ} {v : Fin n} :
    v ∈ tightRows U load B w ↔ v ∈ B ∧ loadSum U load w v = 8 := by
  classical
  unfold tightRows
  simp

private lemma fracVars_card (U : Fin n → Finset (Fin m)) :
    (fracVars U).card = ∑ a ∈ undecided U, (U a).card := by
  classical
  unfold fracVars
  rw [Finset.card_filter]
  have h1 :
      (∑ p : Fin n × Fin m, if p.1 ∈ undecided U ∧ p.2 ∈ U p.1 then 1 else 0) =
        ∑ a : Fin n, ∑ i : Fin m, if a ∈ undecided U ∧ i ∈ U a then 1 else 0 := by
    exact Fintype.sum_prod_type _
  rw [h1]
  have h2 :
      (∑ a : Fin n, ∑ i : Fin m, if a ∈ undecided U ∧ i ∈ U a then 1 else 0) =
        ∑ a : Fin n, if a ∈ undecided U then (U a).card else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ undecided U
    · rw [ite_eq_left ha]
      simp only [ha, true_and, Finset.sum_boole, Nat.cast_id]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [ite_eq_right ha]
      simp [ha]
  rw [h2, Finset.sum_ite_mem, Finset.univ_inter]

private lemma two_mul_undecided_le_fracVars (U : Fin n → Finset (Fin m)) :
    2 * (undecided U).card ≤ (fracVars U).card := by
  rw [fracVars_card]
  calc
    2 * (undecided U).card = ∑ _a ∈ undecided U, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ undecided U, (U a).card := by
      refine Finset.sum_le_sum fun a ha => ?_
      exact (Finset.mem_filter.mp ha).2

private lemma card_eq_one_of_not_undecided {U : Fin n → Finset (Fin m)}
    {w : Fin n → Fin m → ℝ} (hw_sum : ∀ a, ∑ i ∈ U a, w a i = 1)
    {a : Fin n} (ha : a ∉ undecided U) :
    (U a).card = 1 := by
  have hne : (U a).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hw_sum a
    rw [hemp, Finset.sum_empty] at h0
    norm_num at h0
  have hpos : 1 ≤ (U a).card := Finset.one_le_card.mpr hne
  have hlt : ¬ (2 ≤ (U a).card) := by
    intro h2
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h2⟩)
  omega

private lemma exists_ker_dir (U : Fin n → Finset (Fin m))
    (load : Fin n → Fin m → Fin n → ℕ) (B : Finset (Fin n))
    (w : Fin n → Fin m → ℝ)
    (hdim : (undecided U).card + (tightRows U load B w).card < (fracVars U).card) :
    ∃ d : Fin n → Fin m → ℝ,
      (∀ a i, (a, i) ∉ fracVars U → d a i = 0) ∧
      (∀ a, ∑ i ∈ U a, d a i = 0) ∧
      (∀ v ∈ tightRows U load B w, ∑ a, ∑ i ∈ U a, d a i * (load a i v : ℝ) = 0) ∧
      (∃ p ∈ fracVars U, d p.1 p.2 < 0) := by
  classical
  set A := undecided U
  set T := tightRows U load B w
  set F := fracVars U
  let L : (F → ℝ) →ₗ[ℝ] (A → ℝ) × (T → ℝ) :=
    { toFun := fun x =>
        (fun a => ∑ i : Fin m, if h : (a.1, i) ∈ F then x ⟨(a.1, i), h⟩ else 0,
         fun v => ∑ p : F, x p * (load p.1.1 p.1.2 v.1 : ℝ))
      map_add' := fun x y => by
        apply Prod.ext
        · ext a
          simp only [Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        · ext v
          simp only [Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        apply Prod.ext
        · ext a
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        · ext v
          simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have h1 : Module.finrank ℝ (F → ℝ) = F.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    have h2 : Module.finrank ℝ ((A → ℝ) × (T → ℝ)) = A.card + T.card := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_coe, Fintype.card_coe]
    rw [h1, h2] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨x, y, hLxy, hxy⟩ := hnotinj
  let z : F → ℝ := x - y
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hxy
  have hLz : L z = 0 := by
    show L (x - y) = 0
    rw [map_sub, hLxy, sub_self]
  let d : Fin n → Fin m → ℝ := fun a i => if h : (a, i) ∈ F then z ⟨(a, i), h⟩ else 0
  have hd_out : ∀ a i, (a, i) ∉ F → d a i = 0 := fun a i h => dite_eq_right h
  have hd_sum : ∀ a, ∑ i ∈ U a, d a i = 0 := by
    intro a
    by_cases ha : a ∈ A
    · have hLa := congrFun (congrArg Prod.fst hLz) ⟨a, ha⟩
      have hLa' : (∑ i : Fin m, d a i) = 0 := hLa
      rw [← hLa']
      refine Finset.sum_subset (Finset.subset_univ (U a)) fun i _ hi => ?_
      apply hd_out
      intro hmem
      exact hi (Finset.mem_filter.mp hmem).2.2
    · refine Finset.sum_eq_zero fun i _ => ?_
      apply hd_out
      intro hmem
      exact ha (Finset.mem_filter.mp hmem).2.1
  have hd_tight : ∀ v ∈ T, ∑ a, ∑ i ∈ U a, d a i * (load a i v : ℝ) = 0 := by
    intro v hv
    have hLv := congrFun (congrArg Prod.snd hLz) ⟨v, hv⟩
    have hLv' : (∑ p : F, z p * (load p.1.1 p.1.2 v : ℝ)) = 0 := hLv
    rw [← hLv']
    have h1 :
        (∑ a : Fin n, ∑ i ∈ U a, d a i * (load a i v : ℝ)) =
          ∑ a : Fin n, ∑ i : Fin m, d a i * (load a i v : ℝ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_subset (Finset.subset_univ (U a)) fun i _ hi => ?_
      have h0 : d a i = 0 := hd_out a i (fun hmem => hi (Finset.mem_filter.mp hmem).2.2)
      rw [h0, zero_mul]
    rw [h1]
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin m => d p.1 p.2 * (load p.1 p.2 v : ℝ))]
    have h2 :
        (∑ p : Fin n × Fin m, d p.1 p.2 * (load p.1 p.2 v : ℝ)) =
          ∑ p ∈ F, d p.1 p.2 * (load p.1 p.2 v : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ F) fun p _ hp => ?_
      rw [hd_out p.1 p.2 hp, zero_mul]
    rw [h2, ← Finset.sum_attach F (fun p => d p.1 p.2 * (load p.1 p.2 v : ℝ))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [d, dite_eq_left p.2]
  have hd_neg : ∃ p ∈ F, d p.1 p.2 < 0 := by
    have hex : ∃ p : F, z p ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz_ne (funext hall)
    obtain ⟨p0, hp0⟩ := hex
    have hdp0 : d p0.1.1 p0.1.2 ≠ 0 := by
      simpa [d, dite_eq_left p0.2] using hp0
    by_cases hlt : d p0.1.1 p0.1.2 < 0
    · exact ⟨p0.1, p0.2, hlt⟩
    · have hpos : 0 < d p0.1.1 p0.1.2 := lt_of_le_of_ne (not_lt.mp hlt) hdp0.symm
      have ha0 : p0.1.1 ∈ A := (Finset.mem_filter.mp p0.2).2.1
      have hi0 : p0.1.2 ∈ U p0.1.1 := (Finset.mem_filter.mp p0.2).2.2
      by_contra hnoneg
      push Not at hnoneg
      have hnn : ∀ i ∈ U p0.1.1, 0 ≤ d p0.1.1 i := by
        intro i hi
        have hmem : (p0.1.1, i) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, hi⟩
        exact hnoneg (p0.1.1, i) hmem
      have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hd_sum p0.1.1) p0.1.2 hi0
      linarith
  exact ⟨d, hd_out, hd_sum, hd_tight, hd_neg⟩

private lemma step_move (U : Fin n → Finset (Fin m))
    (load : Fin n → Fin m → Fin n → ℕ) (B : Finset (Fin n))
    (w : Fin n → Fin m → ℝ)
    (hw_pos : ∀ a i, i ∈ U a → 0 < w a i)
    (hw_sum : ∀ a, ∑ i ∈ U a, w a i = 1)
    (hB_load : ∀ v ∈ B, loadSum U load w v ≤ 8)
    (hdim : (undecided U).card + (tightRows U load B w).card < (fracVars U).card) :
    (∃ (U' : Fin n → Finset (Fin m)) (w' : Fin n → Fin m → ℝ),
      (∀ a, U' a ⊆ U a) ∧
      (∑ a, (U' a).card) < (∑ a, (U a).card) ∧
      (∀ a i, i ∈ U' a → 0 < w' a i) ∧
      (∀ a, ∑ i ∈ U' a, w' a i = 1) ∧
      (∀ v ∈ B, loadSum U' load w' v ≤ 8)) ∨
    (∃ w' : Fin n → Fin m → ℝ,
      (∀ a i, i ∈ U a → 0 < w' a i) ∧
      (∀ a, ∑ i ∈ U a, w' a i = 1) ∧
      (∀ v ∈ B, loadSum U load w' v ≤ 8) ∧
      (B \ tightRows U load B w').card < (B \ tightRows U load B w).card) := by
  classical
  obtain ⟨d, hd_out, hd_sum, hd_tight, ⟨p0, hp0F, hp0_neg⟩⟩ := exists_ker_dir U load B w hdim
  set F := fracVars U
  set T := tightRows U load B w
  let Δ : Fin n → ℝ := fun v => ∑ a, ∑ i ∈ U a, d a i * (load a i v : ℝ)
  let S1 : Finset (Fin n × Fin m) := F.filter (fun p => d p.1 p.2 < 0)
  have hS1_ne : S1.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0F, hp0_neg⟩⟩
  obtain ⟨p1, hp1S1, hp1_min⟩ := S1.exists_min_image (fun p => w p.1 p.2 / (-d p.1 p.2)) hS1_ne
  have hp1F : p1 ∈ F := (Finset.mem_filter.mp hp1S1).1
  have hp1_neg : d p1.1 p1.2 < 0 := (Finset.mem_filter.mp hp1S1).2
  have hp1_U : p1.2 ∈ U p1.1 := (Finset.mem_filter.mp hp1F).2.2
  set t1 : ℝ := w p1.1 p1.2 / (-d p1.1 p1.2)
  have ht1_pos : 0 < t1 := div_pos (hw_pos p1.1 p1.2 hp1_U) (by linarith)
  let S2 : Finset (Fin n) := (B \ T).filter (fun v => 0 < Δ v)
  have hload_lin : ∀ (t : ℝ) (v : Fin n),
      loadSum U load (fun a i => w a i + t * d a i) v = loadSum U load w v + t * Δ v := by
    intro t v
    unfold loadSum
    simp only [Δ, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_lin : ∀ (t : ℝ) (a : Fin n),
      (∑ i ∈ U a, (w a i + t * d a i)) = 1 := by
    intro t a
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum a, hd_sum a, mul_zero, add_zero]
  have hdrop : ∀ (t : ℝ), 0 ≤ t →
      (∀ a i, i ∈ U a → 0 ≤ w a i + t * d a i) →
      (∀ v ∈ B, loadSum U load (fun a i => w a i + t * d a i) v ≤ 8) →
      w p1.1 p1.2 + t * d p1.1 p1.2 = 0 →
      ∃ (U' : Fin n → Finset (Fin m)) (w' : Fin n → Fin m → ℝ),
        (∀ a, U' a ⊆ U a) ∧
        (∑ a, (U' a).card) < (∑ a, (U a).card) ∧
        (∀ a i, i ∈ U' a → 0 < w' a i) ∧
        (∀ a, ∑ i ∈ U' a, w' a i = 1) ∧
        (∀ v ∈ B, loadSum U' load w' v ≤ 8) := by
    intro t _ hnn hB' hp1_zero
    let w' : Fin n → Fin m → ℝ := fun a i => w a i + t * d a i
    let U' : Fin n → Finset (Fin m) := fun a => (U a).filter (fun i => 0 < w' a i)
    refine ⟨U', w', fun a => Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
    · refine Finset.sum_lt_sum (fun a _ => Finset.card_le_card (Finset.filter_subset _ _)) ?_
      refine ⟨p1.1, Finset.mem_univ _, ?_⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : p1.2 ∈ U' p1.1 := by rw [heq]; exact hp1_U
      have hpos' : 0 < w' p1.1 p1.2 := (Finset.mem_filter.mp hmem).2
      linarith
    · intro a i hi
      exact (Finset.mem_filter.mp hi).2
    · intro a
      have heq : (∑ i ∈ U' a, w' a i) = ∑ i ∈ U a, w' a i := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiU hiU' => ?_
        have hle0 : w' a i ≤ 0 := by
          by_contra hpos'
          exact hiU' (Finset.mem_filter.mpr ⟨hiU, not_le.mp hpos'⟩)
        have hge0 : 0 ≤ w' a i := hnn a i hiU
        linarith
      rw [heq]
      exact hsum_lin t a
    · intro v hv
      have heq : loadSum U' load w' v = loadSum U load w' v := by
        unfold loadSum
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiU hiU' => ?_
        have hle0 : w' a i ≤ 0 := by
          by_contra hpos'
          exact hiU' (Finset.mem_filter.mpr ⟨hiU, not_le.mp hpos'⟩)
        have hge0 : 0 ≤ w' a i := hnn a i hiU
        have h0 : w' a i = 0 := by linarith
        rw [h0, zero_mul]
      rw [heq]
      exact hB' v hv
  have hnn_of_le_t1 : ∀ (t : ℝ), 0 ≤ t → t ≤ t1 → ∀ a i, i ∈ U a → 0 ≤ w a i + t * d a i := by
    intro t ht0 htt1 a i hi
    by_cases hneg : d a i < 0
    · have hF : (a, i) ∈ F := by
        by_contra hnotF
        have h0 := hd_out a i hnotF
        linarith
      have hS1 : (a, i) ∈ S1 := Finset.mem_filter.mpr ⟨hF, hneg⟩
      have hle : t ≤ w a i / (-d a i) := le_trans htt1 (hp1_min (a, i) hS1)
      have hposd : 0 < -d a i := by linarith
      have hmul := (le_div_iff₀ hposd).mp hle
      linarith
    · have hge : 0 ≤ d a i := not_lt.mp hneg
      have hposw : 0 < w a i := hw_pos a i hi
      nlinarith
  by_cases hS2 : S2.Nonempty
  · obtain ⟨v2, hv2S2, hv2_min⟩ := S2.exists_min_image (fun v => (8 - loadSum U load w v) / Δ v) hS2
    have hv2_BT : v2 ∈ B \ T := (Finset.mem_filter.mp hv2S2).1
    have hv2_B : v2 ∈ B := (Finset.mem_sdiff.mp hv2_BT).1
    have hv2_notT : v2 ∉ T := (Finset.mem_sdiff.mp hv2_BT).2
    have hv2_Δ : 0 < Δ v2 := (Finset.mem_filter.mp hv2S2).2
    have hv2_lt : loadSum U load w v2 < 8 := by
      refine lt_of_le_of_ne (hB_load v2 hv2_B) ?_
      intro heq
      exact hv2_notT (mem_tightRows.mpr ⟨hv2_B, heq⟩)
    set t2 : ℝ := (8 - loadSum U load w v2) / Δ v2
    have ht2_pos : 0 < t2 := div_pos (by linarith) hv2_Δ
    have hB_of_le_t2 : ∀ (t : ℝ), 0 ≤ t → t ≤ t2 →
        ∀ v ∈ B, loadSum U load (fun a i => w a i + t * d a i) v ≤ 8 := by
      intro t ht0 htt2 v hvB
      rw [hload_lin t v]
      by_cases hvT : v ∈ T
      · have hΔ0 : Δ v = 0 := hd_tight v hvT
        have hv8 : loadSum U load w v = 8 := (mem_tightRows.mp hvT).2
        rw [hΔ0, hv8, mul_zero, add_zero]
      · by_cases hΔpos : 0 < Δ v
        · have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvB, hvT⟩, hΔpos⟩
          have hle : t ≤ (8 - loadSum U load w v) / Δ v := le_trans htt2 (hv2_min v hvS2)
          have hmul := (le_div_iff₀ hΔpos).mp hle
          linarith
        · have hΔle : Δ v ≤ 0 := not_lt.mp hΔpos
          have hvle : loadSum U load w v ≤ 8 := hB_load v hvB
          nlinarith
    by_cases ht12 : t1 ≤ t2
    · left
      have hp1z : w p1.1 p1.2 + t1 * d p1.1 p1.2 = 0 := by
        have hne : d p1.1 p1.2 ≠ 0 := hp1_neg.ne
        simp only [t1]
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
        ring
      exact hdrop t1 ht1_pos.le (hnn_of_le_t1 t1 ht1_pos.le le_rfl)
        (hB_of_le_t2 t1 ht1_pos.le ht12) hp1z
    · right
      have ht21 : t2 < t1 := not_le.mp ht12
      let w' : Fin n → Fin m → ℝ := fun a i => w a i + t2 * d a i
      refine ⟨w', ?_, hsum_lin t2, hB_of_le_t2 t2 ht2_pos.le le_rfl, ?_⟩
      · intro a i hi
        by_cases hneg : d a i < 0
        · have hF : (a, i) ∈ F := by
            by_contra hnotF
            have h0 := hd_out a i hnotF
            linarith
          have hS1 : (a, i) ∈ S1 := Finset.mem_filter.mpr ⟨hF, hneg⟩
          have hlt : t2 < w a i / (-d a i) := lt_of_lt_of_le ht21 (hp1_min (a, i) hS1)
          have hposd : 0 < -d a i := by linarith
          have hmul := (lt_div_iff₀ hposd).mp hlt
          dsimp only [w']
          linarith
        · have hge : 0 ≤ d a i := not_lt.mp hneg
          have hposw : 0 < w a i := hw_pos a i hi
          dsimp only [w']
          nlinarith
      · have hsub : B \ tightRows U load B w' ⊂ B \ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro v hv
            rw [Finset.mem_sdiff] at hv ⊢
            refine ⟨hv.1, fun hvT => hv.2 ?_⟩
            rw [mem_tightRows]
            refine ⟨hv.1, ?_⟩
            have hΔ0 : Δ v = 0 := hd_tight v hvT
            rw [hload_lin t2 v, hΔ0, mul_zero, add_zero]
            exact (mem_tightRows.mp hvT).2
          · intro heq
            have hv2_in : v2 ∈ B \ tightRows U load B w' := by rw [heq]; exact hv2_BT
            have hv2_not : v2 ∉ tightRows U load B w' := (Finset.mem_sdiff.mp hv2_in).2
            apply hv2_not
            rw [mem_tightRows]
            refine ⟨hv2_B, ?_⟩
            rw [hload_lin t2 v2]
            have hne : Δ v2 ≠ 0 := hv2_Δ.ne'
            simp only [t2]
            rw [div_mul_cancel₀ _ hne]
            ring
        exact Finset.card_lt_card hsub
  · left
    have hB' : ∀ v ∈ B, loadSum U load (fun a i => w a i + t1 * d a i) v ≤ 8 := by
      intro v hvB
      rw [hload_lin t1 v]
      by_cases hvT : v ∈ T
      · have hΔ0 : Δ v = 0 := hd_tight v hvT
        have hv8 : loadSum U load w v = 8 := (mem_tightRows.mp hvT).2
        rw [hΔ0, hv8, mul_zero, add_zero]
      · have hΔle : Δ v ≤ 0 := by
          by_contra hΔpos
          exact hS2 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvB, hvT⟩, not_le.mp hΔpos⟩⟩
        have hvle : loadSum U load w v ≤ 8 := hB_load v hvB
        nlinarith
    have hp1z : w p1.1 p1.2 + t1 * d p1.1 p1.2 = 0 := by
      have hne : d p1.1 p1.2 ≠ 0 := hp1_neg.ne
      simp only [t1]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
      ring
    exact hdrop t1 ht1_pos.le (hnn_of_le_t1 t1 ht1_pos.le le_rfl) hB' hp1z

private lemma push_to_vertex (k : ℕ) :
    ∀ (U : Fin n → Finset (Fin m)) (load : Fin n → Fin m → Fin n → ℕ) (B : Finset (Fin n))
      (w : Fin n → Fin m → ℝ),
      (B \ tightRows U load B w).card ≤ k →
      (∀ a i, i ∈ U a → 0 < w a i) →
      (∀ a, ∑ i ∈ U a, w a i = 1) →
      (∀ v ∈ B, loadSum U load w v ≤ 8) →
      (∃ (U' : Fin n → Finset (Fin m)) (w' : Fin n → Fin m → ℝ),
        (∀ a, U' a ⊆ U a) ∧
        (∑ a, (U' a).card) < (∑ a, (U a).card) ∧
        (∀ a i, i ∈ U' a → 0 < w' a i) ∧
        (∀ a, ∑ i ∈ U' a, w' a i = 1) ∧
        (∀ v ∈ B, loadSum U' load w' v ≤ 8)) ∨
      (∃ w' : Fin n → Fin m → ℝ,
        (∀ a i, i ∈ U a → 0 < w' a i) ∧
        (∀ a, ∑ i ∈ U a, w' a i = 1) ∧
        (∀ v ∈ B, loadSum U load w' v ≤ 8) ∧
        (fracVars U).card ≤ (undecided U).card + (tightRows U load B w').card) := by
  induction k with
  | zero =>
    intro U load B w hk hw_pos hw_sum hB_load
    by_cases hdim : (undecided U).card + (tightRows U load B w).card < (fracVars U).card
    · rcases step_move U load B w hw_pos hw_sum hB_load hdim with hdrop | ⟨w', _, _, _, hlt⟩
      · exact Or.inl hdrop
      · omega
    · exact Or.inr ⟨w, hw_pos, hw_sum, hB_load, not_lt.mp hdim⟩
  | succ k ih =>
    intro U load B w hk hw_pos hw_sum hB_load
    by_cases hdim : (undecided U).card + (tightRows U load B w).card < (fracVars U).card
    · rcases step_move U load B w hw_pos hw_sum hB_load hdim with
        hdrop | ⟨w', hw'_pos, hw'_sum, hB'_load, hlt⟩
      · exact Or.inl hdrop
      · exact ih U load B w' (by omega) hw'_pos hw'_sum hB'_load
    · exact Or.inr ⟨w, hw_pos, hw_sum, hB_load, not_lt.mp hdim⟩

private lemma rounding_ind (N : ℕ) :
    ∀ (U : Fin n → Finset (Fin m)) (load : Fin n → Fin m → Fin n → ℕ) (B : Finset (Fin n))
      (w : Fin n → Fin m → ℝ),
      B.card + ∑ a, (U a).card ≤ N →
      (∀ a i, ∑ v : Fin n, load a i v = 2) →
      (∀ a i, i ∈ U a → 0 < w a i) →
      (∀ a, ∑ i ∈ U a, w a i = 1) →
      (∀ v ∈ B, loadSum U load w v ≤ 8) →
      (∀ v, v ∉ B → ∀ pick : Fin n → Fin m, (∀ a, pick a ∈ U a) → ∑ a, load a (pick a) v ≤ 12) →
      ∃ pick : Fin n → Fin m, (∀ a, pick a ∈ U a) ∧ ∀ v, ∑ a, load a (pick a) v ≤ 12 := by
  classical
  induction N with
  | zero =>
    intro U load B w hN _ _ hw_sum _ _
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun v => Fin.elim0 v⟩
    · have ha0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hne : (U ha0).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have h0 := hw_sum ha0
        rw [hemp, Finset.sum_empty] at h0
        norm_num at h0
      have hpos : 0 < (U ha0).card := Finset.card_pos.mpr hne
      have hle : (U ha0).card ≤ ∑ a, (U a).card :=
        Finset.single_le_sum (f := fun a => (U a).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ha0)
      omega
  | succ N ih =>
    intro U load B w hN hload_sum hw_pos hw_sum hB_load hnotB
    by_cases hA : (undecided U).Nonempty
    · rcases push_to_vertex (B \ tightRows U load B w).card U load B w le_rfl
        hw_pos hw_sum hB_load with
        ⟨U', w', hsub, hlt, hw'_pos, hw'_sum, hB'_load⟩ |
        ⟨w', hw'_pos, hw'_sum, hB'_load, hrank⟩
      · have hnotB' : ∀ v, v ∉ B → ∀ pick : Fin n → Fin m,
            (∀ a, pick a ∈ U' a) → ∑ a, load a (pick a) v ≤ 12 :=
          fun v hv pick hpick => hnotB v hv pick (fun a => hsub a (hpick a))
        obtain ⟨pick, hpick, hpick_load⟩ :=
          ih U' load B w' (by omega) hload_sum hw'_pos hw'_sum hB'_load hnotB'
        exact ⟨pick, fun a => hsub a (hpick a), hpick_load⟩
      · set T := tightRows U load B w'
        set F := fracVars U
        set A := undecided U
        have h2A : 2 * A.card ≤ F.card := two_mul_undecided_le_fracVars U
        have hApos : 1 ≤ A.card := Finset.one_le_card.mpr hA
        have hF_le_2T : F.card ≤ 2 * T.card := by omega
        have hT_ne : T.Nonempty := by
          refine Finset.card_pos.mp ?_
          omega
        have hdouble :
            (∑ v ∈ T, ∑ p ∈ F, load p.1 p.2 v) ≤ 4 * T.card := by
          calc
            (∑ v ∈ T, ∑ p ∈ F, load p.1 p.2 v)
                ≤ ∑ v : Fin n, ∑ p ∈ F, load p.1 p.2 v := by
                    refine Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = ∑ p ∈ F, ∑ v : Fin n, load p.1 p.2 v := Finset.sum_comm
            _ = ∑ _p ∈ F, 2 := Finset.sum_congr rfl fun p _ => hload_sum p.1 p.2
            _ = 2 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ 4 * T.card := by omega
        have hex_v : ∃ v ∈ T, (∑ p ∈ F, load p.1 p.2 v) ≤ 4 := by
          by_contra hall
          push Not at hall
          have hge : 5 * T.card ≤ ∑ v ∈ T, ∑ p ∈ F, load p.1 p.2 v := by
            calc
              5 * T.card = ∑ _v ∈ T, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ v ∈ T, ∑ p ∈ F, load p.1 p.2 v :=
                  Finset.sum_le_sum fun v hv => hall v hv
          have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr hT_ne
          omega
        obtain ⟨vStar, hvStarT, hvStar_le4⟩ := hex_v
        have hvStarB : vStar ∈ B := (mem_tightRows.mp hvStarT).1
        let B' := B.erase vStar
        have hB'_card : B'.card + ∑ a, (U a).card ≤ N := by
          have hltB : B'.card < B.card := Finset.card_erase_lt_of_mem hvStarB
          omega
        have hB'_load2 : ∀ v ∈ B', loadSum U load w' v ≤ 8 :=
          fun v hv => hB'_load v (Finset.mem_of_mem_erase hv)
        have hnotB' : ∀ v, v ∉ B' → ∀ pick : Fin n → Fin m,
            (∀ a, pick a ∈ U a) → ∑ a, load a (pick a) v ≤ 12 := by
          intro v hv pick hpick
          by_cases hveq : v = vStar
          · rw [hveq]
            have hsplit :
                (∑ a : Fin n, load a (pick a) vStar) =
                  (∑ a ∈ Finset.univ.filter (fun a => a ∈ A), load a (pick a) vStar) +
                    (∑ a ∈ Finset.univ.filter (fun a => a ∉ A), load a (pick a) vStar) := by
              rw [Finset.sum_filter_add_sum_filter_not]
            have hpartA :
                (∑ a ∈ Finset.univ.filter (fun a => a ∈ A), load a (pick a) vStar) ≤ 4 := by
              have hfiltA : Finset.univ.filter (fun a => a ∈ A) = A := by ext a; simp
              rw [hfiltA]
              have hinj :
                  (∑ a ∈ A, load a (pick a) vStar) =
                    ∑ p ∈ A.image (fun a => (a, pick a)), load p.1 p.2 vStar := by
                symm
                refine Finset.sum_image ?_
                intro a1 _ a2 _ hEq
                exact congrArg Prod.fst hEq
              rw [hinj]
              have hsubF : A.image (fun a => (a, pick a)) ⊆ F := by
                intro p hp
                obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hp
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA, hpick a⟩
              calc
                (∑ p ∈ A.image (fun a => (a, pick a)), load p.1 p.2 vStar)
                    ≤ ∑ p ∈ F, load p.1 p.2 vStar :=
                        Finset.sum_le_sum_of_subset hsubF
                _ ≤ 4 := hvStar_le4
            have hpartNotA :
                (∑ a ∈ Finset.univ.filter (fun a => a ∉ A), load a (pick a) vStar) ≤ 8 := by
              have hR :
                  ((∑ a ∈ Finset.univ.filter (fun a => a ∉ A), load a (pick a) vStar : ℕ) : ℝ) ≤ 8 := by
                push_cast
                have hterm : ∀ a ∈ Finset.univ.filter (fun a => a ∉ A),
                    (load a (pick a) vStar : ℝ) = ∑ i ∈ U a, w' a i * (load a i vStar : ℝ) := by
                  intro a ha
                  have hnotA : a ∉ A := (Finset.mem_filter.mp ha).2
                  have hcard1 : (U a).card = 1 := card_eq_one_of_not_undecided hw'_sum hnotA
                  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard1
                  have hpeq : pick a = i0 := by
                    have hm := hpick a
                    rw [hi0, Finset.mem_singleton] at hm
                    exact hm
                  have hw1 : w' a i0 = 1 := by
                    have hs := hw'_sum a
                    rw [hi0, Finset.sum_singleton] at hs
                    exact hs
                  rw [hi0, Finset.sum_singleton, hpeq, hw1, one_mul]
                rw [Finset.sum_congr rfl hterm]
                have hle_all :
                    (∑ a ∈ Finset.univ.filter (fun a => a ∉ A),
                        ∑ i ∈ U a, w' a i * (load a i vStar : ℝ)) ≤
                      loadSum U load w' vStar := by
                  unfold loadSum
                  refine Finset.sum_le_univ_sum_of_nonneg fun a => ?_
                  refine Finset.sum_nonneg fun i hi => ?_
                  exact mul_nonneg (hw'_pos a i hi).le (Nat.cast_nonneg _)
                exact le_trans hle_all (hB'_load vStar hvStarB)
              exact_mod_cast hR
            omega
          · have hvnotB : v ∉ B := by
              intro hvB
              exact hv (Finset.mem_erase.mpr ⟨hveq, hvB⟩)
            exact hnotB v hvnotB pick hpick
        exact ih U load B' w' hB'_card hload_sum hw'_pos hw'_sum hB'_load2 hnotB'
    · have hall1 : ∀ a : Fin n, (U a).card = 1 := by
        intro a
        apply card_eq_one_of_not_undecided hw_sum
        intro haA
        exact hA ⟨a, haA⟩
      have hex : ∀ a : Fin n, ∃ i : Fin m, U a = {i} := fun a => Finset.card_eq_one.mp (hall1 a)
      choose pick hpick_eq using hex
      refine ⟨pick, ?_, ?_⟩
      · intro a
        rw [hpick_eq a]
        exact Finset.mem_singleton_self _
      · intro v
        by_cases hvB : v ∈ B
        · have hR : ((∑ a : Fin n, load a (pick a) v : ℕ) : ℝ) ≤ 8 := by
            push_cast
            have hterm : ∀ a : Fin n,
                (load a (pick a) v : ℝ) = ∑ i ∈ U a, w a i * (load a i v : ℝ) := by
              intro a
              have hw1 : w a (pick a) = 1 := by
                have hs := hw_sum a
                rw [hpick_eq a, Finset.sum_singleton] at hs
                exact hs
              rw [hpick_eq a, Finset.sum_singleton, hw1, one_mul]
            rw [Finset.sum_congr rfl fun a _ => hterm a]
            exact hB_load v hvB
          have h8 : (∑ a : Fin n, load a (pick a) v) ≤ 8 := by exact_mod_cast hR
          omega
        · exact hnotB v hvB pick (fun a => by rw [hpick_eq a]; exact Finset.mem_singleton_self _)

private lemma rounding_main {n m : ℕ}
    (S : Fin n → Finset (Fin m))
    (load : Fin n → Fin m → Fin n → ℕ)
    (hload_sum : ∀ a i, ∑ v : Fin n, load a i v = 2)
    (w : Fin n → Fin m → ℝ)
    (hw_nn : ∀ a i, i ∈ S a → 0 ≤ w a i)
    (hw_sum : ∀ a, ∑ i ∈ S a, w a i = 1)
    (hw_load : ∀ v, ∑ a, ∑ i ∈ S a, w a i * (load a i v : ℝ) ≤ 8) :
    ∃ pick : Fin n → Fin m, (∀ a, pick a ∈ S a) ∧
      ∀ v, ∑ a, load a (pick a) v ≤ 12 := by
  classical
  let U0 : Fin n → Finset (Fin m) := fun a => (S a).filter (fun i => 0 < w a i)
  have hU0_sub : ∀ a, U0 a ⊆ S a := fun a => Finset.filter_subset _ _
  have hw_pos : ∀ a i, i ∈ U0 a → 0 < w a i := fun a i hi => (Finset.mem_filter.mp hi).2
  have hw0_sum : ∀ a, ∑ i ∈ U0 a, w a i = 1 := by
    intro a
    have heq : (∑ i ∈ U0 a, w a i) = ∑ i ∈ S a, w a i := by
      refine Finset.sum_subset (hU0_sub a) fun i hiS hiU => ?_
      have hle0 : w a i ≤ 0 := by
        by_contra hpos
        exact hiU (Finset.mem_filter.mpr ⟨hiS, not_le.mp hpos⟩)
      have hge0 : 0 ≤ w a i := hw_nn a i hiS
      linarith
    rw [heq, hw_sum a]
  have hB0_load : ∀ v ∈ (Finset.univ : Finset (Fin n)), loadSum U0 load w v ≤ 8 := by
    intro v _
    have heq : loadSum U0 load w v = ∑ a, ∑ i ∈ S a, w a i * (load a i v : ℝ) := by
      unfold loadSum
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_subset (hU0_sub a) fun i hiS hiU => ?_
      have hle0 : w a i ≤ 0 := by
        by_contra hpos
        exact hiU (Finset.mem_filter.mpr ⟨hiS, not_le.mp hpos⟩)
      have hge0 : 0 ≤ w a i := hw_nn a i hiS
      have h0 : w a i = 0 := by linarith
      rw [h0, zero_mul]
    rw [heq]
    exact hw_load v
  have hnotB0 : ∀ v, v ∉ (Finset.univ : Finset (Fin n)) →
      ∀ pick : Fin n → Fin m, (∀ a, pick a ∈ U0 a) → ∑ a, load a (pick a) v ≤ 12 := by
    intro v hv
    exact False.elim (hv (Finset.mem_univ v))
  obtain ⟨pick, hpick, hpick_load⟩ :=
    rounding_ind ((Finset.univ : Finset (Fin n)).card + ∑ a, (U0 a).card)
      U0 load Finset.univ w le_rfl hload_sum hw_pos hw0_sum hB0_load hnotB0
  exact ⟨pick, fun a => hU0_sub a (hpick a), hpick_load⟩

end Setup

end SmoothTriplesTwoEndpointLoadRoundingAux

theorem Conjectures.Erdos.SmoothTriplesTwoEndpointLoadRounding : (by
  classical
  exact ∀ (n m : ℕ) (S : Fin n → Finset (Fin m))
    (l r : Fin n → Fin m → Fin n) (w : Fin n → Fin m → ℝ),
    let load := fun (a : Fin n) (i : Fin m) (v : Fin n) =>
      (if l a i = v then 1 else 0 : ℕ) + (if r a i = v then 1 else 0)
    (∀ a i, i ∈ S a → 0 ≤ w a i) →
    (∀ a, ∑ i ∈ S a, w a i = 1) →
    (∀ v, ∑ a, ∑ i ∈ S a, w a i * (load a i v : ℝ) ≤ 8) →
    ∃ pick : Fin n → Fin m, (∀ a, pick a ∈ S a) ∧
      ∀ v, ∑ a, load a (pick a) v ≤ 12) := by
  intro n m S l r w
  dsimp only
  intro hw_nn hw_sum hw_load
  have hload_sum : ∀ (a : Fin n) (i : Fin m),
      (∑ v : Fin n, ((if l a i = v then 1 else 0 : ℕ) + (if r a i = v then 1 else 0))) = 2 := by
    intro a i
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq]
  exact SmoothTriplesTwoEndpointLoadRoundingAux.rounding_main S
    (fun a i v => (if l a i = v then 1 else 0 : ℕ) + (if r a i = v then 1 else 0))
    hload_sum w hw_nn hw_sum hw_load
