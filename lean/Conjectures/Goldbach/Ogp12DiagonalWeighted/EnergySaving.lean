import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIResidual
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIDiscard
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMajorArc

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
open scoped Classical
noncomputable section

def cleanQ (X θ G : ℝ) (c : ℕ → ℕ) : Finset ℕ :=
  (unitModuli X θ c).filter fun q => tau q ≤ G ^ 4

def cleanW_Q (a b : ℕ) (Q : FormQuad) (X θ G : ℝ) : Finset (ℤ × ℤ) :=
  (directionsQ a b Q X θ).filter fun w => tau (radForm Q.2.1 w) ≤ G

lemma frozenBandQ_eq_mobiusBandQ (a b : ℕ) (Q : FormQuad) (X A : ℝ) :
    frozenBandQ a b Q X A = mobiusBandQ a b Q.1 true (largeCut X) ⌊A ^ 2⌋₊ := by
  ext z
  simp [frozenBandQ, mobiusBandQ, and_assoc]

lemma frozenBandQ_eq_mobiusBandForm (a b : ℕ) (Q : FormQuad) (X A : ℝ) :
    frozenBandQ a b Q X A = mobiusBandForm a b Q.1 true (largeCut X) ⌊A ^ 2⌋₊ := by
  ext z
  simp [frozenBandQ, mobiusBandForm, radForm, and_assoc]

lemma frozen_support_Q {a b : ℕ} {Q : FormQuad} (hA : IsReduced a b Q.1)
    {X A B : ℝ} (hs : A ^ 2 * B ^ 2 = X) {w z : ℤ × ℤ}
    (hw : (radForm Q.2.1 w : ℝ) ≤ B ^ 2) (hz : frozenBandQ a b Q X A z ≠ 0) :
    (radForm Q.2.1 w : ℝ) * radForm Q.1 z ≤ X := by
  rw [frozenBandQ_eq_mobiusBandQ] at hz
  have hn := (mem_discQ hA).mp (band_support_discQ hA true (largeCut X)
    (Nat.floor_le (sq_nonneg A)) hz)
  exact (mul_le_mul hw ((Nat.cast_le.mpr hn).trans (Nat.floor_le (sq_nonneg A)))
    (by positivity) (sq_nonneg _)).trans_eq ((mul_comm _ _).trans hs)

lemma assemble_block_Q {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hB : IsReduced a b Q.2.1)
    {X θ G F L R A B : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)}
    (e : Ambient X θ G F L) (hθ : θ < 1 / 8) (s : Scales X R A B F L)
    (hblog : 66 * Real.sqrt (b : ℝ) * Real.log X ≤ L)
    (hQ : Qset ⊆ cleanQ X θ G c) (hW : W ⊆ cleanW_Q a b Q X θ G)
    (hr : ∀ q ∈ Qset, R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) (hR : R ≤ X)
    (hbnd : ∀ w ∈ W, (radForm Q.2.1 w : ℝ) ≤ B ^ 2) :
    BlockQ a b Q X θ R (B ^ 2) L (packetWidth R A B L) Qset c W (frozenBandQ a b Q X A) := by
  obtain ⟨hl, _, hb', hr', ha', hx⟩ := s.ones
  have hg := e.fine
  have hw : W ⊆ directionsQ a b Q X θ := hW.trans (filter_subset _ _)
  have hq : Qset ⊆ unitModuli X θ c := hQ.trans (filter_subset _ _)
  have hf (w : ℤ × ℤ) (hw' : w ∈ W) (z : ℤ × ℤ) (hz : frozenBandQ a b Q X A z ≠ 0) :=
    frozen_support_Q hA s.size (hbnd w hw') hz
  have he : 0 < packetWidth R A B L := by unfold packetWidth; positivity
  refine ⟨⟨hx, by positivity, sq_nonneg _, by positivity, he, ?_, ?_, ?_, ?_, ?_⟩,
    hθ, hR, hq, hw, frozenBandQ_norm a b Q X A, hf⟩
  · exact fun w h => ⟨(directionQ_size hB (hw h)).1, hbnd w h,
      (mem_filter.mp (hW h)).2.trans ((le_self_pow₀ (by linarith : 1 ≤ G)
        (by decide : (4 : ℕ) ≠ 0)).trans e.cutoff)⟩
  · exact fun q h => ⟨hr q h, (mem_filter.mp (hq h)).2, (mem_filter.mp (hQ h)).2.trans e.cutoff⟩
  · intro q h w h'
    apply bandKernel_normal_Q e.logs he s.width_le _ (by positivity)
    have hsq : Real.sqrt X = A * B := by
      rw [← s.size, ← mul_pow, Real.sqrt_sq (by positivity)]
    rw [hsq, packetWidth]
    have h1 : Real.sqrt (b : ℝ) * (66 * Real.log X * (q : ℝ) * (radForm Q.2.1 w : ℝ)) =
        (66 * Real.sqrt (b : ℝ) * Real.log X) * (q : ℝ) * (radForm Q.2.1 w : ℝ) := by ring
    rw [h1]
    exact (mul_le_mul (mul_le_mul hblog (hr q h).2 (by positivity) (by positivity))
      (hbnd w h') (by positivity) (by positivity)).trans_eq (by field_simp)
  · rw [frozenBandQ_eq_mobiusBandQ]
    apply band_support_discQ hA
    exact (Nat.floor_le (sq_nonneg A)).trans ((le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ hb')).trans_eq s.size)
  · intro q _ w h
    refine ⟨fun z => ?_, fun z hz => ⟨hf w h z (maskQ_ne hz).2, (maskQ_ne hz).1⟩⟩
    unfold maskQ; split
    · exact frozenBandQ_norm a b Q X A z
    · simp

def netCostQ (a b : ℕ) (Q : FormQuad) (X G : ℝ) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : ℝ :=
  energyQ a b Q X q c w p - 2 * (droppedQ Q X G q c w).card

set_option maxRecDepth 4096 in
theorem narrow_packet_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ G F L : ℝ} {Qset : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)}
    (e : Ambient X θ G F L) (hθ : θ < 1 / 8)
    (hL : formConst a b ≤ L)
    (hphys : physLossQ a b X ≤ X * L ^ 2)
    (hblog : 66 * Real.sqrt (b : ℝ) * Real.log X ≤ L)
    (hmajor : ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
      diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) (frozenBandQ a b Q X A))
    (hQset : Qset ⊆ cleanQ X θ G c) (hW : W ⊆ cleanW_Q a b Q X θ G)
    (hc : ∀ q ∈ Qset, ∀ r ∈ Qset, bin G q = bin G r)
    (hd : ∀ w ∈ W, ∀ v ∈ W, bin G (radForm Q.2.1 w) = bin G (radForm Q.2.1 v)) :
    ∃ p : ℤ → ℂ, (∀ q ∈ Qset, ∀ w ∈ W, KernelQ b Q X q w p) ∧
      ∑ q ∈ Qset, ∑ w ∈ W, netCostQ a b Q X G q (c q) w p ≤ 2 * X / L := by
  have hx := e.size
  have hl := e.large
  have hg := e.fine
  rcases Qset.eq_empty_or_nonempty with rfl | hne
  · exact ⟨idle, by simp, by simp; positivity⟩
  rcases W.eq_empty_or_nonempty with rfl | hne'
  · exact ⟨idle, by simp, by simp; positivity⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image Qset id hne
  obtain ⟨v, hv, hvmax⟩ := exists_max_image W (radForm Q.2.1) hne'
  have hq (q : ℕ) (h : q ∈ Qset) : 1 ≤ q ∧ q ≤ ⌊X ^ θ⌋₊ :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp (hQset h)).1).1
  have hw (w : ℤ × ℤ) (h : w ∈ W) : w ∈ directionsQ a b Q X θ := (mem_filter.mp (hW h)).1
  have hp (w : ℤ × ℤ) (h : w ∈ W) := (directionQ_size hB (hw w h)).1
  let R := (r : ℝ)
  let B := Real.sqrt (radForm Q.2.1 v)
  let A := Real.sqrt X / B
  have hr' : 1 ≤ R := Nat.one_le_cast.mpr (hq r hr).1
  have hv' := hp v hv
  have hB_pos : 0 < B := by unfold B; positivity
  have hA_pos : 0 < A := by unfold A; positivity
  have hR : R ≤ X ^ θ := (Nat.cast_le.mpr (hq r hr).2).trans (Nat.floor_le (by positivity))
  have hRX := hR.trans ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ ≤ 1)).trans_eq
    (Real.rpow_one _))
  have hB₂ : B ^ 2 = radForm Q.2.1 v := Real.sq_sqrt (by positivity)
  have hs : A ^ 2 * B ^ 2 = X := by
    unfold A; rw [div_pow, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
  obtain ⟨_, _, _, hlo, hhi⟩ := (mem_filter.mp (hw v hv)).2
  have hlo' : X ^ (1 / 8 - θ) ≤ B ^ 2 := by
    rw [hB₂]; exact ((Nat.floor_lt (by positivity : 0 ≤ X ^ (1 / 8 - θ))).mp hlo).le
  have hhi' : B ^ 2 ≤ X ^ (3 / 8 : ℝ) := by rw [hB₂]; exact hhi.le
  obtain ⟨s, ha_big⟩ := e.scales hθ hr' hR hA_pos hB_pos hs hlo' hhi'
  have hq' (q : ℕ) (h : q ∈ Qset) : R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R := by
    refine ⟨?_, Nat.cast_le.mpr (hmax q h)⟩
    refine le_trans ?_ (bin_lower (by positivity) (hq q h).1 (hq r hr).1 (hc q h r hr))
    have h₂ : 2 ≤ G ^ 12 := hg.trans (le_self_pow₀ (by linarith : 1 ≤ G) (by decide))
    change R / 2 ≤ R - R / G ^ 12
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ R) (by norm_num) h₂]
  have hbnd (w : ℤ × ℤ) (h : w ∈ W) : (radForm Q.2.1 w : ℝ) ≤ B ^ 2 := by
    rw [hB₂]; exact Nat.cast_le.mpr (hvmax w h)
  have hlow (w : ℤ × ℤ) (h : w ∈ W) : B ^ 2 - B ^ 2 / G ^ 12 ≤ radForm Q.2.1 w := by
    rw [hB₂]; exact bin_lower (by positivity) (hp w h) hv' (hd w h v hv)
  have p := assemble_block_Q ha hb hA hB e hθ s hblog hQset hW hq' hRX hbnd
  have hA1 : 1 ≤ A := s.ones.2.2.2.2.1
  have hband_en : (∑' z, ‖frozenBandQ a b Q X A z‖ ^ 2) ≤ 20 * A ^ 2 := by
    rw [frozenBandQ_eq_mobiusBandQ]
    refine (band_energy_Q hA true (largeCut X) ⌊A ^ 2⌋₊).trans ?_
    have hfl := Nat.floor_le (sq_nonneg A)
    have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
    linarith
  have he := packet_saving_Q ha hb hab hA hprimA hB hQ s hL hphys p
    (hmajor A hA_pos ha_big) hband_en
  refine ⟨_, fun q h w h' => (p.normal q h w h').1, ?_⟩
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))
  rw [totalEnergyQ, mul_sum]
  refine sum_le_sum fun q h => ?_
  rw [mul_sum]
  exact sum_le_sum fun w h' => sub_le_iff_le_add.mpr (transfer_Q ha hb hab hA hB hQ hx
    (by linarith : 1 ≤ G) hs (hq q h).1 (c q) (hp w h') (hbnd w h') (hlow w h')
    (p.normal q h w h'))

theorem clean_saving_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ G F L : ℝ} (e : Ambient X θ G F L) (hθ : θ < 1 / 8)
    (hL : formConst a b ≤ L)
    (hphys : physLossQ a b X ≤ X * L ^ 2)
    (hblog : 66 * Real.sqrt (b : ℝ) * Real.log X ≤ L)
    (hmajor : ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
      diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) (frozenBandQ a b Q X A))
    (c : ℕ → ℕ) :
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ q ∈ cleanQ X θ G c, ∀ w ∈ cleanW_Q a b Q X θ G, KernelQ b Q X q w (p q w)) ∧
      ∑ q ∈ cleanQ X θ G c, ∑ w ∈ cleanW_Q a b Q X θ G, netCostQ a b Q X G q (c q) w (p q w) ≤
        (bins X G).card * ((bins X G).card * (2 * X / L)) := by
  let Qset := cleanQ X θ G c
  let W := cleanW_Q a b Q X θ G
  let α := bin G
  let β := fun w => bin G (radForm Q.2.1 w)
  let H := bins X G
  let M := fun i => Qset.filter fun q => α q = i
  let N := fun j => W.filter fun w => β w = j
  have hx := e.size
  have hg0 : 0 ≤ G := by linarith [e.fine]
  have hq (q : ℕ) (hq : q ∈ Qset) : α q ∈ H := by
    obtain ⟨hp, h⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    exact bin_mem hg0 hp ((Nat.cast_le.mpr h).trans ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one _))))
  have hw (w : ℤ × ℤ) (hw : w ∈ W) : β w ∈ H := by
    obtain ⟨hp, h⟩ := directionQ_size hB (mem_filter.mp hw).1
    exact bin_mem hg0 hp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
  have block (i j : ℕ) := narrow_packet_Q ha hb hab hA hprimA hB hQ e hθ hL hphys hblog hmajor
    (show M i ⊆ Qset from filter_subset _ _)
    (show N j ⊆ W from filter_subset _ _)
    (fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    (fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  choose p hp he using block
  refine ⟨fun q w => p (α q) (β w), fun q h w hw' => hp _ _ q (mem_filter.mpr ⟨h, rfl⟩)
    w (mem_filter.mpr ⟨hw', rfl⟩), ?_⟩
  rw [← sum_fiberwise_of_maps_to hq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, ← sum_fiberwise_of_maps_to hw, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (he i j)
  refine sum_congr rfl fun q hq' => sum_congr rfl fun w hw' => ?_
  dsimp only
  rw [show α q = i from (mem_filter.mp hq').2, show β w = j from (mem_filter.mp hw').2]

lemma extend_sum {ι : Type*} {S T : Finset ι} (h : T ⊆ S) {f : ι → ℝ}
    (hf : ∀ i ∈ S, i ∉ T → f i ≤ 0) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i := by
  rw [← sum_sdiff h]
  apply add_le_of_nonpos_left
  exact sum_nonpos fun i hi => hf i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

theorem all_saving_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1)
    (hB : IsReduced a b Q.2.1) (hQ : IsFormQuadruple a b Q.1 Q.2.1 Q.2.2.1 Q.2.2.2)
    {X θ G F L : ℝ} (e : Ambient X θ G F L) (hx : G ^ 12 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hL : formConst a b ≤ L)
    (hphys : physLossQ a b X ≤ X * L ^ 2)
    (hblog : 66 * Real.sqrt (b : ℝ) * Real.log X ≤ L)
    (hmajor : ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
      diskSaving (L ^ 320) (L ^ 320 / A) (A ^ 2 / L ^ 1000) (frozenBandQ a b Q X A))
    (c : ℕ → ℕ) :
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ q ∈ unitModuli X θ c, ∀ w ∈ directionsQ a b Q X θ, KernelQ b Q X q w (p q w)) ∧
      ∑ q ∈ unitModuli X θ c, ∑ w ∈ directionsQ a b Q X θ, energyQ a b Q X q (c q) w (p q w) ≤
        (bins X G).card * ((bins X G).card * (2 * X / L)) +
          2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) := by
  let Qset := unitModuli X θ c
  let W := directionsQ a b Q X θ
  let M := cleanQ X θ G c
  let N := cleanW_Q a b Q X θ G
  have hx₀ : 0 ≤ X := zero_le_one.trans e.size
  obtain ⟨p, hp, he⟩ := clean_saving_Q ha hb hab hA hprimA hB hQ e hθ' hL hphys hblog hmajor c
  let P := fun (q : ℕ) (w : ℤ × ℤ) => if q ∈ M ∧ w ∈ N then p q w else idle
  let cost := fun q w => netCostQ a b Q X G q (c q) w (P q w)
  have hbnd (q : ℕ) (hq : q ∈ Qset) (w : ℤ × ℤ) (hw : w ∈ W) (hn : ¬ (q ∈ M ∧ w ∈ N)) :
      cost q w ≤ 0 := by
    unfold cost netCostQ P; rw [ite_eq_right hn, sub_nonpos]
    apply idle_cost_Q ha hb hab hA hB hQ e.size (mem_Icc.mp (mem_filter.mp hq).1).1
      (c q) (directionQ_size hB hw).1
    by_contra! h
    exact hn ⟨mem_filter.mpr ⟨hq, h.1⟩, mem_filter.mpr ⟨hw, h.2⟩⟩
  have ht : ∑ q ∈ Qset, ∑ w ∈ W, cost q w ≤
      ∑ q ∈ M, ∑ w ∈ N, netCostQ a b Q X G q (c q) w (p q w) := by
    refine le_trans (extend_sum (show M ⊆ Qset from filter_subset _ _)
      (fun q hq hn => sum_nonpos fun w hw => hbnd q hq w hw (fun h => hn h.1))) ?_
    refine sum_le_sum fun q hq => ?_
    refine (extend_sum (show N ⊆ W from filter_subset _ _) (f := cost q)
      (fun w hw hn => hbnd q (mem_filter.mp hq).1 w hw (fun h => hn h.2))).trans_eq ?_
    exact sum_congr rfl fun w hw => by simp only [cost, P, ite_eq_left (And.intro hq hw)]
  refine ⟨P, fun q _ w _ => ?_, ?_⟩
  · unfold P; split
    next h => exact hp q h.1 w h.2
    next => exact (idle_kernel_Q hx₀ q w).1
  · refine le_trans ?_ (add_le_add (ht.trans he) (mul_le_mul_of_nonneg_left
      (dropped_total_Q ha hb hA hB (by linarith [e.fine] : 1 ≤ G) hx hθ hθ' c W)
      (by norm_num : (0 : ℝ) ≤ 2)))
    simp only [cost, netCostQ, sum_sub_distrib, ← mul_sum, sub_add_cancel, Qset, W, le_refl]

private lemma ambient28 {θ : ℝ} (hθ : θ < 1 / 8) {m : ℕ} (hm : 300 ≤ m) :
    ∀ᶠ X : ℝ in atTop,
      Ambient X θ (Real.log X ^ m) (X ^ slack θ) ((Real.log X ^ m) ^ 28) := by
  have hδ : 0 < slack θ := by unfold slack; linarith
  filter_upwards [eventually_gt_atTop 1, log_large 1000000, small_divisors hδ,
    logarithmic_power hδ 1 (m * 28 * 1000),
    log_dominate 1 1 (by omega : 16 < m * 28)] with X hx hl hs he hq
  have hl' : 1 ≤ Real.log X := by linarith
  have hx' : 0 < X := by linarith
  have hm₁ : Real.log X ≤ Real.log X ^ m := le_self_pow₀ hl' (by omega)
  have hm₂ : Real.log X ^ m ≤ (Real.log X ^ m) ^ 28 :=
    le_self_pow₀ (one_le_pow₀ hl') (by decide)
  rw [one_mul, pow_mul, pow_mul] at he
  rw [one_mul, pow_mul] at hq
  refine ⟨hx.le, hl', by linarith, pow_le_pow_right₀ (one_le_pow₀ hl') (by decide),
    hl.trans (hm₁.trans hm₂), he, rfl, hs, ?_, ?_⟩
  · intro u hu hu'
    have hi : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hx.le
    have h : tau u ^ 4 / u ≤ (1 + Real.log ⌊X⌋₊) ^ 16 :=
      le_trans (single_le_sum (f := fun n => tau n ^ 4 / n)
        (fun n _ => by unfold tau; positivity)
        (mem_Icc.mpr ⟨hu, Nat.le_floor hu'⟩)) (harmonic_majorant hi 4)
    apply (div_le_iff₀ (by positivity : 0 < (u : ℝ))).mp
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hi : 1 ≤ (⌊X⌋₊ : ℝ))
    exact h.trans ((pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log
      (by positivity) (Nat.floor_le hx'.le)) 1) 16).trans hq)
  · have he' : 66 * Real.log X ≤ Real.log X ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (by linarith only [hl])
    exact he'.trans ((pow_le_pow_right₀ hl' (by omega : 2 ≤ m)).trans hm₂)

private lemma log_half_pow_le {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hxy : x / 2 ≤ y)
    (h2 : (2 : ℝ) ^ (n + 1) ≤ x) : x ^ n ≤ y ^ (n + 1) := by
  have hx2 : 0 ≤ x / 2 := by linarith
  have h2le : (2 : ℝ) ^ n ≤ x / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simpa [pow_succ] using h2
  calc
    x ^ n = (x / 2) ^ n * (2 : ℝ) ^ n := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    _ ≤ (x / 2) ^ n * (x / 2) := mul_le_mul_of_nonneg_left h2le (pow_nonneg hx2 _)
    _ = (x / 2) ^ (n + 1) := by rw [pow_succ]
    _ ≤ y ^ (n + 1) := pow_le_pow_left₀ hx2 hxy _

private lemma major_disk_saving_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hA : IsReduced a b Q.1) (hprimA : IsPrimitiveForm Q.1) (m pV pU : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
        diskSaving (((Real.log X ^ m) ^ 28) ^ pV)
          (((Real.log X ^ m) ^ 28) ^ pV / A)
          (A ^ 2 / ((Real.log X ^ m) ^ 28) ^ pU)
          (frozenBandQ a b Q X A) := by
  set nE : ℕ := m * 28 * pV
  set nJ : ℕ := m * 28 * pU
  have hband := band_saving_form ha hb hab hA hprimA (nE + 1) (nJ + 1)
  rw [Filter.eventually_atTop] at hband
  obtain ⟨Y₀, hY₀⟩ := hband
  have hY_ev : ∀ᶠ X : ℝ in atTop, Y₀ ≤ X ^ (1 / 2 : ℝ) := by
    have ht : Tendsto (fun X : ℝ => X ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    exact ht.eventually (eventually_ge_atTop Y₀)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hY_ev,
    log_large (max 2 (max ((2 : ℝ) ^ (nE + 1)) ((2 : ℝ) ^ (nJ + 1))))] with X hX1 hY hlog
  intro A hA_pos hA_big u hu hu_le r s x y hx hy
  have hY_ge : Y₀ ≤ A ^ 2 := hY.trans hA_big
  have hlX : 2 ≤ Real.log X := (le_max_left _ _).trans hlog
  have h2E : (2 : ℝ) ^ (nE + 1) ≤ Real.log X :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have h2J : (2 : ℝ) ^ (nJ + 1) ≤ Real.log X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hlogA : Real.log X / 2 ≤ Real.log (A ^ 2) := by
    have hX0 : 0 < X := by linarith
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX0 _) hA_big
    rw [Real.log_rpow hX0] at h1
    linarith
  have hL320 : ((Real.log X ^ m) ^ 28) ^ pV ≤ Real.log (A ^ 2) ^ (nE + 1) := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact log_half_pow_le (by linarith) hlogA h2E
  have hL1000 : ((Real.log X ^ m) ^ 28) ^ pU ≤ Real.log (A ^ 2) ^ (nJ + 1) := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact log_half_pow_le (by linarith) hlogA h2J
  have hL1000_pos : 0 < ((Real.log X ^ m) ^ 28) ^ pU :=
    pow_pos (pow_pos (pow_pos (by linarith) m) 28) pU
  have hsqrtA : Real.sqrt (A ^ 2) = A := Real.sqrt_sq hA_pos.le
  have hspec := hY₀ (A ^ 2) hY_ge true (largeCut X) ⌊A ^ 2⌋₊ (Nat.floor_le (sq_nonneg A))
    u hu (hu_le.trans hL320) r s x y
    (hx.trans (by rw [hsqrtA]; exact div_le_div_of_nonneg_right hL320 hA_pos.le))
    (hy.trans (by rw [hsqrtA]; exact div_le_div_of_nonneg_right hL320 hA_pos.le))
  have hf_eq : fourier (frozenBandQ a b Q X A) (r / (u : ℝ) + x) (s / (u : ℝ) + y) =
      ∑' z : ℤ × ℤ, mobiusBandForm a b Q.1 true (largeCut X) ⌊A ^ 2⌋₊ z *
        Complex.exp (2 * Real.pi * Complex.I *
          ((z.1 : ℝ) * (r / (u : ℝ) + x) + (z.2 : ℝ) * (s / (u : ℝ) + y))) := by
    rw [frozenBandQ_eq_mobiusBandForm]
    unfold fourier wave
    refine tsum_congr fun z => ?_
    congr 2; push_cast; ring
  rw [hf_eq]
  exact hspec.trans (div_le_div_of_nonneg_left (sq_nonneg A) hL1000_pos hL1000)

set_option maxRecDepth 4096 in
lemma energy_budget_Q {a b j : ℕ} {X G : ℝ} (hx : 0 < X) (hl : 2 ≤ Real.log X)
    (hg : G = Real.log X ^ (j + 5000))
    (hd : (8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2)) * (1 + Real.log X) ^ discardExp ≤
      Real.log X ^ 5000) :
    (bins X G).card * ((bins X G).card * (2 * X / G ^ 28)) +
      2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) ≤
      X / Real.log X ^ j := by
  have hl' : 1 ≤ Real.log X := by linarith
  have hG : Real.log X ≤ G := hg ▸ le_self_pow₀ hl' (by omega)
  have hG' := hl'.trans hG
  have h₁ : 0 ≤ Real.log X := by linarith
  have hcard := bins_size hG' h₁ hG
  have hp := one_le_pow₀ (le_add_of_nonneg_right h₁ : 1 ≤ 1 + Real.log X) (n := discardExp)
  calc
    _ ≤ 2 * G ^ 13 * (2 * G ^ 13 * (2 * X / G ^ 28)) +
        2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) := by
      gcongr
    _ ≤ 8 * X / G +
        2 * (9 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * X * (1 + Real.log X) ^ discardExp / G) := by
      apply add_le_add_left
      have hGpos : 0 < G := by positivity
      have hG28 : G ^ 28 = G ^ 26 * G ^ 2 := by rw [← pow_add]
      have h1 : 2 * G ^ 13 * (2 * G ^ 13 * (2 * X / G ^ 28)) = 8 * X / G ^ 2 := by
        rw [hG28]; field_simp; ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) hGpos (le_self_pow₀ hG' (by decide))
    _ = (8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * (1 + Real.log X) ^ discardExp) * X / G := by
      ring
    _ ≤ Real.log X ^ 5000 * X / G := by
      have hh : 8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2) * (1 + Real.log X) ^ discardExp ≤
          Real.log X ^ 5000 := by
        have h8 : 8 ≤ 8 * (1 + Real.log X) ^ discardExp := by nlinarith
        linarith only [h8, hd]
      gcongr
    _ = _ := by
      rw [hg, pow_add]
      have : 0 < Real.log X := by linarith only [hl]
      field_simp

theorem energy_saving_Q {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {Q : FormQuad} (hQmem : Q ∈ canonicalQuadruples a b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    EnergySavingQ a b Q θ := by
  obtain ⟨hAcan, _, hA, hB, hQ⟩ := (mem_canonicalQuadruples ha hb).mp hQmem
  have hprimA : IsPrimitiveForm Q.1 := (mem_filter.mp (canonicalForms_subset a b hAcan)).2
  intro j
  set m : ℕ := j + 5000
  have hm : 300 ≤ m := by omega
  have hlog10 : ∀ᶠ X : ℝ in atTop, 1 + Real.log (10 * X) ≤ 2 * Real.log X := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), log_large (1 + Real.log 10)] with X hx hl
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hphys_ev : ∀ᶠ X : ℝ in atTop,
      physLossQ a b X ≤ X * ((Real.log X ^ m) ^ 28) ^ 2 := by
    have hC : 0 ≤ (18 + 30 * repConst a b ^ 2) * (2 : ℝ) ^ energyExp := by
      have := (repConst_pos ha hb).le; positivity
    filter_upwards [eventually_gt_atTop (1 : ℝ), hlog10,
      log_large (max 2 ((18 + 30 * repConst a b ^ 2) * (2 : ℝ) ^ energyExp))] with X hx h10 hbig
    have hl1 : 1 ≤ Real.log X := le_trans (by norm_num) ((le_max_left _ _).trans hbig)
    have hC_le : (18 + 30 * repConst a b ^ 2) * (2 : ℝ) ^ energyExp ≤ Real.log X :=
      (le_max_right _ _).trans hbig
    have hlog_nn : 0 ≤ 1 + Real.log (10 * X) := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 10 * X); linarith
    unfold physLossQ
    calc
      (18 + 30 * repConst a b ^ 2) * X * (1 + Real.log (10 * X)) ^ energyExp
          ≤ (18 + 30 * repConst a b ^ 2) * X * (2 * Real.log X) ^ energyExp := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn h10 _)
              (by have := (repConst_pos ha hb).le; positivity)
      _ = X * (((18 + 30 * repConst a b ^ 2) * (2 : ℝ) ^ energyExp) *
            Real.log X ^ energyExp) := by rw [mul_pow]; ring
      _ ≤ X * (Real.log X * Real.log X ^ energyExp) := by gcongr
      _ = X * Real.log X ^ (energyExp + 1) := by rw [pow_succ, mul_comm (Real.log X)]
      _ ≤ X * Real.log X ^ (m * 28 * 2) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 ?_) (by linarith)
            unfold energyExp; omega
      _ = X * ((Real.log X ^ m) ^ 28) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_assoc]
  filter_upwards [ambient28 hθ' hm, log_large (max 2 (max (formConst a b) (66 * Real.sqrt (b : ℝ)))),
    log_dominate 1 (8 + 18 * ((56 * (a * b) ^ 3 : ℝ) ^ 2)) (by unfold discardExp; decide : discardExp < 5000),
    logarithmic_power zero_lt_one 1 (m * 12),
    hphys_ev,
    major_disk_saving_Q ha hb hab hA hprimA m 320 1000] with X e hl hd hx hphys hmajor
  rw [one_mul, pow_mul, Real.rpow_one] at hx
  have hl2 : 2 ≤ Real.log X := (le_max_left _ _).trans hl
  have hl1 : 1 ≤ Real.log X := by linarith
  have hL_ge : formConst a b ≤ (Real.log X ^ m) ^ 28 := by
    have h1 : formConst a b ≤ Real.log X :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hl
    exact h1.trans ((le_self_pow₀ hl1 (by omega : m ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ hl1) (by decide : 28 ≠ 0)))
  have hblog : 66 * Real.sqrt (b : ℝ) * Real.log X ≤ (Real.log X ^ m) ^ 28 := by
    have h1 : 66 * Real.sqrt (b : ℝ) ≤ Real.log X :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hl
    calc
      66 * Real.sqrt (b : ℝ) * Real.log X ≤ Real.log X * Real.log X :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = Real.log X ^ 2 := (sq _).symm
      _ ≤ Real.log X ^ (m * 28) := pow_le_pow_right₀ hl1 (by omega)
      _ = (Real.log X ^ m) ^ 28 := by rw [pow_mul]
  intro c
  obtain ⟨p, hp, he⟩ := all_saving_Q ha hb hab hA hprimA hB hQ e hx hθ hθ'
    hL_ge hphys hblog hmajor c
  exact ⟨p, hp, he.trans (energy_budget_Q (zero_lt_one.trans_le e.size) hl2 rfl hd)⟩

theorem typeII_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |secondSum a b X θ q (c q)| ≤ X / Real.log X ^ j :=
  second_estimate ha hb hcop hθ hθ' fun _ hQ => energy_saving_Q ha hb hcop hQ hθ hθ'

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
