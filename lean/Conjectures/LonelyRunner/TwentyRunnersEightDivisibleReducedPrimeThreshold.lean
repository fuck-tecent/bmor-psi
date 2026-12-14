import Mathlib
import Conjectures.LonelyRunner.CoreForbiddenOverlap
import Conjectures.LonelyRunner.EuclideanNineRowsCommonUnit
import Conjectures.LonelyRunner.CommonSlopeSeedsForOneGridShift
import Conjectures.LonelyRunner.DistinctSlopeSeedsForOneGridShift
import Conjectures.LonelyRunner.LowRankEuclideanShiftSurplus

-- Adapted from Conjectures.LonelyRunner.PrimeDivisibilityCommonTime (Apache-2.0).

namespace Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThresholdAux

open MeasureTheory Set
open scoped Pointwise

private noncomputable def rho (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp [rho, Int.fract_add_intCast]

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  unfold rho
  by_cases h0 : Int.fract x = 0
  · have h1 : Int.fract (-x) = 0 := by
      rw [Int.fract_eq_zero_iff] at h0 ⊢
      rcases h0 with ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    simp [h0, h1]
  · have h1 : Int.fract (-x) = 1 - Int.fract x := by
      rw [Int.fract_neg h0]
    rw [h1]
    have h2 : 1 - (1 - Int.fract x) = Int.fract x := by ring
    rw [h2, min_comm]

private lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ)| := by
  unfold rho
  set m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hfr : Int.fract x = x - (m : ℝ) := rfl
  rcases le_or_gt k m with hkm | hkm
  · have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    calc
      min (Int.fract x) (1 - Int.fract x) ≤ Int.fract x := min_le_left _ _
      _ = x - (m : ℝ) := hfr
      _ ≤ x - (k : ℝ) := by linarith
      _ ≤ |x - (k : ℝ)| := le_abs_self _
  · have hmk1 : m + 1 ≤ k := by omega
    have hmk1' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk1
    calc
      min (Int.fract x) (1 - Int.fract x) ≤ 1 - Int.fract x := min_le_right _ _
      _ = (m : ℝ) + 1 - x := by rw [hfr]; ring
      _ ≤ (k : ℝ) - x := by linarith
      _ ≤ |(k : ℝ) - x| := le_abs_self _
      _ = |x - (k : ℝ)| := abs_sub_comm _ _

private lemma exists_int_rho_eq (x : ℝ) : ∃ k : ℤ, rho x = |x - (k : ℝ)| := by
  unfold rho
  set m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  have hfr : Int.fract x = x - (m : ℝ) := rfl
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hle
  · refine ⟨m, ?_⟩
    rw [min_eq_left hle, hfr, abs_of_nonneg (by linarith)]
  · refine ⟨m + 1, ?_⟩
    rw [min_eq_right hle, hfr]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring

private lemma rho_le_rho_add_abs (x y : ℝ) : rho x ≤ rho y + |x - y| := by
  obtain ⟨k, hk⟩ := exists_int_rho_eq y
  calc
    rho x ≤ |x - (k : ℝ)| := rho_le_abs_sub_int x k
    _ = |(x - y) + (y - (k : ℝ))| := by ring_nf
    _ ≤ |x - y| + |y - (k : ℝ)| := abs_add_le _ _
    _ = rho y + |x - y| := by rw [← hk]; ring

private lemma continuous_rho : Continuous rho := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rw [abs_lt]
  have h1 := rho_le_rho_add_abs y x
  have h2 := rho_le_rho_add_abs x y
  rw [abs_sub_comm x y] at h2
  constructor <;> linarith

private lemma isOpen_goodSet (T : Finset ℕ) :
    IsOpen {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} := by
  have heq :
      {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} =
      Set.Ioo (0 : ℝ) 1 ∩ ⋂ v ∈ T, {t : ℝ | 1 / 20 < rho ((v : ℝ) * t)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [heq]
  refine isOpen_Ioo.inter (isOpen_biInter_finset fun v _ => ?_)
  exact isOpen_lt continuous_const (continuous_rho.comp (continuous_const.mul continuous_id))

private lemma volume_real_Ioo_zero_one : MeasureTheory.volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
  simp [Measure.real, Real.volume_Ioo]

private lemma goodSet_vol_eq_one_sub (T : Finset ℕ) :
    MeasureTheory.volume.real {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)} =
      1 - MeasureTheory.volume.real {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} := by
  let G : Set ℝ := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)}
  let B : Set ℝ := {t : ℝ | ∃ v ∈ T, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20}
  have hdisj : Disjoint G B := by
    rw [Set.disjoint_left]
    intro t htG ⟨v, hv, _, hvle⟩
    linarith [htG.2 v hv]
  have hunion : G ∪ B = Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro (ht | ⟨_, _, ht, _⟩)
      · exact ht.1
      · exact ht
    · intro ht
      by_cases h : ∀ v ∈ T, 1 / 20 < rho ((v : ℝ) * t)
      · exact Or.inl ⟨ht, h⟩
      · push Not at h
        rcases h with ⟨v, hv, hle⟩
        exact Or.inr ⟨v, hv, ht, hle⟩
  have hmeasB : MeasurableSet B := by
    have hBeq : B = ⋃ v ∈ T, {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} := by
      ext t; simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [hBeq]
    refine Finset.measurableSet_biUnion T fun v _ => ?_
    exact measurableSet_Ioo.inter
      (isClosed_le (continuous_rho.comp (continuous_const.mul continuous_id)) continuous_const).measurableSet
  have hfinG : MeasureTheory.volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono fun _ ht => ht.1)
  have hfinB : MeasureTheory.volume B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono fun _ ⟨_, _, ht, _⟩ => ht)
  have hadd := measureReal_union hdisj hmeasB (μ := MeasureTheory.volume)
  rw [hunion, volume_real_Ioo_zero_one] at hadd
  linarith

private lemma volume_real_affine_slice (p : ℕ) (hp : 0 < p) (l : ℕ) (S : Set ℝ) :
    MeasureTheory.volume.real ((fun τ : ℝ => (τ + (l : ℝ)) / (p : ℝ)) '' S) =
      MeasureTheory.volume.real S / (p : ℝ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have himg : ((fun τ : ℝ => (τ + (l : ℝ)) / (p : ℝ)) '' S) =
      ((1 / (p : ℝ)) • ((fun τ : ℝ => τ + (l : ℝ)) '' S)) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ + (l : ℝ), ⟨τ, hτ, rfl⟩, by ring⟩
    · rintro ⟨x, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨τ, hτ, by ring⟩
  rw [himg, Measure.real, Measure.addHaar_smul, Module.finrank_self, pow_one, image_add_right,
    MeasureTheory.measure_preimage_add_right, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (div_pos one_pos hppos)]
  simp only [Measure.real]
  ring

private lemma volume_real_lower_of_shift_cover (p : ℕ) (hp : 0 < p)
    (G E : Set ℝ) (hG_sub : G ⊆ Set.Ioo (0 : ℝ) 1) (hG_meas : MeasurableSet G)
    (hE_sub : E ⊆ Set.Ioo (0 : ℝ) 1)
    (hcov : ∀ τ ∈ E, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G) :
    MeasureTheory.volume.real E / (p : ℝ) ≤ MeasureTheory.volume.real G := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let El : Fin p → Set ℝ := fun l =>
    {τ ∈ Set.Ioo (0 : ℝ) 1 | (τ + (l.val : ℝ)) / (p : ℝ) ∈ G}
  let Gl : Fin p → Set ℝ := fun l =>
    (fun τ : ℝ => (τ + (l.val : ℝ)) / (p : ℝ)) '' El l
  have hE_union : E ⊆ ⋃ l : Fin p, El l := by
    intro τ hτ
    obtain ⟨l, hl⟩ := hcov τ hτ
    exact Set.mem_iUnion.mpr ⟨l, hE_sub hτ, hl⟩
  have hGl_sub : ∀ l : Fin p, Gl l ⊆ G := by
    rintro l _ ⟨τ, ⟨_, hG⟩, rfl⟩
    exact hG
  have hGl_meas : ∀ l : Fin p, MeasurableSet (Gl l) := by
    intro l
    have heq : Gl l = G ∩ Set.Ioo ((l.val : ℝ) / (p : ℝ)) (((l.val : ℝ) + 1) / (p : ℝ)) := by
      ext t
      constructor
      · rintro ⟨τ, ⟨⟨h0, h1⟩, hG⟩, rfl⟩
        refine ⟨hG, ?_, ?_⟩
        · exact div_lt_div_of_pos_right (by linarith) hppos
        · exact div_lt_div_of_pos_right (by linarith) hppos
      · rintro ⟨hG, hlt1, hlt2⟩
        refine ⟨(p : ℝ) * t - (l.val : ℝ), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have : (l.val : ℝ) < (p : ℝ) * t := by
            have := (div_lt_iff₀ hppos).mp hlt1; linarith
          linarith
        · have : (p : ℝ) * t < (l.val : ℝ) + 1 := by
            have := (lt_div_iff₀ hppos).mp hlt2; linarith
          linarith
        · have heq' : ((p : ℝ) * t - (l.val : ℝ) + (l.val : ℝ)) / (p : ℝ) = t := by
            field_simp [hppos.ne']; ring
          rw [heq']; exact hG
        · field_simp [hppos.ne']; ring
    rw [heq]
    exact hG_meas.inter measurableSet_Ioo
  have hGl_disj : Pairwise (Function.onFun Disjoint Gl) := by
    intro l1 l2 hne
    rw [Function.onFun, Set.disjoint_left]
    rintro t ⟨τ1, ⟨⟨h10, h11⟩, _⟩, rfl⟩ ⟨τ2, ⟨⟨h20, h21⟩, _⟩, heq⟩
    have hmul : τ1 + (l1.val : ℝ) = τ2 + (l2.val : ℝ) := by
      have := congrArg (fun x => x * (p : ℝ)) heq
      field_simp [hppos.ne'] at this
      linarith
    have hlt : |(l1.val : ℝ) - (l2.val : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hint : l1.val = l2.val := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(l1.val : ℝ) - (l2.val : ℝ)| := by
        have : (1 : ℤ) ≤ |(l1.val : ℤ) - (l2.val : ℤ)| := Int.one_le_abs (by omega)
        exact_mod_cast this
      linarith
    exact hne (Fin.ext hint)
  have hG_fin : MeasureTheory.volume G ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hG_sub)
  have hU_fin : MeasureTheory.volume (⋃ l : Fin p, El l) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (Set.iUnion_subset fun _ _ ht => ht.1))
  have hstep1 : MeasureTheory.volume.real E ≤ ∑ l : Fin p, MeasureTheory.volume.real (El l) := by
    calc
      MeasureTheory.volume.real E
          ≤ MeasureTheory.volume.real (⋃ l : Fin p, El l) := measureReal_mono hE_union hU_fin
      _ ≤ ∑ l : Fin p, MeasureTheory.volume.real (El l) := by
          have := measureReal_biUnion_finset_le (μ := MeasureTheory.volume)
            (Finset.univ : Finset (Fin p)) El
          simpa using this
  have hstep2 : (∑ l : Fin p, MeasureTheory.volume.real (Gl l)) ≤ MeasureTheory.volume.real G := by
    have hunion_sub : (⋃ l : Fin p, Gl l) ⊆ G := Set.iUnion_subset hGl_sub
    have hsum_eq : MeasureTheory.volume.real (⋃ l : Fin p, Gl l) =
        ∑ l : Fin p, MeasureTheory.volume.real (Gl l) := by
      have hfinGl : ∀ l : Fin p, MeasureTheory.volume (Gl l) ≠ ⊤ :=
        fun l => ne_top_of_le_ne_top hG_fin (measure_mono (hGl_sub l))
      have := measureReal_biUnion_finset (μ := MeasureTheory.volume) (s := Finset.univ)
        (f := Gl) (fun a _ b _ hab => hGl_disj hab) (fun l _ => hGl_meas l) (fun l _ => hfinGl l)
      simpa using this
    rw [← hsum_eq]
    exact measureReal_mono hunion_sub hG_fin
  have hstep3 : (∑ l : Fin p, MeasureTheory.volume.real (Gl l)) =
      (∑ l : Fin p, MeasureTheory.volume.real (El l)) / (p : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => volume_real_affine_slice p hp l.val (El l)
  calc
    MeasureTheory.volume.real E / (p : ℝ)
        ≤ (∑ l : Fin p, MeasureTheory.volume.real (El l)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hstep1 hppos.le
    _ = ∑ l : Fin p, MeasureTheory.volume.real (Gl l) := hstep3.symm
    _ ≤ MeasureTheory.volume.real G := hstep2

end Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThresholdAux

open Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThresholdAux in
theorem Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThreshold : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ (p : ℕ), p.Prime → 2390413893210433 ≤ p →
      ∀ v : Fin 19 → ℕ, Function.Injective v → (∀ i, 0 < v i) →
      (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
      (1 : ℝ) / (100 * (p : ℝ)) ≤ MeasureTheory.volume.real
        {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i, 1 / 20 < ρ ((v i : ℝ) * t)}) := by
  classical
  intro ρ p hp hp_ge v hv_inj hv_pos hcard8
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let S0 : Finset (Fin 19) := Finset.univ.filter (fun i => p ∣ v i)
  let S1 : Finset (Fin 19) := Finset.univ.filter (fun i => ¬ p ∣ v i)
  have hS0_card : S0.card = 8 := hcard8
  have hS1_card : S1.card = 11 := by
    have hcompl : S0.card + S1.card = 19 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 19)))
        (p := fun i => p ∣ v i)
      simpa [S0, S1] using h
    omega
  let e0 : Fin 8 ≃ S0 := (Fintype.equivFinOfCardEq (by simp [hS0_card])).symm
  let e1 : Fin 11 ≃ S1 := (Fintype.equivFinOfCardEq (by simp [hS1_card])).symm
  let b : Fin 8 → ℕ := fun j => v (e0 j).val / p
  let v1 : Fin 11 → ℕ := fun i => v (e1 i).val
  have hb_mul : ∀ j : Fin 8, p * b j = v (e0 j).val := fun j =>
    Nat.mul_div_cancel' (Finset.mem_filter.mp (e0 j).property).2
  have hb_pos : ∀ j : Fin 8, 0 < b j := by
    intro j
    have h1 := hv_pos (e0 j).val
    rw [← hb_mul j] at h1
    exact Nat.pos_of_mul_pos_left h1
  have hb_inj : Function.Injective b := by
    intro j1 j2 h
    have hmul : v (e0 j1).val = v (e0 j2).val := by rw [← hb_mul j1, ← hb_mul j2, h]
    exact e0.injective (Subtype.ext (hv_inj hmul))
  have hv1_pos : ∀ i : Fin 11, 0 < v1 i := fun i => hv_pos (e1 i).val
  have hv1_inj : Function.Injective v1 := fun i1 i2 h => e1.injective (Subtype.ext (hv_inj h))
  have hv1_ndvd : ∀ i : Fin 11, ¬ p ∣ v1 i := fun i => (Finset.mem_filter.mp (e1 i).property).2
  let G : Set ℝ := {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ i : Fin 19, 1 / 20 < rho ((v i : ℝ) * t)}
  have hG_meas : MeasurableSet G := by
    let T19 : Finset ℕ := Finset.univ.image v
    have hGeq : G = {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ T19, 1 / 20 < rho ((x : ℝ) * t)} := by
      ext t; simp [G, T19]
    rw [hGeq]
    exact (isOpen_goodSet T19).measurableSet
  let E : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
    ∃ l : Fin p, ∀ i : Fin 11, 1 / 20 < rho ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))}
  have hcov : ∀ τ ∈ E, ∃ l : Fin p, (τ + (l.val : ℝ)) / (p : ℝ) ∈ G := by
    rintro τ ⟨hτ01, hτ8, l, hl11⟩
    refine ⟨l, ?_, ?_⟩
    · refine ⟨div_pos (by have hl0 : (0 : ℝ) ≤ (l.val : ℝ) := Nat.cast_nonneg _; linarith [hτ01.1]) hp_pos, ?_⟩
      have hl1 : (l.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast l.isLt
      exact (div_lt_one hp_pos).mpr (by linarith [hτ01.2])
    · intro idx
      by_cases hdvd : p ∣ v idx
      · let j : Fin 8 := e0.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
        have hvj : v idx = p * b j := by
          have := hb_mul j
          have heq : (e0 j).val = idx := by simp [j]
          rw [heq] at this
          exact this.symm
        rw [hvj]
        have hcalc : ((p * b j : ℕ) : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
            (b j : ℝ) * τ + ((b j * l.val : ℤ) : ℝ) := by
          push_cast; field_simp [hp_pos.ne']
        rw [hcalc, rho_add_int]
        exact hτ8 j
      · let i : Fin 11 := e1.symm ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩
        have hvi : v idx = v1 i := by
          dsimp only [v1]
          have heq : (e1 i).val = idx := by simp [i]
          rw [heq]
        rw [hvi]
        exact hl11 i
  have hE_vol : (1 : ℝ) / 100 ≤ MeasureTheory.volume.real E := by
    let u : Fin 11 → ZMod p := fun i => (v1 i : ZMod p)
    have hu_ne : ∀ i : Fin 11, u i ≠ 0 := by
      intro i h0
      exact hv1_ndvd i ((ZMod.natCast_eq_zero_iff (v1 i) p).mp h0)
    let shortRows : Prop := ∃ h : Fin 9 → Fin 11 → ℤ,
      LinearIndependent (ZMod p) (fun i j => (h i j : ZMod p)) ∧
      ∀ i, (∑ j, h i j ^ 2) ≤ (362 : ℤ) ∧
        (Finset.univ.filter (fun j => h i j ≠ 0)).card ≤ 3 ∧
        (∑ j, (h i j : ZMod p) * u j) = 0
    by_cases hshort : shortRows
    · obtain ⟨Uz, a, hUz_ne, ha_prop, _, h24a⟩ :=
        Conjectures.LonelyRunner.EuclideanNineRowsCommonUnit p hp hp_ge u hu_ne hshort
      let U : ℕ := Uz.val
      have hU_ndvd : ¬ p ∣ U := by
        intro hdvd
        have h0 : (U : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff U p).mpr hdvd
        rw [ZMod.natCast_zmod_val] at h0
        exact hUz_ne h0
      let c : Fin 11 → ℕ := fun i => (a i).natAbs
      have hc_pos : ∀ i : Fin 11, 0 < c i := fun i => Int.natAbs_pos.mpr (ha_prop i).1
      let sgn : Fin 11 → ℤ := fun i => if 0 ≤ a i then 1 else -1
      have hsgn_mul : ∀ i : Fin 11, sgn i * a i = (c i : ℤ) := by
        intro i
        dsimp only [sgn, c]
        split_ifs with h
        · simp [Int.natAbs_of_nonneg h]
        · push Not at h
          have h1 := Int.ofNat_natAbs_of_nonpos h.le
          linarith
      have hdiv_q : ∀ i : Fin 11, (p : ℤ) ∣ (sgn i * (v1 i : ℤ) - (c i : ℤ) * (U : ℤ)) := by
        intro i
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have h1 : (v1 i : ZMod p) = (a i : ZMod p) * Uz := (ha_prop i).2
        rw [h1, ← mul_assoc]
        have h2 : (sgn i : ZMod p) * (a i : ZMod p) = (c i : ZMod p) := by
          have := congrArg (Int.cast (R := ZMod p)) (hsgn_mul i)
          simpa using this
        rw [h2, sub_self]
      let q : Fin 11 → ℤ := fun i => (sgn i * (v1 i : ℤ) - (c i : ℤ) * (U : ℤ)) / (p : ℤ)
      let V : Fin 11 → ℤ := fun i => (p : ℤ) * q i + (c i : ℤ) * (U : ℤ)
      have hV_eq : ∀ i : Fin 11, V i = sgn i * (v1 i : ℤ) := by
        intro i
        dsimp only [V, q]
        have h := Int.mul_ediv_cancel' (hdiv_q i)
        linarith
      have hV_natAbs : ∀ i : Fin 11, (V i).natAbs = v1 i := by
        intro i
        rw [hV_eq i]
        dsimp only [sgn]
        split_ifs <;> simp
      have hV_ne : ∀ i : Fin 11, V i ≠ 0 := by
        intro i h0
        have := hV_natAbs i
        rw [h0, Int.natAbs_zero] at this
        exact (hv1_pos i).ne this
      have hV_inj : Function.Injective (fun i => (V i).natAbs) := by
        intro i1 i2 h
        dsimp only at h
        rw [hV_natAbs i1, hV_natAbs i2] at h
        exact hv1_inj h
      have hV_ndvd : ∀ i : Fin 11, ¬ (p : ℤ) ∣ V i := by
        intro i hdvd
        have hnat : p ∣ (V i).natAbs := by
          simpa using Int.natAbs_dvd_natAbs.mpr hdvd
        rw [hV_natAbs i] at hnat
        exact hv1_ndvd i hnat
      have hE_eq :
          {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
            (∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
            ∃ l : Fin p, ∀ i : Fin 11, 1 / 20 < rho ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))} = E := by
        ext τ
        simp only [E, Set.mem_ofPred_eq]
        refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun l => forall_congr' fun i => ?_
        have hrhoV : rho ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) =
            rho ((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) := by
          rw [hV_eq i]
          dsimp only [sgn]
          split_ifs
          · simp
          · push_cast
            rw [show (-1 : ℝ) * (v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
              -((v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ))) by ring, rho_neg]
        rw [hrhoV]
      by_cases hsame : ∀ i j : Fin 11, q i * (c j : ℤ) = q j * (c i : ℤ)
      · have hres := Conjectures.LonelyRunner.CommonSlopeSeedsForOneGridShift p hp hp_ge
          b hb_inj hb_pos U hU_ndvd q c hc_pos h24a hV_ne hV_inj hV_ndvd hsame
        change (1 : ℝ) / 100 ≤ MeasureTheory.volume.real
          {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
            (∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
            ∃ l : Fin p, ∀ i : Fin 11, 1 / 20 < rho ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))} at hres
        rw [hE_eq] at hres
        exact hres
      · push Not at hsame
        have hres := Conjectures.LonelyRunner.DistinctSlopeSeedsForOneGridShift p hp hp_ge
          b hb_inj hb_pos U hU_ndvd q c hc_pos h24a hV_ne hV_inj hV_ndvd hsame
        change (1 : ℝ) / 100 ≤ MeasureTheory.volume.real
          {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧
            (∀ j : Fin 8, 1 / 20 < rho ((b j : ℝ) * τ)) ∧
            ∃ l : Fin p, ∀ i : Fin 11, 1 / 20 < rho ((V i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)))} at hres
        rw [hE_eq] at hres
        exact hres
    · let T8 : Finset ℕ := Finset.univ.image b
      have hT8_card : T8.card = 8 := by
        rw [Finset.card_image_of_injective _ hb_inj]
        simp
      have hT8_pos : ∀ x ∈ T8, 0 < x := by
        rintro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hb_pos j
      let G8 : Set ℝ := {τ : ℝ | τ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ x ∈ T8, 1 / 20 < rho ((x : ℝ) * τ)}
      have hG8_vol : (543 : ℝ) / 1900 ≤ MeasureTheory.volume.real G8 := by
        have hcore := Conjectures.LonelyRunner.CoreForbiddenOverlap.1 T8 hT8_pos (by omega) (by omega)
        change (3 : ℝ) / 190 + ((T8.card : ℝ) - 3) * (7 / 500) ≤
          (T8.card : ℝ) / 10 - MeasureTheory.volume.real
            {t : ℝ | ∃ v ∈ T8, t ∈ Set.Ioo (0 : ℝ) 1 ∧ rho ((v : ℝ) * t) ≤ 1 / 20} at hcore
        have hvol := goodSet_vol_eq_one_sub T8
        have hc8 : (T8.card : ℝ) = 8 := by exact_mod_cast hT8_card
        rw [hc8] at hcore
        change MeasureTheory.volume.real G8 = _ at hvol
        linarith
      have hG8_sub_E : G8 ⊆ E := by
        intro τ hτ8
        refine ⟨hτ8.1, fun j => hτ8.2 (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j)), ?_⟩
        let z : Fin 11 → ℝ := fun i => (v1 i : ℝ) * τ / (p : ℝ)
        have hdens := Conjectures.LonelyRunner.LowRankEuclideanShiftSurplus p hp hp_ge u hu_ne hshort z
        dsimp only at hdens
        let good : Finset (ZMod p) := Finset.univ.filter (fun l : ZMod p =>
          ∀ i : Fin 11, (1 : ℝ) / 20 < rho (z i + ((l * u i).val : ℝ) / (p : ℝ)))
        have hgood_ne : good.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hdens' : (1 : ℝ) / 10000 < (good.card : ℝ) / (p : ℝ) := hdens
          have h0 : (good.card : ℝ) / (p : ℝ) = 0 := by simp [hemp]
          linarith
        obtain ⟨lZ, hlZ⟩ := hgood_ne
        have hl_ok := (Finset.mem_filter.mp hlZ).2
        let l : Fin p := ⟨lZ.val, ZMod.val_lt lZ⟩
        refine ⟨l, fun i => ?_⟩
        have hdiv : (p : ℤ) ∣ ((v1 i : ℤ) * (l.val : ℤ) - ((lZ * u i).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          dsimp only [l, u]
          rw [mul_comm, sub_self]
        obtain ⟨q0, hq0⟩ := hdiv
        have hq0R : (v1 i : ℝ) * (l.val : ℝ) - ((lZ * u i).val : ℝ) = (p : ℝ) * (q0 : ℝ) := by
          exact_mod_cast hq0
        have hcalc : (v1 i : ℝ) * ((τ + (l.val : ℝ)) / (p : ℝ)) =
            (z i + ((lZ * u i).val : ℝ) / (p : ℝ)) + (q0 : ℝ) := by
          dsimp only [z]
          field_simp [hp_pos.ne']
          linarith
        rw [hcalc, rho_add_int]
        exact hl_ok i
      have hE_fin : MeasureTheory.volume E ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (MeasureTheory.measure_mono fun _ h => h.1)
      have hle := MeasureTheory.measureReal_mono hG8_sub_E hE_fin
      linarith
  have hslice := volume_real_lower_of_shift_cover p hp.pos G E (fun _ h => h.1) hG_meas
    (fun _ h => h.1) hcov
  have h100 : (1 : ℝ) / (100 * (p : ℝ)) = ((1 : ℝ) / 100) / (p : ℝ) := by ring
  rw [h100]
  exact (div_le_div_of_nonneg_right hE_vol hp_pos.le).trans hslice
