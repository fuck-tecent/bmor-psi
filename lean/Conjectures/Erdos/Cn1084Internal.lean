import Mathlib
import Conjectures.Erdos.Cn1084Capacity
import Conjectures.Erdos.Cn1084Lens

namespace ErdosCn1084Internal

open MeasureTheory Metric

private noncomputable def sepSet {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y

open Classical in
private noncomputable def unitPairs {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)

open Classical in
private noncomputable def unitCount {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (unitPairs A).card / 2

private lemma unitPairs_card_even {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) :
    (unitPairs A).card = 2 * unitCount A := by
  classical
  let s := unitPairs A
  have hcard : s.card = 2 * (s.image (fun p => s(p.1, p.2))).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p => s(p.1, p.2)) (t := s.image (fun p => s(p.1, p.2)))
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    have h2 : ∀ e ∈ s.image (fun p => s(p.1, p.2)),
        (∑ _x ∈ s.filter (fun p => s(p.1, p.2) = e), (1 : ℕ)) = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      have hab' : a ∈ A ∧ b ∈ A ∧ dist a b = 1 := by
        simpa [s, unitPairs, Finset.mem_filter, Finset.mem_product, and_assoc] using hab
      have hne : a ≠ b := by
        intro h
        subst h
        have := hab'.2.2
        simp at this
      have hba : (b, a) ∈ s := by
        simpa [s, unitPairs, Finset.mem_filter, Finset.mem_product, and_assoc] using
          ⟨hab'.2.1, hab'.1, by rw [dist_comm]; exact hab'.2.2⟩
      have hfilt : s.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hxy⟩
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.sum_pair]
      intro h
      exact hne (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdiv : s.card / 2 = (s.image (fun p => s(p.1, p.2))).card := by omega
  change s.card = 2 * (s.card / 2)
  rw [hdiv, hcard]

private lemma ind_integrable {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet S) (hfin : volume S < ⊤) (c : ℝ) :
    Integrable (S.indicator (fun _ => c)) volume :=
  (integrable_indicator_iff hs).mpr (integrableOn_const hfin.ne)

private lemma ind_integral {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet S) (c : ℝ) :
    ∫ z, S.indicator (fun _ => c) z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.real S * c := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul]

private lemma internal_main (d : ℕ) (hd : 2 ≤ d)
    (A : Finset (EuclideanSpace ℝ (Fin d))) (hAne : A.Nonempty) (hsep : sepSet A)
    (m : ℕ) (hm : 1 ≤ m) :
    let δ : ℝ := 4 * Real.sqrt d * (m : ℝ) ^ (-1 / (d : ℝ))
    ∃ B : Finset (EuclideanSpace ℝ (Fin d)), B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
      (1 - δ) * (unitCount A : ℝ) * B.card ≤ (unitCount B : ℝ) * A.card := by
  classical
  intro δ
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    rcases hAne with ⟨a, ha⟩
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.singleton_nonempty a, by simp, ?_⟩
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsqrt : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by linarith)
    have hδ : 1 ≤ δ := by
      dsimp only [δ]
      simp only [Nat.cast_one, Real.one_rpow, mul_one]
      linarith
    have hlhs : (1 - δ) * (unitCount A : ℝ) * (({a} : Finset _).card : ℝ) ≤ 0 := by
      have h1 : 1 - δ ≤ 0 := sub_nonpos.mpr hδ
      have h2 : 0 ≤ (unitCount A : ℝ) * (({a} : Finset _).card : ℝ) := by positivity
      calc (1 - δ) * (unitCount A : ℝ) * (({a} : Finset _).card : ℝ)
          = (1 - δ) * ((unitCount A : ℝ) * (({a} : Finset _).card : ℝ)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
    have hrhs : 0 ≤ (unitCount ({a} : Finset _) : ℝ) * (A.card : ℝ) := by positivity
    linarith
  · let R : ℝ := ((m : ℝ) ^ (1 / (d : ℝ)) - 1) / 2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    have hrpow : 1 < (m : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_lt_rpow hm_gt1 (one_div_pos.mpr hd_pos)
    have hR : 0 < R := by dsimp only [R]; linarith
    let W : EuclideanSpace ℝ (Fin d) → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun z => A.filter (fun x => dist x z ≤ R)
    have hcap : ∀ z, (W z).card ≤ m := by
      intro z
      exact Conjectures.Erdos.Cn1084Capacity d hd m hm A hsep z
    by_contra hno
    push Not at hno
    have hW_le : ∀ z, 2 * (unitCount (W z) : ℝ) * (A.card : ℝ) ≤
        2 * (1 - δ) * (unitCount A : ℝ) * ((W z).card : ℝ) := by
      intro z
      by_cases hne : (W z).Nonempty
      · have hlt := hno (W z) (Finset.filter_subset _ A) hne (hcap z)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have he0 : unitCount (∅ : Finset (EuclideanSpace ℝ (Fin d))) = 0 := by
          unfold unitCount unitPairs
          simp
        rw [hne, he0]
        simp
    let Sbad : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
      A.powerset.filter (fun B => B.Nonempty ∧ B.card ≤ m)
    rcases hAne with ⟨x₀, hx₀⟩
    have hSbad_ne : Sbad.Nonempty := by
      refine ⟨{x₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩⟩
      · exact Finset.singleton_subset_iff.mpr hx₀
      · exact Finset.singleton_nonempty x₀
      · simp; omega
    let gapFn : Finset (EuclideanSpace ℝ (Fin d)) → ℝ := fun B =>
      2 * (1 - δ) * (unitCount A : ℝ) * (B.card : ℝ) - 2 * (unitCount B : ℝ) * (A.card : ℝ)
    let ε : ℝ := Sbad.inf' hSbad_ne gapFn
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro B hB
      have hBm := Finset.mem_filter.mp hB
      have hsub : B ⊆ A := Finset.mem_powerset.mp hBm.1
      have hlt := hno B hsub hBm.2.1 hBm.2.2
      dsimp only [gapFn]
      linarith
    have hW_ball : ∀ z ∈ closedBall x₀ R, ε ≤ gapFn (W z) := by
      intro z hz
      have hxz : dist x₀ z ≤ R := by
        rw [dist_comm]
        exact mem_closedBall.mp hz
      have hxW : x₀ ∈ W z := Finset.mem_filter.mpr ⟨hx₀, hxz⟩
      have hmem : W z ∈ Sbad := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ A), ⟨x₀, hxW⟩, hcap z⟩
      exact Finset.inf'_le gapFn hmem
    let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      ∑ x ∈ A, (closedBall x R).indicator (fun _ => (1 : ℝ)) z
    let f2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      ∑ p ∈ unitPairs A, (closedBall p.1 R ∩ closedBall p.2 R).indicator (fun _ => (1 : ℝ)) z
    have hf1_eq : ∀ z, ((W z).card : ℝ) = f1 z := by
      intro z
      dsimp only [f1, W]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxz : dist x z ≤ R
      · have hzx : z ∈ closedBall x R := mem_closedBall.mpr (by rw [dist_comm]; exact hxz)
        simp [hxz, hzx]
      · have hzx : z ∉ closedBall x R := by
          intro h
          exact hxz (by rw [dist_comm]; exact mem_closedBall.mp h)
        simp [hxz, hzx]
    have hf2_eq : ∀ z, 2 * (unitCount (W z) : ℝ) = f2 z := by
      intro z
      have heven : ((unitPairs (W z)).card : ℝ) = 2 * (unitCount (W z) : ℝ) := by
        exact_mod_cast unitPairs_card_even (W z)
      rw [← heven]
      have hsub : unitPairs (W z) =
          (unitPairs A).filter (fun p => z ∈ closedBall p.1 R ∩ closedBall p.2 R) := by
        ext ⟨u, v⟩
        simp only [unitPairs, W, Finset.mem_filter, Finset.mem_product, Set.mem_inter_iff,
          mem_closedBall]
        constructor
        · rintro ⟨⟨⟨hu, huz⟩, ⟨hv, hvz⟩⟩, huv⟩
          exact ⟨⟨⟨hu, hv⟩, huv⟩, by rw [dist_comm]; exact huz, by rw [dist_comm]; exact hvz⟩
        · rintro ⟨⟨⟨hu, hv⟩, huv⟩, hzu, hzv⟩
          exact ⟨⟨⟨hu, by rw [dist_comm]; exact hzu⟩, ⟨hv, by rw [dist_comm]; exact hzv⟩⟩, huv⟩
      rw [hsub]
      dsimp only [f2]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : z ∈ closedBall p.1 R ∩ closedBall p.2 R <;> simp [hp]
    have hf1_int : Integrable f1 volume := by
      refine integrable_finsetSum A fun x _ => ?_
      exact ind_integrable measurableSet_closedBall measure_closedBall_lt_top 1
    have hf2_int : Integrable f2 volume := by
      refine integrable_finsetSum (unitPairs A) fun p _ => ?_
      exact ind_integrable (measurableSet_closedBall.inter measurableSet_closedBall)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top) 1
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
      2 * (1 - δ) * (unitCount A : ℝ) * f1 z - (A.card : ℝ) * f2 z
    have hg_eq : ∀ z, g z = gapFn (W z) := by
      intro z
      dsimp only [g, gapFn]
      rw [hf1_eq z, hf2_eq z]
      ring
    have hg_int : Integrable g volume :=
      (hf1_int.const_mul _).sub (hf2_int.const_mul _)
    let hlo : EuclideanSpace ℝ (Fin d) → ℝ :=
      (closedBall x₀ R).indicator (fun _ => ε)
    have hhlo_int : Integrable hlo volume :=
      ind_integrable measurableSet_closedBall measure_closedBall_lt_top ε
    have hhlo_le_g : ∀ z, hlo z ≤ g z := by
      intro z
      rw [hg_eq z]
      by_cases hz : z ∈ closedBall x₀ R
      · simpa [hlo, hz] using hW_ball z hz
      · have hnonneg : 0 ≤ gapFn (W z) := by
          dsimp only [gapFn]
          linarith [hW_le z]
        simpa [hlo, hz] using hnonneg
    have hint_le : ∫ z, hlo z ∂volume ≤ ∫ z, g z ∂volume :=
      integral_mono hhlo_int hg_int hhlo_le_g
    have hint_lo : ∫ z, hlo z ∂volume = volume.real (closedBall x₀ R) * ε :=
      ind_integral measurableSet_closedBall ε
    have hV_const : ∀ x : EuclideanSpace ℝ (Fin d),
        volume.real (closedBall x R) = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      fun x => Measure.addHaar_real_closedBall_center volume x R
    set V : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    have hV_pos : 0 < V := by
      have hpos : 0 < volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
        lt_of_lt_of_le (measure_ball_pos volume 0 hR) (measure_mono ball_subset_closedBall)
      exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne
    have hint_f1 : ∫ z, f1 z ∂volume = (A.card : ℝ) * V := by
      dsimp only [f1]
      rw [integral_finsetSum A (fun x _ => ind_integrable measurableSet_closedBall measure_closedBall_lt_top 1)]
      have hterm : ∀ x ∈ A,
          ∫ z, (closedBall x R).indicator (fun _ => (1 : ℝ)) z ∂volume = V := by
        intro x _
        rw [ind_integral measurableSet_closedBall 1, mul_one, hV_const x]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hR_eq : R = ((m : ℝ) ^ (1 / (d : ℝ)) - 1) / 2 := rfl
    have hint_f2 : 2 * (1 - δ) * (unitCount A : ℝ) * V ≤ ∫ z, f2 z ∂volume := by
      dsimp only [f2]
      rw [integral_finsetSum (unitPairs A) (fun p _ =>
        ind_integrable (measurableSet_closedBall.inter measurableSet_closedBall)
          (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_closedBall_lt_top) 1)]
      have hterm : ∀ p ∈ unitPairs A,
          (1 - δ) * V ≤
            ∫ z, (closedBall p.1 R ∩ closedBall p.2 R).indicator (fun _ => (1 : ℝ)) z ∂volume := by
        intro p hp
        rw [ind_integral (measurableSet_closedBall.inter measurableSet_closedBall) 1, mul_one]
        have hp_dist : dist p.1 p.2 = 1 := (Finset.mem_filter.mp hp).2
        have h_lens := Conjectures.Erdos.Cn1084Lens d hd m hm2 p.1 p.2 hp_dist
        have hV1 : volume.real (closedBall p.1 R) = V := hV_const p.1
        dsimp only [δ]
        rw [← hV1]
        exact h_lens
      calc 2 * (1 - δ) * (unitCount A : ℝ) * V
          = ((unitPairs A).card : ℝ) * ((1 - δ) * V) := by
            have heven : ((unitPairs A).card : ℝ) = 2 * (unitCount A : ℝ) := by
              exact_mod_cast unitPairs_card_even A
            rw [heven]
            ring
        _ = ∑ _p ∈ unitPairs A, (1 - δ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ unitPairs A,
              ∫ z, (closedBall p.1 R ∩ closedBall p.2 R).indicator (fun _ => (1 : ℝ)) z ∂volume :=
            Finset.sum_le_sum hterm
    have hint_g : ∫ z, g z ∂volume ≤ 0 := by
      dsimp only [g]
      rw [integral_sub (hf1_int.const_mul _) (hf2_int.const_mul _),
        integral_const_mul, integral_const_mul, hint_f1]
      have hcard_nonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hint_f2 hcard_nonneg]
    have hlo_pos : 0 < volume.real (closedBall x₀ R) * ε := by
      rw [hV_const x₀]
      exact mul_pos hV_pos hε_pos
    linarith

end ErdosCn1084Internal

theorem Conjectures.Erdos.Cn1084Internal : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    let E := EuclideanSpace ℝ (Fin d)
    let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
    let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
    let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
    ∀ (A : Finset E), A.Nonempty → sep A → ∀ m : ℕ, 1 ≤ m →
      ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
        (1 - δ m) * (e A : ℝ) * B.card ≤ (e B : ℝ) * A.card) := by
  classical
  intro d hd
  let E := EuclideanSpace ℝ (Fin d)
  let sep := fun A : Finset E => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y
  let e := fun A : Finset E => ((A ×ˢ A).filter (fun p => dist p.1 p.2 = 1)).card / 2
  let δ := fun m : ℕ => 4 * Real.sqrt d * (m : ℝ)^(-1/(d : ℝ))
  change ∀ (A : Finset E), A.Nonempty → sep A → ∀ m : ℕ, 1 ≤ m →
    ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧ B.card ≤ m ∧
      (1 - δ m) * (e A : ℝ) * B.card ≤ (e B : ℝ) * A.card
  intro A hAne hsep m hm
  exact ErdosCn1084Internal.internal_main d hd A hAne hsep m hm
