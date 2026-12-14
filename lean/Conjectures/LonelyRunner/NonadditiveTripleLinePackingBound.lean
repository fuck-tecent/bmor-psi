import Mathlib

namespace NonadditiveLinePackingAux

open MeasureTheory Set

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  simp only [rho, Int.fract_add_intCast]

private lemma rho_le_abs_sub_int (x : ℝ) (m : ℤ) : rho x ≤ |x - (m : ℝ)| := by
  rcases le_or_gt m ⌊x⌋ with hle | hgt
  · have hm : (m : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr hle
    have h1 : Int.fract x ≤ x - (m : ℝ) := by
      have := Int.fract_add_floor x
      linarith
    exact (min_le_left _ _).trans (h1.trans (le_abs_self _))
  · have hm : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
    have h1 : 1 - Int.fract x ≤ (m : ℝ) - x := by
      have := Int.fract_add_floor x
      linarith
    have h2 : (m : ℝ) - x ≤ |x - (m : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact (min_le_right _ _).trans (h1.trans h2)

private lemma rho_lt_iff_exists_int (x δ : ℝ) :
    rho x < δ ↔ ∃ m : ℤ, |x - (m : ℝ)| < δ := by
  constructor
  · intro hlt
    rcases min_lt_iff.mp hlt with h1 | h2
    · refine ⟨⌊x⌋, ?_⟩
      have hfl := Int.fract_add_floor x
      have hf0 := Int.fract_nonneg x
      rw [abs_lt]
      constructor <;> linarith
    · refine ⟨⌊x⌋ + 1, ?_⟩
      have hfl := Int.fract_add_floor x
      have hf1 := Int.fract_lt_one x
      push_cast
      rw [abs_lt]
      constructor <;> linarith
  · rintro ⟨m, hm⟩
    exact (rho_le_abs_sub_int x m).trans_lt hm

private lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hfloor : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp Int.floor_mono.measurable
  have hfun : (Int.fract : ℝ → ℝ) = fun x => x - (⌊x⌋ : ℝ) := funext fun _ => rfl
  rw [hfun]
  exact measurable_id.sub hfloor

private lemma measurable_rho : Measurable rho :=
  measurable_int_fract.min (measurable_const.sub measurable_int_fract)

private lemma volume_rho_eq_zero (v : ℕ) (hv : 0 < v) (δ : ℝ) :
    volume {t : ℝ | rho ((v : ℝ) * t) = δ} = 0 := by
  have hvR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hsub : {t : ℝ | rho ((v : ℝ) * t) = δ} ⊆
      Set.range (fun m : ℤ => ((m : ℝ) + δ) / (v : ℝ)) ∪
      Set.range (fun m : ℤ => ((m : ℝ) - δ) / (v : ℝ)) := by
    intro t ht
    simp only [mem_ofPred_eq, rho] at ht
    rcases le_total (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) with hle | hle
    · rw [min_eq_left hle] at ht
      left
      refine ⟨⌊(v : ℝ) * t⌋, ?_⟩
      have hfl := Int.fract_add_floor ((v : ℝ) * t)
      field_simp [hvR.ne']
      linarith
    · rw [min_eq_right hle] at ht
      right
      refine ⟨⌊(v : ℝ) * t⌋ + 1, ?_⟩
      have hfl := Int.fract_add_floor ((v : ℝ) * t)
      push_cast
      field_simp [hvR.ne']
      linarith
  have hcnt : (Set.range (fun m : ℤ => ((m : ℝ) + δ) / (v : ℝ)) ∪
      Set.range (fun m : ℤ => ((m : ℝ) - δ) / (v : ℝ))).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  exact measure_mono_null hsub (hcnt.measure_zero volume)

private lemma volume_Ioo_eq_Ico (E : Set ℝ) (u w : ℝ) :
    volume (E ∩ Ioo u w) = volume (E ∩ Ico u w) := by
  have h1 : E ∩ Ioo u w ⊆ E ∩ Ico u w := fun x hx => ⟨hx.1, ⟨hx.2.1.le, hx.2.2⟩⟩
  have hdiff : (E ∩ Ico u w) \ (E ∩ Ioo u w) ⊆ {u} := by
    intro x ⟨⟨hxE, hlo, hhi⟩, hnot⟩
    show x = u
    by_contra hne
    exact hnot ⟨hxE, lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩
  have hnull : volume ((E ∩ Ico u w) \ (E ∩ Ioo u w)) = 0 :=
    measure_mono_null hdiff Real.volume_singleton
  have hle2 : volume (E ∩ Ico u w) ≤ volume (E ∩ Ioo u w) := by
    calc volume (E ∩ Ico u w)
        ≤ volume ((E ∩ Ioo u w) ∪ ((E ∩ Ico u w) \ (E ∩ Ioo u w))) :=
          measure_mono (fun x hx => by
            by_cases h : x ∈ E ∩ Ioo u w
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩)
      _ ≤ volume (E ∩ Ioo u w) + volume ((E ∩ Ico u w) \ (E ∩ Ioo u w)) :=
          measure_union_le _ _
      _ = volume (E ∩ Ioo u w) := by rw [hnull, add_zero]
  exact le_antisymm (measure_mono h1) hle2

private lemma volume_inter_Ico_shift (E : Set ℝ) (hE : MeasurableSet E)
    (T c0 : ℝ) (hper : ∀ x, x + T ∈ E ↔ x ∈ E) (hc1 : -T ≤ c0) (hc2 : c0 ≤ 0) :
    volume (E ∩ Ico c0 (c0 + T)) = volume (E ∩ Ico 0 T) := by
  have hsplit1 : E ∩ Ico c0 (c0 + T) = (E ∩ Ico c0 0) ∪ (E ∩ Ico 0 (c0 + T)) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩
      by_cases hx0 : x < 0
      · exact Or.inl ⟨hxE, hlo, hx0⟩
      · exact Or.inr ⟨hxE, not_lt.mp hx0, hhi⟩
    · rintro (⟨hxE, hlo, hhi⟩ | ⟨hxE, hlo, hhi⟩)
      · exact ⟨hxE, hlo, by linarith⟩
      · exact ⟨hxE, by linarith, hhi⟩
  have hsplit2 : E ∩ Ico 0 T = (E ∩ Ico 0 (c0 + T)) ∪ (E ∩ Ico (c0 + T) T) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩
      by_cases hxc : x < c0 + T
      · exact Or.inl ⟨hxE, hlo, hxc⟩
      · exact Or.inr ⟨hxE, not_lt.mp hxc, hhi⟩
    · rintro (⟨hxE, hlo, hhi⟩ | ⟨hxE, hlo, hhi⟩)
      · exact ⟨hxE, hlo, by linarith⟩
      · exact ⟨hxE, by linarith, hhi⟩
  have hdisj1 : Disjoint (E ∩ Ico c0 0) (E ∩ Ico 0 (c0 + T)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2.2, h2.2.1]
  have hdisj2 : Disjoint (E ∩ Ico 0 (c0 + T)) (E ∩ Ico (c0 + T) T) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2.2, h2.2.1]
  have hshift : E ∩ Ico c0 0 = (fun x : ℝ => x + T) ⁻¹' (E ∩ Ico (c0 + T) T) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ico, hper x]
    constructor
    · rintro ⟨hxE, hlo, hhi⟩; exact ⟨hxE, by linarith, by linarith⟩
    · rintro ⟨hxE, hlo, hhi⟩; exact ⟨hxE, by linarith, by linarith⟩
  have hvol_shift : volume (E ∩ Ico c0 0) = volume (E ∩ Ico (c0 + T) T) := by
    rw [hshift, measure_preimage_add_right]
  rw [hsplit1, hsplit2, measure_union hdisj1 (hE.inter measurableSet_Ico),
    measure_union hdisj2 (hE.inter measurableSet_Ico), hvol_shift, add_comm]

-- Step 1: Shortest congruence square properties
private def hitRel (a b c h : ℕ) : Prop :=
  ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
    (c : ℤ) ∣ (h : ℤ) * (a : ℤ) + j * (b : ℤ) ∨ (c : ℤ) ∣ (h : ℤ) * (b : ℤ) + j * (a : ℤ)

private lemma no_relation_radius_le_one {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hsum : a + b ≠ c) {r t : ℤ} (hnt : r ≠ 0 ∨ t ≠ 0)
    (hr : |r| ≤ 1) (ht : |t| ≤ 1) (hdvd : (c : ℤ) ∣ r * (a : ℤ) + t * (b : ℤ)) : False := by
  rcases hdvd with ⟨k, hk⟩
  have hr_cases : r = -1 ∨ r = 0 ∨ r = 1 := by
    rw [abs_le] at hr; omega
  have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by
    rw [abs_le] at ht; omega
  rcases hr_cases with rfl | rfl | rfl <;> rcases ht_cases with rfl | rfl | rfl
  · -- (-1, -1): -(a+b) = c*k
    have hk_eq : k = -1 ∨ k ≤ -2 ∨ 0 ≤ k := by omega
    rcases hk_eq with rfl | h1 | h2
    · exact hsum (by omega)
    · nlinarith
    · nlinarith
  · -- (-1, 0): -a = c*k
    have : k ≤ -1 ∨ 0 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (-1, 1): b-a = c*k
    have : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (0, -1): -b = c*k
    have : k ≤ -1 ∨ 0 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (0, 0)
    rcases hnt with h | h <;> exact h rfl
  · -- (0, 1): b = c*k
    have : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (1, -1): a-b = c*k
    have : k ≤ -1 ∨ 0 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (1, 0): a = c*k
    have : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases this with h1 | h2 <;> nlinarith
  · -- (1, 1): a+b = c*k
    have hk_eq : k = 1 ∨ k ≤ 0 ∨ 2 ≤ k := by omega
    rcases hk_eq with rfl | h1 | h2
    · exact hsum (by omega)
    · nlinarith
    · nlinarith

private lemma hitRel_of_relation {a b c : ℕ} {r t : ℤ}
    (hdvd : (c : ℤ) ∣ r * (a : ℤ) + t * (b : ℤ)) :
    hitRel a b c (max r.natAbs t.natAbs) := by
  set m : ℕ := max r.natAbs t.natAbs
  rcases le_total r.natAbs t.natAbs with hle | hle
  · have hm : m = t.natAbs := max_eq_right hle
    have hrm : |r| ≤ (m : ℤ) := by
      have : r.natAbs ≤ m := by omega
      have h1 : (r.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    rcases le_or_gt 0 t with ht0 | ht0
    · have htm : t = (m : ℤ) := by
        rw [hm, Int.natCast_natAbs, abs_of_nonneg ht0]
      refine ⟨r, Finset.mem_Icc.mpr (abs_le.mp hrm), Or.inr ?_⟩
      rw [← htm, add_comm]
      exact hdvd
    · have htm : -t = (m : ℤ) := by
        rw [hm, Int.natCast_natAbs, abs_of_neg ht0]
      have hneg : (c : ℤ) ∣ (-t) * (b : ℤ) + (-r) * (a : ℤ) := by
        have h1 : (-t) * (b : ℤ) + (-r) * (a : ℤ) = -(r * (a : ℤ) + t * (b : ℤ)) := by ring
        rw [h1]
        exact dvd_neg.mpr hdvd
      refine ⟨-r, Finset.mem_Icc.mpr (abs_le.mp (by rwa [abs_neg])), Or.inr ?_⟩
      rwa [← htm]
  · have hm : m = r.natAbs := max_eq_left hle
    have htm : |t| ≤ (m : ℤ) := by
      have : t.natAbs ≤ m := by omega
      have h1 : (t.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    rcases le_or_gt 0 r with hr0 | hr0
    · have hrm : r = (m : ℤ) := by
        rw [hm, Int.natCast_natAbs, abs_of_nonneg hr0]
      refine ⟨t, Finset.mem_Icc.mpr (abs_le.mp htm), Or.inl ?_⟩
      rwa [← hrm]
    · have hrm : -r = (m : ℤ) := by
        rw [hm, Int.natCast_natAbs, abs_of_neg hr0]
      have hneg : (c : ℤ) ∣ (-r) * (a : ℤ) + (-t) * (b : ℤ) := by
        have h1 : (-r) * (a : ℤ) + (-t) * (b : ℤ) = -(r * (a : ℤ) + t * (b : ℤ)) := by ring
        rw [h1]
        exact dvd_neg.mpr hdvd
      refine ⟨-t, Finset.mem_Icc.mpr (abs_le.mp (by rwa [abs_neg])), Or.inl ?_⟩
      rwa [← hrm]

private lemma exists_hitRel_le_sqrt {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hsum : a + b ≠ c) :
    ∃ m ∈ Finset.Icc 2 (Nat.sqrt c), hitRel a b c m := by
  set s : ℕ := Nat.sqrt c
  have hlt_sq : c < (s + 1) * (s + 1) := by
    have := Nat.lt_succ_sqrt c
    dsimp only [s]; nlinarith
  let dom : Finset (ℕ × ℕ) := Finset.range (s + 1) ×ˢ Finset.range (s + 1)
  let cod : Finset ℕ := Finset.range c
  let f : ℕ × ℕ → ℕ := fun p => (p.1 * a + p.2 * b) % c
  have hmaps : ∀ p ∈ dom, f p ∈ cod := fun p _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  have hcard : cod.card < dom.card := by
    simp only [cod, dom, Finset.card_product, Finset.card_range]
    exact hlt_sq
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [dom, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
  set r : ℤ := (p₁.1 : ℤ) - (p₂.1 : ℤ)
  set t : ℤ := (p₁.2 : ℤ) - (p₂.2 : ℤ)
  have hnt : r ≠ 0 ∨ t ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hne
    ext <;> omega
  have hdvd : (c : ℤ) ∣ r * (a : ℤ) + t * (b : ℤ) := by
    have h1 : c * ((p₁.1 * a + p₁.2 * b) / c) + (p₁.1 * a + p₁.2 * b) % c =
        p₁.1 * a + p₁.2 * b := Nat.div_add_mod _ c
    have h2 : c * ((p₂.1 * a + p₂.2 * b) / c) + (p₂.1 * a + p₂.2 * b) % c =
        p₂.1 * a + p₂.2 * b := Nat.div_add_mod _ c
    have h1Z : (c : ℤ) * (((p₁.1 * a + p₁.2 * b) / c : ℕ) : ℤ) +
        (((p₁.1 * a + p₁.2 * b) % c : ℕ) : ℤ) = (p₁.1 : ℤ) * (a : ℤ) + (p₁.2 : ℤ) * (b : ℤ) := by
      exact_mod_cast h1
    have h2Z : (c : ℤ) * (((p₂.1 * a + p₂.2 * b) / c : ℕ) : ℤ) +
        (((p₂.1 * a + p₂.2 * b) % c : ℕ) : ℤ) = (p₂.1 : ℤ) * (a : ℤ) + (p₂.2 : ℤ) * (b : ℤ) := by
      exact_mod_cast h2
    have hmZ : (((p₁.1 * a + p₁.2 * b) % c : ℕ) : ℤ) = (((p₂.1 * a + p₂.2 * b) % c : ℕ) : ℤ) := by
      exact_mod_cast hfeq
    refine ⟨(((p₁.1 * a + p₁.2 * b) / c : ℕ) : ℤ) - (((p₂.1 * a + p₂.2 * b) / c : ℕ) : ℤ), ?_⟩
    dsimp only [r, t]
    linarith
  set m : ℕ := max r.natAbs t.natAbs
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    have hr1 : |r| ≤ 1 := by
      have : r.natAbs ≤ 1 := by omega
      have h1 : (r.natAbs : ℤ) ≤ 1 := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    have ht1 : |t| ≤ 1 := by
      have : t.natAbs ≤ 1 := by omega
      have h1 : (t.natAbs : ℤ) ≤ 1 := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    exact no_relation_radius_le_one ha hab hbc hsum hnt hr1 ht1 hdvd
  have hm_le_s : m ≤ s := by
    have hr_le : r.natAbs ≤ s := by
      have : |r| ≤ (s : ℤ) := by rw [abs_le]; constructor <;> omega
      have : (r.natAbs : ℤ) ≤ (s : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast this
    have ht_le : t.natAbs ≤ s := by
      have : |t| ≤ (s : ℤ) := by rw [abs_le]; constructor <;> omega
      have : (t.natAbs : ℤ) ≤ (s : ℤ) := by rwa [Int.natCast_natAbs]
      exact_mod_cast this
    exact max_le hr_le ht_le
  exact ⟨m, Finset.mem_Icc.mpr ⟨hm_ge2, hm_le_s⟩, hitRel_of_relation hdvd⟩

open Classical in
private lemma rad_properties {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hsum : a + b ≠ c) :
    let S := (Finset.Icc 2 (Nat.sqrt c)).filter (fun h => hitRel a b c h)
    let A := S.min.untopD 0
    2 ≤ A ∧ A ≤ Nat.sqrt c ∧ hitRel a b c A ∧
    (∀ r t : ℤ, (r ≠ 0 ∨ t ≠ 0) → (c : ℤ) ∣ r * (a : ℤ) + t * (b : ℤ) →
      (A : ℤ) ≤ max |r| |t|) := by
  intro S A
  obtain ⟨m₀, hm₀_icc, hm₀_hit⟩ := exists_hitRel_le_sqrt ha hab hbc hsum
  have hSne : S.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_icc, hm₀_hit⟩⟩
  have hA_eq : A = S.min' hSne := by
    dsimp only [A]
    rw [← Finset.coe_min' hSne]
    rfl
  have hA_mem : A ∈ S := by
    rw [hA_eq]; exact Finset.min'_mem S hSne
  have hA_filt := Finset.mem_filter.mp hA_mem
  have hA_icc := Finset.mem_Icc.mp hA_filt.1
  refine ⟨hA_icc.1, hA_icc.2, hA_filt.2, ?_⟩
  intro r t hnt hdvd
  set m : ℕ := max r.natAbs t.natAbs
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt2
    have hr1 : |r| ≤ 1 := by
      have : r.natAbs ≤ 1 := by omega
      have h1 : (r.natAbs : ℤ) ≤ 1 := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    have ht1 : |t| ≤ 1 := by
      have : t.natAbs ≤ 1 := by omega
      have h1 : (t.natAbs : ℤ) ≤ 1 := by exact_mod_cast this
      rwa [Int.natCast_natAbs] at h1
    exact no_relation_radius_le_one ha hab hbc hsum hnt hr1 ht1 hdvd
  have hA_le_m : A ≤ m := by
    by_cases hms : m ≤ Nat.sqrt c
    · rw [hA_eq]
      exact Finset.min'_le S m (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_ge2, hms⟩, hitRel_of_relation hdvd⟩)
    · omega
  have hm_eq : (m : ℤ) = max |r| |t| := by
    dsimp only [m]
    rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
  rw [← hm_eq]
  exact_mod_cast hA_le_m

private lemma dvd_of_prim_dvd_mul {a b c : ℕ} (hprim : Nat.gcd (Nat.gcd a b) c = 1)
    {d : ℤ} (hda : (c : ℤ) ∣ (a : ℤ) * d) (hdb : (c : ℤ) ∣ (b : ℤ) * d) :
    (c : ℤ) ∣ d := by
  set g : ℕ := Nat.gcd a b
  have hbez1 : (g : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b :=
    Nat.gcd_eq_gcd_ab a b
  have hdg : (c : ℤ) ∣ (g : ℤ) * d := by
    have heq : (g : ℤ) * d = ((a : ℤ) * d) * Nat.gcdA a b + ((b : ℤ) * d) * Nat.gcdB a b := by
      rw [hbez1]; ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hda _) (dvd_mul_of_dvd_left hdb _)
  have hbez2 : (1 : ℤ) = (g : ℤ) * Nat.gcdA g c + (c : ℤ) * Nat.gcdB g c := by
    have h1 := Nat.gcd_eq_gcd_ab g c
    rw [hprim] at h1
    exact_mod_cast h1
  have hd_eq : d = ((g : ℤ) * d) * Nat.gcdA g c + (c : ℤ) * (Nat.gcdB g c * d) := by
    calc d = 1 * d := (one_mul d).symm
      _ = ((g : ℤ) * Nat.gcdA g c + (c : ℤ) * Nat.gcdB g c) * d := by rw [← hbez2]
      _ = ((g : ℤ) * d) * Nat.gcdA g c + (c : ℤ) * (Nat.gcdB g c * d) := by ring
  rw [hd_eq]
  exact dvd_add (dvd_mul_of_dvd_left hdg _) (dvd_mul_right _ _)

-- Step 2: Bucket injection for separated points in (-1/20, 1/20)
private lemma card_separated_in_open_tenth {α : Type*} [DecidableEq α] (S : Finset α)
    (c A : ℕ) (hc : 0 < c) (hA : 0 < A) (ξ : α → ℝ)
    (hmem : ∀ k ∈ S, ξ k ∈ Ioo (-(1 / 20 : ℝ)) (1 / 20))
    (hsep : ∀ k₁ ∈ S, ∀ k₂ ∈ S, k₁ ≠ k₂ → (A : ℝ) / (c : ℝ) ≤ |ξ k₁ - ξ k₂|) :
    S.card ≤ (c + 10 * A - 1) / (10 * A) := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hAR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  let u : α → ℝ := fun k => (c : ℝ) * (ξ k + 1 / 20) / (A : ℝ)
  let bucket : α → ℕ := fun k => ⌊u k⌋₊
  have hmaps : ∀ k ∈ S, bucket k ∈ Finset.range ((c + 10 * A - 1) / (10 * A)) := by
    intro k hk
    rw [Finset.mem_range]
    have hξ := hmem k hk
    have hu_nn : 0 ≤ u k := by
      dsimp only [u]
      exact div_nonneg (mul_nonneg hcR.le (by linarith [hξ.1])) hAR.le
    have hu_lt : u k < (c : ℝ) / (10 * (A : ℝ)) := by
      dsimp only [u]
      rw [div_lt_div_iff₀ hAR (by positivity)]
      have h10 : 10 * (ξ k + 1 / 20) < 1 := by linarith [hξ.2]
      have hca : 0 < (c : ℝ) * (A : ℝ) := mul_pos hcR hAR
      have hmul : ((c : ℝ) * (A : ℝ)) * (10 * (ξ k + 1 / 20)) < ((c : ℝ) * (A : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left h10 hca
      linarith
    have hfl_lt : (bucket k : ℝ) < (c : ℝ) / (10 * (A : ℝ)) :=
      (Nat.floor_le hu_nn).trans_lt hu_lt
    have hmul_lt : (bucket k : ℝ) * (10 * (A : ℝ)) < (c : ℝ) := by
      rwa [lt_div_iff₀ (by positivity)] at hfl_lt
    have hnat_lt : bucket k * (10 * A) < c := by exact_mod_cast hmul_lt
    have hd_pos : 0 < 10 * A := by omega
    have hle_sub : bucket k * (10 * A) ≤ c - 1 := by omega
    have hdiv_le : bucket k ≤ (c - 1) / (10 * A) := (Nat.le_div_iff_mul_le hd_pos).mpr hle_sub
    have hadd_div : (c + 10 * A - 1) / (10 * A) = (c - 1) / (10 * A) + 1 := by
      have h1 : c + 10 * A - 1 = (c - 1) + 10 * A := by omega
      rw [h1, Nat.add_div_right _ hd_pos]
    omega
  have hinj : Set.InjOn bucket (S : Set α) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have h1 := hsep k₁ hk₁ k₂ hk₂ hne
    have hξ1 := hmem k₁ hk₁
    have hξ2 := hmem k₂ hk₂
    have hu1_nn : 0 ≤ u k₁ :=
      div_nonneg (mul_nonneg hcR.le (by linarith [hξ1.1])) hAR.le
    have hu2_nn : 0 ≤ u k₂ :=
      div_nonneg (mul_nonneg hcR.le (by linarith [hξ2.1])) hAR.le
    have hdiff_ge1 : 1 ≤ |u k₁ - u k₂| := by
      have hsub : u k₁ - u k₂ = ((c : ℝ) / (A : ℝ)) * (ξ k₁ - ξ k₂) := by
        dsimp only [u]; field_simp [hAR.ne']; ring
      rw [hsub, abs_mul, abs_of_pos (div_pos hcR hAR)]
      have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hcR hAR).le
      have hcancel : (c : ℝ) / (A : ℝ) * ((A : ℝ) / (c : ℝ)) = 1 := by
        field_simp [hcR.ne', hAR.ne']
      linarith
    have h1a : (bucket k₁ : ℝ) ≤ u k₁ := Nat.floor_le hu1_nn
    have h1b : u k₁ < (bucket k₁ : ℝ) + 1 := Nat.lt_floor_add_one (u k₁)
    have h2a : (bucket k₂ : ℝ) ≤ u k₂ := Nat.floor_le hu2_nn
    have h2b : u k₂ < (bucket k₂ : ℝ) + 1 := Nat.lt_floor_add_one (u k₂)
    have hb_eq : (bucket k₁ : ℝ) = (bucket k₂ : ℝ) := by exact_mod_cast heq
    have hdiff_lt1 : |u k₁ - u k₂| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  have hle := Finset.card_le_card_of_injOn bucket hmaps hinj
  simpa using hle

-- Step 3: Fiberwise counting lemma for fixed x ∈ (-1/20, 1/20)
open Classical in
private lemma fiber_card_bound {a b c A : ℕ} (hc : 0 < c) (hprim : Nat.gcd (Nat.gcd a b) c = 1)
    (hA2 : 2 ≤ A) (hhit : hitRel a b c A)
    (hmin : ∀ r t : ℤ, (r ≠ 0 ∨ t ≠ 0) → (c : ℤ) ∣ r * (a : ℤ) + t * (b : ℤ) →
      (A : ℤ) ≤ max |r| |t|)
    (x : ℝ) :
    let K := (Finset.range c).filter (fun k : ℕ =>
      rho ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20 ∧
      rho ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20)
    K.card ≤ (A + 4) / 5 * ((c + 10 * A - 1) / (10 * A)) := by
  intro K
  by_cases hKempty : K = ∅
  · rw [hKempty]; simp
  have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hApos : 0 < A := by omega
  have hAR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hApos
  -- Extract shortest relation (p, q) with c ∣ p * a + q * b and (p = A ∧ |q| ≤ A) ∨ (q = A ∧ |p| ≤ A)
  obtain ⟨j₀, hj₀_mem, hj₀_dvd⟩ := hhit
  have hj₀_abs : |j₀| ≤ (A : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj₀_mem)
  have hex_pq : ∃ p q M : ℤ,
      p * (a : ℤ) + q * (b : ℤ) = (c : ℤ) * M ∧
      ((p = (A : ℤ) ∧ |q| ≤ (A : ℤ)) ∨ (q = (A : ℤ) ∧ |p| ≤ (A : ℤ))) := by
    rcases hj₀_dvd with ⟨M, hM⟩ | ⟨M, hM⟩
    · exact ⟨(A : ℤ), j₀, M, hM, Or.inl ⟨rfl, hj₀_abs⟩⟩
    · exact ⟨j₀, (A : ℤ), M, by linarith, Or.inr ⟨rfl, hj₀_abs⟩⟩
  rcases hex_pq with ⟨p, q, M, hpq_eq, hpq_face⟩
  have hp_abs : |p| ≤ (A : ℤ) := by
    rcases hpq_face with ⟨rfl, _⟩ | ⟨_, hp⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg A)]
    · exact hp
  have hq_abs : |q| ≤ (A : ℤ) := by
    rcases hpq_face with ⟨_, hq⟩ | ⟨rfl, _⟩
    · exact hq
    · rw [abs_of_nonneg (Int.natCast_nonneg A)]
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    rcases hpq_face with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · left; omega
    · right; omega
  -- Choose nearest integers m k, n k for each k ∈ K
  let mOf : ℕ → ℤ := fun k =>
    if h : k ∈ K then
      ((rho_lt_iff_exists_int _ _).mp (Finset.mem_filter.mp h).2.1).choose
    else 0
  let nOf : ℕ → ℤ := fun k =>
    if h : k ∈ K then
      ((rho_lt_iff_exists_int _ _).mp (Finset.mem_filter.mp h).2.2).choose
    else 0
  let α : ℕ → ℝ := fun k => (a : ℝ) * (((k : ℝ) + x) / (c : ℝ)) - (mOf k : ℝ)
  let β : ℕ → ℝ := fun k => (b : ℝ) * (((k : ℝ) + x) / (c : ℝ)) - (nOf k : ℝ)
  have hα_lt : ∀ k ∈ K, |α k| < 1 / 20 := by
    intro k hk
    dsimp only [α, mOf]
    simp only [hk, ↓reduceDIte]
    exact ((rho_lt_iff_exists_int _ _).mp (Finset.mem_filter.mp hk).2.1).choose_spec
  have hβ_lt : ∀ k ∈ K, |β k| < 1 / 20 := by
    intro k hk
    dsimp only [β, nOf]
    simp only [hk, ↓reduceDIte]
    exact ((rho_lt_iff_exists_int _ _).mp (Finset.mem_filter.mp hk).2.2).choose_spec
  let line : ℕ → ℤ := fun k => M * (k : ℤ) - p * mOf k - q * nOf k
  have hline_eq : ∀ k : ℕ,
      (p : ℝ) * α k + (q : ℝ) * β k = (M : ℝ) * x + (line k : ℝ) := by
    intro k
    have hpqR : (p : ℝ) * (a : ℝ) + (q : ℝ) * (b : ℝ) = (c : ℝ) * (M : ℝ) := by
      exact_mod_cast hpq_eq
    dsimp only [α, β, line]
    push_cast
    have hlin : (p : ℝ) * ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) +
        (q : ℝ) * ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ))) = (M : ℝ) * ((k : ℝ) + x) := by
      calc (p : ℝ) * ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) +
            (q : ℝ) * ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ)))
          = ((p : ℝ) * (a : ℝ) + (q : ℝ) * (b : ℝ)) * (((k : ℝ) + x) / (c : ℝ)) := by ring
        _ = ((c : ℝ) * (M : ℝ)) * (((k : ℝ) + x) / (c : ℝ)) := by rw [hpqR]
        _ = (M : ℝ) * ((k : ℝ) + x) := by field_simp [hcR.ne']
    linarith
  have hlin_abs : ∀ k ∈ K, |(p : ℝ) * α k + (q : ℝ) * β k| < (A : ℝ) / 10 := by
    intro k hk
    have h1 := abs_add_le ((p : ℝ) * α k) ((q : ℝ) * β k)
    rw [abs_mul, abs_mul] at h1
    have hpR : |(p : ℝ)| ≤ (A : ℝ) := by
      have : ((|p| : ℤ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hp_abs
      simpa [Int.cast_abs] using this
    have hqR : |(q : ℝ)| ≤ (A : ℝ) := by
      have : ((|q| : ℤ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hq_abs
      simpa [Int.cast_abs] using this
    have hαk := hα_lt k hk
    have hβk := hβ_lt k hk
    have hstrict : |(p : ℝ)| * |α k| + |(q : ℝ)| * |β k| <
        |(p : ℝ)| * (1 / 20) + |(q : ℝ)| * (1 / 20) := by
      rcases hpq_ne with hp0 | hq0
      · have hp_pos : 0 < |(p : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hp0)
        have hlt1 : |(p : ℝ)| * |α k| < |(p : ℝ)| * (1 / 20) :=
          mul_lt_mul_of_pos_left hαk hp_pos
        have hle2 : |(q : ℝ)| * |β k| ≤ |(q : ℝ)| * (1 / 20) :=
          mul_le_mul_of_nonneg_left hβk.le (abs_nonneg _)
        linarith
      · have hq_pos : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq0)
        have hle1 : |(p : ℝ)| * |α k| ≤ |(p : ℝ)| * (1 / 20) :=
          mul_le_mul_of_nonneg_left hαk.le (abs_nonneg _)
        have hlt2 : |(q : ℝ)| * |β k| < |(q : ℝ)| * (1 / 20) :=
          mul_lt_mul_of_pos_left hβk hq_pos
        linarith
    linarith
  -- Bound the number of distinct lines
  have hlines_card : (K.image line).card ≤ (A + 4) / 5 := by
    have himg_ne : (K.image line).Nonempty := hKne.image line
    set lmin : ℤ := (K.image line).min' himg_ne
    have hlmin_mem : lmin ∈ K.image line := Finset.min'_mem _ himg_ne
    rcases Finset.mem_image.mp hlmin_mem with ⟨k₀, hk₀K, hk₀_eq⟩
    have hsub : K.image line ⊆ Finset.Icc lmin (lmin + (((A - 1) / 5 : ℕ) : ℤ)) := by
      intro l hl
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le _ l hl, ?_⟩
      rcases Finset.mem_image.mp hl with ⟨k, hkK, rfl⟩
      have hdiffR : ((line k - line k₀ : ℤ) : ℝ) < (A : ℝ) / 5 := by
        have h1 : (line k : ℝ) - (line k₀ : ℝ) =
            ((p : ℝ) * α k + (q : ℝ) * β k) - ((p : ℝ) * α k₀ + (q : ℝ) * β k₀) := by
          linarith [hline_eq k, hline_eq k₀]
        have h2 := hlin_abs k hkK
        have h3 := hlin_abs k₀ hk₀K
        rw [abs_lt] at h2 h3
        push_cast
        linarith
      have h5R : (5 * (line k - line k₀) : ℝ) < (A : ℝ) := by
        push_cast at hdiffR ⊢
        linarith
      have h5Z : 5 * (line k - line k₀) < (A : ℤ) := by exact_mod_cast h5R
      rw [← hk₀_eq]
      omega
    have hle := Finset.card_le_card hsub
    rw [Int.card_Icc] at hle
    omega
  -- Bound the number of points on each line
  have hper_line : ∀ l ∈ K.image line,
      (K.filter (fun k => line k = l)).card ≤ (c + 10 * A - 1) / (10 * A) := by
    intro l _
    set Kl := K.filter (fun k => line k = l)
    have hpair_sep : ∀ k₁ ∈ Kl, ∀ k₂ ∈ Kl, k₁ ≠ k₂ →
        let U : ℤ := (a : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (mOf k₁ - mOf k₂)
        let V : ℤ := (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (nOf k₁ - nOf k₂)
        (c : ℝ) * (α k₁ - α k₂) = (U : ℝ) ∧
        (c : ℝ) * (β k₁ - β k₂) = (V : ℝ) ∧
        p * U + q * V = 0 ∧
        (A : ℤ) ≤ max |U| |V| := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk₁K : k₁ ∈ K := (Finset.mem_filter.mp hk₁).1
      have hk₂K : k₂ ∈ K := (Finset.mem_filter.mp hk₂).1
      have hl₁ : line k₁ = l := (Finset.mem_filter.mp hk₁).2
      have hl₂ : line k₂ = l := (Finset.mem_filter.mp hk₂).2
      have hk₁_lt : k₁ < c := Finset.mem_range.mp (Finset.mem_filter.mp hk₁K).1
      have hk₂_lt : k₂ < c := Finset.mem_range.mp (Finset.mem_filter.mp hk₂K).1
      intro U V
      have hU_eq : (c : ℝ) * (α k₁ - α k₂) = (U : ℝ) := by
        dsimp only [α, U]
        push_cast
        field_simp [hcR.ne']
        ring
      have hV_eq : (c : ℝ) * (β k₁ - β k₂) = (V : ℝ) := by
        dsimp only [β, V]
        push_cast
        field_simp [hcR.ne']
        ring
      have hlin_zero : p * U + q * V = 0 := by
        have hR : ((p * U + q * V : ℤ) : ℝ) = 0 := by
          push_cast
          rw [← hU_eq, ← hV_eq]
          have h1 := hline_eq k₁
          have h2 := hline_eq k₂
          rw [hl₁] at h1
          rw [hl₂] at h2
          have hsub : (p : ℝ) * (α k₁ - α k₂) + (q : ℝ) * (β k₁ - β k₂) = 0 := by linarith
          calc (p : ℝ) * ((c : ℝ) * (α k₁ - α k₂)) + (q : ℝ) * ((c : ℝ) * (β k₁ - β k₂))
              = (c : ℝ) * ((p : ℝ) * (α k₁ - α k₂) + (q : ℝ) * (β k₁ - β k₂)) := by ring
            _ = 0 := by rw [hsub, mul_zero]
        exact_mod_cast hR
      have hrot_dvd : (c : ℤ) ∣ V * (a : ℤ) + (-U) * (b : ℤ) := by
        refine ⟨(b : ℤ) * (mOf k₁ - mOf k₂) - (a : ℤ) * (nOf k₁ - nOf k₂), ?_⟩
        dsimp only [U, V]; ring
      have hrot_nt : V ≠ 0 ∨ -U ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hV0 : V = 0 := hboth.1
        have hU0 : U = 0 := by linarith only [hboth.2]
        have hda : (c : ℤ) ∣ (a : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) :=
          ⟨mOf k₁ - mOf k₂, by dsimp only [U] at hU0; linarith only [hU0]⟩
        have hdb : (c : ℤ) ∣ (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) :=
          ⟨nOf k₁ - nOf k₂, by dsimp only [V] at hV0; linarith only [hV0]⟩
        have hdc : (c : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := dvd_of_prim_dvd_mul hprim hda hdb
        rcases hdc with ⟨t, ht⟩
        have ht0 : t = 0 := by
          have hbd : -(c : ℤ) < (k₁ : ℤ) - (k₂ : ℤ) ∧ (k₁ : ℤ) - (k₂ : ℤ) < (c : ℤ) := by omega
          nlinarith only [ht, hbd]
        rw [ht0, mul_zero] at ht
        exact hne (by omega)
      have hmin_UV : (A : ℤ) ≤ max |U| |V| := by
        have h1 := hmin V (-U) hrot_nt hrot_dvd
        rw [abs_neg, max_comm] at h1
        exact h1
      exact ⟨hU_eq, hV_eq, hlin_zero, hmin_UV⟩
    rcases hpq_face with ⟨hpA, hqle⟩ | ⟨hqA, hple⟩
    · -- p = A, |q| ≤ A → project onto β
      refine card_separated_in_open_tenth Kl c A hc hApos β ?_ ?_
      · intro k hk
        exact abs_lt.mp (hβ_lt k (Finset.mem_filter.mp hk).1)
      · intro k₁ hk₁ k₂ hk₂ hne
        obtain ⟨_, hV_eq, hlin_zero, hmin_UV⟩ := hpair_sep k₁ hk₁ k₂ hk₂ hne
        set U : ℤ := (a : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (mOf k₁ - mOf k₂)
        set V : ℤ := (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (nOf k₁ - nOf k₂)
        have hU_le_V : |U| ≤ |V| := by
          have h1 : (A : ℤ) * |U| = |q| * |V| := by
            have heq : p * U = -(q * V) := eq_neg_of_add_eq_zero_left hlin_zero
            have habs := congrArg abs heq
            rw [abs_neg, abs_mul, abs_mul, hpA, abs_of_nonneg (Int.natCast_nonneg A)] at habs
            exact habs
          have h2 : |q| * |V| ≤ (A : ℤ) * |V| := mul_le_mul_of_nonneg_right hqle (abs_nonneg V)
          have hAZ : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hApos
          exact le_of_mul_le_mul_left (h1.le.trans h2) hAZ
        have hA_le_V : (A : ℤ) ≤ |V| := by
          rwa [max_eq_right hU_le_V] at hmin_UV
        have hAR_le : (A : ℝ) ≤ (c : ℝ) * |β k₁ - β k₂| := by
          have hVR : (A : ℝ) ≤ |(V : ℝ)| := by
            have : ((A : ℤ) : ℝ) ≤ ((|V| : ℤ) : ℝ) := by exact_mod_cast hA_le_V
            simpa [Int.cast_abs] using this
          rw [← hV_eq, abs_mul, abs_of_pos hcR] at hVR
          exact hVR
        exact (div_le_iff₀ hcR).mpr (by rw [mul_comm]; exact hAR_le)
    · -- q = A, |p| ≤ A → project onto α
      refine card_separated_in_open_tenth Kl c A hc hApos α ?_ ?_
      · intro k hk
        exact abs_lt.mp (hα_lt k (Finset.mem_filter.mp hk).1)
      · intro k₁ hk₁ k₂ hk₂ hne
        obtain ⟨hU_eq, _, hlin_zero, hmin_UV⟩ := hpair_sep k₁ hk₁ k₂ hk₂ hne
        set U : ℤ := (a : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (mOf k₁ - mOf k₂)
        set V : ℤ := (b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ)) - (c : ℤ) * (nOf k₁ - nOf k₂)
        have hV_le_U : |V| ≤ |U| := by
          have h1 : (A : ℤ) * |V| = |p| * |U| := by
            have heq : q * V = -(p * U) := eq_neg_of_add_eq_zero_right hlin_zero
            have habs := congrArg abs heq
            rw [abs_neg, abs_mul, abs_mul, hqA, abs_of_nonneg (Int.natCast_nonneg A)] at habs
            exact habs
          have h2 : |p| * |U| ≤ (A : ℤ) * |U| := mul_le_mul_of_nonneg_right hple (abs_nonneg U)
          have hAZ : (0 : ℤ) < (A : ℤ) := Int.natCast_pos.mpr hApos
          exact le_of_mul_le_mul_left (h1.le.trans h2) hAZ
        have hA_le_U : (A : ℤ) ≤ |U| := by
          rwa [max_eq_left hV_le_U] at hmin_UV
        have hAR_le : (A : ℝ) ≤ (c : ℝ) * |α k₁ - α k₂| := by
          have hUR : (A : ℝ) ≤ |(U : ℝ)| := by
            have : ((A : ℤ) : ℝ) ≤ ((|U| : ℤ) : ℝ) := by exact_mod_cast hA_le_U
            simpa [Int.cast_abs] using this
          rw [← hU_eq, abs_mul, abs_of_pos hcR] at hUR
          exact hUR
        exact (div_le_iff₀ hcR).mpr (by rw [mul_comm]; exact hAR_le)
  calc K.card
      = ∑ l ∈ K.image line, (K.filter (fun k => line k = l)).card :=
        Finset.card_eq_sum_card_fiberwise (fun k hk => Finset.mem_image_of_mem line hk)
    _ ≤ ∑ _l ∈ K.image line, ((c + 10 * A - 1) / (10 * A)) :=
        Finset.sum_le_sum hper_line
    _ = (K.image line).card * ((c + 10 * A - 1) / (10 * A)) := by simp
    _ ≤ (A + 4) / 5 * ((c + 10 * A - 1) / (10 * A)) :=
        Nat.mul_le_mul_right _ hlines_card

-- Step 4: Integrate the fiberwise bound over x ∈ (-1/20, 1/20)
open Classical in
private lemma main_bound {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hprim : Nat.gcd (Nat.gcd a b) c = 1) (hsum : a + b ≠ c) :
    let S := (Finset.Icc 2 (Nat.sqrt c)).filter (fun h => hitRel a b c h)
    let A := S.min.untopD 0
    volume.real ({t ∈ Ioo (0 : ℝ) 1 | rho ((a : ℝ) * t) ≤ 1 / 20} ∩
                 {t ∈ Ioo (0 : ℝ) 1 | rho ((b : ℝ) * t) ≤ 1 / 20} ∩
                 {t ∈ Ioo (0 : ℝ) 1 | rho ((c : ℝ) * t) ≤ 1 / 20}) ≤
      (((A + 4) / 5 * ((c + 10 * A - 1) / (10 * A)) : ℕ) : ℝ) / (10 * (c : ℝ)) := by
  intro S A
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  obtain ⟨hA2, _, hAhit, hAmin⟩ := rad_properties ha hab hbc hsum
  let G : Set ℝ := {t : ℝ |
    rho ((a : ℝ) * t) < 1 / 20 ∧ rho ((b : ℝ) * t) < 1 / 20 ∧ rho ((c : ℝ) * t) < 1 / 20}
  have hG_meas : MeasurableSet G := by
    have h1 : MeasurableSet {t : ℝ | rho ((a : ℝ) * t) < 1 / 20} :=
      measurableSet_Iio.preimage (measurable_rho.comp (measurable_const.mul measurable_id))
    have h2 : MeasurableSet {t : ℝ | rho ((b : ℝ) * t) < 1 / 20} :=
      measurableSet_Iio.preimage (measurable_rho.comp (measurable_const.mul measurable_id))
    have h3 : MeasurableSet {t : ℝ | rho ((c : ℝ) * t) < 1 / 20} :=
      measurableSet_Iio.preimage (measurable_rho.comp (measurable_const.mul measurable_id))
    exact h1.inter (h2.inter h3)
  have hG_per : ∀ t : ℝ, t + 1 ∈ G ↔ t ∈ G := by
    intro t
    simp only [G, mem_ofPred_eq]
    have ha1 : (a : ℝ) * (t + 1) = (a : ℝ) * t + ((a : ℤ) : ℝ) := by push_cast; ring
    have hb1 : (b : ℝ) * (t + 1) = (b : ℝ) * t + ((b : ℤ) : ℝ) := by push_cast; ring
    have hc1 : (c : ℝ) * (t + 1) = (c : ℝ) * t + ((c : ℤ) : ℝ) := by push_cast; ring
    rw [ha1, hb1, hc1, rho_add_int, rho_add_int, rho_add_int]
  -- Closed bad triple differs from G ∩ (0, 1) by a null set
  let BadCl : Set ℝ :=
    {t ∈ Ioo (0 : ℝ) 1 | rho ((a : ℝ) * t) ≤ 1 / 20} ∩
    {t ∈ Ioo (0 : ℝ) 1 | rho ((b : ℝ) * t) ≤ 1 / 20} ∩
    {t ∈ Ioo (0 : ℝ) 1 | rho ((c : ℝ) * t) ≤ 1 / 20}
  have hBadCl_le : volume BadCl ≤ volume (G ∩ Ioo (0 : ℝ) 1) := by
    let Null : Set ℝ :=
      {t : ℝ | rho ((a : ℝ) * t) = 1 / 20} ∪
      {t : ℝ | rho ((b : ℝ) * t) = 1 / 20} ∪
      {t : ℝ | rho ((c : ℝ) * t) = 1 / 20}
    have hNull0 : volume Null = 0 := by
      have h1 : volume Null ≤
          volume ({t : ℝ | rho ((a : ℝ) * t) = 1 / 20} ∪ {t : ℝ | rho ((b : ℝ) * t) = 1 / 20}) +
          volume {t : ℝ | rho ((c : ℝ) * t) = 1 / 20} :=
        measure_union_le _ _
      have h2 : volume ({t : ℝ | rho ((a : ℝ) * t) = 1 / 20} ∪
            {t : ℝ | rho ((b : ℝ) * t) = 1 / 20}) ≤
          volume {t : ℝ | rho ((a : ℝ) * t) = 1 / 20} +
          volume {t : ℝ | rho ((b : ℝ) * t) = 1 / 20} :=
        measure_union_le _ _
      rw [volume_rho_eq_zero c hc (1 / 20)] at h1
      rw [volume_rho_eq_zero a ha (1 / 20), volume_rho_eq_zero b hb (1 / 20)] at h2
      have h3 : volume Null ≤ 0 := by
        calc volume Null ≤ volume ({t : ℝ | rho ((a : ℝ) * t) = 1 / 20} ∪
              {t : ℝ | rho ((b : ℝ) * t) = 1 / 20}) + 0 := h1
          _ ≤ (0 + 0) + 0 := by gcongr
          _ = 0 := by simp
      exact le_antisymm h3 zero_le
    have hcov : BadCl ⊆ (G ∩ Ioo (0 : ℝ) 1) ∪ Null := by
      intro t ⟨⟨⟨ht01, ha_le⟩, ⟨_, hb_le⟩⟩, ⟨_, hc_le⟩⟩
      by_cases ha_eq : rho ((a : ℝ) * t) = 1 / 20
      · exact Or.inr (Or.inl (Or.inl ha_eq))
      by_cases hb_eq : rho ((b : ℝ) * t) = 1 / 20
      · exact Or.inr (Or.inl (Or.inr hb_eq))
      by_cases hc_eq : rho ((c : ℝ) * t) = 1 / 20
      · exact Or.inr (Or.inr hc_eq)
      exact Or.inl ⟨⟨lt_of_le_of_ne ha_le ha_eq, lt_of_le_of_ne hb_le hb_eq,
        lt_of_le_of_ne hc_le hc_eq⟩, ht01⟩
    calc volume BadCl
        ≤ volume ((G ∩ Ioo (0 : ℝ) 1) ∪ Null) := measure_mono hcov
      _ ≤ volume (G ∩ Ioo (0 : ℝ) 1) + volume Null := measure_union_le _ _
      _ = volume (G ∩ Ioo (0 : ℝ) 1) := by rw [hNull0, add_zero]
  -- Shift G ∩ (0, 1) to Ico (-1/(20c)) (1 - 1/(20c)) and split into c pieces
  let Slice : ℕ → Set ℝ := fun k =>
    G ∩ Ioo (((k : ℝ) - 1 / 20) / (c : ℝ)) (((k : ℝ) + 1 / 20) / (c : ℝ))
  let Piece : ℕ → Set ℝ := fun k =>
    {x : ℝ | x ∈ Ioo (-(1 / 20 : ℝ)) (1 / 20) ∧
      rho ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20 ∧
      rho ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20}
  have hPiece_eq : ∀ k : ℕ,
      Piece k = (fun x : ℝ => (1 / (c : ℝ)) * x) ⁻¹'
        ((fun z : ℝ => (k : ℝ) / (c : ℝ) + z) ⁻¹' Slice k) := by
    intro k
    ext x
    simp only [Piece, Slice, G, mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    have hlin : (k : ℝ) / (c : ℝ) + (1 / (c : ℝ)) * x = ((k : ℝ) + x) / (c : ℝ) := by
      field_simp [hcR.ne']
    rw [hlin]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ha_lt, hb_lt⟩
      have hc_lt : rho ((c : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20 := by
        rw [rho_lt_iff_exists_int]
        refine ⟨(k : ℤ), ?_⟩
        have hmul : (c : ℝ) * (((k : ℝ) + x) / (c : ℝ)) - ((k : ℤ) : ℝ) = x := by
          push_cast; field_simp [hcR.ne']; ring
        rw [hmul, abs_lt]
        exact ⟨hx1, hx2⟩
      exact ⟨⟨ha_lt, hb_lt, hc_lt⟩,
        div_lt_div_of_pos_right (by linarith) hcR,
        div_lt_div_of_pos_right (by linarith) hcR⟩
    · rintro ⟨⟨ha_lt, hb_lt, _⟩, hlo, hhi⟩
      have hx1 : -(1 / 20 : ℝ) < x := by
        have := (div_lt_div_iff_of_pos_right hcR).mp hlo; linarith
      have hx2 : x < 1 / 20 := by
        have := (div_lt_div_iff_of_pos_right hcR).mp hhi; linarith
      exact ⟨⟨hx1, hx2⟩, ha_lt, hb_lt⟩
  have hSlice_meas : ∀ k : ℕ, MeasurableSet (Slice k) := fun _ => hG_meas.inter measurableSet_Ioo
  have hPiece_meas : ∀ k : ℕ, MeasurableSet (Piece k) := fun k => by
    rw [hPiece_eq k]
    exact (hSlice_meas k).preimage
      ((measurable_const.add measurable_id).comp (measurable_const.mul measurable_id))
  have hPiece_vol : ∀ k : ℕ, volume (Piece k) = ENNReal.ofReal (c : ℝ) * volume (Slice k) := by
    intro k
    rw [hPiece_eq k, Real.volume_preimage_mul_left (by positivity : (1 / (c : ℝ)) ≠ 0),
      measure_preimage_add]
    have hinv : |(1 / (c : ℝ))⁻¹| = (c : ℝ) := by
      rw [one_div, inv_inv, abs_of_pos hcR]
    rw [hinv]
  have hSlice_disj : Set.PairwiseDisjoint (Finset.range c : Set ℕ) Slice := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have h1 : ((k₁ : ℝ) + 1 / 20) / (c : ℝ) ≤ ((k₂ : ℝ) - 1 / 20) / (c : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hcR.le
      linarith [ht1.2.2, ht2.2.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have h1 : ((k₂ : ℝ) + 1 / 20) / (c : ℝ) ≤ ((k₁ : ℝ) - 1 / 20) / (c : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hcR.le
      linarith [ht2.2.2, ht1.2.1]
  have hG_cov : G ∩ Ico (-(1 / (20 * (c : ℝ)))) (-(1 / (20 * (c : ℝ))) + 1) ⊆
      ⋃ k ∈ Finset.range c, Slice k := by
    intro t ⟨htG, htlo, hthi⟩
    obtain ⟨k, hk⟩ := (rho_lt_iff_exists_int _ _).mp htG.2.2
    rw [abs_lt] at hk
    have hct_lo : -(1 / 20 : ℝ) ≤ (c : ℝ) * t := by
      have := mul_le_mul_of_nonneg_left htlo hcR.le
      have h1 : (c : ℝ) * (-(1 / (20 * (c : ℝ)))) = -(1 / 20 : ℝ) := by
        field_simp [hcR.ne']
      linarith
    have hct_hi : (c : ℝ) * t < (c : ℝ) - 1 / 20 := by
      have := mul_lt_mul_of_pos_left hthi hcR
      have h1 : (c : ℝ) * (-(1 / (20 * (c : ℝ))) + 1) = (c : ℝ) - 1 / 20 := by
        field_simp [hcR.ne']; ring
      linarith
    have hk_nn : 0 ≤ k := by
      have : -(1 : ℝ) < (k : ℝ) := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast this
      omega
    have hk_lt : k < (c : ℤ) := by
      have : (k : ℝ) < (c : ℝ) := by linarith
      exact_mod_cast this
    have hk_nat_lt : k.toNat < c := by omega
    have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have h1 : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_nn
      exact_mod_cast h1
    refine mem_iUnion₂.mpr ⟨k.toNat, Finset.mem_range.mpr hk_nat_lt, htG, ?_, ?_⟩
    · rw [div_lt_iff₀ hcR, hk_cast]; linarith
    · rw [lt_div_iff₀ hcR, hk_cast]; linarith
  have hG_vol_le :
      ENNReal.ofReal (c : ℝ) * volume (G ∩ Ioo (0 : ℝ) 1) ≤
      ∑ k ∈ Finset.range c, volume (Piece k) := by
    have hshift : volume (G ∩ Ioo (0 : ℝ) 1) =
        volume (G ∩ Ico (-(1 / (20 * (c : ℝ)))) (-(1 / (20 * (c : ℝ))) + 1)) := by
      rw [volume_Ioo_eq_Ico G 0 1]
      have hc1 : -(1 : ℝ) ≤ -(1 / (20 * (c : ℝ))) := by
        have h1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        have h2 : 1 / (20 * (c : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hc2 : -(1 / (20 * (c : ℝ))) ≤ 0 := by
        have : 0 ≤ 1 / (20 * (c : ℝ)) := by positivity
        linarith
      exact (volume_inter_Ico_shift G hG_meas 1 (-(1 / (20 * (c : ℝ)))) hG_per hc1 hc2).symm
    have hle_sum : volume (G ∩ Ioo (0 : ℝ) 1) ≤ ∑ k ∈ Finset.range c, volume (Slice k) := by
      rw [hshift, ← measure_biUnion_finset hSlice_disj (fun k _ => hSlice_meas k)]
      exact measure_mono hG_cov
    calc ENNReal.ofReal (c : ℝ) * volume (G ∩ Ioo (0 : ℝ) 1)
        ≤ ENNReal.ofReal (c : ℝ) * ∑ k ∈ Finset.range c, volume (Slice k) := by gcongr
      _ = ∑ k ∈ Finset.range c, ENNReal.ofReal (c : ℝ) * volume (Slice k) := Finset.mul_sum _ _ _
      _ = ∑ k ∈ Finset.range c, volume (Piece k) :=
          Finset.sum_congr rfl fun k _ => (hPiece_vol k).symm
  -- Integrate the fiberwise bound over Ioo (-1/20) (1/20)
  set B : ℕ := (A + 4) / 5 * ((c + 10 * A - 1) / (10 * A))
  have hm_piece : ∀ k ∈ Finset.range c, Measurable ((Piece k).indicator (1 : ℝ → ENNReal)) :=
    fun k _ => measurable_const.indicator (hPiece_meas k)
  have hsum_piece_le : ∑ k ∈ Finset.range c, volume (Piece k) ≤
      (B : ENNReal) * ENNReal.ofReal (1 / 10 : ℝ) := by
    have hvol_tenth : volume (Ioo (-(1 / 20 : ℝ)) (1 / 20)) = ENNReal.ofReal (1 / 10 : ℝ) := by
      rw [Real.volume_Ioo]
      congr 1; norm_num
    have hpt : ∀ x ∈ Ioo (-(1 / 20 : ℝ)) (1 / 20),
        (∑ k ∈ Finset.range c, (Piece k).indicator (1 : ℝ → ENNReal) x) ≤ (B : ENNReal) := by
      intro x hx
      have hcard_eq :
          ∑ k ∈ Finset.range c, (Piece k).indicator (1 : ℝ → ENNReal) x =
          (((Finset.range c).filter (fun k : ℕ =>
            rho ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20 ∧
            rho ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20)).card : ENNReal) := by
        have h1 : ∀ k ∈ Finset.range c,
            (Piece k).indicator (1 : ℝ → ENNReal) x =
            if (rho ((a : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20 ∧
                rho ((b : ℝ) * (((k : ℝ) + x) / (c : ℝ))) < 1 / 20)
            then (1 : ENNReal) else 0 := by
          intro k _
          split_ifs with hcond
          · have hmem : x ∈ Piece k := ⟨hx, hcond⟩
            rw [Set.indicator_of_mem hmem, Pi.one_apply]
          · have hnot : x ∉ Piece k := fun hm => hcond hm.2
            rw [Set.indicator_of_notMem hnot]
        rw [Finset.sum_congr rfl h1, Finset.sum_boole]
      rw [hcard_eq]
      exact_mod_cast fiber_card_bound hc hprim hA2 hAhit hAmin x
    have hsub_tenth : ∀ k ∈ Finset.range c, Piece k ⊆ Ioo (-(1 / 20 : ℝ)) (1 / 20) :=
      fun _ _ _ hx => hx.1
    calc ∑ k ∈ Finset.range c, volume (Piece k)
        = ∑ k ∈ Finset.range c, ∫⁻ x in Ioo (-(1 / 20 : ℝ)) (1 / 20),
            (Piece k).indicator (1 : ℝ → ENNReal) x := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [lintegral_indicator_one (hPiece_meas k), Measure.restrict_apply (hPiece_meas k),
            Set.inter_eq_left.mpr (hsub_tenth k hk)]
      _ = ∫⁻ x in Ioo (-(1 / 20 : ℝ)) (1 / 20),
            ∑ k ∈ Finset.range c, (Piece k).indicator (1 : ℝ → ENNReal) x :=
          (lintegral_finsetSum _ hm_piece).symm
      _ ≤ ∫⁻ _x in Ioo (-(1 / 20 : ℝ)) (1 / 20), (B : ENNReal) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hpt)
      _ = (B : ENNReal) * ENNReal.ofReal (1 / 10 : ℝ) := by
          rw [setLIntegral_const, hvol_tenth]
  have hfinal_enn : ENNReal.ofReal (c : ℝ) * volume BadCl ≤
      (B : ENNReal) * ENNReal.ofReal (1 / 10 : ℝ) := by
    calc ENNReal.ofReal (c : ℝ) * volume BadCl
        ≤ ENNReal.ofReal (c : ℝ) * volume (G ∩ Ioo (0 : ℝ) 1) := by gcongr
      _ ≤ ∑ k ∈ Finset.range c, volume (Piece k) := hG_vol_le
      _ ≤ (B : ENNReal) * ENNReal.ofReal (1 / 10 : ℝ) := hsum_piece_le
  have hrhs_ne : (B : ENNReal) * ENNReal.ofReal (1 / 10 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top B) ENNReal.ofReal_ne_top
  have hto := ENNReal.toReal_mono hrhs_ne hfinal_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcR.le,
    ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 10)] at hto
  rw [MeasureTheory.measureReal_def]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 10 * (c : ℝ))]
  linarith

end NonadditiveLinePackingAux

theorem Conjectures.LonelyRunner.NonadditiveTripleLinePackingBound : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
    let rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    ∀ a b c : ℕ, prim a b c → a+b ≠ c →
      let h := rad a b c
      vol (bad a ∩ bad b ∩ bad c) ≤
        (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℝ) / (10*(c : ℝ))) := by
  classical
  intro bad vol hit rad prim a b c hprim hsum h
  rcases hprim with ⟨ha, hab, hbc, hgcd⟩
  have hfilt_eq :
      (Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c) =
      @Finset.filter ℕ (fun k => NonadditiveLinePackingAux.hitRel a b c k)
        (Classical.decPred _) (Finset.Icc 2 (Nat.sqrt c)) := by
    ext k
    simp only [Finset.mem_filter]
    rfl
  have hrad_eq : h =
      ((@Finset.filter ℕ (fun k => NonadditiveLinePackingAux.hitRel a b c k)
        (Classical.decPred _) (Finset.Icc 2 (Nat.sqrt c))).min).untopD 0 := by
    dsimp only [h, rad]
    rw [hfilt_eq]
  rw [hrad_eq]
  exact NonadditiveLinePackingAux.main_bound ha hab hbc hgcd hsum
