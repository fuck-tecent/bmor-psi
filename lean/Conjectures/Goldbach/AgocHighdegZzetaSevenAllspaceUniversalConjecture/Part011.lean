import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part008
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod

-- ConeCover
section
open NumberField CMGold MeasureTheory Filter
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open scoped BigOperators Topology Pointwise Classical
namespace Seven
noncomputable section

theorem cone_degree : Module.finrank ℚ K = 6 := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  rw [IsCyclotomicExtension.Rat.finrank 7 K, Nat.totient_prime (by decide : Nat.Prime 7)]

abbrev ConeIndex := Idx K → ℤ

def coneCell (h : ℕ) (n : ConeIndex) : Finset O :=
  (Fintype.piFinset fun i : Idx K => Finset.Ico (n i * h) (n i * h + h)).image
    (RingOfIntegers.basis K).equivFun.symm

def coneIndex (h : ℕ) (x : O) : ConeIndex := fun i => coord x i / (h : ℤ)

theorem coneCell_mem {h : ℕ} {n : ConeIndex} {x : O} :
    x ∈ coneCell h n ↔ ∀ i, n i * h ≤ coord x i ∧ coord x i < n i * h + h := by
  rw [coneCell, Finset.mem_image]
  simp only [LinearEquiv.symm_apply_eq, exists_eq_right, Fintype.mem_piFinset, Finset.mem_Ico]
  rfl

theorem coneCell_index {h : ℕ} (hh : 0 < h) {n : ConeIndex} {x : O} :
    x ∈ coneCell h n ↔ coneIndex h x = n := by
  rw [coneCell_mem, funext_iff]
  simp only [coneIndex, Int.ediv_eq_iff_of_pos (by exact_mod_cast hh : 0 < (h : ℤ))]

theorem coneCell_card (h : ℕ) (n : ConeIndex) : (coneCell h n).card = h ^ 6 := by
  rw [coneCell, Finset.card_image_of_injective _ (LinearEquiv.injective _),
    Fintype.card_piFinset]
  have hc : Fintype.card (Idx K) = 6 := (deg_eq K).trans cone_degree
  simp [Int.card_Ico, hc]

theorem coneCell_ht {h : ℕ} {n : ConeIndex} {x y : O}
    (hx : x ∈ coneCell h n) (hy : y ∈ coneCell h n) : ht (x - y) ≤ h := by
  refine (ht_le_iff (by positivity)).mpr fun i => ?_
  have h₁ := coneCell_mem.mp hx i
  have h₂ := coneCell_mem.mp hy i
  rw [coord_sub]
  exact_mod_cast (show |coord x i - coord y i| ≤ (h : ℤ) by rw [abs_le]; omega)

/-- A closed shell with exactly the two radial boundaries enlarged to their closures. -/
def coneShell (r : ℝ) : Set (mixedSpace K) :=
  (closure (normLeOne K) \ r • interior (normLeOne K)) ∩ {x | r ^ 6 ≤ mixedEmbedding.norm x}

theorem coneShell_compact {r : ℝ} (hr : 0 < r) : IsCompact (coneShell r) :=
  ((isBounded_normLeOne K).isCompact_closure.diff (isOpen_interior.smul₀ hr.ne')).inter_right
    (isClosed_le continuous_const (mixedEmbedding.continuous_norm K))

private theorem cone_scaled_le {r : ℝ} (hr : 0 < r) {x : mixedSpace K}
    (hx : x ∈ r • interior (normLeOne K)) :
    x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ r ^ 6 := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hc, hle⟩ := mem_normLeOne.mp (interior_subset hy)
  refine ⟨smul_mem_of_mem hc hr.ne', ?_⟩
  rw [mixedEmbedding.norm_smul, abs_of_pos hr, cone_degree]
  exact mul_le_of_le_one_right (by positivity) hle

theorem coneShell_mem {r T : ℝ} (hr : 0 < r) (hT : 0 < T) {y : O}
    (hc : mixedEmbedding K (y : K) ∈ fundamentalCone K)
    (hn : (r * T) ^ 6 < nrm y) (hn' : (nrm y : ℝ) ≤ T ^ 6) :
    T⁻¹ • mixedEmbedding K (y : K) ∈ coneShell r := by
  have he : mixedEmbedding.norm (mixedEmbedding K (y : K)) = (nrm y : ℝ) := by
    rw [nrm, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int,
      mixedEmbedding.norm_eq_norm]
  have hb : r ^ 6 < mixedEmbedding.norm (T⁻¹ • mixedEmbedding K (y : K)) ∧
      mixedEmbedding.norm (T⁻¹ • mixedEmbedding K (y : K)) ≤ 1 := by
    rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hT), cone_degree, he,
      inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul]
    rw [mul_pow] at hn
    exact ⟨hn, hn'⟩
  exact ⟨⟨subset_closure (mem_normLeOne.mpr ⟨smul_mem_of_mem hc (by positivity), hb.2⟩),
    fun hx => hb.1.not_ge (cone_scaled_le hr hx).2⟩, hb.1.le⟩

private theorem cone_smul_real {r : ℝ} (hr : 0 ≤ r) (s : Set (mixedSpace K)) :
    volume.real (r • s) = r ^ 6 * volume.real s := by
  rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr, mixedEmbedding.finrank,
    cone_degree, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

theorem coneShell_volume {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    volume.real (coneShell r) ≤ (1 - r ^ 6) * volume.real (normLeOne K) := by
  have hc := (isBounded_normLeOne K).isCompact_closure
  have hi : volume (interior (normLeOne K)) = volume (normLeOne K) :=
    le_antisymm (measure_mono interior_subset) ((measure_mono subset_closure).trans_eq
      (volume_interior_eq_volume_closure K).symm)
  have hs : r • interior (normLeOne K) ⊆ closure (normLeOne K) := by
    intro x hx
    obtain ⟨ha, hb⟩ := cone_scaled_le hr hx
    exact subset_closure (mem_normLeOne.mpr ⟨ha, hb.trans (pow_le_one₀ hr.le hr'.le)⟩)
  refine (measureReal_mono Set.inter_subset_left
    (measure_ne_top_of_subset Set.sdiff_subset hc.measure_lt_top.ne)).trans ?_
  rw [measureReal_sdiff hs (isOpen_interior.smul₀ hr.ne').measurableSet hc.measure_lt_top.ne,
    cone_smul_real hr.le, measureReal_def, measureReal_def, ← volume_interior_eq_volume_closure,
    hi, measureReal_def]
  exact le_of_eq (by ring)

private abbrev coneTile := ZSpan.fundamentalDomain (latticeBasis K)

private lemma cone_tile_measure :
    volume.real coneTile = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K *
      Real.sqrt |(discr K : ℝ)| := by
  rw [← mixedEmbedding.covolume_integerLattice,
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_integerLattice K)]

private lemma cone_tile_pos : 0 < volume.real coneTile := by
  rw [cone_tile_measure]
  exact mul_pos (by positivity) (Real.sqrt_pos_of_pos
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))

private lemma cone_ball_measure :
    volume.real (normLeOne K) ≤
      (NumberField.Units.torsionOrder K : ℝ) * dedekindZeta_residue K * volume.real coneTile := by
  open NumberField.Units in
    have hw : (0 : ℝ) < torsionOrder K := by exact_mod_cast torsionOrder_pos K
    have hd : 0 < Real.sqrt |(discr K : ℝ)| :=
      Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    have hcl : (1 : ℝ) ≤ classNumber K := by exact_mod_cast classNumber_pos K
    have he : (volume.real (normLeOne K)) * classNumber K =
        (torsionOrder K : ℝ) * dedekindZeta_residue K * volume.real coneTile := by
      rw [cone_tile_measure, measureReal_def, volume_normLeOne, ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ENNReal.coe_toReal, NNReal.coe_real_pi, ENNReal.toReal_ofReal (regulator_pos K).le,
        dedekindZeta_residue_def, mul_pow, inv_pow]
      field_simp
    exact he ▸ le_mul_of_one_le_right measureReal_nonneg hcl

private def coneEmbedding (x : O) : mixedEmbedding.integerLattice K :=
  ⟨mixedEmbedding K (x : K), ⟨x, rfl⟩⟩

private theorem coneEmbedding_injective : Function.Injective coneEmbedding := by
  intro x y h
  exact RingOfIntegers.ext ((mixedEmbedding K).injective (congrArg Subtype.val h))

private theorem cone_tile_card (P : Finset O) :
    volume.real (⋃ x ∈ P, mixedEmbedding K (x : K) +ᵥ coneTile) = P.card * volume.real coneTile := by
  have h := fundamentalDomain_integerLattice K
  have hf : volume coneTile ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (latticeBasis K)).measure_lt_top.ne
  rw [measureReal_biUnion_finset₀ (s := P)
    (f := fun x => mixedEmbedding K (x : K) +ᵥ coneTile) (μ := volume) (fun _ _ _ _ hne =>
    h.aedisjoint (coneEmbedding_injective.ne hne))
    (fun x _ => h.nullMeasurableSet.vadd (mixedEmbedding K (x : K)))
    (fun x _ => by rw [measure_vadd]; exact hf)]
  simp only [measureReal_def, measure_vadd, Finset.sum_const, nsmul_eq_mul]

private theorem cone_shell_buffer {r ε : ℝ} (hr : 0 < r) (hr' : r < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ volume.real (Metric.cthickening δ (coneShell r)) ≤
      (1 + ε) * (1 - r ^ 6) * (NumberField.Units.torsionOrder K : ℝ) *
        dedekindZeta_residue K * volume.real coneTile := by
  have hc := coneShell_compact hr
  have hm := (tendsto_measure_cthickening_of_isCompact (μ := volume) hc)
  have ht : Tendsto (fun t => volume.real (Metric.cthickening t (coneShell r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (volume.real (coneShell r))) :=
    ((ENNReal.tendsto_toReal hc.measure_lt_top.ne).comp hm).mono_left nhdsWithin_le_nhds
  have hs : 0 < 1 - r ^ 6 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  have hw : (0 : ℝ) < NumberField.Units.torsionOrder K :=
    by exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hd := dedekindZeta_residue_pos K
  have hf := cone_tile_pos
  have hlt : volume.real (coneShell r) <
      (1 + ε) * (1 - r ^ 6) * (NumberField.Units.torsionOrder K : ℝ) *
        dedekindZeta_residue K * volume.real coneTile := by
    refine ((coneShell_volume hr hr').trans
      (mul_le_mul_of_nonneg_left cone_ball_measure hs.le)).trans_lt ?_
    simp only [mul_assoc]
    exact lt_mul_of_one_lt_left (mul_pos hs (mul_pos hw (mul_pos hd hf))) (by linarith)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hv⟩ := (hh.and (ht.eventually (gt_mem_nhds hlt))).exists
  exact ⟨δ, hδ, hv.le⟩

/-- A uniform lattice point estimate allowing small changes to each center. -/
theorem coneShell_card_bound {r ε : ℝ} (hr : 0 < r) (hr' : r < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ P : Finset O,
      (∀ x ∈ P, ∃ y : O, mixedEmbedding K (y : K) ∈ fundamentalCone K ∧
        (r * T) ^ 6 < nrm y ∧ (nrm y : ℝ) ≤ T ^ 6 ∧
        ‖emb (x - y)‖ ≤ δ * T) →
      (P.card : ℝ) ≤ (1 + ε) * (NumberField.Units.torsionOrder K : ℝ) *
        dedekindZeta_residue K * (T ^ 6 - (r * T) ^ 6) := by
  obtain ⟨δ, hδ, hv⟩ := cone_shell_buffer hr hr' hε
  obtain ⟨B, _, hB⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis K)).exists_pos_norm_le
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (B / (δ / 2))]
    with T hT hTB P hP
  have hle : B ≤ δ / 2 * T := (div_le_iff₀' (by positivity)).mp hTB
  let s := Metric.cthickening δ (coneShell r)
  have hsub : (⋃ x ∈ P, mixedEmbedding K (x : K) +ᵥ coneTile) ⊆ T • s := by
    intro u hu
    obtain ⟨x, hx, a, ha, rfl⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨y, hy, hy₁, hy₂, hxy⟩ := hP x hx
    refine ⟨T⁻¹ • (mixedEmbedding K (x : K) + a), ?_, smul_inv_smul₀ hT.ne' _⟩
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ (coneShell_mem hr hT hy hy₁ hy₂) ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_pos.mpr hT).le,
      inv_mul_le_iff₀ hT, add_sub_right_comm, ← map_sub, show (x : K) - (y : K) = ((x - y : O) : K) from
      (map_sub (algebraMap O K) x y).symm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mixedEmbedding_eq]
    linarith [hB a ha]
  have hfin : volume (T • s) ≠ ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume hT.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (coneShell_compact hr).isBounded.cthickening.measure_lt_top.ne
  apply le_of_mul_le_mul_right _ cone_tile_pos
  rw [← cone_tile_card]
  refine (measureReal_mono hsub hfin).trans ?_
  rw [cone_smul_real hT.le]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ T ^ 6)).trans_eq (by ring)

/-- For each fixed translate every point of the set is close to one translated shell
point. The closeness may be chosen uniformly over any fixed finite family. -/
def ConeClose (r T δ : ℝ) (v : Oˣ) (x : O) : Prop :=
  ∃ y : O, mixedEmbedding K (y : K) ∈ fundamentalCone K ∧ (r * T) ^ 6 < nrm y ∧
    (nrm y : ℝ) ≤ T ^ 6 ∧ ht (x - y * (v : O)) ≤ δ * T

theorem coneClose_card_bound {r ε : ℝ} (hr : 0 < r) (hr' : r < 1) (hε : 0 < ε)
    {ι : Type*} [Finite ι] (v : ι → Oˣ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in atTop, ∀ i (P : Finset O),
      (∀ x ∈ P, ConeClose r T δ (v i) x) →
      (P.card : ℝ) ≤ (1 + ε) * (NumberField.Units.torsionOrder K : ℝ) *
        dedekindZeta_residue K * (T ^ 6 - (r * T) ^ 6) := by
  obtain ⟨a, ha, hbound⟩ := coneShell_card_bound hr hr' hε
  let f := fun i => ‖emb (↑(v i)⁻¹ : O)‖ * geoConst K
  obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 B)
  refine ⟨a / C, by positivity, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with T hT hpos i P hP
  let u := (↑(v i)⁻¹ : O)
  have hinj : Function.Injective (fun x : O => x * u) :=
    fun _ _ h => mul_right_cancel₀ (Units.ne_zero (v i)⁻¹) h
  rw [← Finset.card_image_of_injective P hinj]
  apply hT
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y, hy, hy₁, hy₂, hxy⟩ := hP x hx
  refine ⟨y, hy, hy₁, hy₂, ?_⟩
  rw [show x * u - y = (x - y * (v i : O)) * u by
    rw [sub_mul, mul_assoc, show (v i : O) * u = 1 from Units.mul_inv _, mul_one], emb_mul]
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm]
  calc
    _ ≤ f i * ht (x - y * (v i : O)) := by
      rw [show f i = ‖emb u‖ * geoConst K from rfl, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_emb_le _) (norm_nonneg _)
    _ ≤ C * (a / C * T) := mul_le_mul
      ((hB (Set.mem_range_self i)).trans (le_max_right 1 B)) hxy (ht_nonneg _) hC.le
    _ = a * T := by field_simp

def coneCover (h : ℕ) (S : Finset O) : Finset O :=
  (S.image (coneIndex h)).biUnion (coneCell h)

theorem mem_coneCover {h : ℕ} (hh : 0 < h) {S : Finset O} {x : O} (hx : x ∈ S) :
    x ∈ coneCover h S :=
  Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem (coneIndex h) hx,
    (coneCell_index hh).mpr rfl⟩

theorem coneCell_disjoint {h : ℕ} (hh : 0 < h) (s : Finset ConeIndex) :
    (s : Set ConeIndex).PairwiseDisjoint (coneCell h) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun x hxi hxj => hij ?_
  exact ((coneCell_index hh).mp hxi).symm.trans ((coneCell_index hh).mp hxj)

theorem coneCover_card {h : ℕ} (hh : 0 < h) (S : Finset O) :
    (coneCover h S).card = (S.image (coneIndex h)).card * h ^ 6 := by
  rw [coneCover, Finset.card_biUnion (coneCell_disjoint hh _)]
  simp [coneCell_card]

theorem coneCover_close {h : ℕ} {S : Finset O} {r T δ : ℝ} {v : Oˣ}
    (hδ : (h : ℝ) ≤ δ * T)
    (hS : ∀ x ∈ S, ConeClose r T δ v x) :
    ∀ x ∈ coneCover h S, ConeClose r T (2 * δ) v x := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  have hh : 0 < h := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [he] at hxn
    have := Finset.card_pos.mpr ⟨x, hxn⟩
    simp [coneCell_card] at this
  obtain ⟨y, hy, hy₁, hy₂, hzy⟩ := hS z hz
  refine ⟨y, hy, hy₁, hy₂, ?_⟩
  rw [← sub_add_sub_cancel x z (y * (v : O))]
  refine (ht_add_le _ _).trans ?_
  linarith [coneCell_ht hxn ((coneCell_index hh).mpr (rfl : coneIndex h z = _))]

private theorem cone_emb_bounds {r : ℝ} (hr : 0 < r)
    {ι : Type*} [Finite ι] (v : ι → Oˣ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i (T : ℝ), 0 < T → ∀ y : O,
      mixedEmbedding K (y : K) ∈ fundamentalCone K → (r * T) ^ 6 < nrm y →
      (nrm y : ℝ) ≤ T ^ 6 → ∀ w, T / B ≤ ‖emb (y * (v i : O)) w‖ ∧
        ‖emb (y * (v i : O)) w‖ ≤ B * T := by
  let f := fun q : ι × InfinitePlace K => fun x : mixedSpace K =>
    normAtPlace q.2 (v q.1 • x)
  have hf (q) : ∃ D : ℝ, ∀ x ∈ coneShell r, f q x ≤ D ∧ (f q x)⁻¹ ≤ D := by
    have hn : ∀ x ∈ coneShell r, f q x ≠ 0 := by
      intro x hx
      apply mixedEmbedding.norm_ne_zero_iff.mp _ q.2
      rw [norm_unit_smul]
      exact (lt_of_lt_of_le (by positivity : 0 < r ^ 6) hx.2).ne'
    have hc : ContinuousOn (f q) (coneShell r) :=
      ((continuous_normAtPlace q.2).comp (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨B, hB⟩ := (coneShell_compact hr).exists_bound_of_continuousOn hc
    obtain ⟨D, hD⟩ := (coneShell_compact hr).exists_bound_of_continuousOn (hc.inv₀ hn)
    refine ⟨max B D, fun x hx => ?_⟩
    exact ⟨((le_abs_self _).trans (hB x hx)).trans (le_max_left _ _),
      ((le_abs_self _).trans (hD x hx)).trans (le_max_right _ _)⟩
  choose D hD using hf
  obtain ⟨B, hB⟩ := (Set.finite_range D).bddAbove
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left 1 B)
  refine ⟨C, le_max_left _ _, fun i T hT y hy hy₁ hy₂ w => ?_⟩
  have hx := coneShell_mem hr hT hy hy₁ hy₂
  obtain ⟨hu, hl⟩ := hD (i, w) _ hx
  have hd : D (i, w) ≤ C := (hB (Set.mem_range_self _)).trans (le_max_right _ _)
  have ha := hu.trans hd
  have hb := hl.trans hd
  have he : f (i,w) (T⁻¹ • mixedEmbedding K (y : K)) = T⁻¹ * ‖emb (y * (v i : O)) w‖ := by
    have hm : v i • mixedEmbedding K (y : K) =
        mixedEmbedding K ((y * (v i : O) : O) : K) :=
      unit_smul_eq_iff_mul_eq.mpr (mul_comm _ _)
    change normAtPlace w (v i • (T⁻¹ • mixedEmbedding K (y : K))) = _
    rw [unitSMul_smul, mul_smul_comm, ← unitSMul_smul, hm, normAtPlace_smul,
      abs_of_pos (inv_pos.mpr hT), normAtPlace_apply]
    simp only [emb, InfinitePlace.norm_embedding_eq]
  rw [he] at ha hb
  have hy0 : y ≠ 0 := by
    intro hz
    rw [nrm_eq_zero.mpr hz, Nat.cast_zero] at hy₁
    exact (by positivity : 0 < (r * T) ^ 6).not_ge hy₁.le
  have hp : 0 < ‖emb (y * (v i : O)) w‖ := by
    rw [emb, norm_pos_iff, map_ne_zero_iff _ (RingHom.injective _)]
    exact_mod_cast mul_ne_zero hy0 (v i).ne_zero
  rw [inv_mul_eq_div, inv_div, div_le_iff₀ hp, mul_comm] at hb
  rw [inv_mul_eq_div, div_le_iff₀ hT] at ha
  exact ⟨(div_le_iff₀ hC).mpr hb, ha⟩

def ConeBalanced (c C T : ℝ) (x : O) : Prop :=
  ht x ≤ C * T ∧ ∀ w, c * T ≤ ‖emb x w‖ ∧ ‖emb x w‖ ≤ C * T

theorem coneClose_balanced {r : ℝ} (hr : 0 < r)
    {ι : Type*} [Finite ι] (v : ι → Oˣ) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ i T, 0 < T →
      ∀ x : O, ConeClose r T δ (v i) x → ConeBalanced c C T x := by
  obtain ⟨B, hB, hb⟩ := cone_emb_bounds hr v
  have hG := one_le_geoConst K
  have hB' := zero_lt_one.trans_le hB
  have hG' := zero_lt_one.trans_le hG
  let c : ℝ := 1 / (2 * B)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr (by linarith)
  refine ⟨c / geoConst K, c, geoConst K * (B + 1), by positivity, hc, by positivity,
    fun i T hT x hx => ?_⟩
  obtain ⟨y, hy, hy₁, hy₂, hxy⟩ := hx
  have hw (w) : c * T ≤ ‖emb x w‖ ∧ ‖emb x w‖ ≤ (B + 1) * T := by
    have hd := (norm_emb_apply_le _ w).trans
      (mul_le_mul_of_nonneg_left hxy hG'.le)
    rw [emb_sub, Pi.sub_apply, ← mul_assoc, mul_div_cancel₀ _ hG'.ne'] at hd
    obtain ⟨hl, hu⟩ := hb i T hT y hy hy₁ hy₂ w
    have he : T / B = 2 * (c * T) := by unfold c; ring
    obtain ⟨h₁, h₂⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hd)
    constructor <;> linarith [mul_le_mul_of_nonneg_right hc' hT.le]
  have ht : ‖emb x‖ ≤ (B + 1) * T :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w => (hw w).2
  refine ⟨(ht_le_norm_emb _).trans ?_, fun w => ⟨(hw w).1, (hw w).2.trans ?_⟩⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hG'.le
  · rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hG

/-- A common cell for an arbitrary nonnegative sum of weights. -/
private theorem cone_dense_cell {S : Finset O} {h : ℕ} (hh : 0 < h)
    {m k A : ℝ} (hm : 0 < m) (ha : 0 < A)
    (f : O → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hS : m * A ≤ ∑ x ∈ S, f x) (hP : ((coneCover h S).card : ℝ) ≤ k * A) :
    ∃ n : ConeIndex, n ∈ S.image (coneIndex h) ∧
      m * h ^ 6 ≤ k * ∑ x ∈ coneCell h n, f x := by
  let s := S.image (coneIndex h)
  have hs : S.Nonempty := by
    by_contra! h0
    rw [h0, Finset.sum_empty] at hS
    exact (mul_pos hm ha).not_ge hS
  let g := fun n => ∑ x ∈ coneCell h n, f x
  obtain ⟨n, hn, hmax⟩ := s.exists_max_image g (hs.image _)
  have hg : 0 ≤ g n := Finset.sum_nonneg fun x _ => hf x
  have hmass : m * A ≤ s.card * g n := by
    refine (hS.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show S ⊆ coneCover h S from fun _ hx => mem_coneCover hh hx)
      (fun x _ _ => hf x))).trans ?_
    rw [coneCover, Finset.sum_biUnion (coneCell_disjoint hh _)]
    exact (Finset.sum_le_sum hmax).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [coneCover_card hh, Nat.cast_mul, Nat.cast_pow] at hP
  refine ⟨n, hn, le_of_mul_le_mul_right ?_ ha⟩
  calc
    _ = m * A * h ^ 6 := by ring
    _ ≤ s.card * g n * h ^ 6 := mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = s.card * (h : ℝ) ^ 6 * g n := by ring
    _ ≤ k * A * g n := mul_le_mul_of_nonneg_right hP hg
    _ = k * (∑ x ∈ coneCell h n, f x) * A := by unfold g; ring

def BalancedCell (c C T δ : ℝ) (h : ℕ) (n : ConeIndex) : Prop :=
  ∀ x ∈ coneCell h n, ∀ y : O, ht (y - x) ≤ δ * T → ConeBalanced c C T y

def coneVolume (r T : ℝ) : ℝ :=
  (NumberField.Units.torsionOrder K : ℝ) * (T ^ 6 - (r * T) ^ 6)

lemma coneVolume_pos {r T : ℝ} (hr : 0 < r) (hr' : r < 1) (hT : 0 < T) :
    0 < coneVolume r T :=
  mul_pos (by exact_mod_cast NumberField.Units.torsionOrder_pos K)
    (sub_pos.mpr (pow_lt_pow_left₀ (mul_lt_of_lt_one_left hT hr') (by positivity) (by decide)))

/-- The constants are uniform over all sums of weights, all shifts of height
at most δT and all sufficiently large T. -/
theorem cone_choose_cell {r ε : ℝ} (hr : 0 < r) (hr' : r < 1) (hε : 0 < ε)
    {ι : Type*} [Finite ι] (v : ι → Oˣ) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ (i : ι) (S : Finset O) (h : ℕ), 0 < h → (h : ℝ) ≤ δ * T →
      (∀ x ∈ S, ConeClose r T δ (v i) x) → ∀ m : ℝ, 0 < m → ∀ f : O → ℝ,
      (∀ x, 0 ≤ f x) → m * coneVolume r T ≤ ∑ x ∈ S, f x →
      ∃ n : ConeIndex, n ∈ S.image (coneIndex h) ∧ BalancedCell c C T δ h n ∧
        m * h ^ 6 ≤ (1 + ε) * dedekindZeta_residue K * ∑ x ∈ coneCell h n, f x := by
  obtain ⟨a, ha, hbound⟩ := coneClose_card_bound hr hr' hε v
  obtain ⟨b, c, C, hb, hc, hC, hbal⟩ := coneClose_balanced hr v
  let δ := min (a / 2) (b / 3)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have ha' : 2 * δ ≤ a := by linarith [show δ ≤ a / 2 from min_le_left _ _]
  have hb' : 3 * δ ≤ b := by linarith [show δ ≤ b / 3 from min_le_right _ _]
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with T hv hT i S h hh hh' hS m hm f hf hmass
  have hclose := coneCover_close hh' hS
  have hp : ((coneCover h S).card : ℝ) ≤
      (1 + ε) * dedekindZeta_residue K * coneVolume r T := by
    refine (hv i _ ?_).trans_eq (by unfold coneVolume; ring)
    intro x hx
    obtain ⟨y, hy, hy₁, hy₂, hd⟩ := hclose x hx
    exact ⟨y, hy, hy₁, hy₂, hd.trans (mul_le_mul_of_nonneg_right ha' hT.le)⟩
  obtain ⟨n, hn, hhi⟩ := cone_dense_cell hh hm (coneVolume_pos hr hr' hT) f hf hmass hp
  refine ⟨n, hn, ?_, hhi⟩
  intro x hx y hy
  have hxc : x ∈ coneCover h S := Finset.mem_biUnion.mpr ⟨n, hn, hx⟩
  obtain ⟨z, hz, hz₁, hz₂, hd⟩ := hclose x hxc
  refine hbal i T hT y ⟨z, hz, hz₁, hz₂, ?_⟩
  rw [← sub_add_sub_cancel y x (z * (v i : O))]
  refine (ht_add_le _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_right hb' hT.le]

section ConePrime

local instance : IsPrincipalIdealRing O := seven_pid
local instance : Fintype ConeTorsion := Fintype.ofFinite _

private def coneLabel (I : Ideal O) (h : I ≠ 0) : ConeIdeal :=
  ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩, IsPrincipalIdealRing.principal I⟩

private def coneGen (ζ : ConeTorsion) (I : Ideal O) : O :=
  if h : I ≠ 0 then conePoint (coneLabel I h) ζ else 0

private lemma coneGen_span (ζ : ConeTorsion) {I : Ideal O} (h : I ≠ 0) :
    Ideal.span {coneGen ζ I} = I := by
  rw [coneGen, dite_eq_left h, conePoint_span]
  rfl

private lemma coneGen_inj {Y X : ℕ} :
    Set.InjOn (fun p : ConeTorsion × Ideal O => coneGen p.1 p.2)
      (↑((Finset.univ : Finset ConeTorsion) ×ˢ rayPrimes K Y X) : Set (ConeTorsion × Ideal O)) := by
  rintro ⟨ζ, I⟩ hi ⟨η, J⟩ hj h
  have hi₀ : I ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2.1.ne_zero
  have hj₀ : J ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hj).2).2.1.ne_zero
  change coneGen ζ I = coneGen η J at h
  have hij : I = J := by rw [← coneGen_span ζ hi₀, h, coneGen_span η hj₀]
  subst J
  rw [coneGen, dite_eq_left hi₀, coneGen, dite_eq_left hi₀] at h
  have he : (coneLabel I hi₀, ζ) = (coneLabel I hi₀, η) := conePoint_injective h
  exact Prod.ext (congrArg Prod.snd he) rfl

/-- All torsion labels are retained for each prime ideal in the shell. -/
def conePrimeSet (Y X : ℕ) : Finset O :=
  (Finset.univ ×ˢ rayPrimes K Y X).image (fun p => coneGen p.1 p.2)

theorem conePrimeSet_mem {Y X : ℕ} {x : O} (hx : x ∈ conePrimeSet Y X) :
    Prime x ∧ mixedEmbedding K (x : K) ∈ fundamentalCone K ∧ Y < nrm x ∧ nrm x ≤ X := by
  obtain ⟨⟨ζ, I⟩, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hm, hp, hl⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hi).2
  obtain ⟨hi₀, hu⟩ := mem_idealBall.mp hm
  have hs := coneGen_span ζ (I := I) hi₀
  have hn : nrm (coneGen ζ I) = Ideal.absNorm I := by
    rw [nrm, ← Ideal.absNorm_span_singleton, hs]
  refine ⟨Ideal.prime_span_singleton_iff.mp (hs.symm ▸ hp), ?_,
    hn.symm ▸ hl, hn.symm ▸ hu⟩
  change mixedEmbedding K (coneGen ζ I : K) ∈ fundamentalCone K
  rw [coneGen, dite_eq_left hi₀]
  exact conePoint_mem _ _

variable {Y X : ℕ} {F ε : ℝ} {d : O} {E : Subgroup Oˣ} [Fintype (Oˣ ⧸ E)]

/-- Input event bound with the local normalization incorporated in F. -/
def ConeMeanLower (d : O) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] (D : Set (QMod d))
    (F ε : ℝ) (Y X : ℕ) : Prop :=
  ∀ y : Ideal O → O, (∀ I ∈ rayPrimes K Y X, Ideal.span {y I} = I) →
    (1 - 2 * ε) * ((X : ℝ) - Y) ≤
      F * ∑ I ∈ rayPrimes K Y X, coneEventMean d E D (y I)

theorem coneMeanLower_sum {D : Set (QMod d)} (h : ConeMeanLower d E D F ε Y X) :
    (1 - 2 * ε) * ((NumberField.Units.torsionOrder K : ℝ) * ((X : ℝ) - Y)) ≤
      F * ∑ y ∈ conePrimeSet Y X, coneEventMean d E D y := by
  rw [conePrimeSet, Finset.sum_image coneGen_inj, Finset.sum_product, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun ζ _ => h (coneGen ζ)
    (fun I hi => coneGen_span ζ (Finset.mem_filter.mp hi).2.1.ne_zero)))
  have hw : Fintype.card ConeTorsion = NumberField.Units.torsionOrder K :=
    Nat.card_eq_fintype_card.symm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hw, mul_left_comm]

def coneHit (d : O) (D : Set (QMod d)) (v : Oˣ) (y : O) : ℝ :=
  if qModMk d (y * (v : O)) ∈ D then 1 else 0

theorem cone_common_translate {J : Type*} [Fintype J] {D : J → Set (QMod d)}
    (h : ∀ j, ConeMeanLower d E (D j) F ε Y X) :
    ∃ v : Oˣ ⧸ E, (Fintype.card J : ℝ) * (1 - 2 * ε) *
      ((NumberField.Units.torsionOrder K : ℝ) * ((X : ℝ) - Y)) ≤
      F * ∑ j, ∑ y ∈ conePrimeSet Y X, coneHit d (D j) v.out y := by
  have hg : (Fintype.card J : ℝ) * (1 - 2 * ε) *
      ((NumberField.Units.torsionOrder K : ℝ) * ((X : ℝ) - Y)) ≤
      𝔼 v : Oˣ ⧸ E, F * ∑ j, ∑ y ∈ conePrimeSet Y X, coneHit d (D j) v.out y := by
    rw [← Finset.mul_expect, Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm]
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum (fun j _ => coneMeanLower_sum (h j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hg
  exact ⟨v, hv⟩

end ConePrime

def coneWeight (d : O) (D : Set (QMod d)) (b x : O) : ℝ :=
  if Prime (x + b) ∧ qModMk d (x + b) ∈ D then 1 else 0

theorem coneWeight_nonneg (d : O) (D : Set (QMod d)) (b x : O) :
    0 ≤ coneWeight d D b x := by unfold coneWeight; split <;> norm_num

def coneCenters {J : Type*} [Fintype J] (Y X : ℕ) (v : Oˣ) (b : J → O) : Finset O :=
  Finset.univ.biUnion fun j => (conePrimeSet Y X).image fun y => y * (v : O) - b j

theorem coneCenters_close {Y X : ℕ} {J : Type*} [Fintype J] {r T δ : ℝ}
    (hY : (Y : ℝ) = (r * T) ^ 6) (hX : (X : ℝ) = T ^ 6) (v : Oˣ) {b : J → O}
    (hb : ∀ j, ht (b j) ≤ δ * T) :
    ∀ x ∈ coneCenters Y X v b, ConeClose r T δ v x := by
  intro x hx
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨_, hc, hl, hu⟩ := conePrimeSet_mem hy
  refine ⟨y, hc, by rw [← hY]; exact_mod_cast hl, by rw [← hX]; exact_mod_cast hu, ?_⟩
  rw [sub_right_comm, sub_self, zero_sub, ht_neg]
  exact hb j

theorem coneCenters_count {J : Type*} [Fintype J] (Y X : ℕ) (v : Oˣ) {d : O}
    (b : J → O) (D : J → Set (QMod d)) :
    (∑ j, ∑ y ∈ conePrimeSet Y X, coneHit d (D j) v y) ≤
      ∑ x ∈ coneCenters Y X v b, ∑ j, coneWeight d (D j) (b j) x := by
  rw [Finset.sum_comm (s := coneCenters Y X v b)]
  refine Finset.sum_le_sum fun j _ => ?_
  let g := fun y : O => y * (v : O) - b j
  have hsub : (conePrimeSet Y X).image g ⊆ coneCenters Y X v b :=
    fun _ hy => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => coneWeight_nonneg d (D j) (b j) _))
  have hinj : Function.Injective g :=
    fun _ _ h => mul_right_cancel₀ v.ne_zero (sub_left_inj.mp h)
  rw [Finset.sum_image hinj.injOn]
  refine le_of_eq (Finset.sum_congr rfl (fun y hy => ?_))
  have hprime : Prime (y * (v : O)) :=
    prime_mul_iff.mpr (Or.inl ⟨(conePrimeSet_mem hy).1, v.isUnit⟩)
  simp only [coneWeight, coneHit, g, sub_add_cancel, hprime, true_and]

/-- The entire finite-position sum is taken over the same cell. -/
theorem cone_prime_cell {r ε : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hε : 0 < ε) (hε' : 2 * ε < 1) (E : Subgroup Oˣ) [Fintype (Oˣ ⧸ E)] :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {Y X h : ℕ}, (Y : ℝ) = (r * T) ^ 6 → (X : ℝ) = T ^ 6 →
      0 < h → (h : ℝ) ≤ δ * T →
      ∀ {J : Type} [Fintype J] [Nonempty J] (b : J → O), (∀ j, ht (b j) ≤ δ * T) →
      ∀ {d : O} (D : J → Set (QMod d)) {F : ℝ}, 0 ≤ F →
      (∀ j, ConeMeanLower d E (D j) F ε Y X) →
      ∃ n : ConeIndex, BalancedCell c C T δ h n ∧
        (Fintype.card J : ℝ) * (1 - 2 * ε) * h ^ 6 ≤
          (1 + ε) * dedekindZeta_residue K * F *
            ∑ j, ∑ x ∈ coneCell h n, coneWeight d (D j) (b j) x := by
  obtain ⟨δ, c, C, hδ, hc, hC, hc'⟩ :=
    cone_choose_cell hr hr' hε (fun v : Oˣ ⧸ E => v.out)
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [hc'] with T hcell Y X h hY hX hh hh' J _ _ b hb d D F hF hmean
  obtain ⟨v, hv⟩ := cone_common_translate hmean
  rw [hX, hY] at hv
  have hm : 0 < (Fintype.card J : ℝ) * (1 - 2 * ε) :=
    mul_pos (by positivity) (sub_pos.mpr hε')
  let f := fun x => F * ∑ j, coneWeight d (D j) (b j) x
  have hf (x) : 0 ≤ f x :=
    mul_nonneg hF (Finset.sum_nonneg (fun _ _ => coneWeight_nonneg _ _ _ _))
  have hsum : (Fintype.card J : ℝ) * (1 - 2 * ε) * coneVolume r T ≤
      ∑ x ∈ coneCenters Y X v.out b, f x := by
    unfold f
    rw [← Finset.mul_sum]
    exact hv.trans (mul_le_mul_of_nonneg_left (coneCenters_count Y X v.out b D) hF)
  obtain ⟨n, _, hbal, hd⟩ := hcell v _ h hh hh'
    (coneCenters_close hY hX v.out hb) _ hm f hf hsum
  refine ⟨n, hbal, ?_⟩
  unfold f at hd
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc] at hd
  exact hd

section Lattice

variable {R : Type*} [CommRing R]

/-- The quotient coordinates consist of the fixed-level class and one
cross-product difference per conjugate pair. -/
def coneLatticeMap (W : Ideal O) (z : O) (φ : O →+* R) : O →+ (O ⧸ W) × R where
  toFun x := (Ideal.Quotient.mk W x, φ x * φ (starO z) - φ (starO x) * φ z)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Prod.mk_add_mk]
    exact Prod.ext rfl (by ring)

def coneLattice (W : Ideal O) (z : O) (φ : O →+* R) : AddSubgroup O :=
  (coneLatticeMap W z φ).ker

lemma coneLattice_mem (W : Ideal O) (z : O) (φ : O →+* R) (x : O) :
    x ∈ coneLattice W z φ ↔ Ideal.Quotient.mk W x = 0 ∧
      φ x * φ (starO z) = φ (starO x) * φ z := by
  rw [coneLattice, AddMonoidHom.mem_ker]
  change (_, _ - _) = ((0 : O ⧸ W), (0 : R)) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]

variable {W : Ideal O} {z d : O} (φ : O →+* R)
    (A : QMod d ≃+* (O ⧸ W) × R × R)
    (hA : ∀ x : O, A (qModMk d x) =
      (Ideal.Quotient.mk W x, φ x, φ (starO x)))

include hA in
theorem coneLattice_index (hu : IsUnit (φ (starO z))) :
    (coneLattice W z φ).index = W.absNorm * Nat.card R := by
  have hsurj : Function.Surjective (coneLatticeMap W z φ) := by
    rintro ⟨w, t⟩
    obtain ⟨x, hx⟩ := (A.surjective.comp (qModMk_surjective d))
      (w, t * (↑hu.unit⁻¹ : R), 0)
    rw [Function.comp_apply, hA] at hx
    obtain ⟨h₀, h₁, h₂⟩ := (show Ideal.Quotient.mk W x = w ∧
      φ x = t * (↑hu.unit⁻¹ : R) ∧ φ (starO x) = 0 by simpa only [Prod.mk.injEq] using hx)
    refine ⟨x, Prod.ext h₀ ?_⟩
    change φ x * φ (starO z) - φ (starO x) * φ z = t
    rw [h₁, h₂, zero_mul, sub_zero, mul_assoc]
    change t * (↑hu.unit⁻¹ * ↑hu.unit) = t
    rw [Units.inv_mul, mul_one]
  rw [coneLattice, AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
    Nat.card_prod, Ideal.absNorm_apply, Submodule.cardQuot_apply]

include hA in
theorem coneLattice_level (z : O) : (spanI d).toAddSubgroup ≤ coneLattice W z φ := by
  intro x hx
  have hx' : qModMk d x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hh := hA x
  rw [hx', map_zero] at hh
  have he : (0 : O ⧸ W) = Ideal.Quotient.mk W x ∧ (0 : R) = φ x ∧
      (0 : R) = φ (starO x) := by
    rw [← Prod.mk.injEq, ← Prod.mk.injEq]
    exact hh
  rw [coneLattice_mem, ← he.1, ← he.2.1, ← he.2.2, zero_mul, zero_mul]
  exact ⟨rfl, rfl⟩

include hA in
theorem coneLattice_natLevel {n : ℕ} (hn : nrm d ∣ n) (z : O) :
    (spanI (n : O)).toAddSubgroup ≤ coneLattice W z φ := by
  refine le_trans ?_ (coneLattice_level φ A hA z)
  have hm : (n : O) ∈ spanI d := by
    obtain ⟨k, rfl⟩ := hn
    rw [Nat.cast_mul, ← absNorm_spanI]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hle := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  exact fun _ hx => hle hx

lemma starO_period : starO realPeriod = realPeriod := by
  apply embedO_injective
  exact (starO_at_place (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    realPeriod).trans embedO_period_real

lemma starO_position (i : Fin 6) :
    starO (positions realPeriod i) = positions realPeriod i := by
  simp [positions, starO_period]

lemma starO_unitPair (j k : ℤ) : starO (unitPair j k : O) = (unitPair j k : O) := by
  apply embedO_injective
  have h : embedO (starO (unitPair j k : O)) = starRingEnd ℂ (embedO (unitPair j k : O)) :=
    starO_at_place (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom _
  rw [h, unitPair_real]
  simp

theorem coneLattice_displacement (z : O) {a : Fin 6 → O}
    (ha : ∀ i, starO (a i) = a i) {u : O} (hu : starO u = u)
    (huW : Ideal.Quotient.mk W u = 1) (i j : Fin 6) :
    displacement z a i j u ∈ coneLattice W z φ := by
  rw [coneLattice_mem, displacement]
  simp only [map_mul, map_sub, map_one, hu, huW, ha, sub_self, mul_zero, true_and]
  ring

theorem coneLattice_position_displacement (z : O) {u : Oˣ} (hu : u ∈ coneE W)
    (i j : Fin 6) :
    displacement z (positions realPeriod) i j (u : O) ∈ coneLattice W z φ :=
  coneLattice_displacement φ z starO_position ((coneE_mem _ _).mp hu).1
    ((coneE_mem _ _).mp hu).2 i j

include hA in
theorem coneLattice_of_coneRays {b x : O} {w : (O ⧸ W)ˣ} {u v : Rˣ}
    (hw : (w : O ⧸ W) = Ideal.Quotient.mk W b)
    (hu : (u : R) = φ z) (hv : (v : R) = φ (starO z))
    (hb : φ b * φ (starO z) = φ (starO b) * φ z)
    (hx : qModMk d (x + b) ∈ coneRays A w u v) : x ∈ coneLattice W z φ := by
  obtain ⟨t, ht⟩ := (coneRays_mem_iff A w u v _).mp hx
  rw [hA, hw, hu, hv, map_add, map_add, map_add, map_add, Prod.mk.injEq,
    Prod.mk.injEq] at ht
  rw [coneLattice_mem]
  refine ⟨add_right_cancel (ht.1.trans (zero_add _).symm), ?_⟩
  obtain ⟨_, h₁, h₂⟩ := ht
  linear_combination φ (starO z) * h₁ - φ z * h₂ - hb

end Lattice

section LatticeWeight

def latticeWeight (Λ : AddSubgroup O) (b x : O) : ℝ :=
  if x ∈ Λ ∧ Prime (x + b) then 1 else 0

theorem latticeWeight_ne_zero {Λ : AddSubgroup O} {b x : O} :
    latticeWeight Λ b x ≠ 0 ↔ x ∈ Λ ∧ Prime (x + b) := by
  simp [latticeWeight]

theorem latticeWeight_sq (Λ : AddSubgroup O) (b x : O) :
    latticeWeight Λ b x ^ 2 = latticeWeight Λ b x := by
  unfold latticeWeight
  split <;> norm_num

theorem latticeWeight_nonneg (Λ : AddSubgroup O) (b x : O) :
    0 ≤ latticeWeight Λ b x := by unfold latticeWeight; split <;> norm_num

theorem latticeWeight_le_one (Λ : AddSubgroup O) (b x : O) :
    latticeWeight Λ b x ≤ 1 := by unfold latticeWeight; split <;> norm_num

variable {R : Type*} [CommRing R] {W : Ideal O} {z d : O} (φ : O →+* R)
    (A : QMod d ≃+* (O ⧸ W) × R × R)
    (hA : ∀ x : O, A (qModMk d x) =
      (Ideal.Quotient.mk W x, φ x, φ (starO x)))

include hA in
theorem coneWeight_le_latticeWeight {b : O} {w : (O ⧸ W)ˣ} {u v : Rˣ}
    (hw : (w : O ⧸ W) = Ideal.Quotient.mk W b)
    (hu : (u : R) = φ z) (hv : (v : R) = φ (starO z))
    (hb : φ b * φ (starO z) = φ (starO b) * φ z) (x : O) :
    coneWeight d (coneRays A w u v) b x ≤ latticeWeight (coneLattice W z φ) b x := by
  unfold coneWeight
  split
  · rename_i h
    have hx := coneLattice_of_coneRays φ A hA hw hu hv hb h.2
    simp only [latticeWeight, hx, h.1, and_self, ite_true, le_refl]
  · exact latticeWeight_nonneg _ _ _

include hA in
theorem coneGrid_card {n : ℕ} (hn : nrm d ∣ n) (hu : IsUnit (φ (starO z))) :
    Nat.card ((coneLattice W z φ).map (qModMk (n : O)).toAddMonoidHom) *
      (W.absNorm * Nat.card R) = n ^ 6 := by
  have hker : (qModMk (n : O)).toAddMonoidHom.ker ≤ coneLattice W z φ := by
    intro x hx
    apply coneLattice_natLevel φ A hA hn
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [← coneLattice_index φ A hA hu, ← AddSubgroup.index_map_eq _
    (f := (qModMk (n : O)).toAddMonoidHom) (qModMk_surjective _) hker, AddSubgroup.card_mul_index, natCard_qMod,
    nrm_natCast, deg_eq, cone_degree]

lemma cone_position_cross {b : O} (hb : φ b = 0) (hb' : φ (starO b) = 0)
    {a : O} (ha : starO a = a) (z : O) :
    φ (b + z * a) * φ (starO z) = φ (starO (b + z * a)) * φ z := by
  simp only [map_add, map_mul, hb, hb', ha, zero_add]
  ring

end LatticeWeight

def coneCost (W : Ideal O) (S : Finset ℕ) (X : ℕ) : ℝ :=
  (Nat.card (O ⧸ W)ˣ : ℝ) * ((∏ p ∈ S, (p - 1) : ℕ) : ℝ) ^ 3 * Real.log (X : ℝ)

lemma coneCost_nonneg (W : Ideal O) (S : Finset ℕ) (X : ℕ) : 0 ≤ coneCost W S X :=
  mul_nonneg (by positivity) (Real.log_natCast_nonneg _)

/-- Simultaneous lower bound at all six positions in a single balanced cell.
The split prime set and the modulus may depend on T. -/
theorem cone_six_cell {r ε : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hε : 0 < ε) (hε' : 2 * ε < 1) {W : Ideal O} (hW : W ≠ ⊥) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {Y X h : ℕ}, (Y : ℝ) = (r * T) ^ 6 → (X : ℝ) = T ^ 6 →
      0 < h → (h : ℝ) ≤ δ * T →
      ∀ {d : O}, d ≠ 0 → ConeRayLower d d ε Y X →
      ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) →
      ∀ (φ : ∀ p : S, O →+* ZMod p.val)
        (A : QMod d ≃+* (O ⧸ W) × HalfRing S × HalfRing S),
      (∀ x : O, A (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x))) →
      ∀ z : O, (∀ p ∈ S, ¬ p ∣ nrm z) →
      ∀ b : Fin 6 → O, (∀ j, ht (b j) ≤ δ * T) →
      (∀ j, IsUnit (Ideal.Quotient.mk W (b j))) →
      (∀ j, splitTuple φ (b j) * splitTuple φ (starO z) =
        splitTuple φ (starO (b j)) * splitTuple φ z) →
      ∃ n : ConeIndex, BalancedCell c C T δ h n ∧
        6 * (1 - 2 * ε) * h ^ 6 ≤ (1 + ε) * dedekindZeta_residue K * coneCost W S X *
          ∑ j, ∑ x ∈ coneCell h n, latticeWeight (coneLattice W z (splitTuple φ)) (b j) x := by
  let _ := coneE_finiteIndex W hW
  let _ : Fintype (Oˣ ⧸ coneE W) := Fintype.ofFinite _
  obtain ⟨δ, c, C, hδ, hc, hC, hcell⟩ := cone_prime_cell hr hr' hε hε' (coneE W)
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [hcell] with T hT Y X h hY hX hh hh' d hd hray S hp φ A hA z hz b hb hw hb'
  obtain ⟨hu, hv⟩ := splitTuple_unit φ (fun p => hp p p.property) (fun p => hz p p.property)
  let D := fun j => coneRays A (hw j).unit hu.unit hv.unit
  have hmean (j) : ConeMeanLower d (coneE W) (D j) (coneCost W S X) ε Y X :=
    hray.diagonal hd hW hp φ A hA (hw j).unit hu.unit hv.unit
  obtain ⟨n, hn, hcount⟩ := hT hY hX hh hh' b hb D (coneCost_nonneg W S X) hmean
  rw [Fintype.card_fin, Nat.cast_ofNat] at hcount
  refine ⟨n, hn, ?_⟩
  have hpos := dedekindZeta_residue_pos K
  have hcost := coneCost_nonneg W S X
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ =>
    coneWeight_le_latticeWeight (splitTuple φ) A hA (hw j).unit_spec hu.unit_spec
      hv.unit_spec (hb' j) x

/-- Every residue admits a representative in the integral half-open cell
at the origin, with side equal to the absolute norm of the level. -/
theorem cone_small_rep {d : O} (hd : d ≠ 0) (t : QMod d) :
    ∃ x : O, qModMk d x = t ∧ ht x ≤ nrm d := by
  obtain ⟨x, rfl⟩ := qModMk_surjective d t
  let N := nrm d
  have hN : 0 < N := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  let b := (RingOfIntegers.basis K).equivFun.symm (coneIndex N x)
  have hb (i : Idx K) : coord b i = coord x i / (N : ℤ) :=
    congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply (coneIndex N x)) i
  refine ⟨x - (N : ℤ) • b, ?_, ?_⟩
  · have hN' : (N : O) ∈ spanI d := by
      unfold N
      rw [← absNorm_spanI]
      exact Ideal.absNorm_mem _
    have h0 : qModMk d (N : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hN'
    rw [map_natCast] at h0
    rw [map_sub, map_zsmul, zsmul_eq_mul, Int.cast_natCast, h0, zero_mul, sub_zero]
  · apply (ht_le_iff (by positivity)).mpr
    intro i
    rw [coord_sub, coord_zsmul, hb, ← Int.emod_def]
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    have he : |coord x i % (N : ℤ)| ≤ N := by
      rw [abs_of_nonneg (Int.emod_nonneg _ hN'.ne')]
      exact (Int.emod_lt_of_pos _ hN').le
    exact_mod_cast he

theorem cone_small_shift {R : Type*} [CommRing R] {W : Ideal O} {d : O} (hd : d ≠ 0)
    (φ : O →+* R) (A : QMod d ≃+* (O ⧸ W) × R × R)
    (hA : ∀ x : O, A (qModMk d x) =
      (Ideal.Quotient.mk W x, φ x, φ (starO x))) (w : O ⧸ W) :
    ∃ b : O, ht b ≤ nrm d ∧ Ideal.Quotient.mk W b = w ∧ φ b = 0 ∧ φ (starO b) = 0 := by
  obtain ⟨b, hb, ht⟩ := cone_small_rep hd (A.symm (w, 0, 0))
  refine ⟨b, ht, ?_⟩
  have he := hA b
  rw [hb, A.apply_symm_apply] at he
  simpa only [Prod.mk.injEq] using he.symm

theorem cone_small_positions {R : Type*} [CommRing R] {W : Ideal O} {d : O} (hd : d ≠ 0)
    (φ : O →+* R) (A : QMod d ≃+* (O ⧸ W) × R × R)
    (hA : ∀ x : O, A (qModMk d x) =
      (Ideal.Quotient.mk W x, φ x, φ (starO x))) (z : O) {a : Fin 6 → O}
    (ha : ∀ j, starO (a j) = a j) {w : O ⧸ W}
    (hw : ∀ j, IsUnit (w + Ideal.Quotient.mk W (z * a j))) :
    ∃ b : O, ht b ≤ nrm d ∧ (∀ j, ht (b + z * a j) ≤ nrm d + ht (z * a j)) ∧
      (∀ j, IsUnit (Ideal.Quotient.mk W (b + z * a j))) ∧
      (∀ j, φ (b + z * a j) * φ (starO z) = φ (starO (b + z * a j)) * φ z) := by
  obtain ⟨b, hb, hb₀, hb₁, hb₂⟩ := cone_small_shift hd φ A hA w
  exact ⟨b, hb, fun j => (ht_add_le _ _).trans (add_le_add_left hb _),
    fun j => by rw [map_add, hb₀]; exact hw j, fun j => cone_position_cross φ hb₁ hb₂ (ha j) z⟩

end
end Seven
end

-- FrozenLevel
section
open NumberField CMGold UniqueFactorizationMonoid Filter
open scoped BigOperators Classical

namespace Seven
noncomputable section

def freezeStep (Y : ℕ) := Nat.lcmUpto Y

theorem freezeStep_pos (Y : ℕ) : 0 < freezeStep Y := Nat.lcmUpto_pos Y

theorem freezeStep_log (Y : ℕ) :
    Real.log (freezeStep Y : ℝ) ≤ (Real.log 4 + 4) * Y := by
  rw [freezeStep, ← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (by positivity)

theorem dvd_freezeStep {n Y : ℕ} (hn : 0 < n) (h : n ≤ Y) : n ∣ freezeStep Y :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hn, h⟩)

private def frozenAnchor (m : ℕ) := spanI ((unitScale m (1, 0) : O) - 1)

private lemma frozenAnchor_ne {m : ℕ} (hm : 0 < m) : frozenAnchor m ≠ 0 := by
  intro h
  have hu : unitScale m (1, 0) = 1 := Units.ext (sub_eq_zero.mp (spanI_eq_zero.mp h))
  rw [← unitScale_zero m] at hu
  exact (by decide : ((1,0) : ℤ × ℤ) ≠ 0) (unitScale_injective hm hu)

/-- All nonzero prime ideals on which every scaled unit acts trivially. -/
def frozenFactors (m : ℕ) : Finset (Ideal O) :=
  (normalizedFactors (frozenAnchor m)).toFinset.filter
    fun P => ∀ g : ℤ × ℤ, Ideal.Quotient.mk P (unitScale m g : O) = 1

def frozenLevel (m : ℕ) : Ideal O := ∏ P ∈ frozenFactors m, P

theorem frozenFactors_mem {m : ℕ} (hm : 0 < m) {P : Ideal O} :
    P ∈ frozenFactors m ↔ Prime P ∧
      ∀ g : ℤ × ℤ, Ideal.Quotient.mk P (unitScale m g : O) = 1 := by
  rw [frozenFactors, Finset.mem_filter, Multiset.mem_toFinset,
    mem_normalizedFactors_iff (frozenAnchor_ne hm)]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
  rw [Ideal.dvd_iff_le, frozenAnchor, spanI, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h.2, sub_self]

theorem frozenFactor_prime {m : ℕ} {P : Ideal O} (hp : P ∈ frozenFactors m) : Prime P :=
  prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)

theorem frozenLevel_ne (m : ℕ) : frozenLevel m ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => (frozenFactor_prime hp).ne_zero

theorem frozenFactors_coprime (m : ℕ) :
    (frozenFactors m : Set (Ideal O)).Pairwise IsCoprime := by
  intro P hp Q hq hne
  let _ := (Ideal.isPrime_of_prime (frozenFactor_prime hp)).isMaximal
    (frozenFactor_prime hp).ne_zero
  let _ := (Ideal.isPrime_of_prime (frozenFactor_prime hq)).isMaximal
    (frozenFactor_prime hq).ne_zero
  exact Ideal.isCoprime_of_isMaximal hne

theorem frozenLevel_iInf (m : ℕ) :
    frozenLevel m = ⨅ P : frozenFactors m, (P : Ideal O) := by
  rw [frozenLevel, Ideal.prod_eq_iInf_of_pairwise_isCoprime (frozenFactors_coprime m)]
  rw [iInf_subtype]

theorem frozenLevel_mem {m : ℕ} {x : O} :
    x ∈ frozenLevel m ↔ ∀ P ∈ frozenFactors m, x ∈ P := by
  rw [frozenLevel_iInf, Submodule.mem_iInf]
  exact ⟨fun h P hp => h ⟨P, hp⟩, fun h P => h P P.property⟩

theorem starO_unitScale (m : ℕ) (g : ℤ × ℤ) :
    starO (unitScale m g : O) = (unitScale m g : O) := by
  rw [unitScale, Units.val_pow_eq_pow_val, map_pow, starO_unitPair]

theorem unitScale_frozen (m : ℕ) (g : ℤ × ℤ) : unitScale m g ∈ coneE (frozenLevel m) := by
  rw [coneE_mem, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, frozenLevel_mem]
  refine ⟨starO_unitScale _ _, fun P hp => ?_⟩
  rw [← Ideal.Quotient.eq, map_one]
  exact (Finset.mem_filter.mp hp).2 g

theorem frozen_displacement {R : Type*} [CommRing R] (φ : O →+* R)
    (z : O) (m : ℕ) (g : ℤ × ℤ) (i j : Fin 6) :
    displacement z (positions realPeriod) i j (unitScale m g : O) ∈
      coneLattice (frozenLevel m) z φ :=
  coneLattice_position_displacement φ z (unitScale_frozen m g) i j

private lemma residue_card {P : Ideal O} (_hp : Prime P) [Fintype (O ⧸ P)] :
    Fintype.card (O ⧸ P) = P.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]

/-- The image of the seventh root has order seven, or the residue
field has characteristic seven. Both cases leave space for all six shifts. -/
theorem residue_seven {P : Ideal O} (hp : Prime P) : 7 ≤ P.absNorm := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  let φ := Ideal.Quotient.mk P
  rw [← residue_card hp]
  by_cases he : φ root7 = 1
  · have heq := congrArg φ root_equation
    simp only [map_add, map_pow, map_one, map_zero, he, one_pow] at heq
    have hz : (↑(7 : ℕ) : O ⧸ P) = 0 := by
      rw [Nat.cast_ofNat]
      convert heq using 1
      ring
    let _ : CharP (O ⧸ P) 7 :=
      (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr hz
    have hc := Fintype.card_le_of_injective (ZMod.castHom (dvd_refl 7) (O ⧸ P))
      (ZMod.castHom_injective (O ⧸ P))
    rwa [ZMod.card] at hc
  · have hroot : φ root7 ^ 7 = 1 := by rw [← map_pow, primitive.pow_eq_one, map_one]
    have hp' : IsPrimitiveRoot (φ root7) 7 :=
      isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 7)
        ((Polynomial.mem_nthRootsFinset (by decide : 0 < 7) _).mpr hroot) he
    have hc := Fintype.card_le_of_injective (fun i : Fin 7 => φ root7 ^ i.val)
      (fun i j hij => Fin.ext (hp'.pow_inj i.isLt j.isLt hij))
    rwa [Fintype.card_fin] at hc

theorem frozenFactor_of_norm {Y : ℕ} {P : Ideal O} (hp : Prime P) (hY : P.absNorm ≤ Y) :
    P ∈ frozenFactors (freezeStep Y) := by
  rw [frozenFactors_mem (freezeStep_pos Y)]
  refine ⟨hp, fun g => ?_⟩
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  have hq := residue_seven hp
  obtain ⟨k, hk⟩ := dvd_freezeStep (n := P.absNorm - 1) (Y := Y) (by omega) (by omega)
  let u := unitPair g.1 g.2
  have hne := (u.isUnit.map (Ideal.Quotient.mk P)).ne_zero
  have hpow := FiniteField.pow_card_sub_one_eq_one _ hne
  rw [residue_card hp] at hpow
  change Ideal.Quotient.mk P (↑(u ^ freezeStep Y) : O) = 1
  rw [Units.val_pow_eq_pow_val, map_pow, hk, pow_mul, hpow, one_pow]

theorem frozenFactor_of_dvd {z : O} (hz : z ≠ 0) {Y : ℕ} (hY : nrm z ≤ Y)
    {P : Ideal O} (hp : Prime P) (hd : P ∣ spanI z) :
    P ∈ frozenFactors (freezeStep Y) := by
  apply frozenFactor_of_norm hp
  rw [← absNorm_spanI] at hY
  exact (absNorm_le_of_dvd (spanI_eq_zero.not.mpr hz) hd).trans hY

theorem frozenFactor_of_mem {z : O} (hz : z ≠ 0) {Y : ℕ} (hY : nrm z ≤ Y)
    {P : Ideal O} (hp : Prime P) (hd : z ∈ P) :
    P ∈ frozenFactors (freezeStep Y) :=
  frozenFactor_of_dvd hz hY hp
    (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd)))

def frozenCRT (m : ℕ) :
    (O ⧸ frozenLevel m) ≃+* (∀ P : frozenFactors m, O ⧸ (P : Ideal O)) :=
  (Ideal.quotEquivOfEq (frozenLevel_iInf m)).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun P : frozenFactors m => (P : Ideal O))
      (fun P Q hne => frozenFactors_coprime m P.property Q.property
        (fun he => hne (Subtype.ext he))))

lemma frozenCRT_apply (m : ℕ) (x : O) (P : frozenFactors m) :
    frozenCRT m (Ideal.Quotient.mk (frozenLevel m) x) P =
      Ideal.Quotient.mk (P : Ideal O) x := by
  rw [frozenCRT, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  rfl

theorem frozenLevel_norm (m : ℕ) :
    (frozenLevel m).absNorm = ∏ P ∈ frozenFactors m, P.absNorm := by
  rw [frozenLevel, map_prod]

lemma residue_units_card {P : Ideal O} (hp : Prime P) :
    Nat.card (O ⧸ P)ˣ = P.absNorm - 1 := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_units, residue_card hp]

theorem frozenLevel_units_card (m : ℕ) :
    Nat.card (O ⧸ frozenLevel m)ˣ = ∏ P ∈ frozenFactors m, (P.absNorm - 1) := by
  let _ (P : frozenFactors m) : Finite (O ⧸ (P : Ideal O)) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenFactor_prime P.property).ne_zero).ne'
  let _ (P : frozenFactors m) : Fintype (O ⧸ (P : Ideal O))ˣ := Fintype.ofFinite _
  rw [Nat.card_congr (Units.mapEquiv (frozenCRT m).toMulEquiv).toEquiv,
    Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  have h (P : frozenFactors m) :
      Fintype.card (O ⧸ (P : Ideal O))ˣ = P.val.absNorm - 1 := by
    rw [← Nat.card_eq_fintype_card, residue_units_card (frozenFactor_prime P.property)]
  simp_rw [h]
  exact Finset.prod_attach (frozenFactors m) (fun P : Ideal O => P.absNorm - 1)

theorem residue_avoid_six {P : Ideal O} (hp : Prime P) (a : Fin 6 → O ⧸ P) :
    ∃ w : O ⧸ P, ∀ j, IsUnit (w + a j) := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  by_contra! h
  have hs : Function.Surjective (fun j => -a j) := by
    intro w
    obtain ⟨j, hj⟩ := h w
    rw [isUnit_iff_ne_zero, not_not] at hj
    exact ⟨j, (eq_neg_of_add_eq_zero_left hj).symm⟩
  have hc := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin, residue_card hp] at hc
  exact (residue_seven hp).not_gt (Nat.lt_of_le_of_lt hc (by decide))

theorem frozen_avoid_six (m : ℕ) (a : Fin 6 → O ⧸ frozenLevel m) :
    ∃ w : O ⧸ frozenLevel m, ∀ j, IsUnit (w + a j) := by
  have h (P : frozenFactors m) : ∃ t : O ⧸ (P : Ideal O),
      ∀ j, IsUnit (t + frozenCRT m (a j) P) :=
    residue_avoid_six (frozenFactor_prime P.property) (fun j => frozenCRT m (a j) P)
  choose t ht using h
  refine ⟨(frozenCRT m).symm t, fun j => ?_⟩
  have hh : IsUnit (t + frozenCRT m (a j)) := Pi.isUnit_iff.mpr fun P => ht P j
  simpa only [map_add, RingEquiv.symm_apply_apply] using hh.map (frozenCRT m).symm

theorem frozen_residue (m : ℕ) (z : O) (a : Fin 6 → O) :
    ∃ w : O ⧸ frozenLevel m, ∀ j,
      IsUnit (w + Ideal.Quotient.mk (frozenLevel m) (z * a j)) :=
  frozen_avoid_six m _

theorem frozen_dvd_iff_mem {m : ℕ} (hm : 0 < m) {P : Ideal O} (hp : Prime P) :
    P ∣ frozenLevel m ↔ P ∈ frozenFactors m := by
  refine ⟨fun hd => (frozenFactors_mem hm).mpr ⟨hp, fun g => ?_⟩, fun h => ?_⟩
  · have h := ((coneE_mem _ _).mp (unitScale_frozen m g)).2
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h ⊢
    exact Ideal.dvd_iff_le.mp hd h
  · rw [Ideal.dvd_iff_le]
    exact fun _ hx => frozenLevel_mem.mp hx P h

theorem outside_frozen {z : O} (hz : z ≠ 0) {Y : ℕ} (hY : nrm z ≤ Y)
    {P : Ideal O} (hp : Prime P) (hP : ¬ P ∣ frozenLevel (freezeStep Y)) :
    Y < P.absNorm ∧ z ∉ P ∧
      ∃ g : ℤ × ℤ, Ideal.Quotient.mk P (unitScale (freezeStep Y) g : O) ≠ 1 := by
  have hnp := mt (frozen_dvd_iff_mem (freezeStep_pos Y) hp).mpr hP
  refine ⟨lt_of_not_ge fun h => hnp (frozenFactor_of_norm hp h),
    fun h => hnp (frozenFactor_of_mem hz hY hp h), ?_⟩
  by_contra! h
  exact hnp ((frozenFactors_mem (freezeStep_pos Y)).mpr ⟨hp, h⟩)

theorem frozenLevel_le_anchor {m : ℕ} (hm : 0 < m) :
    (frozenLevel m).absNorm ≤ nrm ((unitScale m (1, 0) : O) - 1) := by
  rw [← absNorm_spanI]
  apply absNorm_le_of_dvd (frozenAnchor_ne hm)
  rw [Ideal.dvd_iff_le, frozenAnchor, spanI, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
  exact sub_eq_zero.mpr ((coneE_mem _ _).mp (unitScale_frozen m _)).2

def shellX (T : ℕ) := (8 * T) ^ 6
def shellY (T : ℕ) := (7 * T) ^ 6

theorem shellY_tendsto : Tendsto shellY atTop atTop := by
  refine tendsto_atTop_mono (fun T => ?_) tendsto_id
  exact (Nat.le_mul_of_pos_left T (by decide : 0 < 7)).trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)

theorem shellX_tendsto : Tendsto shellX atTop atTop := by
  refine tendsto_atTop_mono (fun T => ?_) tendsto_id
  exact (Nat.le_mul_of_pos_left T (by decide : 0 < 8)).trans (Nat.le_self_pow (by decide : 6 ≠ 0) _)

theorem shellBounds (T : ℕ) :
    2 * shellY T ≤ shellX T ∧ shellX T ≤ 3 * shellY T := by
  unfold shellX shellY
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ (by decide), Nat.mul_le_mul_right _ (by decide)⟩

def shellBudget (T : ℕ) := Real.exp ((Real.log (shellY T : ℝ)) ^ (1/120 : ℝ))

theorem shellBudget_sq : ∀ᶠ T : ℕ in atTop, shellBudget T ^ 2 ≤ (7 : ℝ) * T := by
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp shellY_tendsto
  filter_upwards [ht.eventually (eventually_ge_atTop 144), eventually_gt_atTop 0] with T hl ht0
  change 144 ≤ Real.log (shellY T : ℝ) at hl
  let L := Real.log (shellY T : ℝ)
  have hl' : 1 ≤ L := le_trans (by norm_num) hl
  have hle : L ^ (1/120 : ℝ) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hl' (by norm_num)
  have hsq := Real.sq_sqrt (zero_le_one.trans hl')
  have hs : 12 ≤ Real.sqrt L := by
    have h0 := Real.sqrt_nonneg L
    nlinarith only [hsq, h0, (show 144 ≤ L from hl)]
  have hlog : L = 6 * Real.log ((7 : ℝ) * T) := by
    simp only [L, shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow]
  rw [shellBudget, ← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by positivity), Nat.cast_ofNat]
  change 2 * L ^ (1/120 : ℝ) ≤ _
  nlinarith only [hsq, hle, hs, hlog, sq_nonneg (Real.sqrt L - 12)]

theorem shellBudget_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T : ℕ in atTop, shellBudget T ≤ a * T := by
  filter_upwards [shellBudget_sq,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (7 / a ^ 2))]
    with T hs hT
  have hle : (7 : ℝ) ≤ a ^ 2 * T := (div_le_iff₀' (by positivity)).mp hT
  have hsq : shellBudget T ^ 2 ≤ (a * T) ^ 2 :=
    (hs.trans (mul_le_mul_of_nonneg_right hle (by positivity))).trans_eq (by ring)
  exact le_of_sq_le_sq hsq (by positivity)

def splitAllowed (m : ℕ) (z : O) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, Nat.Prime p ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧
    ¬p ∣ (frozenLevel m).absNorm ∧ ¬p ∣ nrm z

def splitCost (m : ℕ) (S : Finset ℕ) : ℕ := (frozenLevel m).absNorm * (∏ p ∈ S, p)^6

def shiftedPosition (z b : O) (j : Fin 6) := b + z * positions realPeriod j

structure ConeSelection (m : ℕ) (z : O) (ε δ c C : ℝ) (T h : ℕ) (S : Finset ℕ) where
  hS : splitAllowed m z S
  hbudget : (splitCost m S : ℝ) ≤ shellBudget T
  D : Finset ℕ
  hD : D ⊆ S
  hcard : S.card ≤ D.card + 1
  hd : coneLevel (frozenLevel m) D ≠ 0
  hray : ConeRayLower (coneLevel (frozenLevel m) D) (coneLevel (frozenLevel m) D) ε
    (shellY T) (shellX T)
  φ : ∀ p : D, O →+* ZMod p.val
  A : QMod (coneLevel (frozenLevel m) D) ≃+*
    (O ⧸ frozenLevel m) × HalfRing D × HalfRing D
  hA : ∀ x : O, A (qModMk (coneLevel (frozenLevel m) D) x) =
    (Ideal.Quotient.mk (frozenLevel m) x, splitTuple φ x, splitTuple φ (starO x))
  b₀ : O
  hb : ht b₀ ≤ nrm (coneLevel (frozenLevel m) D)
  hpositions : ∀ j, ht (shiftedPosition z b₀ j) ≤ δ * (8 * T)
  hw : ∀ j, IsUnit (Ideal.Quotient.mk (frozenLevel m) (shiftedPosition z b₀ j))
  hcross : ∀ j, splitTuple φ (shiftedPosition z b₀ j) * splitTuple φ (starO z) =
    splitTuple φ (starO (shiftedPosition z b₀ j)) * splitTuple φ z
  n : ConeIndex
  hbal : BalancedCell c C (8 * T) δ h n
  hmass : 6 * (1 - 2 * ε) * h ^ 6 ≤
    (1 + ε) * dedekindZeta_residue K * coneCost (frozenLevel m) D (shellX T) *
    ∑ j, ∑ x ∈ coneCell h n,
      latticeWeight (coneLattice (frozenLevel m) z (splitTuple φ)) (shiftedPosition z b₀ j) x

theorem splitCost_mono {m : ℕ} {z : O} {S D : Finset ℕ} (hs : splitAllowed m z S)
    (hd : D ⊆ S) : splitCost m D ≤ splitCost m S :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Finset.prod_le_prod_of_subset_of_one_le₀ hd (fun p _ => Nat.zero_le p)
      (fun p hp _ => (hs p hp).1.one_lt.le)) _)

theorem cone_selection (m : ℕ) (z : O) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < 1) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ h : ℕ, 0 < h → (h : ℝ) ≤ δ * (8 * T) →
      ∀ S : Finset ℕ, splitAllowed m z S → (splitCost m S : ℝ) ≤ shellBudget T →
        Nonempty (ConeSelection m z ε δ c C T h S) := by
  have hW := frozenLevel_ne m
  obtain ⟨δ, c, C, hδ, hc, hC, hchoose⟩ :=
    cone_six_cell (r := 7/8) (by norm_num) (by norm_num) hε hε' hW
  have ht : Tendsto (fun T : ℕ => (8 : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ht' : Tendsto (fun T : ℕ => (4 * δ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun j => CMGold.ht (z * positions realPeriod j))).bddAbove
  obtain ⟨w, hw⟩ := frozen_residue m z (positions realPeriod)
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [shellY_tendsto.eventually (cone_split_eventually hε hW), ht.eventually hchoose,
    shellBudget_small (by positivity : 0 < 4 * δ), ht'.eventually (eventually_ge_atTop B)]
    with T hsplit hcell hsmall hlarge h hh hh' S hs hbudget
  have ha (p) (hp : p ∈ S) : Nat.Prime p ∧ 7 < p ∧ p ≡ 1 [MOD 7] ∧
      ¬p ∣ (frozenLevel m).absNorm := by
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hs p hp
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨D, hD, hcard, hd, hray, φ, A, hA⟩ := hsplit (shellX T)
    (shellBounds T).1 (shellBounds T).2 S ha hbudget
  obtain ⟨b, hb, hbd, hunit, hcross⟩ :=
    cone_small_positions hd (splitTuple φ) A hA z starO_position hw
  have hcost : (nrm (coneLevel (frozenLevel m) D) : ℝ) ≤ 4 * δ * T := by
    rw [coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono hs hD)).trans (hbudget.trans hsmall)
  have hpos (j) : CMGold.ht (shiftedPosition z b j) ≤ δ * (8 * T) := by
    refine (hbd j).trans ?_
    have hle : CMGold.ht (z * positions realPeriod j) ≤ 4 * δ * T :=
      (hB (Set.mem_range_self j)).trans hlarge
    linarith only [hle, hcost]
  have hY : (shellY T : ℝ) = (7/8 * (8 * T)) ^ 6 := by
    simp only [shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hX : (shellX T : ℝ) = (8 * T) ^ 6 := by
    simp only [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨n, hn, hmass⟩ := hcell hY hX hh hh' hd hray
    (fun p hp => (hs p (hD hp)).1) φ A hA z (fun p hp => (hs p (hD hp)).2.2.2.2)
    (shiftedPosition z b) hpos hunit hcross
  exact ⟨⟨hs, hbudget, D, hD, hcard, hd, hray, φ, A, hA, b, hb, hpos, hunit,
    hcross, n, hn, hmass⟩⟩

end
end Seven
end

-- Grid
section
/- Finite additive quotients that respect prescribed residue classes and all
the relevant translations on a finite set. -/

namespace Seven
noncomputable section

theorem grid_large (J : Ideal O) (hJ : 0 < J.absNorm) (N : ℕ) :
    ∃ I : Ideal O, I ≤ J ∧ N < I.absNorm := by
  refine ⟨J * Ideal.span {((N+1 : ℕ) : O)}, Ideal.mul_le_left, ?_⟩
  rw [map_mul, Ideal.absNorm_span_natCast]
  have h := Nat.le_self_pow (Module.finrank_pos (R := ℤ) (M := O)).ne' (N+1)
  exact (Nat.lt_succ_self N).trans_le (h.trans (Nat.le_mul_of_pos_left _ hJ))

theorem grid_faithful (J : Ideal O) (hJ : 0 < J.absNorm) (s : Finset O) (N : ℕ) :
    ∃ I : Ideal O, I ≤ J ∧ N < I.absNorm ∧ Finite (O ⧸ I) ∧
      Set.InjOn (Ideal.Quotient.mk I) (↑s : Set O) := by
  let D := s ×ˢ s
  let f : O × O → ℕ := fun v => (Algebra.norm ℤ (v.1 - v.2)).natAbs
  obtain ⟨I,hIJ,hI⟩ := grid_large J hJ (max N (D.sup f))
  have hN := (le_max_left _ _).trans_lt hI
  refine ⟨I,hIJ,hN,(Ideal.absNorm_ne_zero_iff I).mp (Nat.zero_le N |>.trans_lt hN).ne', ?_⟩
  intro x hx y hy he
  by_contra hne
  have hd : I.absNorm ∣ (Algebra.norm ℤ (x - y)).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      (Ideal.absNorm_dvd_norm_of_mem (Ideal.Quotient.eq.mp he)))
  have hp : 0 < (Algebra.norm ℤ (x - y)).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hv : (x,y) ∈ D := Finset.mem_product.mpr ⟨hx,hy⟩
  exact hI.not_ge ((Nat.le_of_dvd hp hd).trans
    ((Finset.le_sup (f := f) hv).trans (le_max_right _ _)))

open scoped Classical

def enlarged (z : O) (a : Fin 6 → O) (s U : Finset O) : Finset O :=
  s ∪ Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    U.biUnion fun u => s.image fun x => x + displacement z a i j u

theorem grid_displacement (z : O) (a : Fin 6 → O) (s U : Finset O)
    {I : Ideal O} (h : Set.InjOn (Ideal.Quotient.mk I) (↑(enlarged z a s U) : Set O)) :
    ∀ i j, i ≠ j → ∀ u ∈ U, ∀ x ∈ s, ∀ y ∈ s,
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I (x + displacement z a i j u) →
        y = x + displacement z a i j u := by
  intro i j _ u hu x hx y hy he
  apply h _ _ he
  · exact Finset.mem_union_left _ hy
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩⟩⟩)

end
end Seven
end

