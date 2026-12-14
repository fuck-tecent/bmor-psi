import Conjectures.Erdos.P1017.Part064

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- SelectedMiddleSaturatedPrivateScore
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_atom_triangle (S : SelectedHighLowStructure W m) (r s : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hjoin : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = r.val → S.ρ p.2 = s.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true) :
    ∃ κ : ℝ, (∀ᵐ x ∂μ, S.ρ x = r.val → S.rootChargeRow s x = κ) ∧
      ∀ᵐ z ∂μ, z ∈ S.rootNeighborhood r → z ∈ S.rootNeighborhood s →
        κ + S.rootChargeRow r z + S.rootChargeRow s z ≤ 1 := by
  let G : Ω × Ω → Bool := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y : Ω × Ω → ℝ := Function.uncurry (PhysicalRepresentative.charge W m)
  have hG : Measurable G := PhysicalRepresentative.measurable_adjacency W m
  have hY : Measurable Y := PhysicalRepresentative.measurable_charge W m
  have hYb : ∀ z, |Y z| ≤ 3 := fun z => PhysicalRepresentative.charge_bound W m z.1 z.2
  have htest : ∀ k, 2 ≤ k → ∀ᵐ v ∂Measure.pi (fun _ : Fin k => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro k _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic k] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hreg := PhysicalCliqueRepresentative.ae_pairRegular μ hG hY 3 hYb
  have hQ : ∀ᵐ p ∂μ.prod μ,
      PhysicalCliqueRepresentative.PairRegular μ G Y p ∧
      PhysicalCliqueRepresentative.PairRegular μ G Y p.swap ∧
      (S.ρ p.1 = r.val → (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
        p.2 ∈ S.rootNeighborhood r)) ∧
      (S.ρ p.1 = s.val → (PhysicalRepresentative.adjacency W m p.1 p.2 = true ↔
        p.2 ∈ S.rootNeighborhood s)) ∧
      (S.ρ p.1 = r.val → PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow r p.2) ∧
      (S.ρ p.1 = s.val → PhysicalRepresentative.charge W m p.1 p.2 = S.rootChargeRow s p.2) ∧
      (S.ρ p.1 = r.val → S.ρ p.2 = s.val →
        PhysicalRepresentative.adjacency W m p.1 p.2 = true) := by
    filter_upwards [hreg, hswap.ae hreg, S.ae_root_adjacency r hW hd hgap,
      S.ae_root_adjacency s hW hd hgap, S.ae_root_charge r hW hd hgap,
      S.ae_root_charge s hW hd hgap, hjoin] with p h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hsec := Measure.ae_ae_of_ae_prod hQ
  have hsec' := Measure.ae_ae_of_ae_prod (hswap.ae hQ)
  obtain ⟨x, hx, hxsec⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne' (ae_restrict_of_ae hsec)
  obtain ⟨y, hy, hysec, hysec', hxy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers s.val s.property).2.1.ne'
    ((ae_restrict_of_ae hsec).and ((ae_restrict_of_ae hsec').and (ae_restrict_of_ae hxsec)))
  refine ⟨S.rootChargeRow r y, ?_, ?_⟩
  · filter_upwards [hysec', hysec] with x' h1 h2 hx'
    have e1 : PhysicalRepresentative.charge W m x' y = S.rootChargeRow r y :=
      h1.2.2.2.2.1 hx'
    have e2 : PhysicalRepresentative.charge W m y x' = S.rootChargeRow s x' :=
      h2.2.2.2.2.2.1 hy
    rw [← e2, PhysicalRepresentative.charge_symm, e1]
  · filter_upwards [hxsec, hysec] with z hxz hyz hzr hzs
    have hxyA : PhysicalRepresentative.adjacency W m x y = true := hxy.2.2.2.2.2.2 hx hy
    have hxzA : PhysicalRepresentative.adjacency W m x z = true := (hxz.2.2.1 hx).mpr hzr
    have hyzA : PhysicalRepresentative.adjacency W m y z = true := (hyz.2.2.2.1 hy).mpr hzs
    have hyxA : PhysicalRepresentative.adjacency W m y x = true := by
      rw [PhysicalRepresentative.adjacency_symm]
      exact hxyA
    have hzxA : PhysicalRepresentative.adjacency W m z x = true := by
      rw [PhysicalRepresentative.adjacency_symm]
      exact hxzA
    have hzyA : PhysicalRepresentative.adjacency W m z y = true := by
      rw [PhysicalRepresentative.adjacency_symm]
      exact hyzA
    have hclique : PhysicalCliqueRepresentative.Clique G ![x, y, z] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp <;>
        first | exact hxyA | exact hyxA | exact hxzA | exact hzxA | exact hyzA |
          exact hzyA | exact False.elim (hab rfl)
    have hregular : ∀ a b : Fin 3, a ≠ b →
        PhysicalCliqueRepresentative.PairRegular μ G Y (![x, y, z] a, ![x, y, z] b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp <;>
        first | exact hxy.1 | exact hxy.2.1 | exact hxz.1 | exact hxz.2.1 | exact hyz.1 |
          exact hyz.2.1 | exact False.elim (hab rfl)
    have hle := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY 3
      (by norm_num) hYb htest 3 ![x, y, z] hclique hregular
    rw [PhysicalTriangleExposure.charge_three Y (PhysicalRepresentative.charge_symm W m)] at hle
    have e1 : Y (x, y) = S.rootChargeRow r y := hxy.2.2.2.2.1 hx
    have e2 : Y (x, z) = S.rootChargeRow r z := hxz.2.2.2.2.1 hx
    have e3 : Y (y, z) = S.rootChargeRow s z := hyz.2.2.2.2.2.1 hy
    linarith
private theorem ae_rootChargeRow_eq_row_plus (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    ∀ᵐ y ∂μ, S.rootChargeRow r y =
      r.val y + m * (if 0 < r.val y then 1 else 0) := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hIrpos : 0 < μ Ir := (S.hfibers r.val r.property).2.1
  have hrows : ∀ᵐ x ∂μ.restrict Ir,
      chargeKernel W x =ᵐ[μ]
        fun y => r.val y + m * (if 0 < r.val y then 1 else 0) :=
    (S.hfibers r.val r.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hs := hW.strict_gap_structure hd hgap
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ Ir →
      PhysicalRepresentative.charge W m q.1 q.2 = S.rootChargeRow r q.2 ∧
      PhysicalRepresentative.charge W m q.1 q.2 = chargeKernel W q.1 q.2 := by
    filter_upwards [S.ae_root_charge r hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support] with q hroot hp hIr
    exact ⟨hroot hIr, hp⟩
  have hsections := Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x, hxIr, hxrows, hxsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hIrpos.ne'
      (hrows.and (ae_restrict_of_ae hsections))
  filter_upwards [hxrows, hxsection] with y hy hp
  exact (hp hxIr).1.symm.trans ((hp hxIr).2.trans hy)
theorem middle_saturated_private_score (S : SelectedHighLowStructure W m)
    (u v i : S.I) (hpair : S.IsSaturatedAtomPair u v) (hiu : i ≠ u) (hiv : i ≠ v)
    (hnoui : ¬S.IsSaturatedAtomPair u i) (hnovi : ¬S.IsSaturatedAtomPair v i)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) (hell : -m < 1)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = u.val then 0 else 1)
    (hstars : ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
      S.rootNeighborhood u), 0 ≤ S.rootChargeRow i x) :
    ∃ κ : ℝ, m ≤ κ ∧ κ < 1 ∧
      μ.real {x | S.ρ x = i.val} * (1 - κ) +
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u) * κ ≤
      1 - m - 2 * (2 * (c - m * d)) := by
  let I := {x | S.ρ x = i.val}
  let U := {x | S.ρ x = u.val}
  let K := (I ∪ U)ᶜ \ S.rootNeighborhood u
  have hIm : MeasurableSet I := (S.hfibers i.val i.property).1
  have hUm : MeasurableSet U := (S.hfibers u.val u.property).1
  have hKm : MeasurableSet K := (hIm.union hUm).compl.diff (S.measurableSet_rootNeighborhood u)
  have hmneg : m < 0 := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hNiff := S.ae_private_rootNeighborhood_iff i u hW hd hgap hprivate
  have hjoin : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = i.val → S.ρ p.2 = v.val →
      PhysicalRepresentative.adjacency W m p.1 p.2 = true := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae hNiff] with p hp hN hpi hpv
    apply (hp hpi).mpr
    exact hN.mpr ⟨fun h => hiv (Subtype.ext (h.symm.trans hpv)),
      fun h => hpair.1 (Subtype.ext (h.symm.trans hpv))⟩
  obtain ⟨κ, hκconst, htri⟩ := S.ae_atom_triangle i v hW hd hgap hjoin
  have hINv := S.ae_private_root_mem_atomNeighborhood i u v (fun h => hiv h.symm)
    (fun h => hpair.1 h.symm) hW hd hgap hprivate
  have hINu := S.ae_second_root_not_mem_atomNeighborhood i u hW hd hgap
    ((ae_restrict_iff' hUm).mpr (hNiff.mono (fun x hx hxU hxN => (hx.mp hxN).2 hxU)))
  have hrpv := ae_rootChargeRow_eq_row_plus S v hW hd hgap
  have hrpi := ae_rootChargeRow_eq_row_plus S i hW hd hgap
  have hIrow : ∀ᵐ x ∂μ, S.ρ x = i.val → u.val x = 0 ∧ v.val x = κ - m := by
    filter_upwards [hκconst, hINv, hINu, hrpv, S.ae_rootNeighborhood_iff u,
      S.ae_rootNeighborhood_iff v, S.ae_whole_row_nonneg u hW] with x hκ hNv hNu hrp hiffu
      hiffv hnnu hx
    have hvpos : 0 < v.val x := hiffv.mp (hNv hx)
    refine ⟨le_antisymm (le_of_not_gt (fun h => hNu hx (hiffu.mpr h))) hnnu, ?_⟩
    simp only [hvpos, ↓reduceIte, mul_one] at hrp
    linarith [hκ hx]
  obtain ⟨x0, hx0, hstrict0, hrow0, hnn0⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne'
    ((hpair.score_lt_on_other_atom i (fun h => hiu h.symm) (fun h => hiv h.symm) hnoui hnovi
      hW hd hgap hell).and ((ae_restrict_of_ae hIrow).and
        (ae_restrict_of_ae (S.ae_whole_row_nonneg v hW))))
  have hrow0' := hrow0 hx0
  have hκ1 : κ < 1 := by linarith [hrow0'.1, hrow0'.2]
  have hmκ : m ≤ κ := by linarith [hrow0'.2]
  have hKpt : ∀ᵐ z ∂μ.restrict K, κ ≤ 1 - m - u.val z - v.val z := by
    filter_upwards [hstars, ae_restrict_mem hKm, ae_restrict_of_ae htri,
      ae_restrict_of_ae hNiff, ae_restrict_of_ae hrpi, ae_restrict_of_ae hrpv,
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff u),
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff i),
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff v),
      ae_restrict_of_ae (S.ae_whole_row_nonneg u hW),
      ae_restrict_of_ae (S.ae_whole_row_nonneg v hW)] with z hst hzK htz hNi hpi hpv hiffu
      hiffi hiffv hnnu hnnv
    have hzNi : z ∈ S.rootNeighborhood i :=
      hNi.mpr ⟨fun h => hzK.1 (Or.inl h), fun h => hzK.1 (Or.inr h)⟩
    have hu0 : u.val z = 0 := le_antisymm (le_of_not_gt (fun h => hzK.2 (hiffu.mpr h))) hnnu
    have hipos : 0 < i.val z := hiffi.mp hzNi
    simp only [hipos, ↓reduceIte, mul_one] at hpi
    by_cases hzv : z ∈ S.rootNeighborhood v
    · have hvpos : 0 < v.val z := hiffv.mp hzv
      simp only [hvpos, ↓reduceIte, mul_one] at hpv
      have h := htz hzNi hzv
      linarith
    · have hv0 : v.val z = 0 := le_antisymm (le_of_not_gt (fun h => hzv (hiffv.mpr h))) hnnv
      linarith
  have hscore := S.ae_saturated_head_score_le hW hd hgap hell u v hpair.1 hpair.2
  have hpoint : ∀ᵐ x ∂μ, I.indicator (fun _ => 1 - κ) x + K.indicator (fun _ => κ) x ≤
      1 - m - u.val x - v.val x := by
    filter_upwards [hscore, hIrow, (ae_restrict_iff' hKm).mp hKpt] with x hs hI hK
    by_cases hxI : x ∈ I
    · have hxK : x ∉ K := fun h => h.1 (Or.inl hxI)
      rw [indicator_of_mem hxI, indicator_of_notMem hxK]
      obtain ⟨h1, h2⟩ := hI hxI
      linarith
    · rw [indicator_of_notMem hxI, zero_add]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK]
        exact hK hxK
      · rw [indicator_of_notMem hxK]
        linarith
  have hu : Integrable (u.val : Ω → ℝ) μ := (Lp.memLp u.val).integrable (by norm_num)
  have hv : Integrable (v.val : Ω → ℝ) μ := (Lp.memLp v.val).integrable (by norm_num)
  have hsI : Integrable (fun x => 1 - m - (u.val : Ω → ℝ) x - (v.val : Ω → ℝ) x) μ :=
    ((integrable_const (1 - m)).sub hu).sub hv
  have hfI : Integrable (fun x => I.indicator (fun _ => 1 - κ) x +
      K.indicator (fun _ => κ) x) μ :=
    ((integrable_const _).indicator hIm).add ((integrable_const _).indicator hKm)
  have hle := integral_mono_ae hfI hsI hpoint
  rw [integral_add ((integrable_const _).indicator hIm) ((integrable_const _).indicator hKm),
    integral_indicator_const _ hIm, integral_indicator_const _ hKm,
    S.integral_saturated_score_deficit u v hW, smul_eq_mul, smul_eq_mul] at hle
  exact ⟨κ, hmκ, hκ1, hle⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- MiddleSaturatedPrivateClosureScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleSaturatedPrivateScalar
open LowerE2Scalar
theorem score_cap {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) (1 / 5)) :
    1 - multiplier q - 2 * gapFloor q < 7 / 100 := by
  have hq0 := hq.1
  have hR := denominator_pos hq0.le
  have hq2 : 0 < 2 + q := by linarith
  have hP : 0 < (2 + q) * denominator q := mul_pos hq2 hR
  have hid : (1 - multiplier q - 2 * gapFloor q) * ((2 + q) * denominator q) = 9 * q ^ 2 := by
    unfold multiplier gapFloor
    field_simp
    unfold denominator
    ring
  by_contra h
  push_neg at h
  have h1 := mul_le_mul_of_nonneg_right h hP.le
  rw [hid] at h1
  unfold denominator at h1
  nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hq.2), pow_nonneg hq0.le 3]
theorem saturated_private_false {A b k n κ m ν g C : ℝ}
    (hA : 1 / 4 < A) (hA3 : A ≤ 1 / 3) (hb : 0 ≤ b) (hk : 0 < k)
    (hn : n = 1 - A - b - k) (hm1 : -1 < m) (hm2 : m < -(9 / 11))
    (hgν : g < ν + m) (hrow : ν ≤ (1 - m) * n) (hrm : 19 / 40 * (1 - m) < g - m)
    (hcap : 1 + m - 2 * g < 7 / 100)
    (hmκ : m ≤ κ) (hκ1 : κ < 1)
    (hscore : A * (1 - κ) + k * κ ≤ 1 - m - 2 * ν)
    (hC : 0 < C) (hC6 : C < 6) (hcurv : -m < 2 * C * k * (A + k)) : False := by
  have hΔ : 1 - m - 2 * ν < 7 / 100 := by linarith
  have hn1 : 19 / 40 < n := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_left (le_of_not_gt h) (show 0 ≤ 1 - m by linarith)
    linarith
  have hk7 : k < 7 / 100 := by
    by_contra hk7
    push_neg at hk7
    by_cases hκ0 : 0 ≤ κ
    · have h1 : 7 / 100 * (1 - κ) ≤ A * (1 - κ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : 7 / 100 * κ ≤ k * κ := mul_le_mul_of_nonneg_right hk7 hκ0
      linarith
    · have hAk : -(1 / 40) < A - k := by linarith
      have h3 : (-κ) * (-(1 / 40)) ≤ (-κ) * (A - k) :=
        mul_le_mul_of_nonneg_left hAk.le (by linarith)
      linarith
  have hAk : A + k < 1 / 3 + 7 / 100 := by linarith
  have hkA : k * (A + k) < 7 / 100 * (1 / 3 + 7 / 100) :=
    mul_lt_mul'' hk7 hAk hk.le (by linarith)
  have hCkA : C * (k * (A + k)) < 6 * (7 / 100 * (1 / 3 + 7 / 100)) :=
    mul_lt_mul'' hC6 hkA hC.le (by positivity)
  have heq : 2 * C * k * (A + k) = 2 * (C * (k * (A + k))) := by ring
  linarith
end Erdos1017.MiddleSaturatedPrivateScalar
end
end
-- MiddleSaturatedPrivateStarsAlgebra
section
noncomputable section
open Set
namespace Erdos1017.MiddleSaturatedPrivateStarsAlgebra
def firstMargin (A ell g tau u L : ℝ) : ℝ :=
  A * (g - (1 - ell) * tau + u) - L
def secondMargin (A ell g tau u L : ℝ) : ℝ :=
  (A - tau + u) * (g + ell * tau) - L
def thirdMargin (A ell g _tau u L : ℝ) : ℝ :=
  A * (g + ell / 2 * (3 * A + 3 * u - 1)) - (1 - ell / 2) * L
def fourthMargin (A ell g tau u L : ℝ) : ℝ :=
  (A - tau + u) * (g + ell * tau) + ell * A / 2 * (3 * A + u - 1) -
    (1 - ell / 2) * L
def fifthMargin (A ell g _tau u L : ℝ) : ℝ :=
  A * (g + ell * u) - L
private theorem quadratic_pos_of_endpoints (C B k lo hi x : ℝ)
    (hk : 0 ≤ k) (hx : x ∈ Icc lo hi)
    (hlo : 0 < C + B * lo - k * lo ^ 2)
    (hhi : 0 < C + B * hi - k * hi ^ 2) :
    0 < C + B * x - k * x ^ 2 := by
  by_cases heq : lo = hi
  · have hxeq : x = lo := le_antisymm (heq ▸ hx.2) hx.1
    simpa only [hxeq] using hlo
  have hgap : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) heq)
  by_cases hxeq : x = lo
  · simpa only [hxeq] using hlo
  have hleft := mul_nonneg (sub_nonneg.mpr hx.2) hlo.le
  have hright := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxeq))) hhi
  have hcurve : 0 ≤ k * (x - lo) * (hi - x) * (hi - lo) :=
    mul_nonneg (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hx.1))
      (sub_nonneg.mpr hx.2)) hgap.le
  have hid : (hi - lo) * (C + B * x - k * x ^ 2) =
      (hi - x) * (C + B * lo - k * lo ^ 2) +
        (x - lo) * (C + B * hi - k * hi ^ 2) +
          k * (x - lo) * (hi - x) * (hi - lo) := by ring
  have hpos : 0 < (hi - lo) * (C + B * x - k * x ^ 2) := by
    rw [hid]
    linarith only [hleft, hright, hcurve]
  exact (mul_pos_iff_of_pos_left hgap).mp hpos
theorem nonpositive_star_impossible_of_margins
    (A ell g gamma tau u a f L Lmax beta : ℝ)
    (hA : 0 < A) (hu : 0 < u) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hw : a + u + f ≤ tau) (htau : tau ≤ A)
    (hell : ell ∈ Icc (1 / 2 : ℝ) 1) (hgamma : g ≤ gamma)
    (hL : L ≤ Lmax) (hbeta : beta ∈ Icc (-ell) 0)
    (hfirst : 0 < firstMargin A ell g tau u Lmax)
    (hsecond : 0 < secondMargin A ell g tau u Lmax)
    (hthird : 0 < thirdMargin A ell g tau u Lmax)
    (hfourth : 0 < fourthMargin A ell g tau u Lmax)
    (hfifth : 0 < fifthMargin A ell g tau u Lmax)
    (hinsertion : ((A * (3 * A + u - 1) + L) / 2 + A * f) * beta ≥
      (A - a) * (gamma + ell * (a + u + f)) - A * f - L) : False := by
  let w := a + u + f
  let R := (A * (3 * A + u - 1) + Lmax) / 2
  have hell0 : 0 < ell := by linarith only [hell.1]
  have huw : u ≤ w := by dsimp only [w]; linarith only [ha, hf]
  have hw' : w ≤ tau := hw
  have haA : a < A := by linarith only [hu, hf, hw, htau]
  have ha' : a ∈ Icc (0 : ℝ) (w - u) := by
    constructor
    · exact ha
    · dsimp only [w]
      linarith only [hf]
  have hz0 : 0 < A * (g + ell * w) - A * (w - u) - Lmax := by
    have hprod := mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hell.2))
      (sub_nonneg.mpr hw')
    dsimp only [firstMargin] at hfirst
    nlinarith only [hfirst, hprod]
  have hz1 : 0 < (A - w + u) * (g + ell * w) - Lmax := by
    have hlo : 0 < (A + u) * g - Lmax + ((A + u) * ell - g) * u - ell * u ^ 2 := by
      dsimp only [fifthMargin] at hfifth
      nlinarith only [hfifth]
    have hhi : 0 < (A + u) * g - Lmax + ((A + u) * ell - g) * tau -
        ell * tau ^ 2 := by
      dsimp only [secondMargin] at hsecond
      nlinarith only [hsecond]
    have h := quadratic_pos_of_endpoints ((A + u) * g - Lmax)
      ((A + u) * ell - g) ell u tau w hell0.le ⟨huw, hw'⟩ hlo hhi
    nlinarith only [h]
  have hn0 : 0 < A * (g + ell * w) - A * (w - u) - Lmax +
      ell * (R + A * (w - u)) := by
    have hprod := mul_nonneg (mul_nonneg hA.le (show 0 ≤ 2 * ell - 1 by
      linarith only [hell.1])) (sub_nonneg.mpr huw)
    dsimp only [thirdMargin] at hthird
    dsimp only [R]
    nlinarith only [hthird, hprod]
  have hn1 : 0 < (A - w + u) * (g + ell * w) - Lmax + ell * R := by
    have hlo : 0 < (A + u) * g - Lmax + ell * R +
        ((A + u) * ell - g) * u - ell * u ^ 2 := by
      dsimp only [thirdMargin, R] at *
      nlinarith only [hthird]
    have hhi : 0 < (A + u) * g - Lmax + ell * R +
        ((A + u) * ell - g) * tau - ell * tau ^ 2 := by
      dsimp only [fourthMargin, R] at *
      nlinarith only [hfourth]
    have h := quadratic_pos_of_endpoints ((A + u) * g - Lmax + ell * R)
      ((A + u) * ell - g) ell u tau w hell0.le ⟨huw, hw'⟩ hlo hhi
    nlinarith only [h]
  have hzero : 0 < (A - a) * (g + ell * w) - A * f - Lmax := by
    have hlo : 0 < A * (g + ell * w) - A * (w - u) - Lmax +
        (A - g - ell * w) * 0 - 0 * (0 : ℝ) ^ 2 := by
      simpa only [mul_zero, zero_mul, sub_zero, add_zero] using hz0
    have hhi : 0 < A * (g + ell * w) - A * (w - u) - Lmax +
        (A - g - ell * w) * (w - u) - 0 * (w - u) ^ 2 := by
      nlinarith only [hz1]
    have h := quadratic_pos_of_endpoints (A * (g + ell * w) - A * (w - u) - Lmax)
      (A - g - ell * w) 0 0 (w - u) a (by norm_num) ha' hlo hhi
    dsimp only [w] at h ⊢
    nlinarith only [h]
  have hnegative : 0 < (A - a) * (g + ell * w) - A * f - Lmax +
      ell * (R + A * f) := by
    have hlo : 0 < A * (g + ell * w) - A * (w - u) - Lmax +
        ell * (R + A * (w - u)) + (A - g - ell * w - ell * A) * 0 -
          0 * (0 : ℝ) ^ 2 := by
      simpa only [mul_zero, zero_mul, sub_zero, add_zero] using hn0
    have hhi : 0 < A * (g + ell * w) - A * (w - u) - Lmax +
        ell * (R + A * (w - u)) + (A - g - ell * w - ell * A) * (w - u) -
          0 * (w - u) ^ 2 := by
      nlinarith only [hn1]
    have h := quadratic_pos_of_endpoints
      (A * (g + ell * w) - A * (w - u) - Lmax + ell * (R + A * (w - u)))
      (A - g - ell * w - ell * A) 0 0 (w - u) a (by norm_num) ha' hlo hhi
    dsimp only [w] at h ⊢
    nlinarith only [h]
  have hstar : 0 < (A - a) * (g + ell * w) - A * f - Lmax -
      (R + A * f) * beta := by
    have hlo : 0 < (A - a) * (g + ell * w) - A * f - Lmax +
        (-(R + A * f)) * (-ell) - 0 * (-ell) ^ 2 := by
      nlinarith only [hnegative]
    have hhi : 0 < (A - a) * (g + ell * w) - A * f - Lmax +
        (-(R + A * f)) * 0 - 0 * (0 : ℝ) ^ 2 := by
      simpa only [mul_zero, zero_mul, sub_zero, add_zero] using hzero
    have h := quadratic_pos_of_endpoints ((A - a) * (g + ell * w) - A * f - Lmax)
      (-(R + A * f)) 0 (-ell) 0 beta (by norm_num) hbeta hlo hhi
    nlinarith only [h]
  have hpayGamma := mul_nonneg (sub_pos.mpr haA).le (sub_nonneg.mpr hgamma)
  have hpayL := mul_nonneg (sub_nonneg.mpr hL)
    (show 0 ≤ 1 + beta / 2 by linarith only [hbeta.1, hell.2])
  dsimp only [R, w] at hstar
  nlinarith only [hinsertion, hstar, hpayGamma, hpayL]
end Erdos1017.MiddleSaturatedPrivateStarsAlgebra
end
end
-- MiddleSaturatedPrivateStarsCoupling
section
noncomputable section
open Set
namespace Erdos1017.MiddleSaturatedPrivateStarsCoupling
open MiddleSaturatedPrivateStarsAlgebra
private theorem affine_margin_coupling (u z L L0 v a b : ℝ)
    (hu : z ≤ u) (hL : L - L0 ≤ 2 * v / 3 * (u - z))
    (hb : 0 ≤ b) (ha : 2 * v / 3 * b ≤ a) :
    a * z - b * L0 ≤ a * u - b * L := by
  have h1 := mul_le_mul_of_nonneg_left hL hb
  have h2 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu)
  nlinarith only [h1, h2]
private theorem coupling_data (u v p tau L : ℝ) (hu : 0 < u)
    (hvtau : v ≤ tau) (htau : 0 < tau) (hp : p < u * v)
    (hL : L ≤ 2 * (u * v - p) / 3) :
    let z := max p 0 / tau
    let L0 := max (-2 * p) 0 / 3
    z ≤ u ∧ L - L0 ≤ 2 * v / 3 * (u - z) := by
  by_cases hp0 : 0 ≤ p
  · have hz : max p 0 = p := max_eq_left hp0
    have hl0 : max (-2 * p) 0 = 0 := max_eq_right (by linarith)
    simp only [hz, hl0, zero_div, sub_zero]
    have hutau : p ≤ u * tau := by
      have h := mul_le_mul_of_nonneg_left hvtau hu.le
      nlinarith only [hp, h]
    have hzu : p / tau ≤ u := (div_le_iff₀ htau).mpr (by nlinarith only [hutau])
    have hvp : v * (p / tau) ≤ p := by
      calc
        v * (p / tau) = v * p / tau := by ring
        _ ≤ p := (div_le_iff₀ htau).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_right hvtau hp0])
    exact ⟨hzu, by nlinarith only [hL, hvp]⟩
  · have hpn : p < 0 := lt_of_not_ge hp0
    have hz : max p 0 = 0 := max_eq_right hpn.le
    have hl0 : max (-2 * p) 0 = -2 * p := max_eq_left (by linarith)
    simp only [hz, hl0, zero_div]
    exact ⟨hu.le, by nlinarith only [hL]⟩
theorem all_margins_ge_canonical (A ell g tau u v p L : ℝ)
    (hA : 0 < A) (hu : 0 < u) (hv : 0 < v) (hvA : v < A)
    (hvtau : v ≤ tau) (htau : 0 < tau)
    (hell : ell ∈ Icc (9 / 11 : ℝ) 1) (hg : 0 < g)
    (hp : p < u * v) (hL : L ≤ 2 * (u * v - p) / 3) :
    let z := max p 0 / tau
    let L0 := max (-2 * p) 0 / 3
    firstMargin A ell g tau z L0 ≤ firstMargin A ell g tau u L ∧
    secondMargin A ell g tau z L0 ≤ secondMargin A ell g tau u L ∧
    thirdMargin A ell g tau z L0 ≤ thirdMargin A ell g tau u L ∧
    fourthMargin A ell g tau z L0 ≤ fourthMargin A ell g tau u L ∧
    fifthMargin A ell g tau z L0 ≤ fifthMargin A ell g tau u L := by
  let z : ℝ := max p 0 / tau
  let L0 : ℝ := max (-2 * p) 0 / 3
  obtain ⟨hzu, hcouple⟩ := coupling_data u v p tau L hu hvtau htau hp hL
  have he0 : 0 ≤ ell := by linarith only [hell.1]
  have hd0 : 0 ≤ 1 - ell / 2 := by linarith only [hell.2]
  have hcoef1 : 2 * v / 3 ≤ A := by linarith only [hvA, hv]
  have hcoef2 : 2 * v / 3 ≤ g + ell * tau := by
    have h1 := mul_nonneg (show 0 ≤ ell - 2 / 3 by linarith only [hell.1]) htau.le
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (sub_nonneg.mpr hvtau)
    nlinarith only [h1, h2, hg]
  have hcoef3 : 2 * v / 3 * (1 - ell / 2) ≤ 3 * A * ell / 2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hvA.le) he0
    have h2 := mul_nonneg hv.le (show 0 ≤ 11 * ell - 4 by linarith only [hell.1])
    nlinarith only [h1, h2]
  have hcoef4 : 2 * v / 3 * (1 - ell / 2) ≤
      g + ell * tau + ell * A / 2 := by
    have h1 := mul_nonneg he0 hA.le
    have h2 := mul_nonneg (show 0 ≤ ell / 2 by linarith only [he0]) hv.le
    nlinarith only [hcoef2, h1, h2, hell.2]
  have hcoef5 : 2 * v / 3 ≤ A * ell := by
    have h1 := mul_nonneg (sub_nonneg.mpr hvA.le) he0
    have h2 := mul_nonneg hv.le (show 0 ≤ ell - 2 / 3 by linarith only [hell.1])
    nlinarith only [h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := affine_margin_coupling u z L L0 v A 1 hzu hcouple
      (by norm_num) (by nlinarith only [hcoef1])
    dsimp only [firstMargin]
    dsimp only [z, L0] at h
    nlinarith only [h]
  · have h := affine_margin_coupling u z L L0 v (g + ell * tau) 1
      hzu hcouple (by norm_num) (by nlinarith only [hcoef2])
    dsimp only [secondMargin]
    dsimp only [z, L0] at h
    nlinarith only [h]
  · have h := affine_margin_coupling u z L L0 v (3 * A * ell / 2)
      (1 - ell / 2) hzu hcouple hd0 hcoef3
    dsimp only [thirdMargin]
    dsimp only [z, L0] at h
    nlinarith only [h]
  · have h := affine_margin_coupling u z L L0 v
      (g + ell * tau + ell * A / 2) (1 - ell / 2) hzu hcouple hd0 hcoef4
    dsimp only [fourthMargin]
    dsimp only [z, L0] at h
    nlinarith only [h]
  · have h := affine_margin_coupling u z L L0 v (A * ell) 1
      hzu hcouple (by norm_num) (by simpa only [mul_one] using hcoef5)
    dsimp only [fifthMargin]
    dsimp only [z, L0] at h
    nlinarith only [h]
end Erdos1017.MiddleSaturatedPrivateStarsCoupling
end
end
-- MiddleSaturatedPrivateStarsScalar
section
noncomputable section
open Set
namespace Erdos1017.MiddleSaturatedPrivateStarsScalar
open LowerE2Scalar
open MiddleSaturatedPrivateStarsAlgebra
def selectorValue (A ell : ℝ) : ℝ :=
  (-1 + 8 * A - (7 + 6 * ell) * A ^ 2) / 6
private theorem selectorValue_antitone_multiplier {A ell₀ ell : ℝ}
    (hell : ell₀ ≤ ell) : selectorValue A ell ≤ selectorValue A ell₀ := by
  unfold selectorValue
  nlinarith only [mul_nonneg (sub_nonneg.mpr hell) (sq_nonneg A)]
private theorem selectorValue_le_upper {A ell hi : ℝ}
    (hA : A ≤ hi) (hc : 0 ≤ 7 + 6 * ell)
    (hvertex : (7 + 6 * ell) * (2 * hi) ≤ 8) :
    selectorValue A ell ≤ selectorValue hi ell := by
  have hbracket : 0 ≤ 8 - (7 + 6 * ell) * (hi + A) := by
    nlinarith only [hvertex, mul_nonneg hc (sub_nonneg.mpr hA)]
  have hprod := mul_nonneg (sub_nonneg.mpr hA) hbracket
  unfold selectorValue
  nlinarith only [hprod]
private theorem selectorValue_le_vertex {A ell : ℝ}
    (hc : 0 < 7 + 6 * ell) :
    selectorValue A ell ≤ (16 / (7 + 6 * ell) - 1) / 6 := by
  have hsq := mul_nonneg hc.le (sq_nonneg (A - 4 / (7 + 6 * ell)))
  have hmain : 8 * A - (7 + 6 * ell) * A ^ 2 ≤ 16 / (7 + 6 * ell) := by
    apply (le_div_iff₀ hc).mpr
    field_simp at hsq
    nlinarith only [hsq]
  unfold selectorValue
  linarith only [hmain]
def surplusCap (q u v : ℝ) : ℝ := 2 * (u * v - pairFloor q) / 3
private theorem multiplier_antitone {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    multiplier r ≤ multiplier q := by
  have hdq : 0 < 2 + q := by linarith only [hq]
  have hdr : 0 < 2 + r := by linarith only [hq, hqr]
  unfold multiplier
  rw [div_le_div_iff₀ hdr hdq]
  nlinarith only [hqr]
private theorem gapFloor_monotone {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    gapFloor q ≤ gapFloor r := by
  have hr : 0 ≤ r := hq.trans hqr
  have hdq := denominator_pos hq
  have hdr := denominator_pos hr
  have hfactor : 0 ≤ (r - q) * (1 + 2 * (r + q) + 13 * r * q) :=
    mul_nonneg (sub_nonneg.mpr hqr) (by positivity)
  unfold gapFloor
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * denominator q)
    (by positivity : 0 < 2 * denominator r)]
  unfold denominator at *
  nlinarith only [hfactor]
private def pairFloorDifferenceFactor (q r : ℝ) : ℝ :=
  72 + 243 * q + 9 * q ^ 3 +
    r * (243 - 270 * q - 999 * q ^ 2 + 54 * q ^ 3) +
    r ^ 2 * (-999 * q - 3348 * q ^ 2 + 216 * q ^ 3) +
    r ^ 3 * (9 + 54 * q + 216 * q ^ 2 + 126 * q ^ 3)
private theorem pairFloorDifferenceFactor_pos {q r : ℝ}
    (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1 / 5) :
    0 < pairFloorDifferenceFactor q r := by
  have hr0 : 0 ≤ r := hq.trans hqr
  have hqhi : q ≤ 1 / 5 := hqr.trans hr
  have hq2 : q ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hq hqhi 2
  have hr2 : r ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  have hqr1 : q * r ≤ (1 / 5 : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hqhi hr0
    have h2 := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 1 / 5)
    nlinarith only [h1, h2]
  have hqr2 : q ^ 2 * r ≤ (1 / 5 : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hq2 hr0
    have h2 := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ (1 / 5) ^ 2)
    nlinarith only [h1, h2]
  have hqr3 : q * r ^ 2 ≤ (1 / 5 : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hqhi (sq_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    nlinarith only [h1, h2]
  have hqr4 : q ^ 2 * r ^ 2 ≤ (1 / 5 : ℝ) ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_right hq2 (sq_nonneg r)
    have h2 := mul_le_mul_of_nonneg_left hr2 (by norm_num : (0 : ℝ) ≤ (1 / 5) ^ 2)
    nlinarith only [h1, h2]
  unfold pairFloorDifferenceFactor
  nlinarith only [hqr1, hqr2, hqr3, hqr4, hq, hr0,
    mul_nonneg hr0 (by positivity : 0 ≤ 243 + 54 * q ^ 3),
    mul_nonneg (sq_nonneg r) (by positivity : 0 ≤ 216 * q ^ 3),
    mul_nonneg (pow_nonneg hr0 3) (by positivity : 0 ≤ 9 + 54 * q +
      216 * q ^ 2 + 126 * q ^ 3)]
private theorem pairFloor_antitone {q r : ℝ}
    (hq : 0 ≤ q) (hqr : q ≤ r) (hr : r ≤ 1 / 5) :
    pairFloor r ≤ pairFloor q := by
  have hr0 : 0 ≤ r := hq.trans hqr
  have hdq := denominator_pos hq
  have hdr := denominator_pos hr0
  have hfactor := mul_nonneg (sub_nonneg.mpr hqr)
    (pairFloorDifferenceFactor_pos hq hqr hr).le
  have hid : pairNumerator q * denominator r ^ 2 -
      pairNumerator r * denominator q ^ 2 =
        (r - q) * pairFloorDifferenceFactor q r := by
    unfold pairNumerator denominator pairFloorDifferenceFactor
    ring
  unfold pairFloor
  rw [div_le_div_iff₀ (by positivity : 0 < 16 * denominator r ^ 2)
    (by positivity : 0 < 16 * denominator q ^ 2)]
  nlinarith only [hfactor, hid]
private theorem box_parameter_bounds {q qlo qhi : ℝ}
    (hqlo : 0 ≤ qlo) (hqhi : qhi ≤ 1 / 5)
    (hq : q ∈ Icc qlo qhi) :
    multiplier qhi ≤ multiplier q ∧
      multiplier q ≤ multiplier qlo ∧
      gapFloor qlo ≤ gapFloor q ∧
      pairFloor qhi ≤ pairFloor q := by
  have hq0 : 0 ≤ q := hqlo.trans hq.1
  exact ⟨multiplier_antitone hq0 hq.2,
    multiplier_antitone hqlo hq.1,
    gapFloor_monotone hqlo hq.1,
    pairFloor_antitone hq0 hq.2 hqhi⟩
private theorem box_selector_residual_lt {q qlo qhi A gamma Dstar : ℝ}
    (hqlo : 0 ≤ qlo) (hqhi : qhi ≤ 1 / 5)
    (hq : q ∈ Icc qlo qhi)
    (hD : selectorValue A (multiplier qhi) ≤ Dstar)
    (hgamma : gapFloor q < gamma) :
    selectorValue A (multiplier q) - gamma < Dstar - gapFloor qlo := by
  have hp := box_parameter_bounds hqlo hqhi hq
  have hmono := selectorValue_antitone_multiplier (A := A) hp.1
  linarith only [hmono, hD, hp.2.2.1, hgamma]
private theorem selector_leaf_impossible {q qlo qhi A gamma tau Dstar : ℝ}
    (hqlo : 0 ≤ qlo) (hqhi : qhi ≤ 1 / 5) (hq : q ∈ Icc qlo qhi)
    (hD : selectorValue A (multiplier qhi) ≤ Dstar)
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma)
    (hell : 2 / 3 < multiplier qhi) (hnum : Dstar ≤ gapFloor qlo) : False := by
  have hres := box_selector_residual_lt hqlo hqhi hq hD hgamma
  have hparam := box_parameter_bounds hqlo hqhi hq
  have hpos : 0 < (multiplier q - 2 / 3) * tau ^ 2 :=
    mul_pos (by linarith only [hell, hparam.1]) (pow_pos htau 2)
  linarith only [hcap, hres, hpos, hnum]
private theorem head_square_leaf_impossible
    {q qlo qhi A gamma u v Dstar : ℝ}
    (hqlo : 0 ≤ qlo) (hqhi : qhi ≤ 1 / 5) (hq : q ∈ Icc qlo qhi)
    (hD : selectorValue A (multiplier qhi) ≤ Dstar)
    (hgamma : gapFloor q < gamma)
    (hhead : (multiplier q - 2 / 3) * (u ^ 2 + v ^ 2) ≤
      selectorValue A (multiplier q) - gamma)
    (hproduct : pairFloor q < u * v)
    (hell : 2 / 3 < multiplier qhi)
    (hnum : Dstar - gapFloor qlo ≤
      2 * pairFloor qhi * (multiplier qhi - 2 / 3)) : False := by
  have hres := box_selector_residual_lt hqlo hqhi hq hD hgamma
  obtain ⟨hellq, _, _, hpair⟩ := box_parameter_bounds hqlo hqhi hq
  have hcoef : 0 ≤ multiplier qhi - 2 / 3 := by linarith only [hell]
  have hsq : 2 * u * v ≤ u ^ 2 + v ^ 2 := by nlinarith only [sq_nonneg (u - v)]
  have hsum : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
  have hfirst := mul_le_mul_of_nonneg_left hsq hcoef
  have hsecond := mul_le_mul_of_nonneg_right
    (show multiplier qhi - 2 / 3 ≤ multiplier q - 2 / 3 by linarith only [hellq]) hsum
  have hthird : 2 * pairFloor qhi * (multiplier qhi - 2 / 3) <
      2 * u * v * (multiplier qhi - 2 / 3) := by
    have hp : pairFloor qhi < u * v := lt_of_le_of_lt hpair hproduct
    nlinarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hell)]
  linarith only [hres, hhead, hfirst, hsecond, hthird, hnum]
private theorem affine_pos_of_endpoints (C B lo hi x : ℝ)
    (hx : x ∈ Icc lo hi) (hlo : 0 < C + B * lo)
    (hhi : 0 < C + B * hi) : 0 < C + B * x := by
  by_cases heq : lo = hi
  · have hxeq : x = lo := le_antisymm (heq ▸ hx.2) hx.1
    simpa only [hxeq] using hlo
  have hgap : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) heq)
  by_cases hxeq : x = lo
  · simpa only [hxeq] using hlo
  have hleft := mul_nonneg (sub_nonneg.mpr hx.2) hlo.le
  have hright := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxeq))) hhi
  have hid : (hi - lo) * (C + B * x) =
      (hi - x) * (C + B * lo) + (x - lo) * (C + B * hi) := by ring
  have hpos : 0 < (hi - lo) * (C + B * x) := by
    rw [hid]
    linarith only [hleft, hright]
  exact (mul_pos_iff_of_pos_left hgap).mp hpos
private theorem concave_pos_of_endpoints (C B k lo hi x : ℝ)
    (hk : 0 ≤ k) (hx : x ∈ Icc lo hi)
    (hlo : 0 < C + B * lo - k * lo ^ 2)
    (hhi : 0 < C + B * hi - k * hi ^ 2) :
    0 < C + B * x - k * x ^ 2 := by
  by_cases heq : lo = hi
  · have hxeq : x = lo := le_antisymm (heq ▸ hx.2) hx.1
    simpa only [hxeq] using hlo
  have hgap : 0 < hi - lo := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) heq)
  by_cases hxeq : x = lo
  · simpa only [hxeq] using hlo
  have hleft := mul_nonneg (sub_nonneg.mpr hx.2) hlo.le
  have hright := mul_pos (sub_pos.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxeq))) hhi
  have hcurve : 0 ≤ k * (x - lo) * (hi - x) * (hi - lo) :=
    mul_nonneg (mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hx.1))
      (sub_nonneg.mpr hx.2)) hgap.le
  have hid : (hi - lo) * (C + B * x - k * x ^ 2) =
      (hi - x) * (C + B * lo - k * lo ^ 2) +
        (x - lo) * (C + B * hi - k * hi ^ 2) +
          k * (x - lo) * (hi - x) * (hi - lo) := by ring
  have hpos : 0 < (hi - lo) * (C + B * x - k * x ^ 2) := by
    rw [hid]
    linarith only [hleft, hright, hcurve]
  exact (mul_pos_iff_of_pos_left hgap).mp hpos
private def cornerTests (A ell g T u L : ℝ) : Prop :=
  0 < firstMargin A ell g T u L ∧
    0 < secondMargin A ell g 0 u L ∧
    0 < secondMargin A ell g T u L ∧
    0 < thirdMargin A ell g 0 u L ∧
    0 < fourthMargin A ell g 0 u L ∧
    0 < fourthMargin A ell g T u L ∧
    0 < fifthMargin A ell g 0 u L
private theorem cornerTests_between_multiplier {A lo hi ell g T u L : ℝ}
    (hell : ell ∈ Icc lo hi) (hlo : cornerTests A lo g T u L)
    (hhi : cornerTests A hi g T u L) : cornerTests A ell g T u L := by
  rcases hlo with ⟨hlo1, hlo20, hlo2T, hlo3, hlo40, hlo4T, hlo5⟩
  rcases hhi with ⟨hhi1, _, hhi2T, hhi3, hhi40, hhi4T, hhi5⟩
  have h1 : 0 < firstMargin A ell g T u L := by
    have h := affine_pos_of_endpoints (A * (g - T + u) - L) (A * T)
      lo hi ell hell (by dsimp [firstMargin] at hlo1; nlinarith only [hlo1])
      (by dsimp [firstMargin] at hhi1; nlinarith only [hhi1])
    dsimp [firstMargin]
    nlinarith only [h]
  have h2T : 0 < secondMargin A ell g T u L := by
    have h := affine_pos_of_endpoints ((A - T + u) * g - L)
      ((A - T + u) * T) lo hi ell hell
      (by dsimp [secondMargin] at hlo2T; nlinarith only [hlo2T])
      (by dsimp [secondMargin] at hhi2T; nlinarith only [hhi2T])
    dsimp [secondMargin]
    nlinarith only [h]
  have h3 : 0 < thirdMargin A ell g 0 u L := by
    have h := affine_pos_of_endpoints (A * g - L)
      (A / 2 * (3 * A + 3 * u - 1) + L / 2) lo hi ell hell
      (by dsimp [thirdMargin] at hlo3; nlinarith only [hlo3])
      (by dsimp [thirdMargin] at hhi3; nlinarith only [hhi3])
    dsimp [thirdMargin]
    nlinarith only [h]
  have h40 : 0 < fourthMargin A ell g 0 u L := by
    have h := affine_pos_of_endpoints ((A + u) * g - L)
      (A / 2 * (3 * A + u - 1) + L / 2) lo hi ell hell
      (by dsimp [fourthMargin] at hlo40; nlinarith only [hlo40])
      (by dsimp [fourthMargin] at hhi40; nlinarith only [hhi40])
    dsimp [fourthMargin]
    nlinarith only [h]
  have h4T : 0 < fourthMargin A ell g T u L := by
    have h := affine_pos_of_endpoints ((A - T + u) * g - L)
      ((A - T + u) * T + A / 2 * (3 * A + u - 1) + L / 2)
      lo hi ell hell
      (by dsimp [fourthMargin] at hlo4T; nlinarith only [hlo4T])
      (by dsimp [fourthMargin] at hhi4T; nlinarith only [hhi4T])
    dsimp [fourthMargin]
    nlinarith only [h]
  have h5 : 0 < fifthMargin A ell g 0 u L := by
    have h := affine_pos_of_endpoints (A * g - L) (A * u)
      lo hi ell hell (by dsimp [fifthMargin] at hlo5; nlinarith only [hlo5])
      (by dsimp [fifthMargin] at hhi5; nlinarith only [hhi5])
    dsimp [fifthMargin]
    nlinarith only [h]
  have h20 : 0 < secondMargin A ell g 0 u L := by
    simpa only [secondMargin, mul_zero, add_zero, sub_zero] using hlo20
  exact ⟨h1, h20, h2T, h3, h40, h4T, h5⟩
private theorem cornerTests_mono_gap {A ell g₀ g T u L : ℝ}
    (hA : 0 < A) (hu : 0 ≤ u) (hbase : 0 < A - T + u)
    (hg : g₀ ≤ g) (hcorner : cornerTests A ell g₀ T u L) :
    cornerTests A ell g T u L := by
  rcases hcorner with ⟨h1, h20, h2T, h3, h40, h4T, h5⟩
  have hpayA := mul_nonneg hA.le (sub_nonneg.mpr hg)
  have hpay0 := mul_nonneg (by linarith only [hA, hu] : 0 ≤ A + u)
    (sub_nonneg.mpr hg)
  have hpayT := mul_nonneg hbase.le (sub_nonneg.mpr hg)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold firstMargin at *
    nlinarith only [h1, hpayA]
  · unfold secondMargin at *
    nlinarith only [h20, hpay0]
  · unfold secondMargin at *
    nlinarith only [h2T, hpayT]
  · unfold thirdMargin at *
    nlinarith only [h3, hpayA]
  · unfold fourthMargin at *
    nlinarith only [h40, hpay0]
  · unfold fourthMargin at *
    nlinarith only [h4T, hpayT]
  · unfold fifthMargin at *
    nlinarith only [h5, hpayA]
private theorem cornerTests_mono_peak {A₀ A ell g T u L : ℝ}
    (hA₀ : 1 / 4 ≤ A₀) (hA : A₀ ≤ A)
    (hell : 0 < ell) (hg : 0 < g) (hT : 0 ≤ T)
    (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hcorner : cornerTests A₀ ell g T u L) :
    cornerTests A ell g T u L := by
  rcases hcorner with ⟨h1, h20, h2T, h3, h40, h4T, h5⟩
  have hAdiff : 0 ≤ A - A₀ := sub_nonneg.mpr hA
  have hA₀pos : 0 < A₀ := by linarith only [hA₀]
  have hgeom3 : 0 ≤ 3 * (A + A₀) + 3 * u - 1 := by
    linarith only [hA₀, hA, hu]
  have hgeom4 : 0 ≤ 3 * (A + A₀) + u - 1 := by
    linarith only [hA₀, hA, hu]
  have hbracket1 : 0 < g - (1 - ell) * T + u := by
    unfold firstMargin at h1
    nlinarith only [h1, hL, hA₀pos]
  have hpay1 := mul_nonneg hAdiff hbracket1.le
  have hpay20 := mul_nonneg hAdiff hg.le
  have hpay2T := mul_nonneg hAdiff (by positivity : 0 ≤ g + ell * T)
  have hpay3 : 0 ≤ (A - A₀) *
      (g + ell / 2 * (3 * (A + A₀) + 3 * u - 1)) := mul_nonneg hAdiff (by
    have h := mul_nonneg hell.le hgeom3
    linarith only [hg, h])
  have hpay40 : 0 ≤ (A - A₀) *
      (g + ell / 2 * (3 * (A + A₀) + u - 1)) := mul_nonneg hAdiff (by
    have h := mul_nonneg hell.le hgeom4
    linarith only [hg, h])
  have hpay4T : 0 ≤ (A - A₀) *
      (g + ell * T + ell / 2 * (3 * (A + A₀) + u - 1)) := mul_nonneg hAdiff (by
    have h := mul_nonneg hell.le hgeom4
    have ht : 0 ≤ ell * T := by positivity
    linarith only [hg, h, ht])
  have hpay5 := mul_nonneg hAdiff (by positivity : 0 ≤ g + ell * u)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold firstMargin at *
    nlinarith only [h1, hpay1]
  · unfold secondMargin at *
    nlinarith only [h20, hpay20]
  · unfold secondMargin at *
    nlinarith only [h2T, hpay2T]
  · unfold thirdMargin at *
    nlinarith only [h3, hpay3, hgeom3]
  · unfold fourthMargin at *
    nlinarith only [h40, hpay40, hgeom4]
  · unfold fourthMargin at *
    nlinarith only [h4T, hpay4T, hgeom4]
  · unfold fifthMargin at *
    nlinarith only [h5, hpay5]
private theorem margins_pos_of_cornerTests {A ell g T tau u L : ℝ}
    (hA : 0 < A) (hell : ell ∈ Icc (1 / 2 : ℝ) 1)
    (htau : tau ∈ Icc (0 : ℝ) T)
    (hcorner : cornerTests A ell g T u L) :
    0 < firstMargin A ell g tau u L ∧
      0 < secondMargin A ell g tau u L ∧
      0 < thirdMargin A ell g tau u L ∧
      0 < fourthMargin A ell g tau u L ∧
      0 < fifthMargin A ell g tau u L := by
  rcases hcorner with ⟨h1, h20, h2T, h3, h40, h4T, h5⟩
  have hell0 : 0 ≤ ell := by linarith only [hell.1]
  have hfirst : 0 < firstMargin A ell g tau u L := by
    have hprod := mul_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hell.2))
      (sub_nonneg.mpr htau.2)
    unfold firstMargin at *
    nlinarith only [h1, hprod]
  have hsecond : 0 < secondMargin A ell g tau u L := by
    have hlo : 0 < (A + u) * g - L + ((A + u) * ell - g) * 0 - ell * 0 ^ 2 := by
      unfold secondMargin at h20
      nlinarith only [h20]
    have hhi : 0 < (A + u) * g - L + ((A + u) * ell - g) * T - ell * T ^ 2 := by
      unfold secondMargin at h2T
      nlinarith only [h2T]
    have h := concave_pos_of_endpoints ((A + u) * g - L)
      ((A + u) * ell - g) ell 0 T tau hell0 htau hlo hhi
    unfold secondMargin
    nlinarith only [h]
  have hfourth : 0 < fourthMargin A ell g tau u L := by
    have hlo : 0 < (A + u) * g + ell * A / 2 * (3 * A + u - 1) -
        (1 - ell / 2) * L + ((A + u) * ell - g) * 0 - ell * 0 ^ 2 := by
      unfold fourthMargin at h40
      nlinarith only [h40]
    have hhi : 0 < (A + u) * g + ell * A / 2 * (3 * A + u - 1) -
        (1 - ell / 2) * L + ((A + u) * ell - g) * T - ell * T ^ 2 := by
      unfold fourthMargin at h4T
      nlinarith only [h4T]
    have h := concave_pos_of_endpoints
      ((A + u) * g + ell * A / 2 * (3 * A + u - 1) - (1 - ell / 2) * L)
      ((A + u) * ell - g) ell 0 T tau hell0 htau hlo hhi
    unfold fourthMargin
    nlinarith only [h]
  have hthird : 0 < thirdMargin A ell g tau u L := by
    simpa only [thirdMargin] using h3
  have hfifth : 0 < fifthMargin A ell g tau u L := by
    simpa only [fifthMargin] using h5
  exact ⟨hfirst, hsecond, hthird, hfourth, hfifth⟩
private theorem margins_pos_of_rational_corners
    {A₀ A ell₀ ell₁ ell g₀ g T tau u L : ℝ}
    (hA₀ : 1 / 4 ≤ A₀) (hA : A₀ ≤ A)
    (hell : ell ∈ Icc ell₀ ell₁)
    (hell₀ : 1 / 2 ≤ ell₀) (hell₁ : ell₁ ≤ 1)
    (hg₀ : 0 < g₀) (hg : g₀ ≤ g)
    (hT : 0 ≤ T) (htau : tau ∈ Icc (0 : ℝ) T)
    (hu : 0 ≤ u) (hL : 0 ≤ L)
    (hbase : 0 < A₀ - T + u)
    (hlo : cornerTests A₀ ell₀ g₀ T u L)
    (hhi : cornerTests A₀ ell₁ g₀ T u L) :
    0 < firstMargin A ell g tau u L ∧
      0 < secondMargin A ell g tau u L ∧
      0 < thirdMargin A ell g tau u L ∧
      0 < fourthMargin A ell g tau u L ∧
      0 < fifthMargin A ell g tau u L := by
  have hcorner₀ := cornerTests_between_multiplier hell hlo hhi
  have hcorner₁ := cornerTests_mono_gap (by linarith only [hA₀]) hu hbase hg hcorner₀
  have hcorner₂ := cornerTests_mono_peak hA₀ hA
    (by linarith only [hell₀, hell.1]) (lt_of_lt_of_le hg₀ hg) hT hu hL hcorner₁
  exact margins_pos_of_cornerTests (by linarith only [hA₀, hA])
    ⟨hell₀.trans hell.1, hell.2.trans hell₁⟩ htau hcorner₂
private theorem margins_mono_canonical {A ell g tau u₀ u L₀ L : ℝ}
    (hA : 0 < A) (hell : ell ∈ Icc (9 / 11 : ℝ) 1)
    (hg : 0 < g) (htau : 0 ≤ tau) (hu : u₀ ≤ u) (hL : L₀ ≤ L) :
    firstMargin A ell g tau u₀ L ≤ firstMargin A ell g tau u L₀ ∧
      secondMargin A ell g tau u₀ L ≤ secondMargin A ell g tau u L₀ ∧
      thirdMargin A ell g tau u₀ L ≤ thirdMargin A ell g tau u L₀ ∧
      fourthMargin A ell g tau u₀ L ≤ fourthMargin A ell g tau u L₀ ∧
      fifthMargin A ell g tau u₀ L ≤ fifthMargin A ell g tau u L₀ := by
  have hdu : 0 ≤ u - u₀ := sub_nonneg.mpr hu
  have hdL : 0 ≤ L - L₀ := sub_nonneg.mpr hL
  have hell0 : 0 ≤ ell := by linarith only [hell.1]
  have hcoef2 : 0 ≤ g + ell * tau := by positivity
  have hcoef3 : 0 ≤ 3 * ell * A / 2 := by positivity
  have hcoef4 : 0 ≤ g + ell * tau + ell * A / 2 := by positivity
  have hcoef5 : 0 ≤ ell * A := by positivity
  have hpay1 := mul_nonneg hA.le hdu
  have hpay2 := mul_nonneg hcoef2 hdu
  have hpay3 := mul_nonneg hcoef3 hdu
  have hpay4 := mul_nonneg hcoef4 hdu
  have hpay5 := mul_nonneg hcoef5 hdu
  have hpayL := mul_nonneg (by linarith only [hell.2] : 0 ≤ 1 - ell / 2) hdL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold firstMargin
    nlinarith only [hpay1, hdL]
  · unfold secondMargin
    nlinarith only [hpay2, hdL]
  · unfold thirdMargin
    nlinarith only [hpay3, hpayL]
  · unfold fourthMargin
    nlinarith only [hpay4, hpayL]
  · unfold fifthMargin
    nlinarith only [hpay5, hdL]
private theorem positive_box_margins
    {q qlo qhi A A₀ gamma tau Dstar T u₀ Lupper : ℝ}
    (hqlo : 0 < qlo) (hqhi : qhi ≤ 1 / 5)
    (hq : q ∈ Icc qlo qhi) (hA₀ : 1 / 4 ≤ A₀) (hA : A₀ ≤ A)
    (hD : selectorValue A (multiplier qhi) ≤ Dstar)
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma)
    (hell : 9 / 11 ≤ multiplier qhi) (hellhi : multiplier qlo ≤ 1)
    (hT : 0 < T)
    (hTcert : Dstar - gapFloor qlo < (multiplier qhi - 2 / 3) * T ^ 2)
    (hu₀ : 0 ≤ u₀) (hucert : u₀ * T ≤ max (pairFloor qhi) 0)
    (hL : 0 ≤ Lupper)
    (hLcert : max (-2 * pairFloor qhi) 0 ≤ 3 * Lupper)
    (hbase : 0 < A₀ - T + u₀)
    (hcornerlo : cornerTests A₀ (multiplier qhi) (gapFloor qlo) T u₀ Lupper)
    (hcornerhi : cornerTests A₀ (multiplier qlo) (gapFloor qlo) T u₀ Lupper) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  let zeta := max (pairFloor q) 0 / tau
  let Lzero := max (-2 * pairFloor q) 0 / 3
  obtain ⟨helllo, hellup, hglo, hplo⟩ := box_parameter_bounds hqlo.le hqhi hq
  have hcoef : 0 < multiplier qhi - 2 / 3 := by linarith only [hell]
  have hres := box_selector_residual_lt hqlo.le hqhi hq hD hgamma
  have hdiff := mul_nonneg (sub_nonneg.mpr helllo) (sq_nonneg tau)
  have hbound : (multiplier qhi - 2 / 3) * tau ^ 2 <
      Dstar - gapFloor qlo := by
    nlinarith only [hcap, hdiff, hres]
  have hsq : tau ^ 2 < T ^ 2 := by
    by_contra h
    have hdiff' : 0 ≤ tau ^ 2 - T ^ 2 := by linarith
    have hmul := mul_nonneg hcoef.le hdiff'
    nlinarith only [hmul, lt_trans hbound hTcert]
  have htT : tau < T := by nlinarith only [hsq, htau, hT]
  have hmaxp : max (pairFloor qhi) 0 ≤ max (pairFloor q) 0 :=
    max_le_max hplo le_rfl
  have hucert' : u₀ * tau ≤ max (pairFloor q) 0 := by
    have hm := mul_le_mul_of_nonneg_left htT.le hu₀
    linarith only [hm, hucert, hmaxp]
  have huzeta : u₀ ≤ zeta := by
    dsimp [zeta]
    exact (le_div_iff₀ htau).mpr hucert'
  have hmaxL : max (-2 * pairFloor q) 0 ≤ max (-2 * pairFloor qhi) 0 :=
    max_le_max (by linarith only [hplo]) le_rfl
  have hLzero : Lzero ≤ Lupper := by
    dsimp [Lzero]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    linarith only [hmaxL, hLcert]
  have hnum := margins_pos_of_rational_corners hA₀ hA
    ⟨helllo, hellup⟩ (by linarith only [hell]) hellhi
    (by
      unfold gapFloor
      have hden := denominator_pos hqlo.le
      exact div_pos (mul_pos hqlo (by linarith only [hqlo])) (by positivity))
    hglo hT.le ⟨htau.le, htT.le⟩ hu₀ hL hbase hcornerlo hcornerhi
  have hmon := margins_mono_canonical (A := A) (by linarith only [hA₀, hA])
    ⟨hell.trans helllo, hellup.trans hellhi⟩ (lt_of_lt_of_le (by
      unfold gapFloor
      have hden := denominator_pos hqlo.le
      exact div_pos (mul_pos hqlo (by linarith only [hqlo])) (by positivity)) hglo)
    htau.le huzeta hLzero
  rcases hnum with ⟨h1, h2, h3, h4, h5⟩
  rcases hmon with ⟨hm1, hm2, hm3, hm4, hm5⟩
  exact ⟨lt_of_lt_of_le h1 hm1, lt_of_lt_of_le h2 hm2,
    lt_of_lt_of_le h3 hm3, lt_of_lt_of_le h4 hm4,
    lt_of_lt_of_le h5 hm5⟩
private theorem first_box_corners :
    cornerTests (11 / 40) (1191 / 1369) (209 / 5249) (229 / 1000) (2 / 25) 0 ∧
      cornerTests (11 / 40) (301 / 339) (209 / 5249) (229 / 1000) (2 / 25) 0 := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem second_box_corners :
    cornerTests (139 / 480) (589 / 691) (36401 / 816241) (201 / 1000) (23 / 500) (0) ∧
      cornerTests (139 / 480) (1191 / 1369) (36401 / 816241) (201 / 1000) (23 / 500) (0) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem third_box_corners :
    cornerTests (73 / 240) (589 / 691) (209 / 5249) (34 / 125) (17 / 500) (0) ∧
      cornerTests (73 / 240) (301 / 339) (209 / 5249) (34 / 125) (17 / 500) (0) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem fourth_box_corners :
    cornerTests (139 / 480) (2343 / 2777) (10761 / 219241) (147 / 1000) (37 / 1000) (0) ∧
      cornerTests (139 / 480) (589 / 691) (10761 / 219241) (147 / 1000) (37 / 1000) (0) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem fifth_box_corners :
    cornerTests (139 / 480) (233 / 279) (185969 / 3629809) (121 / 1000) (9 / 500) (0) ∧
      cornerTests (139 / 480) (2343 / 2777) (185969 / 3629809) (121 / 1000) (9 / 500) (0) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem sixth_box_corners :
    cornerTests (19 / 64) (2317 / 2803) (667 / 12507) (17 / 200) (0) (1 / 1000) ∧
      cornerTests (19 / 64) (233 / 279) (667 / 12507) (17 / 200) (0) (1 / 1000) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem seventh_box_corners :
    cornerTests (73 / 240) (233 / 279) (10761 / 219241) (193 / 1000) (11 / 1000) (0) ∧
      cornerTests (73 / 240) (589 / 691) (10761 / 219241) (193 / 1000) (11 / 1000) (0) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem eighth_box_corners :
    cornerTests (73 / 240) (9 / 11) (667 / 12507) (161 / 1000) (0) (3 / 1000) ∧
      cornerTests (73 / 240) (233 / 279) (667 / 12507) (161 / 1000) (0) (3 / 1000) := by
  constructor <;> norm_num [cornerTests, firstMargin, secondMargin, thirdMargin,
    fourthMargin, fifthMargin]
private theorem first_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (19 / 160 : ℝ) (89 / 640))
    (hA : A ∈ Icc (11 / 40 : ℝ) (73 / 240))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (89 / 640)) ≤
      (23875799 / 473126400 : ℝ) := by
    calc
      _ ≤ selectorValue (73 / 240) (multiplier (89 / 640)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 229 / 1000) (u₀ := 2 / 25) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert first_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert first_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem second_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (89 / 640 : ℝ) (51 / 320))
    (hA : A ∈ Icc (139 / 480 : ℝ) (73 / 240))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (51 / 320)) ≤ (12439901 / 238809600 : ℝ) := by
    calc
      _ ≤ selectorValue (73 / 240) (multiplier (51 / 320)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 201 / 1000) (u₀ := 23 / 500) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert second_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert second_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem third_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (19 / 160 : ℝ) (51 / 320))
    (hA : A ∈ Icc (73 / 240 : ℝ) (1 / 3))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (51 / 320)) ≤ (895 / 16742 : ℝ) := by
    calc
      _ ≤ (16 / (7 + 6 * multiplier (51 / 320)) - 1) / 6 :=
        selectorValue_le_vertex (by norm_num [multiplier])
      _ = _ := by norm_num [multiplier]
  exact positive_box_margins (T := 34 / 125) (u₀ := 17 / 500) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert third_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert third_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem fourth_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (51 / 320 : ℝ) (217 / 1280))
    (hA : A ∈ Icc (139 / 480 : ℝ) (73 / 240))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (217 / 1280)) ≤ (50763607 / 959731200 : ℝ) := by
    calc
      _ ≤ selectorValue (73 / 240) (multiplier (217 / 1280)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 147 / 1000) (u₀ := 37 / 1000) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert fourth_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert fourth_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem fifth_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (217 / 1280 : ℝ) (23 / 128))
    (hA : A ∈ Icc (139 / 480 : ℝ) (73 / 240))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (23 / 128)) ≤ (1725587 / 32140800 : ℝ) := by
    calc
      _ ≤ selectorValue (73 / 240) (multiplier (23 / 128)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 121 / 1000) (u₀ := 9 / 500) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert fifth_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert fifth_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem sixth_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (23 / 128 : ℝ) (243 / 1280))
    (hA : A ∈ Icc (19 / 64 : ℝ) (73 / 240))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (243 / 1280)) ≤ (52771613 / 968716800 : ℝ) := by
    calc
      _ ≤ selectorValue (73 / 240) (multiplier (243 / 1280)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 17 / 200) (u₀ := 0) (Lupper := 1 / 1000)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert sixth_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert sixth_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem seventh_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (51 / 320 : ℝ) (23 / 128))
    (hA : A ∈ Icc (73 / 240 : ℝ) (1 / 3))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (23 / 128)) ≤ (371 / 6702 : ℝ) := by
    calc
      _ ≤ (16 / (7 + 6 * multiplier (23 / 128)) - 1) / 6 :=
        selectorValue_le_vertex (by norm_num [multiplier])
      _ = _ := by norm_num [multiplier]
  exact positive_box_margins (T := 193 / 1000) (u₀ := 11 / 1000) (Lupper := 0)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert seventh_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert seventh_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem eighth_box_margins {q A gamma tau : ℝ}
    (hq : q ∈ Icc (23 / 128 : ℝ) (1 / 5))
    (hA : A ∈ Icc (73 / 240 : ℝ) (1 / 3))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  have hD : selectorValue A (multiplier (1 / 5)) ≤ (17 / 297 : ℝ) := by
    calc
      _ ≤ selectorValue (1 / 3) (multiplier (1 / 5)) :=
        selectorValue_le_upper hA.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
      _ = _ := by norm_num [selectorValue, multiplier]
  exact positive_box_margins (T := 161 / 1000) (u₀ := 0) (Lupper := 3 / 1000)
    (by norm_num) (by norm_num) hq
    (by norm_num) hA.1 hD hgamma htau hcap
    (by norm_num [multiplier]) (by norm_num [multiplier])
    (by norm_num) (by norm_num [multiplier, gapFloor, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num) (by norm_num [pairFloor, pairNumerator, denominator])
    (by norm_num)
    (by convert eighth_box_corners.1 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
    (by convert eighth_box_corners.2 using 1 <;>
      norm_num [multiplier, gapFloor, denominator])
private theorem closed_box_cover (q A : ℝ)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hA : A ∈ Icc (1 / 4 : ℝ) (1 / 3)) :
    (q ∈ Icc (19 / 160 : ℝ) (89 / 640 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (89 / 640 : ℝ) (191 / 1280 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ)) ∨
    (q ∈ Icc (191 / 1280 : ℝ) (51 / 320 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ)) ∨
    (q ∈ Icc (89 / 640 : ℝ) (51 / 320 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (19 / 160 : ℝ) (51 / 320 : ℝ) ∧
      A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ)) ∨
    (q ∈ Icc (51 / 320 : ℝ) (217 / 1280 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ)) ∨
    (q ∈ Icc (217 / 1280 : ℝ) (23 / 128 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ)) ∨
    (q ∈ Icc (51 / 320 : ℝ) (217 / 1280 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (217 / 1280 : ℝ) (23 / 128 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
      A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ)) ∨
    (q ∈ Icc (23 / 128 : ℝ) (473 / 2560 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (19 / 64 : ℝ)) ∨
    (q ∈ Icc (473 / 2560 : ℝ) (243 / 1280 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (19 / 64 : ℝ)) ∨
    (q ∈ Icc (23 / 128 : ℝ) (243 / 1280 : ℝ) ∧
      A ∈ Icc (19 / 64 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (243 / 1280 : ℝ) (1 / 5 : ℝ) ∧
      A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ)) ∨
    (q ∈ Icc (51 / 320 : ℝ) (23 / 128 : ℝ) ∧
      A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ)) ∨
    (q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
      A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ)) ∨
    (q ∈ Icc (19 / 160 : ℝ) (89 / 640 : ℝ) ∧
      A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ)) ∨
    (q ∈ Icc (89 / 640 : ℝ) (51 / 320 : ℝ) ∧
      A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ)) ∨
    (q ∈ Icc (51 / 320 : ℝ) (23 / 128 : ℝ) ∧
      A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ)) ∨
    (q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
      A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ)) := by
  rcases hq with ⟨hqlo, hqhi⟩
  rcases hA with ⟨hAlo, hAhi⟩
  rcases le_total A (11 / 40 : ℝ) with hsplit | hsplit
  · rcases le_total q (51 / 320 : ℝ) with hcut1 | hcut1
    · rcases le_total q (89 / 640 : ℝ) with hcut2 | hcut2
      · have hbox : q ∈ Icc (19 / 160 : ℝ) (89 / 640 : ℝ) ∧
            A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ) := by
          constructor <;> constructor <;> linarith
        exact Or.inr <|
          Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inl hbox
      · have hbox : q ∈ Icc (89 / 640 : ℝ) (51 / 320 : ℝ) ∧
            A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ) := by
          constructor <;> constructor <;> linarith
        exact Or.inr <|
          Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inr <|
                                          Or.inl hbox
    · rcases le_total q (23 / 128 : ℝ) with hcut3 | hcut3
      · have hbox : q ∈ Icc (51 / 320 : ℝ) (23 / 128 : ℝ) ∧
            A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ) := by
          constructor <;> constructor <;> linarith
        exact Or.inr <|
          Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inr <|
                                          Or.inr <|
                                            Or.inl hbox
      · have hbox : q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
            A ∈ Icc (1 / 4 : ℝ) (11 / 40 : ℝ) := by
          constructor <;> constructor <;> linarith
        exact Or.inr <|
          Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inr <|
                                          Or.inr <|
                                            Or.inr <|
                                              hbox
  · rcases le_total q (51 / 320 : ℝ) with hcut4 | hcut4
    · rcases le_total A (73 / 240 : ℝ) with hcut5 | hcut5
      · rcases le_total q (89 / 640 : ℝ) with hcut6 | hcut6
        · have hbox : q ∈ Icc (19 / 160 : ℝ) (89 / 640 : ℝ) ∧
              A ∈ Icc (11 / 40 : ℝ) (73 / 240 : ℝ) := by
            constructor <;> constructor <;> linarith
          exact Or.inl hbox
        · rcases le_total A (139 / 480 : ℝ) with hcut7 | hcut7
          · rcases le_total q (191 / 1280 : ℝ) with hcut8 | hcut8
            · have hbox : q ∈ Icc (89 / 640 : ℝ) (191 / 1280 : ℝ) ∧
                  A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inl hbox
            · have hbox : q ∈ Icc (191 / 1280 : ℝ) (51 / 320 : ℝ) ∧
                  A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inl hbox
          · have hbox : q ∈ Icc (89 / 640 : ℝ) (51 / 320 : ℝ) ∧
                A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ) := by
              constructor <;> constructor <;> linarith
            exact Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inl hbox
      · have hbox : q ∈ Icc (19 / 160 : ℝ) (51 / 320 : ℝ) ∧
            A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ) := by
          constructor <;> constructor <;> linarith
        exact Or.inr <|
          Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inl hbox
    · rcases le_total A (73 / 240 : ℝ) with hcut9 | hcut9
      · rcases le_total q (23 / 128 : ℝ) with hcut10 | hcut10
        · rcases le_total A (139 / 480 : ℝ) with hcut11 | hcut11
          · rcases le_total q (217 / 1280 : ℝ) with hcut12 | hcut12
            · have hbox : q ∈ Icc (51 / 320 : ℝ) (217 / 1280 : ℝ) ∧
                  A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inl hbox
            · have hbox : q ∈ Icc (217 / 1280 : ℝ) (23 / 128 : ℝ) ∧
                  A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inl hbox
          · rcases le_total q (217 / 1280 : ℝ) with hcut13 | hcut13
            · have hbox : q ∈ Icc (51 / 320 : ℝ) (217 / 1280 : ℝ) ∧
                  A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inl hbox
            · have hbox : q ∈ Icc (217 / 1280 : ℝ) (23 / 128 : ℝ) ∧
                  A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inl hbox
        · rcases le_total A (139 / 480 : ℝ) with hcut14 | hcut14
          · have hbox : q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
                A ∈ Icc (11 / 40 : ℝ) (139 / 480 : ℝ) := by
              constructor <;> constructor <;> linarith
            exact Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inl hbox
          · rcases le_total q (243 / 1280 : ℝ) with hcut15 | hcut15
            · rcases le_total A (19 / 64 : ℝ) with hcut16 | hcut16
              · rcases le_total q (473 / 2560 : ℝ) with hcut17 | hcut17
                · have hbox : q ∈ Icc (23 / 128 : ℝ) (473 / 2560 : ℝ) ∧
                      A ∈ Icc (139 / 480 : ℝ) (19 / 64 : ℝ) := by
                    constructor <;> constructor <;> linarith
                  exact Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inl hbox
                · have hbox : q ∈ Icc (473 / 2560 : ℝ) (243 / 1280 : ℝ) ∧
                      A ∈ Icc (139 / 480 : ℝ) (19 / 64 : ℝ) := by
                    constructor <;> constructor <;> linarith
                  exact Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inl hbox
              · have hbox : q ∈ Icc (23 / 128 : ℝ) (243 / 1280 : ℝ) ∧
                    A ∈ Icc (19 / 64 : ℝ) (73 / 240 : ℝ) := by
                  constructor <;> constructor <;> linarith
                exact Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inl hbox
            · have hbox : q ∈ Icc (243 / 1280 : ℝ) (1 / 5 : ℝ) ∧
                  A ∈ Icc (139 / 480 : ℝ) (73 / 240 : ℝ) := by
                constructor <;> constructor <;> linarith
              exact Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inl hbox
      · rcases le_total q (23 / 128 : ℝ) with hcut18 | hcut18
        · have hbox : q ∈ Icc (51 / 320 : ℝ) (23 / 128 : ℝ) ∧
              A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ) := by
            constructor <;> constructor <;> linarith
          exact Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inl hbox
        · have hbox : q ∈ Icc (23 / 128 : ℝ) (1 / 5 : ℝ) ∧
              A ∈ Icc (73 / 240 : ℝ) (1 / 3 : ℝ) := by
            constructor <;> constructor <;> linarith
          exact Or.inr <|
            Or.inr <|
              Or.inr <|
                Or.inr <|
                  Or.inr <|
                    Or.inr <|
                      Or.inr <|
                        Or.inr <|
                          Or.inr <|
                            Or.inr <|
                              Or.inr <|
                                Or.inr <|
                                  Or.inr <|
                                    Or.inr <|
                                      Or.inr <|
                                        Or.inl hbox
private theorem canonical_margins
    {q A gamma tau u v : ℝ}
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hA : A ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hgamma : gapFloor q < gamma) (htau : 0 < tau)
    (hcap : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma)
    (hhead : (multiplier q - 2 / 3) * (u ^ 2 + v ^ 2) ≤
      selectorValue A (multiplier q) - gamma)
    (hproduct : pairFloor q < u * v) :
    let zeta := max (pairFloor q) 0 / tau
    let Lzero := max (-2 * pairFloor q) 0 / 3
    0 < firstMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < secondMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < thirdMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fourthMargin A (multiplier q) (gapFloor q) tau zeta Lzero ∧
      0 < fifthMargin A (multiplier q) (gapFloor q) tau zeta Lzero := by
  rcases closed_box_cover q A hq hA with
    hbox | hbox | hbox | hbox | hbox |
    hbox | hbox | hbox | hbox | hbox |
    hbox | hbox | hbox | hbox | hbox |
    hbox | hbox | hbox | hbox | hbox
  · exact first_box_margins hbox.1 hbox.2 hgamma htau hcap
  · have hD : selectorValue A (multiplier (191 / 1280)) ≤
        selectorValue (139 / 480) (multiplier (191 / 1280)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · have hD : selectorValue A (multiplier (51 / 320)) ≤
        selectorValue (139 / 480) (multiplier (51 / 320)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · exact second_box_margins hbox.1 hbox.2 hgamma htau hcap
  · exact third_box_margins hbox.1 hbox.2 hgamma htau hcap
  · have hD : selectorValue A (multiplier (217 / 1280)) ≤
        selectorValue (139 / 480) (multiplier (217 / 1280)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · have hD : selectorValue A (multiplier (23 / 128)) ≤
        selectorValue (139 / 480) (multiplier (23 / 128)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · exact fourth_box_margins hbox.1 hbox.2 hgamma htau hcap
  · exact fifth_box_margins hbox.1 hbox.2 hgamma htau hcap
  · have hD : selectorValue A (multiplier (1 / 5)) ≤
        selectorValue (139 / 480) (multiplier (1 / 5)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
  · have hD : selectorValue A (multiplier (473 / 2560)) ≤
        selectorValue (19 / 64) (multiplier (473 / 2560)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
  · have hD : selectorValue A (multiplier (243 / 1280)) ≤
        selectorValue (19 / 64) (multiplier (243 / 1280)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
  · exact sixth_box_margins hbox.1 hbox.2 hgamma htau hcap
  · have hD : selectorValue A (multiplier (1 / 5)) ≤
        selectorValue (73 / 240) (multiplier (1 / 5)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
  · exact seventh_box_margins hbox.1 hbox.2 hgamma htau hcap
  · exact eighth_box_margins hbox.1 hbox.2 hgamma htau hcap
  · have hD : selectorValue A (multiplier (89 / 640)) ≤
        selectorValue (11 / 40) (multiplier (89 / 640)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · have hD : selectorValue A (multiplier (51 / 320)) ≤
        selectorValue (11 / 40) (multiplier (51 / 320)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| head_square_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma hhead hproduct
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, pairFloor,
        pairNumerator, denominator])
  · have hD : selectorValue A (multiplier (23 / 128)) ≤
        selectorValue (11 / 40) (multiplier (23 / 128)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
  · have hD : selectorValue A (multiplier (1 / 5)) ≤
        selectorValue (11 / 40) (multiplier (1 / 5)) :=
        selectorValue_le_upper hbox.2.2 (by norm_num [multiplier])
          (by norm_num [multiplier])
    exact False.elim <| selector_leaf_impossible
      (by norm_num) (by norm_num) hbox.1 hD hgamma htau hcap
      (by norm_num [multiplier])
      (by norm_num [selectorValue, multiplier, gapFloor, denominator])
theorem nonpositive_star_impossible
    (q A gamma tau u v a f L beta : ℝ)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hA : A ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hgamma : gapFloor q < gamma)
    (htau : 0 < tau) (htauA : tau ≤ A)
    (hselector : (multiplier q - 2 / 3) * tau ^ 2 ≤
      selectorValue A (multiplier q) - gamma)
    (hhead : (multiplier q - 2 / 3) * (u ^ 2 + v ^ 2) ≤
      selectorValue A (multiplier q) - gamma)
    (hu : 0 < u) (hv : 0 < v) (hvA : v < A) (hvtau : v ≤ tau)
    (hproduct : pairFloor q < u * v)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hw : a + u + f ≤ tau)
    (hL : L ≤ surplusCap q u v)
    (hbeta : beta ∈ Icc (-multiplier q) 0)
    (hinsertion : ((A * (3 * A + u - 1) + L) / 2 + A * f) * beta ≥
      (A - a) * (gamma + multiplier q * (a + u + f)) - A * f - L) : False := by
  have hApos : 0 < A := by linarith only [hA.1]
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hell : multiplier q ∈ Icc (9 / 11 : ℝ) 1 := ⟨
    E2PrivateCurvature.multiplier_ge_nine_elevenths
      ⟨hq0, hq.2⟩,
    by
      unfold multiplier
      apply (div_le_iff₀ (by linarith only [hq0])).mpr
      linarith only [hq0]⟩
  have hg : 0 < gapFloor q := by
    unfold gapFloor
    exact div_pos (mul_pos (by linarith only [hq.1])
      (by linarith only [hq.1]))
      (mul_pos (by norm_num) (denominator_pos hq0))
  have hcanonical := canonical_margins hq hA hgamma htau hselector hhead hproduct
  have hcoupled := MiddleSaturatedPrivateStarsCoupling.all_margins_ge_canonical
    A (multiplier q) (gapFloor q) tau u v (pairFloor q) (surplusCap q u v)
    hApos hu hv hvA hvtau htau hell hg hproduct
    (by unfold surplusCap; exact le_refl _)
  dsimp only at hcanonical hcoupled
  rcases hcanonical with ⟨hc1, hc2, hc3, hc4, hc5⟩
  rcases hcoupled with ⟨hk1, hk2, hk3, hk4, hk5⟩
  exact nonpositive_star_impossible_of_margins
    A (multiplier q) (gapFloor q) gamma tau u a f L (surplusCap q u v) beta
    hApos hu ha hf hw htauA
    ⟨by linarith only [hell.1], hell.2⟩ hgamma.le hL hbeta
    (lt_of_lt_of_le hc1 hk1) (lt_of_lt_of_le hc2 hk2)
    (lt_of_lt_of_le hc3 hk3) (lt_of_lt_of_le hc4 hk4)
    (lt_of_lt_of_le hc5 hk5) hinsertion
end Erdos1017.MiddleSaturatedPrivateStarsScalar
end
end
-- SelectedMiddleSaturatedPrivateStarsPositive
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.MiddleSaturatedPrivateRadiusGap
open LowerE2Scalar
private theorem selector_radius_gap (q A gamma : ℝ)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hgamma : gapFloor q < gamma) :
    (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 <
      gamma + (multiplier q - 2 / 3) * A ^ 2 := by
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hden := denominator_pos hq0
  have hplus : 0 < 2 + q := by linarith only [hq0]
  by_cases hcut : q ≤ 3 / 20
  · have hell : (6 / 7 : ℝ) ≤ multiplier q := by
      unfold multiplier
      apply (le_div_iff₀ hplus).mpr
      linarith only [hcut]
    have hg : (3 / 80 : ℝ) ≤ gapFloor q := by
      unfold gapFloor
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).mpr
      unfold denominator
      nlinarith only [hq.1, sq_nonneg (q - 19 / 160)]
    have hpay := mul_nonneg (sub_nonneg.mpr hell) (sq_nonneg A)
    have hquad : (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 -
        (multiplier q - 2 / 3) * A ^ 2 ≤ 19 / 558 := by
      nlinarith only [hpay, sq_nonneg (A - 28 / 93)]
    linarith only [hquad, hg, hgamma]
  · have hell : (9 / 11 : ℝ) ≤ multiplier q := by
      unfold multiplier
      apply (le_div_iff₀ hplus).mpr
      linarith only [hq.2]
    have hg : (1 / 24 : ℝ) ≤ gapFloor q := by
      unfold gapFloor
      apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).mpr
      unfold denominator
      nlinarith only [lt_of_not_ge hcut, sq_nonneg (q - 3 / 20)]
    have hpay := mul_nonneg (sub_nonneg.mpr hell) (sq_nonneg A)
    have hquad : (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 -
        (multiplier q - 2 / 3) * A ^ 2 ≤ 35 / 846 := by
      nlinarith only [hpay, sq_nonneg (A - 44 / 141)]
    linarith only [hquad, hg, hgamma]
private theorem radius_lt_peak (q A gamma T : ℝ)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hA : 0 < A) (hT : 0 ≤ T)
    (hgamma : gapFloor q < gamma)
    (hTcap : (multiplier q - 2 / 3) * T ^ 2 =
      (-1 + 8 * A - (7 + 6 * multiplier q) * A ^ 2) / 6 - gamma) :
    T < A := by
  have hgap := selector_radius_gap q A gamma hq hgamma
  have hq0 : 0 ≤ q := by linarith only [hq.1]
  have hell : (9 / 11 : ℝ) ≤ multiplier q := by
    unfold multiplier
    apply (le_div_iff₀ (by linarith only [hq0] : 0 < 2 + q)).mpr
    linarith only [hq.2]
  have hcoef : 0 ≤ multiplier q - 2 / 3 := by linarith only [hell]
  by_contra hn
  have hsq : A ^ 2 ≤ T ^ 2 := by nlinarith only [hA, hT, le_of_not_gt hn]
  have hmul := mul_le_mul_of_nonneg_left hsq hcoef
  linarith only [hgap, hTcap, hmul]
end Erdos1017.MiddleSaturatedPrivateRadiusGap
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
theorem PrivatePhysicalPrimal.ae_middle_highRegion_star_pos_of_radius
    {i p u : S.I} {d c q : ℝ} (P : S.PrivatePhysicalPrimal i p c)
    (hip : i ≠ p) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair p u)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : -m = LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (T : ℝ) (hT : 0 ≤ T) (hTA : T < S.originalAtomMass i)
    (hTcap : (-m - 2 / 3) * T ^ 2 =
      (-1 + 8 * S.originalAtomMass i -
        (7 + 6 * (-m)) * (S.originalAtomMass i) ^ 2) / 6 -
          (2 * (c - m * d) + m)) :
    ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p →
      0 < S.rootChargeRow i x := by
  let A := S.originalAtomMass i
  let b := S.originalAtomMass p
  let v := S.originalAtomMass u
  let gamma := 2 * (c - m * d) + m
  let ell := LowerE2Scalar.multiplier q
  let D := MiddleSaturatedPrivateStarsScalar.selectorValue A ell
  have hell : 2 / 3 < -m := by
    rw [hm]
    have hq0 : 0 ≤ q := by linarith only [hq.1]
    have hlow := E2PrivateCurvature.multiplier_ge_nine_elevenths
      (show q ∈ Icc (0 : ℝ) (1 / 5) from ⟨hq0, hq.2⟩)
    linarith only [hlow]
  have hellUpper : -m < 1 := by
    rw [hm]
    unfold LowerE2Scalar.multiplier
    apply (div_lt_iff₀ (by linarith only [hq.1] : 0 < 2 + q)).mpr
    linarith only [hq.1]
  have hnonlow := hhigh.mono (fun _ hh hl =>
    Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hh hl)
  have hhead0 := S.middleSaturatedPrivate_pair_square_sharp_budget i p u
    hip hiu hpair hW hd hgap hpeak hnonlow hA hell.le
  have hhead : (ell - 2 / 3) * (b ^ 2 + v ^ 2) ≤ D - gamma := by
    change gamma + (-m - 2 / 3) * (b ^ 2 + v ^ 2) ≤
      (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 at hhead0
    dsimp only [D, MiddleSaturatedPrivateStarsScalar.selectorValue, ell]
    rw [← hm]
    linarith only [hhead0]
  have hselector : (ell - 2 / 3) * T ^ 2 ≤ D - gamma := by
    change (-m - 2 / 3) * T ^ 2 =
      (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 - gamma at hTcap
    dsimp only [D, MiddleSaturatedPrivateStarsScalar.selectorValue, ell]
    rw [← hm]
    exact hTcap.le
  have hbpos : 0 < b := by
    dsimp only [b, originalAtomMass]
    exact ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne' (measure_ne_top μ _)
  have hvpos : 0 < v := by
    dsimp only [v, originalAtomMass]
    exact ENNReal.toReal_pos (S.hfibers u.val u.property).2.1.ne' (measure_ne_top μ _)
  have hcoef : 0 < ell - 2 / 3 := by
    change 0 < LowerE2Scalar.multiplier q - 2 / 3
    rw [← hm]
    linarith only [hell]
  have hTpos : 0 < T := by
    have hpos : 0 < b ^ 2 + v ^ 2 := by nlinarith only [hbpos, hvpos]
    have hmul := mul_pos hcoef hpos
    have hTcap' : (ell - 2 / 3) * T ^ 2 = D - gamma := by
      change (-m - 2 / 3) * T ^ 2 =
        (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 - gamma at hTcap
      dsimp only [D, MiddleSaturatedPrivateStarsScalar.selectorValue, ell]
      rw [← hm]
      exact hTcap
    have hT2 : 0 < T ^ 2 := by
      have hbound : 0 < (ell - 2 / 3) * T ^ 2 := by
        rw [hTcap']
        linarith only [hhead, hmul]
      exact (mul_pos_iff_of_pos_left hcoef).mp hbound
    nlinarith only [hT, hT2]
  have hvtau : v ≤ T := by
    have hTcap' : (ell - 2 / 3) * T ^ 2 = D - gamma := by
      change (-m - 2 / 3) * T ^ 2 =
        (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6 - gamma at hTcap
      dsimp only [D, MiddleSaturatedPrivateStarsScalar.selectorValue, ell]
      rw [← hm]
      exact hTcap
    have hsq : b ^ 2 + v ^ 2 ≤ T ^ 2 := by
      apply le_of_mul_le_mul_left _ hcoef
      rw [hTcap']
      exact hhead
    nlinarith only [hsq, sq_nonneg b, hvpos, hT]
  have hproduct := (P.rootExcess_lt_pair_floor_reserve u hW hd hgap
    hellUpper hhigh hpair (by linarith only [hq.1]) hdq hvalue).2
  have hcap := S.ae_middleSaturatedPrivate_forbidden_radius i p hW hd hgap
    hpeak hnonlow hA hell T hT hTA hTcap
  have hfailed := P.ae_failed_insertion_highRegion hW hd hgap hellUpper hhigh hprivate
  have hbeta := S.ae_rootChargeRow_ge i hW hd hgap (by linarith only [hell])
  filter_upwards [hcap, hfailed, hbeta] with x hxcap hxfailed hxlower hxK
  by_contra hn
  have hbetale : S.rootChargeRow i x ≤ 0 := le_of_not_gt hn
  have hf : 0 ≤ μ.real (S.diffuseExtraHole p x) := measureReal_nonneg
  have hL : P.rootExcess ≤
      MiddleSaturatedPrivateStarsScalar.surplusCap q b v := by
    change P.rootExcess ≤
      2 * (μ.real {x | S.ρ x = p.val} * μ.real {x | S.ρ x = u.val} -
        LowerE2Scalar.pairFloor q) / 3
    linarith only [hproduct.2]
  have hbetabox : S.rootChargeRow i x ∈ Icc (-ell) 0 := by
    constructor
    · dsimp only [ell]
      rw [← hm]
      simpa only [neg_neg] using hxlower
    · exact hbetale
  have hins : ((A * (3 * A + b - 1) + P.rootExcess) / 2 +
      A * μ.real (S.diffuseExtraHole p x)) * S.rootChargeRow i x ≥
      (A - 0) * (gamma + ell * (0 + b + μ.real (S.diffuseExtraHole p x))) -
        A * μ.real (S.diffuseExtraHole p x) - P.rootExcess := by
    have h := hxfailed hxK
    simpa only [A, b, gamma, ell, originalAtomMass, ← hm, zero_add,
      sub_zero] using h
  exact MiddleSaturatedPrivateStarsScalar.nonpositive_star_impossible q A gamma T b v
    0 (μ.real (S.diffuseExtraHole p x)) P.rootExcess (S.rootChargeRow i x)
    hq hA hgamma hTpos hTA.le hselector hhead hbpos hvpos
    (by linarith only [hvtau, hTA]) hvtau hproduct.1 (by norm_num) hf
    (by simpa only [b, originalAtomMass, zero_add] using hxcap hxK) hL hbetabox hins
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
omit [BorelSpace Ω] in
private theorem middle_saturated_private_peak_high
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H := by
  obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have heq : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  rcases hside with hH | hN
  · exact hH
  · let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hP : MeasurableSet P := (S.hfibers p.val p.property).1
    have hprob : 0 < (μ.restrict I).prod (μ.restrict P) Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hi : 0 < μ I := (S.hfibers i.val i.property).2.1
      have hp : 0 < μ P := (S.hfibers p.val p.property).2.1
      simpa only [Measure.restrict_apply_univ, show (⊥ : ENNReal) = 0 from rfl] using
        (mul_ne_zero hi.ne' hp.ne').bot_lt
    have hneutral := S.neutral_atom_adjacency i hW hd hgap hN
    have hboth : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict P), False := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hprivate,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hneutral,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with z hp hn hi hj
      have hzero := hp hi
      have hone := hn hi
      have hpi : S.ρ z.2 = p.val := hj
      have hneq : S.ρ z.2 ≠ i.val := by
        intro he
        exact hip (Subtype.ext (he.symm.trans hpi))
      simp only [hpi, or_true, ite_true] at hzero
      simp only [hneq, ite_false] at hone
      exact zero_ne_one (hzero.symm.trans hone)
    have hzero : (μ.restrict I).prod (μ.restrict P) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, ofPred_true] using hboth
    exact False.elim ((ne_of_gt hprob) hzero)
theorem ae_middle_highRegion_star_pos
    (S : SelectedHighLowStructure W m) (i p u : S.I)
    (hip : i ≠ p) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair p u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hq : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hm : -m = LowerE2Scalar.multiplier q)
    (hgamma : LowerE2Scalar.gapFloor q < 2 * (c - m * d) + m)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3))
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ S.middleSaturatedPrivateHighRegion i p →
      0 < S.rootChargeRow i x := by
  let A := S.originalAtomMass i
  let gamma := 2 * (c - m * d) + m
  let D := (-1 + 8 * A - (7 + 6 * (-m)) * A ^ 2) / 6
  let coeff := -m - 2 / 3
  have hell : 2 / 3 < -m := by
    rw [hm]
    have hq0 : 0 ≤ q := by linarith only [hq.1]
    have hlow := E2PrivateCurvature.multiplier_ge_nine_elevenths
      (show q ∈ Icc (0 : ℝ) (1 / 5) from ⟨hq0, hq.2⟩)
    linarith only [hlow]
  have hcoef : 0 < coeff := by dsimp only [coeff]; linarith only [hell]
  have hnonlow := hhigh.mono (fun _ hh hl =>
    Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hh hl)
  have hhead := S.middleSaturatedPrivate_pair_square_sharp_budget i p u
    hip hiu hpair hW hd hgap hpeak hnonlow hA hell.le
  have hmass : 0 ≤ S.originalAtomMass p ^ 2 + S.originalAtomMass u ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hD : 0 ≤ D - gamma := by
    have hmul := mul_nonneg hcoef.le hmass
    change gamma + coeff * (S.originalAtomMass p ^ 2 +
      S.originalAtomMass u ^ 2) ≤ D at hhead
    linarith only [hhead, hmul]
  let T := Real.sqrt ((D - gamma) / coeff)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hTsq : T ^ 2 = (D - gamma) / coeff :=
    Real.sq_sqrt (div_nonneg hD hcoef.le)
  have hTcap : coeff * T ^ 2 = D - gamma := by
    rw [hTsq, mul_div_cancel₀ _ hcoef.ne']
  have hTA : T < A := by
    apply MiddleSaturatedPrivateRadiusGap.radius_lt_peak q A gamma T hq
      (by dsimp only [A]; linarith only [hA.1]) hT hgamma
    simpa only [coeff, D, A, gamma, ← hm] using hTcap
  let P := Classical.choice (S.exists_private_physical_primal i p hip hW hd hgap hprivate)
  exact P.ae_middle_highRegion_star_pos_of_radius hip hiu hpair hW hd hgap
    hq hdq hvalue hm hgamma hpeak hhigh hA hprivate T hT hTA
    (by simpa only [coeff, D, A, gamma] using hTcap)
theorem ae_middle_saturated_private_star_pos
    (S : SelectedHighLowStructure W m) (i p u : S.I)
    (hip : i ≠ p) (hiu : i ≠ u) (hpair : S.IsSaturatedAtomPair p u)
    {d c q : ℝ} (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hqmid : q ∈ Icc (19 / 160 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
      S.rootNeighborhood p), 0 < S.rootChargeRow i x := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) :=
    ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) :=
    hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, _, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hhigh := S.middle_saturated_private_peak_high i p hip hW hd hgap
    hpeak hprivate
  have hquarter := S.middle_e2_high_common_peak_quarter i hW
    ⟨hq.1.le, hq.2.le⟩ hdq hgap hglobal hpeak hhigh
  have hsector := S.private_peak_large_sector i p hip hW hq hdq hvalue
    hderiv hgap hglobal hpeak hprivate
  have hthird : S.originalAtomMass i ≤ 1 / 3 := by
    have hb : 0 ≤ μ.real {x | S.ρ x = p.val} := measureReal_nonneg
    change 3 * S.originalAtomMass i + μ.real {x | S.ρ x = p.val} ≤ 1 at hsector
    linarith only [hsector, hb]
  have hA : S.originalAtomMass i ∈ Icc (1 / 4 : ℝ) (1 / 3) :=
    ⟨hquarter.le, hthird⟩
  have hstars := S.ae_middle_highRegion_star_pos i p u hip hiu hpair
    hW hd hgap hqmid hdq hvalue hneg hgamma hpeak hhigh hA hprivate
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
    S.rootNeighborhood p
  have hK : MeasurableSet K := ((S.hfibers i.val i.property).1.union
    (S.hfibers p.val p.property).1).compl.diff (S.measurableSet_rootNeighborhood p)
  filter_upwards [S.ae_private_hole_high i p hip hW hd hgap hhigh hprivate,
    ae_restrict_mem hK, ae_restrict_of_ae hstars] with x hxH hxK hxPos
  exact hxPos ⟨hxH, hxK⟩
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedMiddleSaturatedPrivateExclusion
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c q : ℝ}
private theorem saturated_private_peak_high (S : SelectedHighLowStructure W m)
    (i u : S.I) (hiu : i ≠ u) (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = u.val then 0 else 1) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H := by
  obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have heq : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  rcases hside with hH | hN
  · exact hH
  · let I := {x | S.ρ x = i.val}
    let U := {x | S.ρ x = u.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hU : MeasurableSet U := (S.hfibers u.val u.property).1
    have hprob : 0 < (μ.restrict I).prod (μ.restrict U) Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hi : 0 < μ I := (S.hfibers i.val i.property).2.1
      have hu : 0 < μ U := (S.hfibers u.val u.property).2.1
      simpa only [Measure.restrict_apply_univ, show (⊥ : ENNReal) = 0 from rfl] using
        (mul_ne_zero hi.ne' hu.ne').bot_lt
    have hneutral := S.neutral_atom_adjacency i hW hd hgap hN
    have hboth : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict U), False := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) hprivate,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) hneutral,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hU)] with z hp hn hi hu
      have hzero := hp hi
      have hone := hn hi
      have hzu : S.ρ z.2 = u.val := hu
      have hne : S.ρ z.2 ≠ i.val := fun h => hiu (Subtype.ext (h.symm.trans hzu))
      simp only [hzu, or_true, ite_true] at hzero
      simp only [hne, ite_false] at hone
      exact zero_ne_one (hzero.symm.trans hone)
    have hzero : (μ.restrict I).prod (μ.restrict U) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, ofPred_true] using hboth
    exact False.elim ((ne_of_gt hprob) hzero)
private theorem saturated_private_exposure_of_positive_stars
    (S : SelectedHighLowStructure W m) (i u : S.I) (hiu : i ≠ u)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = u.val then 0 else 1)
    (hstars : ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
      S.rootNeighborhood u), 0 < S.rootChargeRow i x) :
    (-m) * μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
      S.rootNeighborhood u) <
      ∫ x in (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
        S.rootNeighborhood u), (i.val : Ω → ℝ) x ∂μ := by
  let K := ({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u
  have hK : MeasurableSet K := ((S.hfibers i.val i.property).1.union
    (S.hfibers u.val u.property).1).compl.diff (S.measurableSet_rootNeighborhood u)
  have hk : 0 < μ K := S.private_hole_measure_pos i u hiu hW hd hgap hprivate
  have hrows : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      chargeKernel W x =ᵐ[μ]
        fun y => i.val y + m * (if 0 < i.val y then 1 else 0) :=
    (S.hfibers i.val i.property).2.2.2.rows.mono (fun _ hx => hx.2.2)
  have hpair : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      PhysicalRepresentative.charge W m z.1 z.2 = S.rootChargeRow i z.2 ∧
      PhysicalRepresentative.charge W m z.1 z.2 = chargeKernel W z.1 z.2 := by
    filter_upwards [S.ae_root_charge i hW hd hgap,
      PhysicalRepresentative.charge_ae_eq W m (hW.strict_gap_structure hd hgap).strict_support]
      with z hr hy hi
    exact ⟨hr hi, hy⟩
  obtain ⟨x, hx, hrow, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne'
    (hrows.and (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)))
  have hshift : ∀ᵐ y ∂μ, S.rootChargeRow i y =
      i.val y + m * (if 0 < i.val y then 1 else 0) := by
    filter_upwards [hrow, hsection] with y hy hp
    exact (hp hx).1.symm.trans ((hp hx).2.trans hy)
  have hgt : ∀ᵐ x ∂μ.restrict K, -m < i.val x := by
    filter_upwards [hstars, ae_restrict_mem hK, ae_restrict_of_ae hshift,
      ae_restrict_of_ae (S.ae_private_rootNeighborhood_iff i u hW hd hgap hprivate),
      ae_restrict_of_ae (S.ae_rootNeighborhood_iff i)] with x hc hx hr hN hpos
    have hni : S.ρ x ≠ i.val := fun he => hx.1 (Or.inl he)
    have hnu : S.ρ x ≠ u.val := fun he => hx.1 (Or.inr he)
    have hi : 0 < i.val x := hpos.mp (hN.mpr ⟨hni, hnu⟩)
    rw [ite_eq_left hi, mul_one] at hr
    linarith only [hc, hr]
  have hi : Integrable (fun x => (i.val : Ω → ℝ) x) (μ.restrict K) :=
    ((Lp.memLp i.val).integrable (by norm_num)).restrict
  have hpositive : 0 < ∫ x in K, (i.val x - (-m)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hgt.mono (fun _ hx => sub_nonneg.mpr hx.le)) (hi.sub (integrable_const _))]
    have hs : Function.support (fun x => i.val x - (-m)) =ᵐ[μ.restrict K] Set.univ := by
      filter_upwards [hgt] with x hx

      simp only [Function.mem_support, mem_univ, iff_true]
      exact (sub_pos.mpr hx).ne'
    rw [measure_congr hs]
    simpa only [Measure.restrict_apply_univ] using hk
  rw [integral_sub hi (integrable_const _), integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul] at hpositive
  change (-m) * μ.real K < ∫ x in K, (i.val : Ω → ℝ) x ∂μ
  linarith only [hpositive]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_middle_saturated_private_of_positive_stars
    (S : SelectedHighLowStructure W m) (u v i : S.I)
    (hpair : S.IsSaturatedAtomPair u v) (hiu : i ≠ u) (hiv : i ≠ v)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = u.val then 0 else 1)
    (hstars : ∀ᵐ x ∂μ.restrict (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
      S.rootNeighborhood u), 0 < S.rootChargeRow i x) : False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hq5 : q ∈ Ioc (0 : ℝ) (1 / 5) := ⟨by linarith [hq.1], hq.2.le⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  obtain ⟨hm, hell, hgamma⟩ :=
    hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal
  have hneg : -m = LowerE2Scalar.multiplier q := by rw [hm]; ring
  have hmrange := MiddleE2Parameter.multiplier_mem hq
  have hhigh := S.saturated_private_peak_high i u hiu hW hd hgap hpeak hprivate
  have hA := S.middle_e2_high_common_peak_quarter i hW ⟨hq.1.le, hq.2.le⟩
    hdq hgap hglobal hpeak hhigh
  have hsector := S.private_peak_large_sector i u hiu hW hq hdq hvalue hderiv hgap hglobal
    hpeak hprivate
  have hthird : S.originalAtomMass i ≤ 1 / 3 := by
    have hb : 0 ≤ μ.real {x | S.ρ x = u.val} := measureReal_nonneg
    change 3 * S.originalAtomMass i + μ.real {x | S.ρ x = u.val} ≤ 1 at hsector
    linarith only [hsector, hb]
  have hnoui : ¬S.IsSaturatedAtomPair u i := by
    intro h
    rcases hpair.unique h hW hd hgap hell.2 with he | he
    · exact hiv he.2.symm
    · exact hiu he.1.symm
  have hnovi : ¬S.IsSaturatedAtomPair v i := by
    intro h
    rcases hpair.unique h hW hd hgap hell.2 with he | he
    · exact hpair.1 he.1
    · exact hiu he.1.symm
  obtain ⟨κ, hmκ, hκ1, hscore⟩ := S.middle_saturated_private_score u v i hpair hiu hiv
    hnoui hnovi hW hd hgap hell.2 hprivate (hstars.mono (fun _ hx => hx.le))
  have hk := S.private_hole_measure_pos i u hiu hW hd hgap hprivate
  have hk0 : 0 < μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \
      S.rootNeighborhood u) := ENNReal.toReal_pos hk.ne' (measure_ne_top μ _)
  have hE := S.saturated_private_exposure_of_positive_stars i u hiu hW hd hgap hprivate hstars
  have hC := E2PrivateCurvature.curvature_pos_lt_six ⟨hq5.1.le, hq5.2⟩
  have hcurv := (hW.e2_contact_curvature hq5 hdq hgap hglobal).2
  have hschur := S.private_curvature_covariance_scaled i u hiu hW hd hgap hprivate hC.1
    (by linarith only [hell.1]) hcurv hk hE
  have hν : 0 < 2 * (c - m * d) := (hW.strict_gap_structure hd hgap).stationary_pos
  have hsmall : -m < 2 * E2PrivateCurvature.curvature q *
      μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u) *
        (μ.real {x | S.ρ x = i.val} +
          μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u)) := by
    have hterm := mul_nonneg (show 0 ≤ (-m) * E2PrivateCurvature.curvature q from
      mul_nonneg (by linarith only [hell.1]) hC.1.le)
      (sq_nonneg (μ.real {x | S.ρ x = i.val} + μ.real {x | S.ρ x = u.val} +
        μ.real (({x | S.ρ x = i.val} ∪ {x | S.ρ x = u.val})ᶜ \ S.rootNeighborhood u) -
          (1 - 2 * d)))
    apply (mul_lt_mul_iff_of_pos_right hν).mp
    nlinarith only [hschur, hterm]
  have hrow := S.stationary_row_le_neighborhood hW hd hgap u
  have hdeg := (S.private_wholeRowDegrees_sector i u hiu hW hd hgap hprivate).2
  have hcap := MiddleSaturatedPrivateScalar.score_cap hq5
  have hrm := MiddleE2PrivateScalar.row_margin hq
  rw [← hneg] at hrm hcap
  exact MiddleSaturatedPrivateScalar.saturated_private_false hA hthird measureReal_nonneg hk0
    hdeg (by linarith only [hell.2]) (by linarith only [hmrange.1, hneg]) hgamma hrow
    (by linarith only [hrm]) (by linarith only [hcap]) hmκ hκ1 hscore hC.1 hC.2 hsmall
theorem no_middle_saturated_private_contact
    (S : SelectedHighLowStructure W m) (u v i : S.I)
    (hpair : S.IsSaturatedAtomPair u v) (hiu : i ≠ u) (hiv : i ≠ v)
    (hW : FullStationaryClass d c W m)
    (hq : q ∈ Ioo (1 / 10 : ℝ) (1 / 5))
    (hdq : d = (1 - LowerE2Scalar.missingMass q) / 2)
    (hvalue : benchmark d = Benchmark.twoHeadValue ((q + 2) / 3))
    (hderiv : HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d)
    (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 = if S.ρ z.2 = i.val ∨ S.ρ z.2 = u.val then 0 else 1) :
    False := by
  have hq' : q ∈ Ioc (0 : ℝ) (2 / 9) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2) := hdq ▸ LowerE2Scalar.contact_density_mem hq'
  have hell := (hW.e2_general_contact_parameters hq' hdq hvalue hderiv hgap hglobal).2.1.2
  have hcut : 19 / 160 < q := by
    by_contra hn
    obtain ⟨j, hij⟩ := (S.middle_e2_common_peak_universal_cutoff i hW
      ⟨hq.1.le, le_of_not_gt hn⟩ hdq hvalue hderiv hgap hglobal hpeak).1
    rcases hpair.unique hij hW hd hgap hell with he | he
    · exact hiu he.1.symm
    · exact hiv he.2.symm
  have hstars := S.ae_middle_saturated_private_star_pos i u v hiu hiv hpair hW hq
    ⟨hcut.le, hq.2.le⟩ hdq hvalue hderiv hgap hglobal hpeak hprivate
  exact S.no_middle_saturated_private_of_positive_stars u v i hpair hiu hiv hW hq hdq
    hvalue hderiv hgap hglobal hpeak hprivate hstars
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
