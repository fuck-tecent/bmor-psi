import Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
import Conjectures.Tfc.Tf039.CriticalProfileStrongLimits
import Conjectures.Tfc.Tf039.P2MassInteractionStrictness
import Conjectures.Tfc.Tf039.TF039FullM1CaptureBridge20261016
import Conjectures.Tfc.Tf039.TF039RoughFiniteAlpha20261016
import Conjectures.Tfc.Tf039.TF039RoughFinitePartChord20261016
import Conjectures.Tfc.Tf039.TF039RoughReconstruction20261016
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Support

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
The strict midpoint ball-pair defect for arbitrary measurable positive height
slopes. The positive-measure set is obtained through the support of the
pushforward of the actual height measure. Neither endpoint slope is assumed
continuous or uniformly bounded away from zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.TF039RoughStrictDefect20261016

private abbrev PairData := (ℝ × ℝ) × (ℝ × ℝ)

private def affineInput (a : ℝ × ℝ) (t : ℝ) : ℝ :=
  (1 - t) * a.1 + t * a.2

private def scaledBallPair (N : ℕ) (a b d : ℝ) : ℝ :=
  P2Mass.ballPairInteraction N (P2Mass.ballRadius N a / d)
    (P2Mass.ballRadius N b / d)

private def lensMap (N : ℕ) (p : PairData) (q : ℝ × ℝ) : ℝ × ℝ :=
  (P2Mass.ballRadius N (affineInput p.1 q.1) / q.2,
    P2Mass.ballRadius N (affineInput p.2 q.1) / q.2)

private def dataDefect (N : ℕ) (p : PairData) (d : ℝ) : ℝ :=
  (1 - (1 : ℝ) / 2) * scaledBallPair N p.1.1 p.2.1 d +
    ((1 : ℝ) / 2) * scaledBallPair N p.1.2 p.2.2 d -
    scaledBallPair N (affineInput p.1 (1 / 2))
      (affineInput p.2 (1 / 2)) d

def midpointBallPairDefect (N : ℕ) (k₀ k₁ : ℝ → ℝ)
    (d : ℝ) (st : ℝ × ℝ) : ℝ :=
  (1 - (1 : ℝ) / 2) * P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N (k₀ st.1) / d)
      (P2Mass.ballRadius N (k₀ st.2) / d) +
    ((1 : ℝ) / 2) * P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N (k₁ st.1) / d)
      (P2Mass.ballRadius N (k₁ st.2) / d) -
    P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N
        ((1 - (1 : ℝ) / 2) * k₀ st.1 + ((1 : ℝ) / 2) * k₁ st.1) / d)
      (P2Mass.ballRadius N
        ((1 - (1 : ℝ) / 2) * k₀ st.2 + ((1 : ℝ) / 2) * k₁ st.2) / d)

private theorem midpointDefect_eq_dataDefect (N : ℕ) (k₀ k₁ : ℝ → ℝ)
    (d : ℝ) (st : ℝ × ℝ) :
    midpointBallPairDefect N k₀ k₁ d st =
      dataDefect N ((k₀ st.1, k₁ st.1), (k₀ st.2, k₁ st.2)) d := rfl

private theorem radiusDiv_continuousAt {X : Type*} [TopologicalSpace X]
    {N : ℕ} {a d : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hd : ContinuousAt d x)
    (hapos : 0 < a x) (hdpos : 0 < d x) :
    ContinuousAt (fun y => P2Mass.ballRadius N (a y) / d y) x := by
  have hr : ContinuousAt (fun y => P2Mass.ballRadius N (a y)) x := by
    change ContinuousAt
      (fun y => (P2Mass.unitBallMass N * a y) ^ (-((N : ℝ)⁻¹))) x
    exact (continuousAt_const.mul ha).rpow_const
      (Or.inl (mul_pos (P2Mass.unitBallMass_pos N) hapos).ne')
  exact hr.div hd hdpos.ne'

private theorem scaledBallPair_continuousAt {X : Type*} [TopologicalSpace X]
    {N : ℕ} (hN : 1 ≤ N) {a b d : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hd : ContinuousAt d x)
    (hapos : 0 < a x) (hbpos : 0 < b x) (hdpos : 0 < d x) :
    ContinuousAt (fun y => scaledBallPair N (a y) (b y) (d y)) x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hR := radiusDiv_continuousAt (N := n + 1) ha hd hapos hdpos
  have hr := radiusDiv_continuousAt (N := n + 1) hb hd hbpos hdpos
  have hpair : ContinuousAt
      (fun y => (P2Mass.ballRadius (n + 1) (a y) / d y,
        P2Mass.ballRadius (n + 1) (b y) / d y)) x := hR.prodMk hr
  have hP : ContinuousAt
      (fun z : ℝ × ℝ => P2Mass.ballPairInteraction (n + 1) z.1 z.2)
      (P2Mass.ballRadius (n + 1) (a x) / d x,
        P2Mass.ballRadius (n + 1) (b x) / d x) :=
    (P2Mass.ballPairInteraction_continuousOn_positive n).continuousAt
      (P2Mass.ballPairPositiveDomain_isOpen.mem_nhds
        ⟨div_pos (P2Mass.ballRadius_pos hapos) hdpos,
          div_pos (P2Mass.ballRadius_pos hbpos) hdpos⟩)
  have hcomp : ContinuousAt
      (fun y : X => P2Mass.ballPairInteraction (n + 1)
        (P2Mass.ballRadius (n + 1) (a y) / d y)
        (P2Mass.ballRadius (n + 1) (b y) / d y)) x := by
    have hc := ContinuousAt.comp
      (f := fun y : X =>
        (P2Mass.ballRadius (n + 1) (a y) / d y,
          P2Mass.ballRadius (n + 1) (b y) / d y))
      (g := fun z : ℝ × ℝ => P2Mass.ballPairInteraction (n + 1) z.1 z.2)
      (x := x) hP hpair
    simpa only [Function.comp_def] using hc
  simpa only [scaledBallPair] using hcomp

private theorem lensMap_continuousAt {N : ℕ} {p : PairData} {q : ℝ × ℝ}
    (ha : 0 < affineInput p.1 q.1) (hb : 0 < affineInput p.2 q.1)
    (hd : 0 < q.2) :
    ContinuousAt (fun z : PairData × (ℝ × ℝ) => lensMap N z.1 z.2)
      (p, q) := by
  have hA : ContinuousAt
      (fun z : PairData × (ℝ × ℝ) => affineInput z.1.1 z.2.1) (p, q) := by
    unfold affineInput
    fun_prop
  have hB : ContinuousAt
      (fun z : PairData × (ℝ × ℝ) => affineInput z.1.2 z.2.1) (p, q) := by
    unfold affineInput
    fun_prop
  have hD : ContinuousAt
      (fun z : PairData × (ℝ × ℝ) => z.2.2) (p, q) := by fun_prop
  exact (radiusDiv_continuousAt hA hD ha hd).prodMk
    (radiusDiv_continuousAt hB hD hb hd)

private theorem dataDefect_continuousAt {N : ℕ} (hN : 1 ≤ N)
    {p : PairData} {d : ℝ}
    (ha₀ : 0 < p.1.1) (ha₁ : 0 < p.1.2)
    (hb₀ : 0 < p.2.1) (hb₁ : 0 < p.2.2)
    (hd : 0 < d) :
    ContinuousAt (fun z : PairData × ℝ => dataDefect N z.1 z.2) (p, d) := by
  have hA₀ : ContinuousAt (fun z : PairData × ℝ => z.1.1.1) (p, d) := by fun_prop
  have hA₁ : ContinuousAt (fun z : PairData × ℝ => z.1.1.2) (p, d) := by fun_prop
  have hB₀ : ContinuousAt (fun z : PairData × ℝ => z.1.2.1) (p, d) := by fun_prop
  have hB₁ : ContinuousAt (fun z : PairData × ℝ => z.1.2.2) (p, d) := by fun_prop
  have hD : ContinuousAt (fun z : PairData × ℝ => z.2) (p, d) := by fun_prop
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hAm : 0 < affineInput p.1 (1 / 2) := by
    exact P2Mass.positive_affine_input ha₀ ha₁ ht
  have hBm : 0 < affineInput p.2 (1 / 2) := by
    exact P2Mass.positive_affine_input hb₀ hb₁ ht
  have hAmC : ContinuousAt
      (fun z : PairData × ℝ => affineInput z.1.1 (1 / 2)) (p, d) := by
    unfold affineInput
    fun_prop
  have hBmC : ContinuousAt
      (fun z : PairData × ℝ => affineInput z.1.2 (1 / 2)) (p, d) := by
    unfold affineInput
    fun_prop
  have h0 := scaledBallPair_continuousAt hN hA₀ hB₀ hD ha₀ hb₀ hd
  have h1 := scaledBallPair_continuousAt hN hA₁ hB₁ hD ha₁ hb₁ hd
  have hm := scaledBallPair_continuousAt hN hAmC hBmC hD hAm hBm hd
  change ContinuousAt
    (fun z : PairData × ℝ =>
      (1 - (1 : ℝ) / 2) * scaledBallPair N z.1.1.1 z.1.2.1 z.2 +
        ((1 : ℝ) / 2) * scaledBallPair N z.1.1.2 z.1.2.2 z.2 -
        scaledBallPair N (affineInput z.1.1 (1 / 2))
          (affineInput z.1.2 (1 / 2)) z.2) (p, d)
  exact ((continuousAt_const.mul h0).add (continuousAt_const.mul h1)).sub hm

private theorem diagonal_anchor_positive_defect {N : ℕ} (hN : 1 ≤ N)
    {a : ℝ × ℝ} (ha₀ : 0 < a.1) (ha₁ : 0 < a.2)
    (hne : a.1 ≠ a.2) :
    ∃ dstar : ℝ, 0 < dstar ∧ 0 < dataDefect N (a, a) dstar := by
  let A : PairData := (a, a)
  let m : ℝ := P2Mass.ballRadius N (max a.1 a.2)
  have hm : 0 < m := P2Mass.ballRadius_pos (lt_max_of_lt_left ha₀)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc m (3 * m / 2)
  have hAnchorLens (q : ℝ × ℝ) (hq : q ∈ K) :
      lensMap N A q ∈ P2Mass.ballPairLensDomain := by
    rcases hq with ⟨hθ, hd⟩
    let u : ℝ := affineInput a q.1
    let R : ℝ := P2Mass.ballRadius N u
    have hu : 0 < u := P2Mass.positive_affine_input ha₀ ha₁ hθ
    have huLe : u ≤ max a.1 a.2 := by
      have hleft := mul_le_mul_of_nonneg_left (le_max_left a.1 a.2)
        (sub_nonneg.mpr hθ.2)
      have hright := mul_le_mul_of_nonneg_left (le_max_right a.1 a.2) hθ.1
      dsimp [u, affineInput]
      nlinarith
    have hR : 0 < R := P2Mass.ballRadius_pos hu
    have hmR : m ≤ R := P2Mass.ballRadius_antitone hu huLe
    have hdpos : 0 < q.2 := hm.trans_le hd.1
    have hd2R : q.2 < 2 * R := by linarith [hd.2, hmR, hm]
    have hlt : (1 : ℝ) < 2 * (R / q.2) := by
      have h : (1 : ℝ) < (2 * R) / q.2 :=
        (lt_div_iff₀ hdpos).mpr (by simpa only [one_mul] using hd2R)
      convert h using 1; ring
    have hRdiv : 0 < R / q.2 := div_pos hR hdpos
    have habs : |R / q.2 - 1| < R / q.2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    change 0 < R / q.2 ∧ 0 < R / q.2 ∧
      |R / q.2 - 1| < R / q.2 ∧ R / q.2 < R / q.2 + 1
    exact ⟨hRdiv, hRdiv, habs, by linarith⟩
  let dstar : ℝ := 5 * m / 4
  have hdstarlow : m < dstar := by dsimp [dstar]; linarith
  have hdstarhigh : dstar < 3 * m / 2 := by dsimp [dstar]; linarith
  have hdstarpos : 0 < dstar := hm.trans hdstarlow
  have hstrict := P2Mass.scaled_ball_pair_time_strict hN ha₀ ha₁ ha₀ ha₁
    (Or.inl hne.symm) (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    hdstarpos (fun t ht => by
      have hq : (t, dstar) ∈ K :=
        ⟨⟨ht.1.le, ht.2.le⟩, ⟨hdstarlow.le, hdstarhigh.le⟩⟩
      simpa only [lensMap, A, affineInput] using hAnchorLens (t, dstar) hq)
  have hgap : 0 < dataDefect N A dstar := by
    have hs := sub_pos.mpr hstrict
    simpa only [dataDefect, scaledBallPair, affineInput, A] using hs
  exact ⟨dstar, hdstarpos, hgap⟩

private theorem slope_pushforward_support
    {k₀ k₁ : ℝ → ℝ} (hk₀ : Measurable k₀) (hk₁ : Measurable k₁)
    (hp₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₀ s)
    (hp₁ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₁ s)
    (hdiff : 0 < (volume.restrict (Ioo (0 : ℝ) 1))
      {s | k₀ s ≠ k₁ s}) :
    ∃ a : ℝ × ℝ,
      0 < a.1 ∧ 0 < a.2 ∧ a.1 ≠ a.2 ∧
        a ∈ (Measure.map (fun s => (k₀ s, k₁ s))
          (volume.restrict (Ioo (0 : ℝ) 1))).support := by
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ × ℝ := fun s => (k₀ s, k₁ s)
  let ν : Measure (ℝ × ℝ) := Measure.map F τ
  let O : Set (ℝ × ℝ) := {a | 0 < a.1 ∧ 0 < a.2 ∧ a.1 ≠ a.2}
  have hF : Measurable F := hk₀.prodMk hk₁
  have hOopen : IsOpen O := by
    dsimp [O]
    have hf : Continuous (Prod.fst : ℝ × ℝ → ℝ) := continuous_fst
    have hs : Continuous (Prod.snd : ℝ × ℝ → ℝ) := continuous_snd
    have hz : Continuous (fun _ : ℝ × ℝ => (0 : ℝ)) := continuous_const
    exact (isOpen_lt hz hf).inter ((isOpen_lt hz hs).inter (isOpen_ne_fun hf hs))
  have hDmeas : MeasurableSet {s | k₀ s ≠ k₁ s} :=
    (measurableSet_eq_fun hk₀ hk₁).compl
  have hDpos : 0 < (volume : Measure ℝ)
      ({s | k₀ s ≠ k₁ s} ∩ Ioo (0 : ℝ) 1) := by
    simpa only [τ, Measure.restrict_apply hDmeas] using hdiff
  have hνO : 0 < ν O := by
    have hsub : ({s | k₀ s ≠ k₁ s} ∩ Ioo (0 : ℝ) 1) ⊆
        (F ⁻¹' O) ∩ Ioo (0 : ℝ) 1 := by
      rintro s ⟨hne, hs⟩
      exact ⟨⟨hp₀ s hs, hp₁ s hs, hne⟩, hs⟩
    dsimp only [ν, τ]
    rw [Measure.map_apply hF hOopen.measurableSet,
      Measure.restrict_apply (hOopen.measurableSet.preimage hF)]
    exact hDpos.trans_le (measure_mono hsub)
  obtain ⟨a, haO, haSupp⟩ :=
    (Measure.nonempty_inter_support_of_pos hνO)
  exact ⟨a, haO.1, haO.2.1, haO.2.2, haSupp⟩

private theorem scalar_gap_transfer {N : ℕ} (F : ℝ → ℝ × ℝ)
    {E : Set ℝ} {d₀ d₁ g₀ : ℝ}
    {U₂ U₃ : Set (ℝ × ℝ)} {W : Set PairData} {Vd : Set ℝ}
    (hE : E ⊆ F ⁻¹' (U₂ ∩ U₃))
    (hW : U₂ ×ˢ U₃ ⊆ W)
    (hD : Icc d₀ d₁ ⊆ Vd)
    (hGap : W ×ˢ Vd ⊆
      {z : PairData × ℝ | g₀ < dataDefect N z.1 z.2}) :
    ∀ s ∈ E, ∀ t ∈ E, ∀ d ∈ Icc d₀ d₁,
      g₀ ≤ dataDefect N (F s, F t) d := by
  intro s hs t ht d hd
  have hsV : F s ∈ U₂ ∩ U₃ := hE hs
  have htV : F t ∈ U₂ ∩ U₃ := hE ht
  have hpW : (F s, F t) ∈ W := hW ⟨hsV.1, htV.2⟩
  have hdV : d ∈ Vd := hD hd
  have hpZ : ((F s, F t), d) ∈ W ×ˢ Vd := ⟨hpW, hdV⟩
  exact (hGap hpZ).le

set_option maxHeartbeats 1000000 in
theorem measurableSlope_uniform_midpoint_defect {N : ℕ} (hN : 1 ≤ N)
    {k₀ k₁ : ℝ → ℝ} (hk₀ : Measurable k₀) (hk₁ : Measurable k₁)
    (hp₀ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₀ s)
    (hp₁ : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₁ s)
    (hdiff : 0 < (volume.restrict (Ioo (0 : ℝ) 1))
      {s | k₀ s ≠ k₁ s}) :
    ∃ (E : Set ℝ) (d₀ d₁ g₀ : ℝ),
      MeasurableSet E ∧ E ⊆ Ioo (0 : ℝ) 1 ∧
      0 < (volume : Measure ℝ) E ∧
      0 < d₀ ∧ d₀ < d₁ ∧ 0 < g₀ ∧
      ∀ s ∈ E, ∀ t ∈ E, ∀ d ∈ Icc d₀ d₁,
        g₀ ≤ midpointBallPairDefect N k₀ k₁ d (s, t) := by
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ × ℝ := fun s => (k₀ s, k₁ s)
  let ν : Measure (ℝ × ℝ) := Measure.map F τ
  have hF : Measurable F := hk₀.prodMk hk₁
  obtain ⟨a, ha₀, ha₁, hne, haSupp⟩ :=
    slope_pushforward_support hk₀ hk₁ hp₀ hp₁ hdiff
  let A : PairData := (a, a)
  obtain ⟨dstar, hdstarpos, hgap⟩ :=
    diagonal_anchor_positive_defect hN ha₀ ha₁ hne
  have hgapCont : ContinuousAt
      (fun z : PairData × ℝ => dataDefect N z.1 z.2) (A, dstar) :=
    dataDefect_continuousAt hN ha₀ ha₁ ha₀ ha₁ hdstarpos
  let g₀ : ℝ := dataDefect N A dstar / 2
  have hg₀ : 0 < g₀ := half_pos hgap
  have hgapHalf : g₀ < dataDefect N A dstar := by dsimp [g₀]; linarith
  have hGapNeighborhood :
      {z : PairData × ℝ | g₀ < dataDefect N z.1 z.2} ∈ 𝓝 (A, dstar) :=
    hgapCont.eventually (isOpen_Ioi.mem_nhds hgapHalf)
  obtain ⟨W, Vd, hW, hAW, hVd, hdVd, hGapProd⟩ :=
    mem_nhds_prod_iff'.mp hGapNeighborhood
  obtain ⟨U₂, U₃, hU₂, haU₂, hU₃, haU₃, hWProd⟩ :=
    mem_nhds_prod_iff'.mp (hW.mem_nhds hAW)
  let V : Set (ℝ × ℝ) := U₂ ∩ U₃
  have hVopen : IsOpen V := hU₂.inter hU₃
  have haV : a ∈ V := ⟨haU₂, haU₃⟩
  let E : Set ℝ := F ⁻¹' V ∩ Ioo (0 : ℝ) 1
  have hEmeas : MeasurableSet E :=
    (hVopen.measurableSet.preimage hF).inter measurableSet_Ioo
  have hEsub : E ⊆ Ioo (0 : ℝ) 1 := fun _ hs => hs.2
  have hEpos : 0 < (volume : Measure ℝ) E := by
    have hνV : 0 < ν V :=
      (Measure.mem_support_iff_forall a).mp haSupp V (hVopen.mem_nhds haV)
    dsimp only [ν, τ] at hνV
    rw [Measure.map_apply hF hVopen.measurableSet,
      Measure.restrict_apply (hVopen.measurableSet.preimage hF)] at hνV
    exact hνV
  have hdNeighborhood : (Vd ∩ Ioi (0 : ℝ)) ∈ 𝓝 dstar :=
    inter_mem (hVd.mem_nhds hdVd)
      (Ioi_mem_nhds hdstarpos)
  obtain ⟨l, r, ⟨hld, hdr⟩, hDsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hdNeighborhood
  let d₀ : ℝ := (l + dstar) / 2
  let d₁ : ℝ := (dstar + r) / 2
  have hd₀mem : d₀ ∈ Ioo l r := by dsimp [d₀]; constructor <;> linarith
  have hd₁mem : d₁ ∈ Ioo l r := by dsimp [d₁]; constructor <;> linarith
  have hd₀pos : 0 < d₀ := (hDsub hd₀mem).2
  have hd₀₁ : d₀ < d₁ := by dsimp [d₀, d₁]; linarith
  have hEpre : E ⊆ F ⁻¹' (U₂ ∩ U₃) := fun _ hs => hs.1
  have hDwindow : Icc d₀ d₁ ⊆ Vd := by
    intro d hd
    have hdInterval : d ∈ Ioo l r :=
      ⟨lt_of_lt_of_le hd₀mem.1 hd.1,
        lt_of_le_of_lt hd.2 hd₁mem.2⟩
    exact (hDsub hdInterval).1
  have hScalarTail :
      ∀ s ∈ E, ∀ t ∈ E, ∀ d ∈ Icc d₀ d₁,
        g₀ ≤ dataDefect N (F s, F t) d :=
    scalar_gap_transfer F hEpre hWProd hDwindow hGapProd
  refine ⟨E, d₀, d₁, g₀, hEmeas, hEsub, hEpos, hd₀pos, hd₀₁, hg₀, ?_⟩
  intro s hs t ht d hd
  change g₀ ≤ dataDefect N (F s, F t) d
  exact hScalarTail s hs t ht d hd

end TfcTf000.TF039RoughStrictDefect20261016




/-!
An AE-distinct pair of centered full-M1 densities has rough inverse-height
slopes that differ on a positive-measure set. This is a source-faithful bridge
from the accepted rough endpoint reconstruction; no slope continuity, bounded
support, or finite near form is assumed.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.TF039RoughStrictDefect20261016

open CriticalAlphaZeroFullM1FinitePart20261013
open TF039RoughReconstruction20261016

theorem roughSlope_diff_positive_measure {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    (hc₀ : CriticalProfile.CenteredRadial rho₀)
    (hc₁ : CriticalProfile.CenteredRadial rho₁)
    (hne : ¬ (rho₀ =ᵐ[lebesgue N] rho₁)) :
    0 < (volume.restrict (Ioo (0 : ℝ) 1))
      {s | roughSlope rho₀ s ≠ roughSlope rho₁ s} := by
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  by_contra hnot
  have hzero : τ {s | roughSlope rho₀ s ≠ roughSlope rho₁ s} = 0 := by
    exact le_antisymm (not_lt.mp hnot) bot_le
  have hae : roughSlope rho₀ =ᵐ[τ] roughSlope rho₁ := by
    apply ae_iff.mpr
    simpa only [Set.compl_setOf] using hzero
  have hcurve : P2Mass.layerCurve N (roughSlope rho₀) =
      P2Mass.layerCurve N (roughSlope rho₁) := by
    funext x
    unfold P2Mass.layerCurve
    apply integral_congr_ae
    filter_upwards [hae] with s hs
    simp only [P2Mass.ballLayer, hs]
  have hcurve₀ : roughCurve rho₀ rho₁ 0 =
      P2Mass.layerCurve N (roughSlope rho₀) := by
    simp only [roughCurve, sub_zero, one_mul, zero_mul, add_zero]
  have hcurve₁ : roughCurve rho₀ rho₁ 1 =
      P2Mass.layerCurve N (roughSlope rho₁) := by
    simp only [roughCurve, sub_self, zero_mul, one_mul, zero_add]
  have h01 : roughCurve rho₀ rho₁ 0 = roughCurve rho₀ rho₁ 1 := by
    calc
      _ = P2Mass.layerCurve N (roughSlope rho₀) := hcurve₀
      _ = P2Mass.layerCurve N (roughSlope rho₁) := hcurve
      _ = roughCurve rho₀ rho₁ 1 := hcurve₁.symm
  obtain ⟨he₀, he₁⟩ := roughCurve_endpoints hN h₀ h₁ hc₀ hc₁
  rw [← h01] at he₁
  exact hne (he₀.symm.trans he₁)

end TfcTf000.TF039RoughStrictDefect20261016


/-!
Private Section 6 distance-window calculation. This isolates the elementary
one-dimensional primitive and its alpha-zero coefficient. It makes no claim
about a finite-alpha energy identity, a rough-curve limit, or strict energy.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace TfcTf000.TF039RoughStrictDefect20261016

private theorem strictDistancePower_integral {N : ℕ} {alpha a b : ℝ}
    (ha : 0 < a) (hab : a < b) (halphaN : alpha < (N : ℝ)) :
    ((N : ℝ) - alpha) *
      (∫ d in Icc a b, d ^ (alpha - (N : ℝ) - 1)) =
        a ^ (alpha - (N : ℝ)) - b ^ (alpha - (N : ℝ)) := by
  have hzero : (0 : ℝ) ∉ [[a, b]] := by
    rw [Set.uIcc_of_le hab.le]
    exact fun hz => (not_le_of_gt ha) hz.1
  have hexp : alpha - (N : ℝ) - 1 ≠ -1 := by linarith
  have hden : alpha - (N : ℝ) ≠ 0 := by linarith
  have hInt := integral_rpow (a := a) (b := b)
    (r := alpha - (N : ℝ) - 1) (Or.inr ⟨hexp, hzero⟩)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, hInt]
  have heq : alpha - (N : ℝ) - 1 + 1 = alpha - (N : ℝ) := by ring
  rw [heq]
  field_simp [hden]
  ring

private theorem strictDistancePower_coefficient_tendsto {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto
      (fun alpha : ℝ =>
        (TfcTf000.rieszConstant N alpha / alpha) *
          (a ^ (alpha - (N : ℝ)) - b ^ (alpha - (N : ℝ))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((a ^ (-(N : ℝ)) - b ^ (-(N : ℝ))) /
        AlphaZero.sphereCoefficient N)) := by
  have hId : Tendsto (fun alpha : ℝ => alpha) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hExp : Tendsto (fun alpha : ℝ => alpha - (N : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(N : ℝ))) := by
    simpa only [zero_sub] using hId.sub_const (N : ℝ)
  have haPow : Tendsto (fun alpha : ℝ => a ^ (alpha - (N : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (a ^ (-(N : ℝ)))) :=
    (Real.continuousAt_const_rpow ha.ne').tendsto.comp hExp
  have hbPow : Tendsto (fun alpha : ℝ => b ^ (alpha - (N : ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (b ^ (-(N : ℝ)))) :=
    (Real.continuousAt_const_rpow hb.ne').tendsto.comp hExp
  have hRatio := AlphaZero.rieszConstant_div_alpha_tendsto hN
  simpa only [div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using
    hRatio.mul (haPow.sub hbPow)

private theorem strictDistancePower_coefficient_limit_pos {N : ℕ}
    (hN : 1 ≤ N) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < (a ^ (-(N : ℝ)) - b ^ (-(N : ℝ))) /
      AlphaZero.sphereCoefficient N := by
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < (1 : ℕ)) hN
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hpow : b ^ (-(N : ℝ)) < a ^ (-(N : ℝ)) :=
    Real.rpow_lt_rpow_of_neg ha hab (neg_neg_of_pos hNreal)
  exact div_pos (sub_pos.mpr hpow) (AlphaZero.sphereCoefficient_pos hN)

end TfcTf000.TF039RoughStrictDefect20261016




noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-!
Contingent local consumer of the generic measurable midpoint-defect theorem for
the actual rough inverse-height slopes of two AE-distinct centered full-M1
endpoints. These scratch imports and this file confer no proof credit until
their exact source and OLEAN bindings pass the root's guarded checks.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.TF039RoughStrictDefect20261016

open CriticalAlphaZeroFullM1FinitePart20261013
open TF039RoughReconstruction20261016

theorem roughSlope_uniform_midpoint_defect {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    (hc₀ : CriticalProfile.CenteredRadial rho₀)
    (hc₁ : CriticalProfile.CenteredRadial rho₁)
    (hne : ¬ (rho₀ =ᵐ[lebesgue N] rho₁)) :
    ∃ (E : Set ℝ) (d₀ d₁ g₀ : ℝ),
      MeasurableSet E ∧ E ⊆ Ioo (0 : ℝ) 1 ∧
      0 < (volume : Measure ℝ) E ∧
      0 < d₀ ∧ d₀ < d₁ ∧ 0 < g₀ ∧
      ∀ s ∈ E, ∀ t ∈ E, ∀ d ∈ Icc d₀ d₁,
        g₀ ≤ midpointBallPairDefect N (roughSlope rho₀) (roughSlope rho₁) d (s, t) := by
  obtain ⟨hk₀, _, hp₀⟩ := roughSlope_data h₀
  obtain ⟨hk₁, _, hp₁⟩ := roughSlope_data h₁
  exact measurableSlope_uniform_midpoint_defect hN hk₀ hk₁ hp₀ hp₁
    (roughSlope_diff_positive_measure hN h₀ h₁ hc₀ hc₁ hne)

end TfcTf000.TF039RoughStrictDefect20261016

/-!
The three finite distance rows below are independent of the numeric value of
the excess identity. They make its weighted inner defect integrable, which is
needed before a compact distance window can be extracted from the real
integral. This is the same full-M1, q=4 layer mechanism as Section 4.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.TF039RoughStrictEnergy20261016

open CriticalAlphaZeroFullM1FinitePart20261013
open TF039RoughReconstruction20261016
open TF039RoughFiniteAlpha20261016

private theorem midpoint_weighted_defect_integrable {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁) :
    IntegrableOn
      (fun d : ℝ => P2Mass.rieszDistanceWeight N alpha d *
        (∫ st : ℝ × ℝ,
          roughChordDefect N rho₀ rho₁ (1 / 2) d st
            ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
              (volume.restrict (Ioo (0 : ℝ) 1)))))
      (Ioi (0 : ℝ)) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  let k₀ : ℝ → ℝ := roughSlope rho₀
  let k₁ : ℝ → ℝ := roughSlope rho₁
  let km : ℝ → ℝ := fun s => (1 - (1 : ℝ) / 2) * k₀ s + (1 / 2) * k₁ s
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ : Measure (ℝ × ℝ) := τ.prod τ
  let W : ℝ → ℝ := P2Mass.rieszDistanceWeight N alpha
  let c₀ : Profile N := roughCurve rho₀ rho₁ 0
  let c₁ : Profile N := roughCurve rho₀ rho₁ 1
  let cm : Profile N := roughCurve rho₀ rho₁ (1 / 2)
  let F₀ : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params c₀ d
  let F₁ : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params c₁ d
  let Fm : ℝ → ℝ := fun d => W d * P2Mass.densityNearDistance params cm d
  have ht₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have htm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hparams : params.IsAdmissible := by
    dsimp only [params]
    have hac : alpha < (N : ℝ) * ((2 : ℝ) - 1) := by
      calc
        alpha < (N : ℝ) := haN
        _ = (N : ℝ) * ((2 : ℝ) - 1) := by ring
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
      (CriticalProfile.criticalParameters_isAdmissible hN
        (by norm_num : (1 : ℝ) < 2) ha haN hac)
  have hc₀ : FullUnitDensity c₀ := (roughCurve_fullM1 hN h₀ h₁ ht₀).1
  have hc₁ : FullUnitDensity c₁ := (roughCurve_fullM1 hN h₀ h₁ ht₁).1
  have hcm : FullUnitDensity cm := (roughCurve_fullM1 hN h₀ h₁ htm).1
  have hd₀ : P2Mass.DensityDomain params c₀ :=
    fullM1_densityDomain hN ha haN hc₀
  have hd₁ : P2Mass.DensityDomain params c₁ :=
    fullM1_densityDomain hN ha haN hc₁
  have hdm : P2Mass.DensityDomain params cm :=
    fullM1_densityDomain hN ha haN hcm
  have hrow₀ : IntegrableOn F₀ (Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hd₀
  have hrow₁ : IntegrableOn F₁ (Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hd₁
  have hrowm : IntegrableOn Fm (Ioi (0 : ℝ)) :=
    P2Mass.densityDistanceLayer_outer_integrable hparams rfl hdm
  have hk₀ : Measurable k₀ := (roughSlope_data h₀).1
  have hk₁ : Measurable k₁ := (roughSlope_data h₁).1
  have hk₀pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₀ s := (roughSlope_data h₀).2.2
  have hk₁pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₁ s := (roughSlope_data h₁).2.2
  have hkm : Measurable km := (measurable_const.mul hk₀).add (measurable_const.mul hk₁)
  have hkmpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < km s := by
    intro s hs
    exact P2Mass.positive_affine_input (hk₀pos s hs) (hk₁pos s hs) htm
  have hnear (d : ℝ) (hd : 0 < d) :
      P2Mass.densityNearDistance params cm d -
        ((1 - (1 : ℝ) / 2) * P2Mass.densityNearDistance params c₀ d +
          (1 / 2) * P2Mass.densityNearDistance params c₁ d) =
        ∫ st : ℝ × ℝ, roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ := by
    have hnear₀ := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hk₀ hk₀pos hd
    have hnear₁ := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hk₁ hk₁pos hd
    have hnearm := P2Mass.densityNearDistance_layerCurve_eq_height_average
      (params := params) hN hkm hkmpos hd
    have hnear₀' : P2Mass.densityNearDistance params c₀ d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k₀ st.1) / d)
            (P2Mass.ballRadius N (k₀ st.2) / d) ∂μ := by
      simpa [c₀, roughCurve, k₀, params, AlphaZero.zeroParameters, μ, τ] using hnear₀
    have hnear₁' : P2Mass.densityNearDistance params c₁ d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k₁ st.1) / d)
            (P2Mass.ballRadius N (k₁ st.2) / d) ∂μ := by
      simpa [c₁, roughCurve, k₁, params, AlphaZero.zeroParameters, μ, τ] using hnear₁
    have hnearm' : P2Mass.densityNearDistance params cm d =
        ∫ st : ℝ × ℝ,
          1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (km st.1) / d)
            (P2Mass.ballRadius N (km st.2) / d) ∂μ := by
      simpa [cm, roughCurve, km, params, AlphaZero.zeroParameters, μ, τ] using hnearm
    rw [hnear₀', hnear₁', hnearm']
    have hi₀ := P2Mass.height_scaled_near_integrable hN hk₀ hk₀ hk₀pos hk₀pos hd
    have hi₁ := P2Mass.height_scaled_near_integrable hN hk₁ hk₁ hk₁pos hk₁pos hd
    have him := P2Mass.height_scaled_near_integrable hN hkm hkm hkmpos hkmpos hd
    let g₀ : ℝ × ℝ → ℝ := fun st => 1 - P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N (k₀ st.1) / d) (P2Mass.ballRadius N (k₀ st.2) / d)
    let g₁ : ℝ × ℝ → ℝ := fun st => 1 - P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N (k₁ st.1) / d) (P2Mass.ballRadius N (k₁ st.2) / d)
    let gm : ℝ × ℝ → ℝ := fun st => 1 - P2Mass.ballPairInteraction N
      (P2Mass.ballRadius N (km st.1) / d) (P2Mass.ballRadius N (km st.2) / d)
    have hg₀ : Integrable g₀ μ := by simpa only [g₀, μ, τ] using hi₀
    have hg₁ : Integrable g₁ μ := by simpa only [g₁, μ, τ] using hi₁
    have hgm : Integrable gm μ := by simpa only [gm, μ, τ] using him
    have hsum : (∫ st : ℝ × ℝ,
        (1 - (1 : ℝ) / 2) * g₀ st + (1 / 2) * g₁ st ∂μ) =
        (1 - (1 : ℝ) / 2) * (∫ st : ℝ × ℝ, g₀ st ∂μ) +
          (1 / 2) * (∫ st : ℝ × ℝ, g₁ st ∂μ) := by
      calc
        _ = (∫ st : ℝ × ℝ, (1 - (1 : ℝ) / 2) * g₀ st ∂μ) +
              (∫ st : ℝ × ℝ, (1 / 2) * g₁ st ∂μ) := by
          simpa only [Pi.add_apply] using
            (integral_add (hg₀.const_mul (1 - (1 : ℝ) / 2))
              (hg₁.const_mul (1 / 2)))
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    have hsub : (∫ st : ℝ × ℝ,
        gm st - ((1 - (1 : ℝ) / 2) * g₀ st + (1 / 2) * g₁ st) ∂μ) =
        (∫ st : ℝ × ℝ, gm st ∂μ) -
          (∫ st : ℝ × ℝ,
            (1 - (1 : ℝ) / 2) * g₀ st + (1 / 2) * g₁ st ∂μ) := by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        (integral_sub hgm ((hg₀.const_mul (1 - (1 : ℝ) / 2)).add
          (hg₁.const_mul (1 / 2))))
    have hlin : (∫ st : ℝ × ℝ, gm st ∂μ) -
        ((1 - (1 : ℝ) / 2) * (∫ st : ℝ × ℝ, g₀ st ∂μ) +
          (1 / 2) * (∫ st : ℝ × ℝ, g₁ st ∂μ)) =
          ∫ st : ℝ × ℝ,
            gm st - ((1 - (1 : ℝ) / 2) * g₀ st + (1 / 2) * g₁ st) ∂μ := by
      calc
        _ = (∫ st : ℝ × ℝ, gm st ∂μ) -
              (∫ st : ℝ × ℝ,
                (1 - (1 : ℝ) / 2) * g₀ st + (1 / 2) * g₁ st ∂μ) := by
          rw [hsum]
        _ = _ := hsub.symm
    calc
      _ = ∫ st : ℝ × ℝ,
          (1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (km st.1) / d)
            (P2Mass.ballRadius N (km st.2) / d)) -
          ((1 - (1 : ℝ) / 2) * (1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k₀ st.1) / d)
            (P2Mass.ballRadius N (k₀ st.2) / d)) +
            (1 / 2) * (1 - P2Mass.ballPairInteraction N
            (P2Mass.ballRadius N (k₁ st.1) / d)
            (P2Mass.ballRadius N (k₁ st.2) / d))) ∂μ := by
        simpa only [g₀, g₁, gm] using hlin
      _ = ∫ st : ℝ × ℝ, roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun st => by
          dsimp only [roughChordDefect, k₀, k₁, km]
          ring)
  have hlinear : IntegrableOn
      (fun d => Fm d - ((1 - (1 : ℝ) / 2) * F₀ d + (1 / 2) * F₁ d))
      (Ioi (0 : ℝ)) :=
    hrowm.sub ((hrow₀.const_mul (1 - (1 : ℝ) / 2)).add
      (hrow₁.const_mul (1 / 2)))
  apply hlinear.congr
  filter_upwards [(ae_restrict_mem measurableSet_Ioi :
    ∀ᵐ d : ℝ ∂volume.restrict (Ioi (0 : ℝ)), d ∈ Ioi (0 : ℝ))]
    with d hd
  dsimp only [Fm, F₀, F₁, W]
  calc
    _ = P2Mass.rieszDistanceWeight N alpha d *
          (P2Mass.densityNearDistance params cm d -
            ((1 - (1 : ℝ) / 2) * P2Mass.densityNearDistance params c₀ d +
              (1 / 2) * P2Mass.densityNearDistance params c₁ d)) := by ring
    _ = _ := by rw [hnear d hd]

private theorem midpoint_inner_defect_integrable {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    {d : ℝ} (hd : 0 < d) :
    Integrable
      (fun st : ℝ × ℝ => roughChordDefect N rho₀ rho₁ (1 / 2) d st)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) 1))) := by
  let k₀ : ℝ → ℝ := roughSlope rho₀
  let k₁ : ℝ → ℝ := roughSlope rho₁
  let km : ℝ → ℝ := fun s => (1 - (1 : ℝ) / 2) * k₀ s + (1 / 2) * k₁ s
  have htm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hk₀ : Measurable k₀ := (roughSlope_data h₀).1
  have hk₁ : Measurable k₁ := (roughSlope_data h₁).1
  have hk₀pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₀ s := (roughSlope_data h₀).2.2
  have hk₁pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < k₁ s := (roughSlope_data h₁).2.2
  have hkm : Measurable km := (measurable_const.mul hk₀).add (measurable_const.mul hk₁)
  have hkmpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < km s := by
    intro s hs
    exact P2Mass.positive_affine_input (hk₀pos s hs) (hk₁pos s hs) htm
  have hi₀ := P2Mass.height_scaled_near_integrable hN hk₀ hk₀ hk₀pos hk₀pos hd
  have hi₁ := P2Mass.height_scaled_near_integrable hN hk₁ hk₁ hk₁pos hk₁pos hd
  have him := P2Mass.height_scaled_near_integrable hN hkm hkm hkmpos hkmpos hd
  have hlin := him.sub ((hi₀.const_mul (1 - (1 : ℝ) / 2)).add
    (hi₁.const_mul (1 / 2)))
  apply hlin.congr
  exact Filter.Eventually.of_forall (fun st => by
    simp only [Pi.sub_apply, Pi.add_apply]
    dsimp only [roughChordDefect, k₀, k₁, km]
    ring)

private theorem midpoint_inner_defect_nonnegative_ae {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    {d : ℝ} (hd : 0 < d) :
    0 ≤ᵐ[((volume.restrict (Ioo (0 : ℝ) 1)).prod
      (volume.restrict (Ioo (0 : ℝ) 1)))]
      (fun st : ℝ × ℝ => roughChordDefect N rho₀ rho₁ (1 / 2) d st) := by
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmem : ∀ᵐ s ∂τ, s ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hfst := (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := τ)).ae hmem
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := τ) (ν := τ)).ae hmem
  filter_upwards [hfst, hsnd] with st hs ht
  exact roughChordDefect_nonnegative hN h₀ h₁
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) hd hs ht

set_option maxHeartbeats 1000000 in
/-- The positive defect survives the exact alpha-zero normalization on a
fixed positive-distance window. No finite-near hypothesis is used here. -/
theorem roughCurve_midpoint_excess_positive_eta {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    (hc₀ : CriticalProfile.CenteredRadial rho₀)
    (hc₁ : CriticalProfile.CenteredRadial rho₁)
    (hne : ¬ (rho₀ =ᵐ[lebesgue N] rho₁)) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
        eta ≤
          (CriticalProfile.rieszDensityEnergy N alpha
              (roughCurve rho₀ rho₁ (1 / 2)) -
            (CriticalProfile.rieszDensityEnergy N alpha rho₀ +
              CriticalProfile.rieszDensityEnergy N alpha rho₁) / 2) / alpha := by
  obtain ⟨E, d₀, d₁, g₀, hEmeas, hEsub, hEpos, hd₀, hd₀₁, hg₀, hUniform⟩ :=
    TF039RoughStrictDefect20261016.roughSlope_uniform_midpoint_defect
      hN h₀ h₁ hc₀ hc₁ hne
  let τ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μ : Measure (ℝ × ℝ) := τ.prod τ
  let S : Set (ℝ × ℝ) := E ×ˢ E
  let M : ℝ := μ.real S
  let C : ℝ := g₀ * M
  let W : ℝ → ℝ → ℝ := P2Mass.rieszDistanceWeight N
  let Z : Set ℝ := Icc d₀ d₁
  have hSmeas : MeasurableSet S := hEmeas.prod hEmeas
  have hτE : τ E = (volume : Measure ℝ) E := by
    dsimp only [τ]
    rw [Measure.restrict_apply hEmeas, inter_eq_left.mpr hEsub]
  have hτEpos : 0 < τ E := by rw [hτE]; exact hEpos
  have hSpos : 0 < μ S := by
    dsimp only [μ, S]
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos_iff.mpr ⟨hτEpos, hτEpos⟩
  have hSfin : μ S ≠ ∞ := measure_ne_top μ S
  have hMpos : 0 < M := by
    dsimp only [M, Measure.real]
    exact ENNReal.toReal_pos hSpos.ne' hSfin
  have hCpos : 0 < C := mul_pos hg₀ hMpos
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hZsub : Z ⊆ Ioi (0 : ℝ) := by
    intro d hd
    exact hd₀.trans_le hd.1
  have hZmeas : MeasurableSet Z := measurableSet_Icc
  have hInnerLower (d : ℝ) (hd : d ∈ Z) :
      C ≤ ∫ st : ℝ × ℝ, roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ := by
    have hdpos : 0 < d := hZsub hd
    have hi : Integrable
        (fun st : ℝ × ℝ => roughChordDefect N rho₀ rho₁ (1 / 2) d st) μ :=
      midpoint_inner_defect_integrable hN h₀ h₁ hdpos
    have hnn : 0 ≤ᵐ[μ]
        (fun st : ℝ × ℝ => roughChordDefect N rho₀ rho₁ (1 / 2) d st) :=
      midpoint_inner_defect_nonnegative_ae hN h₀ h₁ hdpos
    have hpoint (st : ℝ × ℝ) (hst : st ∈ S) :
        g₀ ≤ roughChordDefect N rho₀ rho₁ (1 / 2) d st := by
      have hu := hUniform st.1 hst.1 st.2 hst.2 d hd
      simpa only [TF039RoughStrictDefect20261016.midpointBallPairDefect,
        roughChordDefect] using hu
    have hset : C ≤ ∫ st in S,
        roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ := by
      simpa only [C, M] using
        (setIntegral_ge_of_const_le_real hSmeas hSfin hpoint hi.integrableOn)
    exact hset.trans (setIntegral_le_integral hi hnn)
  have hcoefPos {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
      (d : ℝ) (hd : d ∈ Z) :
      0 < W alpha d :=
    P2Mass.rieszDistanceWeight_pos ha haN (hZsub hd)
  have hLower (alpha : ℝ) (ha : 0 < alpha) (haN : alpha < (N : ℝ)) :
      (TfcTf000.rieszConstant N alpha / alpha) *
          (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C ≤
        (CriticalProfile.rieszDensityEnergy N alpha
            (roughCurve rho₀ rho₁ (1 / 2)) -
          (CriticalProfile.rieszDensityEnergy N alpha rho₀ +
            CriticalProfile.rieszDensityEnergy N alpha rho₁) / 2) / alpha := by
    let H : ℝ → ℝ := fun d => W alpha d *
      (∫ st : ℝ × ℝ, roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ)
    have hHint : IntegrableOn H (Ioi (0 : ℝ)) :=
      midpoint_weighted_defect_integrable hN ha haN h₀ h₁
    have hHnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] H := by
      filter_upwards [(ae_restrict_mem measurableSet_Ioi :
        ∀ᵐ d : ℝ ∂volume.restrict (Ioi (0 : ℝ)), d ∈ Ioi (0 : ℝ))]
        with d hd
      have hinner : 0 ≤ ∫ st : ℝ × ℝ,
          roughChordDefect N rho₀ rho₁ (1 / 2) d st ∂μ :=
        integral_nonneg_of_ae (midpoint_inner_defect_nonnegative_ae
          hN h₀ h₁ hd)
      exact mul_nonneg (P2Mass.rieszDistanceWeight_pos ha haN hd).le hinner
    have hWcont : ContinuousOn (fun d : ℝ => W alpha d * C) Z := by
      have hrpow : ContinuousOn
          (fun d : ℝ => d ^ (alpha - (N : ℝ) - 1)) Z :=
        continuousOn_id.rpow_const (fun d hd => Or.inl (hZsub hd).ne')
      dsimp only [W, P2Mass.rieszDistanceWeight]
      exact ((continuousOn_const.mul hrpow).mul continuousOn_const)
    have hWint : IntegrableOn (fun d : ℝ => W alpha d * C) Z :=
      hWcont.integrableOn_Icc
    have hwindow :
        (∫ d in Z, W alpha d * C) ≤ ∫ d in Z, H d := by
      apply setIntegral_mono_on hWint (hHint.mono_set hZsub) hZmeas
      intro d hd
      dsimp only [H]
      exact mul_le_mul_of_nonneg_left (hInnerLower d hd) (hcoefPos ha haN d hd).le
    have hwhole : (∫ d in Z, H d) ≤ ∫ d in Ioi (0 : ℝ), H d :=
      setIntegral_mono_set hHint hHnn (Filter.Eventually.of_forall
        (fun d hd => hZsub hd))
    have hidentity :
        CriticalProfile.rieszDensityEnergy N alpha
            (roughCurve rho₀ rho₁ (1 / 2)) -
          (CriticalProfile.rieszDensityEnergy N alpha rho₀ +
            CriticalProfile.rieszDensityEnergy N alpha rho₁) / 2 =
          ∫ d in Ioi (0 : ℝ), H d := by
      have hid := roughCurve_finiteAlpha_excess_identity
        hN ha haN h₀ h₁ hc₀ hc₁
          (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
      calc
        _ = CriticalProfile.rieszDensityEnergy N alpha
              (roughCurve rho₀ rho₁ (1 / 2)) -
            ((1 - (1 : ℝ) / 2) * CriticalProfile.rieszDensityEnergy N alpha rho₀ +
              (1 / 2) * CriticalProfile.rieszDensityEnergy N alpha rho₁) := by ring
        _ = _ := by simpa only [H, W, μ, τ] using hid
    have hWindowEval :
        (∫ d in Z, W alpha d * C) =
          TfcTf000.rieszConstant N alpha * ((N : ℝ) - alpha) * C *
            (∫ d in Z, d ^ (alpha - (N : ℝ) - 1)) := by
      calc
        _ = ∫ d in Z,
            (TfcTf000.rieszConstant N alpha * ((N : ℝ) - alpha) * C) *
              d ^ (alpha - (N : ℝ) - 1) := by
              apply setIntegral_congr_fun hZmeas
              intro d _
              dsimp only [W, P2Mass.rieszDistanceWeight]
              ring
        _ = _ := by rw [integral_const_mul]
    have hPrimitive := TF039RoughStrictDefect20261016.strictDistancePower_integral
      (N := N) hd₀ hd₀₁ haN
    have hraw :
        TfcTf000.rieszConstant N alpha *
          (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C ≤
        CriticalProfile.rieszDensityEnergy N alpha
            (roughCurve rho₀ rho₁ (1 / 2)) -
          (CriticalProfile.rieszDensityEnergy N alpha rho₀ +
            CriticalProfile.rieszDensityEnergy N alpha rho₁) / 2 := by
      calc
        _ = TfcTf000.rieszConstant N alpha * C *
              (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) := by ring
        _ = TfcTf000.rieszConstant N alpha * C *
              (((N : ℝ) - alpha) *
                (∫ d in Icc d₀ d₁, d ^ (alpha - (N : ℝ) - 1))) := by
              rw [hPrimitive]
        _ = TfcTf000.rieszConstant N alpha * ((N : ℝ) - alpha) * C *
              (∫ d in Z, d ^ (alpha - (N : ℝ) - 1)) := by
              dsimp only [Z]
              ring
        _ = ∫ d in Z, W alpha d * C := hWindowEval.symm
        _ ≤ ∫ d in Z, H d := hwindow
        _ ≤ ∫ d in Ioi (0 : ℝ), H d := hwhole
        _ = _ := hidentity.symm
    have hq := div_le_div_of_nonneg_right hraw ha.le
    calc
      (TfcTf000.rieszConstant N alpha / alpha) *
          (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C =
        (TfcTf000.rieszConstant N alpha *
          (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C) / alpha := by ring
      _ ≤ _ := hq
  let L : ℝ :=
    ((d₀ ^ (-(N : ℝ)) - d₁ ^ (-(N : ℝ))) /
        AlphaZero.sphereCoefficient N) * C
  have hLpos : 0 < L := by
    dsimp only [L]
    exact mul_pos
      (TF039RoughStrictDefect20261016.strictDistancePower_coefficient_limit_pos
        hN hd₀ hd₀₁) hCpos
  have hlimit : Tendsto
      (fun alpha : ℝ =>
        (TfcTf000.rieszConstant N alpha / alpha) *
          (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [L] using
      (TF039RoughStrictDefect20261016.strictDistancePower_coefficient_tendsto
        hN hd₀ (hd₀.trans hd₀₁)).mul_const C
  refine ⟨L / 2, half_pos hLpos, ?_⟩
  have hcoefEventually : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ),
      L / 2 ≤ (TfcTf000.rieszConstant N alpha / alpha) *
        (d₀ ^ (alpha - (N : ℝ)) - d₁ ^ (alpha - (N : ℝ))) * C :=
    (hlimit.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))).mono
      (fun _ h => h.le)
  have hAlphaN : ∀ᶠ alpha : ℝ in 𝓝[>] (0 : ℝ), alpha < (N : ℝ) :=
    (gt_mem_nhds hNreal).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hAlphaN, hcoefEventually]
    with alpha ha haN hcoef
  exact hcoef.trans (hLower alpha ha haN)

/-- Strict midpoint concavity for the original full-M1 finite part. Endpoint
finiteness produces midpoint finite-near form through Section 5; it is not an
extra hypothesis. -/
theorem roughCurve_strict_midpoint_fullFinitePart {N : ℕ} (hN : 1 ≤ N)
    {rho₀ rho₁ : Profile N}
    (h₀ : FullUnitDensity rho₀) (h₁ : FullUnitDensity rho₁)
    (hc₀ : CriticalProfile.CenteredRadial rho₀)
    (hc₁ : CriticalProfile.CenteredRadial rho₁)
    (hne : ¬ (rho₀ =ᵐ[lebesgue N] rho₁))
    {r₀ r₁ : ℝ}
    (hJ₀ : fullFinitePart rho₀ = (r₀ : WithBot ℝ))
    (hJ₁ : fullFinitePart rho₁ = (r₁ : WithBot ℝ)) :
    ∃ rm : ℝ,
      fullFinitePart (roughCurve rho₀ rho₁ (1 / 2)) = (rm : WithBot ℝ) ∧
      (r₀ + r₁) / 2 < rm := by
  let g : Profile N := roughCurve rho₀ rho₁ (1 / 2)
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hng : CriticalProfile.FiniteNearForm g :=
    TF039RoughEnergy20261016.roughCurve_finiteNearForm_of_finite_endpoints
      hN h₀ h₁ hc₀ hc₁ hJ₀ hJ₁ hhalf
  have hn₀ : CriticalProfile.FiniteNearForm rho₀ :=
    (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
      h₀.memLp_two).2 (finite_near_of_real_value hJ₀)
  have hn₁ : CriticalProfile.FiniteNearForm rho₁ :=
    (TF039FullM1CaptureBridge20261016.finiteNearForm_iff_extendedNear_ne_top
      h₁.memLp_two).2 (finite_near_of_real_value hJ₁)
  have hg : FullUnitDensity g := (roughCurve_fullM1 hN h₀ h₁ hhalf).1
  have hc₀class : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho₀ := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho₀)).1 h₀
  have hc₁class : CriticalProfile.DensityClass N (2 / (2 : ℝ)) rho₁ := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := rho₁)).1 h₁
  have hgc : CriticalProfile.DensityClass N (2 / (2 : ℝ)) g := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using
      (TF039FullM1CaptureBridge20261016.fullUnitDensity_iff_densityClass_one
        (N := N) (rho := g)).1 hg
  have hE₀ : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho₀ - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho₀)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc₀class hn₀
  have hE₁ : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha rho₁ - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm rho₁)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hc₁class hn₁
  have hEm : Tendsto (fun alpha : ℝ =>
      (CriticalProfile.rieszDensityEnergy N alpha g - 1) / alpha)
      (𝓝[>] (0 : ℝ)) (𝓝 (AlphaZero.criticalForm g)) := by
    simpa only [CriticalProfile.rieszDensityEnergy] using
      CriticalProfile.full_class_pairEnergy_first_order_tendsto hN
        (p := (2 : ℝ)) (by norm_num) hgc hng
  have hExcessLimit : Tendsto
      (fun alpha : ℝ =>
        (CriticalProfile.rieszDensityEnergy N alpha g -
          (CriticalProfile.rieszDensityEnergy N alpha rho₀ +
            CriticalProfile.rieszDensityEnergy N alpha rho₁) / 2) / alpha)
      (𝓝[>] (0 : ℝ))
      (𝓝 (AlphaZero.criticalForm g -
        (AlphaZero.criticalForm rho₀ + AlphaZero.criticalForm rho₁) / 2)) := by
    convert hEm.sub ((hE₀.add hE₁).div_const 2) using 1
    · funext alpha
      ring
  obtain ⟨eta, heta, hgap⟩ :=
    roughCurve_midpoint_excess_positive_eta hN h₀ h₁ hc₀ hc₁ hne
  have hlimGap : eta ≤ AlphaZero.criticalForm g -
      (AlphaZero.criticalForm rho₀ + AlphaZero.criticalForm rho₁) / 2 := by
    apply ge_of_tendsto hExcessLimit
    simpa only [g] using hgap
  have hV₀ : AlphaZero.criticalForm rho₀ = r₀ := by
    apply WithBot.coe_injective
    exact (fullFinitePart_eq_criticalForm_of_integrable hN hn₀).symm.trans hJ₀
  have hV₁ : AlphaZero.criticalForm rho₁ = r₁ := by
    apply WithBot.coe_injective
    exact (fullFinitePart_eq_criticalForm_of_integrable hN hn₁).symm.trans hJ₁
  refine ⟨AlphaZero.criticalForm g, ?_, ?_⟩
  · exact fullFinitePart_eq_criticalForm_of_integrable hN hng
  · rw [hV₀, hV₁] at hlimGap
    linarith



end TfcTf000.TF039RoughStrictEnergy20261016
