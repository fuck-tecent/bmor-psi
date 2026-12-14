import Conjectures.Tfc.Tf076.CertChecker
import Conjectures.Tfc.Tf076.CertRoot
import Conjectures.Tfc.Tf076.MomentSound
import Conjectures.Tfc.Tf076.RefBallSound

namespace Tf076

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators
open Route255Helpers Route255Banach Route255CertData Route255Cert Route255Linearize
open Tf076CertChecker Tf076CertRoot Tf076RefBoost Tf076HighBlock Tf076KroneckerSound
open Tf076MomentSound Tf076RefBallSound

/-! ### Section 1: KD-Tree Soundness and Uniqueness of the Minimizer cStar -/

private lemma splitBox_mem (b : Box) (axis : Nat) (x : Fin 3 → ℝ) (h : inBox b x) :
    inBox (splitBox b axis).1 x ∨ inBox (splitBox b axis).2 x := by
  obtain ⟨hl0, hu0, hl1, hu1, hl2, hu2⟩ := h
  have hhalf (a : Int) (s : Nat) : ((2 * a : Int) : ℝ) / (2 : ℝ) ^ (s + 1) = (a : ℝ) / (2 : ℝ) ^ s := by
    push_cast; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
  match axis with
  | 0 =>
    simp only [splitBox, inBox]
    rcases le_total (x 0) (((b.l0 + b.u0 : Int) : ℝ) / (2 : ℝ) ^ (b.s0 + 1)) with hm | hm
    · exact Or.inl ⟨by rw [hhalf]; exact hl0, hm, hl1, hu1, hl2, hu2⟩
    · exact Or.inr ⟨hm, by rw [hhalf]; exact hu0, hl1, hu1, hl2, hu2⟩
  | 1 =>
    simp only [splitBox, inBox]
    rcases le_total (x 1) (((b.l1 + b.u1 : Int) : ℝ) / (2 : ℝ) ^ (b.s1 + 1)) with hm | hm
    · exact Or.inl ⟨hl0, hu0, by rw [hhalf]; exact hl1, hm, hl2, hu2⟩
    · exact Or.inr ⟨hl0, hu0, hm, by rw [hhalf]; exact hu1, hl2, hu2⟩
  | _ + 2 =>
    simp only [splitBox, inBox]
    rcases le_total (x 2) (((b.l2 + b.u2 : Int) : ℝ) / (2 : ℝ) ^ (b.s2 + 1)) with hm | hm
    · exact Or.inl ⟨hl0, hu0, hl1, hu1, by rw [hhalf]; exact hl2, hm⟩
    · exact Or.inr ⟨hl0, hu0, hl1, hu1, hm, by rw [hhalf]; exact hu2⟩

private lemma checkTree_sound (t : KDTree) : ∀ (b : Box), checkTree b t = true →
    ∀ {c : Fin 5 → ℝ}, c ∈ Tf076GroundEmbed.candSet →
      inBox b (fun i : Fin 3 => cfFun (field5 c) i.val) → c = cStar := by
  induction t with
  | leaf cert =>
    intro b hchk c hc hmem
    cases cert with
    | refBall =>
      exact checkRefBall_sound b hchk hc hmem
    | moment kind p0 p1 p2 =>
      exact (checkMoment_sound b kind p0 p1 p2 hchk hc hmem).elim
    | schur sp y =>
      exact (checkSchur_sound b sp y hchk (field5 c) (minSet_all_modes hc) hmem).elim
  | split axis l r ihl ihr =>
    intro b hchk c hc hmem
    dsimp only [checkTree] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases splitBox_mem b axis _ hmem with hL | hR
    · exact ihl _ hchk.1 hc hL
    · exact ihr _ hchk.2 hc hR

theorem minSet_eq_cStar : ∀ c ∈ Tf076GroundEmbed.candSet, c = cStar :=
  fun _ hc => checkTree_sound rootTree rootBox cert_root_ok hc (minSet_mem_rootBox hc)

/-! ### Section 2: Unique Radial Potential VStar and Equivalence with Ground States -/

noncomputable def vfR (r : NNReal) : ℝ := (1 + (r : ℝ) ^ 2 / 100)⁻¹

noncomputable def tpR (r : NNReal) : ISet :=
  ⟨max (-1) (min 1 (2 * vfR r - 1)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

noncomputable def VStar (r : NNReal) : ℝ := vfR r * WStarField (tpR r)

private lemma continuous_vfR : Continuous vfR := by
  unfold vfR
  have hden : Continuous (fun r : NNReal => 1 + (r : ℝ) ^ 2 / 100) := by fun_prop
  exact hden.inv₀ fun r => by positivity

private lemma continuous_tpR : Continuous tpR := by
  unfold tpR
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun r : NNReal => 2 * vfR r - 1) := (continuous_const.mul continuous_vfR).sub continuous_const
  exact continuous_const.max (continuous_const.min h1)

private lemma continuous_VStar : Continuous VStar :=
  continuous_vfR.mul (WStarField.continuous.comp continuous_tpR)

private lemma vfR_tendsto_zero : Tendsto vfR atTop (nhds 0) := by
  have hr : Tendsto (fun r : NNReal => (r : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b.toNNReal, fun r hr => by
      have h1 : b ≤ (b.toNNReal : ℝ) := Real.le_coe_toNNReal b
      have h2 : (b.toNNReal : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith⟩
  have hsq : Tendsto (fun r : NNReal => (r : ℝ) ^ 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hr (max 1 b)
      refine ⟨N, fun r hr' => ?_⟩
      have hge := hN r hr'
      have hge1 : 1 ≤ (r : ℝ) := le_trans (le_max_left _ _) hge
      have hgeb : b ≤ (r : ℝ) := le_trans (le_max_right _ _) hge
      nlinarith
  have hden : Tendsto (fun r : NNReal => 1 + (r : ℝ) ^ 2 / 100) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hsq (100 * b)
      refine ⟨N, fun r hr' => ?_⟩
      have hge := hN r hr'; linarith
  exact tendsto_inv_atTop_zero.comp hden

private lemma VStar_asymp :
    ∃ L : ℝ, Tendsto (fun r : NNReal => (1 + (r : ℝ) ^ 2) * VStar r) atTop (nhds L) := by
  refine ⟨100 * WStarField ⟨-1, by norm_num, by norm_num⟩, ?_⟩
  have h1 : Tendsto (fun r : NNReal => (1 + (r : ℝ) ^ 2) * vfR r) atTop (nhds 100) := by
    have hrew : (fun r : NNReal => (1 + (r : ℝ) ^ 2) * vfR r) = fun r => 100 - 99 * vfR r := by
      ext r; dsimp only [vfR]
      have hpos : 0 < 1 + (r : ℝ) ^ 2 / 100 := by positivity
      field_simp [hpos.ne']; ring
    rw [hrew]
    simpa using (tendsto_const_nhds (x := (100 : ℝ))).sub (vfR_tendsto_zero.const_mul 99)
  have h2 : Tendsto tpR atTop (nhds (⟨-1, by norm_num, by norm_num⟩ : ISet)) := by
    rw [tendsto_subtype_rng]
    dsimp only [tpR]
    have ht : Tendsto (fun r : NNReal => 2 * vfR r - 1) atTop (nhds (-1)) := by
      simpa using (vfR_tendsto_zero.const_mul 2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hmin : Tendsto (fun r : NNReal => min (1 : ℝ) (2 * vfR r - 1)) atTop (nhds (-1)) := by
      have hm := (tendsto_const_nhds (x := (1 : ℝ))).min ht
      simpa [min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] using hm
    have hmax := (tendsto_const_nhds (x := (-1 : ℝ))).max hmin
    simpa [max_self] using hmax
  have h3 : Tendsto (fun r : NNReal => WStarField (tpR r)) atTop
      (nhds (WStarField ⟨-1, by norm_num, by norm_num⟩)) :=
    (WStarField.continuous.tendsto _).comp h2
  have hprod := h1.mul h3
  refine hprod.congr fun r => ?_
  dsimp only [VStar]; ring

private lemma VStar_bounded :
    ∃ C₀ : ℝ, ∀ r : NNReal, |(1 + (r : ℝ) ^ 2) * VStar r| ≤ C₀ := by
  refine ⟨100 * ‖WStarField‖, fun r => ?_⟩
  have hrew : (1 + (r : ℝ) ^ 2) * VStar r = ((1 + (r : ℝ) ^ 2) * vfR r) * WStarField (tpR r) := by
    dsimp only [VStar]; ring
  rw [hrew, abs_mul]
  have hpos : 0 < 1 + (r : ℝ) ^ 2 / 100 := by positivity
  have hvf_nn : 0 ≤ (1 + (r : ℝ) ^ 2) * vfR r := by dsimp only [vfR]; positivity
  have hvf_le : (1 + (r : ℝ) ^ 2) * vfR r ≤ 100 := by
    dsimp only [vfR]
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    nlinarith [sq_nonneg (r : ℝ)]
  rw [abs_of_nonneg hvf_nn]
  have hW_le : |WStarField (tpR r)| ≤ ‖WStarField‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm WStarField (tpR r)
  exact mul_le_mul hvf_le hW_le (abs_nonneg _) (by norm_num)

private lemma K_eq_KFun (x : TfcRoute251.X3) :
    (if x = 0 then (0 : ℝ) else (2 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) = TfcRoute251.KFun x := by
  rw [TfcRoute251.KFun_eq x]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right hx, one_div]

private lemma VStar_at_norm (x : TfcRoute251.X3) :
    VStar ‖x‖₊ = TfcRoute251.vfFun x * WStarField (TfcRoute251.tpFun x) := by
  have hvf : vfR ‖x‖₊ = TfcRoute251.vfFun x := by
    dsimp only [vfR, TfcRoute251.vfFun]; simp
  have htp : tpR ‖x‖₊ = TfcRoute251.tpFun x := by
    apply Subtype.ext
    dsimp only [tpR, TfcRoute251.tpFun]
    rw [hvf]
  dsimp only [VStar]
  rw [hvf, htp]

private lemma radial_eq_of_ae_eq {V W : NNReal → ℝ} (hV : Continuous V) (hW : Continuous W)
    (hae : ∀ᵐ x : TfcRoute251.X3 ∂volume, V ‖x‖₊ = W ‖x‖₊) : V = W := by
  have hcf : Continuous (fun x : TfcRoute251.X3 => V ‖x‖₊) := hV.comp continuous_nnNorm
  have hcg : Continuous (fun x : TfcRoute251.X3 => W ‖x‖₊) := hW.comp continuous_nnNorm
  have heq : (fun x : TfcRoute251.X3 => V ‖x‖₊) = fun x => W ‖x‖₊ :=
    MeasureTheory.Measure.eq_of_ae_eq hae hcf hcg
  funext r
  let x : TfcRoute251.X3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(r : ℝ), 0, 0]
  have hnorm : ‖x‖₊ = r := by
    apply NNReal.eq
    change ‖x‖ = (r : ℝ)
    have hsq : ‖x‖ ^ 2 = (r : ℝ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Fin.sum_univ_three]
      change (r : ℝ) * (r : ℝ) + 0 * 0 + 0 * 0 = (r : ℝ) ^ 2
      ring
    nlinarith [norm_nonneg x, r.coe_nonneg]
  have hx := congrFun heq x
  rwa [hnorm] at hx

end Tf076

set_option maxHeartbeats 1600000 in
theorem Conjectures.Tfc.Tf076 : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3)
    let K : X → ℝ := fun x =>
      if x = 0 then 0 else (2 * Real.pi^2 * ‖x‖^2)⁻¹
    let rho : (X → ℝ) → X → ℝ := fun u x => |u x|^((3 : ℝ)/2)
    let I : (X → ℝ) → X → ℝ := fun f x => ∫ y : X, K (x-y) * f y
    let D : (X → ℝ) → (X → ℝ) → ℝ := fun f g =>
      ∫ x : X, (I g x) * f x
    let C : ℝ → (X → ℝ) → ℝ := fun q u =>
      (∫ x : X, |u x|^2)/2 + (∫ x : X, |u x|^q)/q
    let E : ℝ → (X → ℝ) → ℝ := fun q u => C q u - D (rho u) (rho u)/3
    let P : ℝ → (X → ℝ) → ℝ := fun q u => 3*C q u - 4*D (rho u) (rho u)/3
    let admissible : ℝ → (X → ℝ) → Prop := fun q u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] fun _ => 0) ∧ P q u = 0
    let stationary : ℝ → (X → ℝ) → Prop := fun q u =>
      admissible q u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = I (rho u) x * (u x)^((1 : ℝ)/2))
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ w : NNReal → ℝ, Antitone w ∧ u =ᵐ[MeasureTheory.volume] fun x => w ‖x‖₊
    let ground : ℝ → (X → ℝ) → Prop := fun q u =>
      stationary q u ∧ centered u ∧ ∀ w, admissible q w → E q u ≤ E q w
    let G : Set (NNReal → ℝ) := {V | Continuous V ∧
      (∃ L : ℝ, Filter.Tendsto (fun r : NNReal => (1+(r : ℝ)^2)*V r) Filter.atTop (nhds L)) ∧
      (∃ C₀ : ℝ, ∀ r : NNReal, |(1+(r : ℝ)^2)*V r| ≤ C₀) ∧
      (∃ u, ground 4 u ∧ ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊)}
    (∀ u, ground 4 u → ∃ V ∈ G, ∀ᵐ x ∂MeasureTheory.volume, I (rho u) x = V ‖x‖₊) ∧
    G.Finite ∧ (∀ V ∈ G, ∃ δ > 0, ∀ W ∈ G,
      (∀ r : NNReal, |(1+(r : ℝ)^2)*(W r - V r)| < δ) → W = V) ∧
      (∀ V ∈ G, ∀ W ∈ G, V 0 = W 0 → V = W)) := by
  classical
  open MeasureTheory in
  intro X K rho I D C E P admissible stationary centered ground G
  -- Bridge predicates to TfcRoute251
  have hK_eq : K = TfcRoute251.KFun := funext Tf076.K_eq_KFun
  have hI_eq (u : X → ℝ) (x : X) : I (rho u) x = TfcRoute251.potentialFun u x := by
    dsimp only [I, rho, TfcRoute251.potentialFun]; rw [hK_eq]
  have hD_eq (u : X → ℝ) : D (rho u) (rho u) = TfcRoute251.DFun u := by
    dsimp only [D, TfcRoute251.DFun]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [hI_eq u x]
  have hC_eq (u : X → ℝ) : C 4 u = TfcRoute251.CFun u := rfl
  have hE_eq (u : X → ℝ) : E 4 u = TfcRoute251.EFun u := by
    dsimp only [E, TfcRoute251.EFun]; rw [hC_eq, hD_eq]; ring
  have hP_eq (u : X → ℝ) : P 4 u = TfcRoute251.PFun u := by
    dsimp only [P, TfcRoute251.PFun]; rw [hC_eq, hD_eq]; ring
  have hadm_iff (u : X → ℝ) : admissible 4 u ↔ TfcRoute251.admissibleFun u := by
    dsimp only [admissible, TfcRoute251.admissibleFun]; rw [hP_eq]
  have hcent_iff (u : X → ℝ) : centered u ↔ TfcRoute251.decFun 0 u := by
    constructor
    · rintro ⟨w, hw, hu⟩
      refine ⟨fun r => w r.toNNReal, fun r1 hr1 r2 hr2 hle => hw (Real.toNNReal_le_toNNReal hle), ?_⟩
      filter_upwards [hu] with x hx
      rw [hx, sub_zero, show (‖x‖).toNNReal = ‖x‖₊ from NNReal.eq (by simp)]
    · rintro ⟨g, hg, hu⟩
      refine ⟨fun r => g (r : ℝ), fun r1 r2 hle => hg r1.coe_nonneg r2.coe_nonneg (by exact_mod_cast hle), ?_⟩
      filter_upwards [hu] with x hx
      rw [hx, sub_zero]; rfl
  have hground_iff (u : X → ℝ) : ground 4 u ↔ TfcRoute251.groundFun u ∧ TfcRoute251.decFun 0 u := by
    have hstat_eq (u : X → ℝ) :
        (∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = I (rho u) x * (u x) ^ ((1 : ℝ) / 2)) ↔
        (∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = TfcRoute251.potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1)) := by
      have hexp : (3 / 2 : ℝ) - 1 = (1 : ℝ) / 2 := by norm_num
      simp_rw [hI_eq, hexp]
    constructor
    · rintro ⟨⟨hadm, hnn, hstat⟩, hcent, hmin⟩
      refine ⟨⟨(hadm_iff u).mp hadm, hnn, (hstat_eq u).mp hstat, fun w hw => ?_⟩, (hcent_iff u).mp hcent⟩
      rw [← hE_eq u, ← hE_eq w]
      exact hmin w ((hadm_iff w).mpr hw)
    · rintro ⟨⟨hadm, hnn, hstat, hmin⟩, hdec⟩
      refine ⟨⟨(hadm_iff u).mpr hadm, hnn, (hstat_eq u).mpr hstat⟩, (hcent_iff u).mpr hdec, fun w hw => ?_⟩
      rw [hE_eq u, hE_eq w]
      exact hmin w ((hadm_iff w).mp hw)
  -- Use Tf076GroundEmbed + Tf076RefBoost + Tf076.minSet_eq_cStar
  have hground_embed (u : X → ℝ) (hu : ground 4 u) :
      ∀ᵐ x ∂volume, I (rho u) x = Tf076.VStar ‖x‖₊ := by
    obtain ⟨hg, hd⟩ := (hground_iff u).mp hu
    obtain ⟨c, hlegal, hem, hA⟩ := Tf076GroundEmbed.ground_legal hg hd
    have hE_eq_min : TfcRoute251.EFun u = Tf076GroundEmbed.minimumEnergy :=
      Tf076GroundEmbed.ground_eq_minimum hg
    have hA_le : Route256Part02Helpers.AFun c ≤ 250 * Real.pi ^ 2 * (41827 / 1000000) := by
      rw [hA, hE_eq_min]; exact Tf076RefBoost.minimumEnergy_le_41827
    have hc : c ∈ Tf076GroundEmbed.candSet := Tf076GroundEmbed.mem_candSet_of_legal hlegal hA_le
    have hc_eq : c = Route255Cert.cStar := Tf076.minSet_eq_cStar c hc
    rw [hc_eq, show TfcRoute251.field 5 Route255Cert.cStar = Route255Cert.WStarField from Route255Cert.field5_cStar] at hem
    filter_upwards [hem] with x hx
    rw [hI_eq u x, hx, Tf076.VStar_at_norm x]
  have hG_eq_VStar : ∀ V ∈ G, V = Tf076.VStar := by
    intro V hV
    obtain ⟨hV_cont, _, _, u, hu, hVu⟩ := hV
    have huS := hground_embed u hu
    refine Tf076.radial_eq_of_ae_eq hV_cont Tf076.continuous_VStar ?_
    filter_upwards [hVu, huS] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hG_sub : G ⊆ {Tf076.VStar} := fun V hV => Set.mem_singleton_iff.mpr (hG_eq_VStar V hV)
  refine ⟨fun u hu => ⟨Tf076.VStar,
    ⟨Tf076.continuous_VStar, Tf076.VStar_asymp, Tf076.VStar_bounded, ⟨u, hu, hground_embed u hu⟩⟩,
    hground_embed u hu⟩, ?_, ?_, ?_⟩
  · exact (Set.finite_singleton Tf076.VStar).subset hG_sub
  · intro V hV
    refine ⟨1, zero_lt_one, fun W hW _ => ?_⟩
    rw [hG_eq_VStar W hW, hG_eq_VStar V hV]
  · intro V hV W hW _
    rw [hG_eq_VStar V hV, hG_eq_VStar W hW]
