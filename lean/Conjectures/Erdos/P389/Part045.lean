import Conjectures.Erdos.P389.Part044


               
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

                                                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_local_lift (X : ℕ) (Q : Finset ℕ) (a δ ε : ℝ) (φ : ℕ → ℂ) : Prop :=
  ∃ (I U V : Type) (_ : Fintype I) (_ : Fintype U) (_ : Fintype V)
    (L : ℝ) (_ : Fact (0 < L)) (A : I × U → ℕ) (T : I × U → ℝ) (η b C : ℝ) (K : ℕ)
    (F : I × U → AddCircle L → ℂ) (M : ℕ → Matrix V U ℂ)
    (D : I × U → ℕ) (W : I × U → ℝ → ℕ → ℂ),
    1 ≤ L ∧ L ≤ (X:ℝ)^δ ∧ (Fintype.card U:ℝ) ≤ (X:ℝ)^δ ∧
    (∀ i, X ≤ A i ∧ A i ≤ e396_B X ∧ (A i:ℝ)⁻¹ ≤ T i ∧ T i ≤ 1) ∧
    Real.log (e396_B X) + 1 ≤ Real.log X + L ∧
    0 < K ∧ 2*(K:ℝ) ≤ (X:ℝ)^a ∧
    e396_mellin_L2 F ∧ e396_mellin_energy F ≤ (X:ℝ)^δ ∧
    0 ≤ C ∧ (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift F (L / (4*N)) - F) ≤ C / N) ∧
    e396_mellin_loss Q M F b ∧
    (∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ) ∧
    (∀ i, ∀ h ∈ Set.Ioc 0 (T i), ∀ r < D i, ‖W i h r‖ ≤ 1) ∧
    (∀ i, ∀ r < D i, IntegrableOn (fun h => W i h r) (Set.Ioc 0 (T i))) ∧
    0 < η ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n - e396_local_profile A T D W F n‖) +
      (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * (2 * C / K + b)) ≤ ε

variable {X R : ℕ} {Q : Finset ℕ} {a δ ε θ : ℝ} {φ : ℕ → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_local_lift.approx (hf : e396_local_lift X Q a (min θ (δ/2)) ε φ)
    (hX : 0 < X) (hδ : 0 < δ)
    (hne : Q.Nonempty) (hp : ∀ p ∈ Q, p.Prime) (hR : ∀ p ∈ Q, p ≤ 2*R)
    (hj : ∃ j : ℕ, ∀ L ∈ Set.Icc (1:ℝ) ((X:ℝ)^θ), ∀ K : ℕ, (K:ℝ) ≤ (X:ℝ)^a →
        ∀ d : ℕ, (d:ℝ) ≤ (X:ℝ)^θ →
          (d:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) / (Q.card:ℝ)^j ≤
            (X:ℝ)^(δ/2)) :
    ∃ Z, e396_MellinCut X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤ ε := by
  obtain ⟨I,U,V,hI,hU,hV,L,hl,A,T,η,b,C,K,F,M,D,W,hL,hLu,hd,hT,hw,hk,hK,
    hF,hE,hC,hc,hb,hD,hW,hm,hη,he⟩ := hf
  obtain ⟨j,hj⟩ := hj
  obtain ⟨S,hS,hcard,hres⟩ := e396_mellin_bundle hp hne hR hb hL hk j hF hC hc
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have h1 := Real.rpow_le_rpow_of_exponent_le hx (min_le_left θ (δ/2))
  have h2 := Real.rpow_le_rpow_of_exponent_le hx (min_le_right θ (δ/2))
  have h3 := h2.trans (Real.rpow_le_rpow_of_exponent_le hx (half_le_self hδ.le))
  have h4 := hj L ⟨hL,hLu.trans h1⟩ K (by linarith only [hK,Nat.cast_nonneg (α := ℝ) K])
    _ (hd.trans h1)
  have he' : (S.card:ℝ) * e396_mellin_energy F ≤ (X:ℝ)^δ := by
    refine le_trans (mul_le_mul (hcard.trans h4) (hE.trans h2) ?_ (by positivity)) ?_
    · exact sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    exact le_of_eq (by rw [← Real.rpow_add (by positivity), add_halves])
  obtain ⟨Z,hZ,hz⟩ := e396_local_return_mean hX hT hw hF hL hK hS he'
    D (fun i => ⟨(hD i).1,(hD i).2.trans h3⟩) W hW hm hη φ le_rfl
  have hh := lowDigitHarm_nonneg X (e396_B X)
  refine ⟨Z,hZ,hz.trans (le_trans ?_ he)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hres (by positivity))) (by positivity))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.localLift (w : E396Window) (Q : ℕ → Finset ℕ) (B : w.A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ X in w.base,
    e396_local_lift X (Q X) a δ ε (fun n => (B.val X n:ℂ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.sparse_of_local {w : E396Window} {d u : ℕ} {F B : w.A}
    {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}
    (hQ : w.StableBand F H R Q) (hF : w.SuperProjection d u H F) (hb : w.localLift Q B) :
    w.mellinCut B := by
  intro ε hε
  obtain ⟨a,ha⟩ := hb ε hε
  refine ⟨a,fun δ hδ => ?_⟩
  obtain ⟨θ,hθ,hm⟩ := hQ.mellin_matrix_cost hF a (δ/2) (half_pos hδ)
  filter_upwards [hm,ha (min θ (δ/2)) (lt_min hθ (half_pos hδ)),
    w.cofinal (eventually_gt_atTop 0)] with X he hl hX
  exact hl.approx hX hδ he.1 he.2.1 he.2.2.1 he.2.2.2


                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_local_input : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ u₀ : ℕ, ∃ u ≥ u₀,
  ∀ (w : E396Window), w.harmonic e396_B → ∀ (T : ℕ → ℕ) (F : w.A),
    w.SuperProjection (2^d+2) u T F →
    ∀ (R : ℕ → ℕ) (Q : ℕ → Finset ℕ), w.StableBand F T R Q →
    ∃ B ∈ w.tests (2^d+2) w.superScale, w.localLift Q B ∧
      w.E ((F - w.E (w.Y u) • (1:w.A))*B) ≠ 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_stationary_of_local (h : e396_local_input) : e396_cut_stationary_input := by
  intro d hd u₀
  obtain ⟨u,hu,hu'⟩ := h d hd u₀
  refine ⟨u,hu,?_⟩
  intro w hw T F hF R Q hQ
  obtain ⟨B,hB,hb,he⟩ := hu' w hw T F hF R Q hQ
  exact ⟨B,hB,hQ.sparse_of_local hF hb,he⟩
end
end

                   
section
open Filter Topology Finset

variable {w : E396Window} {F : w.A} {k : ℕ}

                                                             
                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.roughResidualZero (w : E396Window) (F : w.A) : Prop :=
  ∀ (u : ℕ) {k : ℕ}, 0 < k → Tendsto (fun X => lowDigitRAvg X (e396_B X)
      (fun n => e396_residual u k X n * F.val X n)) w.base (𝓝 0)

open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.roughResidualZero.estimate (hs : w.roughResidualZero F)
    (hw : w.harmonic e396_B) (u : ℕ) (hk : 0 < k)
    (C : ℝ) (hf : ∀ X n, |F.val X n| ≤ C) :
    |w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F)| ≤
      C * (2 * (4 * (Real.exp (e396_roughC u) * (e396_roughC u / (k:ℝ))))) := by
  let μ := w.E (w.Y u)
  let Y (X n : ℕ) : ℝ := if e396_SmoothAt u X n then 1 else 0
  let V := (w.Y u - μ • (1:w.A))*F
  let J := 4 * (Real.exp (e396_roughC u) * (e396_roughC u / (k:ℝ)))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hl := ((w.limit V).sub (hs u hk)).abs
  rw [sub_zero] at hl
  have hm : Tendsto (fun X => |μ-lowDigitRAvg X (e396_B X) (Y X)|) w.base (𝓝 0) := by
    simpa only [sub_self, abs_zero, μ, Y] using ((tendsto_const_nhds (x := μ)).sub
      (hw.smooth_mean u)).abs
  have hd : Tendsto (fun X => 1 / lowDigitHarm X (e396_B X)) w.base (𝓝 0) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop e396_B_long).mono_left w.cofinal
  have hr := ((hm.add hd).const_add (2*J)).const_mul C
  rw [zero_add,add_zero] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hw,w.cofinal (e396_roughR_scale hk),
    w.cofinal (e396_rough_window u k hk),w.cofinal (e396_rough_alpha u k hk),
    w.cofinal e396_B_long.pos] with X hw' hr' hX hα hpos
  let D := X / e396_roughR k X
  have ha : |lowDigitRAvg X (e396_B X) (Y X) - e396_roughAlpha u X D| ≤
      J + 1 / lowDigitHarm X (e396_B X) := hα _ hr'.1 hr'.2.1
  have he := (hX _ hr'.1 hr'.2.1).2.2
  rw [hw']
  have hv : (fun n : ℕ => V.val X n) = fun n : ℕ => (Y X n - μ)*F.val X n := by
    funext n
    simp [V,E396Window.Y,Y]
  rw [hv]
  refine (e396_residual_error hpos (Y X) (e396_roughApprox u X D)
    (fun n => F.val X n) (e396_roughAlpha u X D) μ C (fun n => hf _ _)).trans ?_
  refine mul_le_mul_of_nonneg_left ((add_le_add he
    ((abs_sub_le μ _ _).trans (add_le_add le_rfl ha))).trans ?_) hc
  change J + (|μ - lowDigitRAvg X (e396_B X) (Y X)| + (J + 1 / _)) ≤ _
  exact le_of_eq (by ring)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.roughResidualZero.orth (hs : w.roughResidualZero F)
    (hw : w.harmonic e396_B) (u : ℕ) (hb : w.bounded F) :
    w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F) = 0 := by
  obtain ⟨C,hC⟩ := hb
  have ht := (((tendsto_const_nhds (x := e396_roughC u)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.exp (e396_roughC u)) |>.const_mul 4
    |>.const_mul 2 |>.const_mul C)
  simp only [mul_zero] at ht
  apply abs_eq_zero.mp
  exact le_antisymm (ge_of_tendsto ht ((eventually_gt_atTop 0).mono
    fun _ hk => hs.estimate hw u hk C hC)) (abs_nonneg _)
end

            
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_cut_raw {X L Y : ℕ} (hL : X ≤ L) (f : ℕ → ℂ) :
    lowDigitRaw X Y (fun n => if L ≤ n then f n else 0) = lowDigitRaw L Y f := by
  have he : (Ico X Y).filter (fun n => L ≤ n) = Ico L Y := by
    ext n
    simp only [mem_filter,mem_Ico]
    omega
  simp only [lowDigitRaw,mul_ite,mul_zero,← sum_filter,he]

                                                                    
                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_log_cut_sub {X L Y : ℕ} (hL : X ≤ L) (hY : L ≤ Y)
    (hmass : 2 ≤ lowDigitHarm X Y) {f : ℕ → ℂ} {E : ℝ}
    (hu : ‖lowDigitRaw X Y f‖ ≤ E) (hv : ‖lowDigitRaw X L f‖ ≤ E) :
    ‖lowDigitAvg X Y (fun n => if L ≤ n then f n else 0)‖ ≤ E := by
  have he : lowDigitRaw L Y f = lowDigitRaw X Y f - lowDigitRaw X L f := by
    unfold lowDigitRaw
    rw [← sum_Ico_consecutive _ hL hY,add_sub_cancel_left]
  rw [lowDigitAvg_eq,e396_log_cut_raw hL,he,norm_div,
    Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  rw [div_le_iff₀ (by linarith : 0 < lowDigitHarm X Y)]
  refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hmass ((norm_nonneg _).trans hu)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_cut_low {X Y L D r : ℕ} (hX : 0 < X) (hD : 0 < D) (hr : r < D)
    (hmass : 1 ≤ lowDigitHarm X Y) (hL : X ≤ L) (hY : L ≤ Y) (t : ℝ) :
    ‖lowDigitAvg X Y (fun n => if L ≤ n then
        (if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0) else 0)
     - (D:ℂ)⁻¹ * lowDigitAvg X Y (fun n => if L ≤ n then lowDigitChar (t*Real.log n) else 0)‖ ≤
      4 * (1+8*|t|) / X := by
  have hL' := hX.trans_le hL
  let f (n : ℕ) := (n:ℂ)⁻¹ * lowDigitChar (t * Real.log n)
  have he := e396_residue_abel hL' hY hD hr f (C:=1+8*|t|) (by linarith [abs_nonneg t])
    (by simp [f,lowDigitChar_norm])
    (fun n hn => e396_logweight_diff t n (hL'.trans_le (mem_Ico.mp hn).1))
  rw [lowDigitAvg_eq,lowDigitAvg_eq,e396_log_cut_raw hL,e396_log_cut_raw hL,
    ← mul_div_assoc,←sub_div,norm_div,Complex.norm_of_nonneg (lowDigitHarm_nonneg _ _)]
  apply (div_le_self (norm_nonneg _) hmass).trans
  simp only [lowDigitRaw,mul_ite,mul_zero]
  exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hL))



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_logavg_cut_uniform (κ A : ℝ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (X:ℝ)^A →
      ∀ D r Y : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^(1-κ) → Y ≤ X^2 →
      2 ≤ lowDigitHarm X Y → ∀ L : ℕ, X ≤ L → L ≤ Y →
      ‖lowDigitAvg X Y (fun n => if L ≤ n then
          (if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0) else 0)
       - (D:ℂ)⁻¹ * lowDigitAvg X Y (fun n => if L ≤ n then lowDigitChar (t*Real.log n) else 0)‖ ≤
         (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  let α := min κ 1
  let δ := α/2
  have hα : 0 < α := lt_min hκ zero_lt_one
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,he⟩ := e396_logsum_residue δ α A hδ hα
  let ε := min δ η / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hh : 0 < δ-ε := by unfold ε; linarith [min_le_left δ η]
  have hh' : 0 < η-ε := by unfold ε; linarith [min_le_right δ η]
  have htend (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [he,eventually_gt_atTop 0,
    (htend _ hh).eventually (eventually_ge_atTop 36),
    (htend _ hh').eventually (eventually_ge_atTop 2)]
    with X hx hX hl hh t ht D r Y hD hr hmod hY hmass L hL hLY
  have hm := hmod.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX : 1 ≤ (X:ℝ))
    (sub_le_sub_left (show α ≤ κ from min_le_left _ _) 1))
  by_cases hs : (X:ℝ)^δ ≤ |t|
  · have h1 : (1:ℝ) ≤ (X:ℝ)^(1-α) :=
      Real.one_le_rpow (by exact_mod_cast hX) (sub_nonneg.mpr (min_le_right _ _))
    have hu (D r : ℕ) (hD : 0 < D) (hr : r < D) (hd : (D:ℝ) ≤ (X:ℝ)^(1-α)) :=
      e396_log_cut_sub hL hLY hmass (hx t hs ht D r Y hD hr hd hY)
        (hx t hs ht D r L hD hr hd (hLY.trans hY))
    have hg := hu 1 0 (by decide) (by decide) (by simpa using h1)
    simp only [Nat.ModEq,Nat.mod_one,ite_true,Nat.cast_one,inv_one,one_mul] at hg
    refine (norm_sub_le _ _).trans ((add_le_add (hu D r hD hr hm) ?_).trans
      (e396_logavg_high_absorb hX hh))
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  · have hm' : (D:ℝ) ≤ (X:ℝ)^(1 - 2*δ) := by rw [show 2*δ = α by unfold δ;ring]; exact hm
    exact (e396_logavg_cut_low hX hD hr (by linarith) hL hLY t).trans
      (e396_logavg_low_absorb hX hD hδ hm' (le_of_not_ge hs) hl)
end

                   
section
open Filter Topology Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_rough_twist_cut (u : ℕ) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ R : ℕ, (X:ℝ)^κ ≤ R → R ≤ X →
      ∀ t : ℝ, |t| ≤ (X:ℝ)^A → ∀ D r : ℕ, 0 < D → r < D → (D:ℝ) ≤ (X:ℝ)^ε →
        ∀ L : ℕ, X ≤ L → L ≤ e396_B X →
        ‖lowDigitAvg X (e396_B X) (fun n => if L ≤ n ∧ n ≡ r [MOD D] then
          ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) *
          lowDigitChar (t*Real.log n) else 0)‖ ≤ (D:ℝ)⁻¹ * (X:ℝ)^(-ε) := by
  obtain ⟨η,hη,hh⟩ := e396_logavg_cut_uniform (κ/2) A (by positivity)
  let ε := min (η/2) (min (1 / ((u:ℝ)+1)) (κ/2))
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 / ((u:ℝ)+1) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ κ/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε₃ : 0 < η - ε := sub_pos.mpr
    ((show ε ≤ η/2 from min_le_left _ _).trans_lt (half_lt_self hη))
  have htend : Tendsto (fun X : ℕ => (X:ℝ)^(η-ε)) atTop atTop :=
    (tendsto_rpow_atTop hε₃).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh,eventually_gt_atTop 1,hlog.eventually_ge_atTop 1,
    htend.eventually_ge_atTop (Real.exp (e396_roughC u) * 2),
    e396_B_pow_le 1 1,e396_B_long.eventually (eventually_ge_atTop 2)]
    with X huni hX hl hx hB hH R hR hRX t ht D r hD hr hmod L hL hLY
  rw [one_mul,pow_one] at hB
  have hX0 : 0 < X := by omega
  have hR0 : 0 < R := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^κ) hR)
  have hMR : 1 ≤ X/R := (Nat.one_le_div_iff hR0).mpr hRX
  obtain ⟨hcop,hsize⟩ := e396_rough_scale hX0 hε hε₁ hε₂ hR hmod
  have hmod' : (D:ℝ) ≤ (X:ℝ)^(1-κ/2) := by simpa using hsize 1 hMR
  have hm := e396_rough_mass (u:=u) hX hl (show 0 < X/R from hMR)
    (((Nat.div_le_self _ _).trans (e396_B_ge X)).trans hB)
  let f := fun n : ℕ => if L ≤ n then lowDigitChar (t*Real.log n) else 0
  let g := fun n : ℕ => if L ≤ n then
    (if n ≡ r [MOD D] then lowDigitChar (t*Real.log n) else 0) else 0
  have hg := huni t ht D r _ hD hr hmod' hB hH L hL hLY
  have he (n : ℕ) :
      (if L ≤ n ∧ n ≡ r [MOD D] then
        ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) *
          lowDigitChar (t*Real.log n) else 0) =
      ((e396_roughApprox u X (X/R) n - e396_roughAlpha u X (X/R) : ℝ):ℂ) * g n := by
    by_cases h : L ≤ n <;> simp [h,g,mul_ite]
  simp_rw [he]
  refine le_trans (e396_rough_twist_bound (E:=2 * ((D:ℝ)⁻¹ * (X:ℝ)^(-η)))
    g (by positivity) hm ?_) (e396_rough_absorb hX0 hx)
  intro d hd
  have hd0 : 0 < d := (e396_rough_mem.mp hd).1
  obtain ⟨s,hs,hs'⟩ := e396_logavg_crt (r:=r) hD hd0 (e396_rough_coprime hd hD hcop)
  have hh' := huni t ht (D*d) s _ (Nat.mul_pos hD hd0) hs
    (hsize d (e396_rough_mem.mp hd).2.1) hB hH L hL hLY
  have he' (n : ℕ) : (if d ∣ n then g n else 0) =
      (if L ≤ n then
        (if n ≡ s [MOD D*d] then lowDigitChar (t*Real.log n) else 0) else 0) := by
    unfold g
    simp only [hs' n]
    split_ifs <;> first | rfl | tauto
  simp_rw [he']
  exact e396_rough_twist_pair f g _ hg hh'
end

              
section
open Filter Topology Finset

variable {w : E396Window} {F : w.A}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mellinCut.residual (hs : w.mellinCut F) : w.roughResidualZero F := by
  intro u k hk
  let C := (2:ℝ)^(2*u) + Real.exp (e396_roughC u)
  have hc : 0 < C := by unfold C; positivity
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨A,hA⟩ := hs (η/2/C) (by positivity)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨ε,hε,he⟩ := e396_rough_twist_cut u (1/(2*(k:ℝ))) A (by positivity)
  have he' : Tendsto (fun X : ℕ => (X:ℝ)^(-(ε/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hA _ (half_pos hε),w.cofinal (e396_residual_bound u hk),
      w.cofinal he,w.cofinal (e396_roughR_scale hk),
      w.cofinal (he'.eventually (gt_mem_nhds (half_pos hη))),
      w.cofinal (eventually_ge_atTop 1)] with X hz hb ht hr hx hX
  obtain ⟨Z,hZ,hz'⟩ := hz
  have ha := hZ.bound hX hε (e396_residual u k X) (ht _ hr.2.2.1 hr.2.2.2)
  rw [Real.dist_eq,sub_zero]
  refine (e396_residual_compare u k X C hb (fun n => F.val X n) Z).trans_lt ?_
  have hsmall := (mul_le_mul_of_nonneg_left hz' hc.le).trans_eq (mul_div_cancel₀ _ hc.ne')
  exact (add_lt_add_of_le_of_lt hsmall (ha.trans_lt hx)).trans_eq (add_halves η)



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.mellinCut.orth (hs : w.mellinCut F) (hw : w.harmonic e396_B)
    (u : ℕ) (hb : w.bounded F) :
    w.E ((w.Y u-w.E (w.Y u) • (1:w.A))*F) = 0 := hs.residual.orth hw u hb

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_cut_stationary (h : e396_cut_stationary_input) : carryInput := by
  apply carryInput_of_super
  intro d hd u₀
  obtain ⟨u,hu,hh⟩ := h d hd u₀
  refine ⟨u,hu,fun w hw => ?_⟩
  by_contra hf
  obtain ⟨T,F,hF⟩ := hw.super_obstruction hf
  obtain ⟨R,Q,hQ⟩ := hF.stable hw
  obtain ⟨B,hB,hs,hne⟩ := hh w hw T F hF R Q hQ
  have ho := hs.orth hw u hB.1
  apply hne
  rw [show (F-w.E (w.Y u) • (1:w.A))*B =
    (w.Y u-w.E (w.Y u) • (1:w.A))*B - (w.Y u-F)*B by ring,map_sub,hF.orth B hB,ho,sub_zero]
end

              
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carryInput_of_local (h : e396_local_input) : carryInput :=
  carryInput_of_cut_stationary (cut_stationary_of_local h)
end

                
section
open Filter MeasureTheory Topology

noncomputable section

variable {α ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
    {N : α → ℕ} {g : α → ℝ → ι → ℝ} {f k : α → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isOpen_detect (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) :
    IsOpen {U : Ultrafilter α | G.Detect U N g f} := by
  convert (G.isClosed_orth N g hf).isOpen_compl using 1
  ext U
  simp only [Set.mem_ofPred,Detect,Set.mem_compl_iff]
  push Not
  exact Iff.rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.approx_iff_trialInf (hf : E396UnitBound f) :
    G.Approx U N g f ↔ G.trialInf N g f U = 0 := by
  constructor
  · intro ha
    refine le_antisymm (le_of_forall_pos_le_add fun δ hd => ?_) ?_
    · obtain ⟨p,hp,hδ⟩ := ha _ hd
      rw [zero_add]
      exact (trialInf_le hf p hp).trans hδ.le
    · exact le_ciInf fun j =>
        E396Distance.nonneg (hf.bound U N) (G.trial_sees U N g j).bound
  intro he ε hε
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty
    (fun j => E396Distance U N f (G.trial N g j))) (he.trans_lt hε)
  exact ⟨_,G.trial_sees U N g j,hj⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.measurableSet_approx
    [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)] (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) :
    MeasurableSet {U : Ultrafilter α | G.Approx U N g f} := by
  simp only [approx_iff_trialInf hf]
  exact (G.trialInf_measurable N g hf) (measurableSet_singleton 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.measurableSet_project
    [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)] (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) (k : α → ℕ → ℝ) :
    MeasurableSet {U : Ultrafilter α | G.Project U N g f k} := by
  by_cases hk : E396UnitBound k
  · have he : {U : Ultrafilter α | G.Project U N g f k} =
        {U : Ultrafilter α | G.Approx U N g k} ∩
        {U : Ultrafilter α | ∀ n : ℕ, E396Inner U N f (G.plotTest N g n) =
          E396Inner U N k (G.plotTest N g n)} := by
      ext U
      have hh := G.orth_iff_tests g ((hf.bound U N).sub (hk.bound U N))
      simp only [E396Inner.sub_left (hf.bound U N) (hk.bound U N)
        (G.plotTest_sees U N g _).bound, sub_eq_zero] at hh
      exact ⟨fun h => ⟨h.approx,hh.mp h.orth⟩,fun h => ⟨hk,h.1,hh.mpr h.2⟩⟩
    rw [he,Set.ofPred_forall]
    exact (G.measurableSet_approx N g hk).inter (MeasurableSet.iInter fun n =>
      (isClosed_eq (G.continuous_plotInner N g hf n) (G.continuous_plotInner N g hk n)).measurableSet)
  · convert MeasurableSet.empty (α:=Ultrafilter α) using 1
    exact Set.eq_empty_of_forall_notMem fun _ h => hk h.unit

                                                                                
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.trialInf_eq (hp : G.Project U N g f k) (hf : E396UnitBound f) :
    G.trialInf N g f U = E396Distance U N f k := by
  have he (p) (hs : G.Sees U N g p) : E396Distance U N f p =
      E396Distance U N f k + E396Distance U N k p := by
    have h := hp.orth p hs
    rw [E396Inner.sub_left (hf.bound _ _) hp.bound hs.bound,sub_eq_zero] at h
    rw [E396Distance.expand (hf.bound _ _) hs.bound,E396Distance.expand (hf.bound _ _) hp.bound,
      E396Distance.expand hp.bound hs.bound,hp.energy (hf.bound _ _),h]
    ring
  refine le_antisymm (le_of_forall_pos_le_add fun δ hd => ?_) ?_
  · obtain ⟨p,hs,hδ⟩ := hp.approx _ hd
    exact (trialInf_le hf p hs).trans ((he _ hs).trans_le (add_le_add le_rfl hδ.le))
  · refine le_ciInf fun j => ?_
    rw [he _ (G.trial_sees U N g j)]
    exact le_add_of_nonneg_right (E396Distance.nonneg hp.bound (G.trial_sees U N g j).bound)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.energy_formula (hp : G.Project U N g f k) (hf : E396UnitBound f) :
    E396Inner U N k k = E396Inner U N f f - G.trialInf N g f U := by
  rw [hp.trialInf_eq hf,← hp.pythagoras (hf.bound _ _)]
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isOpen_energy_gt (G : E396Nil ι) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (hf : E396UnitBound f) (τ : ℝ) :
    IsOpen {U : Ultrafilter α | τ < E396Inner U N f f - G.trialInf N g f U} := by
  let S := fun j U => E396Distance U N f (G.trial N g j) < E396Inner U N f f - τ
  have he : {U : Ultrafilter α | τ < E396Inner U N f f - G.trialInf N g f U} =
      ⋃ j, {U : Ultrafilter α | S j U} := by
    ext U
    simp only [Set.mem_ofPred,Set.mem_iUnion,S,lt_sub_comm (a:=τ)]
    constructor
    · intro hu
      obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty
        (fun j => E396Distance U N f (G.trial N g j))) hu
      exact ⟨j,hj⟩
    rintro ⟨j,hj⟩
    exact (trialInf_le hf _ (G.trial_sees U N g j)).trans_lt hj
  rw [he]
  exact isOpen_iUnion fun j => isOpen_lt (E396Distance.continuous N hf (G.trial_unit N g j))
    ((hf.continuous_inner N hf).sub continuous_const)
end
end

              
section
open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

variable {α : Type} (L : E396Law α)

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

                                                                            
                                                                              
                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_countable_subcover {J : Type*}
    (S : J → Set (Ultrafilter α)) (ho : ∀ i, IsOpen (S i))
    (h : ∀ᵐ U ∂L.μ, ∃ i, U ∈ S i) :
    ∃ c : ℕ → J, ∀ᵐ U ∂L.μ, ∃ j, U ∈ S (c j) := by
  classical
  have := L.regular
  have := L.probability
  let T := ⋃ i, S i
  have ht : MeasurableSet T := (isOpen_iUnion ho).measurableSet
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (j : ℕ) : ∃ t : Finset J, L.μ.real (T \ ⋃ i∈t, S i) ≤ e j := by
    obtain ⟨K,hK,hKc,hk⟩ := ht.exists_isCompact_sdiff_lt (measure_ne_top L.μ T)
      (ENNReal.ofReal_pos.mpr (he j)).ne'
    obtain ⟨t,hc⟩ := hKc.elim_finite_subcover S ho hK
    refine ⟨t,(measureReal_mono (Set.sdiff_subset_sdiff (show T ⊆ T from Set.Subset.rfl) hc)).trans ?_⟩
    simpa only [Measure.real,ENNReal.toReal_ofReal (he j).le] using
      (ENNReal.toReal_le_toReal (measure_ne_top L.μ _) ENNReal.ofReal_ne_top).mpr hk.le
  choose t ht' using hs
  let A := ⋃ j, ⋃ i∈t j, S i
  have hz : L.μ.real (T \ A) = 0 := by
    refine le_antisymm (ge_of_tendsto het (Eventually.of_forall fun j => ?_)) measureReal_nonneg
    exact (measureReal_mono (Set.sdiff_subset_sdiff (show T ⊆ T from Set.Subset.rfl)
      (Set.subset_iUnion (fun j => ⋃ i∈t j, S i) j))).trans (ht' j)
  have hx : ∀ᵐ U ∂L.μ, U ∈ A := by
    have h' : ∀ᵐ U ∂L.μ, U ∉ T \ A :=
      ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
        (measureReal_eq_zero_iff (measure_ne_top L.μ _)).mp hz)
    filter_upwards [h,h'] with U hu hv
    exact by_contra fun he => hv ⟨Set.mem_iUnion.mpr hu,he⟩
  let I := Σ j : ℕ, {i // i ∈ t j}
  let p (x : I) := x.2.val
  have hy : ∀ᵐ U ∂L.μ, ∃ i : I, U ∈ S (p i) := by
    filter_upwards [hx] with U hu
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hj
    obtain ⟨hij,hsi⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨j,⟨i,hij⟩⟩,hsi⟩
  obtain ⟨_,i,_⟩ := hy.exists
  have : Nonempty I := ⟨i⟩
  obtain ⟨q,hq⟩ := exists_surjective_nat I
  refine ⟨fun n => p (q n),?_⟩
  filter_upwards [hy] with U hu
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,rfl⟩ := hq i
  exact ⟨j,hi⟩
end
end

                   
section
open Function Finset Filter
noncomputable section

variable {α β : Type*} {ι κ : Type} {G : E396Nil ι} {H : E396Nil κ}
    {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Candidate.pull (c : E396Nil.Candidate α d) (π : β → α) :
    E396Nil.Candidate β d := ⟨_,_,fun x => c.path (π x),fun x => c.seq (π x),c.weight⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.candidates_many {J : Type*} [Countable J] [Nonempty J]
    {I : J → Type} [∀ j, Fintype (I j)] {A : ∀ j, E396Nil (I j)}
    {a : ∀ j, α → ℝ → I j → ℝ} (N : α → ℕ)
    (hw : ∀ j i, (A j).w i < d) (ha : ∀ j X, (A j).Seq (a j X)) :
    ∃ c : ℕ → E396Nil.Candidate α d, ∀ (U : Ultrafilter α) (i : J), ∃ n,
      (c n).group.Strong U N (c n).path ∧
        (A i).Factor (c n).group U N (a i) (c n).path := by
  choose b hb using fun i => E396Nil.candidates N (hw i) (ha i)
  obtain ⟨p,hp⟩ := exists_surjective_nat (J × ℕ)
  refine ⟨fun n => b (p n).1 (p n).2,?_⟩
  intro U i
  obtain ⟨j,hj⟩ := hb i U
  obtain ⟨n,hn⟩ := hp (i,j)
  refine ⟨n,?_⟩
  let P (x : J × ℕ) := (b x.1 x.2).group.Strong U N (b x.1 x.2).path ∧
    (A i).Factor (b x.1 x.2).group U N (a i) (b x.1 x.2).path
  exact (congrArg P hn).mpr hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.refine_list {J : Type*} [Countable J] [Nonempty J]
    (a : J → E396Nil.Candidate α d) (N : α → ℕ) :
    ∃ c : ℕ → E396Nil.Candidate α d, ∀ (U : Ultrafilter α) (i : J), ∃ n,
      (c n).group.Strong U N (c n).path ∧
        (a i).group.Factor (c n).group U N (a i).path (c n).path :=
  E396Nil.candidates_many (A:=fun j => (a j).group) (a:=fun j => (a j).path)
    N (fun j => (a j).weight) (fun j => (a j).seq)

end
end

                    
section
open Filter MeasureTheory
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {f : α → ℕ → ℝ} {d m : ℕ}
    {c : ℕ → E396Nil.Candidate α d}

                                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Candidate.Enough (c : ℕ → E396Nil.Candidate α d)
    (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
    (∀ i, H.w i < d) → H.Strong U N h → (∀ X, H.Seq (h X)) →
    E396Nil.Minimal (Fintype.card κ) d U N f → H.Detect U N h f →
    ∃ i, (c i).group.Strong U N (c i).path ∧ H.Image (c i).group U N h (c i).path

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Candidate.Absent (c : ℕ → E396Nil.Candidate α d) (m : ℕ)
    (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :=
  ∀ i, (c i).group.Strong U N (c i).path →
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (H : E396Nil κ) (h : α → ℝ → κ → ℝ),
      H.Image (c i).group U N h (c i).path → Fintype.card κ < m →
      ∀ p, H.Sees U N h p → E396Inner U N f p = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Minimal.absent (hm : E396Nil.Minimal m d U N f) (hf : E396Bound U N f)
    (c : ℕ → E396Nil.Candidate α d) : E396Nil.Candidate.Absent c m U N f := by
  intro i hi
  exact ((c i).group.orth_images_iff (c i).path m hf).mpr
    (hm.test (c i).weight hi (c i).seq)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.Enough.minimal (hc : E396Nil.Candidate.Enough c U N f)
    (ha : E396Nil.Candidate.Absent c m U N f) : E396Nil.Minimal m d U N f := by
  induction m with
  | zero => intro κ fi de H h hcard; exact (Nat.not_lt_zero _ hcard).elim
  | succ m ih =>
    have hm : E396Nil.Minimal m d U N f := ih (by
      intro i hi κ fi de H h hx hk
      exact ha i hi H h hx (Nat.lt_succ_of_lt hk))
    intro κ fi de H h hk hw hs hh p hp
    by_cases hlt : Fintype.card κ < m
    · exact hm H h hlt hw hs hh p hp
    have hm' : E396Nil.Minimal (Fintype.card κ) d U N f :=
      (show Fintype.card κ = m by omega).symm ▸ hm
    by_contra hn
    obtain ⟨i,hi,hx⟩ := hc H h hw hs hh hm' ⟨p,hp,hn⟩
    exact hn (ha i hi H h hx hk p hp)

end
noncomputable section

variable {α : Type} [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]
    {N : α → ℕ} {f : α → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.measurableSet_absent (c : ℕ → E396Nil.Candidate α d)
    (m : ℕ) (N : α → ℕ) (hf : E396UnitBound f) :
    MeasurableSet {U : Ultrafilter α | E396Nil.Candidate.Absent c m U N f} := by
  unfold E396Nil.Candidate.Absent
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  have hs := ((c i).group.isClosed_strong N (c i).path).measurableSet
  have ho := ((c i).group.isClosed_orth_images N (c i).path m hf).measurableSet
  convert hs.compl.union ho using 1
  ext U
  simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff]
  tauto

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.nullMeasurableSet_minimal (c : ℕ → E396Nil.Candidate α d)
    (m : ℕ) {μ : Measure (Ultrafilter α)} (hf : E396UnitBound f)
    (hs : ∀ᵐ U ∂μ, E396Nil.Candidate.Enough c U N f) :
    NullMeasurableSet {U : Ultrafilter α | E396Nil.Minimal m d U N f} μ := by
  apply NullMeasurableSet.congr (E396Nil.Candidate.measurableSet_absent c m N hf).nullMeasurableSet
  filter_upwards [hs] with U hu
  exact ⟨hu.minimal,fun hm => hm.absent (hf.bound U N) c⟩

end
end

               
section
open Filter MeasureTheory
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {f : α → ℕ → ℝ} {d m : ℕ}
    {c : ℕ → E396Nil.Candidate α d}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.enough_of_approx (ht : Tendsto N (U : Filter α) atTop)
    (hf : E396UnitBound f)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ i p, (c i).group.Strong U N (c i).path ∧
      (c i).group.Sees U N (c i).path p ∧ E396Distance U N f p < ε) :
    E396Nil.Candidate.Enough c U N f := by
  intro κ fi de H h hw hs hh hm hd
  obtain ⟨k,hk⟩ := H.project_exists ht h hf
  have bf := hf.bound U N
  have he : 0 < E396Inner U N f k :=
    (hk.energy bf).symm ▸ ((hk.pos_iff bf).mpr hd)
  by_contra hn
  apply he.ne'
  refine E396Inner.zero_of_approx bf hk.bound ?_
  intro ε hε
  obtain ⟨i,p,hi,hp,hδ⟩ := ha ε hε
  refine ⟨p,hp.bound,?_,hδ⟩
  rw [E396Inner.comm]
  exact hk.orth_nonimage bf hm hw hs hi hh (c i).seq ht (fun h => hn ⟨i,hi,h⟩) hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.list_for_approx (c : ℕ → E396Nil.Candidate α d)
    (N : α → ℕ) :
    ∃ b : ℕ → E396Nil.Candidate α d, ∀ U : Ultrafilter α, ∀ f : α → ℕ → ℝ,
      Tendsto N (U : Filter α) atTop → E396UnitBound f →
      (∀ ε : ℝ, 0 < ε → ∃ i p, (c i).group.Sees U N (c i).path p ∧ E396Distance U N f p < ε) →
      E396Nil.Candidate.Enough b U N f := by
  obtain ⟨b,hb⟩ := E396Nil.Candidate.refine_list c N
  refine ⟨b,?_⟩
  intro U f ht hf ha
  apply E396Nil.Candidate.enough_of_approx ht hf
  intro ε hε
  obtain ⟨i,p,hp,hδ⟩ := ha ε hε
  obtain ⟨j,hj,hx⟩ := hb U i
  exact ⟨j,p,hj,hp.factor hx,hδ⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Candidate.list_for_detect {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : E396Nil ι) (N : α → ℕ) (c : ℕ → E396Nil.Candidate α d) (hw : ∀ i, G.w i < d) :
    ∃ l : ℕ → α → ℝ → ι → ℝ, (∀ i X, G.Seq (l i X)) ∧
      ∀ (U : Ultrafilter α) (f : α → ℕ → ℝ), E396Nil.Candidate.Enough c U N f →
        E396Nil.Minimal (Fintype.card ι) d U N f →
        ∀ g, G.Strong U N g → (∀ X,G.Seq (g X)) → G.Detect U N g f →
          ∃ j, G.Match G U N g (l j) := by
  obtain ⟨l,hl,he⟩ := E396Nil.candidate_list G N c
  refine ⟨l,hl,?_⟩
  intro U f hc hm g hs hg hd
  obtain ⟨i,_,hi⟩ := hc G g hw hs hg hm hd
  exact he U g i hi

end
end

               
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {α : Type} {L : E396Law α} {U : Ultrafilter α} {N : α → ℕ}
    {f : α → ℕ → ℝ} {d m : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.LocalModels (d : ℕ) (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (G : E396Nil ι) (g : α → ℝ → ι → ℝ) (k : α → ℕ → ℝ),
    (∀ i,G.w i < d) ∧ G.Strong U N g ∧ (∀ X,G.Seq (g X)) ∧ G.Sees U N g k ∧
      E396Distance U N f k < ε

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.LocalModels.inner_zero (hm : E396Nil.LocalModels d U N f)
    (hf : E396UnitBound f) (h : ∀ n : ℕ, E396Nil.Minimal (n+1) d U N f) :
    E396Inner U N f f = 0 := by
  refine E396Inner.zero_of_approx (hf.bound U N) (hf.bound U N) ?_
  intro ε hε
  obtain ⟨ι,fi,de,G,g,k,hw,hg,hs,hk,he⟩ := hm ε hε
  exact ⟨k,hk.bound,(E396Inner.comm _ _ _ _).trans
    (h _ G g (Nat.lt_succ_self _) hw hg hs k hk),he⟩

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.minimal_rank (hf : E396UnitBound f)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f)
    (hp : ¬ ∀ᵐ U ∂L.μ, E396Inner U N f f = 0) :
    ∃ n : ℕ, (∀ᵐ U ∂L.μ, E396Nil.Minimal n d U N f) ∧
      ¬ ∀ᵐ U ∂L.μ, E396Nil.Minimal (n+1) d U N f := by
  classical
  have he : ∃ n : ℕ, ¬ ∀ᵐ U ∂L.μ, E396Nil.Minimal (n+1) d U N f := by
    by_contra! h
    apply hp
    filter_upwards [hm,ae_all_iff.mpr h] with U hm hh
    exact hm.inner_zero hf hh
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  generalize he' : Nat.find he = n
  cases n with
  | zero => exact Eventually.of_forall fun U _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n =>
    exact not_not.mp (Nat.find_min he (show n < Nat.find he by omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Active {ι : Type} [Fintype ι] [DecidableEq ι] (G : E396Nil ι)
    (τ : ℝ) (U : Ultrafilter α) (N : α → ℕ) (f : α → ℕ → ℝ) :=
  ∃ (g : α → ℝ → ι → ℝ) (k : α → ℕ → ℝ), (∀ X,G.Seq (g X)) ∧ G.Strong U N g ∧
    G.Project U N g f k ∧ τ < E396Inner U N k k

omit [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.inactive_minimal (hf : E396UnitBound f)
    (ht : Tendsto N (U : Filter α) atTop) (hw : E396Nil.Minimal m d U N f)
    (h : ∀ G : E396Nil (Fin m), ∀ b : ℕ, (∀ i,G.w i < d) →
      ¬ G.Active (1/((b:ℝ)+1)) U N f) :
    E396Nil.Minimal (m+1) d U N f := by
  intro κ fi de H g hc hH hg sg p hp
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hl|he
  · exact hw H g hl hH hg sg p hp
  by_contra hn
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq he
  let a := fun X t => g X t ∘ e.symm
  let G := H.reindex e
  have hm : G.Match H U N a g := H.match_reindex e
  have hs : ∀ X,G.Seq (a X) := fun X i => sg X _
  have ha := hm.image.strong hg sg
  obtain ⟨k,hk⟩ := G.project_exists ht a hf
  have hd : G.Detect U N a f := hm.detect.mpr ⟨p,hp,hn⟩
  have hk' := (hk.pos_iff (hf.bound U N)).mpr hd
  obtain ⟨b,hb⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hk')).exists
  exact h G b (fun j => hH _) ⟨a,k,hs,ha,hk,hb⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.active (hf : E396UnitBound f) (hN : ∀ᵐ (U : Ultrafilter α) ∂L.μ, Tendsto N (U : Filter α) atTop)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f)
    (hp : ¬ ∀ᵐ U ∂L.μ, E396Inner U N f f = 0) :
    ∃ (n : ℕ) (G : E396Nil (Fin n)) (τ : ℝ), 0 < τ ∧ (∀ i,G.w i < d) ∧
      (∀ᵐ U ∂L.μ, E396Nil.Minimal (Fintype.card (Fin n)) d U N f) ∧
      ¬ ∀ᵐ U ∂L.μ, ¬ G.Active τ U N f := by
  classical
  obtain ⟨n,hmin,hn⟩ := E396Law.minimal_rank hf hm hp
  by_contra h
  have ha : ∀ G : E396Nil (Fin n), ∀ b : ℕ, ∀ᵐ U ∂L.μ,
      (∀ i,G.w i < d) → ¬ G.Active (1/((b:ℝ)+1)) U N f := by
    intro G b
    by_cases hw : ∀ i,G.w i < d
    · have he : ∀ᵐ U ∂L.μ, ¬ G.Active (1/((b:ℝ)+1)) U N f := by
        by_contra hn'
        exact h ⟨n,G,_,by positivity,hw,by simpa only [Fintype.card_fin],hn'⟩
      exact he.mono (fun _ hx _ => hx)
    exact Eventually.of_forall fun _ h' => (hw h').elim
  have := E396Nil.instCountable (ι:=Fin n)
  apply hn
  filter_upwards [hN,hmin,ae_all_iff.mpr fun G => ae_all_iff.mpr (ha G)] with U hu hm hx
  exact E396Nil.inactive_minimal hf hu hm hx
end
end

                   
section
open Filter MeasureTheory Topology

noncomputable section

variable {α : Type} {L : E396Law α} {U : Ultrafilter α}
    {N : α → ℕ} {f : α → ℕ → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.LocalModels.trial (hm : E396Nil.LocalModels d U N f)
    (hf : E396UnitBound f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : E396Nil.Candidate α d, ∃ j, E396Distance U N f (c.group.trial N c.path j) < ε := by
  obtain ⟨ι,fi,de,G,g,k,hw,_,hs,hk,he⟩ := hm _ (half_pos hε)
  let e := Fintype.equivFin ι
  let c : E396Nil.Candidate α d := ⟨_,G.reindex e,fun X t => g X t ∘ e.symm,
    fun X i => hs X _,fun j => hw _⟩
  have hc : c.group.Sees U N c.path k := hk.factor (G.factor_reindex e)
  obtain ⟨j,hj⟩ := hc.trial_le hf (half_pos hε)
  exact ⟨c,j,hj.trans_lt ((add_lt_add_left he _).trans_eq (add_halves ε))⟩

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

                                                                            
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.candidates (hf : E396UnitBound f)
    (hN : ∀ᵐ (U : Ultrafilter α) ∂L.μ, Tendsto N (U : Filter α) atTop)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f) :
    ∃ c : ℕ → E396Nil.Candidate α d, ∀ᵐ U ∂L.μ, E396Nil.Candidate.Enough c U N f := by
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have he (j) : 0 < e j := by unfold e; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let S (i : ℕ) (c : E396Nil.Candidate α d) := {U : Ultrafilter α |
    ∃ j, E396Distance U N f (c.group.trial N c.path j) < e i}
  have ho (i : ℕ) (c : E396Nil.Candidate α d) : IsOpen (S i c) := by
    unfold S
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_lt
      (E396Distance.continuous N hf (c.group.trial_unit N c.path j)) continuous_const
  have ha (i : ℕ) : ∀ᵐ U ∂L.μ, ∃ c, U ∈ S i c := hm.mono fun _ h => h.trial hf (he i)
  choose c hc using fun i => L.ae_countable_subcover (S i) (ho i) (ha i)
  let a := fun n : ℕ => c n.unpair.1 n.unpair.2
  obtain ⟨b,hb⟩ := E396Nil.Candidate.list_for_approx a N
  refine ⟨b,?_⟩
  filter_upwards [hN,ae_all_iff.mpr hc] with U hU h
  refine hb U f hU hf fun ε hε => ?_
  obtain ⟨i,hi⟩ := (het.eventually (gt_mem_nhds hε)).exists
  obtain ⟨j,l,hl⟩ := h i
  refine ⟨Nat.pair i j,?_⟩
  rw [show a (Nat.pair i j) = c i j by unfold a; rw [Nat.unpair_pair]]
  exact ⟨_,(c i j).group.trial_sees U N (c i j).path l,hl.trans hi⟩
end
end

                 
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {Ω : Type}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.choose_some (L : E396Law Ω) {J : Type} [Countable J] [Nonempty J]
    (P : Ultrafilter Ω → J → Prop) (hm : ∀ j, MeasurableSet {U | P U j}) :
    ∃ r : Ω → J, ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ∃ i, (∀ᶠ X in (U : Filter Ω), r X = i) ∧
      ((∃ j, P U j) → P U i) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let Q := fun U n => (∃ j, P U j) → P U (e n)
  have ex (U) : ∃ n, Q U n := by
    by_cases h : ∃ j, P U j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨i,rfl⟩ := he j
      exact ⟨i,fun _ => hj⟩
    exact ⟨0,fun h' => (h h').elim⟩
  have mq (n) : MeasurableSet {U | Q U n} := by
    have eq : {U | Q U n} = (⋃ j, {U | P U j})ᶜ ∪ {U | P U (e n)} := by
      ext U
      simp only [Q,Set.mem_ofPred,Set.mem_union,Set.mem_compl_iff,Set.mem_iUnion,imp_iff_not_or]
    rw [eq]
    exact (MeasurableSet.iUnion hm).compl.union (hm _)
  obtain ⟨r,hr⟩ := L.choose_index Q ex mq
  refine ⟨fun X => e (r X),?_⟩
  filter_upwards [hr] with U h
  obtain ⟨n,hn,he⟩ := h
  exact ⟨_,he.mono fun _ hx => congrArg e hx,hn⟩
end
end

                 
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {Ω ι J : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter Ω} {N : Ω → ℕ} {a : J → Ω → ℝ → ι → ℝ} {z : J → Ω → ℕ → ℝ}
    {A : Finset J} {τ : ℝ} {d : ℕ} {f : Ω → ℕ → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.PacketTest (G : E396Nil ι) (τ : ℝ) (U : Ultrafilter Ω) (N : Ω → ℕ)
    (A : Finset J) (a : J → Ω → ℝ → ι → ℝ) (z : J → Ω → ℕ → ℝ) : Prop :=
  (∀ i ∈ A, G.Strong U N (a i) ∧ τ < E396Inner U N (z i) (z i)) ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ G.Match G U N (a i) (a j)) ∧
  (∀ i, G.Strong U N (a i) ∧ τ < E396Inner U N (z i) (z i) →
    ∃ j ∈ A, G.Match G U N (a i) (a j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.test (p : G.Packets d τ U N f A a z)
    (hs : ∀ i X,G.Seq (a i X)) (hp : ∀ i,G.Strong U N (a i) → G.Project U N (a i) f (z i)) :
    G.PacketTest τ U N A a z :=
  ⟨fun i hi => ⟨p.strong i hi,p.large i hi⟩,p.apart,
    fun i hi => p.full _ _ (hs i) hi.1 (hp i hi.1) hi.2⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.PacketTest.packets (p : G.PacketTest τ U N A a z)
    (hτ : 0 < τ) (hf : E396UnitBound f) (hmin : Minimal (Fintype.card ι) d U N f)
    (hs : ∀ i X,G.Seq (a i X)) (hp : ∀ i,G.Strong U N (a i) → G.Project U N (a i) f (z i))
    (hall : ∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
      ∃ i, G.Match G U N g (a i)) : G.Packets d τ U N f A a z := by
  refine ⟨hmin,fun i _ => hs i,fun i hi => (p.1 i hi).1,
    fun i hi => hp _ (p.1 i hi).1,fun i hi => (p.1 i hi).2,p.2.1,?_⟩
  intro g k sg hg hk h
  obtain ⟨i,mi⟩ := hall g sg hg ((hk.pos_iff (hf.bound _ _)).mp (hτ.trans h))
  have hi := mi.symm.image.strong hg sg
  obtain ⟨j,hj,hm⟩ := p.2.2 i ⟨hi,h.trans_eq (hk.same (hf.bound _ _) (hp i hi) mi).2⟩
  exact ⟨j,hj,mi.trans hm⟩

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.measurable_packetTest [Countable J] (G : E396Nil ι) (τ : ℝ) (N : Ω → ℕ)
    (A : Finset J) (a : J → Ω → ℝ → ι → ℝ) (hz : ∀ i,E396UnitBound (z i)) :
    MeasurableSet {U : Ultrafilter Ω | G.PacketTest τ U N A a z} := by
  have hm (i j : J) : MeasurableSet {U : Ultrafilter Ω | G.Match G U N (a i) (a j)} :=
    (G.isOpen_match G N (a i) (a j)).measurableSet
  have hp (i : J) : MeasurableSet {U : Ultrafilter Ω | G.Strong U N (a i) ∧
      τ < E396Inner U N (z i) (z i)} :=
    (G.isClosed_strong N (a i)).measurableSet.inter
      (isOpen_lt continuous_const ((hz i).continuous_inner N (hz i))).measurableSet
  unfold PacketTest
  rw [Set.ofPred_and,Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hp i
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => (hm i j).compl
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  simp only [imp_iff_not_or,Set.ofPred_or]
  refine (hp i).compl.union ?_
  simp only [← exists_prop,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm i j
end
end

             
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {Ω ι J : Type} [Fintype ι] [DecidableEq ι] [Countable J]
    {τ : ℝ} {d K : ℕ} {f : Ω → ℕ → ℝ}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.packets_exist (L : E396Law Ω) (G : E396Nil ι)
    (N : Ω → ℕ) (a : J → Ω → ℝ → ι → ℝ) (hτ : 0 < τ) (hK : 1 ≤ (K:ℝ) * τ)
    (hf : E396UnitBound f) (hw : ∀ j,G.w j < d) (hs : ∀ i X,G.Seq (a i X)) :
    ∃ (z : J → Ω → ℕ → ℝ) (A : Ω → Finset J),
      (∀ i,E396UnitBound (z i)) ∧ (∀ X,(A X).card ≤ K) ∧
      ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, (∀ i,G.Project U N (a i) f (z i)) ∧
        ∃ B, (∀ᶠ X in (U : Filter Ω), A X = B) ∧
          (Tendsto N (U : Filter Ω) atTop → E396Nil.Minimal (Fintype.card ι) d U N f →
            (∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
              ∃ i,G.Match G U N g (a i)) → G.Packets d τ U N f B a z) := by
  classical
  choose z hz hp using fun i => L.project_exists G N (a i) hf
  let I := {B : Finset J // B.card ≤ K}
  have : Nonempty I := ⟨∅,by simp⟩
  let P := fun U (B : I) => G.PacketTest τ U N B.val a z
  obtain ⟨r,hr⟩ := L.choose_some P (fun B => G.measurable_packetTest τ N B.val a hz)
  refine ⟨z,fun X => (r X).val,hz,fun X => (r X).property,?_⟩
  filter_upwards [ae_all_iff.mpr hp,hr] with U hproj hsel
  obtain ⟨B,hB,h⟩ := hsel
  refine ⟨hproj,B.val,hB.mono fun _ hx => congrArg Subtype.val hx,?_⟩
  intro hN hmin hall
  have hp' := fun i (_ : G.Strong U N (a i)) => hproj i
  have hall' : ∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
      ∃ i, G.Strong U N (a i) ∧ G.Match G U N g (a i) := by
    intro g sg hg hd
    obtain ⟨i,hi⟩ := hall g sg hg hd
    exact ⟨i,hi.symm.image.strong hg sg,hi⟩
  obtain ⟨C,hC,hp⟩ := G.packets_exist a z hτ hK hf hmin hN hw hs hp' hall'
  exact (h ⟨⟨C,hC⟩,hp.test hs hp'⟩).packets hτ hf hmin hs hp' hall
end
end

                   
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {Ω : Type*} {ι J : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι}
    {U : Ultrafilter Ω} {N : Ω → ℕ} {a a' : J → Ω → ℝ → ι → ℝ} {z z' : J → Ω → ℕ → ℝ}
    {A : Finset J} {τ : ℝ} {d K : ℕ} {f f' k k' : Ω → ℕ → ℝ}
    {g g' : Ω → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Inner.of_event (hf : ∀ᶠ X in (U : Filter Ω), f X = f' X)
    (hk : ∀ᶠ X in (U : Filter Ω), k X = k' X) : E396Inner U N f k = E396Inner U N f' k' := by
  unfold E396Inner Filter.limUnder
  apply congrArg Filter.lim
  apply Filter.map_congr
  filter_upwards [hf,hk] with X he he'
  simp only [he,he']

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Match.of_event (hg : ∀ᶠ X in (U : Filter Ω), g X = g' X) :
    G.Match G U N g g' :=
  ⟨_,Morphism.Submersion.ident G,Function.injective_id,
    Morphism.Track.of_eq (hg.mono fun _ hx t => congrFun hx t)⟩

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Project.of_event (p : G.Project U N g f k)
    (hk : ∀ᶠ X in (U : Filter Ω), k X = k' X) (hu : E396UnitBound k') :
    G.Project U N g f k' := by
  refine ⟨hu,?_,?_⟩
  · intro ε hε
    obtain ⟨b,hb,he⟩ := p.approx ε hε
    have hh : ∀ᶠ X in (U : Filter Ω), (k-b) X = (k'-b) X :=
      hk.mono fun X hx => by simp only [Pi.sub_apply,hx]
    exact ⟨b,hb,(E396Inner.of_event hh hh).symm.trans_lt he⟩
  intro b hb
  have hh : ∀ᶠ X in (U : Filter Ω), (f-k) X = (f-k') X :=
    hk.mono fun X hx => by simp only [Pi.sub_apply,hx]
  exact (E396Inner.of_event hh (Eventually.of_forall fun _ => rfl)).symm.trans (p.orth b hb)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Packets.of_event (p : G.Packets d τ U N f A a z)
    (ha : ∀ i ∈ A, ∀ᶠ X in (U : Filter Ω), a i X = a' i X)
    (hz : ∀ i ∈ A, ∀ᶠ X in (U : Filter Ω), z i X = z' i X)
    (hs : ∀ i ∈ A, ∀ X,G.Seq (a' i X)) (hu : ∀ i ∈ A,E396UnitBound (z' i)) :
    G.Packets d τ U N f A a' z' := by
  have q := p.change (fun i hi => Match.of_event (ha i hi)) hs
  exact ⟨q.minimal,q.seq,q.strong,fun i hi => (q.project i hi).of_event (hz i hi) (hu i hi),
    fun i hi => (q.large i hi).trans_eq (E396Inner.of_event (hz i hi) (hz i hi)),q.apart,q.full⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_fin_slots [Nonempty J] (A : Finset J) (h : A.card ≤ K) :
    ∃ (B : Finset (Fin K)) (r : Fin K → J), Set.BijOn r B A := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ Fin K) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe,Fintype.card_fin] using h)
  let r (i : Fin K) := if hi : ∃ j : A,e j = i then hi.choose.val else Classical.ofNonempty
  have hr (j : A) : r (e j) = j.val := by
    have hj : ∃ k : A, e k = e j := ⟨j,rfl⟩
    rw [show r (e j) = hj.choose.val from dite_eq_left hj,e.injective hj.choose_spec]
  refine ⟨univ.image e,r,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [hr]
    exact j.property
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    rw [hr,hr] at he
    exact congrArg e (Subtype.ext he)
  intro j hj
  exact ⟨e ⟨j,hj⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩,hr _⟩
end
end

                
section
open Filter Finset Topology MeasureTheory
noncomputable section

variable {Ω ι J : Type} [Fintype ι] [DecidableEq ι] [Countable J] [Nonempty J]
    {τ : ℝ} {d K : ℕ} {f : Ω → ℕ → ℝ}

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.packets_fin (L : E396Law Ω) (G : E396Nil ι)
    (N : Ω → ℕ) (a : J → Ω → ℝ → ι → ℝ) (hτ : 0 < τ) (hK : 1 ≤ (K:ℝ) * τ)
    (hf : E396UnitBound f) (hw : ∀ j,G.w j < d) (hs : ∀ i X,G.Seq (a i X)) :
    ∃ (a' : Fin K → Ω → ℝ → ι → ℝ) (z' : Fin K → Ω → ℕ → ℝ) (A' : Ω → Finset (Fin K)),
      (∀ i X,G.Seq (a' i X)) ∧ (∀ i,E396UnitBound (z' i)) ∧
      ∀ᵐ (U : Ultrafilter Ω) ∂L.μ, ∃ B, (∀ᶠ X in (U : Filter Ω), A' X = B) ∧
        (Tendsto N (U : Filter Ω) atTop → E396Nil.Minimal (Fintype.card ι) d U N f →
          (∀ g, (∀ X,G.Seq (g X)) → G.Strong U N g → G.Detect U N g f →
            ∃ i,G.Match G U N g (a i)) → G.Packets d τ U N f B a' z') := by
  classical
  obtain ⟨z,A,hz,hA,hp⟩ := L.packets_exist G N a hτ hK hf hw hs
  let I := {B : Finset J // B.card ≤ K}
  choose B r hr using fun b : I => e396_fin_slots b.val b.property
  let b := fun X => (⟨A X,hA X⟩ : I)
  let a' := fun i X => a (r (b X) i) X
  let z' := fun i X => z (r (b X) i) X
  have hs' (i X) : G.Seq (a' i X) := hs _ _
  have hz' (i) : E396UnitBound (z' i) := fun X n => hz _ X n
  refine ⟨a',z',fun X => B (b X),hs',hz',?_⟩
  filter_upwards [hp] with U hU
  obtain ⟨_,C,hC,ht⟩ := hU
  have hc : C.card ≤ K := by
    obtain ⟨X,rfl⟩ := hC.exists
    exact hA X
  let c := (⟨C,hc⟩ : I)
  have he : ∀ᶠ X in (U : Filter Ω), b X = c := hC.mono fun _ hx => Subtype.ext hx
  refine ⟨B c,he.mono fun _ hx => congrArg B hx,?_⟩
  intro hN hmin hall
  refine ((ht hN hmin hall).reindex (hr c)).of_event ?_ ?_ (fun _ _ => hs' _) (fun _ _ => hz' _)
  · intro i _
    filter_upwards [he] with X hx
    simp only [Function.comp_apply,a',hx]
  intro i _
  filter_upwards [he] with X hx
  simp only [Function.comp_apply,z',hx]
end
end

                
section
open Filter MeasureTheory Topology

noncomputable section

variable {α ι : Type} [Fintype ι] [DecidableEq ι] {L : E396Law α} {U : Ultrafilter α}
    {N : α → ℕ} {f : α → ℕ → ℝ} {d K : ℕ} {G : E396Nil ι} {τ : ℝ}

variable [MeasurableSpace (Ultrafilter α)] [BorelSpace (Ultrafilter α)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.local_packets (hf : E396UnitBound f)
    (hN : ∀ᵐ (U : Ultrafilter α) ∂L.μ, Tendsto N (U : Filter α) atTop)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f)
    (hmin : ∀ᵐ U ∂L.μ, E396Nil.Minimal (Fintype.card ι) d U N f)
    (hw : ∀ i, G.w i < d) (ht : 0 < τ) (hK : 1 ≤ (K:ℝ) * τ) :
    ∃ (a : Fin K → α → ℝ → ι → ℝ) (z : Fin K → α → ℕ → ℝ) (A : α → Finset (Fin K)),
      (∀ i X,G.Seq (a i X)) ∧ (∀ i,E396UnitBound (z i)) ∧
      ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∃ B, (∀ᶠ X in (U : Filter α), A X = B) ∧
        G.Packets d τ U N f B a z := by
  obtain ⟨c,hc⟩ := E396Law.candidates hf hN hm
  obtain ⟨l,hl,he⟩ := E396Nil.Candidate.list_for_detect G N c hw
  obtain ⟨a,z,A,ha,hz,hA⟩ := L.packets_fin G N l ht hK hf hw hl
  refine ⟨a,z,A,ha,hz,?_⟩
  filter_upwards [hN,hmin,hc,hA] with U hU hmin hc hA
  obtain ⟨B,hB,h⟩ := hA
  exact ⟨B,hB,h hU hmin (fun g hg hs => he U f hc hmin g hs hg)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.active_packets (hf : E396UnitBound f)
    (hN : ∀ᵐ (U : Ultrafilter α) ∂L.μ, Tendsto N (U : Filter α) atTop)
    (hm : ∀ᵐ U ∂L.μ, E396Nil.LocalModels d U N f)
    (hp : ¬ ∀ᵐ U ∂L.μ, E396Inner U N f f = 0) :
    ∃ (n : ℕ) (G : E396Nil (Fin n)) (τ : ℝ) (K : ℕ)
      (a : Fin K → α → ℝ → Fin n → ℝ) (z : Fin K → α → ℕ → ℝ) (A : α → Finset (Fin K)),
      0 < τ ∧ (∀ i, G.w i < d) ∧ (∀ i X,G.Seq (a i X)) ∧ (∀ i,E396UnitBound (z i)) ∧
      (∀ᵐ (U : Ultrafilter α) ∂L.μ, ∃ B, (∀ᶠ X in (U : Filter α), A X = B) ∧
        G.Packets d τ U N f B a z) ∧
      ¬ ∀ᵐ (U : Ultrafilter α) ∂L.μ, ∀ᶠ X in (U : Filter α), A X = ∅ := by
  obtain ⟨n,G,τ,ht,hw,hmin,hn⟩ := E396Law.active hf hN hm hp
  obtain ⟨K,hK⟩ := exists_nat_gt (1/τ)
  obtain ⟨a,z,A,ha,hz,hA⟩ := E396Law.local_packets hf hN hm hmin hw ht
    ((div_lt_iff₀ ht).mp hK).le
  refine ⟨n,G,τ,K,a,z,A,ht,hw,ha,hz,hA,fun h => hn ?_⟩
  filter_upwards [hA,h] with U hA h
  rintro ⟨g,k,hg,hs,hk,hl⟩
  obtain ⟨B,hB,hp⟩ := hA
  obtain ⟨i,hi,_⟩ := hp.full _ _ hg hs hk hl
  obtain ⟨X,hX,hX'⟩ := (hB.and h).exists
  rw [← hX,hX'] at hi
  exact Finset.notMem_empty _ hi
end
end

                    
section
open Filter MeasureTheory Topology TopologicalSpace

noncomputable section

variable {Ω : Type} (L : E396Law Ω) {β : Type*} [TopologicalSpace β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                                    
                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_tendsto {f : Ultrafilter Ω → β} (hf : Measurable f) :
    ∃ g : Ω → β, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, Tendsto g (V:Filter Ω) (𝓝 (f V)) := by
  classical
  choose t ht using fun b : countableBasis β =>
    L.internal_set (hf (isOpen_of_mem_countableBasis b.property).measurableSet)
  let P (b : countableBasis β) (i : Ω) (y : β) := i ∈ t b → y ∈ b.val
  have hV : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ b : countableBasis β,
      (f V ∈ b.val ↔ t b ∈ V) := ae_all_iff.mpr ht
  have hP (s : Finset (countableBasis β)) : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ,
      ∀ᶠ i in (V : Filter Ω), ∃ y, ∀ b∈s, P b i y := by
    filter_upwards [hV] with V hv
    have hh : ∀ᶠ i in (V : Filter Ω), ∀ b∈s, P b i (f V) := by
      refine (eventually_all_finset s).mpr ?_
      intro b _
      by_cases hb : f V ∈ b.val
      · exact Eventually.of_forall fun _ _ => hb
      have hn : ∀ᶠ i in (V : Filter Ω), i ∉ t b :=
        Ultrafilter.eventually_not.mpr (fun hm => hb ((hv b).mpr hm))
      exact hn.mono fun _ hi h => False.elim (hi h)
    exact hh.mono fun _ hi => ⟨_,hi⟩
  obtain ⟨g,hg⟩ := L.realize_countable (β:=fun _ => β) (fun i => f (pure i)) P hP
  refine ⟨g,?_⟩
  filter_upwards [hV,hg] with V hv hg
  intro s hs
  obtain ⟨b,hb,hb',hbs⟩ := (isBasis_countableBasis β).mem_nhds_iff.mp hs
  let c : countableBasis β := ⟨b,hb⟩
  have hc : ∀ᶠ i in (V : Filter Ω), i ∈ t c := (hv c).mp hb'
  exact ((hg c).and hc).mono fun _ hi => hbs (hi.1 hi.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.internal_ae_tendsto {f : Ultrafilter Ω → β} (hf : AEMeasurable f L.μ) :
    ∃ g : Ω → β, ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, Tendsto g (V:Filter Ω) (𝓝 (f V)) := by
  obtain ⟨g,hg⟩ := L.internal_tendsto hf.measurable_mk
  refine ⟨g,?_⟩
  filter_upwards [hg,hf.ae_eq_mk] with V hv he
  rwa [he]
end
end

              
section
noncomputable section

open Finset Function

variable {ι κ : Type} (G : E396Nil ι) {x y : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_top_change (a : ι → ℝ) (i : ι)
    (hx : ∀ j, G.w j < G.w i → x j = 0) (t : ℝ) :
    G.epow (a+x) t i = G.epow a t i + t*x i := by
  generalize he : G.w i = n
  induction n using Nat.strong_induction_on generalizing i t with
  | ind n ih =>
    have hl (z : ℤ) (j : ι) (hj : G.w j < G.w i) :
        (G.epow (a+x) z - G.epow a z) j = 0 := by
      rw [Pi.sub_apply,ih _ (hj.trans_eq he) j (fun k hk => hx _ (hk.trans hj)) _ rfl,
        hx _ hj,MulZeroClass.mul_zero,add_zero,sub_self]
    have hs (z : ℤ) : G.epow (a+x) (z+1:ℤ) i - G.epow a (z+1:ℤ) i =
        G.epow (a+x) z i - G.epow a z i + x i := by
      have hh := G.mul_top_change i (x:=G.epow (a+x) z) (u:=G.epow a z) (y:=a+x) (v:=a)
        (fun j hj => sub_eq_zero.mp (hl z j hj)) (fun j hj => by rw [Pi.add_apply,hx j hj,add_zero])
      rw [G.epow_succ,G.epow_succ,hh,Pi.add_apply]
      ring
    have hi (z : ℤ) : G.epow (a+x) z i - G.epow a z i = (z:ℝ)*x i := by
      induction z using Int.induction_on with
      | zero => simp [G.epow_zero]
      | succ k h => rw [hs,h]; push_cast; ring
      | pred k h =>
        have h' := hs (-↑k-1)
        rw [sub_add_cancel,h] at h'
        push_cast at h' ⊢
        linarith
    let v : Unit → ℕ := fun _ => 1
    have hp (c : ι → ℝ) := G.epow_poly (rat:=false) (c:=c) (by simp) (r:=1)
      (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj)) (.var (w:=v) ()) i
    have ht : E396APoly v (G.w i) (fun u => u () * x i) :=
      .mono ((E396WPoly.var (rat:=false) (w:=v) ()).mul (.num (d:=0) _)) (G.pos i)
    have h := (hp (a+x)).int_ext ((hp a).add ht) (fun u hu => by
      obtain ⟨z,hz⟩ := hu ()
      dsimp only
      rw [← hz]
      linarith [hi z])
    exact congrFun h (fun _ => t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.logCoord (x : ι → ℝ) (i : ι) := deriv (fun t => G.epow x t i) 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_deriv (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => G.epow x t i) (G.logCoord x i) 0 := by
  have hp := G.epow_poly (rat:=false) (c:=x) (by simp) (r:=1)
    (fun j hj => False.elim (Nat.not_lt.mpr (G.pos j) hj))
    (.var (w:=fun _ : Unit => 1) ()) i
  obtain ⟨p,_,he⟩ := hp.diag_polynomial
  have hh := p.hasDerivAt (0:ℝ)
  simp only [he] at hh
  exact hh.differentiableAt.hasDerivAt

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.logCoord_top_change (a : ι → ℝ) (i : ι)
    (hx : ∀ j, G.w j < G.w i → x j = 0) :
    G.logCoord (a+x) i = G.logCoord a i + x i := by
  have h := G.epow_deriv (a+x) i
  simp only [G.epow_top_change a i hx] at h
  exact h.unique ((G.epow_deriv a i).add (by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (x i)))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.logCoord_surjective [Fintype ι] : Surjective G.logCoord := by
  intro v
  have hh (n : ℕ) : ∃ a : ι → ℝ, ∀ i, G.w i ≤ n → G.logCoord a i = v i := by
    induction n with
    | zero => exact ⟨0,fun i hi => False.elim ((G.pos i).not_ge hi)⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      let x : ι → ℝ := v - G.logCoord a
      refine ⟨a+x,fun i hi => ?_⟩
      have hx (j : ι) (hj : G.w j < G.w i) : x j = 0 := by
        change v j - G.logCoord a j = 0
        rw [ha _ (by omega),sub_self]
      rw [G.logCoord_top_change a i hx,show x = v - _ from rfl,Pi.sub_apply,add_sub_cancel]
  obtain ⟨a,ha⟩ := hh (univ.sup G.w)
  exact ⟨a,funext fun i => ha i (le_sup (mem_univ i))⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.logCoord_zero : G.logCoord 0 = 0 := by
  funext i
  have h := G.epow_deriv 0 i
  have hh (t : ℝ) : G.epow 0 t i = 0 := by
    rw [G.epow_low_real (c:=0) (r:=G.w i) (fun _ _ => rfl) _ _ le_rfl,Pi.zero_apply,MulZeroClass.mul_zero]
  simp only [hh] at h
  exact h.unique (hasDerivAt_const _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.logCoord_eq_zero [Fintype ι] {x : ι → ℝ} (h : G.logCoord x = 0) : x = 0 := by
  classical
  by_contra hn
  let B := univ.filter (fun i => x i ≠ 0)
  have hB : B.Nonempty := by
    by_contra he
    exact hn (funext fun i => by
      by_contra hi
      exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  obtain ⟨i,hi,hle⟩ := B.exists_min_image G.w hB
  have hz : ∀ j, G.w j < G.w i → x j = 0 := by
    intro j hj
    by_contra h'
    exact hj.not_ge (hle _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  have he := G.logCoord_top_change 0 i hz
  rw [zero_add,h,G.logCoord_zero,Pi.zero_apply,zero_add] at he
  exact (mem_filter.mp hi).2 he.symm

variable {G} {H : E396Nil κ} {T : H.Morphism G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.map_logCoord {L : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)}
    (hL : E396Tangent T.F L) (x : κ → ℝ) : L (H.logCoord x) = G.logCoord (T.F x) := by
  funext i
  have hh := hL.curve (H.epow x) (H.epow_zero x) _ (H.epow_deriv x) i
  simp only [T.epow] at hh
  exact hh.unique (G.epow_deriv _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.card_le_of_injective [Fintype ι] [Fintype κ]
    (hi : Injective T.F) : Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨L,hL⟩ := T.any.linearization
  have h (x : κ → ℝ) (hx : L x = 0) : x = 0 := by
    obtain ⟨y,rfl⟩ := H.logCoord_surjective x
    rw [map_logCoord hL] at hx
    rw [hi ((G.logCoord_eq_zero hx).trans T.zero.symm),H.logCoord_zero]
  have h' : Injective L := fun a b he =>
    sub_eq_zero.mp (h (a-b) (by rw [map_sub,he,sub_self]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h'
end
end

                
section
open Filter MeasureTheory Topology

noncomputable section

variable {α : Type*} {ι κ : Type} [Fintype ι] [Fintype κ]
    {G : E396Nil ι} {H : E396Nil κ} {U : Ultrafilter α}
    {N : α → ℕ} {g : α → ℝ → ι → ℝ} {h : α → ℝ → κ → ℝ}
    {f : α → ℕ → ℝ} {u d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Refines.card_le (hr : G.Refines H U N g h) :
    Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨T,_,_,_,_,hi,_⟩ := hr
  exact T.card_le_of_injective hi

                                                                         
                                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Minimal.orth [DecidableEq ι] (hm : E396Nil.Minimal u d U N f)
    (hc : Fintype.card ι < u) (hw : ∀ i, G.w i < d) (hg : ∀ X, G.Seq (g X)) :
    ∀ k, G.Sees U N g k → E396Inner U N f k = 0 := by
  obtain ⟨κ,fi,de,H,h,hw',hs,hh,hr⟩ :=
    E396Nil.prepare_strong (U:=U) (N:=N) (d:=d-1) (fun i => Nat.le_sub_one_of_lt (hw i)) hg
  have hc' := hr.card_le.trans_lt hc
  have hd (j) : H.w j < d := by have := H.pos j; have := hw' j; omega
  exact fun k hk => hm H h hc' hd hs hh k (hk.factor hr.factor)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.minimal_iff_orth :
    E396Nil.Minimal u d U N f ↔
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : E396Nil ι) (g : α → ℝ → ι → ℝ),
        Fintype.card ι < u → (∀ i, G.w i < d) → (∀ X, G.Seq (g X)) →
        ∀ k, G.Sees U N g k → E396Inner U N f k = 0) :=
  ⟨fun hm _ _ _ _ _ => hm.orth,fun h _ _ _ G g hc hw _ => h G g hc hw⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.isClosed_minimal {α : Type} (u d : ℕ) (N : α → ℕ)
    {f : α → ℕ → ℝ} (hf : E396UnitBound f) :
    IsClosed {U : Ultrafilter α | E396Nil.Minimal u d U N f} := by
  simp only [minimal_iff_orth, Set.ofPred_forall]
  refine isClosed_iInter fun ι => isClosed_iInter fun fi => isClosed_iInter fun de =>
    isClosed_iInter fun G => isClosed_iInter fun g => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  simpa only [Set.ofPred_forall] using G.isClosed_orth N g hf
end
end

              
section
open Filter Topology MeasureTheory Finset
open scoped ENNReal BigOperators

section

variable {Ω Ξ : Type} (L : E396Law Ω)

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_support : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, V ∈ L.μ.support := by
  have := L.regular
  exact Measure.support_mem_ae_of_regular

                                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.support_avoid {V : Ultrafilter Ω} (hV : V ∈ L.μ.support)
    (P : Ω → Prop) [DecidablePred P]
    (hp : Tendsto (fun X => L.avg X (fun a => if P a then 1 else 0)) L.w.base (𝓝 0)) :
    ∀ᶠ a in (V : Filter Ω), ¬ P a := by
  have := L.probability
  let S := {a | P a}
  have hh : Tendsto (fun X => ∑ a ∈ L.box X, if a ∈ S then L.weight a else 0)
      L.w.base (𝓝 0) := by
    refine hp.congr' (Eventually.of_forall fun X => sum_congr rfl fun a _ => ?_)
    by_cases h : P a <;> simp [h,S]
  have hzero : L.μ {W : Ultrafilter Ω | S ∈ W} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top L.μ _)).mp (tendsto_nhds_unique (L.event_tendsto S) hh)
  apply Ultrafilter.eventually_not.mpr
  intro h
  have hpos := (Measure.mem_support_iff_forall V).mp hV _
    ((isClopen_event S).isOpen.mem_nhds h)
  exact hpos.ne' hzero

                                                                        
                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_avoid_all {I : Type*} (P : I → Ω → Prop) [∀ i, DecidablePred (P i)]
    (hp : ∀ i, Tendsto (fun X => L.avg X (fun a => if P i a then 1 else 0)) L.w.base (𝓝 0)) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ i, ∀ᶠ a in (V : Filter Ω), ¬ P i a :=
  L.ae_support.mono fun _ hV i => L.support_avoid hV (P i) (hp i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_generic (p : Ω → ℕ) (π : Ω → Ξ)
    (hscant : ∀ f : Ξ → ℕ,
      Tendsto (fun X => L.avg X (fun a => if p a = f (π a) then 1 else 0)) L.w.base (𝓝 0)) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ f : Ξ → ℕ, ∀ᶠ a in (V : Filter Ω), p a ≠ f (π a) :=
  L.ae_support.mono fun _ hV f => L.support_avoid hV (fun a => p a = f (π a)) (hscant f)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_box : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ a in (V : Filter Ω), a ∈ L.box (L.π a) := by
  classical
  filter_upwards [L.ae_support] with V hV
  refine (L.support_avoid hV (fun a => a ∉ L.box (L.π a)) ?_).mono fun _ h => not_not.mp h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun X => ?_)
  symm
  exact sum_eq_zero fun a ha => by simp [L.level X a ha,ha]




set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_of_box (P : Ω → Prop)
    (h : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, P a) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∀ᶠ a in (V : Filter Ω), P a := by
  filter_upwards [L.ae_box,L.ae_level] with V hV hπ
  filter_upwards [hV,hπ.eventually h] with a ha hb
  exact hb a ha

                                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_of_avg_zero (f : Ω → ℝ)
    (hf : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, 0 ≤ f a)
    (h : Tendsto (fun X => L.avg X f) L.w.base (𝓝 0)) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, Tendsto f (V : Filter Ω) (𝓝 0) := by
  filter_upwards [L.ae_support] with V hV
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : Tendsto (fun X => L.avg X (fun a => if ε ≤ |f a| then 1 else 0)) L.w.base (𝓝 0) := by
    have hh : Tendsto (fun X => L.avg X f / ε) L.w.base (𝓝 0) := by simpa using h.div_const ε
    refine squeeze_zero' ?_ ?_ hh
    · exact Eventually.of_forall fun X => sum_nonneg fun a ha =>
       mul_nonneg (L.nonneg X a ha) (by dsimp only; split <;> norm_num)
    · filter_upwards [hf] with X hX
      rw [E396Law.avg, E396Law.avg, Finset.sum_div]
      refine sum_le_sum fun a ha => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (L.nonneg _ _ ha)
      rw [abs_of_nonneg (hX a ha)]
      split
      · exact (one_le_div hε).mpr ‹_›
      exact div_nonneg (hX a ha) hε.le
  filter_upwards [L.support_avoid hV (fun a => ε ≤ |f a|) he] with a ha
  simpa only [Real.dist_eq,sub_zero] using (lt_of_not_ge ha)

end
end

               
section
open Filter Topology MeasureTheory Finset
open scoped ENNReal BigOperators

section

variable {Ω Ξ : Type} {V : Ultrafilter Ω} {π : Ω → Ξ} {N : Ξ → ℕ} {M p q : Ω → ℕ}

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.large_of_generic
    (hg : ∀ f : Ξ → ℕ, ∀ᶠ a in (V : Filter Ω), p a ≠ f (π a)) :
    Tendsto p (V : Filter Ω) atTop := by
  rw [tendsto_atTop]
  intro n
  have h : ∀ᶠ a in (V : Filter Ω), ∀ j ∈ Set.Iio n, p a ≠ j :=
    (Filter.eventually_all_finite (Set.finite_Iio n)).mpr fun j _ => hg (fun _ => j)
  filter_upwards [h] with a he
  exact le_of_not_gt fun h => he _ h rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Sample.length_of_full
    (hp : Tendsto p (V : Filter Ω) atTop)
    (hs : ∀ᶠ a in (V : Filter Ω), p a ^ 2 ≤ N (π a))
    (hf : Tendsto (fun a => (p a : ℝ) * M a / N (π a)) (V : Filter Ω) (𝓝 1)) :
    Tendsto M (V : Filter Ω) atTop := by
  rw [tendsto_atTop]
  intro n
  filter_upwards [hp.eventually_gt_atTop (2*n),hs,
    hf.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a ha hb hc
  have hpos : 0 < p a := by omega
  have hN : 0 < N (π a) := lt_of_lt_of_le (pow_pos hpos 2) hb
  have hr := (lt_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N (π a))).mp hc
  have hle : N (π a) < p a * (2 * M a) := by
    have hh : (N (π a) : ℝ) < p a * (2 * (M a : ℝ)) := by linarith
    exact_mod_cast hh
  rw [sq] at hb
  have hpm := lt_of_mul_lt_mul_left (hb.trans_lt hle) (Nat.zero_le _)
  omega

                                                                              
                                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Sample.of_generic
    (hprime : ∀ᶠ a in (V : Filter Ω), (p a).Prime)
    (hsmall : ∀ k : ℕ, ∀ᶠ a in (V : Filter Ω), p a ^ k ≤ N (π a))
    (hg : ∀ f : Ξ → ℕ, ∀ᶠ a in (V : Filter Ω), p a ≠ f (π a))
    (hinside : ∀ᶠ a in (V : Filter Ω), q a + p a * M a ≤ N (π a))
    (hfull : Tendsto (fun a => (p a : ℝ) * M a / N (π a)) (V : Filter Ω) (𝓝 1)) :
    E396Sample (V.map π) N V M where
  π := π
  p := p
  q := q
  original := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine tendsto_atTop_mono' _ ?_ (large_of_generic hg)
    filter_upwards [hsmall 1] with a ha
    simpa only [Function.comp_apply,pow_one] using ha
  sampled := length_of_full (large_of_generic hg) (hsmall 2) hfull
  base := tendsto_map
  prime := hprime
  small := hsmall
  generic := hg
  inside := hinside
  full := hfull

end


section

variable {Ω Ξ : Type} (L : E396Law Ω)

variable [MeasurableSpace (Ultrafilter Ω)] [BorelSpace (Ultrafilter Ω)]

                                                                        
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_of_avg_one (f : Ω → ℝ)
    (hf : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, f a ≤ 1)
    (h : Tendsto (fun X => L.avg X f) L.w.base (𝓝 1)) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, Tendsto f (V : Filter Ω) (𝓝 1) := by
  have hh : Tendsto (fun X => L.avg X (fun a => 1 - f a)) L.w.base (𝓝 0) := by
    have ht : Tendsto (fun X => (1:ℝ) - L.avg X f) L.w.base (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub h
    apply ht.congr'
    filter_upwards [L.total] with X hX
    simp only [avg,mul_sub,mul_one,sum_sub_distrib,hX]
  have hb : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, 0 ≤ 1 - f a :=
    hf.mono fun _ hX a ha => sub_nonneg.mpr (hX a ha)
  filter_upwards [L.ae_of_avg_zero _ hb hh] with V hV
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x := (1:ℝ))).sub hV

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Law.ae_sample (π : Ω → Ξ) (N : Ξ → ℕ) (M p q : Ω → ℕ)
    (hprime : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, (p a).Prime)
    (hsmall : ∀ k : ℕ, ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, p a ^ k ≤ N (π a))
    (hscant : ∀ f : Ξ → ℕ,
      Tendsto (fun X => L.avg X (fun a => if p a = f (π a) then 1 else 0)) L.w.base (𝓝 0))
    (hinside : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, q a + p a * M a ≤ N (π a))
    (hfull : Tendsto (fun X => L.avg X (fun a => (p a : ℝ) * M a / N (π a))) L.w.base (𝓝 1)) :
    ∀ᵐ (V : Ultrafilter Ω) ∂L.μ, ∃ s : E396Sample (V.map π) N V M,
      s.π = π ∧ s.p = p ∧ s.q = q := by
  have hb : ∀ᶠ X in L.w.base, ∀ a ∈ L.box X, (p a : ℝ) * M a / N (π a) ≤ 1 := by
    filter_upwards [hinside,hsmall 0] with X hX hi a ha
    have hpos : 0 < N (π a) := by simpa only [pow_zero,Nat.one_le_iff_ne_zero,
      Nat.pos_iff_ne_zero] using hi a ha
    apply (div_le_one (by exact_mod_cast hpos : (0:ℝ) < N (π a))).mpr
    exact_mod_cast (Nat.le_add_left _ _).trans (hX a ha)
  have hs : ∀ᵐ (V : Ultrafilter Ω) ∂L.μ,
      ∀ k : ℕ, ∀ᶠ a in (V : Filter Ω), p a ^ k ≤ N (π a) :=
    ae_all_iff.mpr fun k => L.ae_of_box _ (hsmall k)
  filter_upwards [L.ae_of_box _ hprime,hs,L.ae_generic p π hscant,L.ae_of_box _ hinside,
    L.ae_of_avg_one _ hb hfull] with V hp hs hg hi hf
  exact ⟨E396Sample.of_generic hp hs hg hi hf,rfl,rfl,rfl⟩

end
end

              
section
open Filter Finset Function
open scoped BigOperators
noncomputable section

                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Site where
  X : ℕ
  j : ℕ
  i : ℕ

                                                                     
                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Jump where
  x : E396Site
  p : ℕ
  q : ℕ
  u : Fin 3

variable (H : ℕ → ℕ) (Q : ℕ → Finset ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.A (x : E396Site) := x.X * 2^x.j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.width (x : E396Site) := x.A / H x.X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.node (x : E396Site) := e396_grid_node x.A (H x.X) x.i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.pitch (x : E396Site) := e396_grid_pitch x.A (H x.X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.T (x : E396Site) : ℝ := (H x.X : ℝ)^2 / (2 * x.A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.stop (x : E396Site) := ⌊x.node H⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.len (x : E396Site) := ⌊x.node H * x.T H⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.start (x : E396Site) := x.stop H - x.len H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.core (x : E396Site) :=
  x.i ∈ e396_grid_core x.A (H x.X) ((Nat.log 2 x.X)^4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.word {w : E396Window} (F : w.A) (c : ℝ) (x : E396Site) (n : ℕ) :=
  F.val x.X ((x.start H:ℤ)+n) - c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.box (X : ℕ) : Finset E396Site :=
  ((range (Nat.sqrt (Nat.log 2 X))).sigma fun j => e396_grid_nodes (X*2^j) (H X)).map
    ⟨fun z => ⟨X,z.1,z.2⟩,by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Site.mass (x : E396Site) : ℝ :=
  (Nat.sqrt (Nat.log 2 x.X):ℝ)⁻¹ * (x.width H:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.delta (e : E396Jump) : ℤ :=
  e396_grid_jump e.x.A (H e.x.X) e.p e.q ((e.u.val:ℤ)-1)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.y (e : E396Jump) : E396Site :=
  ⟨e.x.X,e.x.j,((e.x.i+e.delta H) % (e.x.width H:ℤ)).toNat⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.first (e : E396Jump) : ℕ :=
  max ((e.x.start H+e.p-1)/e.p) (((e.y H).start H+e.q-1)/e.q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.last (e : E396Jump) : ℕ :=
  min (e.x.stop H/e.p) ((e.y H).stop H/e.q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.len (e : E396Jump) := e.last H - e.first H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.left (e : E396Jump) := e.p*e.first H - e.x.start H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.right (e : E396Jump) := e.q*e.first H - (e.y H).start H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.box (X : ℕ) : Finset E396Jump :=
  (E396Site.box H X ×ˢ Q X ×ˢ Q X ×ˢ (univ : Finset (Fin 3))).map
    ⟨fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩,by
      rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
      simpa using h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.mass (e : E396Jump) : ℝ :=
  e.x.mass H * (3*(Q e.x.X).card^2:ℝ)⁻¹

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.word {w : E396Window} (F : w.A) (c : ℝ) (e : E396Jump) (n : ℕ) :=
  F.val e.x.X (e.p*((e.first H:ℤ)+n)) - c

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Jump.word' {w : E396Window} (F : w.A) (c : ℝ) (e : E396Jump) (n : ℕ) :=
  F.val e.x.X (e.q*((e.first H:ℤ)+n)) - c
end
end

              
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable (x : E396Site) (H : ℕ → ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.X_le_A : x.X ≤ x.A :=
  Nat.le_mul_of_pos_right x.X (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.node_range (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    (x.A : ℝ) ≤ x.node H ∧ x.node H ≤ 2*x.A :=
  e396_grid_node_range (by omega)
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hX.trans x.X_le_A)) (mem_range.mp hi).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.T_bounds (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X) :
    0 ≤ x.T H ∧ x.T H ≤ 1 := by
  have hc : (H x.X : ℝ)^2 ≤ x.A := by exact_mod_cast hX.trans x.X_le_A
  have ha : 0 < (x.A:ℝ) := by
    exact_mod_cast (pow_pos (by omega : 0 < H x.X) 2).trans_le (hX.trans x.X_le_A)
  unfold T
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.length_range (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    (H x.X : ℝ)^2 / 2 ≤ x.node H * x.T H ∧ x.node H * x.T H ≤ (H x.X : ℝ)^2 := by
  obtain ⟨hl,hu⟩ := x.node_range H hH hX hi
  have ha : 0 < (x.A:ℝ) := by
    exact_mod_cast (pow_pos (by omega : 0 < H x.X) 2).trans_le (hX.trans x.X_le_A)
  have he : x.A * x.T H = (H x.X : ℝ)^2 / 2 := by unfold T; field_simp
  have ht := (x.T_bounds H hH hX).1
  refine ⟨he.ge.trans (mul_le_mul_of_nonneg_right hl ht),
    (mul_le_mul_of_nonneg_right hu ht).trans ?_⟩
  rw [mul_assoc,he]
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.len_bounds (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    H x.X ^ 2 ≤ 3 * x.len H ∧ x.len H ≤ H x.X ^ 2 := by
  obtain ⟨hl,hu⟩ := x.length_range H hH hX hi
  have hp := Nat.floor_le (show 0 ≤ x.node H*x.T H by linarith [sq_nonneg (H x.X:ℝ)])
  have ht := Nat.lt_floor_add_one (x.node H*x.T H)
  unfold len
  constructor
  · have hh : (3:ℝ) ≤ H x.X := by exact_mod_cast hH
    have hc : (H x.X : ℝ)^2 ≤ 3 * (⌊x.node H*x.T H⌋₊:ℝ) := by nlinarith
    exact_mod_cast hc
  · exact_mod_cast hp.trans hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.len_le_stop (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    x.len H ≤ x.stop H :=
  (x.len_bounds H hH hX hi).2.trans ((hX.trans x.X_le_A).trans
    (Nat.le_floor (x.node_range H hH hX hi).1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.start_len (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    x.start H + x.len H = x.stop H :=
  Nat.sub_add_cancel (x.len_le_stop H hH hX hi)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.stop_le (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    x.stop H ≤ 2*x.A := by
  obtain ⟨hl,hu⟩ := x.node_range H hH hX hi
  have hh := Nat.floor_le ((Nat.cast_nonneg _).trans hl)
  unfold stop
  exact_mod_cast hh.trans hu

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.endpoint_error (hH : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X)) :
    |(x.stop H : ℝ) - x.node H| ≤ 1 ∧
    |(x.start H : ℝ) - (1 - x.T H)*x.node H| ≤ 1 := by
  have hn := (Nat.cast_nonneg _).trans (x.node_range H hH hX hi).1
  have hs : (x.stop H : ℝ) ≤ x.node H := Nat.floor_le hn
  have ht : x.node H < (x.stop H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (x.len H : ℝ) ≤ x.node H*x.T H := Nat.floor_le
    (mul_nonneg hn (x.T_bounds H hH hX).1)
  have hv : x.node H*x.T H < (x.len H : ℝ) + 1 := Nat.lt_floor_add_one _
  have he : (x.start H : ℝ) + x.len H = x.stop H := by exact_mod_cast x.start_len H hH hX hi
  constructor <;> rw [abs_le] <;> constructor <;> linarith
end
end

               
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {a b c d p q h : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_round (a : ℕ) (hp : 0 < p) :
    a ≤ p*((a+p-1)/p) ∧ p*((a+p-1)/p) ≤ a+p := by
  have hh := Nat.lt_mul_div_succ (a+p-1) hp
  rw [Nat.mul_succ] at hh
  exact ⟨by omega,(Nat.mul_div_le _ _).trans (Nat.sub_le _ _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_first (hp : 0 < p) (hq : 0 < q) (hb : p ≤ h)
    (hs : p*c ≤ q*a + 20*q*h) :
    p * max ((a+p-1)/p) ((c+q-1)/q) ≤ a + 21*h := by
  rcases max_choice ((a+p-1)/p) ((c+q-1)/q) with he|he <;> rw [he]
  · exact (e396_mesh_round a hp).2.trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left _ (e396_mesh_round c hq).2).trans ?_
  rw [mul_add,mul_add]
  have hh := Nat.mul_le_mul_right q hb
  nlinarith only [hs,hh]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_last (hp : 0 < p) (hq : 0 < q) (hb : p ≤ h)
    (hs : q*b ≤ p*d + 20*q*h) :
    b ≤ p * min (b/p) (d/q) + 21*h := by
  rcases min_choice (b/p) (d/q) with he|he <;> rw [he]
  · have hh := Nat.lt_mul_div_succ b hp
    rw [Nat.mul_succ] at hh
    omega
  apply Nat.le_of_mul_le_mul_left _ hq
  have hh := Nat.lt_mul_div_succ d hq
  rw [Nat.mul_succ] at hh
  nlinarith only [hs,Nat.mul_le_mul_left p hh.le,Nat.mul_le_mul_right q hb]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.first_left (e : E396Jump) (H : ℕ → ℕ) (hp : 0 < e.p) :
    e.p * e.first H = e.x.start H + e.left H := by
  have hh : e.x.start H ≤ e.p * e.first H :=
    (e396_mesh_round _ hp).1.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
  exact (Nat.add_sub_of_le hh).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.first_right (e : E396Jump) (H : ℕ → ℕ) (hq : 0 < e.q) :
    e.q * e.first H = (e.y H).start H + e.right H := by
  have hh : (e.y H).start H ≤ e.q * e.first H :=
    (e396_mesh_round _ hq).1.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  exact (Nat.add_sub_of_le hh).symm

                                                                   
                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_length (hp : 0 < p) (hq : 0 < q) (hb : p ≤ h)
    (hs : p*c ≤ q*a + 20*q*h) (ht : q*b ≤ p*d + 20*q*h)
    {t F L : ℕ} (hab : a+t = b)
    (hf : F = max ((a+p-1)/p) ((c+q-1)/q)) (hl : L = min (b/p) (d/q)) :
    t ≤ p * (L - F) + 42*h := by
  have hu := e396_mesh_first hp hq hb hs
  have hv := e396_mesh_last hp hq hb ht
  rw [← hf] at hu
  rw [← hl] at hv
  rw [Nat.mul_sub]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396MeshPart (h p t a M : ℕ) : Prop where
  inside : a + p*M ≤ t
  full : t ≤ p*M + 128*h
  scale : h^2 ≤ 12*(p*M)
  half : t ≤ 2*(p*M)
  positive : 0 < M

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_part {t F L s : ℕ} (hh : 512 ≤ h) (hl : h^2 ≤ 3*t)
    (ht : t ≤ p*(L-F) + 42*h) (hf : p*F = a+s) (hb : p*L ≤ a+t) :
    E396MeshPart h p t s (L-F) := by
  have hsize : 512*h ≤ h^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hh
  have ht' : 0 < L-F := by
    by_contra! h
    rw [show L-F=0 by omega,mul_zero] at ht
    omega
  refine ⟨?_,by omega,by omega,by omega,ht'⟩
  have he : p * (L-F) + p*F = p*L := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : F ≤ L)]
  omega
end
end

               
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {a b p q h : ℕ} {x y c : ℝ}

                                                                   
                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mesh_cross (hh : 1 ≤ h) (hq : 0 < q) (hpq : p ≤ 2*q)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hm : |x - (p:ℝ)/q*y| ≤ 16*h)
    (hx : |(a:ℝ)-c*x| ≤ 1) (hy : |(b:ℝ)-c*y| ≤ 1) :
    p*b ≤ q*a + 20*q*h ∧ q*a ≤ p*b + 20*q*h := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hpq' : (p:ℝ) ≤ 2*q := by exact_mod_cast hpq
  have he : |(q:ℝ)*a - p*b| ≤ 20*q*h := by
    have hu : (q:ℝ)*a - p*b =
        (q:ℝ)*(a-c*x) + c*(q:ℝ)*(x-(p:ℝ)/q*y) - (p:ℝ)*(b-c*y) := by
      field_simp
      ring
    rw [hu]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    simp only [abs_mul,abs_of_nonneg hc,abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),
      abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
    have hl := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg q)
    have hr := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg p)
    have ht := mul_le_mul (mul_le_of_le_one_left (Nat.cast_nonneg q) hc') hm
      (abs_nonneg _) (Nat.cast_nonneg q)
    nlinarith only [hl,hr,ht,hpq',le_mul_of_one_le_right (Nat.cast_nonneg q) hh']
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor
  · have hh : (p:ℝ)*b ≤ q*a + 20*q*h := by linarith
    exact_mod_cast hh
  · have hh : (q:ℝ)*a ≤ p*b + 20*q*h := by linarith
    exact_mod_cast hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.endpoint_cross {x y : E396Site} (H : ℕ → ℕ)
    (hy : y.X = x.X) (ha : y.A = x.A)
    (hh : 3 ≤ H x.X) (hX : H x.X ^ 2 ≤ x.X)
    (hi : x.i ∈ e396_grid_nodes x.A (H x.X))
    (hj : y.i ∈ e396_grid_nodes y.A (H y.X))
    (hq : 0 < q) (hpq : p ≤ 2*q) (hm : |x.node H - (p:ℝ)/q*y.node H| ≤ 16*H x.X) :
    p*y.start H ≤ q*x.start H + 20*q*H x.X ∧
    q*x.stop H ≤ p*y.stop H + 20*q*H x.X := by
  have hx := x.endpoint_error H hh hX hi
  have hy' := y.endpoint_error H (by rwa [hy]) (by rwa [hy]) hj
  have ht : y.T H = x.T H := by unfold T; rw [hy,ha]
  rw [ht] at hy'
  obtain ⟨hl,hu⟩ := x.T_bounds H hh hX
  exact ⟨(e396_mesh_cross (by omega) hq hpq (by linarith) (by linarith) hm hx.2 hy'.2).1,
    (e396_mesh_cross (by omega) hq hpq zero_le_one le_rfl hm
      (by rw [one_mul]; exact hx.1) (by rw [one_mul]; exact hy'.1)).2⟩
end
end

                
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable (e : E396Jump) (H : ℕ → ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Jump.Bounds : Prop where
  inside_left : e.left H + e.p*e.len H ≤ e.x.len H
  inside_right : e.right H + e.q*e.len H ≤ (e.y H).len H
  full_left : e.x.len H ≤ e.p*e.len H + 128*H e.x.X
  full_right : (e.y H).len H ≤ e.q*e.len H + 128*H e.x.X
  scale_left : H e.x.X ^ 2 ≤ 12*(e.p*e.len H)
  scale_right : H e.x.X ^ 2 ≤ 12*(e.q*e.len H)
  half_left : e.x.len H ≤ 2*(e.p*e.len H)
  half_right : (e.y H).len H ≤ 2*(e.q*e.len H)
  positive : 0 < e.len H

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.u_bound : |(e.u.val:ℤ)-1| ≤ 1 := by
  rw [abs_le]
  have := e.u.isLt
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.bounds (hH : 512 ≤ H e.x.X) (hX : H e.x.X ^ 2 ≤ e.x.X)
    (hp : 0 < e.p) (hq : 0 < e.q) (hpH : e.p ≤ H e.x.X) (hqH : e.q ≤ H e.x.X)
    (hpq : e.p ≤ 2*e.q) (hqp : e.q ≤ 2*e.p)
    (he : E396GridEdge e.x.A (H e.x.X) ((Nat.log 2 e.x.X)^4)
      e.x.i (e.y H).i e.p e.q ((e.u.val:ℤ)-1)) :
    e.Bounds H := by
  have hh : 3 ≤ H e.x.X := by omega
  have h0 : 0 < H e.x.X := by omega
  have ha : H e.x.X ≤ e.x.A :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hX.trans e.x.X_le_A)
  have hu : |-((e.u.val:ℤ)-1)| ≤ 1 := by rw [abs_neg]; exact e.u_bound
  have hc : |(e.y H).node H - (e.q:ℝ)/e.p * e.x.node H| ≤ 16*H e.x.X :=
    e396_grid_jump_node h0 ha he.left he.right hp hq hqp e.u_bound he.jump
  have hd : |e.x.node H - (e.p:ℝ)/e.q * (e.y H).node H| ≤ 16*H e.x.X :=
    e396_grid_jump_node h0 ha he.right he.left hq hp hpq hu he.reverse.jump
  obtain ⟨hl,hr⟩ := E396Site.endpoint_cross (x:=e.x) (y:=e.y H) H rfl rfl hh hX
    he.left he.right hq hpq hd
  obtain ⟨hl',hr'⟩ := E396Site.endpoint_cross (x:=e.y H) (y:=e.x) H rfl rfl hh hX
    he.right he.left hp hqp hc
  have hx := e.x.start_len H hh hX he.left
  have hy := (e.y H).start_len H hh hX he.right
  have hx' := e396_mesh_length (F:=e.first H) (L:=e.last H) hp hq hpH hl hr hx rfl rfl
  have hy' := e396_mesh_length (F:=e.first H) (L:=e.last H) hq hp hqH hl' hr' hy
    (max_comm _ _) (min_comm _ _)
  have hu₁ : e.p*e.last H ≤ e.x.start H+e.x.len H := by
    rw [hx]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)
  have hu₂ : e.q*e.last H ≤ (e.y H).start H+(e.y H).len H := by
    rw [hy]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)
  have hs := e396_mesh_part hH (e.x.len_bounds H hh hX he.left).1 hx'
    (e.first_left H hp) hu₁
  have ht := e396_mesh_part hH ((e.y H).len_bounds H hh hX he.right).1 hy'
    (e.first_right H hq) hu₂
  exact ⟨hs.inside,ht.inside,hs.full,ht.full,hs.scale,ht.scale,hs.half,ht.half,hs.positive⟩
end
end

             
section
open Filter Finset Function Topology MeasureTheory
open scoped BigOperators
noncomputable section

section

variable (H : ℕ → ℕ) (Q : ℕ → Finset ℕ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.mem_box (X : ℕ) (x : E396Site) :
    x ∈ E396Site.box H X ↔
      x.X = X ∧ x.j < Nat.sqrt (Nat.log 2 X) ∧ x.i < x.width H := by
  rcases x with ⟨Y,j,i⟩
  simp only [box,Finset.mem_map,mem_sigma,mem_range,
    e396_grid_nodes,Sigma.exists,width,A]
  constructor
  · rintro ⟨_,_,⟨hj,hi⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,hj,hi⟩
  · rintro ⟨rfl,hj,hi⟩
    exact ⟨j,i,⟨hj,hi⟩,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.mem_box (X : ℕ) (e : E396Jump) :
    e ∈ E396Jump.box H Q X ↔
      e.x ∈ E396Site.box H X ∧ e.p ∈ Q X ∧ e.q ∈ Q X := by
  rcases e with ⟨x,p,q,u⟩
  simp only [box,Finset.mem_map,mem_product,Prod.exists,
    mem_univ,and_true]
  constructor
  · rintro ⟨_,_,_,_,h,rfl,rfl,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨x,p,q,u,h,rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Site.sum_mass_mul (X : ℕ) (f : E396Site → ℝ) :
    ∑ x ∈ E396Site.box H X, x.mass H * f x =
      𝔼 b ∈ range (Nat.sqrt (Nat.log 2 X)),
        𝔼 i ∈ e396_grid_nodes (X*2^b) (H X), f ⟨X,b,i⟩ := by
  rw [box,sum_map,Finset.sum_sigma]
  simp only [mass,width,A,expect_eq_sum_div_card,
    e396_grid_nodes,card_range,div_eq_inv_mul,mul_sum,← mul_assoc]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.sum_mass_mul (X : ℕ) (f : E396Jump → ℝ) :
    ∑ e ∈ E396Jump.box H Q X, e.mass H Q * f e =
      ∑ x ∈ E396Site.box H X, x.mass H *
        (𝔼 p ∈ Q X, 𝔼 q ∈ Q X, 𝔼 u : Fin 3, f ⟨x,p,q,u⟩) := by
  rw [box,sum_map,Finset.sum_product]
  refine sum_congr rfl fun x hx => ?_
  have hX := ((E396Site.mem_box H X x).mp hx).1
  simp only [mass,Finset.sum_product,
    expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat,div_eq_inv_mul,mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
  change x.mass H * (3*(Q x.X).card^2:ℝ)⁻¹ * f ⟨x,p,q,u⟩ = _
  rw [hX,mul_inv_rev,← inv_pow]
  ring

end

section

variable {w : E396Window} {H R : ℕ → ℕ} {F : w.A} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_total (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∑ x ∈ E396Site.box H X, x.mass H = 1 := by
  filter_upwards [hH.tendsto.eventually_gt_atTop 0,hH.2,
    w.cofinal (e396_tendsto_sqrt_log.eventually_gt_atTop 0)] with X h hx ht
  have hh := E396Site.sum_mass_mul H X (fun _ => 1)
  simp only [mul_one] at hh
  rw [hh]
  refine (expect_congr rfl fun b _ => ?_).trans (expect_const ⟨0,mem_range.mpr ht⟩ (1:ℝ))
  have ha : H X ≤ X*2^b := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
    (hx.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  exact expect_const ⟨0,mem_range.mpr (e396_grid_num h ha).1⟩ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.superScale.sites (hH : w.superScale H) : E396Law E396Site where
  w := w
  π := E396Site.X
  box := E396Site.box H
  weight := E396Site.mass H
  nonneg := fun _ _ _ => by unfold E396Site.mass; positivity
  level := fun X x hx => ((E396Site.mem_box H X x).mp hx).1
  total := hH.sites_total

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.superScale.sites_avg (hH : w.superScale H) (X : ℕ) (f : E396Site → ℝ) :
    hH.sites.avg X f = 𝔼 b ∈ range (Nat.sqrt (Nat.log 2 X)),
        𝔼 i ∈ e396_grid_nodes (X*2^b) (H X), f ⟨X,b,i⟩ :=
  E396Site.sum_mass_mul H X f

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_total (hQ : w.StableBand F H R Q) (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∑ e ∈ E396Jump.box H Q X, e.mass H Q = 1 := by
  filter_upwards [hH.sites_total,hQ.grid_many 0] with X ht hq
  have hne : (Q X).Nonempty := Finset.card_pos.mp (by simpa using hq)
  have hh := E396Jump.sum_mass_mul H Q X (fun _ => 1)
  simpa only [mul_one,Fintype.expect_const,expect_const hne,ht] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Window.StableBand.jumps (hQ : w.StableBand F H R Q) (hH : w.superScale H) :
    E396Law E396Jump where
  w := w
  π := fun e => e.x.X
  box := E396Jump.box H Q
  weight := E396Jump.mass H Q
  nonneg := fun _ _ _ => by unfold E396Jump.mass E396Site.mass; positivity
  level := fun X e he => hH.sites.level X e.x ((E396Jump.mem_box H Q X e).mp he).1
  total := hQ.jumps_total hH

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jumps_avg (hQ : w.StableBand F H R Q) (hH : w.superScale H)
    (X : ℕ) (f : E396Jump → ℝ) :
    (hQ.jumps hH).avg X f = hH.sites.avg X
      (fun x => 𝔼 p ∈ Q X, 𝔼 q ∈ Q X, 𝔼 u : Fin 3, f ⟨x,p,q,u⟩) :=
  E396Jump.sum_mass_mul H Q X f

end
end
end

                    
section
open Finset Filter Topology
open scoped BigOperators
noncomputable section

variable {w : E396Window} {F : w.A} {H R : ℕ → ℕ} {Q : ℕ → Finset ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Jump.edge_of_core (e : E396Jump) (H : ℕ → ℕ)
    (hH : 0 < H e.x.X) (hX : H e.x.X ≤ e.x.X) (hp : 0 < e.p) (hq : 0 < e.q)
    (hb : 0 < (Nat.log 2 e.x.X)^4) {M : ℕ} (hpr : M ≤ e.p) (hqr : M ≤ e.q)
    (hpb : e.p*(Nat.log 2 e.x.X)^4 ≤ M*((Nat.log 2 e.x.X)^4+1))
    (hqb : e.q*(Nat.log 2 e.x.X)^4 ≤ M*((Nat.log 2 e.x.X)^4+1))
    (hi : e.x.core H) :
    E396GridEdge e.x.A (H e.x.X) ((Nat.log 2 e.x.X)^4)
      e.x.i (e.y H).i e.p e.q ((e.u.val:ℤ)-1) := by
  obtain ⟨j,hj⟩ := e396_grid_mesh_edge hH (hX.trans e.x.X_le_A) hp hq hb hpr hqr hpb hqb
    e.u_bound hi
  have hh : j < e.x.width H := mem_range.mp hj.right
  have he : (e.y H).i = j := by
    change ((e.x.i+e.delta H) % (e.x.width H:ℤ)).toNat = j
    rw [delta,← hj.jump,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hh),Int.toNat_natCast]
  rw [he]
  exact hj

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jump_edges (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ e ∈ E396Jump.box H Q X, e.x.core H →
      E396GridEdge e.x.A (H e.x.X) ((Nat.log 2 e.x.X)^4)
        e.x.i (e.y H).i e.p e.q ((e.u.val:ℤ)-1) := by
  obtain ⟨k,_,hk⟩ := hQ.good
  filter_upwards [hk,hH.tendsto.eventually_gt_atTop 0,hH.2,
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0)] with X h h0 hx hl e he hi
  obtain ⟨he,hp,hq⟩ := (E396Jump.mem_box H Q X e).mp he
  have hX := ((E396Site.mem_box H X e.x).mp he).1
  subst X
  exact e.edge_of_core H h0 ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans hx)
    (h.prime _ hp).pos (h.prime _ hq).pos (pow_pos hl _) (h.level _ hp) (h.level _ hq)
    (h.close _ hp) (h.close _ hq) hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.StableBand.jump_bounds (hQ : w.StableBand F H R Q)
    (hH : w.superScale H) :
    ∀ᶠ X in w.base, ∀ e ∈ E396Jump.box H Q X, e.x.core H → e.Bounds H := by
  obtain ⟨k,_,hk⟩ := hQ.good
  filter_upwards [hk,hH.tendsto.eventually_ge_atTop 512,hH.2,
    w.cofinal (e396_tendsto_log.eventually_gt_atTop 0),hQ.jump_edges hH]
    with X h h0 hx hl hed e he hi
  have edge := hed _ he hi
  obtain ⟨he,hp,hq⟩ := (E396Jump.mem_box H Q X e).mp he
  have hX := ((E396Site.mem_box H X e.x).mp he).1
  subst X
  have hh := (Nat.pow_le_pow_right (by omega : 0 < H e.x.X)
    (by decide : 2 ≤ 4)).trans hx
  have hj (p : ℕ) (h₁ : p ∈ Q e.x.X) : p ≤ H e.x.X :=
    (Nat.le_self_pow (by omega : k e.x.X + 4 ≠ 0) _).trans (h.top _ h₁)
  have hc (p q : ℕ) (hp : p ∈ Q e.x.X) (hq : q ∈ Q e.x.X) : q ≤ 2*p :=
    (e396_grid_level_ratio (h.prime _ hp).pos (pow_pos hl 4) (h.level _ hp) (h.level _ hq)
      (h.close _ hp) (h.close _ hq)).1
  exact e.bounds H h0 hh (h.prime _ hp).pos (h.prime _ hq).pos
    (hj _ hp) (hj _ hq) (hc _ _ hq hp) (hc _ _ hp hq) edge
end
end
