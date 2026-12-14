import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Bridge
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Edge
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11
namespace KcShift95.Wide.Moment
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10 KcSec10.MW
open KcThm26.CM.GM (GoodScale prodCard_iff)
open KcSec10.W KcSec10.W.TR
open ChowlaMT (r_rel)
noncomputable section
local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q
def M_RW (P : KcSec10.W.TR.PrmW) (Nr : ℝ) (s t₀ r_tilde : ℝ) : ℂ :=
  let W_box :=
    ((Finset.Icc (-((2^18 * RR P * P.D * P.Y : ℕ) : ℤ)) ((2^18 * RR P * P.D * P.Y : ℕ) : ℤ)) ×ˢ (Finset.Icc (-((2^18 * RR P * P.D * P.Y : ℕ) : ℤ)) ((2^18 * RR P * P.D * P.Y : ℕ) : ℤ))).filter
      (fun w =>
        Int.gcd w.1 w.2 = 1 ∧
        1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
        s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
        1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          (Nr / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ∧
        t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
          (Nr / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
  let relStates := (W_box ×ˢ C_set P).filter (fun sc =>
    goodState P sc.2 (r_rel sc.1 r_tilde) ∧
    P.ext sc.2 (rho2 Nr (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)) sc.1 (s, t₀, r_tilde)))
  let validLoop := fun (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) =>
    (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
    (γ ⟨2 * RR P, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
    (∀ j : Fin (2 * RR P),
      let u := γ j.castSucc
      let u' := γ j.succ
      let d := Nat.gcd u.2 u'.2
      (u.2 / d) ∈ A_Y P ∧ (u'.2 / d) ∈ A_Y P ∧ P.D ≤ d ∧ d < 2 * P.D ∧
      (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
    (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
      ∀ j₁ j₂ : Fin (2 * RR P + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
        (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => relStates)).filter validLoop,
    (κ_J P : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * RR P + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * RR P),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        let x := ((P.D * P.Y * P.M : ℕ) : ℝ) * s
        let y := (P.N₀ : ℝ) * t₀
        let p1 := cellPtW x y Nr r_tilde u u'
        let p2 := cellPtW x y Nr r_tilde u' u
        (((setInd P.U a * setInd P.U b *
          (if (P.T a).1 ≤ p1 ∧ p1 ≤ (P.T a).2 then (1 : ℝ) else 0) *
          (if (P.T b).1 ≤ p2 ∧ p2 ≤ (P.T b).2 then (1 : ℝ) else 0)) : ℝ) : ℂ) *
        (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
          P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
          H_min_rel P ((-detw) / (d : ℤ)) a b)

/-- Proposition A.11 for the weighted model moment of Step 6. -/
def A11Stmt : Prop :=
  ∀ (θ₂ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ F t A₀ d₁ γ₀ : ℝ, 0 < F → F < t → 0 ≤ d₁ → 0 ≤ γ₀ → t + d₁ + 3 ≤ A₀ →
  ∀ k : ℕ, 1 ≤ k → 2 * t + ϱ < ι * k → t + d₁ + ϱ < ι * k →
  ∀ η ψ : ℝ → ℝ, KcThm26.IsBump η → KcThm26.IsCutoff ψ →
  ∀ B₀ : ℝ, 2 ≤ B₀ → BfunA11 k t A₀ d₁ ≤ B₀ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (P : KcSec10.W.TR.PrmW) (Nr xmax : ℝ),
    P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.k = k → P.A₀ = A₀ → P.η = η → P.ψ = ψ →
    1 / 5 ≤ P.g₁ → P.g₂ ≤ 7 / 10 → N₀ ≤ P.H → KcThm26.Family P.H k P.lam B₀ θ₂ →
    1 ≤ P.M → 1 ≤ P.N₀ → 1 ≤ P.Y → (KcThm26.AY P.H k P.lam P.Y).Nonempty → 1 ≤ P.D →
    P.D ≤ (4 * P.Y) ^ (2 * KcSec10.W.TR.JJ P) →
    xmax * Real.log (P.H : ℝ) ^ (-γ₀ - 1) ≤ (P.M : ℝ) * (P.N₀ : ℝ) →
    ∀ l υ₁ : ℝ, Born.IsCells xmax l P.T → 0 < υ₁ → υ₁ ≤ 1 →
    Real.log (P.H : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((P.M : ℝ) * (P.N₀ : ℝ))) →
    (∀ b ∈ P.U, b ∈ KcThm26.AY P.H k P.lam P.Y → Born.nuY P.H Nr k P.lam P.T P.Y b ≤ υ₁) →
    (∀ c ρ, P.ext c ρ ↔
      Born.G3 P.H Nr k P.lam P.T P.Y P.D d₁ γ₀ ((P.M : ℝ) * (P.N₀ : ℝ)) c ρ) →
    ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖M_RW P Nr s t₀ r‖ ≤
        C' * (Real.log (P.H : ℝ) ^ (-F) *
          Real.sqrt (υ₁ * min 1 (l / ((P.M : ℝ) * (P.N₀ : ℝ))))) ^ (2 * KcSec10.W.TR.RR P)

theorem rho2_eq (Nr : ℝ) (M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (w : ℤ × ℤ) :
    KcSec10.W.TR.rho2 Nr (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ)) w (s, t₀, r) =
      Born.rho2Rel Nr M₁ M₂ Y D s t₀ r w := by
  have hr : ChowlaMT.r_rel w r = rrel r w := rfl
  simp only [KcSec10.W.TR.rho2, Born.rho2Rel, u1Pt, Born.u2Pt, KcSec10.W.TR.F1, KcSec10.W.TR.F2, hr]
  rw [div_div]
  ring

theorem multInd_eq (U : Finset ℕ) (u v : Vertex) :
    multInd U u v = KcSec10.W.setInd U (u.2 / Nat.gcd u.2 v.2) *
      KcSec10.W.setInd U (v.2 / Nat.gcd u.2 v.2) := by
  unfold multInd KcSec10.W.setInd
  by_cases h1 : u.2 / Nat.gcd u.2 v.2 ∈ U <;> by_cases h2 : v.2 / Nat.gcd u.2 v.2 ∈ U <;>
    simp [h1, h2]

theorem fac_eq (A B c₁ c₂ p m : ℝ) (hm : m = B * A) (H₁ H₂ : ℂ) (hH : H₁ = H₂) :
    ((A * B * c₁ * c₂ : ℝ) : ℂ) * (p : ℂ) * H₁ = ((p * (m * c₁ * c₂) : ℝ) : ℂ) * H₂ := by
  subst hm hH; push_cast; ring

/-- The model of Proposition A.11 attached to the parameters `P` of Step 6. -/
abbrev modelOf (P : KcSec10.W.TR.PrmW) (Nr : ℝ) (s t₀ r d₁ γ₀ : ℝ) : ModelParamsW :=
  Born.modelA11 P.lam P.H Nr P.k P.ι P.ϱ P.A₀ P.η P.ψ P.M P.N₀ P.Y P.D s t₀ r P.g₁ P.g₂ d₁ γ₀ P.U P.T

set_option maxHeartbeats 2000000 in
theorem good_iff (P : KcSec10.W.TR.PrmW) (Nr : ℝ) (s t₀ r d₁ γ₀ : ℝ) (hg : GoodScale P.H P.k P.lam)
    (hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (KcThm26.markSet P.H P.k P.lam i) (KcThm26.markSet P.H P.k P.lam j))
    (hY1 : 1 ≤ P.Y) (hg₁ : 1 / 5 ≤ P.g₁) (hg₂ : P.g₂ ≤ 7 / 10)
    (hext : ∀ c ρ, P.ext c ρ ↔
      Born.G3 P.H Nr P.k P.lam P.T P.Y P.D d₁ γ₀ ((P.M : ℝ) * (P.N₀ : ℝ)) c ρ)
    (u : (ℤ × ℤ) × ℕ) :
    (KcSec10.W.TR.goodState P u.2 (ChowlaMT.r_rel u.1 r) ∧
      P.ext u.2 (KcSec10.W.TR.rho2 Nr (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ))
        u.1 (s, t₀, r))) ↔
    ((modelOf P Nr s t₀ r d₁ γ₀).good u.2 (rrel (modelOf P Nr s t₀ r d₁ γ₀).r u.1) ∧
      (modelOf P Nr s t₀ r d₁ γ₀).test u.1 u.2) := by
  have hb := good_bridgeW (r := r) hg hdisj hY1 hg₁ hg₂ (modelOf P Nr s t₀ r d₁ γ₀)
    rfl rfl rfl rfl rfl rfl u
  rw [hext, rho2_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hb.mp h1
    exact ⟨h3, h4, h2⟩
  · rintro ⟨h3, h4, h2⟩
    exact ⟨hb.mpr ⟨h3, h4⟩, h2⟩

set_option maxHeartbeats 1000000 in
theorem factor_eq (P : KcSec10.W.TR.PrmW) (Nr : ℝ) (s t₀ r d₁ γ₀ : ℝ)
    (hVV : KcSec10.W.TR.Vp P = VV P.lam P.H (Finset.range P.k)) (u u' : (ℤ × ℤ) × ℕ) :
    (let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
      let x := ((P.D * P.Y * P.M : ℕ) : ℝ) * s
      let y := (P.N₀ : ℝ) * t₀
      let p1 := KcSec10.W.TR.cellPtW x y Nr r u u'
      let p2 := KcSec10.W.TR.cellPtW x y Nr r u' u
      (((KcSec10.W.setInd P.U a * KcSec10.W.setInd P.U b *
        (if (P.T a).1 ≤ p1 ∧ p1 ≤ (P.T a).2 then (1 : ℝ) else 0) *
        (if (P.T b).1 ≤ p2 ∧ p2 ≤ (P.T b).2 then (1 : ℝ) else 0)) : ℝ) : ℂ) *
      (((1 : ℝ) / (((KcSec10.W.TR.JJ P + 1 : ℝ) ^ P.k) * KcSec10.W.TR.Vp P) *
        ((P.D : ℝ) / (d : ℝ)) *
        P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) *
        KcSec10.W.TR.H_min_rel P ((-detw) / (d : ℤ)) a b) =
    (modelOf P Nr s t₀ r d₁ γ₀).edge u u' := by
  have hH : ∀ z a b, KcSec10.W.TR.H_min_rel P z a b =
      Hrel (modelOf P Nr s t₀ r d₁ γ₀).ψ (modelOf P Nr s t₀ r d₁ γ₀).level (modelOf P Nr s t₀ r d₁ γ₀).Y
        z a b := fun _ _ _ => rfl
  have hJ : ((KcSec10.W.TR.JJ P : ℕ) : ℝ) = (((modelOf P Nr s t₀ r d₁ γ₀).Jn : ℕ) : ℝ) := rfl
  have hcp : KcSec10.W.TR.cellPtW = cellPt := rfl
  dsimp only
  rw [hVV, hH, hJ, hcp]
  have hew : (modelOf P Nr s t₀ r d₁ γ₀).ew.w u u' = KcSec10.W.setInd P.U (u.2 / Nat.gcd u.2 u'.2) *
      KcSec10.W.setInd P.U (u'.2 / Nat.gcd u.2 u'.2) *
      inCell P.T (u'.2 / Nat.gcd u.2 u'.2)
        (cellPt (((P.D * P.Y * P.M : ℕ) : ℝ) * s) ((P.N₀ : ℝ) * t₀) Nr r u u') *
      inCell P.T (u.2 / Nat.gcd u.2 u'.2)
        (cellPt (((P.D * P.Y * P.M : ℕ) : ℝ) * s) ((P.N₀ : ℝ) * t₀) Nr r u' u) := by
    rw [← multInd_eq]; rfl
  unfold K95W.MomentParams.edge
  dsimp only
  rw [hew]
  dsimp only [modelOf, Born.modelA11, modelParamsW, inCell, ChowlaRMC.det]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem moment_eq (P : KcSec10.W.TR.PrmW) (Nr : ℝ) (s t₀ r d₁ γ₀ : ℝ) (hg : GoodScale P.H P.k P.lam)
    (hdisj : ∀ i j : Fin P.k, i ≠ j →
      Disjoint (KcThm26.markSet P.H P.k P.lam i) (KcThm26.markSet P.H P.k P.lam j))
    (hY1 : 1 ≤ P.Y) (hg₁ : 1 / 5 ≤ P.g₁) (hg₂ : P.g₂ ≤ 7 / 10)
    (hext : ∀ c ρ, P.ext c ρ ↔
      Born.G3 P.H Nr P.k P.lam P.T P.Y P.D d₁ γ₀ ((P.M : ℝ) * (P.N₀ : ℝ)) c ρ)
    (hAY : KcThm26.AY P.H P.k P.lam P.Y = KcThm26.CM.AY P.lam P.H (Finset.range P.k) P.Y)
    (hVm : KcThm26.Vmass P.H P.k P.lam = KcThm26.CM.VV P.lam P.H (Finset.range P.k)) :
    M_RW P Nr s t₀ r =
      (modelOf P Nr s t₀ r d₁ γ₀).moment (2 * KcSec10.W.TR.RR P) := by
  set PP := modelOf P Nr s t₀ r d₁ γ₀ with hPP
  have hAYe : KcSec10.W.TR.A_Y P = PP.active := hAY
  have hVV : KcSec10.W.TR.Vp P = VV P.lam P.H (Finset.range P.k) := hVm
  have hκ : KcSec10.W.TR.κ_J P = PP.κ := by
    simp only [KcSec10.W.TR.κ_J, K95W.MomentParams.κ]
    rw [hVV]
    rfl
  have hcset : ∀ cc, cc ∈ KcSec10.W.TR.C_set P ↔ cc ∈ PP.cset := by
    intro cc
    simp only [KcSec10.W.TR.C_set, K95W.MomentParams.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff hg (KcSec10.W.TR.JJ P + 1) cc)
  unfold M_RW
  lift_lets
  intro W_box relStates validLoop
  have hwbox : W_box = PP.wbox := Finset.filter_congr (fun w _ => Iff.rfl)
  have hstates : relStates = PP.states := by
    ext u
    simp only [relStates, K95W.MomentParams.states, Finset.mem_filter, Finset.mem_product]
    rw [hwbox, hcset u.2, good_iff P Nr s t₀ r d₁ γ₀ hg hdisj hY1 hg₁ hg₂ hext u]
  unfold K95W.MomentParams.moment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [validLoop, K95W.MomentParams.allowed, hAYe]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * KcSec10.W.TR.RR P + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hzero]
    exact Iff.rfl
  intro γ _
  rw [hκ]
  apply congrArg (fun a : ℂ => (PP.κ : ℂ) *
    (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
  refine Finset.prod_congr rfl fun j _ => ?_
  exact factor_eq P Nr s t₀ r d₁ γ₀ hVV (γ j.castSucc) (γ j.succ)

set_option maxHeartbeats 4000000 in
/-- Proposition A.11 (model bound with cells inside). -/
theorem propA11 : A11Stmt := by
  intro θ₂ ι ϱ hθ₂ hθ₂' hι hθι hϱ F t A₀ d₁ γ₀ hF0 hFt hd₁ _hγ₀ hA₀ k hk hk1 hk2 η ψ hη hψ
    B₀ hB₀ hBf
  obtain ⟨N₁, h₁⟩ := Edge.edge_A11 (γ₀ := γ₀) hθ₂ hθ₂' hι hθι hϱ (by linarith) hd₁ hA₀ k hk hk1 hk2
    hB₀ hBf η ψ hη hψ
  have hLt : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp
    (hLt.eventually (Filter.eventually_ge_atTop (Real.exp 20)))
  refine ⟨1, one_pos, max N₁ Ne, ?_⟩
  intro P Nr xmax hPθ hPι hPϱ hPk hPA hPη hPψ hg₁ hg₂ hN hF hM hN₀ hY1 hAYne hD1 hDhi hX l υ₁ hcells
    hυ0 hυ1 hυL hA26 hext s hs t₀ ht₀ r hr
  subst hPθ hPι hPϱ hPk hPA hPη hPψ
  have hN₁ : N₁ ≤ P.H := le_trans (le_max_left _ _) hN
  have hL20 := hNe P.H (le_trans (le_max_right _ _) hN)
  obtain ⟨_, _, hAY, hVm, hg, hdisj⟩ := family_facts hF hB₀ hθ₂' hL20 P.Y
  have hN4 : 4 ≤ P.H := KcSec10.Cells.four_le_of_log hL20
  set L := Real.log (P.H : ℝ) with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL20
  have hL1 : 1 ≤ L := le_trans (by linarith [Real.add_one_le_exp (20 : ℝ)]) hL20
  have hv : ∀ j ∈ Finset.range P.k, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h := KcSec10.Cells.Vi_lower hF hB₀ hθ₂' hL20 ⟨j, hjk⟩
    have h2 := KcThm26.CM.GM.Vj_eq hg ⟨j, hjk⟩
    simp only at h2
    rw [h2]
    exact h
  have hVpos : 0 < VV P.lam P.H (Finset.range P.k) :=
    Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hedge := h₁ P.H hN₁ P.lam hF Nr xmax P.M P.N₀ P.Y P.D s t₀ r P.g₁ P.g₂ P.U P.T l υ₁ hM hN₀ hY1
    hAYne hD1 hDhi hs ht₀ hr hcells hυ0 hυ1 hυL hX hA26
  set υ := υ₁ * min 1 (l / ((P.M : ℝ) * (P.N₀ : ℝ))) with hυdef
  have hB0 : 0 ≤ L ^ (-t) * Real.sqrt υ := by positivity
  have hbound := moment_of_edgeW (modelOf P Nr s t₀ r d₁ γ₀) hN4 (Finset.card_range P.k) hVpos hB0
    (2 * KcSec10.W.TR.RR P) hedge
  rw [one_mul, moment_eq P Nr s t₀ r d₁ γ₀ hg hdisj hY1 hg₁ hg₂ hext hAY hVm]
  refine hbound.trans ?_
  apply pow_le_pow_left₀ hB0
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)

end
end KcShift95.Wide.Moment
