import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.RowExcision
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.ExtActual
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Ext
namespace KcShift95.Transfer
open scoped BigOperators
open Classical Finset
noncomputable section

set_option maxHeartbeats 5000000 in
theorem ext_rows_transfer (N : ℤ) (hN : N ≠ 0)
    (θ₂ ι ϱ δ A₀ C E B₀ K' Cμ CZ : ℝ) (k : ℕ) (η ψ : ℝ → ℝ)
    (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1/2) (hι : 0 < ι)
    (hsum : θ₂+ι < ϱ) (hϱ : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hB2 : 2 ≤ B₀) (hK' : 0 ≤ K')
    (hCμ : 0 ≤ Cμ) (hCZ : 0 ≤ CZ)
    (hη : KcShiftTII.IsBump η) (hψ : KcShiftTII.IsCutoff ψ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧
    ∀ P : PrmW, P.θ₂ = θ₂ → P.ι = ι → P.ϱ = ϱ → P.δ = δ → P.A₀ = A₀ → P.k = k →
      P.N = N → P.η = η → P.ψ = ψ → HypW P → H₀ ≤ P.H → SameMarks P →
      KcShiftTII.Family (P.H : ℝ) k P.lam B₀ θ₂ →
      KcSec10.W.ExtCond P.H k P.lam ι A₀ C E P.Y P.D K' Cμ CZ P.ext →
      2*((Lg P)^C*(Lg P)^C)^2 * rowMass P (eWeight P) ≤
        (63720*Cμ+1)*(P.D:ℝ)*P.Y*P.M*P.N₀*(Lg P)^(-E) := by
  obtain ⟨H₁,hH₁,he⟩ := KcShift95.Reduction.ext_rows_actual N hN (ι := ι) (δ := δ)
    (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E) (K' := K') (Cμ := Cμ) (CZ := CZ)
    (k := k) (η := η) (ψ := ψ) hθ₂ hι hsum hϱ hA₀ hk hC hE hK' hCμ hCZ
    hη.2.2 hψ.2.2.1 hψ.2.2.2.2 hδ0 hδ1
  have hev : ∀ᶠ H : ℕ in Filter.atTop, (N.natAbs : ℝ) < Real.log (H : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨H₂,hH₂⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max H₁ H₂,hH₁.trans (le_max_left _ _),?_⟩
  intro P hθP hιP hϱP hδP hAP hkP hNP hηP hψP hP hHP hm hF hExt
  subst θ₂ ι ϱ δ A₀ k N η ψ
  let x := (P.H : ℝ)
  let k := P.k
  let N := P.N
  let lam := P.lam
  let Y := P.Y
  obtain ⟨h20,hθL,hc⟩ := he P.H ((le_max_left _ _).trans hHP)
  have hNL : (N.natAbs : ℝ) < Real.log x := hH₂ P.H ((le_max_right _ _).trans hHP)
  have hxpos : 0 < x := by
    change (0:ℝ) < (P.H:ℝ)
    exact_mod_cast (by have := hP.hH; omega : 0 < P.H)
  set L := Real.log x
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ)
    linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨hMH,hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB2 hθ₂h hk h20 hθL
  have hBd : P.H ≤ Nat.floor (5*x)+N.natAbs :=
    analytic_cap P (by have := hP.hH; omega : 1 ≤ P.H)
  have hAYne : (KcShiftTII.AY x N k lam Y).Nonempty := by rw [← population_eq P hm]; exact hP.hAY
  have hB0 : 0 < B₀ := by linarith
  have hB₀2 := hB2
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B₀ * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNl1 : (N.natAbs : ℝ) < Real.exp (lam 1) := by linarith
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ KcShiftTII.markSet x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcThm26.BadB.Sh.inInt_iff_mark_s hj _ hxpos hN
    · have h1 : lam 1 ≤ lam (j + 1) := KcShiftTII.HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
      have := Real.exp_le_exp.2 h1
      linarith
    · have h1 := hMH.le_K (Finset.mem_range.2 hj)
      rw [KcThm26.BadB.LamExt_lt hj] at h1
      exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j) :=
    fun i j hij => KcShiftTII.HA.markSet_disjoint hF hB0 hL1 hij
  have hA' := fun a => (KcThm26.BadB.Sh.inA_iff_old_s hdisj hP' a).symm
  have hV := (KcThm26.BadB.Sh.Vmass_eq_s hP').symm
  have hPC := fun m c => (KcThm26.BadB.Sh.prodCard_iff_s (x := x) (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP' j hj p).1 hp
      · intro hp; exact ⟨(KcShiftTII.HA.mem_markSet.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
            a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAYne
    refine ⟨a₀, ?_⟩
    unfold KcShiftTII.AY at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ)*P.M*P.N₀ := by
    have heq : (N.natAbs :ℝ) = |(N:ℝ)| := by
      calc (N.natAbs :ℝ) = ((N.natAbs:ℤ):ℝ) := by simp
        _ = ((|N|:ℤ):ℝ) := congrArg (fun z:ℤ => (z:ℝ)) (Int.natCast_natAbs N)
        _ = |(N:ℝ)| := Int.cast_abs
    rw [heq]
    exact hP.hHYMN
  have key := hc (Nat.floor (5*x)+N.natAbs) hBd (KcThm26.BadB.LamExt k lam) (range k)
    (lam 1) _ hMH hK P.M P.N₀ Y P.D hP.hM hP.hN hP.hY1 hNYM hAY' hP.hD1 hP.hDhi P.ext
  dsimp only at key

  have hExt' : ∀ c : ℕ, 1 ≤ c → c ≤ 8*P.D*P.Y →
      KcShiftTII.isProdCard x N k lam (JJ P+1) c →
      (∀ ρ : ℝ, ∀ m : ℤ, P.ext c (ρ+m) ↔ P.ext c ρ) ∧
      MeasureTheory.volume.real (Set.Icc (0:ℝ) 1 ∩ {ρ | ¬ P.ext c ρ}) ≤
        Cμ*L^(-(E+4*C+3*P.A₀)) ∧
      ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ CZ*L^K'*(P.D:ℝ)*(P.Y:ℝ) ∧
        (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
        ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z+m ∧ z+m ≤ ρ')) →
          (P.ext c ρ ↔ P.ext c ρ') := by
    intro c h1 h2 h3
    exact hExt c h1 h2 ((prodcard_iff P hm _ _).mpr h3)
  have hkey := key (fun c h1 h2 h3 => hExt' c h1 h2 ((hPC _ _).mp h3)) (eWeight P)
    (fun g u => by unfold eWeight; split_ifs <;> norm_num)
    (fun g u _ hne he => by
      apply hne
      unfold eWeight
      exact if_neg (not_not.mpr he))
  try dsimp only at hkey
  try simp only [hA',hV,hPC] at hkey
  have hpart : 2*((Lg P)^C*(Lg P)^C)^2 * rowMass P (eWeight P) ≤
      (63720*Cμ+1)*(P.D:ℝ)*P.Y*P.M*P.N₀/L^E := by
    have hAYeq : KcShiftTII.AY x N k lam Y =
        (Icc Y (4*Y)).filter (KcShiftTII.InA x N k lam) := rfl
    simp only [rowMass,state_eq P hm,kappa_eq P hm,KT0_eq P hm,
      KcShiftTII.stateSet,KcShiftTII.boxD,KcShiftTII.inFiber,KcShiftTII.Jpar,
      KcShiftTII.kappaJ,KcShiftTII.KT,KcShiftTII.Hmin,KcShiftTII.minorArcs,
      KcShiftTII.majorArcs,KcShiftTII.isProdCard,star_one,mul_one]
    convert hkey using 35
    all_goals first
      | rfl
      | exact hV.symm
      | exact (hAYeq.trans (filter_congr (fun a _ => (hA' a).symm)))
      | exact filter_congr (fun c _ => and_congr Iff.rfl ((hPC _ c).symm))
  change _ ≤ _ * L ^ (-E)
  rwa [Real.rpow_neg hLpos.le, ← div_eq_mul_inv]
end
end KcShift95.Transfer
