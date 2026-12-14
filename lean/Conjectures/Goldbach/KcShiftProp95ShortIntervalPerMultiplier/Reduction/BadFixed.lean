import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.BadRows
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans
noncomputable section
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII
set_option maxHeartbeats 4000000 in
noncomputable def badRowWeight (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (ζ : ℝ)
    (a b c d D Y g : ℕ) (u : (ℕ × ℕ) × ℕ) : ℝ :=
  if ((u.1.1/u.2) ∈ (Ioc a b).filter (fun m => m=1 ∨ Real.exp (Real.log x^ζ) < (m.minFac : ℝ)) ∧
    u.1.2 ∈ Ioc c d) ∧ ¬ goodState x N k lam D Y u.2 (rFib N g u.1) then 1 else 0
set_option maxHeartbeats 4000000 in
noncomputable def badRowSum (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ)
    (A₀ ζ ι C : ℝ) (M₁ M₂ a b c d Y D : ℕ) : ℝ :=
  2*(Real.log x^C*Real.log x^C)^2*(kappaJ x N k lam (Jpar x ι)*
    ∑ g ∈ range N.natAbs, ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      badRowWeight x N k lam ζ a b c d D Y g u *
        ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
          ‖KT x N k lam η ψ A₀ (fun _ => 1) (Jpar x ι) D Y u u'‖)
set_option maxHeartbeats 4000000 in
theorem bad_rows_fixed (θ₂ ζ ι ϱ δ C E A₀ B₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1/2) (hθζ : θ₂ < ζ) (hζh : 1/2 ≤ ζ)
    (hι : 0 < ι) (hsum : θ₂+ι < ϱ) (hϱ : ϱ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1/2)
    (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀) (hk : 1 ≤ k) (hB₀2 : 2 ≤ B₀)
    (hB₀ : 12*(2*(k : ℝ)*ι+E+4*C+3*A₀+3) ≤ B₀)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (N : ℤ) (hN : N ≠ 0) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
    ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
      M₁ ≤ a → a ≤ b → b ≤ 2*M₁ → M₂ ≤ c₂ → c₂ ≤ d₂ → d₂ ≤ 2*M₂ →
      badRowSum x N k lam η ψ A₀ ζ ι C M₁ M₂ a b c₂ d₂ Y D ≤
        (D : ℝ)*(Y : ℝ)*(M₁ : ℝ)*(M₂ : ℝ)*Real.log x^(-E) := by
  obtain ⟨c₀, C_F, hc₀, hC_F, X₇, hcell⟩ :=
    KcThm26.BadB.Sh.cellProp_of_fiber C1.fiberEquiShift hδ0 N hN
  obtain ⟨X₀, _hX₀, hcore⟩ := KcShift95.Reduction.bad_rows (ι := ι) (ζ := ζ) (δ := δ) (η := η)
    (ψ := ψ) (E := E) N hN hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC (by linarith) hη.2.2 hψ.2.2.1
    hψ.2.2.2.1 hψ.2.2.2.2 hB₀ hδ0 hδ1
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) N hθ₂ (by linarith) hθζ hk
  refine ⟨max X₀ x₁, le_trans hx₁3 (le_max_right _ _), ?_⟩
  intro x hx lam hF M₁ M₂ a b c₂ d₂ Y D hMR hMa hab' hb hMc hcd hd
  obtain ⟨hxpos, _h20', hNL, hθζL, _hkL⟩ := hx₁ x (le_trans (le_max_right _ _) hx)
  obtain ⟨h20, hθL, hNX, hc⟩ := hcore x (le_trans (le_max_left _ _) hx)
  obtain ⟨hM₁, hM₂, hX34, _hX1, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  -- the abstract marks
  obtain ⟨hMH, hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  have hBd : x ≤ ((Nat.floor (5 * x) + N.natAbs : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    push_cast
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have hx3 : 3 ≤ x := le_trans hx₁3 (le_trans (le_max_right _ _) hx)
    linarith
  have hB0 : 0 < B₀ := by linarith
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
        p ∈ markSet x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcThm26.BadB.Sh.inInt_iff_mark_s hj _ hxpos hN
    · have h1 : lam 1 ≤ lam (j + 1) := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
      have := Real.exp_le_exp.2 h1
      linarith
    · have h1 := hMH.le_K (Finset.mem_range.2 hj)
      rw [KcThm26.BadB.LamExt_lt hj] at h1
      exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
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
      · intro hp; exact ⟨(HA.mem_markSet.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (KcThm26.BadB.Sh.good_iff_s hP' A Y D c r).symm
  dsimp only at hG
  have hz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h2 : L ≤ (L ^ ζ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (ζ * ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
    have h0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLpos.le ζ
    have h3 := Real.quadratic_le_exp_of_nonneg h0
    linarith
  have hIM : (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs) =
      (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) := by
    apply Finset.filter_congr
    intro m _
    constructor
    · exact fun h => h.1
    · intro hm
      refine ⟨hm, ?_⟩
      rcases hm with rfl | hm
      · exact Nat.coprime_one_left _
      · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        by_contra hg
        have hpf := Nat.minFac_dvd (Nat.gcd N.natAbs m)
        have hp := Nat.minFac_prime hg
        have h1 : (Nat.gcd N.natAbs m).minFac ∣ m := hpf.trans (Nat.gcd_dvd_right _ _)
        have h2 : (Nat.gcd N.natAbs m).minFac ∣ N.natAbs := hpf.trans (Nat.gcd_dvd_left _ _)
        have h3 : m.minFac ≤ (Nat.gcd N.natAbs m).minFac := Nat.minFac_le_of_dvd hp.two_le h1
        have h4 : (Nat.gcd N.natAbs m).minFac ≤ N.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) h2
        have h5 : (m.minFac : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h3.trans h4
        linarith
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hx34 : (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : (N.natAbs : ℝ) + 1 ≤ Real.exp ((N.natAbs : ℝ)) := Real.add_one_le_exp _
      have h2 : Real.exp ((N.natAbs : ℝ)) ≤ x ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
        try rw [← hLdef]
        linarith
      linarith
    have h0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h5 : (M₁ : ℝ) * (M₂ : ℝ) ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hY1r h0
      linarith
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := hx34
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
      _ ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := h5
      _ = (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by ring
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
            a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAYne
    refine ⟨a₀, ?_⟩
    unfold AY at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have key := hc (Nat.floor (5*x)+N.natAbs) hBd (KcThm26.BadB.LamExt k lam)
    (Finset.range k) (lam 1) _ hMH hF.1 hK M₁ M₂ a b c₂ d₂ Y D hM₁ hM₂ hMa hab' hb hMc hcd hd
    hY1 hNYM hAY' hD1 hDhi
  dsimp only at key
  simp only [hA',hV,hPC] at key
  rw [hIM] at key
  have hAYeq : AY x N k lam Y = (Finset.Icc Y (4*Y)).filter (fun y => InA x N k lam y) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hfin : badRowSum x N k lam η ψ A₀ ζ ι C M₁ M₂ a b c₂ d₂ Y D ≤
      1*(D : ℝ)*(Y : ℝ)*(M₁ : ℝ)*(M₂ : ℝ)/L^E := by
    simp only [badRowSum,badRowWeight,KT,stateSet,kappaJ,Hmin,minorArcs,majorArcs,
      boxD,inFiber,rFib,goodState,isProdCard,isProdOn,distInt,Jpar,star_one,mul_one]
    convert key using 30
    all_goals first
      | rfl
      | exact Iff.rfl
      | exact hAYeq
      | (rw [hAYeq]; exact Iff.symm (hG _ Y D _ _))
      | congr 1 <;> apply propext <;>
          apply and_congr Iff.rfl <;> apply not_congr <;> apply and_congr Iff.rfl <;>
          (convert (hG ((Finset.Icc Y (4*Y)).filter (fun y => InA x N k lam y)) Y D _ _).symm using 40 <;>
            first | rfl | exact Subsingleton.elim _ _)
  convert hfin using 1
  rw [Real.rpow_neg hLpos.le,div_eq_mul_inv,one_mul]
end KcShift95.Reduction
