import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.BadR
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Regular-shift bad-state removal block for Corollary 12.7

Directly instantiates `KcShiftReg.BadR.cellProp_reg` and `KcShiftReg.BadR.bad_core_reg`
at arbitrary `δ ∈ (0, 1/2]` and `|N| ≤ x^(3/5)`.
-/

namespace KcShiftCor127

open Classical KcShiftTII KcShiftSharp KcShiftReg

private lemma ite_prop_congr {α : Type*} {p q : Prop} {dp : Decidable p} {dq : Decidable q}
    {a b c d : α} (h : p ↔ q) (h1 : a = c) (h2 : b = d) :
    (@ite α p dp a b) = (@ite α q dq c d) := by
  by_cases hp : p
  · simp only [hp, h.mp hp, ↓reduceIte, h1]
  · simp only [hp, mt h.mpr hp, ↓reduceIte, h2]

private lemma filter_prop_congr {α : Type*} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s) = (@Finset.filter α q dq s) := by
  ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x)

private lemma pair_congr {ι : Type*} (G : Finset ℕ) {κ1 κ2 : ℂ} (hκ : κ1 = κ2)
    {S1 S2 : ℕ → Finset ι} {f1 f2 : ι → ℂ} {K1 K2 : ℕ → ι → ι → ℂ}
    (hS : ∀ g ∈ G, S1 g = S2 g) (hf : ∀ u, f1 u = f2 u)
    (hK : ∀ g u u', K1 g u u' = K2 g u u') :
    (∑ g ∈ G, κ1 * ∑ u ∈ S1 g, ∑ u' ∈ S1 g, star (f1 u) * K1 g u u' * f1 u') =
    (∑ g ∈ G, κ2 * ∑ u ∈ S2 g, ∑ u' ∈ S2 g, star (f2 u) * K2 g u u' * f2 u') := by
  rw [hκ]
  refine Finset.sum_congr rfl fun g hg => congrArg (κ2 * ·) ?_
  rw [hS g hg]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  rw [hf u, hf u', hK g u u']

theorem minBad127 : MinBad127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar η ψ hη hψ
  have hPF := paramHyp127_facts hPar
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζ56, hι, hsum, hϱ_lt, hδ0, hδ1, hC, hE,
    _hε10, _hε1δ, _hζβ, _hF0, hk, _hιk⟩ := hPar
  have hA₀ : 0 < A0127 C E ζ ζβ ι ϱ k := by linarith [hPF.2.2.2.2.2.1]
  have hB₀2 : 2 ≤ B0127 C E ζ ζβ ι ϱ ε₁ k := by linarith [hPF.2.2.2.2.2.2.2.2.1]
  have hB₀' : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0127 C E ζ ζβ ι ϱ k + 3) ≤
      B0127 C E ζ ζβ ι ϱ ε₁ k := hPF.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c₀, C_F, hc₀, hC_F, X₇, _hX₇1, hcell⟩ :=
    KcShiftReg.BadR.cellProp_reg C1.fiberEquiShift hδ0
  obtain ⟨X₀, _hX₀, hcore⟩ := KcShiftReg.BadR.bad_core_reg (ι := ι) (ζ := ζ) (δ := δ)
    (η := η) (ψ := ψ) (E := E + 1) hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC
    (by linarith) hη.2.2 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀' hδ0 hδ1
  refine ⟨1, one_pos, max X₀ 3, le_max_right _ _, ?_⟩
  intro x hx N hN hN35 lam hF M₁ M₂ a b c₂ d₂ Y D hMR hMa hb hMc hd α βc hα hβc h hh
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨h20, hθL, hc⟩ := hcore x hxX₀
  obtain ⟨hM₁, hM₂, hX34, _hX1, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have hNX : (N.natAbs : ℝ) ≤ x := by
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) := hN35
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  by_cases hab : a ≤ b ∧ c₂ ≤ d₂
  swap
  · have hf0 : ∀ u, fDR x N ζ a b c₂ d₂ (fun m => star (α m)) βc u = 0 := by
      intro u
      unfold fDR
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exfalso
      apply hab
      obtain ⟨h1', -⟩ := Finset.mem_filter.1 h1
      obtain ⟨h11, h12⟩ := Finset.mem_Ioc.1 h1'
      obtain ⟨h21, h22⟩ := Finset.mem_Ioc.1 h2
      exact ⟨by omega, by omega⟩
    have hT0 : pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D = 0 := by
      simp only [pairTDR, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    have hA0 : pairADSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D = 0 := by
      simp only [pairADSR, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    rw [hT0, hA0, sub_zero, norm_zero]
    have : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by positivity
    linarith
  obtain ⟨hab', hcd⟩ := hab
  obtain ⟨hMH, hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  have hBd : x ≤ ((Nat.floor (5 * x) + N.natAbs : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    push_cast
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hB0 : 0 < B0127 C E ζ ζβ ι ϱ ε₁ k := by linarith
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ markSetR x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcShiftReg.BadR.inInt_iff_markR hj _ hxpos
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [KcThm26.BadB.LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j) :=
    fun i j hij => markSetR_disjoint hF hB0 hL1 hij
  have hA' := fun a => (KcShiftReg.BadR.inAR_iff_old_r hdisj hP' a).symm
  have hV := (KcShiftReg.BadR.VmassR_eq_r hP').symm
  have hPC := fun m c => (KcShiftReg.BadR.prodCardR_iff (x := x) (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP' j hj p).1 hp
      · intro hp; exact ⟨(KcShiftReg.BadR.mem_markSetR_iff.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hx34 : (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      hN35.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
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
    unfold AYR at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have hα_star : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have key := hc N hN hNX (Nat.floor (5 * x) + N.natAbs) hBd (KcThm26.BadB.LamExt k lam)
    (Finset.range k) (lam 1) _ hMH hF.1 hK M₁ M₂ a b c₂ d₂ Y D hM₁ hM₂ hMa hab' hb hMc hcd hd
    hY1 hNYM hAY' hD1 hDhi (fun m => star (α m)) βc hα_star hβc h hh
  dsimp only at key
  simp only [hA', hV, hPC] at key
  have hAYeq : AYR x N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun y => InAR x N k lam y) := by
    unfold AYR; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hgood := fun c r => KcShiftReg.BadR.goodStateR_iff_core hP' Y D c r hAYeq
  dsimp only at hgood
  have hfin : ‖pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D -
      pairADSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
      1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / Real.log x ^ (E + 1) := by
    refine le_trans (le_of_eq (congrArg norm (congrArg₂ Sub.sub ?_ ?_))) key
    · unfold pairTDR
      refine pair_congr (Finset.range N.natAbs) (by unfold kappaJR Jpar; rfl)
        (fun g _ => ?_) (fun u => ?_) (fun _ u u' => ?_)
      · unfold stateSetR boxD inFiber Jpar
        refine Finset.biUnion_congr (filter_prop_congr _ fun _ _ => Iff.rfl) fun v _ => ?_
        exact congrArg _ (filter_prop_congr _ fun _ _ => Iff.rfl)
      · unfold fDR
        refine ite_prop_congr (and_congr_left fun _ => ?_) rfl rfl
        simp only [Finset.mem_filter, ← hLdef]
      · unfold KTR Hmin minorArcs majorArcs Jpar
        refine ite_prop_congr ?_ (congrArg _ (ite_prop_congr Iff.rfl rfl rfl)) rfl
        rw [hAYeq]
    · unfold pairADSR
      refine pair_congr (Finset.range N.natAbs) (by unfold kappaJR Jpar; rfl)
        (fun g _ => ?_) (fun u => ?_) (fun g u u' => ?_)
      · unfold stateSetR boxD inFiber Jpar
        refine Finset.biUnion_congr (filter_prop_congr _ fun _ _ => Iff.rfl) fun v _ => ?_
        exact congrArg _ (filter_prop_congr _ fun _ _ => Iff.rfl)
      · unfold fDR
        refine ite_prop_congr (and_congr_left fun _ => ?_) rfl rfl
        simp only [Finset.mem_filter, ← hLdef]
      · unfold KASR
        refine ite_prop_congr (and_congr (hgood u.2 (rFib N g u.1)) (hgood u'.2 (rFib N g u'.1)))
          ?_ rfl
        unfold KTR Hmin minorArcs majorArcs Jpar
        refine ite_prop_congr ?_ (congrArg _ (ite_prop_congr Iff.rfl rfl rfl)) rfl
        rw [hAYeq]
  calc ‖pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D -
        pairADSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖
      ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := hfin
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

end KcShiftCor127
