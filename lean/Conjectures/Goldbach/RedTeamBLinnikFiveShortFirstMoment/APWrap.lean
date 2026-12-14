import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APSel
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APWrapCycle
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APWrapGrowth

/- Smooth progression estimates for shifted arguments on a finite cyclic
   segment. The sieve level and the offsets can vary with the period. -/
noncomputable section
open Filter Finset GBLin.ShiftSel GBLin.Fiber
open scoped ContDiff BigOperators
namespace Five.AP
open Five.AP.Cyclic

private theorem level_le {R M T : ℕ} (hR : 2 ≤ R) (hM : 0 < M) (hT : 0 < T)
    (hRX : (R:ℝ)^2 * M ≤ ((M*T:ℕ):ℝ)^(0.5714:ℝ)) : R ≤ M*T := by
  have hx : (1:ℝ) ≤ ((M*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hM hT
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have h : (R:ℝ) ≤ ((M*T:ℕ):ℝ) :=
    calc
      _ ≤ (R:ℝ)^2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hr
      _ ≤ (R:ℝ)^2*M := le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hM)
      _ ≤ _ := hRX.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  exact_mod_cast h

private theorem normalize {M T : ℕ} [NeZero T] (hM : 0 < M) {ε S : ℝ} (he : 0 < ε)
    (f g : ZMod T → ℝ)
    (hb : (∑ t : ZMod T, f t * g t) ≤ (1+ε)*((M*T:ℕ):ℝ)*S + ε*T) :
    (𝔼 t : ZMod T, (normW M * f t) * (normW M * g t)) ≤
      (1+ε)*(M:ℝ)*normW M^2*S+ε := by
  have hT := NeZero.pos T
  have hmul (x y : ℝ) : normW M*x*(normW M*y) = normW M^2*(x*y) := by ring
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ (by positivity : (0:ℝ) < T)]
  simp only [hmul, ← mul_sum]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
  obtain ⟨h0,h1⟩ := SiteHigh.normW_range hM
  have h := mul_le_of_le_one_left (show 0 ≤ ε*T by positivity) (pow_le_one₀ h0 h1 (n:=2))
  rw [Nat.cast_mul]
  linarith only [h]

private def classEstimate (u : ℝ → ℝ) (M : ℕ) (ε : ℝ) (s T : ℕ) : Prop :=
    ∀ [NeZero T] (R s' : ℕ) (v v' : ZMod T) (h : ℤ) (U : ℕ),
      0 < s → s < M → s.Coprime M → 0 < s' → s' < M → s'.Coprime M →
      (s' : ZMod (M*T)) + M*v'.val = (s : ZMod (M*T)) + M*v.val + h →
      h ≠ 0 → (h.natAbs : ℝ) ≤ ((M*T:ℕ):ℝ)^(0.281 : ℝ) →
      2 ≤ R → (R:ℝ)^2 * M ≤ ((M*T:ℕ):ℝ)^(0.5714 : ℝ) → 1 ≤ G u R 2 →
      1 ≤ U → (∀ d ∈ Icc 1 (R^2), d*M ∣ U) →
      (𝔼 t : ZMod T, (normW M * F u R ((s:ℤ)+M*(t+v).val)) *
          (normW M * F u R ((s':ℤ)+M*(t+v').val))) ≤
        (1+ε)*(M:ℝ)*normW M^2*((∑ j ∈ range U,
          if (j:ZMod M)=s then F u R j * F u R ((j:ℤ)+h) else 0)/U)+ε

theorem wrap {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {M : ℕ} (hM : Squarefree M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (R s s' : ℕ) (v v' : ZMod T) (h : ℤ) (U : ℕ),
      0 < s → s < M → s.Coprime M → 0 < s' → s' < M → s'.Coprime M →
      (s' : ZMod (M*T)) + M*v'.val = (s : ZMod (M*T)) + M*v.val + h →
      h ≠ 0 → (h.natAbs : ℝ) ≤ ((M*T:ℕ):ℝ)^(0.281 : ℝ) →
      2 ≤ R → (R:ℝ)^2 * M ≤ ((M*T:ℕ):ℝ)^(0.5714 : ℝ) → 1 ≤ G u R 2 →
      1 ≤ U → (∀ d ∈ Icc 1 (R^2), d*M ∣ U) →
      (𝔼 t : ZMod T, (normW M * F u R ((s:ℤ)+M*(t+v).val)) *
          (normW M * F u R ((s':ℤ)+M*(t+v').val))) ≤
        (1+ε)*(M:ℝ)*normW M^2*((∑ j ∈ range U,
          if (j:ZMod M)=s then F u R j * F u R ((j:ℤ)+h) else 0)/U)+ε := by
  have hMpos := Nat.pos_of_ne_zero hM.ne_zero
  have habs : ∀ x, |u x| ≤ 1 := fun x => (abs_of_nonneg (h01 x).1).trans_le (h01 x).2
  obtain ⟨w,hw⟩ := cut_exists he
  obtain ⟨B,_,hgrowth⟩ := growth u habs h0
  have hall : ∀ᶠ T : ℕ in atTop, ∀ s ∈ range M, classEstimate u M ε s T := by
    refine (Finset.eventually_all _).mpr ?_
    intro s _
    obtain ⟨C,_,hcy⟩ := shifted M s hMpos u hu hc h0 habs w hw.support
    filter_upwards [(Wrap.mul_atTop hMpos).eventually hcy, errors (C := C) hMpos he B,
      eventually_gt_atTop 0] with T hshift herror hT
    intro inst R s' v v' h U hs hsM hsc hs' hsM' hsc' ha hh hsize hR hRX hG hU hd
    have hx : 1 ≤ M*T := Nat.mul_pos hMpos hT
    have hunit := unit_of_alignment hsc' ha
    have hsh := hshift hh hsize hsc hunit hR hRX hU hd hG
    let S : ℝ := (∑ j ∈ range U,
      if (j:ZMod M) = s then F u R j * F u R ((j:ℤ)+h) else 0) / U
    have hS : 0 ≤ S := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      exact sum_nonneg fun _ _ => by
        split
        · exact mul_nonneg (F_nonneg _ _ _) (F_nonneg _ _ _)
        · exact le_rfl
    have hsmooth := smooth_le hw hx (F u R) h S _ hS hsh
    have hcyc := transfer_bound hw hs hsM hs' hsM' ha (F_nonneg u R)
      (hgrowth hx hR (level_le hR hMpos hT hRX) hG)
    refine normalize (M := M) (T := T) (S := S) hMpos he (fun t => F u R ((s:ℤ)+M*(t+v).val))
      (fun t => F u R ((s':ℤ)+M*(t+v').val)) ?_
    exact hcyc.trans ((add_le_add hsmooth le_rfl).trans
      (by rw [add_assoc]; exact add_le_add le_rfl (herror _ hsize)))
  filter_upwards [hall] with T ht
  intro inst R s s' v v' h U hs hsM
  exact ht s (mem_range.mpr hsM) R s' v v' h U hs hsM

end Five.AP
