import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Born
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Wide.Card
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Unl
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Model.A11Diag
namespace KcShift95.Wide.Diag
open ChowlaRUON ChowlaRMC Classical KcThm26.CM KcThm26.CM.K95W KcSec10 KcSec10.MW
noncomputable section
local instance (P : ModelParamsW) (q : P.primes) : Fact q.val.Prime := P.primeFact q
lemma cellPt_eq_u1_u2 (Nr : ℝ) (M₁ M₂ Y D : ℕ) (s t₀ r : ℝ) (u v : Vertex)
    (hM₂ : (M₂:ℝ) ≠ 0) :
    cellPt (((D*Y*M₁:ℕ):ℝ)*s) ((M₂:ℝ)*t₀) Nr r u v =
      (u1Pt M₁ Y D s r u.1 / (u.2:ℝ))*Born.u2Pt Nr M₁ M₂ Y D s t₀ r v.1 := by
  unfold cellPt u1Pt
  rw [Born.u2Pt_eq Nr M₁ M₂ Y D s t₀ r v.1 hM₂]
set_option maxHeartbeats 40000000 in
/-- Proposition A.11, unlinked (diagonal) part: with `ew = cellW U T x y H r` and
`pos = posOne`, the diagonal operator norm is at most `L^(-t - d₁) / 3`. -/
theorem diag_boundW_cell {θ₂ ι ϱ t A₀ d₁ B₀ : ℝ}
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hι : 0 < ι) (hθι : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (ht : 0 < t) (hd₁ : 0 ≤ d₁) (hA₀ : t + d₁ + 3 ≤ A₀) (k : ℕ)
    (hBf : BfunA11 k t A₀ d₁ ≤ B₀) (η ψ : ℝ → ℝ)
    (hη : KcThm26.IsBump η) (hψ : KcThm26.IsCutoff ψ) :
    ∃ N₀ : ℕ, ∀ (lam : ℕ → ℝ) (H M₁ M₂ Y D : ℕ) (Nr xmax : ℝ) (s t₀ r : ℝ)
      (test : ℤ × ℤ → ℕ → Prop) (U : Finset ℕ) (l : ℝ) (T : ℕ → ℝ × ℝ),
      N₀ ≤ H → 1 ≤ M₁ → 1 ≤ M₂ → D ≤ (4 * Y) ^ (2 * ⌊Real.log (H : ℝ) ^ ι⌋₊) →
      Born.IsCells xmax l T →
      let x := ((D * Y * M₁ : ℕ) : ℝ) * s
      let y := (M₂ : ℝ) * t₀
      let P := modelParamsW lam H k ι ϱ A₀ η ψ M₁ M₂ Y D s t₀ r test
        (cellW U T x y Nr r) (Born.posOne Nr M₁ M₂ Y D s t₀ r)
      EdgeHypW P θ₂ ι ϱ B₀ → ∀ m : ℕ,
        weightedBound P.weight (P.diagMatrix m) (Real.log (H : ℝ) ^ (-t - d₁) / 3) := by
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, _hψe, _hψb⟩ := hψ
  unfold BfunA11 c0of at hBf
  have hA0 : 0 < A₀ := by linarith
  obtain ⟨Cu, hCu, hun⟩ := KSC.unlinked_mainS (k := k) η hηb ψ hψs hψ0
  have hLt : Filter.Tendsto (fun H : ℕ => Real.log (H : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ z : ℝ in Filter.atTop,
      30 * Cu ≤ z ^ (1 - θ₂) ∧ 330 ≤ z ^ (1 - (θ₂ + ι)) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - (θ₂ + ι))).eventually_ge_atTop _)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hLt.eventually hev)
  refine ⟨Ne, ?_⟩
  intro lam H M₁ M₂ Y D Nr xmax s t₀ r test U l T hN hM₁ hM₂ hDhi hcells x y P h m
  obtain ⟨hLC, hLgap⟩ := hNe H hN
  set L := Real.log (H : ℝ) with hLdef
  have hL20 : Real.exp 20 ≤ L := h.hL
  have hLbig : (1296 : ℝ) ≤ L := le_trans KcThm26.MinRed.exp_twenty_ge hL20
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hY1 : 1 ≤ Y := h.sc.yOne
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hYlow : L ^ (B₀ - 2) ≤ (Y : ℝ) := h.hYlow
  have hlogY : Real.log (Y : ℝ) ≤ 4 * L ^ θ₂ := h.hlogY
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hYpow : ∀ e : ℝ, 0 < e → (Y : ℝ) ^ (-e) ≤ L ^ (-(B₀ - 2) * e) := by
    intro e he
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlow
      (by linarith : -e ≤ 0)
    rw [← Real.rpow_mul hLpos.le] at hpow
    calc (Y : ℝ) ^ (-e) ≤ L ^ ((B₀ - 2) * -e) := hpow
      _ = L ^ (-(B₀ - 2) * e) := by ring_nf
  set K₀ : ℝ := Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
    positivity
  have hL2K₀ : L ^ 2 * K₀ ≤ L ^ (-t - d₁) / 3 := by
    have h1 : L ^ (-A₀) ≤ L ^ (-t - d₁ - 3) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (Y : ℝ) ^ (-(1 : ℝ) / 10) ≤ L ^ (-t - d₁ - 3) := by
      have := hYpow (1 / 10) (by norm_num)
      rw [show -(1 : ℝ) / 10 = -(1 / 10) by ring]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
    have h3 : Real.log (Y : ℝ) + 1 ≤ 5 * L ^ θ₂ := by linarith
    have hlog0 : 0 ≤ Real.log (Y : ℝ) + 1 := by
      have := Real.log_nonneg (by exact_mod_cast hY1 : (1 : ℝ) ≤ Y); linarith
    have hL2pow : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
    have e1 : L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂) * L ^ (1 - θ₂) = L ^ (-t - d₁) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    have hab : 0 ≤ L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by positivity
    have hKle : K₀ ≤ 10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by
      unfold K₀
      have hy0 : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
      have hA0' : 0 ≤ L ^ (-A₀) := Real.rpow_nonneg hLpos.le _
      calc Cu * (L ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)
          ≤ Cu * (L ^ (-t - d₁ - 3) + L ^ (-t - d₁ - 3)) * (5 * L ^ θ₂) := by gcongr
        _ = 10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂) := by ring
    calc L ^ 2 * K₀
        ≤ L ^ (2 : ℝ) * (10 * Cu * (L ^ (-t - d₁ - 3) * L ^ θ₂)) := by
          rw [hL2pow]; exact mul_le_mul_of_nonneg_left hKle (by positivity)
      _ = 10 * Cu * (L ^ (2 : ℝ) * (L ^ (-t - d₁ - 3) * L ^ θ₂)) := by ring
      _ ≤ L ^ (-t - d₁) / 3 := by
          rw [← e1]
          nlinarith [mul_le_mul_of_nonneg_right hLC hab]
  have hP1 : 1 ≤ L ^ A₀ := Real.one_le_rpow hL1 hA0.le
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have h1 : L ^ (A₀ + 1) ≤ L ^ (B₀ - 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : L ^ (A₀ + 1) = L ^ A₀ * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
    have h3 : 0 ≤ L ^ A₀ := by positivity
    nlinarith
  have hD1 : 1 ≤ D := h.sc.dOne
  have hs : s ∈ Set.Icc (1 : ℝ) 16 := h.sc.sRange
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := h.sc.rRange
  have hN4 : 4 ≤ H := h.hH
  have hcard : (P.Jp).card = k := h.sc.card
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj lam H j := h.hv
  have hM₂ne : (M₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : M₂ ≠ 0)
  have hM₂pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
  refine P.global_unlinked_bound m hN4 hD1 hcard h.hV (by positivity) ?_
  intro d _ hDd hd2 v hvg
  have hdpos : 0 < d := lt_of_lt_of_le (by omega) hDd
  set S := KSC.wgS P.wbox Y d r v ×ˢ KcThm26.CM.Ad lam H P.Jp Y d
  have hOB0' : OpBound (KSC.wgS P.wbox Y d r v ×ˢ
        KcThm26.CM.Ad lam H P.Jp Y d) (KcThm26.CM.unlinkKernel lam A₀ H P.Jp Y d η ψ)
      (Cu * (LL H ^ (-A₀) + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1)) := by
    have hh := hun lam H hN4 P.Jp hcard hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L^A₀) hY1 hP1 hPY hD1 hDd hd2 v hvg
      (fun _ => 1) (by intro a; simp)
    simpa only [OpBound, KSC.ukH, KcThm26.CM.unlinkKernel, one_mul, mul_one, star_one,
      one_div, LL, ← hLdef, Real.rpow_neg hLpos.le] using hh
  have hOB0 : OpBound S (KcThm26.CM.unlinkKernel lam A₀ H P.Jp Y d η ψ) K₀ := hOB0'
  have hcomp : OpBound S (fun u v' =>
      (@ite ℂ (u.2 ∈ U ∧ v'.2 ∈ U)
        (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 0) *
      KcThm26.CM.unlinkKernel lam A₀ H P.Jp Y d η ψ u v') K₀ :=
    opBound_compress S (KcThm26.CM.unlinkKernel lam A₀ H P.Jp Y d η ψ) hK₀0 hOB0 (fun p => p.2 ∈ U)
  have hOpBd0 := opBd_of_opBound S _ hcomp
  let f : {p // p ∈ S} → ℝ := fun i => u1Pt M₁ Y D s r i.val.1 / ((i.val.2 * d : ℕ) : ℝ)
  let g : {p // p ∈ S} → ℝ := fun j => Born.u2Pt Nr M₁ M₂ Y D s t₀ r j.val.1
  have hu2pos : ∀ i : {p // p ∈ S}, 0 < Born.u2Pt Nr M₁ M₂ Y D s t₀ r i.val.1 := by
    intro i
    have hw : i.val.1 ∈ KSC.wgS P.wbox Y d r v :=
      (Finset.mem_product.mp i.property).1
    have hpos : Born.posOne Nr M₁ M₂ Y D s t₀ r i.val.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2.2.2
    unfold Born.posOne at hpos
    unfold Born.u2Pt
    exact mul_pos hM₂pos (by linarith [hpos.1])
  have hmask := KcSec10.Cells.cell_mask_opBd hK₀0 hOpBd0
    f g hu2pos (fun j => (T j.val.2).1) (fun j => (T j.val.2).2)
    (fun j => (hcells.2.2 j.val.2).2.1)
    g f hu2pos (fun i => (T i.val.2).1) (fun i => (T i.val.2).2)
    (fun i => (hcells.2.2 i.val.2).2.1)
  have hcongr : KcSec10.Cells.OpBd (fun i j : {p // p ∈ S} => P.wUnlinkKernel d i.val j.val)
      ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ)) ^ 2 * K₀) := by
    refine hmask.congr fun i j => ?_
    unfold K95W.MomentParams.wUnlinkKernel KcThm26.CM.unlinkKernel
    by_cases hcop : Nat.Coprime i.val.2 j.val.2
    · have hgcd : Nat.gcd (i.val.2 * d) (j.val.2 * d) = d := by
        rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
      have hi : (i.val.2 * d) / Nat.gcd (i.val.2 * d) (j.val.2 * d) = i.val.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      have hj : (j.val.2 * d) / Nat.gcd (i.val.2 * d) (j.val.2 * d) = j.val.2 := by
        rw [hgcd, Nat.mul_div_cancel _ hdpos]
      have hp1 : f i * g j = cellPt x y Nr r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d) := by
        simp only [f, g, x, y]
        exact (cellPt_eq_u1_u2 Nr M₁ M₂ Y D s t₀ r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d)
          hM₂ne).symm
      have hp2 : g i * f j = cellPt x y Nr r (j.val.1, j.val.2 * d) (i.val.1, i.val.2 * d) := by
        simp only [f, g, x, y]
        rw [mul_comm]
        exact (cellPt_eq_u1_u2 Nr M₁ M₂ Y D s t₀ r (j.val.1, j.val.2 * d) (i.val.1, i.val.2 * d)
          hM₂ne).symm
      change (if ((T j.val.2).1 ≤ f i * g j ∧ f i * g j ≤ (T j.val.2).2) ∧
          ((T i.val.2).1 ≤ g i * f j ∧ g i * f j ≤ (T i.val.2).2) then
          (@ite ℂ (i.val.2 ∈ U ∧ j.val.2 ∈ U)
            (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _)) 1 0) *
            _ else 0) =
        ((cellInd U T x y Nr r (i.val.1, i.val.2 * d) (j.val.1, j.val.2 * d) : ℝ) : ℂ) * _
      unfold cellInd multInd inCell
      simp only [hi, hj, ← hp1, ← hp2]
      by_cases hU : i.val.2 ∈ U ∧ j.val.2 ∈ U <;>
        by_cases hc1 : (T j.val.2).1 ≤ f i * g j ∧ f i * g j ≤ (T j.val.2).2 <;>
        by_cases hc2 : (T i.val.2).1 ≤ g i * f j ∧ g i * f j ≤ (T i.val.2).2 <;>
        simp [hU, hc1, hc2] <;> rfl
    · simp [hcop]
  have hcardS : Fintype.card {p // p ∈ S} = S.card := Fintype.card_coe S
  have hst : ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
    rw [hcardS]
    have hRle : P.R ≤ Y := by
      have hh := h.hR.trans ((Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : ϱ ≤ B₀-2)).trans hYlow)
      exact_mod_cast hh
    exact KcShift95.Wide.staircase_factor_le_sq hθ₂ hι hL1 hL20 hLgap hY1 hD1 hlogY hDhi
      (block_card_wide P d v hY1 hD1 rfl hRle)

  have hbd : ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 * K₀ ≤
      L ^ (-t - d₁) / 3 := by
    calc ((2 * (Nat.log 2 (Fintype.card {p // p ∈ S}) + 2 : ℕ) : ℝ)) ^ 2 * K₀
        ≤ L ^ 2 * K₀ := mul_le_mul_of_nonneg_right hst hK₀0
      _ ≤ L ^ (-t - d₁) / 3 := hL2K₀
  exact opBound_of_opBd S (P.wUnlinkKernel d) (hcongr.mono hbd)

end
end KcShift95.Wide.Diag
