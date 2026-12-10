import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaEulerProductBounds
import Conjectures.Goldbach.KcOmegaEulerProductHolomorphic

/-!
# Block `BlkEuler` (Lemma 11.1 at fixed nonzero shift `b`)

Bounds come from `KcOmegaEulerProductBounds` applied with `R' = (R + pR R) / 2`;
holomorphy comes from `KcOmegaEulerProductHolomorphic`, and the Lipschitz bound
follows from Cauchy's derivative estimate on a slightly larger disc.
-/

namespace KcSatheShift

noncomputable section

open Finset Filter Metric
open scoped BigOperators Classical

/-! ## Complex versions of the finite products -/

/-- Complex Euler factor (general case) for nonzero shift `b`. -/
def CPhi (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - z))
  else if p = 2 then (if Even b then 1 else 1 / (2 - z)) else 1

/-- Complex Euler factor (squarefree case) for nonzero shift `b`. -/
def CPhib (b : ℤ) (z : ℂ) (p : ℕ) : ℂ :=
  if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ b) then 1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * (p : ℂ))
  else if p = 2 then (if Even b then 1 else 1 / 2) else 1

def CG (flat : Bool) (b : ℤ) (z : ℂ) (y : ℕ) : ℂ :=
  if flat then ∏ p ∈ (Finset.range y).filter Nat.Prime,
      Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * CPhib b z p
  else ∏ p ∈ (Finset.range y).filter Nat.Prime,
      Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) * CPhi b z p

lemma cast_Phi (b : ℤ) (ξ : ℝ) (p : ℕ) : ((Phi b ξ p : ℝ) : ℂ) = CPhi b (ξ : ℂ) p := by
  unfold Phi CPhi
  split_ifs <;> push_cast <;> rfl

lemma cast_Phib (b : ℤ) (ξ : ℝ) (p : ℕ) : ((Phib b ξ p : ℝ) : ℂ) = CPhib b (ξ : ℂ) p := by
  unfold Phib CPhib
  split_ifs <;> push_cast <;> rfl

lemma cast_GpSel (flat : Bool) (b : ℤ) (ξ : ℝ) (y : ℕ) :
    ((GpSel flat b ξ y : ℝ) : ℂ) = CG flat b (ξ : ℂ) y := by
  cases flat
  · simp only [GpSel, CG, Gpart, Bool.false_eq_true, ite_false, Complex.ofReal_prod,
      Complex.ofReal_mul, Complex.ofReal_exp, cast_Phi]
  · simp only [GpSel, CG, Gbpart, ite_true, Complex.ofReal_prod,
      Complex.ofReal_mul, Complex.ofReal_exp, cast_Phib]

/-! ## Cauchy derivative estimate -/

lemma lip_of_bound (F : ℂ → ℂ) (ρ δ r K : ℝ) (hδ : 0 < δ) (hr : ρ + δ < r)
    (hF : DifferentiableOn ℂ F (ball 0 r)) (hb : ∀ z : ℂ, ‖z‖ ≤ ρ + δ → ‖F z‖ ≤ K)
    (x y : ℂ) (hx : x ∈ closedBall (0 : ℂ) ρ) (hy : y ∈ closedBall (0 : ℂ) ρ) :
    ‖F y - F x‖ ≤ K / δ * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℂ) ρ) ?_ ?_
    (convex_closedBall 0 ρ) hx hy
  · intro z hz
    apply hF.differentiableAt
    apply isOpen_ball.mem_nhds
    rw [mem_ball_zero_iff]
    rw [mem_closedBall_zero_iff] at hz
    linarith
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hδ.ne']
      apply hF.mono
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' w z
      rw [dist_eq_norm] at hw
      have h2 : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
      linarith [norm_sub_norm_le w z]
    · intro w hw
      apply hb
      rw [mem_sphere, dist_eq_norm] at hw
      linarith [norm_le_norm_add_norm_sub' w z, norm_sub_rev w z]

/-! ## Packaging: from complex function to real bounds -/

lemma pkg (flat : Bool) (b : ℤ) (ρ δ r K0 K1 : ℝ) (hδ : 0 < δ) (hr : ρ + δ < r)
    (hK0 : 1 ≤ K0) (hK1a : K0 ≤ K1) (hK1b : K0 / δ ≤ K1) (G : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ
      (fun z => Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z)) (ball 0 r))
    (htend : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      Tendsto (fun y => CG flat b (ξ : ℂ) y) atTop (nhds (G ξ)))
    (hbd : ∀ z : ℂ, ‖z‖ ≤ ρ + δ →
      ‖Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z)‖ ≤ K0)
    (hlow : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      1 / K0 ≤ (Complex.exp ((ξ : ℂ) * (sb b : ℂ)) * G ξ / Complex.Gamma (1 + (ξ : ℂ))).re) :
    (∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
        Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        1 / K1 ≤ Afun flat b ξ ∧ Afun flat b ξ ≤ K1) ∧
      (∀ ξ ξ' : ℝ, 0 ≤ ξ → ξ ≤ ρ → 0 ≤ ξ' → ξ' ≤ ρ →
        |Afun flat b ξ - Afun flat b ξ'| ≤ K1 * |ξ - ξ'|) := by
  set F : ℂ → ℂ := fun z => Complex.exp (z * (sb b : ℂ)) * G z / Complex.Gamma (1 + z) with hFdef
  have key : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ρ →
      Tendsto (fun y : ℕ => GpSel flat b ξ y) atTop (nhds (Glim flat b ξ)) ∧
        F ξ = ((Afun flat b ξ : ℝ) : ℂ) := by
    intro ξ h0 h1
    have ht := htend ξ h0 h1
    have hc : ∀ y, CG flat b (ξ : ℂ) y = ((GpSel flat b ξ y : ℝ) : ℂ) :=
      fun y => (cast_GpSel flat b ξ y).symm
    simp_rw [hc] at ht
    have hre : Tendsto (fun y => GpSel flat b ξ y) atTop (nhds (G ξ).re) := by
      have := (Complex.continuous_re.tendsto _).comp ht
      simpa [Function.comp_def] using this
    have hlim : Glim flat b ξ = (G ξ).re := hre.limUnder_eq
    have hG : G ξ = (((G ξ).re : ℝ) : ℂ) :=
      tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp hre)
    refine ⟨hlim ▸ hre, ?_⟩
    rw [Afun, hlim, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, ← hG,
      ← Complex.Gamma_ofReal]
    simp only [hFdef]
    push_cast
    ring_nf
  have hK0pos : 0 < K0 := by linarith
  have hnormξ : ∀ ξ : ℝ, 0 ≤ ξ → ‖(ξ : ℂ)‖ = ξ := by
    intro ξ h0; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  refine ⟨?_, ?_⟩
  · intro ξ h0 h1
    obtain ⟨ht, hF⟩ := key ξ h0 h1
    refine ⟨ht, ?_, ?_⟩
    · have hl := hlow ξ h0 h1
      have hre : (F ξ).re = Afun flat b ξ := by rw [hF, Complex.ofReal_re]
      calc 1 / K1 ≤ 1 / K0 := one_div_le_one_div_of_le hK0pos hK1a
        _ ≤ Afun flat b ξ := by rw [← hre]; exact hl
    · have hb := hbd ξ (by rw [hnormξ ξ h0]; linarith)
      have hn : ‖F ξ‖ = |Afun flat b ξ| := by rw [hF, Complex.norm_real, Real.norm_eq_abs]
      calc Afun flat b ξ ≤ |Afun flat b ξ| := le_abs_self _
        _ = ‖F ξ‖ := hn.symm
        _ ≤ K0 := hb
        _ ≤ K1 := hK1a
  · intro ξ ξ' h0 h1 h0' h1'
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ ρ → (t : ℂ) ∈ closedBall (0 : ℂ) ρ := by
      intro t ht0 ht1; rw [mem_closedBall_zero_iff, hnormξ t ht0]; exact ht1
    have hL := lip_of_bound F ρ δ r K0 hδ hr hdiff hbd (ξ' : ℂ) (ξ : ℂ)
      (hmem ξ' h0' h1') (hmem ξ h0 h1)
    rw [(key ξ h0 h1).2, (key ξ' h0' h1').2, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hL
    calc |Afun flat b ξ - Afun flat b ξ'| ≤ K0 / δ * |ξ - ξ'| := hL
      _ ≤ K1 * |ξ - ξ'| := mul_le_mul_of_nonneg_right hK1b (abs_nonneg _)

/-! ## Helper lemmas for `Pb b` -/

lemma Pb_mem {b : ℤ} (hb : b ≠ 0) : Nat.Prime (Pb b) ∧ ¬ ((Pb b : ℤ) ∣ b) := by
  have hne : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}.Nonempty := by
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (Int.natAbs b + 1)
    refine ⟨q, hq, ?_⟩
    intro hd
    have h1 : q ∣ Int.natAbs b := Int.natCast_dvd.mp hd
    have h2 : q ≤ Int.natAbs b := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) h1
    omega
  exact Nat.sInf_mem hne

lemma dvd_of_lt_Pb {b : ℤ} {p : ℕ} (hp : Nat.Prime p) (hlt : (p : ℝ) < (Pb b : ℝ)) :
    (p : ℤ) ∣ b := by
  by_contra hnd
  have hle : Pb b ≤ p := Nat.sInf_le (show p ∈ {q : ℕ | Nat.Prime q ∧ ¬ ((q : ℤ) ∣ b)} from ⟨hp, hnd⟩)
  have hleR : (Pb b : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
  linarith

/-! ## The block -/

theorem blkEuler_proof : BlkEuler := by
  intro R hR
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (Nat.ceil R + 1)
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    refine ⟨q, hq, ?_⟩
    have h1 := Nat.le_ceil R
    have h2 : ((Nat.ceil R + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqge
    push_cast at h2
    linarith
  have hPmem : Nat.Prime (pR R) ∧ R < (pR R : ℝ) := Nat.sInf_mem hne
  have hPmin : ∀ p : ℕ, Nat.Prime p → R < (p : ℝ) → pR R ≤ p :=
    fun p hp h => Nat.sInf_le (show p ∈ {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} from ⟨hp, h⟩)
  set P : ℝ := (pR R : ℝ) with hPdef
  set R' : ℝ := (R + P) / 2 with hR'def
  have hRR' : R < R' := by rw [hR'def]; linarith [hPmem.2]
  have hR'P : R' < P := by rw [hR'def]; linarith [hPmem.2]
  have hpR' : pR R' = pR R := by
    apply le_antisymm
    · exact Nat.sInf_le (show pR R ∈ {p : ℕ | Nat.Prime p ∧ R' < (p : ℝ)} from ⟨hPmem.1, hR'P⟩)
    · have hm : Nat.Prime (pR R') ∧ R' < (pR R' : ℝ) :=
        Nat.sInf_mem (show {p : ℕ | Nat.Prime p ∧ R' < (p : ℝ)}.Nonempty from ⟨pR R, hPmem.1, hR'P⟩)
      exact hPmin _ hm.1 (by linarith [hm.2])
  have hsmall : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℝ) ≤ R := by
    intro p hp h
    by_contra h'
    replace h' := not_le.mp h'
    have h3 : (pR R : ℝ) ≤ p := by exact_mod_cast hPmin p hp h'
    linarith
  obtain ⟨K0, hK0, hnf, hfl⟩ := Conjectures.Goldbach.KcOmegaEulerProductBounds R' (by linarith)
  set δ : ℝ := (P - R) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith [hPmem.2]
  refine ⟨max K0 (K0 / δ), le_max_of_le_left hK0, ?_⟩
  intro flat b hb hRC
  obtain ⟨⟨G, hGt, -, hGd, -⟩, ⟨Gb, hGbt, -, hGbd, -⟩⟩ :=
    Conjectures.Goldbach.KcOmegaEulerProductHolomorphic b hb
  cases flat with
  | false =>
    have hRPb : R < (Pb b : ℝ) := by
      rcases hRC with h | h
      · exact absurd h (by decide)
      · exact h
    have hdivZ : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R' → (p : ℤ) ∣ b := fun p hp h =>
      dvd_of_lt_Pb hp (lt_of_le_of_lt (hsmall p hp h) hRPb)
    have hPb : P ≤ (Pb b : ℝ) := by
      have hm := Pb_mem hb
      rw [hPdef]
      exact_mod_cast hPmin (Pb b) hm.1 hRPb
    have hrad : Rq false R + δ = (R' + (pR R' : ℝ)) / 2 := by
      rw [hpR', Rq, hR'def, hδdef, hPdef]; simp; ring
    refine pkg false b (Rq false R) δ (Pb b : ℝ) K0 (max K0 (K0 / δ))
      hδ ?_ hK0 (le_max_left _ _) (le_max_right _ _) G ?_ ?_ ?_ ?_
    · rw [hrad, hpR']; linarith
    · exact hGd.mono (fun z hz => by simpa [Pb] using hz)
    · intro ξ h0 h1
      exact hGt (ξ : ℂ) (by
        change ‖(ξ : ℂ)‖ < (Pb b : ℝ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith)
    · intro z hz
      obtain ⟨G', hG't, hG'b⟩ := (hnf b hb hdivZ).1 z (hz.trans hrad.le)
      have hz' : ‖z‖ < (Pb b : ℝ) := by
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith
      have hGG : G' = G z := tendsto_nhds_unique hG't (hGt z (by exact hz'))
      rw [hGG] at hG'b
      exact hG'b
    · intro ξ h0 h1
      have hξ' := h1.trans (le_add_of_nonneg_right hδ.le) |>.trans hrad.le
      obtain ⟨G', hG't, hG'b, -⟩ := (hnf b hb hdivZ).2 ξ h0 hξ'
      have hz' : ‖(ξ : ℂ)‖ < (Pb b : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        have : Rq false R + δ < P := by rw [hrad, hpR']; linarith
        linarith
      have hGG : G' = G ξ := tendsto_nhds_unique hG't (hGt (ξ : ℂ) (by exact hz'))
      rw [hGG] at hG'b
      exact hG'b
  | true =>
    have hrad : Rq true R + δ ≤ R' + 1 := by
      rw [Rq, hR'def, hδdef]; simp; linarith [hPmem.2]
    refine pkg true b (Rq true R) δ (Rq true R + δ + 1) K0 (max K0 (K0 / δ))
      hδ (by linarith) hK0 (le_max_left _ _) (le_max_right _ _) Gb ?_ ?_ ?_ ?_
    · exact hGbd.differentiableOn
    · intro ξ h0 h1
      exact hGbt (ξ : ℂ)
    · intro z hz
      obtain ⟨G', hG't, hG'b⟩ := (hfl b hb).1 z (by linarith)
      have hGG : G' = Gb z := tendsto_nhds_unique hG't (hGbt z)
      rw [hGG] at hG'b
      exact hG'b
    · intro ξ h0 h1
      obtain ⟨G', hG't, hG'b, -⟩ := (hfl b hb).2 ξ h0 (by linarith)
      have hGG : G' = Gb ξ := tendsto_nhds_unique hG't (hGbt (ξ : ℂ))
      rw [hGG] at hG'b
      exact hG'b

end

end KcSatheShift
