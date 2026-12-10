import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.EngTools

/-! KTM: the cross energy `Σ_y F_y conj(G_y)` and the major-arc integral of a bilinear form.
Forked from `KcMaj.expand_eng`, `KcMaj.kernel_eval`, `KcMaj.majorC_bound`
(KcTargetThm26BilinearV2/Major/Base.lean and Layer.lean), with two different functions
and the cutoff removed from the kernel (the cutoff is expanded separately, see PsiSep). -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate

namespace KcSec10.MajW

/-- The cross energy. -/
def crs (R : ℕ) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ y ∈ range R, inner R A I J f y * conj (inner R A I J g y)

theorem crs_le (R : ℕ) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ) :
    ‖crs R A I J f g‖ ≤ (KcMaj.eng R A I J f + KcMaj.eng R A I J g) / 2 := by
  unfold crs
  rw [eng_eq, eng_eq, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [norm_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖inner R A I J f y‖ - ‖inner R A I J g y‖)]

theorem expand_crs (H : ℕ) (hH : 0 < H) (A I J : Finset ℕ) (f g : ℕ → ℕ → ℕ → ℂ) :
    crs H A I J f g =
      ∑ b ∈ A, ∑ m ∈ I, ∑ n ∈ J, ∑ a ∈ A, ∑ r ∈ I, ∑ s ∈ J,
        if b*m*n % H = a*r*s % H then f b m n * conj (g a r s) else 0 := by
  unfold crs inner
  simp only [map_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul, apply_ite (conj : ℂ → ℂ), map_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.mod_lt _ hH, ite_true]

/-- The major-arc kernel without the cutoff. -/
def ker1 (S : Set ℝ) (H : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (H : ℤ) ∣ t then
    MeasureTheory.integral (MeasureTheory.volume.restrict S)
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

theorem hmaj_eq (N : ℕ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) :
    KcThm26.Hmaj N ψ A₀ Y t a b =
      ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
        ker1 (KcThm26.majorArcs (Real.log N) A₀ Y) N t a b := by
  unfold KcThm26.Hmaj ker1
  split_ifs <;> simp

set_option maxHeartbeats 900000 in
theorem kernel_eval1 (S : Set ℝ) (H u v a b : ℕ) (hH : 0 < H) (c d : ℂ) :
    c * conj d * ker1 S H ((u : ℤ) - v) a b =
    ∫ θ in S, if u % H = v % H then
      c * KcMaj.ee (θ * ((u:ℝ)/H - b)) * conj (d * KcMaj.ee (θ * ((v:ℝ)/H - a))) else 0 := by
  have he : ((H:ℤ) ∣ (u:ℤ) - v) ↔ u % H = v % H :=
    Nat.modEq_iff_dvd.symm.trans eq_comm
  unfold ker1
  rw [if_congr he rfl rfl]
  by_cases h : u % H = v % H
  · have hq : ((((u:ℤ)-v) / H:ℤ):ℂ) = ((u:ℂ)-v)/H := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr hH.ne')]
      exact_mod_cast Int.ediv_mul_cancel (he.mpr h)
    rw [ite_eq_left h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    rw [ite_eq_left h, map_mul, show ∀ x : ℝ, conj (KcMaj.ee x) = KcMaj.ee (-x) from by
      intro x
      simp [KcMaj.ee, ← Complex.exp_conj, Complex.conj_I, map_ofNat]]
    rw [mul_mul_mul_comm c _ (conj d), ← KcMaj.ee_plus]
    apply congrArg (fun z => c * conj d * z)
    unfold KcMaj.ee
    apply congrArg Complex.exp
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, hq, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  · simp [h]

/-- The phase-twisted function at the point `θ` of the arcs. -/
def tw (H : ℕ) (c : ℕ → ℕ → ℕ → ℂ) (θ : ℝ) (b m n : ℕ) : ℂ :=
  c b m n * KcMaj.ee (θ * ((↑(b * m * n) : ℝ) / H - b))

set_option maxHeartbeats 1600000 in
/-- The bilinear major-arc sum is the integral of the cross energy; bound by the energies. -/
theorem major_cross_bound (H Y : ℕ) (A I J : Finset ℕ) (c₁ c₂ : ℕ → ℕ → ℕ → ℂ)
    (W E : ℝ) (hW : 1 ≤ W) (hH : 0 < H) (hY : 0 < Y) (hE : 0 ≤ E)
    (hb : ∀ θ ∈ KcMaj.arcs W Y,
      (KcMaj.eng H A I J (tw H c₁ θ) + KcMaj.eng H A I J (tw H c₂ θ)) / 2 ≤ E) :
    ‖∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
        c₁ b m n * conj (c₂ a r s) *
          ker1 (KcMaj.arcs W Y) H ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖ ≤
      E * (16 * W ^ 3 / Y) := by
  let S := KcMaj.arcs W Y
  have hS : S ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1, h.2.1⟩
  let g := fun a b m r n s (θ : ℝ) =>
    if b*m*n % H = a*r*s % H then tw H c₁ θ b m n * conj (tw H c₂ θ a r s) else 0
  have hg : ∀ a b m r n s, Continuous (g a b m r n s) := by
    intro a b m r n s
    unfold g
    by_cases h : b*m*n % H = a*r*s % H
    · simp only [h, ite_true, tw, KcMaj.ee]; fun_prop
    · simp only [h, ite_false]; exact continuous_const
  have he : (∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
        c₁ b m n * conj (c₂ a r s) *
          ker1 S H ((b : ℤ) * m * n - (a : ℤ) * r * s) a b) =
      ∫ θ in S, crs H A I J (tw H c₁ θ) (tw H c₂ θ) := by
    have hex (θ : ℝ) : crs H A I J (tw H c₁ θ) (tw H c₂ θ) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s θ :=
      (expand_crs H hH A I J _ _).trans (KcMaj.swap6 A I J (fun a b m r n s => g a b m r n s θ))
    simp_rw [hex]
    rw [KcMaj.integrate6 A I J S hS g hg]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun m _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun n _ => sum_congr rfl fun s _ => ?_
    have := kernel_eval1 S H (b*m*n) (a*r*s) a b hH (c₁ b m n) (c₂ a r s)
    rw [show ((b*m*n : ℕ) : ℤ) - ((a*r*s : ℕ) : ℤ) = (b:ℤ)*m*n - (a:ℤ)*r*s by push_cast; ring]
      at this
    rw [this]
    congr 1
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono hS).trans_lt isCompact_Icc.measure_lt_top) ?_).trans
      (mul_le_mul_of_nonneg_left (KcMaj.arc_bound W Y hW hY) hE)
  intro θ hθ
  exact (crs_le H A I J _ _).trans (hb θ hθ)

end KcSec10.MajW
