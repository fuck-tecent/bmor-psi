import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Layer
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.EngTools
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Arc
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Layer
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.LayerConc
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.Cross

/-! KTM: the energy at one point of the major arcs, for one Fourier mode `k` of the cutoff.
The mode `ee(k x / 40)` with `x = bmn / (NY)` moves the point of the arc by `k / (40 Y)` and puts
`ee(k b / (40 Y))` into the weight on the multipliers (`tw_eq`); then `arc_energy_gen` with the
layer bound `lay_conc` and the trivial energy `count_mult`. -/

noncomputable section
open Finset
open scoped Classical

namespace KcSec10.MajW

theorem tw_eq (N Y : ℕ) (hN : 0 < N) (hY : 0 < Y) (w α β : ℕ → ℂ) (k : ℤ) (θ : ℝ) (b m n : ℕ) :
    tw N (fun b m n => w b * α m * β n *
        KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) θ b m n =
      KcMaj.phase N (fun x => w x * KcMaj.ee ((k : ℝ) / (40 * Y) * x)) α β
        (θ + (k : ℝ) / (40 * Y)) b m n := by
  unfold tw KcMaj.phase
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hYr : (Y : ℝ) ≠ 0 := by exact_mod_cast hY.ne'
  rw [show w b * α m * β n * KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40) *
      KcMaj.ee (θ * ((↑(b * m * n) : ℝ) / N - b)) =
      w b * α m * β n * KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40 +
        θ * ((↑(b * m * n) : ℝ) / N - b)) by rw [KcMaj.ee_plus]; ring,
    show w b * KcMaj.ee ((k : ℝ) / (40 * Y) * b) * α m * β n *
      KcMaj.ee ((θ + (k : ℝ) / (40 * Y)) * ((↑(b * m * n) : ℝ) / N - b)) =
      w b * α m * β n * KcMaj.ee ((k : ℝ) / (40 * Y) * b +
        (θ + (k : ℝ) / (40 * Y)) * ((↑(b * m * n) : ℝ) / N - b)) by rw [KcMaj.ee_plus]; ring]
  congr 2
  field_simp
  ring

theorem norm_cpow_nat_I {x : ℕ} (hx : 0 < x) (t : ℝ) : ‖(x : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 :=
  norm_natCast_cpow_I hx t

set_option maxHeartbeats 8000000 in
theorem energy_point {N Y M₁ M₂ X : ℕ} [NeZero N] (hY : 0 < Y) (hM1 : 0 < M₁) (hM2 : 0 < M₂)
    (hMN : M₁ * M₂ ≤ N)
    {A I J : Finset ℕ} {w α β : ℕ → ℂ} {W T Lc CF ε U₁ Pt : ℝ} (k : ℤ)
    (hW : 1 ≤ W) (hT : 0 < T) (hCF : 0 < CF)
    (hS : ∀ Λ : ℝ, ∃ (τ : ℤ → ℝ) (c : ℤ → ℂ),
      (∀ n : ℤ, |τ n| ≤ CF * |(n : ℝ)|) ∧
      (∀ n : ℤ, ‖c n‖ ≤ CF * (1 + |Λ|) ^ 2 / (1 + (n : ℝ) ^ 2)) ∧
      ∀ w : ℝ, 1 ≤ w → w ≤ 16 →
        HasSum (fun n : ℤ => c n * ((w : ℂ) ^ (Complex.I * (τ n : ℂ)))) (KcMaj.ee (Λ * w)))
    (hA4 : A ⊆ Icc Y (4 * Y)) (hIM : I ⊆ Ioc M₁ (2 * M₁)) (hJM : J ⊆ Ioc M₂ (2 * M₂))
    (hAc : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ b ∈ A, b.Coprime (q * N))
    (hIc : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N))
    (hw1 : ∀ b ∈ A, ‖w b‖ ≤ 1) (hα : ∀ m, ‖α m‖ ≤ Lc) (hβ : ∀ n, ‖β n‖ ≤ Lc)
    (hε : 0 ≤ ε)
    (hoff : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ [NeZero (N * q)] (χ : DirichletCharacter ℂ (N * q)),
      χ ≠ 1 → ‖∑ b ∈ A, χ (b : ZMod (N * q))‖ ≤ ε)
    (hMP : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ [NeZero (N * q)] (χ : DirichletCharacter ℂ (N * q))
      (τ : ℝ), |τ| ≤ T →
        ‖∑ m ∈ I, α m * ((m : ℂ) ^ (Complex.I * (τ : ℂ))) * χ (m : ZMod (N * q))‖ ≤ U₁)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ X)
    (hPt : 0 ≤ Pt)
    (hD : ∀ X' : ℕ, X' ≤ X → (∑ x ∈ Icc 1 X', (x.divisors.card : ℝ) ^ 2) ≤ X' * Pt) :
    ∀ θ ∈ KcMaj.arcs W Y,
      KcMaj.eng N A I J (tw N (fun b m n => w b * α m * β n *
          KcMaj.ee ((k : ℝ) * ((↑(b * m * n) : ℝ) / ((N : ℝ) * Y)) / 40)) θ) ≤
        W * (1 + (2 * W + |(k : ℝ)| / 40)) ^ 4 *
          (50 * CF ^ 2 * ((128 * (2 * Real.log (W * N) + 1) * (Y : ℝ) ^ 2 * U₁ ^ 2 * Lc ^ 2 *
              (M₂ : ℝ) ^ 2 / N + 8 * Y * ε * ((X : ℝ) / N + 1) * Lc ^ 4 * X * Pt) *
              (1 + Real.log (W * N))) +
            32 * CF ^ 4 * Lc ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) /
              T ^ 2) := by
  intro θ hθ
  obtain ⟨_, _, q, hq, j, _, _, hδ⟩ := hθ
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have hqW : (q : ℝ) ≤ W := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans
    (Nat.floor_le (by linarith))
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hLc : 0 ≤ Lc := (norm_nonneg _).trans (hα 0)
  haveI : NeZero (N * q) := ⟨(Nat.mul_pos hN0 hq1).ne'⟩
  set ν : ℝ := (k : ℝ) / (40 * Y) with hν
  set w' : ℕ → ℂ := fun x => w x * KcMaj.ee (ν * x) with hw'
  set Dl : ℝ := 2 * W + |(k : ℝ)| / 40 with hDl
  have hDl0 : 0 ≤ Dl := by positivity
  have hcongr := eng_congr N A I J _ _ (fun b _ m _ n _ => tw_eq N Y hN0 hY w α β k θ b m n)
  rw [hcongr]
  have hδ' : |(θ + ν) - (j : ℝ) / q| ≤ Dl / Y := by
    have h1 : |ν| = |(k : ℝ)| / 40 / Y := by
      rw [hν, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 40 * Y)]; field_simp
    calc |(θ + ν) - (j : ℝ) / q| = |(θ - (j : ℝ) / q) + ν| := by ring_nf
      _ ≤ |θ - (j : ℝ) / q| + |ν| := abs_add_le _ _
      _ ≤ 2 * W / Y + |(k : ℝ)| / 40 / Y := by rw [h1]; linarith
      _ = Dl / Y := by rw [hDl]; field_simp
  have hAcard : (A.card : ℝ) ≤ 4 * Y := by
    have h1 := card_le_card hA4
    rw [Nat.card_Icc] at h1
    have : (A.card : ℝ) ≤ ((4 * Y + 1 - Y : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ((4 * Y + 1 - Y : ℕ) : ℝ) = 3 * Y + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hApos : ∀ b ∈ A, 0 < b := fun b hb => lt_of_lt_of_le hY (mem_Icc.mp (hA4 hb)).1
  have hIpos : ∀ m ∈ I, 0 < m := fun m hm => lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hIM hm)).1
  have hJpos : ∀ n ∈ J, 0 < n := fun n hn => lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hJM hn)).1
  have hlogq : Real.log ((q : ℝ) * N) ≤ Real.log (W * N) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hqW hNr.le)
  have hlogq0 : 0 ≤ Real.log ((q : ℝ) * N) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN0])
  set Kb : ℝ := 128 * (2 * Real.log (W * N) + 1) * (Y : ℝ) ^ 2 * U₁ ^ 2 * Lc ^ 2 *
      (M₂ : ℝ) ^ 2 / N + 8 * Y * ε * ((X : ℝ) / N + 1) * Lc ^ 4 * X * Pt with hKb
  have hlogWN0 : 0 ≤ Real.log (W * N) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN0])
  have hKb0 : 0 ≤ Kb := by positivity
  have hLay : ∀ τ : ℝ, |τ| ≤ T → ∀ d ∈ (q * N).divisors,
      KcMaj.lay (q * N) d A I J
        (fun x => w' x * KcMaj.ee (-(θ + ν) * x) * ((x : ℂ) ^ (Complex.I * (τ : ℂ))))
        (fun m => α m * ((m : ℂ) ^ (Complex.I * (τ : ℂ))))
        (fun n => β n * ((n : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤ Kb / (d : ℝ) := by
    intro τ hτ d hd
    have hdpos : (0 : ℝ) < d := by
      have := Nat.pos_of_mem_divisors hd; exact_mod_cast this
    refine (lay_conc (Nat.lt_of_lt_of_le one_pos hq1) hd A I J _ _ _ Y M₂ X ε U₁ Lc Pt ?_
      (hAc q hq1 hqW) hAcard hε (fun χ hχ => hoff q hq1 hqW χ hχ) (hIc q hq1 hqW)
      (fun χ => hMP q hq1 hqW χ τ hτ) hLc ?_ ?_ hJM hmn hPt hD).trans ?_
    · intro b hb
      simp only [hw', norm_mul, KcMaj.ee_size, mul_one, norm_natCast_cpow_I (hApos b hb)]
      exact hw1 b hb
    · intro m hm
      rw [norm_mul, norm_natCast_cpow_I (hIpos m hm), mul_one]; exact hα m
    · intro n hn
      rw [norm_mul, norm_natCast_cpow_I (hJpos n hn), mul_one]; exact hβ n
    · apply div_le_div_of_nonneg_right _ hdpos.le
      rw [hKb]
      gcongr
  have hDs : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ 1 + Real.log (W * N) := by
    refine (KcMaj.sum_inv_divisors_le (q * N)).trans ?_
    push_cast; linarith
  have hE1 : KcMaj.eng (q * N) A I J (fun _ _ _ => 1) ≤
      (4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt)) := by
    refine (count_mult (q * N) X A I J (Nat.mul_pos (by omega) hN0) (hAc q hq1 hqW) hmn).trans ?_
    have hA0 : (0 : ℝ) ≤ A.card := by positivity
    have h1 : (A.card : ℝ) ^ 2 ≤ (4 * (Y : ℝ)) ^ 2 := pow_le_pow_left₀ hA0 hAcard 2
    have h2 : (X : ℝ) / ((q * N : ℕ) : ℝ) ≤ X / N := by
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) hNr (by nlinarith)
    have h3 := hD X le_rfl
    have h4 : 0 ≤ ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h5 : (0 : ℝ) ≤ (X : ℝ) / N + 1 := by positivity
    apply mul_le_mul h1 _ (mul_nonneg (by positivity) h4) (sq_nonneg _)
    exact mul_le_mul (by linarith) h3 h4 h5
  have hmain := arc_energy_gen (N := N) (q := q) (M₁ := M₁) (M₂ := M₂) (Y := Y) hq1 hY hM1 hM2
    hMN (A := A) (I := I) (J := J) (w := w') (α := α) (β := β) (θ := θ + ν) (Dl := Dl) (T := T)
    (K := Kb) (Ds := 1 + Real.log (W * N))
    (E1 := (4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) (Lc := Lc) (CF := CF) j hδ' hDl0
    hT hKb0 hCF hS hA4 hIM hJM (hAc q hq1 hqW) (hIc q hq1 hqW)
    (fun b hb => by simp only [hw', norm_mul, KcMaj.ee_size, mul_one]; exact hw1 b hb)
    hα hβ hLay hDs hE1
  refine hmain.trans ?_
  have hZ0 : 0 ≤ 50 * CF ^ 2 * (Kb * (1 + Real.log (W * N))) +
      32 * CF ^ 4 * Lc ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) / T ^ 2 := by
    have : 0 ≤ Real.log (W * N) := by
      have : (1 : ℝ) ≤ W * N := by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN0]
      exact Real.log_nonneg this
    positivity
  have heq : (2 * ((5 * (CF * (1 + Dl) ^ 2)) * ((5 * (CF * (1 + Dl) ^ 2)) *
        (Kb * (1 + Real.log (W * N))))) +
      2 * ((Lc ^ 2 * (4 * (CF * (1 + Dl) ^ 2) * CF / T)) ^ 2 *
        ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))))) =
      (1 + Dl) ^ 4 * (50 * CF ^ 2 * (Kb * (1 + Real.log (W * N))) +
        32 * CF ^ 4 * Lc ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) / T ^ 2) := by
    field_simp
    ring
  rw [heq]
  calc (q : ℝ) * ((1 + Dl) ^ 4 * (50 * CF ^ 2 * (Kb * (1 + Real.log (W * N))) +
        32 * CF ^ 4 * Lc ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) / T ^ 2))
      ≤ W * ((1 + Dl) ^ 4 * (50 * CF ^ 2 * (Kb * (1 + Real.log (W * N))) +
        32 * CF ^ 4 * Lc ^ 4 * ((4 * (Y : ℝ)) ^ 2 * (((X : ℝ) / N + 1) * (X * Pt))) / T ^ 2)) :=
        mul_le_mul_of_nonneg_right hqW (by positivity)
    _ = _ := by rw [hKb]; ring

end KcSec10.MajW
