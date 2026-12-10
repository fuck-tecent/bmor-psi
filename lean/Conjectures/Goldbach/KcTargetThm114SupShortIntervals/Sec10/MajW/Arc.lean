import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Base
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.MajW.EngTools

/-! KTM: the single-arc energy bound.  Copied from KcTargetThm113SmallRadical/Major/FrameArc.lean
(author KUH2), namespace changed, generalised to any weight of modulus at most one and to any
distance of the point from the centre of its arc.  phase_le (modulus N to qN), the Fourier series of
the residual phase (SepStmt), truncation at |n| ≤ R, fiber_eq and the layer bound for the main
part, trivial energy for the tail. -/

noncomputable section
open Finset
open scoped Classical

namespace KcSec10.MajW

theorem split_hasSum {f : ℤ → ℂ} {s : ℂ} (hf : HasSum f s) (R : ℕ) :
    s = (∑ n ∈ Icc (-(R : ℤ)) R, f n) + ∑' n : ℤ, (if (R : ℤ) < |n| then f n else 0) := by
  have hfin : Summable (fun n : ℤ => if (R : ℤ) < |n| then 0 else f n) :=
    summable_of_ne_finset_zero (s := Icc (-(R : ℤ)) R) (fun n hn => by
      have : ¬ (|n| ≤ (R : ℤ)) := by
        rw [abs_le]; intro h; exact hn (mem_Icc.mpr h)
      simp only [ite_eq_left_iff]; intro h; exact absurd (not_lt.mp h) this)
  have hsplit : ∀ n, f n = (if (R : ℤ) < |n| then 0 else f n) + (if (R : ℤ) < |n| then f n else 0) := by
    intro n; split_ifs <;> simp
  have htail : Summable (fun n : ℤ => if (R : ℤ) < |n| then f n else 0) := by
    have : (fun n : ℤ => if (R : ℤ) < |n| then f n else 0) =
        fun n => f n - (if (R : ℤ) < |n| then 0 else f n) := by
      funext n; split_ifs <;> simp
    rw [this]; exact hf.summable.sub hfin
  rw [← hf.tsum_eq, tsum_congr hsplit, hfin.tsum_add htail]
  congr 1
  rw [tsum_eq_sum (s := Icc (-(R : ℤ)) R)]
  · refine sum_congr rfl fun n hn => ?_
    have : |n| ≤ (R : ℤ) := abs_le.mpr (mem_Icc.mp hn)
    simp [not_lt.mpr this]
  · intro n hn
    have : ¬ (|n| ≤ (R : ℤ)) := by
      rw [abs_le]; intro h; exact hn (mem_Icc.mpr h)
    simp only [ite_eq_left_iff]; intro h; exact absurd (not_lt.mp h) this

theorem norm_cpow_I {x : ℝ} (hx : 0 < x) (t : ℝ) : ‖(x : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

theorem norm_natCast_cpow_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 := by
  have := norm_cpow_I (x := (n : ℝ)) (by exact_mod_cast hn) t
  simpa using this

/-- Single-arc energy bound (KUH2 FrameArc.arc_energy, generalised: any weight `w` with
`|w| ≤ 1` on `A`, and the distance `Dl / Y` of `θ` from `j / q`). -/
theorem arc_energy_gen {N q Y M₁ M₂ : ℕ} [NeZero N] (hq : 1 ≤ q) (hY : 0 < Y) (hM1 : 0 < M₁)
    (hM2 : 0 < M₂) (hMN : M₁ * M₂ ≤ N)
    {A I J : Finset ℕ} {w : ℕ → ℂ} {α β : ℕ → ℂ} {θ Dl T K Ds E1 Lc CF : ℝ} (j : ℤ)
    (hδ : |θ - (j : ℝ) / q| ≤ Dl / Y) (hDl : 0 ≤ Dl) (hT : 0 < T) (hK : 0 ≤ K)
    (hCF : 0 < CF)
    (hS : ∀ Λ : ℝ, ∃ (τ : ℤ → ℝ) (c : ℤ → ℂ),
      (∀ n : ℤ, |τ n| ≤ CF * |(n : ℝ)|) ∧
      (∀ n : ℤ, ‖c n‖ ≤ CF * (1 + |Λ|) ^ 2 / (1 + (n : ℝ) ^ 2)) ∧
      ∀ w : ℝ, 1 ≤ w → w ≤ 16 →
        HasSum (fun n : ℤ => c n * ((w : ℂ) ^ (Complex.I * (τ n : ℂ)))) (KcMaj.ee (Λ * w)))
    (hA4 : A ⊆ Icc Y (4 * Y)) (hIM : I ⊆ Ioc M₁ (2 * M₁)) (hJM : J ⊆ Ioc M₂ (2 * M₂))
    (hAc : ∀ b ∈ A, b.Coprime (q * N)) (hIc : ∀ m ∈ I, m.Coprime (q * N))
    (hw1 : ∀ b ∈ A, ‖w b‖ ≤ 1) (hα : ∀ m, ‖α m‖ ≤ Lc) (hβ : ∀ n, ‖β n‖ ≤ Lc)
    (hLay : ∀ τ : ℝ, |τ| ≤ T → ∀ d ∈ (q * N).divisors,
      KcMaj.lay (q * N) d A I J
        (fun x => w x * KcMaj.ee (-θ * x) * ((x : ℂ) ^ (Complex.I * (τ : ℂ))))
        (fun m => α m * ((m : ℂ) ^ (Complex.I * (τ : ℂ))))
        (fun n => β n * ((n : ℂ) ^ (Complex.I * (τ : ℂ)))) ≤ K / (d : ℝ))
    (hDs : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ Ds)
    (hE1 : KcMaj.eng (q * N) A I J (fun _ _ _ => 1) ≤ E1) :
    KcMaj.eng N A I J (KcMaj.phase N (w) α β θ) ≤
      q * (2 * ((5 * (CF * (1 + Dl) ^ 2)) * ((5 * (CF * (1 + Dl) ^ 2)) * (K * Ds))) +
        2 * ((Lc ^ 2 * (4 * (CF * (1 + Dl) ^ 2) * CF / T)) ^ 2 * E1)) := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hM1r : (0 : ℝ) < M₁ := by exact_mod_cast hM1
  have hM2r : (0 : ℝ) < M₂ := by exact_mod_cast hM2
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hLc : 0 ≤ Lc := (norm_nonneg _).trans (hα 0)
  have hDs0 : 0 ≤ Ds := le_trans (by positivity) hDs
  have hE10 : 0 ≤ E1 := (eng_nonneg _ _ _ _ _).trans hE1
  have hph := KcMaj.phase_le N q A I J (w) α β j θ hN0 hq
  refine hph.trans (mul_le_mul_of_nonneg_left ?_ hqr.le)
  set δ : ℝ := θ - (j : ℝ) / q with hδdef
  set P : ℝ := (Y : ℝ) * M₁ * M₂ with hPdef
  have hP : 0 < P := by positivity
  set Λ : ℝ := δ * P / N with hΛdef
  have hΛ : |Λ| ≤ Dl := by
    have hPN : P ≤ Y * N := by
      have : (M₁ : ℝ) * M₂ ≤ N := by exact_mod_cast hMN
      rw [hPdef, mul_assoc]; exact mul_le_mul_of_nonneg_left this hYr.le
    rw [hΛdef, abs_div, abs_mul, abs_of_pos hP, abs_of_pos hNr, div_le_iff₀ hNr]
    calc |δ| * P ≤ (Dl / Y) * (Y * N) := mul_le_mul hδ hPN hP.le (by positivity)
      _ = Dl * N := by field_simp
  obtain ⟨τ, c, hτ, hc, hsum⟩ := hS Λ
  set D : ℝ := CF * (1 + |Λ|) ^ 2 with hDdef
  have hD0 : 0 ≤ D := by positivity
  have hDW : D ≤ CF * (1 + Dl) ^ 2 := by
    rw [hDdef]; gcongr
  set R : ℕ := ⌊T / CF⌋₊ with hRdef
  set S : Finset ℤ := Icc (-(R : ℤ)) R with hSdef
  have hτS : ∀ n ∈ S, |τ n| ≤ T := by
    intro n hn
    have h1 : |(n : ℝ)| ≤ R := by
      have := abs_le.mpr (mem_Icc.mp hn)
      exact_mod_cast this
    have h2 : (R : ℝ) ≤ T / CF := Nat.floor_le (by positivity)
    calc |τ n| ≤ CF * |(n : ℝ)| := hτ n
      _ ≤ CF * (T / CF) := mul_le_mul_of_nonneg_left (h1.trans h2) hCF.le
      _ = T := by field_simp
  have hR1 : T / CF ≤ (R : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  -- the point w
  let wv : ℕ → ℕ → ℕ → ℝ := fun b m n => ((b * m * n : ℕ) : ℝ) / P
  have hwv : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, 1 ≤ wv b m n ∧ wv b m n ≤ 16 := by
    intro b hb m hm n hn
    obtain ⟨hb1, hb2⟩ := mem_Icc.mp (hA4 hb)
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp (hIM hm)
    obtain ⟨hn1, hn2⟩ := mem_Ioc.mp (hJM hn)
    have hb1' : (Y : ℝ) ≤ b := by exact_mod_cast hb1
    have hb2' : (b : ℝ) ≤ 4 * Y := by exact_mod_cast hb2
    have hm1' : (M₁ : ℝ) ≤ m := by exact_mod_cast hm1.le
    have hm2' : (m : ℝ) ≤ 2 * M₁ := by exact_mod_cast hm2
    have hn1' : (M₂ : ℝ) ≤ n := by exact_mod_cast hn1.le
    have hn2' : (n : ℝ) ≤ 2 * M₂ := by exact_mod_cast hn2
    simp only [wv]
    push_cast
    rw [le_div_iff₀ hP, div_le_iff₀ hP, hPdef]
    constructor
    · have := mul_le_mul (mul_le_mul hb1' hm1' hM1r.le (by positivity)) hn1' hM2r.le (by positivity)
      linarith
    · have := mul_le_mul (mul_le_mul hb2' hm2' (by positivity) (by positivity)) hn2'
        (by positivity) (by positivity)
      nlinarith
  have hwpos : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, 0 < wv b m n := fun b hb m hm n hn =>
    lt_of_lt_of_le one_pos (hwv b hb m hm n hn).1
  -- the separable pieces
  let g : ℤ → ℕ → ℕ → ℕ → ℂ := fun k b m n =>
    (w b * KcMaj.ee (-θ * b) * ((b : ℂ) ^ (Complex.I * (τ k : ℂ)))) *
      (α m * ((m : ℂ) ^ (Complex.I * (τ k : ℂ)))) * (β n * ((n : ℂ) ^ (Complex.I * (τ k : ℂ))))
  let cc : ℤ → ℂ := fun k => c k / ((P : ℂ) ^ (Complex.I * (τ k : ℂ)))
  let rest : ℕ → ℕ → ℕ → ℂ := fun b m n =>
    ∑' k : ℤ, (if (R : ℤ) < |k| then c k * ((wv b m n : ℂ) ^ (Complex.I * (τ k : ℂ))) else 0)
  let G : ℕ → ℕ → ℕ → ℂ := fun b m n =>
    w b * KcMaj.ee (-θ * b) * α m * β n * rest b m n
  have hcc : ∀ k, ‖cc k‖ = ‖c k‖ := by
    intro k
    simp only [cc, norm_div]
    rw [norm_cpow_I hP, div_one]
  have hdecomp : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J,
      w b * KcMaj.ee (-θ * b) * α m * β n *
          KcMaj.ee ((θ - (j : ℝ) / q) * (↑(b * m * n) : ℝ) / N) =
        (∑ k ∈ S, cc k * g k b m n) + G b m n := by
    intro b hb m hm n hn
    have hee : KcMaj.ee ((θ - (j : ℝ) / q) * (↑(b * m * n) : ℝ) / N) = KcMaj.ee (Λ * wv b m n) := by
      congr 1
      simp only [wv, hΛdef, hδdef]
      field_simp
    have hsplit := split_hasSum (hsum (wv b m n) (hwv b hb m hm n hn).1 (hwv b hb m hm n hn).2) R
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have hcp : ∀ k, ((wv b m n : ℝ) : ℂ) ^ (Complex.I * (τ k : ℂ)) =
        ((b : ℂ) ^ (Complex.I * (τ k : ℂ)) * (m : ℂ) ^ (Complex.I * (τ k : ℂ)) *
          (n : ℂ) ^ (Complex.I * (τ k : ℂ))) / ((P : ℂ) ^ (Complex.I * (τ k : ℂ))) := by
      intro k
      simp only [wv]
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hP.le]
      congr 1
      have e : (((b * m * n : ℕ) : ℝ) : ℂ) = (((b : ℝ) * (m : ℝ) : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
      simp only [Complex.ofReal_natCast]
    rw [hee, hsplit, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hcp k]
    simp only [cc, g]
    ring
  -- energies
  have hF : KcMaj.eng (q * N) A I J (fun b m n => w b * KcMaj.ee (-θ * b) * α m *
      β n * KcMaj.ee ((θ - (j : ℝ) / q) * (↑(b * m * n) : ℝ) / N)) =
      KcMaj.eng (q * N) A I J (fun b m n => (∑ k ∈ S, cc k * g k b m n) + G b m n) :=
    eng_congr _ _ _ _ _ _ hdecomp
  rw [hF]
  refine (eng_add_le _ _ _ _ _ _).trans ?_
  -- main part
  have hsumc : (∑ k ∈ S, ‖cc k‖) ≤ 5 * (CF * (1 + Dl) ^ 2) := by
    simp_rw [hcc]
    calc (∑ k ∈ S, ‖c k‖) ≤ ∑ k ∈ S, D * (1 / (1 + (k : ℝ) ^ 2)) :=
          sum_le_sum fun k _ => by rw [mul_one_div]; exact hc k
      _ = D * ∑ k ∈ S, 1 / (1 + (k : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ D * 5 := mul_le_mul_of_nonneg_left (int_sum_le S) hD0
      _ ≤ _ := by linarith
  have hgk : ∀ k ∈ S, KcMaj.eng (q * N) A I J (g k) ≤ K * Ds := by
    intro k hk
    have hfe := KcMaj.fiber_eq (q * N) A I J
      (fun x => w x * KcMaj.ee (-θ * x) * ((x : ℂ) ^ (Complex.I * (τ k : ℂ))))
      (fun m => α m * ((m : ℂ) ^ (Complex.I * (τ k : ℂ))))
      (fun n => β n * ((n : ℂ) ^ (Complex.I * (τ k : ℂ)))) (Nat.mul_pos hq hN0) hAc hIc
    have : KcMaj.eng (q * N) A I J (g k) = _ := hfe
    rw [this]
    calc _ ≤ ∑ d ∈ (q * N).divisors, K / (d : ℝ) := sum_le_sum fun d hd => hLay (τ k) (hτS k hk) d hd
      _ = K * ∑ d ∈ (q * N).divisors, (1 : ℝ) / d := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => by ring
      _ ≤ K * Ds := mul_le_mul_of_nonneg_left hDs hK
  have hmain : KcMaj.eng (q * N) A I J (fun b m n => ∑ k ∈ S, cc k * g k b m n) ≤
      (5 * (CF * (1 + Dl) ^ 2)) * ((5 * (CF * (1 + Dl) ^ 2)) * (K * Ds)) := by
    refine (eng_sum_le S _ A I J cc g).trans ?_
    have h2 : (∑ k ∈ S, ‖cc k‖ * KcMaj.eng (q * N) A I J (g k)) ≤
        (∑ k ∈ S, ‖cc k‖) * (K * Ds) := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hgk k hk) (norm_nonneg _)
    have h0 : 0 ≤ ∑ k ∈ S, ‖cc k‖ := sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ (∑ k ∈ S, ‖cc k‖) * ((∑ k ∈ S, ‖cc k‖) * (K * Ds)) :=
          mul_le_mul_of_nonneg_left h2 h0
      _ ≤ _ := by
          have hKD : 0 ≤ K * Ds := mul_nonneg hK hDs0
          gcongr
  -- tail part
  have hrest : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, ‖rest b m n‖ ≤ 4 * (CF * (1 + Dl) ^ 2) * CF / T := by
    intro b hb m hm n hn
    have hw0 := hwpos b hb m hm n hn
    have h1 := tsum_tail_le (fun k => c k * ((wv b m n : ℂ) ^ (Complex.I * (τ k : ℂ)))) D hD0
      (fun k => by rw [norm_mul, norm_cpow_I hw0, mul_one, ← mul_one_div, mul_one_div]; exact hc k) R
    refine h1.trans ?_
    have hR0 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hR0 hT]
    have : T ≤ ((R : ℝ) + 1) * CF := by
      have := hR1; rw [div_le_iff₀ hCF] at this; linarith
    calc 4 * D * T ≤ 4 * (CF * (1 + Dl) ^ 2) * (((R : ℝ) + 1) * CF) := by
          gcongr
      _ = _ := by ring
  have hG : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J,
      ‖G b m n‖ ≤ Lc ^ 2 * (4 * (CF * (1 + Dl) ^ 2) * CF / T) := by
    intro b hb m hm n hn
    simp only [G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    simp only [KcMaj.ee_size, mul_one]
    have he : ‖w b‖ ≤ 1 := hw1 b hb
    have h3 := hrest b hb m hm n hn
    calc ‖w b‖ * ‖α m‖ * ‖β n‖ * ‖rest b m n‖ ≤
        1 * Lc * Lc * (4 * (CF * (1 + Dl) ^ 2) * CF / T) := by
          gcongr
          · exact hα m
          · exact hβ n
      _ = _ := by ring
  have htail := eng_le_const (q * N) A I J G _ hG
  have hmono : (Lc ^ 2 * (4 * (CF * (1 + Dl) ^ 2) * CF / T)) ^ 2 *
      KcMaj.eng (q * N) A I J (fun _ _ _ => 1) ≤
      (Lc ^ 2 * (4 * (CF * (1 + Dl) ^ 2) * CF / T)) ^ 2 * E1 :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  linarith

end KcSec10.MajW
