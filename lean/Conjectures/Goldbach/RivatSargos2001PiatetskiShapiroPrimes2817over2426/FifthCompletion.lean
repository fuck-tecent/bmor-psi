import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FifthExtension
import Conjectures.Cuts.Task31e1f893f221331ee19710f3

/-! The middle-range scale and epsilon loss in the Sargos fifth-derivative test. -/

namespace RivatSargos2001

/-- At the first integer above the long-sum threshold, the main non-epsilon
factor already has size at most twice the short-sum error. -/
theorem fifth_padding_scale {lam M : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hM : lam^(-(77/192:ℝ)) ≤ M) :
    let N := ⌈lam^(-(7/16:ℝ))⌉₊
    lam^(-(7/16:ℝ)) ≤ (N : ℝ) ∧ (N : ℝ) + 1 ≤ 3*M^2 ∧
      (N : ℝ)*lam^(7/192:ℝ) ≤ 2*lam^(-(77/192:ℝ)) := by
  let T := lam^(-(7/16:ℝ))
  have ht : 1 ≤ T := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
  have hm : 1 ≤ lam^(-(77/192:ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
  have hsq : T ≤ M^2 := calc
    T ≤ lam^((-(77/192:ℝ))*2) :=
      Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num)
    _ = (lam^(-(77/192:ℝ)))^2 := by rw [Real.rpow_mul hlam.le]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hM 2
  have hceil := (Nat.ceil_lt_add_one (by dsimp [T]; positivity : 0 ≤ T)).le
  refine ⟨Nat.le_ceil _, by linarith, ?_⟩
  calc
    (⌈T⌉₊ : ℝ) * lam^(7/192:ℝ) ≤ (2*T)*lam^(7/192:ℝ) := by gcongr; linarith
    _ = _ := by
      dsimp [T]
      rw [mul_assoc, ← Real.rpow_add hlam]
      norm_num

/-- A single choice of epsilon absorbs the Fourier logarithm and the
long-interval epsilon loss simultaneously. -/
theorem fifth_padding_loss {t M N U V A₀ : ℝ} (hA₀ : 0 ≤ A₀) (ht : 0 < t) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hNM : N+1 ≤ A₀*M^2) (hU : 0 ≤ U) (hUV : N*U ≤ V) :
    (2+Real.log (N+1))*N^(1+t)*U ≤
      ((2+1/t)*A₀^(2*t))*M^(4*t)*V := by
  have hNp : 0 < N := by linarith
  have hM0 : 0 ≤ M := by linarith
  let A := (N+1)^t
  have hA : 1 ≤ A := Real.one_le_rpow (by linarith) ht.le
  have hl : 2 + Real.log (N+1) ≤ (2+1/t)*A := by
    have hlog := Real.log_le_rpow_div (by linarith : 0 ≤ N+1) ht
    change 2 + Real.log (N+1) ≤ (2+1/t)*(N+1)^t
    dsimp [A] at hA
    linarith only [hA,hlog,show (1/t)*(N+1)^t = (N+1)^t/t by ring]
  have hn : N^t ≤ A := Real.rpow_le_rpow hNp.le (by linarith) ht.le
  have hAA : A*A ≤ A₀^(2*t)*M^(4*t) := calc
    A*A = (N+1)^(2*t) := by dsimp [A]; rw [← Real.rpow_add (by linarith)]; ring_nf
    _ ≤ (A₀*M^2)^(2*t) := Real.rpow_le_rpow (by linarith) hNM (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hA₀ (sq_nonneg M), ← Real.rpow_natCast M 2,
        ← Real.rpow_mul hM0]
      rw [show ((2:ℕ):ℝ)*(2*t) = 4*t by push_cast; ring]
  have hV : 0 ≤ V := (mul_nonneg hNp.le hU).trans hUV
  have hC : 0 ≤ 2+1/t := by positivity
  have hU' : 0 ≤ N*U := mul_nonneg hNp.le hU
  calc
    _ = (2+Real.log (N+1)) * (N^t) * (N*U) := by
      rw [Real.rpow_add hNp, Real.rpow_one]; ring
    _ ≤ ((2+1/t)*A)*A*V := by
      have ha : 0 ≤ A := by linarith
      exact mul_le_mul (mul_le_mul hl hn (by positivity) (mul_nonneg hC ha)) hUV hU'
        (mul_nonneg (mul_nonneg hC ha) ha)
    _ = (2+1/t)*(A*A)*V := by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA hC) hV
      linarith only [hh]

end RivatSargos2001

/-! Fourier completion for the Sargos fifth-derivative test,
Rivat–Sargos, pp. 431–432. -/

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_add eK_norm)

noncomputable section

/-- Sums over [1,N], with both endpoints included. -/
def fifthSum (N : ℕ) (f : ℝ → ℝ) : ℂ := ∑ n ∈ Ioc 0 N, eK (f n)

/-- Uniform estimates for full sums of extendible phases on length N give
short sums with an explicit discrete Fourier completion cost. -/
theorem fifth_fourier_completion {M N : ℕ} (hM : 1 < M) (hMN : M ≤ N)
    {f : ℝ → ℝ} {lo hi B : ℝ}
    (hf : ContDiffOn ℝ 5 f (Set.Icc 1 (M:ℝ)))
    (hbound : ∀ x ∈ Set.Icc 1 (M:ℝ),
      |iteratedDerivWithin 5 f (Set.Icc 1 (M:ℝ)) x| ∈ Set.Icc lo hi)
    (hB : 0 ≤ B)
    (hfull : ∀ g : ℝ → ℝ, ContDiff ℝ 5 g →
      (∀ x ∈ Set.Icc 1 (N:ℝ), |iteratedDeriv 5 g x| ∈ Set.Icc lo hi) →
      ‖fifthSum N g‖ ≤ B) :
    ‖fifthSum M f‖ ≤ (2 + Real.log (N + 1 : ℕ)) * B := by
  classical
  obtain ⟨g, hagree, htwist⟩ := extend_fifth_linear_twists (by exact_mod_cast hM) hf hbound
  let s := Ioc 0 N
  have htw (θ : ℝ) : ‖∑ k ∈ s, eK (θ * (k : ℝ)) * eK (g k)‖ ≤ B := by
    simpa only [fifthSum, eK_add, s] using
      hfull (fun x => θ*x + g x) (htwist θ).1 (fun x _ => (htwist θ).2 x)
  have hcut := PSScratch.FiniteFourierCutoff.indicator_Ioc_fourier_sum ({()} : Finset Unit)
    (s := s) (Q := N+1) (A := 0) (B := M) (by omega)
    (fun k hk => Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk).2) (by omega)
    (fun _ k => eK (g k)) hB (by simpa using htw)
  have hfilt : s.filter (fun k => 0 < k ∧ k ≤ M) = Ioc 0 M := by
    ext k
    simp only [s, Finset.mem_filter, Finset.mem_Ioc]
    omega
  have hsum : (∑ k ∈ Ioc 0 M, eK (g k)) = fifthSum M f := by
    refine Finset.sum_congr rfl (fun k hk => congrArg eK (hagree ?_))
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hk
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  simpa only [sum_singleton, hfilt, hsum] using hcut

/-- The long-interval input is stated explicitly: the implied constant must be
uniform in the phase and in N above a fixed multiple of the threshold. -/
theorem fifth_lemma10_of_long (K : ℕ) (hK : 1 ≤ K) {lam lo hi t B : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1)
    (ht : 0 < t) (hB : 0 ≤ B)
    (hlong : ∀ (N : ℕ), (K:ℝ)*lam^(-(7/16:ℝ)) ≤ (N:ℝ) → ∀ g : ℝ → ℝ,
      ContDiff ℝ 5 g → (∀ x ∈ Set.Icc 1 (N:ℝ), |iteratedDeriv 5 g x| ∈ Set.Icc lo hi) →
      ‖fifthSum N g‖ ≤ B * ((N:ℝ)^(1+t)*lam^(7/192:ℝ)))
    {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 5 f (Set.Icc 1 (M:ℝ)))
    (hf' : ∀ x ∈ Set.Icc 1 (M:ℝ), |iteratedDerivWithin 5 f (Set.Icc 1 (M:ℝ)) x| ∈ Set.Icc lo hi) :
    ‖fifthSum M f‖ ≤ max 1 (2*(K:ℝ)*B*((2+1/t)*(3*(K:ℝ))^(2*t))) * (M:ℝ)^(4*t) *
      ((M:ℝ)*lam^(7/192:ℝ) + lam^(-(77/192:ℝ))) := by
  let U := lam^(7/192:ℝ)
  let E := lam^(-(77/192:ℝ))
  let T := lam^(-(7/16:ℝ))
  let C := max 1 (2*(K:ℝ)*B*((2+1/t)*(3*(K:ℝ))^(2*t)))
  have hC : 1 ≤ C := le_max_left ..
  have hE : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1 (by norm_num)
  have hU : 0 ≤ U := Real.rpow_nonneg hl.le _
  have hMr : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hp : 1 ≤ (M:ℝ)^(4*t) := Real.one_le_rpow hMr (by positivity)
  change ‖fifthSum M f‖ ≤ C * (M:ℝ)^(4*t) * ((M:ℝ)*U+E)
  by_cases hsmall : (M:ℝ) ≤ E
  · have htriv : ‖fifthSum M f‖ ≤ (M:ℝ) := calc
      _ ≤ ∑ k ∈ Ioc 0 M, ‖eK (f k)‖ := norm_sum_le _ _
      _ = _ := by simp [eK_norm, Nat.card_Ioc]
    have htop : E ≤ (M:ℝ)*U + E := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg M) hU)
    exact htriv.trans <| hsmall.trans <| htop.trans <|
      le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le hC hp)
  · let N := max M (K*⌈T⌉₊)
    have hMN : M ≤ N := le_max_left ..
    have hM2 : 1 < M := by exact_mod_cast (by linarith : 1 < (M:ℝ))
    obtain ⟨hlo,hsize,hcut⟩ := fifth_padding_scale hl hl1 (le_of_not_ge hsmall)
    have hKr : 1 ≤ (K:ℝ) := by exact_mod_cast hK
    have hKN : ((K*⌈T⌉₊ : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast (le_max_right M (K*⌈T⌉₊))
    push_cast at hKN
    have hNlong : (K:ℝ)*T ≤ (N:ℝ) := (mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg K)).trans hKN
    have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hM.trans hMN
    have hNmax : (N:ℝ) = max (M:ℝ) ((K:ℝ)*(⌈T⌉₊:ℝ)) := by simp [N]
    have hNP : (N:ℝ)+1 ≤ (3*(K:ℝ))*(M:ℝ)^2 := by
      rw [hNmax, ← max_add_add_right, max_le_iff]
      constructor
      · have hh := mul_le_mul_of_nonneg_right hKr (sq_nonneg (M:ℝ))
        nlinarith [sq_nonneg ((M:ℝ)-1)]
      · change (⌈T⌉₊ : ℝ) + 1 ≤ 3*(M:ℝ)^2 at hsize
        have hh := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg K)
        linarith only [hh,hKr]
    have hMu : 0 ≤ (M:ℝ)*U := by positivity
    have hNU : (N:ℝ)*U ≤ (2*(K:ℝ))*((M:ℝ)*U+E) := by
      rw [hNmax, max_mul_of_nonneg _ _ hU, max_le_iff]
      have hKE := mul_nonneg (Nat.cast_nonneg K (α := ℝ)) (show 0 ≤ E by linarith)
      have hKM := mul_le_mul_of_nonneg_right hKr hMu
      change (⌈T⌉₊:ℝ) * U ≤ 2 * E at hcut
      have hh := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg K)
      constructor <;> linarith only [hKE,hKM,hh,hMu]
    have h := fifth_fourier_completion hM2 hMN hf hf'
      (show 0 ≤ B*((N:ℝ)^(1+t)*U) by positivity) (hlong N hNlong)
    have hc := fifth_padding_loss (show 0 ≤ 3*(K:ℝ) by positivity) ht hMr hNr hNP hU hNU
    have hcost := mul_le_mul_of_nonneg_left hc hB
    have hC' : 2*(K:ℝ)*B*((2+1/t)*(3*(K:ℝ))^(2*t)) ≤ C := le_max_right ..
    have hfinal := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (Nat.cast_nonneg M) (4*t)))
      (show 0 ≤ (M:ℝ)*U+E by positivity)
    push_cast at h
    linarith only [h, hcost, hfinal]

end
end RivatSargos2001
