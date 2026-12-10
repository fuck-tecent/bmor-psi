import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Fourier
import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Heavy
import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Coefficients
import Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant.Total
open Finset ShortFrequency

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.AlpogeWangShortFrequencyMajorant : (by
  classical
  exact
    let F := fun (w : ℤ →₀ ℝ) (t : ℝ) =>
      ∑ n ∈ w.support, (w n : ℂ)*Complex.exp (((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ)*Complex.I)
    ∀ (K H : ℕ), 0 < K → ∀ (σ : ℝ), 0 < σ → σ ≤ 1 →
      ∀ w : Fin K → (ℤ →₀ ℝ),
        (∀ i n, 0 ≤ w i n) →
        (∀ i n m, n ∈ (w i).support → m ∈ (w i).support → (n-m).natAbs ≤ H) →
        (∑ i, ∑ n ∈ (w i).support, w i n) = 1 →
        let total := ∑ i, w i
        let W₂ := ∑ n ∈ total.support, (total n)^2
        ∃ A : ℤ →₀ ℝ,
          (∀ f, 0 ≤ A f) ∧
          (∀ f ∈ A.support, f.natAbs ≤ H) ∧
          (∀ t : ℝ, 0 ≤ (F A t).re ∧ (F A t).im = 0 ∧ (σ ≤ ‖F total t‖ → 1 ≤ (F A t).re)) ∧
          (∑ f ∈ A.support, A f) ≤ 4/σ^2 ∧
          (∀ f, A f ≤ 16*(K : ℝ)*W₂/σ^3) ∧
          (∑ f ∈ A.support, (A f)^2) ≤ 64*(K : ℝ)*W₂/σ^5) := by
  classical
  intro F K H hK σ hσ hσ' w hw hdiam hmass total W₂
  let m (i:Fin K) := ∑ n ∈ (w i).support,w i n
  let c := σ/(4*(K:ℝ))
  let S := univ.filter (fun i => c ≤ m i)
  let L := 4/σ^2
  let b (i:Fin K) := L/m i
  let A := ∑ i ∈ S,b i • corr (w i)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hc : 0 < c := by dsimp [c]; positivity
  have hm (i) : 0 ≤ m i := sum_nonneg fun n _ => hw i n
  have hi {i} (hh:i ∈ S) : 0 < m i := hc.trans_le (mem_filter.mp hh).2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb (i) : 0 ≤ b i := div_nonneg hL (hm i)
  have hA (f:ℤ) : A f = ∑ i ∈ S,b i*corr (w i) f := by
    simp only [A,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  have posA (f) : 0 ≤ A f := by
    rw [hA]
    exact sum_nonneg fun i _ => mul_nonneg (hb i) (corr_nonneg _ (hw i) f)
  have spec (t:ℝ) : poly t A = ((∑ i ∈ S,b i*‖poly t (w i)‖^2:ℝ):ℂ) := by
    have hcorr (g:ℤ →₀ ℝ) : poly t (corr g) = ((‖poly t g‖^2:ℝ):ℂ) := double_poly g t
    simp only [A,map_sum,map_smul,hcorr,Complex.real_smul,Complex.ofReal_sum,Complex.ofReal_mul]
  have FF (g:ℤ →₀ ℝ) (t) : F g t = poly t g := (poly_apply g t).symm
  have massA : (∑ f ∈ A.support,A f) ≤ L := by
    have hp := congrArg Complex.re (spec 0)
    rw [poly_zero A,Complex.ofReal_re,Complex.ofReal_re] at hp
    rw [hp]
    calc
      _ = ∑ i ∈ S,L*m i := by
        apply sum_congr rfl
        intro i h
        rw [poly_zero]
        change b i * ‖((m i:ℝ):ℂ)‖^2 = L*m i
        rw [Complex.norm_of_nonneg (hm i)]
        dsimp only [b]
        field_simp [ne_of_gt (hi h)]
      _ ≤ ∑ i,L*m i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg hL (hm i)
      _ = L := by rw [←mul_sum,show ∑ i,m i = 1 from hmass,mul_one]
  let U := 16*(K:ℝ)/σ^3
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hbU {i} (h:i ∈ S) : b i ≤ U := calc
    _ ≤ L/c := div_le_div_of_nonneg_left hL hc (mem_filter.mp h).2
    _ = _ := by dsimp only [U,L,c]; field_simp <;> ring
  have coeff (f) : A f ≤ U*W₂ := by
    rw [hA]
    calc
      _ ≤ ∑ i ∈ S,U*energy (w i) := sum_le_sum fun i h =>
        mul_le_mul (hbU h) (corr_le _ _) (corr_nonneg _ (hw i) _) hU
      _ ≤ ∑ i,U*energy (w i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg hU (sum_nonneg fun n _ => sq_nonneg _)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (total_energy w hw) hU
  have Ueq : U*W₂ = 16*(K:ℝ)*W₂/σ^3 := by dsimp only [U]; ring
  refine ⟨A,posA,?_,?_,massA,fun f => (coeff f).trans_eq Ueq,?_⟩
  · intro f h
    by_contra! hf
    apply Finsupp.mem_support_iff.mp h
    rw [hA]
    exact sum_eq_zero fun i _ => by rw [corr_vanish _ (hdiam i) f hf,mul_zero]
  · intro t
    rw [FF,spec,Complex.ofReal_re,Complex.ofReal_im]
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (hb i) (sq_nonneg _)),rfl,?_⟩
    intro h
    rw [FF] at h
    change σ ≤ ‖poly t (∑ i,w i)‖ at h
    rw [map_sum] at h
    have he := heavy_energy K hK σ hσ hσ' m (fun i => poly t (w i))
      (fun i => ⟨hm i,poly_norm_le _ (hw i) _⟩) hmass h
    apply he.trans_eq
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [b,L]
    ring
  · calc
      _ ≤ ∑ f ∈ A.support,(U*W₂)*A f := sum_le_sum fun f _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (coeff _) (posA _)
      _ ≤ (U*W₂)*L := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left massA (mul_nonneg hU (sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by dsimp only [U,L]; ring