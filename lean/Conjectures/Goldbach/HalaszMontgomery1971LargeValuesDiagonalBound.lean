import Mathlib
import Conjectures.Goldbach.Montgomery1971DiscreteDirichletMeanValue
import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.LindelofMellinB


/- Definitions and smooth-weight duality adapted from the verified Guth-Maynard modules. -/
namespace HalaszModel

noncomputable section

open Complex MeasureTheory Finset Filter Topology
open scoped BigOperators FourierTransform

/-- Dirichlet polynomial `∑_{N < n ≤ 2N} a_n n^{-i τ}` as in the frozen statement. -/
def dirPoly (N : ℕ) (a : ℕ → ℂ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => a n * ((n : ℝ) : ℂ) ^ (-(τ : ℂ) * Complex.I))

/-- Coefficient `ℓ²` energy `G = ∑_{N < n ≤ 2N} ‖a_n‖²`. -/
def dirEnergy (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖a n‖ ^ 2)

/-- Conjugated Dirichlet polynomial `∑_{N < n ≤ 2N} b_n n^{i τ}` matching arXiv:2405.20552. -/
def posDirPoly (N : ℕ) (b : ℕ → ℂ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc (N + 1) (2 * N))
    (fun n => b n * ((n : ℝ) : ℂ) ^ ((τ : ℂ) * Complex.I))

/-- Point set `t : Fin R → ℝ` lies in `[0, T]`. -/
def InIcc (T : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i : Fin R, t i ∈ Set.Icc 0 T

/-- Point set `t : Fin R → ℝ` is `δ`-separated. -/
def IsSep (δ : ℝ) {R : ℕ} (t : Fin R → ℝ) : Prop :=
  ∀ i j : Fin R, i ≠ j → δ ≤ |t i - t j|

/-- Canonical `C^∞` bump `gmBump : ℝ → ℝ` equal to `1` on `[1, 2]` and supported on `(1/2, 5/2)`. -/
def gmBumpObj : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

def gmBump (u : ℝ) : ℝ := gmBumpObj u

lemma gmBump_nonneg (u : ℝ) : 0 ≤ gmBump u := gmBumpObj.nonneg

lemma gmBump_le_one (u : ℝ) : gmBump u ≤ 1 := gmBumpObj.le_one

lemma gmBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) gmBump := gmBumpObj.contDiff

lemma gmBump_hasCompactSupport : HasCompactSupport gmBump := gmBumpObj.hasCompactSupport

lemma gmBump_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : gmBump u = 1 := by
  apply gmBumpObj.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |u - (3 / 2 : ℝ)| ≤ (1 / 2 : ℝ)
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

lemma gmBump_eq_zero_of_not_mem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2)) :
    gmBump u = 0 := by
  by_contra hne
  have hmem : u ∈ Function.support (gmBumpObj : ℝ → ℝ) := hne
  rw [gmBumpObj.support_eq, Metric.mem_ball, Real.dist_eq] at hmem
  change |u - (3 / 2 : ℝ)| < (1 : ℝ) at hmem
  have habs := abs_lt.mp hmem
  exact hu ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Smooth oscillatory kernel `h_t(u) = w(u)^2 u^{i t}` supported on `(1/2, 5/2)`. -/
def gmH (t : ℝ) (u : ℝ) : ℂ :=
  if 0 < u then ((gmBump u ^ 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (Real.log u : ℂ))
  else 0

/-- 1D Fourier integral `𝓕 f ξ = ∫ u, exp(-2π i u ξ) f(u) du`. -/
def gmFourier (f : ℝ → ℂ) (ξ : ℝ) : ℂ := 𝓕 f ξ

/-- Fourier transform `ĥ_t(ξ)` of `gmH t`. -/
def gmHhat (t : ℝ) (ξ : ℝ) : ℂ := gmFourier (gmH t) ξ

/-- Smoothly weighted Dirichlet sum `W(τ) = ∑_{1 ≤ n ≤ 3N} w(n/N)^2 n^{i τ}`. -/
def gmSmoothW (N : ℕ) (τ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 (3 * N))
    (fun n => ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
      Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))


lemma smooth_duality (N R : ℕ) (V : ℝ) (a : ℕ → ℂ) (t : Fin R → ℝ)
    (hN : 2 ≤ N) (hV : 0 < V) (hlarge : ∀ i, V ≤ ‖dirPoly N a (t i)‖) :
    (R:ℝ)^2*V^2 ≤ dirEnergy N a * ∑ i, ∑ j, ‖gmSmoothW N (t j-t i)‖ := by
  classical
  let G := dirEnergy N a
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let a' : ℕ → ℂ := fun n => if n ∈ Finset.Icc (N + 1) (2 * N) then a n else 0
  let φ : Fin R → ℕ → ℂ := fun i n =>
    ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) * ((n : ℝ) : ℂ) ^ (-(t i : ℂ) * Complex.I)
  have ha'_dir : ∀ i : Fin R,
      Finset.sum (Finset.Icc 1 (3 * N)) (fun n => a' n * φ i n) = dirPoly N a (t i) := by
    intro i
    have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (3 * N) := by
      intro n hn
      have hm := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub (fun n _ hnot => by simp only [a', hnot, ↓reduceIte, zero_mul])]
    unfold dirPoly
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hm := Finset.mem_Icc.mp hn
    have hmem : (n : ℝ) / (N : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
      constructor
      · rw [le_div_iff₀ hNpos, one_mul]
        exact_mod_cast (by omega : N ≤ n)
      · rw [div_le_iff₀ hNpos]
        exact_mod_cast hm.2
    simp only [a', φ, hn, ↓reduceIte, gmBump_one_of_mem_Icc hmem, Complex.ofReal_one, one_mul]
  have ha'_energy : Finset.sum (Finset.Icc 1 (3 * N)) (fun n => ‖a' n‖ ^ 2) = G := by
    have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc 1 (3 * N) := by
      intro n hn
      have hm := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub (fun n _ hnot => by simp only [a', hnot, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)])]
    unfold G dirEnergy
    refine Finset.sum_congr rfl (fun n hn => by simp only [a', hn, ↓reduceIte])
  have hgram_eq : ∀ i j : Fin R,
      Finset.sum (Finset.Icc 1 (3 * N)) (fun n => φ i n * star (φ j n)) =
        gmSmoothW N (t j - t i) := by
    intro i j
    unfold gmSmoothW
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    simp only [φ]
    rw [star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
      ← Complex.exp_conj, ← Complex.ofReal_log hn_pos.le]
    have hconj_exp :
        (starRingEnd ℂ) ((Real.log (n : ℝ) : ℂ) * (-(t j : ℂ) * Complex.I)) =
          (Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I) := by
      rw [map_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj_exp]
    have hmul_exp :
        Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
            Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I)) =
          Complex.exp (((t j - t i : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
          (Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I)) *
            ((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ))
          = (((gmBump ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) ^ 2) *
              (Complex.exp ((Real.log (n : ℝ) : ℂ) * (-(t i : ℂ) * Complex.I)) *
                Complex.exp ((Real.log (n : ℝ) : ℂ) * ((t j : ℂ) * Complex.I))) := by ring
      _ = ((gmBump ((n : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (((t j - t i : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
            rw [hmul_exp]
            push_cast
            rfl
  have hhm := GoldbachCircleToolkit.LargeValuesRankinSieve.halasz_montgomery_large_values
    Finset.univ (Finset.Icc 1 (3 * N)) a' φ hV.le (fun i _ => by rw [ha'_dir i]; exact hlarge i)
  rw [ha'_energy] at hhm
  simp_rw [hgram_eq] at hhm
  simpa [G] using hhm
end
end HalaszModel
namespace HalaszAlgebra
lemma growth (N T u ε : ℝ) (hN : 1 ≤ N) (hT : 1 ≤ T) (hNT : N ≤ T)
    (hu : |u| ≤ T) (hε : 0 < ε) :
    N^((1:ℝ)/2+1/12)*(1+|u|)^((1:ℝ)/12) ≤
      2*Real.sqrt N*T^((1:ℝ)/6+ε) := by
  have hNp : 0 < N := by linarith
  have hTp : 0 < T := by linarith
  have hn := Real.rpow_le_rpow hNp.le hNT (by norm_num : (0:ℝ) ≤ 1/12)
  have hu' := Real.rpow_le_rpow (by positivity : 0 ≤ 1+|u|) (show 1+|u| ≤ 2*T by linarith) (by norm_num : (0:ℝ) ≤ 1/12)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hTp.le] at hu'
  have htwo : (2:ℝ)^((1:ℝ)/12) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/12 ≤ 1)
  have hu'' : (1+|u|)^((1:ℝ)/12) ≤ 2*T^((1:ℝ)/12) := hu'.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
  calc
    _ = N^((1:ℝ)/2)*N^((1:ℝ)/12)*(1+|u|)^((1:ℝ)/12) := by rw [Real.rpow_add hNp]
    _ ≤ N^((1:ℝ)/2)*T^((1:ℝ)/12)*(2*T^((1:ℝ)/12)) := by gcongr
    _ = 2*Real.sqrt N*T^((1:ℝ)/6) := by rw [Real.sqrt_eq_rpow]; rw [show (1:ℝ)/6 = 1/12+1/12 by norm_num,Real.rpow_add hTp]; ring
    _ ≤ _ := by gcongr; linarith
lemma absorb (R V G N Q A B C : ℝ) (hR : 0 ≤ R) (hV : 0 < V)
    (hG : 0 ≤ G) (hN : 0 ≤ N) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC1 : 2*A ≤ C) (hC2 : 2*B ≤ C)
    (hdual : R^2*V^2 ≤ G*(A*N*R+B*R^2*Q))
    (hthreshold : C*G*Q ≤ V^2) : R ≤ C*N*G/V^2 := by
  by_cases hzero : R = 0
  · subst R
    have hC : 0 ≤ C := by linarith
    positivity
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
  have hV2 : 0 < V^2 := by positivity
  have hbound : 2*B*G*Q ≤ V^2 := (by nlinarith [mul_le_mul_of_nonneg_right hC2 (mul_nonneg hG hQ)] : _)
  have h1 : R*V^2 ≤ 2*A*N*G := by
    have hmul := mul_le_mul_of_nonneg_left hbound (sq_nonneg R)
    nlinarith
  apply (le_div_iff₀ hV2).mpr
  exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hC1 (mul_nonneg hN hG)])
end HalaszAlgebra
namespace HalaszTransfer
open HalaszModel
def MeanType : Prop := (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (N R : ℕ) (T : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
    1 ≤ N → 1 ≤ T →
    (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
    (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
    (∑ r : Fin R,
        ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖ ^ 2) ≤
      C * (T + (N : ℝ)) * (∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2))
def MellinType : Prop := ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (τ : ℝ), 2 ≤ N →
      ‖gmSmoothW N τ -
        ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0‖ ≤
        C * (N : ℝ) ^ ((1 : ℝ) / 2 + δ) * (1 + |τ|) ^ ε
 def DecayType : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, ‖gmHhat τ 0‖ ≤ C/(1+|τ|)^3
 def SepType : Prop := ∀ {R : ℕ} {t : Fin R → ℝ}, IsSep 1 t → ∀ i : Fin R,
    ∑ j, (1:ℝ)/(1+|t i-t j|)^2 ≤ 4
lemma kernel (hMellin : MellinType) (hDecay : DecayType) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (N : ℕ) (T τ ε : ℝ), 2 ≤ N → 2 ≤ T → (N:ℝ) ≤ T → |τ| ≤ T → 0 < ε →
      ‖gmSmoothW N τ‖ ≤ A*(N:ℝ)/(1+|τ|)^2 + B*Real.sqrt (N:ℝ)*T^((1:ℝ)/6+ε) := by
  obtain ⟨B,hB,hM⟩ := hMellin (1/12) (1/12) (by norm_num) (by norm_num)
  obtain ⟨A,hA,hD⟩ := hDecay
  refine ⟨A,2*B,hA,by positivity,?_⟩
  intro N T τ ε hN hT hNT hτ hε
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnp : (0:ℝ) ≤ N := Nat.cast_nonneg _
  let main : ℂ := ((N:ℂ)*Complex.exp ((τ:ℂ)*Complex.I*(Real.log (N:ℝ):ℂ)))*gmHhat τ 0
  have hmain : ‖main‖ ≤ A*(N:ℝ)/(1+|τ|)^2 := by
    dsimp [main]
    rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_exp]
    have hre : ((τ:ℂ)*Complex.I*(Real.log (N:ℝ):ℂ)).re = 0 := by
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
    rw [hre,Real.exp_zero,mul_one]
    have hd : ‖gmHhat τ 0‖ ≤ A/(1+|τ|)^2 := by
      apply (hD τ).trans
      apply div_le_div_of_nonneg_left hA.le (by positivity)
      nlinarith [abs_nonneg τ, sq_nonneg (1+|τ|)]
    calc
      _ ≤ (N:ℝ)*(A/(1+|τ|)^2) := mul_le_mul_of_nonneg_left hd hnp
      _ = _ := by ring
  have herr := hM N τ hN
  have hg := HalaszAlgebra.growth (N:ℝ) T τ ε hn (by linarith) hNT hτ hε
  have herr' : ‖gmSmoothW N τ-main‖ ≤ (2*B)*Real.sqrt (N:ℝ)*T^((1:ℝ)/6+ε) := by
    calc
      _ ≤ B*((N:ℝ)^((1:ℝ)/2+1/12)*(1+|τ|)^((1:ℝ)/12)) := by simpa [main,mul_assoc] using herr
      _ ≤ B*(2*Real.sqrt (N:ℝ)*T^((1:ℝ)/6+ε)) := mul_le_mul_of_nonneg_left hg hB.le
      _ = _ := by ring
  have ht := norm_add_le (gmSmoothW N τ-main) main
  rw [sub_add_cancel] at ht
  linarith

theorem transfer (hMean : MeanType) (hMellin : MellinType) (hDecay : DecayType) (hSep : SepType) : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N R : ℕ) (T V : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
      2 ≤ N → 2 ≤ T → 0 < V →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
      (∀ r : Fin R, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2;
      C * G * ((N : ℝ) ^ ((1 : ℝ) / 2)) * (T ^ (((1 : ℝ) / 6) + ε)) ≤ V ^ 2 →
      (R : ℝ) ≤ C * (N : ℝ) * G / (V ^ 2)) := by
  classical
  intro ε hε
  obtain ⟨D,hD,hMean⟩ := hMean
  obtain ⟨A,B,hA,hB,hW⟩ := kernel hMellin hDecay
  let C : ℝ := 8*A+2*B+2*D+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N R T V t a hN hT hV ht hs hl
  dsimp only
  intro hthreshold
  let G := ∑ n ∈ Finset.Ioc N (2*N), ‖a n‖^2
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hr : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hV2 : 0 < V^2 := by positivity
  change (R:ℝ) ≤ C*(N:ℝ)*G/V^2
  by_cases hshort : T ≤ (N:ℝ)
  · have hm := hMean N R T t a (by omega) (by linarith) ht hs
    have hlow : (R:ℝ)*V^2 ≤ ∑ r, ‖∑ n ∈ Finset.Ioc N (2*N), a n*(n:ℂ)^(-(Complex.I*(t r:ℂ)))‖^2 := by
      calc
        _ = ∑ r : Fin R, V^2 := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro r _
          exact pow_le_pow_left₀ hV.le (hl r) 2
    apply (le_div_iff₀ hV2).mpr
    apply hlow.trans (hm.trans ?_)
    change D*(T+(N:ℝ))*G ≤ C*(N:ℝ)*G
    apply mul_le_mul_of_nonneg_right _ hG
    have hCD : 2*D ≤ C := by dsimp [C]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hCD hn]
  · have hNT : (N:ℝ) ≤ T := le_of_not_ge hshort
    let Q := Real.sqrt (N:ℝ)*T^((1:ℝ)/6+ε)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hinterval : Finset.Icc (N+1) (2*N) = Finset.Ioc N (2*N) := by
      ext n
      simp only [Finset.mem_Icc,Finset.mem_Ioc]
      omega
    have hpoly (x : ℝ) : dirPoly N a x = ∑ n ∈ Finset.Ioc N (2*N), a n*(n:ℂ)^(-(Complex.I*(x:ℂ))) := by
      unfold dirPoly
      rw [hinterval]
      apply Finset.sum_congr rfl
      intro n _
      push_cast
      rw [neg_mul,mul_comm (x:ℂ) Complex.I]
    have hd := smooth_duality N R V a t hN hV (fun r => by rw [hpoly]; exact hl r)
    have he : dirEnergy N a = G := by unfold dirEnergy; rw [hinterval]
    rw [he] at hd
    have hrow (i : Fin R) : (∑ j, ‖gmSmoothW N (t j-t i)‖) ≤ 4*A*(N:ℝ)+(R:ℝ)*B*Q := by
      have hterms : ∀ j : Fin R, ‖gmSmoothW N (t j-t i)‖ ≤
          (A*(N:ℝ))*((1:ℝ)/(1+|t i-t j|)^2)+B*Q := by
        intro j
        have hu : |t j-t i| ≤ T := abs_le.mpr ⟨by linarith [(ht j).1,(ht i).2],by linarith [(ht j).2,(ht i).1]⟩
        have h := hW N T (t j-t i) ε hN hT hNT hu hε
        rw [abs_sub_comm (t j) (t i)] at h
        simpa [Q,mul_assoc,div_eq_mul_inv] using h
      calc
        _ ≤ ∑ j : Fin R, ((A*(N:ℝ))*((1:ℝ)/(1+|t i-t j|)^2)+B*Q) := Finset.sum_le_sum fun j _ => hterms j
        _ = (A*(N:ℝ))*(∑ j, (1:ℝ)/(1+|t i-t j|)^2)+(R:ℝ)*B*Q := by
          rw [Finset.sum_add_distrib,← Finset.mul_sum]
          simp
          <;> ring
        _ ≤ (A*(N:ℝ))*4+(R:ℝ)*B*Q := by
          exact add_le_add (mul_le_mul_of_nonneg_left (hSep hs i) (mul_nonneg hA.le hn)) le_rfl
        _ = _ := by ring
    have htotal : (∑ i,∑ j,‖gmSmoothW N (t j-t i)‖) ≤ (4*A)*(N:ℝ)*(R:ℝ)+B*(R:ℝ)^2*Q := by
      calc
        _ ≤ ∑ i : Fin R, (4*A*(N:ℝ)+(R:ℝ)*B*Q) := Finset.sum_le_sum fun i _ => hrow i
        _ = _ := by simp; ring
    have hdual := hd.trans (mul_le_mul_of_nonneg_left htotal hG)
    have hth : C*G*Q ≤ V^2 := by simpa [G,Q,Real.sqrt_eq_rpow,mul_assoc] using hthreshold
    exact HalaszAlgebra.absorb (R:ℝ) V G (N:ℝ) Q (4*A) B C hr hV hG hn hQ
      (by positivity) hB.le (by dsimp [C]; linarith) (by dsimp [C]; linarith) hdual hth
end HalaszTransfer

theorem Conjectures.Goldbach.HalaszMontgomery1971LargeValuesDiagonalBound : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (N R : ℕ) (T V : ℝ) (t : Fin R → ℝ) (a : ℕ → ℂ),
      2 ≤ N → 2 ≤ T → 0 < V →
      (∀ r : Fin R, 0 ≤ t r ∧ t r ≤ T) →
      (∀ r s : Fin R, r ≠ s → 1 ≤ |t r - t s|) →
      (∀ r : Fin R, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), a n * ((n : ℂ) ^ (-(Complex.I * (t r : ℂ))))‖) →
      let G : ℝ := ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ^ 2;
      C * G * ((N : ℝ) ^ ((1 : ℝ) / 2)) * (T ^ (((1 : ℝ) / 6) + ε)) ≤ V ^ 2 →
      (R : ℝ) ≤ C * (N : ℝ) * G / (V ^ 2)) := by
  apply HalaszTransfer.transfer
  · exact Conjectures.Goldbach.Montgomery1971DiscreteDirichletMeanValue
  · exact GMProof.lindelof_mellin_bound
  · obtain ⟨C,hC,hdecay⟩ := GMProof.lm_M_decay
    refine ⟨C,hC,?_⟩
    intro τ
    change ‖GMProof.gmHhat τ 0‖ ≤ C/(1+|τ|)^3
    rw [← GMProof.lm_M_one_add_I_eq_gmHhat]
    simpa only [Complex.ofReal_one] using hdecay 1 (by norm_num) τ
  · exact GMProof.lm_sep_inv_sq_sum_le
