import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PrimeUpper
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WeightedLevelResidues
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WindowSifting
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.EdgePrimeMass

namespace MaynardEdgeSieve

open NumberField Finset Filter MaynardSelbergUpper MaynardPrimeUpper MaynardTypeILevel
open MaynardMaximal MaynardEdgeDivisibility MaynardFullLocalIdeals
open scoped Classical

private theorem one_le_normalizing {z : ℕ} (hz : 1 ≤ z) (ρ : ℕ → ℝ)
    (hρ : ∀ p : ℕ, p.Prime → 0 < ρ p ∧ ρ p < 1) :
    1 ≤ normalizingSum ρ (primorial z) z := by
  let f := fun d : ℕ => if d ≤ z then ∏ p ∈ d.primeFactors, ρ p / (1 - ρ p) else 0
  have hf (d : ℕ) (_ : d ∈ (primorial z).divisors) : 0 ≤ f d := by
    unfold f
    split
    · apply prod_nonneg
      intro p hp
      obtain ⟨h₁,h₂⟩ := hρ p (Nat.prime_of_mem_primeFactors hp)
      exact div_nonneg h₁.le (sub_nonneg.mpr h₂.le)
    · exact le_rfl
  have h1 : 1 ∈ (primorial z).divisors := Nat.mem_divisors.mpr ⟨one_dvd _,primorial_ne_zero _⟩
  have he : f 1 = 1 := by simp [f,hz]
  exact he.ge.trans (single_le_sum hf h1)

theorem finite_approx_mass {ι : Type*} (A : Finset ι) (V : ι → ℕ) {z : ℕ} (hz : 1 ≤ z)
    (ρ : ℕ → ℝ) (hρ : ∀ p : ℕ, p.Prime → 0 < ρ p ∧ ρ p < 1)
    {B E : ℝ} (hE : 0 ≤ E)
    (hrem : ∀ d : ℕ, d ∣ primorial z → d ≤ z^2 →
      |((A.filter (fun a => d ∣ V a)).card : ℝ) - ArithmeticFunction.prodPrimeFactors ρ d * B| ≤ E) :
    ((A.filter (fun a => (primorial z).Coprime (V a))).card : ℝ) ≤
      B / normalizingSum ρ (primorial z) z + 3*(z:ℝ)^2*E := by
  have ha : |(A.card:ℝ) - B| ≤ E := by
    simpa using hrem 1 (one_dvd _) (one_le_pow₀ hz)
  have he (d : ℕ) (hd : d ∣ primorial z) (hdz : d ≤ z^2) :
      |((A.filter (fun a => d ∣ V a)).card : ℝ) -
        ArithmeticFunction.prodPrimeFactors ρ d * (A.card:ℝ)| ≤ 2*E := by
    let ν := ArithmeticFunction.prodPrimeFactors ρ d
    let U : ℝ := (A.filter (fun a => d ∣ V a)).card
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (primorial_ne_zero _) hd
    have hv : |ν| ≤ 1 := by
      rw [show ν = _ from ArithmeticFunction.prodPrimeFactors_apply (f:=ρ) hd0, abs_prod]
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro p hp
      obtain ⟨h₁,h₂⟩ := hρ p (Nat.prime_of_mem_primeFactors hp)
      exact (abs_of_pos h₁).le.trans h₂.le
    calc
      _ = |(U - ν*B) - ν*((A.card:ℝ)-B)| := by change |U-ν*(A.card:ℝ)| = _; ring_nf
      _ ≤ |U-ν*B| + |ν*((A.card:ℝ)-B)| := abs_sub _ _
      _ ≤ E + 1*E := add_le_add (hrem d hd hdz) (by
        rw [abs_mul]; exact mul_le_mul hv ha (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  let G := normalizingSum ρ (primorial z) z
  have hG : 1 ≤ G := one_le_normalizing hz ρ hρ
  have hmain : (A.card:ℝ)/G ≤ B/G+E := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact ((div_le_iff₀ (zero_lt_one.trans_le hG)).mpr
      ((abs_le.mp ha).2.trans (le_mul_of_one_le_right hE hG)))
  have hz2 : (1:ℝ) ≤ (z:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hz)
  apply (finite_form_bound A V hz ρ (fun p hp _ => hρ p hp) (by positivity : 0 ≤ 2*E) he).trans
  change (A.card:ℝ)/G + (z:ℝ)^2*(2*E) ≤ B/G + _
  linarith only [hmain, le_mul_of_one_le_left hE hz2]

theorem density_normalizer {n m θ : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℕ in atTop,
      c * Real.log (z:ℝ) ≤ normalizingSum (primeDensity n m θ) (primorial z) z := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  obtain ⟨C,hC,hE⟩ := local_product_bound hn hm hmn hθpos hθ
  let g := primeDensity n m θ
  have heuler : ∀ᶠ z : ℕ in atTop, ∏ p ∈ MaynardSelbergDenominator.primes z, (1-g p) ≤
      C / Real.log (z:ℝ) := hE
  have hg (p : ℕ) (hp : p.Prime) := primeDensity_bounds (θ:=θ) hn' hm' hmn hp
  have hK (p : ℕ) (_ : 0 ≤ p) (hp : p.Prime) := primeDensity_le_inv (θ:=θ) hn' hm hmn hp
  simpa only [denominator_eq] using MaynardSelbergDenominator.denominator_lower g
    (fun p hp => ⟨(hg p hp).1.le,(hg p hp).2⟩) hC hK heuler

noncomputable def cutoff (η : ℝ) (X : ℕ) : ℕ := ⌊(X:ℝ)^η⌋₊

theorem cutoff_log_lower {η : ℝ} (hη : 0 < η) : ∀ᶠ X : ℕ in atTop,
    η/2 * Real.log (X:ℝ) ≤ Real.log (cutoff η X:ℝ) := by
  have ht := (tendsto_rpow_atTop (half_pos hη)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with X h hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  change 2 ≤ (X:ℝ)^(η/2) at h
  have hsq : (X:ℝ)^η = ((X:ℝ)^(η/2))^2 := by rw [sq,←Real.rpow_add hx,add_halves]
  have hfl : (X:ℝ)^η < (cutoff η X:ℝ)+1 := Nat.lt_floor_add_one _
  rw [hsq] at hfl
  have hz : (X:ℝ)^(η/2) ≤ (cutoff η X:ℝ) := by nlinarith
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hx _) hz
  rwa [Real.log_rpow hx] at hl

variable {K : Type*} [Field K] [NumberField K] {m n θ : ℕ}

theorem finite_edge_bound (hn : 0<n) (hm : m≤n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) :
    ∃ C : ℝ, 0<C ∧ ∀ X z : ℕ, 1≤X → 1≤z → ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
    S ⊆ levelIdeals K m σ X (primorial z) →
      (((pairs (rootInteger hn E) b X S).filter
        (fun u => (primorial z).Coprime (value (rootInteger hn E) u))).card:ℝ) ≤
        (X:ℝ)^m * mass hn hm E S / normalizingSum (primeDensity n m θ) (primorial z) z +
          C * (z:ℝ)^(2*m+2) * (X:ℝ)^((m:ℝ)-σ/(8*m)) := by
  obtain ⟨C,hC,herr⟩ := level_error hn hm E hm2 σ hσ hσm
  refine ⟨3*C, by positivity, fun X z hX hz b S hS => ?_⟩
  let W := (z:ℝ)^(2*m) * C * (X:ℝ)^((m:ℝ) - σ/(8*m))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hs (d : ℕ) (hd : d ∣ primorial z) : S ⊆ levelIdeals K m σ X d := by
    intro I hI
    obtain ⟨h0,hcp,hN⟩ := (mem_levelIdeals K).mp (hS hI)
    exact (mem_levelIdeals K).mpr ⟨h0,hcp.coprime_dvd_left hd,hN⟩
  have hrem (d : ℕ) (hd : d ∣ primorial z) (hdz : d ≤ z^2) :
      |(((pairs (rootInteger hn E) b X S).filter (fun u => d ∣ value (rootInteger hn E) u)).card:ℝ) -
        ArithmeticFunction.prodPrimeFactors (primeDensity n m θ) d * ((X:ℝ)^m * mass hn hm E S)| ≤ W := by
    have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero _) hd)
    have hsf := (squarefree_primorial _).squarefree_of_dvd hd
    have hν : ArithmeticFunction.prodPrimeFactors (primeDensity n m θ) d =
        MaynardSquarefree.density n m θ d :=
      (MaynardSquarefree.density_prodPrimeFactors n m θ hsf).symm
    rw [hν,← mul_assoc]
    apply (herr X d hX hd0 b S (hs d hd)).trans
    have hp : (d:ℝ)^m ≤ (z:ℝ)^(2*m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdz) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hC.le) (by positivity)
  apply (finite_approx_mass _ _ hz (primeDensity n m θ)
    (fun _ hp => primeDensity_bounds hn (by omega) hm hp) hW hrem).trans_eq
  rw [pow_add]
  unfold W
  ring

noncomputable def sieveExponent (m : ℕ) (σ : ℝ) : ℝ := σ/(64*(m:ℝ)*(m+5))

theorem sieveExponent_pos (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) : 0 < sieveExponent m σ := by
  unfold sieveExponent
  positivity

theorem sieveExponent_budget (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) :
    sieveExponent m σ * (2*m+4) ≤ σ/(8*m) := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hη := sieveExponent_pos hm hσ
  calc
    _ ≤ sieveExponent m σ * (8*((m:ℝ)+5)) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = _ := by unfold sieveExponent; field_simp; norm_num

private theorem error_absorb {η σ x : ℝ} (hη : 0 < η)
    (hbudget : η*(2*(m:ℝ)+4) ≤ σ/(8*m)) (hx : 1<x) {z : ℕ} (hz : (z:ℝ) ≤ x^η) :
    (z:ℝ)^(2*m+2) * x^((m:ℝ)-σ/(8*m)) ≤ (1/η) * x^m / Real.log x * x^(-η) := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hpow : η*((2*m+2:ℕ):ℝ) + ((m:ℝ)-σ/(8*m)) ≤ (m:ℝ)-2*η := by
    push_cast
    linarith only [hbudget]
  have hscale : x^((m:ℝ)-2*η) * x^η = x^m * x^(-η) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_natCast x m, ← Real.rpow_add hx0]
    congr 1
    ring
  calc
    _ ≤ (x^η)^(2*m+2) * x^((m:ℝ)-σ/(8*m)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _) (by positivity)
    _ ≤ x^((m:ℝ)-2*η) := by
      rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le hpow
    _ = x^((m:ℝ)-2*η) * Real.log x / Real.log x := (mul_div_cancel_right₀ _ hl.ne').symm
    _ ≤ x^((m:ℝ)-2*η) * (x^η/η) / Real.log x := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx0.le hη) (by positivity)) hl.le
    _ = _ := by rw [← mul_div_assoc, hscale]; ring

theorem edge_sieve_bound_of_budget (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (η : ℝ) (hη : 0 < η)
    (hbudget : η*(2*(m:ℝ)+4) ≤ σ/(8*m)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
      S ⊆ levelIdeals K m σ X (primorial (cutoff η X)) →
      (((pairs (rootInteger hn E) b X S).filter
        (fun u => (primorial (cutoff η X)).Coprime (value (rootInteger hn E) u))).card:ℝ) ≤
        C * (X:ℝ)^m / Real.log (X:ℝ) * (mass hn hm E S + (X:ℝ)^(-η)) := by
  obtain ⟨A,hA,hfinite⟩ := finite_edge_bound hn hm E hm2 σ hσ hσm
  obtain ⟨c,hc,hden⟩ := density_normalizer (hm2.trans hm) hm2 hm hθpos hθ
  obtain ⟨T,hT⟩ := eventually_atTop.mp hden
  let a := c * (η/2)
  have ha : 0 < a := mul_pos hc (half_pos hη)
  let C := max (1/a) (A/η)
  have hmainC : 1/a ≤ C := le_max_left _ _
  have herrC : A/η ≤ C := le_max_right _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hmainC,?_⟩
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (T:ℝ),cutoff_log_lower hη,eventually_ge_atTop (2:ℕ)]
    with X hcut hlog hX b S hS
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1<X)
  have hl := Real.log_pos hx
  let z := cutoff η X
  have hz1 : 1 ≤ z := Nat.le_floor (by simpa using Real.one_le_rpow hx.le hη.le)
  have hz : (z:ℝ) ≤ (X:ℝ)^η := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let G := normalizingSum (primeDensity n m θ) (primorial z) z
  have hG : a * Real.log (X:ℝ) ≤ G := by
    rw [show a = c*(η/2) from rfl, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlog hc.le).trans (hT z (Nat.le_floor hcut))
  have hmass := mass_nonneg hn hm E S
  have hmain : (X:ℝ)^m * mass hn hm E S / G ≤
      C * (X:ℝ)^m / Real.log (X:ℝ) * mass hn hm E S := by
    calc
      _ ≤ (X:ℝ)^m * mass hn hm E S / (a * Real.log (X:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hl) hG
      _ = (1/a) * ((X:ℝ)^m / Real.log (X:ℝ) * mass hn hm E S) := by ring
      _ ≤ C * ((X:ℝ)^m / Real.log (X:ℝ) * mass hn hm E S) :=
        mul_le_mul_of_nonneg_right hmainC (by positivity)
      _ = _ := by ring
  have herr : A * (z:ℝ)^(2*m+2) * (X:ℝ)^((m:ℝ)-σ/(8*m)) ≤
      C * (X:ℝ)^m / Real.log (X:ℝ) * (X:ℝ)^(-η) := by
    rw [mul_assoc]
    calc
      _ ≤ A * ((1/η) * (X:ℝ)^m / Real.log (X:ℝ) * (X:ℝ)^(-η)) :=
        mul_le_mul_of_nonneg_left (error_absorb hη hbudget hx hz) hA.le
      _ = A/η * ((X:ℝ)^m / Real.log (X:ℝ) * (X:ℝ)^(-η)) := by ring
      _ ≤ C * ((X:ℝ)^m / Real.log (X:ℝ) * (X:ℝ)^(-η)) :=
        mul_le_mul_of_nonneg_right herrC (by positivity)
      _ = _ := by ring
  rw [mul_add]
  exact (hfinite X z (by omega) hz1 b S hS).trans (add_le_add hmain herr)

theorem edge_sieve_bound (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
      S ⊆ levelIdeals K m σ X (primorial (cutoff (sieveExponent m σ) X)) →
      (((pairs (rootInteger hn E) b X S).filter
        (fun u => (primorial (cutoff (sieveExponent m σ) X)).Coprime (value (rootInteger hn E) u))).card:ℝ) ≤
        C * (X:ℝ)^m / Real.log (X:ℝ) * (mass hn hm E S + (X:ℝ)^(-sieveExponent m σ)) :=
  edge_sieve_bound_of_budget hn hm E hm2 hθpos hθ σ hσ hσm (sieveExponent m σ)
    (sieveExponent_pos (by omega) hσ) (sieveExponent_budget (by omega) hσ)

end MaynardEdgeSieve

namespace MaynardCell

open NumberField Finset MaynardMaximal MaynardMacroPartition MaynardGenerator MaynardPureNorm
open MaynardFullLocalIdeals IncompleteNormTypeI MaynardEdgeDivisibility MaynardRoughNorm
open MaynardCoefficientMinima MaynardIdealTypeI MaynardHarman
open scoped Classical

variable {n k θ m M H z : ℕ}

def cellCoordinates (b : Fin m → Fin M) (u : Fin m → Fin H) (i : Fin m) : ℤ :=
  blockOffset H b i + (((u i).val+1:ℕ):ℤ)

theorem cellCoordinates_injective (b : Fin m → Fin M) :
    Function.Injective (cellCoordinates (H:=H) b) := by
  intro u v h
  funext i
  apply Fin.ext
  have he := congrFun h i
  unfold cellCoordinates at he
  omega

theorem cellCoordinates_mem (b : Fin m → Fin M) (u : Fin m → Fin H) :
    cellCoordinates b u ∈ coeffBox (fun i => blockOffset H b i + 1) H := by
  apply mem_coeffBox.mpr
  intro i
  unfold cellCoordinates
  have := (u i).isLt
  omega

theorem cellCoordinates_image (b : Fin m → Fin M) (H : ℕ) :
    (univ : Finset (Fin m → Fin H)).image (cellCoordinates b) =
      coeffBox (fun i => blockOffset H b i + 1) H := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr (fun u _ => cellCoordinates_mem b u)
  · rw [card_image_of_injective _ (cellCoordinates_injective b),card_coeffBox]
    simp

section NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem cell_eval_eq_generator (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) :
    evalCoeffs (n-k) (rootInteger hn e) (cellCoordinates b u) =
      integralGenerator hn e (joinBlocks (n-k) M H (b,u)) := by
  rw [← coeffMap_eq_evalCoeffs hn (Nat.sub_le n k) e, coeffMap_eq_embedVector,
    MaynardAverageAlgebra.embedVector,Module.Basis.equivFun_symm_apply,integralGenerator,boxGenerator]
  apply congrArg (orderToIntegers hn e)
  simp only [element,MaynardPureNorm.basis_apply]
  apply sum_congr rfl
  intro i _
  have he : padHom (n-k) n (cellCoordinates b u) i =
      boxCoeff (joinBlocks (n-k) M H (b,u)) i.val := by
    by_cases hi : i.val < n-k
    · simpa [padHom,boxCoeff,hi,cellCoordinates] using (joinBlocks_coeff b u ⟨i.val,hi⟩).symm
    · simp [padHom,boxCoeff,hi]
  rw [he]

theorem cellIdeal_eq_span (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) :
    cellIdeal hn e b u =
      Ideal.span {evalCoeffs (n-k) (rootInteger hn e) (cellCoordinates b u)} := by
  rw [cell_eval_eq_generator,cellIdeal]

theorem value_eq_cellIdeal_norm (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (u : Fin (n-k) → Fin H) (P : Ideal (𝓞 K)) :
    value (rootInteger hn e) (cellCoordinates b u,P) = (cellIdeal hn e b u).absNorm := by
  rw [value_eq_absNorm,cellIdeal_eq_span]

theorem rough_coprime_primorial {I : Ideal (𝓞 K)} (hr : rough (z ^ Module.finrank ℚ K) I) :
    (primorial z).Coprime I.absNorm := by
  by_contra h
  obtain ⟨p,hp,hpz,hpI⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨P,hmax,hover,hdiv⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpI
  have hpP : (p : 𝓞 K) ∈ P := by
    have hmem : (p:ℤ) ∈ P.under ℤ := by rw [hover]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hmem
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
  rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank] at hd
  have hle := (Nat.le_of_dvd (pow_pos hp.pos _) hd).trans
    (Nat.pow_le_pow_left (hp.dvd_primorial_iff.mp hpz) _)
  exact (hr P hmax.isPrime hdiv).not_ge hle

noncomputable def edgePoints (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H z : ℕ) (S : Finset (Ideal (𝓞 K))) :
    Finset (Fin (n-k) → Fin H) :=
  univ.filter fun u => (∃ P ∈ S, P ∣ cellIdeal hn e b u) ∧ rough (z^n) (cellIdeal hn e b u)

theorem edgePoints_card_le (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H z : ℕ) (S : Finset (Ideal (𝓞 K))) :
    (edgePoints hn e b H z S).card ≤
      ((pairs (rootInteger hn e) (fun i => blockOffset H b i + 1) H S).filter
        (fun u => (primorial z).Coprime (value (rootInteger hn e) u))).card := by
  classical
  let T := (pairs (rootInteger hn e) (fun i => blockOffset H b i + 1) H S).filter
    (fun u => (primorial z).Coprime (value (rootInteger hn e) u))
  have he : Module.finrank ℚ K = n := e.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  rw [←card_image_of_injective _ (cellCoordinates_injective b (H:=H))]
  apply le_trans _ (card_image_le (s:=T) (f:=Prod.fst))
  apply card_le_card
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨P,hP,hdiv⟩,hr⟩ := (mem_filter.mp hu).2
  refine mem_image.mpr ⟨(cellCoordinates b u,P),mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · rw [mem_pairs_dvd,← cellIdeal_eq_span]
    exact ⟨cellCoordinates_mem b u,hP,hdiv⟩
  · rw [value_eq_cellIdeal_norm]
    exact rough_coprime_primorial (by rw [he]; exact hr)

end NumberField


variable {K : Type} [Field K] [NumberField K]

private theorem least_factor_rough {I : Ideal (𝓞 K)} {d : ℕ}
    (hd : LeastFactor d (idealNormFactors I)) {t : ℕ} (ht : t < d) (hI : I ≠ ⊥) :
    rough t I := by
  intro P hP hdiv
  have hP0 : P ≠ ⊥ := ne_zero_of_dvd_ne_zero hI hdiv
  exact ht.trans_le (hd.2 P.absNorm ((mem_idealNormFactors hI).mpr ⟨P,hP0,hP,hdiv,rfl⟩))

theorem sump_multiplicity_eq (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (H : ℕ) (W : Finset (Ideal (𝓞 K))) (l u : ℝ) :
    sump W idealNormFactors (exponent H) l u (multiplicity hn e b H) =
      ((univ.filter (fun x : Fin (n-k) → Fin H =>
        cellIdeal hn e b x ∈ (band W idealNormFactors (exponent H) l u).biUnion
          (fiber W idealNormFactors))).card:ℝ) := by
  classical
  have hdis : (↑(band W idealNormFactors (exponent H) l u) : Set ℕ).PairwiseDisjoint
      (fiber W idealNormFactors) := by
    intro p _ q _ hpq
    apply disjoint_left.mpr
    intro I hI hJ
    exact hpq (leastFactor_unique ((@mem_filter _ _ _ _ _).mp hI).2
      ((@mem_filter _ _ _ _ _).mp hJ).2)
  unfold sump multiplicity
  rw [←sum_biUnion hdis,←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]

theorem sump_multiplicity_le_points (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (hH : 1 < H) (W S : Finset (Ideal (𝓞 K))) (l u : ℝ) (z : ℕ)
    (hz : ((z^n:ℕ):ℝ) ≤ (H:ℝ)^l)
    (hS : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → (H:ℝ)^l < P.absNorm →
      (P.absNorm:ℝ) ≤ (H:ℝ)^u → P ∈ S) :
    sump W idealNormFactors (exponent H) l u (multiplicity hn e b H) ≤
      ((edgePoints hn e b H z S).card : ℝ) := by
  classical
  have hHr : 1 < (H:ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hHr
  have hL := Real.log_pos hHr
  rw [sump_multiplicity_eq]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  let I := cellIdeal hn e b x
  obtain ⟨d,hdb,hI⟩ := mem_biUnion.mp (mem_filter.mp hx).2
  obtain ⟨hl,hu⟩ := (mem_filter.mp hdb).2
  have hd : LeastFactor d (idealNormFactors I) := ((@mem_filter _ _ _ _ _).mp hI).2
  have hI0 : I ≠ ⊥ := by
    intro he
    have hmem := hd.1
    rw [show I = 0 from he,idealNormFactors,UniqueFactorizationMonoid.normalizedFactors_zero] at hmem
    simp at hmem
  obtain ⟨P,hP0,hP,hPI,hPd⟩ := (mem_idealNormFactors hI0).mp hd.1
  have hdp : 0 < (d:ℝ) := by
    rw [←hPd]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP0))
  have hlow : (H:ℝ)^l < d := by
    rw [← Real.log_lt_log_iff (by positivity) hdp, Real.log_rpow hH0]
    exact (lt_div_iff₀ hL).mp hl
  have hhigh : (d:ℝ) ≤ (H:ℝ)^u := by
    rw [← Real.log_le_log_iff hdp (by positivity), Real.log_rpow hH0]
    exact (div_le_iff₀ hL).mp hu
  have hPS := hS P hP0 hP (by rwa [hPd]) (by rwa [hPd])
  have ht : z^n < d := Nat.cast_lt.mp (hz.trans_lt hlow)
  exact mem_filter.mpr ⟨mem_univ _,⟨P,hPS,hPI⟩,least_factor_rough hd ht hI0⟩

theorem sump_multiplicity_le_pairs (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin (n-k) → Fin M) (hH : 1 < H) (W S : Finset (Ideal (𝓞 K))) (l u : ℝ) (z : ℕ)
    (hz : ((z^n:ℕ):ℝ) ≤ (H:ℝ)^l)
    (hS : ∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → (H:ℝ)^l < P.absNorm →
      (P.absNorm:ℝ) ≤ (H:ℝ)^u → P ∈ S) :
    sump W idealNormFactors (exponent H) l u (multiplicity hn e b H) ≤
      (((pairs (rootInteger hn e) (fun i => blockOffset H b i + 1) H S).filter
        (fun x => (primorial z).Coprime (value (rootInteger hn e) x))).card:ℝ) :=
  (sump_multiplicity_le_points hn e b hH W S l u z hz hS).trans
    (Nat.cast_le.mpr (edgePoints_card_le hn e b H z S))

end MaynardCell

namespace MaynardCell

open NumberField Finset Filter MaynardMaximal MaynardPureNorm MaynardHarman MaynardRoughNorm
open MaynardMacroPartition MaynardTypeILevel MaynardFullLocalIdeals MaynardEdgeDivisibility
open MaynardEdgeSieve MaynardEdgeMass
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K] {n k θ H z : ℕ} {lo hi : ℝ}

theorem edge_prime_mem_level (hn : 0 < n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hH : 1 < H) (hz : ((z^n:ℕ):ℝ) ≤ (H:ℝ)^lo)
    (hhi : hi ≤ ((n-k:ℕ):ℝ) - 1/2) {P : Ideal (𝓞 K)}
    (hp : MaynardEdgeMass.inBand lo hi H P) :
    P ∈ levelIdeals K (n-k) (1/2) H (primorial z) := by
  obtain ⟨hp0,hprime,hlo,hup⟩ := hp
  have he : Module.finrank ℚ K = n := e.toLinearEquiv.finrank_eq.symm.trans (radical_finrank hn θ)
  have hlarge : z^n < P.absNorm := Nat.cast_lt.mp (hz.trans_lt hlo)
  have hr : rough (z ^ Module.finrank ℚ K) P := by
    intro Q hQ hQP
    have hQ0 : Q ≠ ⊥ := ne_zero_of_dvd_ne_zero hp0 hQP
    have hQ' := (Ideal.prime_of_isPrime hQ0 hQ).irreducible
    have hp' := (Ideal.prime_of_isPrime hp0 hprime).irreducible
    have hqP : Q = P := associated_iff_eq.mp (hQ'.associated_of_dvd hp' hQP)
    rwa [he,hqP]
  have hx : (1:ℝ) ≤ H := by exact_mod_cast hH.le
  exact (mem_levelIdeals K).mpr ⟨hp0,rough_coprime_primorial hr,
    hup.trans (Real.rpow_le_rpow_of_exponent_le hx hhi)⟩

private theorem edge_cutoff (hk : 1 ≤ k) (hn : 4*k ≤ n) :
    ∃ α : ℝ, 0 < α ∧ α*(2*((n-k:ℕ):ℝ)+4) ≤ (1/2)/(8*((n-k:ℕ):ℝ)) ∧
      ∀ H : ℕ, 1 < H → ((cutoff α H ^ n:ℕ):ℝ) ≤ (H:ℝ)^((k:ℝ)/2) := by
  let m := n-k
  let α := min (sieveExponent m (1/2)) (((k:ℝ)/2)/n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0<k from hk)
  have hm : 0 < m := by unfold m; omega
  have hσ : (0:ℝ)<1/2 := by norm_num
  have hα : 0 < α := lt_min (sieveExponent_pos hm hσ) (by positivity)
  refine ⟨α,hα,?_,fun H hH => ?_⟩
  · apply le_trans _ (sieveExponent_budget hm hσ)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · have hx : 1 < (H:ℝ) := by exact_mod_cast hH
    have hcut : (cutoff α H:ℝ) ≤ (H:ℝ)^α := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hαn : α*(n:ℝ) ≤ (k:ℝ)/2 := (le_div_iff₀ hn').mp (min_le_right _ _)
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hcut n).trans
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le hx.le hαn

theorem sump_multiplicity_bound (hk : 1 ≤ k) (hn : 4*k ≤ n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi η : ℝ, (k:ℝ)/2 ≤ lo → lo < hi →
      hi ≤ ((n-k:ℕ):ℝ)-1/2 → 0 < η →
      ∀ᶠ H : ℕ in atTop, ∀ (M : ℕ) (b : Fin (n-k) → Fin M) (W : Finset (Ideal (𝓞 K))),
        sump W idealNormFactors (exponent H) lo hi (multiplicity (by omega : 0<n) e b H) ≤
          C*(Real.log (hi/lo)+η)*(H:ℝ)^(n-k)/Real.log (H:ℝ) := by
  classical
  have hn0 : 0<n := by omega
  have hm : 2 ≤ n-k := by omega
  have hσm : (1/2:ℝ) < ((n-k:ℕ):ℝ) := by exact lt_of_lt_of_le (by norm_num : (1/2:ℝ)<2) (by exact_mod_cast hm)
  obtain ⟨α,hα,hbudget,hcut⟩ := edge_cutoff hk hn
  obtain ⟨A,hA,hsieve⟩ := edge_sieve_bound_of_budget hn0 (Nat.sub_le n k) e hm hθpos hθ
    (1/2) (by norm_num) hσm α hα hbudget
  let d := (Module.finrank ℚ K:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨A*(d+1), by positivity, fun lo hi η hlo hlt hhi hη => ?_⟩
  have hlo0 : 0 < lo := lt_of_lt_of_le (half_pos (by exact_mod_cast (show 0<k from hk))) hlo
  have hL : 0 ≤ Real.log (hi/lo) := Real.log_nonneg ((one_le_div hlo0).mpr hlt.le)
  have ht := (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hsieve,coefficient_edge_mass hn0 (Nat.sub_le n k) e hm hθpos hlo0 hlt hη,
    ht.eventually_lt_const hη,eventually_gt_atTop (1:ℕ)] with H hs hmass hsmall hH
  intro M b W
  have hx : 1 < (H:ℝ) := by exact_mod_cast hH
  have hlog := Real.log_pos hx
  let z := cutoff α H
  let S := bandPrimes K H lo hi
  have hz : ((z^n:ℕ):ℝ) ≤ (H:ℝ)^lo := (hcut H hH).trans (Real.rpow_le_rpow_of_exponent_le hx.le hlo)
  have hlevel : S ⊆ levelIdeals K (n-k) (1/2) H (primorial z) :=
    fun P hp => edge_prime_mem_level hn0 e hH hz hhi ((mem_bandPrimes K H lo hi P).mp hp)
  have hS (P : Ideal (𝓞 K)) (h₀ : P ≠ ⊥) (hp : P.IsPrime) (hl : (H:ℝ)^lo < P.absNorm)
      (hu : (P.absNorm:ℝ) ≤ (H:ℝ)^hi) : P ∈ S :=
    (mem_bandPrimes K H lo hi P).mpr ⟨h₀,hp,hl,hu⟩
  have hM : mass hn0 (Nat.sub_le n k) e S ≤ d*(Real.log (hi/lo)+η) :=
    hmass S (fun P hp => (mem_bandPrimes K H lo hi P).mp hp)
  have hb : mass hn0 (Nat.sub_le n k) e S + (H:ℝ)^(-α) ≤ (d+1)*(Real.log (hi/lo)+η) := by
    change (H:ℝ)^(-α) < η at hsmall
    rw [add_mul,one_mul]
    exact add_le_add hM (hsmall.le.trans (le_add_of_nonneg_left hL))
  apply (sump_multiplicity_le_pairs hn0 e b hH W S lo hi z hz hS).trans
  apply (hs (fun i => blockOffset H b i + 1) S hlevel).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A*(H:ℝ)^(n-k)/Real.log H)).trans_eq
  ring

theorem cell_edge_bound (hk : 1 ≤ k) (hn : 4*k ≤ n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hθpos : 0 < θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi η : ℝ, (k:ℝ)/2 ≤ lo → lo < hi →
      hi ≤ ((n-k:ℕ):ℝ)-1/2 → 0 < η →
      ∀ᶠ H : ℕ in atTop, ∀ (M : ℕ) (b : Fin (n-k) → Fin M) (a c : ℝ),
        sump (MaynardComparison.window K n a c H) idealNormFactors (exponent H) lo hi
          (multiplicity (by omega : 0<n) e b H) ≤
          C*(Real.log (hi/lo)+η)*(H:ℝ)^(n-k)/Real.log (H:ℝ) := by
  obtain ⟨C,hC,h⟩ := sump_multiplicity_bound hk hn e hθpos hθ
  refine ⟨C,hC,fun lo hi η hlo hlt hhi hη => ?_⟩
  filter_upwards [h lo hi η hlo hlt hhi hη] with H hH
  exact fun M b a c => hH M b (MaynardComparison.window K n a c H)

private theorem log_width (hk : 1 ≤ (k:ℝ)) {ε : ℝ} (he : 0 < ε)
    (hl : (k:ℝ)/2 ≤ lo) (hlt : lo < hi) (hw : hi - lo ≤ 5*k*ε) :
    Real.log (hi/lo) ≤ 10*ε := by
  have hl' : 0 < lo := by linarith
  apply (Real.log_le_sub_one_of_pos (div_pos (hl'.trans hlt) hl')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hl']
  linarith only [hw, mul_le_mul_of_nonneg_right hl he.le]

theorem critical_band_parameters (hk : 1 ≤ k) {ε : ℝ} (hε : buffer (4*k) ε) :
    let l := lowerCut (4*k) k ε
    let m := (k:ℝ)+ε
    let t := (2:ℝ)*k-ε
    let u := upperCut (4*k) ε
    let bound := fun x y : ℝ => (k:ℝ)/2 ≤ x ∧ x < y ∧
      y ≤ ((4*k-k:ℕ):ℝ) - 1/2 ∧ Real.log (y/x) ≤ 10*ε
    bound l m ∧ bound t u := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsmall := hε.2
  push_cast at hsmall
  have hkε : 0 < (k:ℝ)*ε := mul_pos (zero_lt_one.trans_le hk') hε.1
  have hmin : (k:ℝ)/2 ≤ lowerCut (4*k) k ε := by
    unfold lowerCut
    push_cast
    linarith
  have hmax : upperCut (4*k) ε ≤ ((4*k-k:ℕ):ℝ) - 1/2 := by
    unfold upperCut
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith [hε.1]
  obtain ⟨h₁,h₂,h₃,hlo,hhi⟩ := critical_edges hk hε
  have hleft : lowerCut (4*k) k ε < (k:ℝ)+ε := by linarith [hε.1]
  have hright : (2:ℝ)*k-ε < upperCut (4*k) ε := by linarith [hε.1]
  have hmin' := hmin.trans (h₁.trans h₂)
  have hmax' := h₂.trans (h₃.trans hmax)
  refine ⟨⟨hmin,hleft,hmax',log_width hk' hε.1 hmin hleft ?_⟩,
    ⟨hmin',hright,hmax,log_width hk' hε.1 hmin' hright ?_⟩⟩
  · linarith only [hlo,mul_le_mul_of_nonneg_right hk' hε.1.le]
  · linarith only [hhi,mul_le_mul_of_nonneg_right hk' hε.1.le]

end MaynardCell

namespace MaynardCell

open NumberField Finset Filter MaynardHarman MaynardStatement MaynardFrozenSeries
open MaynardComparison MaynardMaximal
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c : ℝ}

private theorem band_triangle (A : Finset (Ideal (𝓞 K))) (H lo hi : ℝ)
    (w : Ideal (𝓞 K) → ℝ) (hw : ∀ I, 0 ≤ w I) (d : ℝ) :
    bandSum A H lo hi (fun I => |w I - d|) ≤
      bandSum A H lo hi w + |d| * bandSum A H lo hi (fun _ => 1) := by
  unfold bandSum sump
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun I _ => ?_
  simpa only [abs_of_nonneg (hw I), mul_one] using abs_sub (w I) d

private theorem scaled_window_bound {α d C L x y B logH U : ℝ}
    (hd : 0<d) (hC : 0<C) (hL : 0<L) (hx : 0<x) (hy : 0<y)
    (hlog : 0<logH) (hB : d ≤ B/y) (hu : U ≤ C*L*y/logH) :
    |α*x/B| * U ≤ (|α|/d*C) * L * x / logH := by
  have hh := (le_div_iff₀ hy).mp hB
  have hb := (mul_pos hd hy).trans_le hh
  rw [abs_div,abs_mul,abs_of_pos hx,abs_of_pos hb]
  calc
    _ ≤ |α| * x/B * (C*L*y/logH) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ |α| * x/(d*y) * (C*L*y/logH) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
        (by positivity)
    _ = _ := by field_simp

theorem absolute_band_bound (hk : 1 ≤ k) (hn : 4*k ≤ n) (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (ha : 0<a) (hac : a<c) :
    ∃ C : ℝ, 0 < C ∧ ∀ lo hi η : ℝ, (k:ℝ)/2 ≤ lo → lo < hi →
      hi ≤ ((n-k:ℕ):ℝ)-1/2 → 0 < η →
      ∀ᶠ H : ℕ in atTop, ∀ (M : ℕ) (b : Fin (n-k) → Fin M),
        bandSum (window K n a c H) H lo hi
          (fun I => |discrepancy (by omega) e b a c H I|) ≤
            C*(Real.log (hi/lo)+η)*scale (n-k) H := by
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hnr : 1 ≤ n := by omega
  obtain ⟨A,hA,ha'⟩ := cell_edge_bound hk hn e hθpos hθ
  obtain ⟨D,hD,hd'⟩ := MaynardEdgeMass.window_sump_upper K n a (ha.trans hac) (half_pos hkr)
  let α := singularRatio K n θ (n-k)
  let d := dedekindZeta_residue K * (c-a) / 2
  have hd : 0 < d := half_pos (mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac))
  have hlim := (window_limit K hnr ha hac).eventually_const_lt
    (half_lt_self (mul_pos (dedekindZeta_residue_pos K) (sub_pos.mpr hac)))
  refine ⟨A + |α|/d*D, by positivity, fun lo hi η hlo hlt hhi hη => ?_⟩
  have hl := (half_pos hkr).trans_le hlo
  have hL : 0 < Real.log (hi/lo)+η := by
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg ((one_le_div hl).mpr hlt.le)) hη
  have hi' : hi ≤ (n:ℝ) - 2*((k:ℝ)/2) := by
    rw [Nat.cast_sub (by omega : k≤n)] at hhi
    linarith
  filter_upwards [ha' lo hi η hlo hlt hhi hη, hd' hlo hlt hi' hη, hlim,
    eventually_gt_atTop (1:ℕ)] with H hcell hwindow hcount hH
  intro M b
  have hx : (0:ℝ) < H := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_pos (show 1 < (H:ℝ) by exact_mod_cast hH)
  have hsc := scaled_window_bound (α:=α) hd hD hL (pow_pos hx (n-k)) (pow_pos hx n)
    hlog hcount.le hwindow
  have hm (I : Ideal (𝓞 K)) : 0 ≤ multiplicity (by omega) e b H I := Nat.cast_nonneg _
  refine (band_triangle (window K n a c H) H lo hi _ hm _).trans ?_
  refine (add_le_add (hcell M b a c) hsc).trans_eq ?_
  rw [scale]
  ring

theorem critical_edge_control (hk : 1 ≤ k) (e : RationalOrder (4*k) θ ≃ₐ[ℚ] K)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (ha : 0<a) (hac : a<c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, buffer (4*k) ε →
      ∀ᶠ H : ℕ in atTop, ∀ (M : ℕ) (b : Fin (4*k-k) → Fin M),
        let v := discrepancy (by omega) e b a c H
        let A := window K (4*k) a c H
        bandSum A H (lowerCut (4*k) k ε) ((k:ℝ)+ε) (fun I => |v I|) +
          bandSum A H (2*k-ε) (upperCut (4*k) ε) (fun I => |v I|) ≤
          C*ε*scale (4*k-k) H := by
  obtain ⟨C,hC,h⟩ := absolute_band_bound hk le_rfl e hθpos hθ ha hac
  refine ⟨22*C, by positivity, fun ε hε => ?_⟩
  obtain ⟨⟨hl₁,hl₂,hl₃,hl₄⟩, ⟨hu₁,hu₂,hu₃,hu₄⟩⟩ := critical_band_parameters hk hε
  filter_upwards [h _ _ ε hl₁ hl₂ hl₃ hε.1, h _ _ ε hu₁ hu₂ hu₃ hε.1,
    eventually_gt_atTop (1:ℕ)] with H hlo hhi hH
  intro M b v A
  have hs : 0 ≤ scale (4*k-k) H :=
    div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hH.le))
  refine (add_le_add (hlo M b) (hhi M b)).trans ?_
  rw [← add_mul, ← mul_add]
  apply mul_le_mul_of_nonneg_right _ hs
  rw [mul_comm 22, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hl₄,hu₄]) hC.le

end MaynardCell

namespace MaynardCell

open NumberField Filter Finset MaynardHarman MaynardComparison MaynardStatement
open MaynardMaximal MaynardPureNorm MaynardLocalization MaynardFrozenSeries
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {n k θ M : ℕ} {a c : ℝ}

def initialSiftEstimate (K : Type) [Field K] [NumberField K] (n k : ℕ)
    (a c : ℝ) (w : ℕ → Ideal (𝓞 K) → ℝ) : Prop :=
  ∀ ε : ℝ, buffer n ε →
    Tendsto (fun H : ℕ => lowSum (window K n a c H) n k ε H (w H) / scale (n-k) H)
      atTop (𝓝 0)

def typeIIBandEstimate (K : Type) [Field K] [NumberField K] (n k : ℕ)
    (a c : ℝ) (w : ℕ → Ideal (𝓞 K) → ℝ) : Prop :=
  ∀ ε : ℝ, buffer n ε → ∀ lo hi : ℝ, (k:ℝ)+ε ≤ lo → lo < hi → hi ≤ (n:ℝ)-2*k-ε →
    lowerCut n k ε ≤ lo → hi ≤ upperCut n ε →
    Tendsto (fun H : ℕ => bandSum (window K n a c H) H lo hi (w H) / scale (n-k) H)
      atTop (𝓝 0)

private theorem band_empty (A : Finset (Ideal (𝓞 K))) (X lo hi : ℝ) (h : hi ≤ lo)
    (v : Ideal (𝓞 K) → ℝ) : bandSum A X lo hi v = 0 := by
  have hb : band A idealNormFactors (exponent X) lo hi = ∅ := by
    exact filter_eq_empty_iff.mpr fun _ _ hh => (not_lt_of_ge h) (hh.1.trans_le hh.2)
  rw [bandSum,sump,hb,sum_empty]

theorem strict_comparison (hk : 1 ≤ k) (hn : 4*k < n) (ha : 0<a) (hac : a<c)
    (w : ℕ → Ideal (𝓞 K) → ℝ)
    (hlo : initialSiftEstimate K n k a c w) (hmid : typeIIBandEstimate K n k a c w) :
    Tendsto (fun H : ℕ => (∑ I ∈ roughWindow K n a c H, w H I) / scale (n-k) H)
      atTop (𝓝 0) := by
  obtain ⟨ε,hε⟩ := positive_buffer n
  have hband : Tendsto (fun H : ℕ => bandSum (window K n a c H) H
      (lowerCut n k ε) (terminal n k ε) (w H) / scale (n-k) H) atTop (𝓝 0) := by
    rcases le_or_gt (upperCut n ε) (lowerCut n k ε) with h | h
    · have ht : terminal n k ε = lowerCut n k ε := max_eq_left h
      simp only [ht, band_empty _ _ _ _ le_rfl, zero_div]
      exact tendsto_const_nhds
    · rw [show terminal n k ε = upperCut n ε from max_eq_right h.le]
      have hgap : (4:ℝ)*k+1 ≤ n := by exact_mod_cast hn
      obtain ⟨he,hsmall⟩ := hε
      have hl : (k:ℝ)+ε ≤ lowerCut n k ε := by
        unfold lowerCut
        nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he.le]
      have hu : upperCut n ε ≤ (n:ℝ)-2*k-ε := by unfold upperCut; nlinarith
      exact hmid ε ⟨he,hsmall⟩ _ _ hl h hu le_rfl le_rfl
  have h := (hlo ε hε).sub hband
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [window_buchstab K hk hn.le hε ha hac] with H hh
  rw [hh, sub_div]

private theorem choose_buffer {C η : ℝ} (hC : 0<C) (hη : 0<η) (n : ℕ) :
    ∃ ε : ℝ, buffer n ε ∧ C*ε < η/2 := by
  obtain ⟨u,hu,hl⟩ := positive_buffer n
  let ε := min u (η/4/C)
  have he : 0 < ε := lt_min hu (by positivity)
  have h : C*ε ≤ η/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right ..)
  exact ⟨ε,⟨he,(mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans hl⟩,by linarith⟩

theorem critical_comparison (hk : 1 ≤ k) (e : RationalOrder (4*k) θ ≃ₐ[ℚ] K)
    (hθpos : 0<θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (ha : 0<a) (hac : a<c)
    (b : Fin (4*k-k) → Fin M)
    (hlo : initialSiftEstimate K (4*k) k a c (discrepancy (by omega) e b a c))
    (hmid : typeIIBandEstimate K (4*k) k a c (discrepancy (by omega) e b a c)) :
    Tendsto (fun H : ℕ =>
      (∑ I ∈ roughWindow K (4*k) a c H, discrepancy (by omega) e b a c H I) / scale (4*k-k) H)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := critical_edge_control hk e hθpos hθ ha hac
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨ε,hε,hsmall⟩ := choose_buffer hC hη (4*k)
  obtain ⟨hl,_,hu,_,_⟩ := critical_edges hk hε
  have hgap : (k:ℝ)+ε < 2*k-ε := by
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h := hε.2
    push_cast at h
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) hε.1.le]
  have hm := hmid ε hε _ _ le_rfl hgap (by push_cast; linarith) hl hu
  have hq : 0<η/4 := by positivity
  filter_upwards [critical_window_bound K hk hε ha hac, hbound ε hε,
    Metric.tendsto_nhds.mp (hlo ε hε) _ hq, Metric.tendsto_nhds.mp hm _ hq,
    eventually_gt_atTop (1:ℕ)] with H hwin hedge h₁ h₂ hH
  have hscale : 0 < scale (4*k-k) H :=
    div_pos (by positivity) (Real.log_pos (by exact_mod_cast hH))
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hscale,div_lt_iff₀ hscale] at h₁ h₂ ⊢
  refine lt_of_le_of_lt (hwin (discrepancy (by omega) e b a c H)) ?_
  have h₃ := (hedge M b).trans_lt (mul_lt_mul_of_pos_right hsmall hscale)
  linarith only [h₁,h₂,h₃]

theorem positive_limit_of_sieve_estimates (hk : 1 ≤ k) (hn : 4*k ≤ n)
    (hθ2 : 2 ≤ θ) (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (e : RationalOrder n θ ≃ₐ[ℚ] K)
    (hinput : ∀ M, 0<M → ∀ b ∈ positiveBoxes n k θ M, ∀ a c, 0<a → a<c →
      inBand (n:=n) (k:=k) θ b a c →
      let w := discrepancy (by omega) e b a c
      initialSiftEstimate K n k a c w ∧ typeIIBandEstimate K n k a c w) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (normalized n k θ) atTop (𝓝 L) := by
  have hn0 : 0<n := by omega
  have hc : 0 < singularRatio K n θ (n-k) / dedekindZeta_residue K / (n:ℝ) := by
    have hs := (singular_ratio_convergence K (by omega) (by omega) (Nat.sub_le n k)
      (by omega : 0<θ) hθ e).2.2.1
    exact div_pos (div_pos hs (dedekindZeta_residue_pos K)) (Nat.cast_pos.mpr hn0)
  refine positive_limit_of_common_local hk hn hθ2 hθ hc ?_
  intro M hM b hb
  obtain ⟨a,c,ha,hac,hband⟩ := positive_norm_band hM hb
  have hi : inBand (n:=n) (k:=k) θ b a c := hband
  obtain ⟨hl,hm⟩ := hinput M hM b hb a c ha hac hi
  apply cell_limit_of_sieve hk hn e ha hac hi
  rcases hn.eq_or_lt with he|he
  · subst n
    exact critical_comparison hk e (by omega) hθ ha hac b hl hm
  · exact strict_comparison hk he ha hac _ hl hm

end MaynardCell
