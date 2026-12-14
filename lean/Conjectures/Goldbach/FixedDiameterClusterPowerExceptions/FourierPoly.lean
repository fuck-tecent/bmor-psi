import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.FourierTransfer
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.PolyBasic

/-! Transfer against the polynomial weights by their atomic decompositions. -/
noncomputable section
namespace FixedCluster
open Finset PrimeMid

variable {X q t W b L U D R : ℕ} {E s : Finset ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}

/-- The normalization of even one nonconstant denominator forces a nonnegative
base for the coefficient bounds, by considering its least prime factor. -/
private theorem base_nonneg {Z d : ℕ} {F : ℕ → ℤ → ℝ}
    (hF : ∀ v ∈ ds D Z, Atomic v A (C ^ v.primeFactors.card) (F v)) (hd : d ∈ ds D Z) :
    0 ≤ C := by
  obtain ⟨hs, hsf, hc⟩ := mem_filter.mp hd
  obtain ⟨hd2, hdz⟩ := mem_Icc.mp hs
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hpd := Nat.minFac_dvd d
  have hmem : d.minFac ∈ ds D Z := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd (by omega) hpd).trans hdz⟩,
      hsf.squarefree_of_dvd hpd, Nat.Coprime.of_dvd_left hpd hc⟩
  have hu := (abs_nonneg _).trans ((hF d.minFac hmem).abs_le 0)
  simpa only [hp.primeFactors, card_singleton, pow_one] using hu

/-- A linear functional bounded on all periodic weights of period at most
`R²` is bounded on the polynomial weight with a loss of at most `3 R⁴`. -/
theorem Poly.linear_le (hf : Poly D (R^2) A C ε f)
    (hR : 1 ≤ R) (hCD : C ≤ D) (he : ε ≤ 1)
    (Λ : (ℤ → ℝ) →ₗ[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hΛ : ∀ g : ℤ → ℝ, ∀ q : ℕ, 0 < q → q ≤ R^2 → Function.Periodic g (q : ℤ) →
        ∀ M : ℝ, (∀ n, |g n| ≤ M) → |Λ g| ≤ M * T) :
    |Λ f| ≤ 3 * (R:ℝ)^4 * T := by
  obtain ⟨f₀,F,hf₀,hF,hf⟩ := hf
  have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
  have hR4 : (1:ℝ) ≤ (R:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hR)
  have hconst := hΛ (fun _ => f₀) 1 (by decide) hR2 (fun _ => rfl) 2
    (fun _ => by rw [abs_le] at hf₀ ⊢; constructor <;> linarith)
  have hterm (d : ℕ) (hd : d ∈ ds D (R^2)) : |Λ (F d)| ≤ (R:ℝ)^2 * T := by
    obtain ⟨hd2, hdr⟩ := mem_Icc.mp (mem_filter.mp hd).1
    refine hΛ _ d (by omega) hdr (hF d hd).periodic _ fun n => ?_
    have hbase := base_nonneg hF hd
    exact ((hF d hd).abs_le n).trans
      ((pow_card_le_of_mem_ds hd hbase hCD).trans (by exact_mod_cast hdr))
  have hc : ((ds D (R^2)).card : ℝ) ≤ (R:ℝ)^2 := by
    have hc' : (ds D (R^2)).card ≤ R^2 := by
      unfold ds
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Icc]
      omega
    exact_mod_cast hc'
  have heq : f = (fun _ => f₀) + ∑ d ∈ ds D (R^2), F d := by
    funext n
    simp only [Pi.add_apply, Finset.sum_apply (M := fun _ : ℤ => ℝ) n (ds D (R^2)) F, hf]
  rw [heq, map_add, map_sum]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ 2*T + ∑ _d ∈ ds D (R^2), (R:ℝ)^2*T :=
      by exact add_le_add hconst ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm))
    _ ≤ 2*T + (R:ℝ)^2 * ((R:ℝ)^2*T) := by
      rw [sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = (2 + (R:ℝ)^4) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT

theorem Poly.abs_le (hf : Poly D (R^2) A C ε f)
    (hR : 1 ≤ R) (hCD : C ≤ D) (he : ε ≤ 1) (n : ℤ) :
    |f n| ≤ 3 * (R:ℝ)^4 := by
  have h := hf.linear_le hR hCD he (LinearMap.proj (φ := fun _ : ℤ => ℝ) n)
    (show (0:ℝ) ≤ 1 by norm_num) (fun g _ _ _ _ M hM => by simpa using hM n)
  simpa using h

private theorem periodic_nat {g : ℤ → ℝ} (hg : Function.Periodic g (q : ℤ)) :
    Function.Periodic (fun n : ℕ => g n) q := by
  intro n
  simpa only [Nat.cast_add] using hg n

theorem Transfer.poly_bilinear (h : Transfer X) (hE : E ⊆ Icc X (2*X))
    (ht : ∀ N ∈ E, ∀ n ∈ s, n+t < N)
    (g : ℕ → ℝ) (hf : Poly D (R^2) A C ε f) (hR : 1 ≤ R) (hCD : C ≤ D) (he : ε ≤ 1) :
    |∑ N ∈ E, ∑ n ∈ s, g n * f ((N:ℤ) - n) * (w (N-n-t) - model (radius X) (N-n-t))| ≤
      3 * (R : ℝ)^6 * (X : ℝ) ^ (39/40 : ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) := by
  let Λ : (ℤ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∑ N ∈ E, ∑ n ∈ s, g n * F ((N:ℤ)-n) *
        (w (N-n-t) - model (radius X) (N-n-t))
      map_add' := by
        intro F G
        simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib]
      map_smul' := by
        intro c F
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring }
  let T := (R:ℝ)^2 * (X:ℝ)^(39/40:ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2)
  refine (hf.linear_le hR hCD he Λ (show 0 ≤ T by unfold T; positivity) ?_).trans_eq ?_
  · intro F q hq hqR hp M hM
    have hM0 := (abs_nonneg _).trans (hM 0)
    have hper := h.periodic hE ht g _ hq (periodic_nat hp) (fun n => hM n)
    have heq : Λ F = ∑ N ∈ E, ∑ n ∈ s, g n * F (↑(N-n) : ℤ) *
        (w (N-n-t) - model (radius X) (N-n-t)) := by
      refine sum_congr rfl fun N hN => sum_congr rfl fun n hn => ?_
      have := ht N hN n hn
      rw [Nat.cast_sub (by omega : n ≤ N)]
    rw [heq]
    refine hper.trans ?_
    have hq' : (q:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hqR
    unfold T
    rw [show M * ((R:ℝ)^2 * (X:ℝ)^(39/40:ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2)) =
        (R:ℝ)^2 * M * (X:ℝ)^(39/40:ℝ) * Real.sqrt E.card * Real.sqrt (∑ n ∈ s, g n ^ 2) by ring]
    gcongr
  · unfold T
    ring

theorem Transfer.poly_interval (h : Transfer X) (hu : U+t ≤ 3*X) (hW : 0 < W) (b : ℕ)
    (hf : Poly D (R^2) A C ε f) (hR : 1 ≤ R) (hCD : C ≤ D) (he : ε ≤ 1) :
    |∑ n ∈ (Ioc L U).filter (fun n => n % W=b), f n * (w (n+t) - model (radius X) (n+t))| ≤
      3 * (R : ℝ)^6 * (X : ℝ) ^ (39/40 : ℝ) * ((Nat.log 2 (3*X) : ℝ) + 2) := by
  let Λ : (ℤ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∑ n ∈ (Ioc L U).filter (fun n => n % W=b),
        F n * (w (n+t) - model (radius X) (n+t))
      map_add' := by intro F G; simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := by
        intro c F
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc] }
  let T := (R:ℝ)^2 * (X:ℝ)^(39/40:ℝ) * ((Nat.log 2 (3*X):ℝ)+2)
  refine (hf.linear_le hR hCD he Λ (show 0 ≤ T by unfold T; positivity) ?_).trans_eq ?_
  · intro F q hq hqR hp M hM
    have hM0 := (abs_nonneg _).trans (hM 0)
    have hper := h.interval (L := L) hu hW b _ hq (periodic_nat hp) (fun n => hM n)
    refine hper.trans ?_
    have hq' : (q:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hqR
    unfold T
    rw [show M * ((R:ℝ)^2 * (X:ℝ)^(39/40:ℝ) * ((Nat.log 2 (3*X):ℝ)+2)) =
        (R:ℝ)^2 * M * (X:ℝ)^(39/40:ℝ) * ((Nat.log 2 (3*X):ℝ)+2) by ring]
    gcongr
  · unfold T
    ring

end FixedCluster
