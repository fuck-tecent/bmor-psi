import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- WangWeighted -/
section SourceWangWeighted

/- Finite Fourier orthogonality and multiplicity control for the actual box.
   See Wang 2612.00686v1 section 4 and GoldbachT12 L15 Fourier for context. -/

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory
open scoped ComplexConjugate

private theorem factor_bound (ε : ℝ) (hε : 0 < ε) (p e : ℕ) (hp : 2 ≤ p) :
    ((e + 1 : ℕ) : ℝ) ≤
      (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then 1 + 1 / (ε * Real.log 2) else 1) *
        ((p : ℝ) ^ e) ^ ε := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp0 : (0 : ℝ) ≤ p := by linarith
  split
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog : (e : ℝ) * Real.log 2 ≤ ((p : ℝ) ^ e) ^ ε / ε := by
      calc
        _ ≤ (e : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h2) (by positivity)
        _ = Real.log ((p : ℝ) ^ e) := (Real.log_pow _ _).symm
        _ ≤ _ := Real.log_le_rpow_div (by positivity) hε
    have hle : (e : ℝ) ≤ (1 / (ε * Real.log 2)) * ((p : ℝ) ^ e) ^ ε := by
      rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hε hl)]
      rw [le_div_iff₀ hε] at hlog
      rw [mul_comm ε, ← mul_assoc]
      exact hlog
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (e : ℝ)]
    exact add_le_add (Real.one_le_rpow (one_le_pow₀ hp1) hε.le) hle
  · rename_i h
    have ht : (2 : ℝ) ^ (1 / ε) ≤ p := Nat.ceil_le.mp (le_of_not_gt h)
    have hpow : (2 : ℝ) ≤ (p : ℝ)^ε := by
      have h0 := Real.rpow_le_rpow (by positivity) ht hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne',
        Real.rpow_one] at h0
      exact h0
    rw [one_mul, ← Real.rpow_natCast_mul hp0, mul_comm (e : ℝ) ε,
        Real.rpow_mul_natCast hp0]
    have hnat : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    calc
      _ ≤ (2 : ℝ)^e := by exact_mod_cast hnat
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hpow e

theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ)^ε := by
  let K := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  let C := 1 + 1 / (ε * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C^K, one_le_pow₀ hC, ?_⟩
  intro n hn
  have hcard : (n.primeFactors.filter (· < K)).card ≤ K := by
    have hsub : n.primeFactors.filter (· < K) ⊆ range K :=
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^(n.factorization p))^ε) = (n : ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < K then C else 1) * ((p : ℝ)^(n.factorization p))^ε :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p hp =>
        factor_bound ε hε _ _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = C ^ (n.primeFactors.filter (· < K)).card * (n : ℝ)^ε := by
      rw [prod_mul_distrib, hprod, ← prod_filter (fun p => p < K) (fun _ => C), prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) (by positivity)

private theorem inner_fourier (n m : ℕ) :
    (∫ z : UnitAddCircle, fourier (n : ℤ) z * conj (fourier (m : ℤ) z)
      ∂AddCircle.haarAddCircle) = if m = n then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) n) (m : ℤ)
  simp only [fourierCoeff, smul_eq_mul, fourier_neg, Pi.single_apply, Int.ofNat_inj] at h
  simpa only [mul_comm, Nat.cast_inj] using h

theorem parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ z : UnitAddCircle, ‖∑ n ∈ s, w n * fourier (n : ℤ) z‖^2
      ∂AddCircle.haarAddCircle) = ∑ n ∈ s, ‖w n‖^2 := by
  let e := fun (n m : ℕ) (z : UnitAddCircle) =>
    (w n * conj (w m)) * (fourier (n : ℤ) z * conj (fourier (m : ℤ) z))
  have hint (n m : ℕ) : Integrable (e n m) AddCircle.haarAddCircle := by
    have hc : Continuous (e n m) :=
      continuous_const.mul ((fourier (T := 1) n).continuous.mul
        (Complex.continuous_conj.comp (fourier (T := 1) m).continuous))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq (z : UnitAddCircle) :
      ((‖∑ n ∈ s, w n * fourier (n : ℤ) z‖^2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, e n m z := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul]
    exact mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ (fun m _ => hint n m)),
    Complex.ofReal_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ (fun m _ => hint n m)]
  simp only [e, integral_const_mul, inner_fourier, mul_ite, mul_one, mul_zero]
  simp [hn, Complex.mul_conj', Complex.ofReal_pow]

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory

abbrev Triple := ℕ × ℕ × ℕ

def out (x : Triple) : ℕ := x.1 * x.2.1 * x.2.2

def fiber (s : Finset Triple) (m : ℕ) : Finset Triple := s.filter (out · = m)

def series (s : Finset Triple) (w : Triple → ℂ) (z : UnitAddCircle) : ℂ :=
  ∑ x ∈ s, w x * fourier ((out x : ℕ) : ℤ) z

def coeff (s : Finset Triple) (w : Triple → ℂ) (m : ℕ) : ℂ :=
  ∑ x ∈ fiber s m, w x

theorem fiber_card (s : Finset Triple) {m : ℕ} (hm : 0 < m) :
    (fiber s m).card ≤ m.divisors.card ^ 2 := by
  rw [sq, ← card_product]
  refine card_le_card_of_injOn (fun x : Triple => (x.1, x.2.1)) ?_ ?_
  · intro x hx
    have h : x.1 * x.2.1 * x.2.2 = m := (mem_filter.mp hx).2
    apply mem_product.mpr
    constructor
    · refine Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩
      rw [← h]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
    · refine Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩
      rw [← h]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  · rintro ⟨n,u,v⟩ hx ⟨n',u',v'⟩ hy h
    change (n,u) = (n',u') at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h₁ : n * u * v = m := (mem_filter.mp hx).2
    have h₂ : n * u * v' = m := (mem_filter.mp hy).2
    have hn : 0 < n * u := Nat.pos_of_ne_zero fun hz =>
      hm.ne' (h₁.symm.trans (by rw [hz, zero_mul]))
    exact congrArg (fun j => (n,u,j)) (Nat.mul_left_cancel hn (h₁.trans h₂.symm))

theorem series_group {s : Finset Triple} {M : ℕ}
    (hr : ∀ x ∈ s, out x ∈ Icc 1 M) (w : Triple → ℂ) (z : UnitAddCircle) :
    series s w z = ∑ m ∈ Icc 1 M, coeff s w m * fourier (m : ℤ) z := by
  unfold series
  rw [← sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [(mem_filter.mp hx).2]

theorem fiber_card_sum {s : Finset Triple} {M : ℕ}
    (hr : ∀ x ∈ s, out x ∈ Icc 1 M) :
    (∑ m ∈ Icc 1 M, ((fiber s m).card : ℝ)) = (s.card : ℝ) := by
  simpa [fiber] using sum_fiberwise_of_maps_to hr (fun _ => (1 : ℝ))

theorem series_set_le {s : Finset Triple} {M : ℕ}
    (hr : ∀ x ∈ s, out x ∈ Icc 1 M) (w : Triple → ℂ) (S : Set UnitAddCircle) :
    (∫ z in S, ‖series s w z‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∑ m ∈ Icc 1 M, ‖coeff s w m‖ ^ 2 := by
  simp_rw [series_group hr w]
  rw [← parseval]
  have hcont : Continuous fun z : UnitAddCircle =>
      ∑ m ∈ Icc 1 M, coeff s w m * fourier (m : ℤ) z :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (fourier _).continuous
  exact setIntegral_le_integral
    ((hcont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun z => sq_nonneg _)

theorem norm_coeff_le {s : Finset Triple} {w : Triple → ℂ} {W : ℝ}
    (hw : ∀ x ∈ s, ‖w x‖ ≤ W) (m : ℕ) :
    ‖coeff s w m‖ ≤ ((fiber s m).card : ℝ) * W := by
  unfold coeff
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun x hx => hw x (mem_filter.mp hx).1)

theorem fiber_card_bound (s : Finset Triple) {M : ℕ} {T : ℝ}
    (hdiv : ∀ m ∈ Icc 1 M, (m.divisors.card : ℝ) ≤ T)
    (m : ℕ) (hm : m ∈ Icc 1 M) : ((fiber s m).card : ℝ) ≤ T ^ 2 := by
  have hf : ((fiber s m).card : ℝ) ≤ (m.divisors.card : ℝ)^2 := by
    exact_mod_cast fiber_card s (mem_Icc.mp hm).1
  exact hf.trans (pow_le_pow_left₀ (by positivity) (hdiv m hm) 2)

/-- A count of contributing triples bounds the energy, including chopped windows. -/
theorem series_card_le {s : Finset Triple} {M : ℕ} {w : Triple → ℂ} {W T : ℝ}
    (hr : ∀ x ∈ s, out x ∈ Icc 1 M)
    (hdiv : ∀ m ∈ Icc 1 M, (m.divisors.card : ℝ) ≤ T)
    (hw : ∀ x ∈ s, ‖w x‖ ≤ W) (S : Set UnitAddCircle) :
    (∫ z in S, ‖series s w z‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (s.card : ℝ) * (T ^ 2 * W ^ 2) := by
  refine (series_set_le hr w S).trans ?_
  rw [← fiber_card_sum hr, sum_mul]
  refine sum_le_sum fun m hm => ?_
  have hf := fiber_card_bound s hdiv m hm
  calc
    _ ≤ (((fiber s m).card : ℝ) * W) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_coeff_le hw m) 2
    _ ≤ _ := by
      rw [mul_pow, sq ((fiber s m).card : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity)

theorem series_range_le {s : Finset Triple} {M : ℕ} {w : Triple → ℂ} {W T : ℝ}
    (hr : ∀ x ∈ s, out x ∈ Icc 1 M)
    (hdiv : ∀ m ∈ Icc 1 M, (m.divisors.card : ℝ) ≤ T)
    (hW : 0 ≤ W) (hw : ∀ x ∈ s, ‖w x‖ ≤ W) (S : Set UnitAddCircle) :
    (∫ z in S, ‖series s w z‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (M : ℝ) * (T ^ 2 * W) ^ 2 := by
  refine (series_set_le hr w S).trans ?_
  have hc : (Icc 1 M).card = M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  calc
    _ ≤ (Icc 1 M).card • (T ^ 2 * W)^2 := by
      refine sum_le_card_nsmul _ _ _ fun m hm => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_coeff_le hw m).trans
        (mul_le_mul_of_nonneg_right (fiber_card_bound s hdiv m hm) hW)
    _ = _ := by rw [hc, nsmul_eq_mul]

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory

def indices (l u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊u⌋₊).filter (fun n => l < (n : ℝ))

def smoothWeight (logs : Bool) (u : ℕ) : ℂ :=
  if logs then (Real.log (u : ℝ) : ℂ) else 1

def tripleWeight (c : ℕ → ℂ) (logs₁ logs₂ : Bool) (x : Triple) : ℂ :=
  c x.1 * smoothWeight logs₁ x.2.1 * smoothWeight logs₂ x.2.2

def window (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) : Finset Triple :=
  (indices L U ×ˢ indices L₁ U₁ ×ˢ indices L₂ U₂).filter
    (fun x => Lout < (out x : ℝ) ∧ (out x : ℝ) ≤ Uout)

def box (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
    (logs₁ logs₂ : Bool) (α : UnitAddCircle) : ℂ :=
  ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
    if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
      c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
        (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
        fourier (n*u*v : ℤ) α
    else 0

theorem box_series (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
    (logs₁ logs₂ : Bool) :
    box c L U L₁ U₁ L₂ U₂ Lout Uout logs₁ logs₂ =
      series (window L U L₁ U₁ L₂ U₂ Lout Uout) (tripleWeight c logs₁ logs₂) := by
  funext z
  simp only [window, series, sum_filter, sum_product, out, tripleWeight, smoothWeight,
    box, Nat.cast_mul]

theorem window_range {L U L₁ U₁ L₂ U₂ Lout Uout : ℝ} {X : ℕ}
    (hUout : Uout ≤ 2*(X : ℝ)) :
    ∀ x ∈ window L U L₁ U₁ L₂ U₂ Lout Uout, out x ∈ Icc 1 (2*X) := by
  intro x hx
  obtain ⟨hxbox, _, hxhi⟩ := mem_filter.mp hx
  obtain ⟨hn, huv⟩ := mem_product.mp hxbox
  obtain ⟨hu, hv⟩ := mem_product.mp huv
  have hl (l u : ℝ) (n : ℕ) (h : n ∈ indices l u) : 1 ≤ n :=
    (mem_Icc.mp (mem_filter.mp h).1).1
  have hn1 : 1 ≤ x.1 := hl _ _ _ hn
  have hu1 : 1 ≤ x.2.1 := hl _ _ _ hu
  have hv1 : 1 ≤ x.2.2 := hl _ _ _ hv
  refine mem_Icc.mpr ⟨?_, ?_⟩
  · simpa only [one_mul, out] using Nat.mul_le_mul (Nat.mul_le_mul hn1 hu1) hv1
  · exact_mod_cast hxhi.trans hUout

theorem signed_log_le {u X : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hu : 1 ≤ u) (huX : u ≤ 2*X) (b : Bool) :
    ‖smoothWeight b u‖ ≤ ((1 + 1/ε) * (2:ℝ)^ε) * (X:ℝ)^ε := by
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu2 : (u:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast huX
  have hhu : (1:ℝ) ≤ (u:ℝ)^ε := Real.one_le_rpow hu1 hε.le
  calc
    _ ≤ (1 + 1/ε) * (u : ℝ)^ε := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      unfold smoothWeight
      split
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hu1)]
        exact (Real.log_le_rpow_div (by positivity) hε).trans
          (le_add_of_nonneg_left (by positivity))
      · rw [norm_one]
        exact hhu.trans (le_add_of_nonneg_right (by positivity))
    _ ≤ (1 + 1/ε) * (2*(X:ℝ))^ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu2 hε.le) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]

theorem weight_bound {c : ℕ → ℂ} {X : ℕ} {D ε : ℝ} {x : Triple}
    (hε : 0 < ε) (hc : ∀ n, ‖c n‖ ≤ D * (X:ℝ)^ε)
    (hr : out x ∈ Icc 1 (2*X)) (b₁ b₂ : Bool) :
    ‖tripleWeight c b₁ b₂ x‖ ≤ (D * (X:ℝ)^ε) *
      (((1 + 1/ε) * (2:ℝ)^ε) * (X:ℝ)^ε) ^ 2 := by
  have hp : 0 < out x := (mem_Icc.mp hr).1
  have hu : x.2.1 ∈ (out x).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _, hp.ne'⟩
  have hv : x.2.2 ∈ (out x).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left _ _, hp.ne'⟩
  have h1 := signed_log_le hε (Nat.pos_of_mem_divisors hu)
    ((Nat.divisor_le hu).trans (mem_Icc.mp hr).2) b₁
  have h2 := signed_log_le hε (Nat.pos_of_mem_divisors hv)
    ((Nat.divisor_le hv).trans (mem_Icc.mp hr).2) b₂
  rw [tripleWeight, norm_mul, norm_mul, mul_assoc, sq]
  exact mul_le_mul (hc x.1)
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    (by positivity) ((norm_nonneg _).trans (hc x.1))

theorem divisor_bound_uniform {ε B : ℝ} (hε : 0 < ε)
    (hB : 1 ≤ B) (hdiv : ∀ m : ℕ, m ≠ 0 → (m.divisors.card : ℝ) ≤ B * (m:ℝ)^ε)
    (X : ℕ) (m : ℕ) (hm : m ∈ Icc 1 (2*X)) :
    (m.divisors.card : ℝ) ≤ (B * (2:ℝ)^ε) * (X:ℝ)^ε := by
  have h : 0 < m := (mem_Icc.mp hm).1
  have hmX : (m:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
  calc
    _ ≤ _ := hdiv m h.ne'
    _ ≤ B * (2*(X:ℝ))^ε :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmX hε.le) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory

theorem uniform_box_energy {ε : ℝ} (hε : 0 < ε) (D : ℝ → ℝ)
    (hD : ∀ ν, 0 < ν → 0 < D ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ∀ (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
      (logs₁ logs₂ : Bool) (S : Set UnitAddCircle),
    (∀ n, ‖c n‖ ≤ D (ε/10) * (X:ℝ) ^ (ε/10)) → Uout ≤ 2 * (X:ℝ) →
    (∫ z in S, ‖box c L U L₁ U₁ L₂ U₂ Lout Uout logs₁ logs₂ z‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ C * (X:ℝ) ^ (1 + ε) := by
  let t := ε / 10
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨B, hB, hdiv⟩ := divisor_bound ht
  let b := B * (2:ℝ)^t
  let d := (1 + 1/t) * (2:ℝ)^t
  have hb : 0 < b := mul_pos (by linarith) (by positivity)
  have hd : 0 < d := by unfold d; positivity
  have hc := hD t ht
  refine ⟨2 * (b^2 * (D t * d^2))^2, by positivity, ?_⟩
  intro X hX c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S hw hUout
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hpow : ((X:ℝ)^t)^10 = (X:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast hx.le, show t * ((10 : ℕ) : ℝ) = ε by
      unfold t; norm_num]
  have hr := window_range (L:=L) (U:=U) (L₁:=L₁) (U₁:=U₁) (L₂:=L₂)
    (U₂:=U₂) (Lout:=Lout) hUout
  rw [box_series]
  calc
    _ ≤ (((2*X : ℕ) : ℝ)) *
        ((b * (X:ℝ)^t)^2 * (D t * (X:ℝ)^t * (d * (X:ℝ)^t)^2))^2 := by
      exact series_range_le hr (divisor_bound_uniform ht hB hdiv X) (by positivity)
        (fun x hx' => weight_bound ht hw (hr x hx') b₁ b₂) S
    _ = _ := by
      rw [Real.rpow_add hx, Real.rpow_one, ← hpow, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem uniform_subset_energy {ε : ℝ} (hε : 0 < ε) (D : ℝ → ℝ)
    (hD : ∀ ν, 0 < ν → 0 < D ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    ∀ (c : ℕ → ℂ) (s : Finset Triple) (b₁ b₂ : Bool) (S : Set UnitAddCircle),
    (∀ n, ‖c n‖ ≤ D (ε/8) * (X:ℝ) ^ (ε/8)) →
    (∀ x ∈ s, out x ∈ Icc 1 (2*X)) →
    (∫ z in S, ‖series s (tripleWeight c b₁ b₂) z‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      C * (s.card : ℝ) * (X:ℝ)^ε := by
  let t := ε / 8
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨B, hB, hdiv⟩ := divisor_bound ht
  let b := B * (2:ℝ)^t
  let d := (1 + 1/t) * (2:ℝ)^t
  have hb : 0 < b := mul_pos (by linarith) (by positivity)
  have hd : 0 < d := by unfold d; positivity
  have hc := hD t ht
  refine ⟨b^2 * (D t * d^2)^2, by positivity, ?_⟩
  intro X hX c s b₁ b₂ S hw hr
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  have hpow : ((X:ℝ)^t)^8 = (X:ℝ)^ε := by
    rw [← Real.rpow_mul_natCast hx.le, show t * ((8 : ℕ) : ℝ) = ε by
      unfold t; norm_num]
  calc
    _ ≤ (s.card : ℝ) * ((b * (X:ℝ)^t)^2 * (D t * (X:ℝ)^t * (d * (X:ℝ)^t)^2)^2) :=
      series_card_le hr (divisor_bound_uniform ht hB hdiv X)
        (fun x hx' => weight_bound ht hw (hr x hx') b₁ b₂) S
    _ = _ := by rw [← hpow]; ring

theorem small_threshold {δ : ℝ} (hδ : 0 < δ) (D : ℝ → ℝ)
    (hD : ∀ ν, 0 < ν → 0 < D ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ), 1 ≤ X →
    ∀ (η : ℝ) (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
      (logs₁ logs₂ : Bool) (S : Set UnitAddCircle),
    0 < η → η ≤ (X:ℝ)^(-δ) →
    (∀ n, ‖c n‖ ≤ D (δ/10) * (X:ℝ) ^ (δ/10)) → Uout ≤ 2 * (X:ℝ) →
    (∫ z in S, ‖box c L U L₁ U₁ L₂ U₂ Lout Uout logs₁ logs₂ z‖ ^ 2
      ∂AddCircle.haarAddCircle) ≤ C / η^2 * (X:ℝ) ^ (1 - δ) := by
  obtain ⟨C,hC,hE⟩ := uniform_box_energy hδ D hD
  refine ⟨C,hC,?_⟩
  intro X hX η c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S hη hsmall hw hUout
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hX)
  refine (hE X hX c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S hw hUout).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < η^2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  calc
    _ ≤ (X:ℝ)^(1+δ) * ((X:ℝ)^(-δ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hsmall 2) (by positivity)
    _ = _ := by
      rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Filter

def Target : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
      ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
        0 < ρ → ρ < min (a/2) (1/30) →
        0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

def LargeThreshold : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
      ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
        0 < ρ → ρ < min (a/2) (1/30) →
        0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (η Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            0 < η → (X:ℝ)^(-δ) < η → η ≤ 1 →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            let S := {α : T | η*(A.card : ℝ) ≤ ‖∑ n ∈ A, fourier n α‖ ∧
              (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C/η^2*(X : ℝ)^(1-δ)

set_option maxHeartbeats 2000000 in
theorem target_iff_large : Target ↔ LargeThreshold := by
  constructor
  · intro h
    unfold LargeThreshold
    intro T indices phase twistBound a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    obtain ⟨δ,hδ,hh⟩ := h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    refine ⟨δ,hδ,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    refine ⟨C,hC,hX.mono ?_⟩
    intro X HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη _
    exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη
  · intro h
    unfold Target
    intro T indices phase twistBound a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    obtain ⟨δ,hδ,hh⟩ := h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    refine ⟨δ,hδ,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    obtain ⟨B,hB,hsmall⟩ := small_threshold hδ D hD
    refine ⟨max C B,lt_of_lt_of_le hC (le_max_left _ _),?_⟩
    filter_upwards [hX, eventually_ge_atTop (1:ℕ)] with X HX hx
    intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
      hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo S F
    have enlarge (A₀ : ℝ) (h : A₀ ≤ max C B) :
        A₀/η^2*(X:ℝ)^(1-δ) ≤ max C B/η^2*(X:ℝ)^(1-δ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity)) (by positivity)
    rcases le_or_gt η ((X:ℝ)^(-δ)) with he | he
    · refine le_trans ?_ (enlarge B (le_max_right _ _))
      exact hsmall X hx η c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S hη he
        (hc.2 _ (by positivity : 0 < δ/10)).1 huo
    · refine le_trans ?_ (enlarge C (le_max_left _ _))
      exact HX A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη he hη'
        hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
        hlo hluo huo

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Finset Filter MeasureTheory

def signal (A : Finset ℤ) (z : UnitAddCircle) : ℝ := ‖∑ n ∈ A, fourier n z‖

def level (A : Finset ℤ) (η : ℝ) : Set UnitAddCircle :=
  {z | η * (A.card : ℝ) ≤ signal A z}

theorem signal_continuous (A : Finset ℤ) : Continuous (signal A) :=
  (continuous_finsetSum _ fun n _ => (fourier (T := 1) n).continuous).norm

theorem signal_le (A : Finset ℤ) (z : UnitAddCircle) : signal A z ≤ (A.card : ℝ) := by
  unfold signal
  refine (norm_sum_le _ _).trans ?_
  simp only [fourier_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, mul_one, le_refl]

theorem level_measurable (A : Finset ℤ) (η : ℝ) : MeasurableSet (level A η) :=
  (isClosed_le continuous_const (signal_continuous A)).measurableSet

theorem box_continuous (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ)
    (b₁ b₂ : Bool) : Continuous (box c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂) := by
  rw [box_series]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (fourier _).continuous

theorem level_lower (A : Finset ℤ) (H : Set UnitAddCircle) {F : UnitAddCircle → ℂ}
    (hF : Continuous F) {η : ℝ} (hη : 0 ≤ η) :
    (η * (A.card : ℝ))^2 *
      (∫ z in (level A η) ∩ H, ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤
    (∫ z in H, (signal A z)^2 * ‖F z‖^2 ∂AddCircle.haarAddCircle) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle.restrict H
  have hi : Integrable (fun z => signal A z ^ 2 * ‖F z‖^2) μ :=
    ((signal_continuous A).pow 2 |>.mul (hF.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => ‖F z‖^2) μ :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Measure.restrict_restrict (level_measurable A η), ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=level A η) hi
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine setIntegral_mono_on (hj.const_mul _).integrableOn hi.integrableOn
    (level_measurable A η) fun z hz => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show η * (A.card:ℝ) ≤ signal A z from hz) 2) (sq_nonneg _)

theorem level_upper (A : Finset ℤ) (H : Set UnitAddCircle) {F : UnitAddCircle → ℂ}
    (hF : Continuous F) (η : ℝ) :
    (∫ z in H, (signal A z)^2 * ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤
    (A.card : ℝ)^2 *
      (∫ z in (level A η) ∩ H, ‖F z‖^2 ∂AddCircle.haarAddCircle) +
    (η * (A.card:ℝ))^2 * (∫ z in H, ‖F z‖^2 ∂AddCircle.haarAddCircle) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle.restrict H
  have hi : Integrable (fun z => signal A z ^ 2 * ‖F z‖^2) μ :=
    ((signal_continuous A).pow 2 |>.mul (hF.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun z => ‖F z‖^2) μ :=
    (hF.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := level_measurable A η
  rw [← Measure.restrict_restrict hs, ← integral_add_compl hs hi]
  refine add_le_add ?_ ?_
  · rw [← integral_const_mul]
    refine setIntegral_mono hi.integrableOn (hj.const_mul _).integrableOn ?_
    intro z
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ signal A z from norm_nonneg _) (signal_le A z) 2)
      (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (s:=(level A η)ᶜ) hj (Eventually.of_forall fun _ => sq_nonneg _))
      (sq_nonneg _))
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn
      hs.compl fun z hz => ?_
    have hz' : signal A z < η * (A.card:ℝ) := lt_of_not_ge hz
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ signal A z from norm_nonneg _) hz'.le 2) (sq_nonneg _)

theorem level_of_weighted (A : Finset ℤ) (H : Set UnitAddCircle) {F : UnitAddCircle → ℂ}
    (hF : Continuous F) {η C P : ℝ} (hη : 0 < η) (hA : (0:ℝ) < A.card)
    (h : (∫ z in H, signal A z ^ 2 * ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤
      C * (A.card:ℝ)^2 * P) :
    (∫ z in (level A η) ∩ H, ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤ C / η^2 * P := by
  apply (mul_le_mul_iff_right₀ (show 0 < (η * (A.card:ℝ))^2 by positivity)).mp
  refine (level_lower A H hF hη.le).trans (h.trans ?_)
  exact le_of_eq (by field_simp)

theorem weighted_of_level (A : Finset ℤ) (H : Set UnitAddCircle) {F : UnitAddCircle → ℂ}
    (hF : Continuous F) {X δ C B : ℝ} (hX : 0 < X)
    (hlo : (∫ z in H, ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤ B * X^(1 + δ / 3))
    (hhi : (∫ z in (level A (X^(-(δ/3)))) ∩ H, ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤
      C / (X^(-(δ/3)))^2 * X^(1-δ)) :
    (∫ z in H, (signal A z)^2 * ‖F z‖^2 ∂AddCircle.haarAddCircle) ≤
    (C + B) * (A.card:ℝ)^2 * X^(1-δ/3) := by
  refine (level_upper A H hF (X^(-(δ/3)))).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hhi (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hlo (sq_nonneg _))) ?_
  have h1 : X^(1-δ) / (X^(-(δ/3)))^2 = X^(1-δ/3) := by
    rw [sq, ← Real.rpow_add hX, ← Real.rpow_sub hX]
    congr 1
    ring
  have h2 : (X^(-(δ/3)))^2 * X^(1+δ/3) = X^(1-δ/3) := by
    rw [sq, ← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1
    ring
  apply le_of_eq
  calc
    _ = C * (A.card:ℝ)^2 * (X^(1-δ)/(X^(-(δ/3)))^2) +
        B * (A.card:ℝ)^2 * ((X^(-(δ/3)))^2 * X^(1+δ/3)) := by ring
    _ = _ := by rw [h1,h2]; ring

end

end WangBoxBudget

namespace WangBoxBudget

noncomputable section

open Filter

def WeightedTarget : Prop :=
  by
    classical
    exact
      let T := UnitAddCircle
      letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
      let indices := fun l u : ℝ => (Finset.Icc 1 ⌊u⌋₊).filter (fun n : ℕ => l < (n : ℝ))
      let phase := fun (t : ℝ) (n : ℕ) =>
        Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
      let twistBound := fun (D : ℝ → ℝ) (X : ℕ) (c : ℕ → ℂ) =>
        (∀ n : ℕ, c n ≠ 0 → 1 ≤ n ∧ n ≤ 2*X) ∧
        ∀ ν : ℝ, 0 < ν →
          (∀ n : ℕ, ‖c n‖ ≤ D ν*(X : ℝ)^ν) ∧
          (∀ (d v q l u : ℕ) [NeZero q] (F t : ℝ) (χ : DirichletCharacter ℂ q),
            0 < d → 0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
            1/2 ≤ F → F ≤ 2*(X : ℝ) → F ≤ (l : ℝ) → (u : ℝ) ≤ 2*F →
            |t| ≤ (X : ℝ)^4 →
            ‖∑ n ∈ (Finset.Icc l u).filter (fun n => 0 < n ∧ n.Coprime v),
              c (d*n)*χ (n : ZMod q)*phase t n‖ ≤ D ν*Real.sqrt F*(X : ℝ)^ν)
      ∀ a b ρ y : ℝ, 1/30 < a → a < 1/6 → 0 ≤ b → b ≤ 1-a →
        0 < ρ → ρ < min (a/2) (1/30) →
        0 < y → y < 1/4+min (3*(a+b)/38) (9*a/50) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ (K₀ Kspan : ℝ), 1 ≤ K₀ → 1 ≤ Kspan →
        ∀ D : ℝ → ℝ, (∀ ν, 0 < ν → 0 < D ν) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
          ∀ (A : Finset ℤ) (Y D₁ D₂ : ℝ)
            (k : T → ℤ) (q : T → ℕ) (β : T → ℝ)
            (c : ℕ → ℂ) (L U L₁ U₁ L₂ U₂ Lout Uout : ℝ) (logs₁ logs₂ : Bool),
            (∀ n ∈ A, (X : ℤ) ≤ n ∧ n ≤ 2*(X : ℤ)) →
            (X : ℝ)^a ≤ (A.card : ℝ) →
            (∃ start : ℝ, ∀ n ∈ A, start ≤ (n : ℝ) ∧ (n : ℝ) ≤ start+Kspan*(X : ℝ)^(1-b)) →
            Measurable k → Measurable q → Measurable β →
            (∀ α, 0 < q α ∧ q α ≤ Nat.sqrt X ∧ (k α).natAbs.Coprime (q α) ∧
              ((((k α : ℝ)/(q α : ℝ)+β α : ℝ) : T) = α) ∧
              |β α| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
            twistBound D X c →
            1 ≤ Y → 1 ≤ D₁ → 1 ≤ D₂ → (X : ℝ)/K₀ ≤ Y*D₁*D₂ →
            Y*D₁*D₂ ≤ K₀*(X : ℝ) → Y ≤ (X : ℝ)^y →
            Y ≤ L → L ≤ U → U ≤ 2*Y →
            D₁ ≤ L₁ → L₁ ≤ U₁ → U₁ ≤ 2*D₁ →
            D₂ ≤ L₂ → L₂ ≤ U₂ → U₂ ≤ 2*D₂ →
            (X : ℝ)/8 ≤ Lout → Lout ≤ Uout → Uout ≤ 2*(X : ℝ) →
            let S := {α : T | (X : ℝ)^ρ ≤ (q α : ℝ)*(1+(X : ℝ)*|β α|)}
            let F := fun α : T =>
              ∑ n ∈ indices L U, ∑ u ∈ indices L₁ U₁, ∑ v ∈ indices L₂ U₂,
                if Lout < ((n*u*v : ℕ) : ℝ) ∧ ((n*u*v : ℕ) : ℝ) ≤ Uout then
                  c n*(if logs₁ then (Real.log (u : ℝ) : ℂ) else 1)*
                    (if logs₂ then (Real.log (v : ℝ) : ℂ) else 1)*
                    fourier (n*u*v : ℤ) α
                else 0
            (∫ α in S, ‖∑ n ∈ A, fourier n α‖^2 * ‖F α‖^2 ∂AddCircle.haarAddCircle) ≤
              C*(A.card:ℝ)^2*(X : ℝ)^(1-δ)

set_option maxHeartbeats 2000000 in
theorem target_iff_weighted : Target ↔ WeightedTarget := by
  constructor
  · intro h
    unfold WeightedTarget
    intro T indices phase twistBound a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    obtain ⟨δ,hδ,hh⟩ := h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    have ht : 0 < δ/3 := by positivity
    refine ⟨δ/3,ht,?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    obtain ⟨B,hB,hsmall⟩ := uniform_box_energy ht D hD
    refine ⟨C+B,add_pos hC hB,?_⟩
    filter_upwards [hX, eventually_ge_atTop (1:ℕ)] with X HX hx
    intro A Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs
      hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo S F
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    have hx0 : (0:ℝ) < X := by linarith
    have hη : 0 < (X:ℝ)^(-(δ/3)) := Real.rpow_pos_of_pos hx0 _
    have hη' : (X:ℝ)^(-(δ/3)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx' (neg_nonpos.mpr ht.le)
    have hF : Continuous F := box_continuous c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
    refine weighted_of_level A S hF (X:=(X:ℝ)) (δ:=δ) (C:=C) (B:=B) hx0 ?_ ?_
    · exact hsmall X hx c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ S
        (hc.2 _ (by positivity : 0 < (δ/3)/10)).1 huo
    · exact HX A ((X:ℝ)^(-(δ/3))) Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
        hA hA' hs hη hη' hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁
        hlu₁ hu₁ hl₂ hlu₂ hu₂ hlo hluo huo
  · intro h
    unfold Target
    intro T indices phase twistBound a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    obtain ⟨δ,hδ,hh⟩ := h a b ρ y ha ha' hb hb' hρ hρ' hy hy'
    refine ⟨δ, hδ, ?_⟩
    intro K₀ Kspan hK₀ hKspan D hD
    obtain ⟨C,hC,hX⟩ := hh K₀ Kspan hK₀ hKspan D hD
    refine ⟨C,hC,?_⟩
    filter_upwards [hX, eventually_ge_atTop (1:ℕ)] with X HX hx
    intro A η Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs hη hη'
      hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
      hlo hluo huo S F
    have hF : Continuous F := box_continuous c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂
    let H := {α : UnitAddCircle | (X:ℝ)^ρ ≤ (q α:ℝ)*(1+(X:ℝ)*|β α|)}
    have hx0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X from hx)
    have hm := (Real.rpow_pos_of_pos hx0 a).trans_le hA'
    exact level_of_weighted A H hF hη hm (P:=(X:ℝ)^(1-δ)) (C:=C)
      (HX A Y D₁ D₂ k q β c L U L₁ U₁ L₂ U₂ Lout Uout b₁ b₂ hA hA' hs
        hk hq hβ hchart hc hY hd₁ hd₂ hprod hprod' hyY hl hlu hu hl₁ hlu₁ hu₁ hl₂ hlu₂ hu₂
        hlo hluo huo)

end

end WangBoxBudget

end SourceWangWeighted
