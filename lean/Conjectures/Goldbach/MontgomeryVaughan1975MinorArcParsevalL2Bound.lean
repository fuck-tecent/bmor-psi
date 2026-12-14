import Mathlib
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum

namespace MVMinor
lemma point (x q Q C L Z : ℝ) (hx : 0 < x) (hq : 0 < q) (hQ : 0 < Q)
    (hC : 0 ≤ C) (hZ : 0 ≤ Z) (h1 : Q ≤ q) (h2 : q ≤ x/Q)
    (h : Z ≤ C*L^4*(x*q^(-(1/2:ℝ)) + x^(4/5:ℝ)+x^(1/2:ℝ)*q^(1/2:ℝ))) :
    Z^2 ≤ 6*C^2*L^8*(x^2/Q+x^(8/5:ℝ)+x*Q) := by
  let A := x*q^(-(1/2:ℝ))
  let B := x^(4/5:ℝ)
  let D := x^(1/2:ℝ)*q^(1/2:ℝ)
  have ha : A^2 ≤ x^2/Q := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast hq.le]
    norm_num
    rw [div_eq_mul_inv]
    gcongr
    simpa only [Real.rpow_neg_one] using inv_anti₀ hQ h1
  have hb : B^2 = x^(8/5:ℝ) := by
    dsimp [B]
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hd : D^2 ≤ x^2/Q := by
    dsimp [D]
    rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hq.le]
    norm_num
    calc x*q ≤ x*(x/Q) := mul_le_mul_of_nonneg_left h2 hx.le
         _ = _ := by ring
  have hz := pow_le_pow_left₀ hZ h 2
  change Z^2 ≤ (C*L^4*(A+B+D))^2 at hz
  have sq : (A+B+D)^2 ≤ 3*(A^2+B^2+D^2) := by
    nlinarith [sq_nonneg (A-B),sq_nonneg (A-D),sq_nonneg (B-D)]
  have big : (A+B+D)^2 ≤ 6*(x^2/Q+x^(8/5:ℝ)+x*Q) := by
    have : 0 ≤ x^(8/5:ℝ) := by positivity
    nlinarith [mul_nonneg hx.le hQ.le]
  calc _ ≤ _ := hz
       _ = C^2*L^8*(A+B+D)^2 := by ring
       _ ≤ _ := by
         have hle := mul_le_mul_of_nonneg_left big (show 0 ≤ C^2*L^8 by positivity)
         linarith
end MVMinor

namespace MVMinor
open Finset MeasureTheory
noncomputable def S (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 X, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
     Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))

lemma cont (X : ℕ) : Continuous (S X) := by unfold S; fun_prop

lemma energy (X : ℕ) : ∫ t in Set.Icc (0:ℝ) 1, ‖S X t‖^2 ≤
    (Real.log 4+4)*X*Real.log X := by
  have hset : Icc 1 X = (range (X+1)).erase 0 := by ext n; simp <;> omega
  have hs (t) : S X t = ∑ k ∈ range (X+1), (ArithmeticFunction.vonMangoldt k : ℂ) *
      Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I) := by
    unfold S
    rw [hset, ← sum_erase_add _ (by simp : 0 ∈ range (X+1)) (f := fun k => (ArithmeticFunction.vonMangoldt k : ℂ) * Complex.exp (((2*Real.pi*((k:ℝ)*t):ℝ):ℂ)*Complex.I))]
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul, add_zero]
    apply sum_congr rfl; intro k _
    congr 2
    push_cast
    ring
  simp_rw [hs]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  rw [Conjectures.Goldbach.ContinuousParseval X ArithmeticFunction.vonMangoldt]
  have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at hpsi
  have hset' : Icc 0 X = range (X+1) := by ext n; simp <;> omega
  rw [hset'] at hpsi
  calc _ ≤ ∑ n ∈ range (X+1), ArithmeticFunction.vonMangoldt n * Real.log X := by
         apply sum_le_sum; intro n hn
         by_cases h : n = 0
         · simp [h]
         · rw [pow_two]
           exact mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
             (Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ X from by have := mem_range.mp hn; omega)))) ArithmeticFunction.vonMangoldt_nonneg
       _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hpsi (Real.log_natCast_nonneg X)

end MVMinor
namespace MVMinor

lemma approx (X Q : ℕ) (α : ℝ) (hQ : 1 ≤ Q) (hXQ : Q ≤ X)
    (hm : ∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → a.natAbs.Coprime q →
      (Q:ℝ)/((q:ℝ)*X) < |α-(a:ℝ)/(q:ℝ)|) :
    ∃ (a : ℤ) (q : ℕ), Q < q ∧ (q:ℝ) ≤ (X:ℝ)/Q ∧ a.natAbs.Coprime q ∧
      |α-(a:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ)^2 := by
  have hp : (0:ℝ)<Q := by exact_mod_cast hQ
  have hx : (0:ℝ)<X := by exact_mod_cast (hQ.trans hXQ)
  let B := ⌊(X:ℝ)/Q⌋₊
  have hB : 0 < B := (Nat.one_le_floor_iff ((X:ℝ)/Q)).2 ((one_le_div hp).2 (by exact_mod_cast hXQ))
  obtain ⟨r,hr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hB
  have hpos : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have hrat : (r:ℝ) = (r.num:ℝ)/(r.den:ℝ) := Rat.cast_def r
  rw [hrat] at hr
  have hBd : (r.den:ℝ) ≤ (B:ℝ) := by exact_mod_cast hd
  have hlo : (B:ℝ) ≤ (X:ℝ)/Q := Nat.floor_le (by positivity)
  have hup : (X:ℝ)/Q < (B:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨r.num,r.den,?_,hBd.trans hlo,r.reduced,hr.trans ?_⟩
  · by_contra! h
    have hh := hm r.den r.num r.den_pos h r.reduced
    have h1 : (X:ℝ) < ((B:ℝ)+1)*Q := (div_lt_iff₀ hp).mp hup
    have h2 : 1/(((B:ℝ)+1)*r.den) ≤ (Q:ℝ)/((r.den:ℝ)*X) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1.le hpos.le]
    exact hh.not_ge (hr.trans h2)
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hBd hpos.le]

end MVMinor

open MVMinor MeasureTheory

theorem Conjectures.Goldbach.MontgomeryVaughan1975MinorArcParsevalL2Bound : (letI := Classical.propDecidable;
∃ (C : ℝ), 0 < C ∧
  ∀ (X Q : ℕ),
    4 ≤ X → 1 ≤ Q → (Q : ℝ) ≤ Real.sqrt (X : ℝ) →
    (let S : ℝ → ℂ := fun α =>
       ∑ n ∈ Finset.Icc 1 X,
         ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
           Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
     let minor_arcs : Set ℝ := {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧
       ∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → Nat.Coprime a.natAbs q →
         (Q : ℝ) / ((q : ℝ) * (X : ℝ)) < |α - (a : ℝ) / (q : ℝ)|};
     MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume minor_arcs)
       (fun α : ℝ => ‖S α‖ ^ 4) ≤
       C * (X : ℝ) * ((Real.log (X : ℝ)) ^ 9) *
         (((X : ℝ) ^ 2) / (Q : ℝ) +
          ((X : ℝ) ^ ((8 : ℝ) / 5)) +
          (X : ℝ) * (Q : ℝ)))) := by
  classical
  obtain ⟨C,hC,hc⟩ := Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.1
  refine ⟨6*C^2*(Real.log 4+4), by positivity, ?_⟩
  intro X Q hX hQ hQX
  let R : Set ℝ := {α | 0 ≤ α ∧ α ≤ 1 ∧ ∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → a.natAbs.Coprime q →
     (Q:ℝ)/((q:ℝ)*X) < |α-(a:ℝ)/(q:ℝ)|}
  let L := Real.log (X:ℝ)
  let D := (X:ℝ)^2/Q + (X:ℝ)^(8/5:ℝ) + (X:ℝ)*Q
  let K := 6*C^2*L^8*D
  have hx : 0 < (X:ℝ) := by positivity
  have hqpos : 0 < (Q:ℝ) := by positivity
  have hk : 0 ≤ K := by dsimp [K,D]; positivity
  have hQle : Q ≤ X := by
    have hh := Real.sq_sqrt hx.le
    have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    exact_mod_cast (hQX.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx1)))
  have hpoint (t) (ht : t ∈ R) : ‖S X t‖^2 ≤ K := by
    obtain ⟨a,q,hq,hq',hcop,hd⟩ := approx X Q t hQ hQle ht.2.2
    have h := hc (X:ℝ) t a q (by exact_mod_cast (show 3 ≤ X by omega)) (by omega) hcop hd
    rw [Nat.floor_natCast] at h
    have he : S X t = ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2*(Real.pi:ℂ)*Complex.I*((t*(n:ℝ):ℝ):ℂ)) := by
      unfold S
      apply Finset.sum_congr rfl; intro n _
      congr 2
      push_cast
      ring
    rw [← he] at h
    exact point _ _ _ _ _ _ hx (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hq)) hqpos hC.le (norm_nonneg _) (by exact_mod_cast hq.le) hq' h
  have hsub : R ⊆ Set.Icc 0 1 := fun t ht => ⟨ht.1,ht.2.1⟩
  have hmeas : MeasurableSet R := by
    dsimp [R]
    simp only [Set.setOf_and,Set.setOf_forall]
    measurability
  have integ (k : ℕ) : IntegrableOn (fun t => ‖S X t‖^k) (Set.Icc 0 1) := ((cont X).norm.pow k).integrableOn_Icc
  change (∫ t in R, ‖S X t‖ ^ 4) ≤ _
  calc _ ≤ ∫ t in R, K*‖S X t‖^2 := by
         apply setIntegral_mono_on ((integ 4).mono_set hsub) (((integ 2).mono_set hsub).const_mul K) hmeas
         intro t ht
         calc _ = ‖S X t‖^2 * ‖S X t‖^2 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (hpoint t ht) (sq_nonneg _)
       _ = K * ∫ t in R, ‖S X t‖^2 := integral_const_mul ..
       _ ≤ K * ∫ t in Set.Icc (0:ℝ) 1, ‖S X t‖^2 := by
         apply mul_le_mul_of_nonneg_left _ hk
         exact setIntegral_mono_set (integ 2) (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (Filter.Eventually.of_forall hsub)
       _ ≤ K * ((Real.log 4+4)*X*Real.log X) := mul_le_mul_of_nonneg_left (energy X) hk
       _ = _ := by dsimp [K,L,D]; ring

