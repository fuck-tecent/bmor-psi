import Mathlib
import Conjectures.Goldbach.Anon01Hecke
import Conjectures.Goldbach.Ms01PiltzPowerSubmultAndDivisorMoment

-- Normalize the discriminant coefficients and bound them by the divisor function.
-- The Hecke recurrence also controls prime powers.
noncomputable section
open UpperHalfPlane ModularForm Finset Filter
open scoped MatrixGroups
namespace DeltaMean

def tau (n : ℕ) := (DeltaProof.poly n).coeff (n-1)
def W (n : ℕ) := ((tau n : ℝ) / (n : ℝ) ^ (11/2 : ℝ))^2

lemma nonneg (n : ℕ) : 0 ≤ W n := sq_nonneg _

lemma normalized (n : ℕ) : W n = (tau n : ℝ)^2 / (n : ℝ)^11 := by
  unfold W
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

lemma multiplicative (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
    W (a*b) = W a * W b := by
  unfold W tau
  rw [DeltaProof.raw a b ha hb hc, Int.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← div_mul_div_comm, mul_pow]

lemma rawBound : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    ∑ n ∈ Ioc 0 X, (tau n : ℝ)^2 ≤ C * ((X:ℝ)+1)^12 := by
  obtain ⟨C,hC⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
      (k := 12) (Γ := 𝒮ℒ) CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun X => ?_⟩
  have hx := hC (X+1)
  rw [CuspForm.coe_discriminant, Nat.cast_add, Nat.cast_one] at hx
  change ∑ n ∈ range (X+1), ‖DeltaProof.t n‖ ^ 2 ≤ _ at hx
  calc
    _ = ∑ n ∈ Ioc 0 X, ‖DeltaProof.t n‖ ^ 2 := by
      refine sum_congr rfl fun n hn => ?_
      rw [DeltaProof.tpoly n (mem_Ioc.mp hn).1, Complex.norm_intCast, sq_abs]
      rfl
    _ ≤ ∑ n ∈ range (X+1), ‖DeltaProof.t n‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg
        (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2))
        (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

lemma mean : ∃ B : ℝ, 0 < B ∧ ∀ X : ℕ, ∑ n ∈ Ioc 0 X, W n ≤ B * X := by
  obtain ⟨C,hC,h⟩ := rawBound
  let D := C * 2^23
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2 * D, by positivity, ?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases X.eq_zero_or_pos with rfl | hX
    · simp
    have xp : 0 < (X:ℝ) := by exact_mod_cast hX
    have x1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
    have lower : (↑(X/2:ℕ) : ℝ)*2 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 2
    have hi : ∑ n ∈ Ioc (X/2) X, W n ≤ D * X := by
      calc
        _ ≤ ∑ n ∈ Ioc (X/2) X, (tau n : ℝ)^2 / ((X:ℝ)/2)^11 := by
          refine sum_le_sum fun n hn => ?_
          rw [normalized]
          have hn' := (mem_Ioc.mp hn).1
          have hn2 : (X:ℝ) ≤ n * 2 := by exact_mod_cast (show X ≤ n*2 by omega)
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ ≤ C * (2 * (X:ℝ))^12 / ((X:ℝ)/2)^11 := by
          rw [← sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine le_trans ?_ ((h X).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le))
          exact sum_le_sum_of_subset_of_nonneg
            (fun n hn => mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,
              (mem_Ioc.mp hn).2⟩) (fun _ _ _ => sq_nonneg _)
        _ = D * X := by unfold D; field_simp
    rw [← sum_Ioc_consecutive W (Nat.zero_le (X/2)) (Nat.div_le_self X 2)]
    have lo := ih (X/2) (by omega)
    linarith only [lo, hi, mul_le_mul_of_nonneg_left lower hd.le]

lemma mu_eq (n : ℕ) :
    (if Squarefree n then (-1:ℝ)^n.primeFactorsList.length else 0) =
      (ArithmeticFunction.moebius n : ℝ) := by
  by_cases h : Squarefree n
  · rw [ite_eq_left h, ArithmeticFunction.moebius_apply_of_squarefree h,
      ArithmeticFunction.cardFactors_apply]
    push_cast
    rfl
  · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h, Int.cast_zero]

lemma linear : ∃ C : ℝ, 0 < C ∧ ∀ h X : ℕ,
    |∑ n ∈ Icc 1 X, W n * (ArithmeticFunction.moebius (n+h) : ℝ)| ≤ C * X := by
  obtain ⟨C,hC,H⟩ := mean
  refine ⟨C,hC,fun h X => ?_⟩
  rw [show Icc 1 X = Ioc 0 X by ext n; simp; omega]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (H X))
  intro n _
  rw [abs_mul, abs_of_nonneg (nonneg _)]
  exact mul_le_of_le_one_right (nonneg _) (by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n+h)))

theorem largeEpsilon : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 1/2 ≤ ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |∑ n ∈ Finset.Icc 1 X, (a n)^2 * (if Squarefree (n+h) then l (n+h) else 0)| ≤ C * X * Real.log X ^ (-1/2+ε)) := by
  intro τ a l h _ ε he
  obtain ⟨C,hC,H⟩ := linear
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨C,hC,N,fun X hX => ?_⟩
  dsimp only [l]
  simp_rw [mu_eq]
  exact (H h X).trans (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (hN X hX) (by linarith)))

end DeltaMean
end

noncomputable section
open Finset DeltaProof
namespace DeltaMean

def PrimeBound : Prop := ∀ p : ℕ, p.Prime → tau p ^ 2 ≤ 4 * (p:ℤ)^11

lemma tau_one : tau 1 = 1 := by
  simp [tau, poly, Polynomial.coeff_zero_eq_eval_zero]

lemma recursion {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p^(k+2)) = tau p * tau (p^(k+1)) - (p:ℤ)^11 * tau (p^k) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (form p)
  have he (z : UpperHalfPlane) : H p z = c * D z := DFunLike.congr_fun hc.symm z
  have h1 := relation c he 1
  have t1 : t 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
  simp only [dil, hp.not_dvd_one, ite_false, mul_zero, zero_add, mul_one, t1] at h1
  have h := relation c he (p^(k+1))
  rw [← h1, dil, ite_eq_left (dvd_pow_self p (Nat.succ_ne_zero k)),
    show p^(k+1)/p = p^k by rw [pow_succ, Nat.mul_div_cancel _ hp.pos], ← pow_succ' p (k+1)] at h
  have hh : t (p^(k+2)) = t p * t (p^(k+1)) - (p:ℂ)^11 * t (p^k) := by
    apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination h
  rw [tpoly _ (pow_pos hp.pos _), tpoly _ hp.pos, tpoly _ (pow_pos hp.pos _),
    tpoly _ (pow_pos hp.pos _)] at hh
  unfold tau
  exact_mod_cast hh

def a (n : ℕ) := (tau n : ℝ) / (n:ℝ)^(11/2:ℝ)

lemma normalized_rec {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p^(k+2)) = a p * a (p^(k+1)) - a (p^k) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast hp0.le]
    norm_num
  unfold a
  rw [recursion hp]
  push_cast
  have hr (r : ℕ) : ((p:ℝ)^r)^(11/2:ℝ) = ((p:ℝ)^(11/2:ℝ))^r := by
    rw [← Real.rpow_natCast_mul hp0.le, mul_comm, Real.rpow_mul_natCast hp0.le]
  rw [hr, hr, hr, ← h]
  have hpos : 0 < (p:ℝ)^(11/2:ℝ) := by positivity
  field_simp
  ring

lemma cheb {x : ℝ} (hx : x^2 ≤ 4) (v : ℕ → ℝ) (h0 : v 0 = 1) (h1 : v 1 = x)
    (hr : ∀ k, v (k+2) = x * v (k+1) - v k) (n : ℕ) :
    |v n| ≤ (n:ℝ) + 1 := by
  have inv (k : ℕ) : v (k+1)^2 - x*v (k+1)*v k + v k^2 = 1 := by
    induction k with
    | zero => rw [h0, zero_add, h1]; ring
    | succ k ih => rw [hr]; linear_combination ih
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    have hres : |v (k+1) - x / 2 * v k| ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      nlinarith only [inv k, mul_le_mul_of_nonneg_right hx (sq_nonneg (v k))]
    have hhalf : |x / 2| ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
      nlinarith
    have hb := mul_le_mul hhalf ih (abs_nonneg _) zero_le_one
    rw [← abs_mul, one_mul] at hb
    have htri := abs_add_le (v (k+1) - x / 2 * v k) (x / 2 * v k)
    rw [sub_add_cancel] at htri
    push_cast
    linarith

theorem envelope (hd : PrimeBound) (n : ℕ) (hn : 0 < n) :
    W n ≤ (n.divisors.card:ℝ)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    have h : a p ^ 2 ≤ 4 := by
      change W p ≤ 4
      rw [normalized, div_le_iff₀ (by exact pow_pos (Nat.cast_pos.mpr hp.pos) _)]
      exact_mod_cast hd p hp
    have hh := cheb h (fun i => a (p^i)) (by simp [a, tau_one]) (by simp)
      (normalized_rec hp) k
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    push_cast
    change a (p^k)^2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hh 2
  | coprime m n hm hn hc ih jh =>
    rw [multiplicative _ _ (by omega) (by omega) hc, hc.card_divisors_mul, Nat.cast_mul, mul_pow]
    exact mul_le_mul (ih (by omega)) (jh (by omega)) (nonneg n) (sq_nonneg _)

end DeltaMean
end

-- Character orthogonality applied to the divisor count isolates each value j.
-- The uniform bounded test estimate pays for j up to K. For the rest use the fourth moment.
noncomputable section
open Finset
open scoped Classical
namespace DeltaTransfer

def d (n : ℕ) := n.divisors.card

def Cancellation (s : Finset ℕ) (g : ℕ → ℂ) (R : ℝ) : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → f 1 = 1 →
    (∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b) →
      ‖∑ n ∈ s, f n * g n‖ ≤ R

lemma d_pos {n : ℕ} (h : 0 < n) : 0 < d n :=
  card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr h.ne'⟩

lemma fibre {s : Finset ℕ} {g : ℕ → ℂ} {R : ℝ}
    (hc : Cancellation s g R)
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (h1 : u 1 = 1)
    (hm : ∀ a b : ℕ, a.Coprime b → u (a*b) = u a * u b)
    {j : ℕ} (hj : 0 < j) :
    ‖∑ n ∈ s.filter (fun n => d n = j), u n * g n‖ ≤ R := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (s.sup d + j + 1)
  have : NeZero q := ⟨hp.ne_zero⟩
  have hjq : j < q := by omega
  have hunit := (ZMod.isUnit_iff_coprime j q).mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj hjq)).symm
  let v (χ : DirichletCharacter ℂ q) (n : ℕ) := u n * χ (d n : ZMod q)
  have hv (χ : DirichletCharacter ℂ q) : ‖∑ n ∈ s, v χ n * g n‖ ≤ R := by
    apply hc
    · intro n
      unfold v
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu n)).trans (χ.norm_le_one _)
    · simp [v, h1, d]
    · intro a b hab
      unfold v d
      rw [hm a b hab, hab.card_divisors_mul, Nat.cast_mul, map_mul]
      ring
  have hsum : (q.totient : ℂ) * (∑ n ∈ s.filter (fun n => d n = j), u n * g n) =
      ∑ χ : DirichletCharacter ℂ q, χ (j : ZMod q)⁻¹ * ∑ n ∈ s, v χ n * g n := by
    simp only [sum_filter, Finset.mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun n hn => ?_
    have hl : d n ≤ s.sup d := le_sup hn
    have hnq : d n < q := by omega
    have he : (j : ZMod q) = (d n : ZMod q) ↔ d n = j := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hjq, Nat.mod_eq_of_lt hnq, eq_comm]
    simp only [show ∀ χ : DirichletCharacter ℂ q, χ (j : ZMod q)⁻¹ * (v χ n * g n) =
      χ (j : ZMod q)⁻¹ * χ (d n : ZMod q) * (u n * g n) from fun χ => by unfold v; ring,
      ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, he]
    split <;> simp
  have hpos : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp.pos)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [← Complex.norm_natCast, ← norm_mul, hsum]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => R) ?_).trans_eq (by simp [hcard])
  intro χ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (hv χ)


lemma transfer {s : Finset ℕ} {g : ℕ → ℂ} {R K : ℝ}
    (hs : ∀ n ∈ s, 0 < n) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hR : 0 ≤ R) (hK : 0 < K) (hc : Cancellation s g R)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ (d n : ℝ)^2) (h1 : w 1 = 1)
    (hm : ∀ a b : ℕ, a.Coprime b → w (a*b) = w a * w b) :
    ‖∑ n ∈ s, w n * g n‖ ≤ K^3 * R + (∑ n ∈ s, (d n : ℝ)^4) / K^2 := by
  let u (n : ℕ) := w n / (d n : ℂ)^2
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    unfold u
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (hw n) (sq_nonneg _)
  have hu1 : u 1 = 1 := by simp [u,d,h1]
  have hum (a b : ℕ) (hab : a.Coprime b) : u (a*b) = u a * u b := by
    unfold u d
    rw [hm a b hab, hab.card_divisors_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]
  let low := fun n => (d n:ℝ) ≤ K
  rw [← sum_filter_add_sum_filter_not s low]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hmap : ∀ n ∈ s.filter low, d n ∈ Icc 1 ⌊K⌋₊ := by
      intro n hn
      obtain ⟨hn,ht⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨d_pos (hs n hn), Nat.le_floor ht⟩
    rw [← sum_fiberwise_of_maps_to hmap]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => K^2 * R) ?_).trans ?_
    · intro j hj
      obtain ⟨hj0,hjK⟩ := mem_Icc.mp hj
      have hjK' := (Nat.le_floor_iff hK.le).mp hjK
      have heq : (s.filter low).filter (fun n => d n = j) = s.filter (fun n => d n = j) := by
        ext n
        simp only [mem_filter,low]
        grind
      rw [heq]
      have hsum : ∑ n ∈ s.filter (fun n => d n = j), w n * g n =
          (j : ℂ)^2 * ∑ n ∈ s.filter (fun n => d n = j), u n * g n := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
        unfold u
        rw [(mem_filter.mp hn).2]
        field_simp
      rw [hsum, norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hjK' 2) (fibre hc u hu hu1 hum hj0)
        (norm_nonneg _) (sq_nonneg K)
    · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le hK.le) (by positivity : 0 ≤ K^2 * R)).trans_eq
        (by ring)
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_div]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => ¬low n) s)
      (fun _ _ _ => by positivity))
    refine sum_le_sum fun n hn => ?_
    have ht : K < (d n : ℝ) := lt_of_not_ge (mem_filter.mp hn).2
    rw [norm_mul]
    refine ((mul_le_of_le_one_right (norm_nonneg _) (hg n)).trans (hw n)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le ht.le 2)
      (sq_nonneg _)).trans_eq (by ring)

end DeltaTransfer
end

noncomputable section
open Finset DeltaMean
open scoped Classical
namespace DeltaTransfer

lemma two_tuples {n : ℕ} (hn : 1 ≤ n) : d n ≤ EP.D 2 n := by
  rw [EP.count_tuples,d,← Fintype.card_coe]
  let u (m : n.divisors) : Icc 1 n := ⟨m.val, mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors m.property,Nat.le_of_dvd hn (Nat.mem_divisors.mp m.property).1⟩⟩
  let v (m : n.divisors) : Icc 1 n := ⟨n/m.val, mem_Icc.mpr
    ⟨Nat.div_pos (mem_Icc.mp (u m).property).2 (mem_Icc.mp (u m).property).1,
     Nat.div_le_self _ _⟩⟩
  let f : (m : n.divisors) → EP.Tuples 2 n := fun m => ⟨![u m,v m], by
    rw [Fin.prod_univ_two]
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp m.property).1⟩
  apply Fintype.card_le_of_injective f
  intro i j hij
  exact Subtype.ext (congrArg (fun y : EP.Tuples 2 n => (y.val 0).val) hij)

lemma moment {X : ℕ} (hX : 1 ≤ X) :
    (∑ n ∈ Icc 1 X, (d n : ℝ)^4) ≤ (X:ℝ) * (1 + Real.log X)^15 := by
  refine le_trans (sum_le_sum ?_) (EP.sum_bound 16 X (by decide) hX)
  intro n hn
  have hp := (mem_Icc.mp hn).1
  exact_mod_cast (Nat.pow_le_pow_left (two_tuples hp) 4).trans
    (EP.power 2 4 n (by decide) (by decide) hp)

def mob (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)
lemma mob_le (n : ℕ) : ‖mob n‖ ≤ 1 := by
  rw [mob, Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

lemma complex_le (hd : PrimeBound) (n : ℕ) : ‖(W n : ℂ)‖ ≤ (d n : ℝ)^2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg n)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [d,normalized]
  · exact envelope hd n hn

lemma weight_mul (m n : ℕ) (hc : m.Coprime n) : (W (m*n):ℂ) = W m * (W n:ℂ) := by
  rcases m.eq_zero_or_pos with rfl|hm
  · simp [normalized]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [normalized]
  rw [multiplicative _ _ hm hn hc,Complex.ofReal_mul]

lemma result {X h : ℕ} {R K : ℝ} {s : Finset ℕ} (hd : PrimeBound) (hx : 1 ≤ X)
    (hs : s ⊆ Icc 1 X) (hR : 0 ≤ R) (hK : 0 < K)
    (hc : Cancellation s (fun n => mob (n+h)) R) :
    |∑ n ∈ s, W n * (ArithmeticFunction.moebius (n+h) : ℝ)| ≤
      K^3 * R + (X:ℝ) * (1+Real.log X)^15 / K^2 := by
  have hm : (∑ n ∈ s, (d n:ℝ)^4) ≤ (X:ℝ) * (1+Real.log X)^15 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (moment hx)
  rw [← Real.norm_eq_abs,← Complex.norm_real, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,Complex.ofReal_intCast]
  exact (transfer (fun n hn => (mem_Icc.mp (hs hn)).1) (fun n => mob_le (n+h))
    hR hK hc _ (complex_le hd) (by simp [W,tau_one]) weight_mul).trans
      (add_le_add_right (div_le_div_of_nonneg_right hm (sq_nonneg _)) _)

end DeltaTransfer
end

noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaTransfer

abbrev PoolPredicate := ℝ → ℕ → ℕ → ℕ → Prop

def TypicalEstimate (P : PoolPredicate) : Prop :=
  ∀ {η : ℝ}, 0 < η → η < 1 → ∃ k : ℕ, 1 ≤ k ∧
  ∀ᶠ H : ℕ in atTop, ∀ X h : ℕ, 1 + X + h ≤ H → 1 ≤ h → h ∣ H →
    (h : ℝ) ≤ Real.log H →
    Cancellation ((Icc 1 X).filter (P η H k)) (fun n => mob (n+h))
      (2 * ((H:ℝ)/(Real.log H)^26))

def Exceptional (P : PoolPredicate) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ η : ℝ, 0 < η ∧ η < 1 ∧
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
    ∑ n ∈ (Icc 1 H).filter (fun n => ¬ P η H k n), W n ≤
      C * H * Real.log H ^ (-1/2+ε)

lemma budget {X H L : ℝ} (hx : 0 ≤ X) (hxH : X ≤ H) (hl : 1 ≤ L) (hx1 : 1 ≤ X)
    (hu : Real.log X ≤ L) :
    (L^8)^3 * (2 * (H / L^26)) + X * (1+Real.log X)^15 / (L^8)^2 ≤
    32770 * H / L := by
  have hl' : 0 < L := by linarith
  have hn : 0 ≤ H := hx.trans hxH
  have hp := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hx1))
    (by linarith : 1+Real.log X ≤ 2*L) 15
  have hn' := mul_le_mul hxH hp (by have := Real.log_nonneg hx1; positivity) hn
  calc
    _ ≤ (L^8)^3 * (2 * (H / L^26)) + H * (2*L)^15 / (L^8)^2 :=
      by exact add_le_add_right (div_le_div_of_nonneg_right hn' (by positivity)) _
    _ = 2 * H / L^2 + 32768 * H / L := by field_simp; ring
    _ ≤ 2 * H / L + 32768 * H / L := by
      gcongr
      exact le_self_pow₀ hl (by decide)
    _ = _ := by ring

lemma split_bound {X H h : ℕ} {P : ℕ → Prop} {ε C : ℝ}
    (hd : PrimeBound) (hx : 1 ≤ X) (hxH : X ≤ H) (hl : 1 ≤ Real.log H)
    (he : 0 < ε)
    (hc : Cancellation ((Icc 1 X).filter P) (fun n => mob (n+h)) (2*((H:ℝ)/(Real.log H)^26)))
    (ha : ∑ n ∈ (Icc 1 H).filter (fun n => ¬ P n), W n ≤ C * H * Real.log H ^ (-1/2+ε)) :
    |∑ n ∈ Icc 1 X, W n * (ArithmeticFunction.moebius (n+h) : ℝ)| ≤
      (32770 + C) * H * Real.log H ^ (-1/2+ε) := by
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx2 : (X:ℝ) ≤ H := by exact_mod_cast hxH
  have hl' : 0 < Real.log H := by linarith
  rw [← sum_filter_add_sum_filter_not _ P, add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (result hd hx (filter_subset _ _) (by positivity) (show 0 < (Real.log H)^8 by positivity) hc).trans ?_
    refine (budget (Nat.cast_nonneg _) hx2 hl hx1 (Real.log_le_log (by linarith) hx2)).trans ?_
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by positivity)
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g := W) ?_) (le_trans ?_ ha))
    · intro n _
      rw [abs_mul,abs_of_nonneg (nonneg n)]
      exact mul_le_of_le_one_right (nonneg n) (show |(ArithmeticFunction.moebius (n+h):ℝ)| ≤ 1 by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n+h)))
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc le_rfl hxH))
        (fun n _ _ => nonneg n)

theorem reduction (hd : PrimeBound) {P : PoolPredicate} (ht : TypicalEstimate P) (ha : Exceptional P) : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    let l := fun n : ℕ => (-1 : ℝ)^n.primeFactorsList.length
    ∀ h : ℕ, 0 < h → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → |∑ n ∈ Finset.Icc 1 X, (a n)^2 * (if Squarefree (n+h) then l (n+h) else 0)| ≤ C * X * Real.log X ^ (-1/2+ε)) := by
  intro τ a l h hh ε he
  by_cases hl : 1/2 ≤ ε
  · exact largeEpsilon h hh ε hl
  obtain ⟨η,hη,hη',hm⟩ := ha ε he (lt_of_not_ge hl)
  obtain ⟨k,hk,hg⟩ := ht hη hη'
  obtain ⟨C,hC,hb⟩ := hm k hk
  have lim : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hg.and hb).and ((lim.eventually_ge_atTop h).and
    (eventually_ge_atTop 1)))
  refine ⟨(32770+C)*(3*h),by positivity,N,fun X hx => ?_⟩
  let H := h * (X+2)
  have hx1 := (hN X hx).2.2
  have hxH : X ≤ H := by unfold H; nlinarith
  have hsize : 1 + X + h ≤ H := by unfold H; nlinarith
  have hmax : (H:ℝ) ≤ 3*h*(X:ℝ) := by
    exact_mod_cast (show H ≤ 3*h*X by unfold H; nlinarith)
  obtain ⟨⟨htyp,hbad⟩,hlog,_⟩ := hN H (hx.trans hxH)
  have hlog' : 1 ≤ Real.log X := le_trans (by exact_mod_cast hh : (1:ℝ) ≤ h) (hN X hx).2.1
  have hcmp := Real.log_le_log (Nat.cast_pos.mpr hx1) (Nat.cast_le.mpr hxH)
  have main := split_bound hd hx1 hxH (hlog'.trans hcmp) he
    (htyp X h hsize hh (dvd_mul_right h _) hlog) hbad
  dsimp only [l]
  simp_rw [mu_eq]
  refine main.trans ?_
  rw [mul_assoc (32770+C) (3*h)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hmax (by positivity))
    (Real.rpow_le_rpow_of_nonpos (by linarith) hcmp (by linarith)) (by positivity) (by positivity)

end DeltaTransfer
end
