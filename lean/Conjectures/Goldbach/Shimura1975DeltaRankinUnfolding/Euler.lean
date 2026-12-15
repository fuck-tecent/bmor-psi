import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Base

noncomputable section
namespace DeltaRankin
open Complex MordellHecke MordellReduction

set_option maxHeartbeats 1600000 in
lemma gen (b : ℕ → ℂ) (A P x : ℂ) (h0 : b 0 = 1) (h1 : b 1 = A)
    (recb : ∀ n, b (n+2) = A*b (n+1) - P*b n)
    (hs : Summable fun n => b n ^ 2 * x ^ n) :
    (∑' n, b n ^ 2 * x ^ n) * ((1-P*x)*(1-(A^2-2*P)*x+(P*x)^2)) = 1+P*x := by
  let f (n : ℕ) := b n ^ 2 * x ^ n
  have ht (j : ℕ) : Summable fun n => f (n+j) := (summable_nat_add_iff j).mpr hs
  have H : (fun n => f (n+3)) = fun n =>
      (A^2-P)*x * f (n+2) - P*(A^2-P)*x^2 * f (n+1) + P^3*x^3 * f n := by
    funext n
    unfold f
    rw [recb (n+1), recb n, pow_add, pow_add, pow_add]
    ring
  have hh := congrArg (fun g : ℕ → ℂ => ∑' n, g n) H
  rw [((ht 2 |>.mul_left _).sub (ht 1 |>.mul_left _)).tsum_add (hs.mul_left _),
    (ht 2 |>.mul_left _).tsum_sub (ht 1 |>.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_mul_left] at hh
  change Summable f at hs
  have t0 : ∑' n, f (n+1) = (∑' n, f n) - f 0 := by rw [hs.tsum_eq_zero_add]; ring
  have t1 : ∑' n, f (n+2) = (∑' n, f (n+1)) - f 1 := by rw [(ht 1).tsum_eq_zero_add]; ring
  have t2 : ∑' n, f (n+3) = (∑' n, f (n+2)) - f 2 := by rw [(ht 2).tsum_eq_zero_add]; ring
  rw [t2, t1, t0] at hh
  unfold f at hh
  rw [h0,h1,recb 0, h0, show 0+1=1 by rfl,h1] at hh
  linear_combination hh

def den (s : ℂ) (p : ℕ) :=
  let u := (p : ℂ) ^ (-s)
  (1 - u) * (1 - ((a p)^2 / (p : ℂ)^11 - 2) * u + u^2)

lemma alg (A P x u t : ℂ) (hp : P ≠ 0) (hu : P*x=u)
    (h : t * ((1-P*x)*(1-(A^2-2*P)*x+(P*x)^2)) = 1+P*x) :
    t * ((1-u)*(1-(A^2/P-2)*u+u^2)) = 1+u := by
  rw [←hu, show (A^2/P-2)*(P*x) = (A^2-2*P)*x by field_simp]
  exact h

lemma local_eq {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, coef s (p^k)) * den s p = 1 + (p : ℂ)^(-s) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let b (n : ℕ) := a (p^n)
  have hr (n : ℕ) : b (n+2) = a p*b (n+1) - (p:ℂ)^11*b n := by
    have h := fourierRecurrence hp (p^(n+1))
    rw [if_pos (dvd_pow_self p (Nat.succ_ne_zero _)), pow_succ' p n,
      Nat.mul_div_cancel_left _ hp.pos] at h
    unfold b
    rw [pow_succ' p (n+1), pow_succ' p n]
    exact eq_sub_of_add_eq h
  let x := ((p:ℂ)^(s+11))⁻¹
  have e : (fun k : ℕ => coef s (p^k)) = fun k => b k ^ 2 * x ^ k := by
    funext k
    simp only [coef,b,x, Nat.cast_pow, ← natCast_cpow_natCast_mul, mul_comm (k:ℂ),
      cpow_mul_nat,inv_pow,div_eq_mul_inv]
  have he := (csum hs).comp_injective (pow_right_strictMono₀ hp.one_lt).injective
  change Summable (fun k : ℕ => coef s (p^k)) at he
  rw [e] at he ⊢
  have h := gen b (a p) ((p:ℂ)^11) x (by simp [b]) (by simp [b]) hr he
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu : (p:ℂ)^11 * x = (p:ℂ)^(-s) := by
    unfold x
    rw [cpow_add _ _ hp0, cpow_neg, show (11:ℂ) = ((11:ℕ):ℂ) by norm_num, cpow_natCast,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul]
  exact alg (a p) _ x _ _ (pow_ne_zero _ hp0) hu h

def fac (s : ℂ) (p : ℕ) :=
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)

lemma ratio {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) (d t : ℂ)
    (hh : t * d = 1 + (p:ℂ)^(-s)) :
    t * (1 - (p:ℂ)^(-(2*s)))⁻¹ / (1-(p:ℂ)^(-s))⁻¹ = d⁻¹ := by
  let u := (p:ℂ)^(-s)
  have hun : ‖u‖ < 1 := by
    rw [show u = _ from rfl, norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have h1 : 1-u ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h, norm_one] at hun; exact lt_irrefl _ hun
  have h2 : 1+u ≠ 0 := fun h => by
    rw [show u = -1 by linear_combination h, norm_neg, norm_one] at hun
    exact lt_irrefl _ hun
  have ht : (p:ℂ)^(-(2*s)) = u^2 := by
    unfold u
    rw [← cpow_mul_nat, show -(2*s) = -s * ((2:ℕ):ℂ) by push_cast; ring]
  have hd := right_ne_zero_of_mul (hh.trans_ne h2)
  change t * (1 - (p:ℂ)^(-(2*s)))⁻¹ / (1-u)⁻¹ = d⁻¹
  rw [ht, show 1-u^2=(1-u)*(1+u) by ring, div_inv_eq_mul, (eq_div_iff hd).mpr hh]
  change (1+u)/d * ((1-u)*(1+u))⁻¹ * (1-u) = d⁻¹
  field_simp

lemma facid (s : ℂ) : fac s = {p : ℕ | p.Prime}.mulIndicator (fun p => (den s p)⁻¹) := by
  funext p
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
    unfold den fac
    rw [if_pos hp, aeq p hp.pos]
  · rw [Set.mulIndicator_of_notMem hp]
    unfold fac
    rw [if_neg hp]

lemma cm (s : ℂ) {m n : ℕ} (hc : m.Coprime n) : coef s (m*n) = coef s m * coef s n := by
  unfold coef
  rw [av m n hc, Nat.cast_mul, natCast_mul_natCast_cpow, mul_pow, mul_div_mul_comm]

lemma ep {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' e, coef s (p.val ^ e)) (series s) :=
  EulerProduct.eulerProduct_hasProd (f := coef s) (by simp [coef]) (cm s)
    (csum hs).norm (by simp [coef])

lemma epAux {s : ℂ} (hs : 1 < s.re) (v d : ℕ → ℂ) (b : ℂ)
    (hp : HasProd (fun p : Nat.Primes => v p.val) b)
    (he : ∀ p : ℕ, p.Prime → v p * d p = 1 + (p:ℂ)^(-s)) :
    HasProd ({p : ℕ | p.Prime}.mulIndicator (fun p => (d p)⁻¹))
      (b * riemannZeta (2*s) / riemannZeta s) := by
  have hz := (hp.mul (riemannZeta_eulerProduct_hasProd (s := 2*s) (by simp; linarith))).div₀
    (riemannZeta_eulerProduct_hasProd hs) (riemannZeta_ne_zero_of_one_lt_re hs)
  apply hasProd_subtype_iff_mulIndicator.mp
  exact hz.congr_fun fun p => (ratio hs p _ _ (he p.val p.property)).symm

lemma euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fac s) (series s * riemannZeta (2*s) / riemannZeta s) := by
  rw [facid]
  exact epAux hs (fun p => ∑' e : ℕ, coef s (p ^ e)) (den s) (series s) (ep hs) (local_eq hs)
