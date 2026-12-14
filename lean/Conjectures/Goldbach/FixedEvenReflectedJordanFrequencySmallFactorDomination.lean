import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/- At most one prescribed prime is erased. Above the low cutoff we pair each
   subset with its complement, so a product of size at most the square root
   suffices. Below it we average hard exclusions. The sieve therefore only
   needs moduli of size at most x^(3/4), including the prescribed prime. -/

open Finset
noncomputable section
namespace ReflectedJordan

lemma marked (S : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ p ∈ S, 0 ≤ f p) (hle : ∀ p ∈ S, f p ≤ g p) :
    (∑ p ∈ S, (g p - f p) * ∏ q ∈ S.erase p, f q) + ∏ q ∈ S, f q ≤
      ∏ q ∈ S, g q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h0 := hf a (mem_insert_self ..)
    have h1 := hle a (mem_insert_self ..)
    have h2 := fun p (hp : p ∈ S) => hf p (mem_insert_of_mem hp)
    have h3 := fun p (hp : p ∈ S) => hle p (mem_insert_of_mem hp)
    have hprod := prod_le_prod₀ h2 h3
    have he : (∑ p ∈ S, (g p - f p) * ∏ q ∈ (insert a S).erase p, f q) =
        f a * ∑ p ∈ S, (g p - f p) * ∏ q ∈ S.erase p, f q := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [erase_insert_of_ne (show a ≠ p from by rintro rfl; contradiction),
        prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [sum_insert ha, erase_insert ha, he, prod_insert ha, prod_insert ha]
    linarith only [mul_le_mul_of_nonneg_left (ih h2 h3) h0,
      mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr h1)]

def t (x : ℕ) (u : ℝ) := Real.log u / Real.log x
def f (x : ℕ) (R : ℝ) (p : ℕ) := min 2 (R * t x p)
def D (x : ℕ) (R : ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, f x R p

variable {x n p : ℕ} {R s : ℝ}

lemma logpos (hx : 2 ≤ x) : 0 < Real.log x :=
  Real.log_pos (by exact_mod_cast (show 1 < x by omega))

lemma tn (hx : 2 ≤ x) (hp : p.Prime) : 0 ≤ t x p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (logpos hx).le

lemma fnn (hx : 2 ≤ x) (hR : 1 ≤ R) (hp : p.Prime) : 0 ≤ f x R p :=
  le_min (by norm_num) (mul_nonneg (by linarith) (tn hx hp))

lemma fmono (hx : 2 ≤ x) (hR : 1 ≤ R) (hp : p.Prime) : f x R p ≤ f x (2*R) p :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (by linarith) (tn hx hp))

lemma ttotal (hx : 2 ≤ x) (hn : 0 < n) (hnx : n ≤ x) :
    ∑ p ∈ n.primeFactors, t x p ≤ 1 := by
  unfold t
  rw [← sum_div, div_le_iff₀ (logpos hx), one_mul]
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 0 < (p : ℝ) :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (prod_pos hp)
  rw [← Nat.cast_prod]
  exact_mod_cast (Nat.le_of_dvd hn n.prod_primeFactors_dvd).trans hnx

lemma slope (hx : 2 ≤ x) (hn : n ∈ Ioc (x/2) x) (hs : 1 ≤ s)
    (hp : p ∈ n.primeFactors) :
    1 - Real.exp (-s * t x ((x : ℝ)/(n/p : ℕ))) ≤ 2*s*t x p := by
  obtain ⟨hpn, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
  have hq : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpn.pos
  have hqr : 0 < ((n/p : ℕ) : ℝ) := by exact_mod_cast hq
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hpn.two_le
  have he : (p:ℝ) * ((n/p : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hle : (x:ℝ) / ((n/p : ℕ) : ℝ) ≤ 2 * p := by
    rw [div_le_iff₀ hqr, mul_assoc, he]
    exact_mod_cast (show x ≤ 2*n by omega)
  have hm : t x ((x:ℝ)/(n/p : ℕ)) ≤ 2 * t x p := by
    unfold t
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (logpos hx).le
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [Real.log_le_log (by norm_num) hpr]
  linarith only [Real.add_one_le_exp (-s * t x ((x : ℝ)/(n/p : ℕ))),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ s by linarith)]

lemma cofac (hx : 2 ≤ x) (hR : 1 ≤ R) (hp : p ∈ n.primeFactors) :
    D x R (n/p) ≤ 2 * ∏ q ∈ n.primeFactors.erase p, f x R q := by
  obtain ⟨hpn, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hq : 0 < n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpn.pos
  have he : n.primeFactors = insert p (n/p).primeFactors := by
    calc
      _ = (p * (n/p)).primeFactors := congrArg Nat.primeFactors (Nat.mul_div_cancel' hd).symm
      _ = _ := by rw [Nat.primeFactors_mul hpn.ne_zero hq.ne', hpn.primeFactors, singleton_union]
  unfold D
  rw [he]
  by_cases h : p ∈ (n/p).primeFactors
  · rw [insert_eq_of_mem h, ← mul_prod_erase _ _ h]
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (prod_nonneg fun q hq' =>
      fnn hx hR (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq')))
  · rw [erase_insert h]
    have hh : 0 ≤ ∏ q ∈ (n/p).primeFactors, f x R q :=
      prod_nonneg fun q hq' => fnn hx hR (Nat.prime_of_mem_primeFactors hq')
    linarith

lemma split_weight (hx : 2 ≤ x) (hR : 1 ≤ R) (hp : p.Prime) :
    t x p ≤ (f x (2*R) p - f x R p) + t x p * f x R p := by
  have ht := tn hx hp
  rcases le_total 1 (R*t x p) with h | h
  · have hf : 1 ≤ f x R p := le_min (by norm_num) h
    linarith [fmono hx hR hp, mul_le_mul_of_nonneg_left hf ht]
  · have h1 : 2*R*t x p ≤ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right hR ht
    have h3 := mul_nonneg ht (fnn hx hR hp)
    unfold f at *
    rw [min_eq_right h1, min_eq_right (show R*t x p ≤ 2 by linarith)]
    rw [min_eq_right (show R*t x p ≤ 2 by linarith)] at h3
    linarith

theorem pointwise (hx : 2 ≤ x) (hn : n ∈ Ioc (x/2) x) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (∑ p ∈ n.primeFactors,
      (1 - Real.exp (-s * t x ((x:ℝ)/(n/p : ℕ)))) * D x R (n/p)) ≤
      4*s * D x (2*R) n := by
  let u := fun p => ∏ q ∈ n.primeFactors.erase p, f x R q
  have hu : ∀ p, 0 ≤ u p := fun p => prod_nonneg fun q hq =>
    fnn hx hR (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))
  have hd : ∀ m, 0 ≤ D x R m := fun m => prod_nonneg fun q hq =>
    fnn hx hR (Nat.prime_of_mem_primeFactors hq)
  have hm := marked n.primeFactors (f x R) (f x (2*R))
    (fun _ hp => fnn hx hR (Nat.prime_of_mem_primeFactors hp))
    (fun _ hp => fmono hx hR (Nat.prime_of_mem_primeFactors hp))
  obtain ⟨hn1,hn2⟩ := mem_Ioc.mp hn
  have ht := mul_le_mul_of_nonneg_right (ttotal hx (by omega : 0 < n) hn2) (hd n)
  have hs0 : 0 ≤ s := by linarith
  calc
    _ ≤ 4*s * (∑ p ∈ n.primeFactors, ((f x (2*R) p - f x R p)*u p + t x p * D x R n)) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : D x R n = u p * f x R p := (prod_erase_mul _ _ hp).symm
      calc
        _ ≤ 2*s*t x p * (2*u p) := mul_le_mul (slope hx hn hs hp) (cofac hx hR hp)
          (hd _) (mul_nonneg (by positivity) (tn hx hp'))
        _ = 4*s * (t x p * u p) := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [he]
          linarith only [mul_le_mul_of_nonneg_right (split_weight hx hR hp') (hu p)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_add_distrib, ← sum_mul]
      rw [one_mul] at ht
      exact (add_le_add le_rfl ht).trans hm

theorem third_of_first (hx : 2 ≤ x) (W : ℕ → ℝ) (hw : ∀ n ∈ Ioc (x/2) x, 0 ≤ W n)
    (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ r : ℝ, 1 ≤ r → (∑ n ∈ Ioc (x/2) x, W n * D x r n) ≤
        C * ((x:ℝ)/(2*Real.log x)) * r^16)
    (hR : 1 ≤ R) (hs : 1 ≤ s) :
    (∑ n ∈ Ioc (x/2) x, W n * ∑ p ∈ n.primeFactors,
      (1 - Real.exp (-s * t x ((x:ℝ)/(n/p : ℕ)))) * D x R (n/p)) ≤
      (262144*C)*s*((x:ℝ)/(2*Real.log x))*R^17 := by
  have hr : 0 ≤ R := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hl := logpos hx
  calc
    _ ≤ 4*s * ∑ n ∈ Ioc (x/2) x, W n * D x (2*R) n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [mul_left_comm (4*s)]
      exact mul_le_mul_of_nonneg_left (pointwise hx hn hR hs) (hw n hn)
    _ ≤ 4*s * (C * ((x:ℝ)/(2*Real.log x)) * (2*R)^16) :=
      mul_le_mul_of_nonneg_left (h _ (by linarith)) (by positivity)
    _ = (262144*C)*s*((x:ℝ)/(2*Real.log x))*R^16 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity)

lemma sum_small_primes (hx : 2 ≤ x) {δ : ℝ} (hd : 0 ≤ δ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ t x p < δ) :
    (∑ p ∈ P, t x p / p) ≤ 2 * δ := by
  rcases P.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  let m := P.max' h
  have hm : m ∈ P := P.max'_mem h
  have hm0 := (hP m hm).1.pos
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hrow (k : ℕ) (hk : k ∈ Ioc 0 m) :
      (∑ p ∈ P, if p ∣ k then t x p else 0) ≤ δ := by
    obtain ⟨hk0,hkm⟩ := mem_Ioc.mp hk
    rw [← sum_filter]
    calc
      _ ≤ ∑ p ∈ k.primeFactors, t x p := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨h1,h2⟩ := mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨(hP p h1).1, h2, hk0.ne'⟩
        · exact fun _ hp _ => tn hx (Nat.prime_of_mem_primeFactors hp)
      _ ≤ t x m := by
        unfold t
        rw [← sum_div]
        apply div_le_div_of_nonneg_right _ (logpos hx).le
        have hp (p : ℕ) (ha : p ∈ k.primeFactors) : 0 < (p:ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos
        rw [← Real.log_prod (fun p ha => (hp p ha).ne')]
        apply Real.log_le_log (prod_pos hp)
        rw [← Nat.cast_prod]
        exact_mod_cast (Nat.le_of_dvd hk0 k.prod_primeFactors_dvd).trans hkm
      _ ≤ _ := (hP m hm).2.le
  apply le_of_mul_le_mul_left _ hm'
  calc
    _ ≤ 2 * (∑ p ∈ P, ∑ k ∈ Ioc 0 m, if p ∣ k then t x p else 0) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hpp := (hP p hp).1
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
      have hpm : p ≤ m := P.le_max' p hp
      have hmp : m ≤ 2 * (m/p) * p := by
        have hh := Nat.lt_div_mul_add (a := m) hpp.pos
        have hu := Nat.mul_le_mul_right p (Nat.div_pos hpm hpp.pos)
        nlinarith
      have hmp' : (m:ℝ) ≤ 2 * ((m/p : ℕ):ℝ) * p := by exact_mod_cast hmp
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul,
        ← mul_div_assoc, div_le_iff₀ hp0]
      linarith only [mul_le_mul_of_nonneg_right hmp' (tn hx hpp)]
    _ ≤ 2 * ∑ _k ∈ Ioc 0 m, δ := by
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by norm_num)
    _ = _ := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring

def M (x : ℕ) (R : ℝ) (p n : ℕ) :=
  ∏ q ∈ n.primeFactors.erase p, f x R q

def Estimate (x : ℕ) (W : ℕ → ℝ) (C : ℝ) :=
  ∀ r : ℝ, 1 ≤ r → ∀ p : ℕ, p = 1 ∨ (p.Prime ∧ t x p < 1/4) →
    (∑ n ∈ (Ioc (x/2) x).filter (fun n => p ∣ n), W n * M x r p n) ≤
      C * ((x:ℝ)/(2*Real.log x)) * r^16 / p

variable {W : ℕ → ℝ} {C δ : ℝ}

lemma first (he : Estimate x W C) (hR : 1 ≤ R) :
    (∑ n ∈ Ioc (x/2) x, W n * D x R n) ≤ C * ((x:ℝ)/(2*Real.log x)) * R^16 := by
  have h1 : ∀ n : ℕ, n.primeFactors.erase 1 = n.primeFactors := fun n =>
    erase_eq_of_notMem fun h => (Nat.prime_of_mem_primeFactors h).ne_one rfl
  simpa [M, D, h1] using he R hR 1 (Or.inl rfl)

theorem small (hx : 2 ≤ x) (hw : ∀ n ∈ Ioc (x/2) x, 0 ≤ W n) (hc : 0 ≤ C)
    (he : Estimate x W C) (hR : 1 ≤ R) (hd : 0 ≤ δ) :
    (∑ n ∈ (Ioc (x/2) x).filter (fun n => ∃ p : ℕ, p ∈ n.primeFactors ∧ t x p < δ),
      W n * D x R n) ≤ (4*C) * ((x:ℝ)/(2*Real.log x)) * δ * R^17 := by
  classical
  have hr : 0 ≤ R := by linarith
  have hl := logpos hx
  let A := C * ((x:ℝ)/(2*Real.log x)) * R^16
  have ha : 0 ≤ A := by unfold A; positivity
  by_cases hd' : 1/4 ≤ δ
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n hn _ => mul_nonneg (hw n hn) (prod_nonneg fun q hq =>
        fnn hx hR (Nat.prime_of_mem_primeFactors hq)))).trans ((first he hR).trans ?_)
    calc
      A ≤ A * (4*δ*R) := le_mul_of_one_le_right ha (one_le_mul_of_one_le_of_one_le (by linarith) hR)
      _ = _ := by unfold A; ring
  let P := (range (x+1)).filter (fun p : ℕ => p.Prime ∧ t x p < δ)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ t x p < δ := (mem_filter.mp hp).2
  let B := fun (p n : ℕ) => if p ∣ n then R*t x p*(W n*M x R p n) else 0
  have hb (n : ℕ) (hn : n ∈ Ioc (x/2) x) (p : ℕ) (hp : p ∈ P) : 0 ≤ B p n := by
    unfold B
    split
    · exact mul_nonneg (mul_nonneg hr (tn hx (hP p hp).1))
        (mul_nonneg (hw n hn) (prod_nonneg fun q hq =>
          fnn hx hR (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))))
    · exact le_rfl
  calc
    _ ≤ ∑ n ∈ Ioc (x/2) x, ∑ p ∈ P, B p n := by
      rw [sum_filter]
      refine sum_le_sum fun n hn => ?_
      split
      next h =>
        obtain ⟨p,hp,hpd⟩ := h
        obtain ⟨hpp,hdv,hn0⟩ := Nat.mem_primeFactors.mp hp
        have hpx := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdv).trans (mem_Ioc.mp hn).2
        have hpP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hpp,hpd⟩
        refine le_trans ?_ (single_le_sum (hb n hn) hpP)
        unfold B
        rw [ite_eq_left hdv, show D x R n = M x R p n * f x R p from (prod_erase_mul _ _ hp).symm,
          ← mul_assoc, mul_comm (R*t x p)]
        have hnM : 0 ≤ M x R p n := prod_nonneg fun q hq =>
          fnn hx hR (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))
        exact mul_le_mul_of_nonneg_left (min_le_right ..) (mul_nonneg (hw n hn) hnM)
      next => exact sum_nonneg (hb n hn)
    _ ≤ ∑ p ∈ P, R*t x p*(A/p) := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpp,hpd⟩ := hP p hp
      unfold B
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (he R hR p (Or.inr ⟨hpp,by linarith⟩))
        (mul_nonneg hr (tn hx hpp))
    _ = R*A * ∑ p ∈ P, t x p / p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ => by ring
    _ ≤ R*A * (2*δ) := mul_le_mul_of_nonneg_left (sum_small_primes hx hd P hP) (by positivity)
    _ ≤ R*A * (4*δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold A; ring

def weight (x n : ℕ) : ℝ := by
  classical
  exact
    let N := 2*x
    let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
      1 - 1 / ((l : ℝ)-1)^2 else 1) *
      ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
    let y := Real.exp (Real.rpow (Real.log (x : ℝ)) (1/10))
    let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
    let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
    (if (N-n).Prime then Real.log (N-n : ℕ) / S else 0) +
      (if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0) + 1

lemma weight_nonneg (x n : ℕ) : 0 ≤ weight x n := by
  classical
  have ht : 0 ≤ ∏' l : ℕ, if l.Prime ∧ 2 < l then
      1 - 1 / ((l : ℝ)-1)^2 else 1 := by
    apply tprod_nonneg
    intro l
    split
    next h =>
      have hl : (2:ℝ) < l := by exact_mod_cast h.2
      exact sub_nonneg.mpr (div_le_self (by norm_num) (by nlinarith))
    next => norm_num
  have hu : 0 ≤ ∏ l ∈ (2*x).primeFactors.filter (fun l => 2 < l),
      ((l : ℝ)-1)/((l : ℝ)-2) := by
    refine prod_nonneg fun l hl => ?_
    have hl' : (2:ℝ) < l := by exact_mod_cast (mem_filter.mp hl).2
    exact div_nonneg (by linarith) (by linarith)
  have hv (k : ℕ) : 0 ≤ ∏ l ∈ (range k).filter Nat.Prime, (1-1/(l : ℝ))⁻¹ := by
    refine prod_nonneg fun l hl => inv_nonneg.mpr (sub_nonneg.mpr (div_le_self (by norm_num) ?_))
    exact_mod_cast (mem_filter.mp hl).2.one_le
  unfold weight
  dsimp only
  refine add_nonneg (add_nonneg ?_ ?_) zero_le_one
  · split
    next h =>
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le))
        (mul_nonneg (mul_nonneg (by norm_num) ht) hu)
    next => exact le_rfl
  · split
    next => exact div_nonneg (hv _) (mul_nonneg (mul_nonneg (by norm_num) ht) hu)
    next => exact le_rfl

def UniformEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀, Estimate x (weight x) C

end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan

lemma pair_short (E : Finset ℕ) (u : ℕ → ℝ) (h : ∑ p ∈ E, u p ≤ 1) :
    (2:ℝ)^E.card ≤ 2 * ∑ B ∈ E.powerset, if (∑ p ∈ B, u p) ≤ 1/2 then (1:ℝ) else 0 := by
  let F (B : Finset ℕ) : ℝ := if (∑ p ∈ B, u p) ≤ 1/2 then 1 else 0
  have hc : (∑ B ∈ E.powerset, F (E \ B)) = ∑ B ∈ E.powerset, F B := by
    apply sum_bij' (fun B _ => E \ B) (fun B _ => E \ B)
    · exact fun _ _ => mem_powerset.mpr sdiff_subset
    · exact fun _ _ => mem_powerset.mpr sdiff_subset
    · exact fun _ hb => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hb)
    · exact fun _ hb => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hb)
    · exact fun _ _ => rfl
  have hh : ∀ B ∈ E.powerset, (1:ℝ) ≤ F B + F (E \ B) := by
    intro B hB
    have hsum := sum_sdiff (mem_powerset.mp hB) (f := u)
    unfold F
    split_ifs <;> linarith
  have hm := sum_le_sum hh
  rw [sum_add_distrib, hc, sum_const, card_powerset, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat, ← two_mul] at hm
  exact hm

lemma low_sieve (I L : Finset ℕ) (w r v : ℕ → ℝ) (K η : ℝ)
    (hr : ∀ p ∈ L, 0 ≤ r p ∧ r p ≤ 1)
    (h : ∀ A ⊆ L, (∑ n ∈ I, if ∀ p ∈ A, ¬ p ∣ n then w n else 0) ≤
      K * (∏ p ∈ A, v p) + η) :
    (∑ n ∈ I, w n * ∏ p ∈ L, (if p ∣ n then r p else 1)) ≤
      K * (∏ p ∈ L, ((1-r p)*v p + r p)) + η := by
  classical
  induction L using Finset.induction_on generalizing w K η with
  | empty =>
    simpa using h ∅ (by simp)
  | @insert a L ha ih =>
    have hr' := fun p (hp : p ∈ L) => hr p (mem_insert_of_mem hp)
    obtain ⟨h0,h1⟩ := hr a (mem_insert_self ..)
    let w' := fun n => w n * (if a ∣ n then r a else 1)
    have ht : ∀ A ⊆ L, (∑ n ∈ I, if ∀ p ∈ A, ¬ p ∣ n then w' n else 0) ≤
        K * ((1-r a)*v a + r a) * (∏ p ∈ A, v p) + η := by
      intro A hA
      have haA : a ∉ A := fun hh => ha (hA hh)
      have h2 := h (insert a A) (insert_subset_insert a hA)
      rw [prod_insert haA] at h2
      have h3 := h A (hA.trans (subset_insert _ _))
      have hh := add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left h3 h0)
      rw [mul_sum, mul_sum, ← sum_add_distrib] at hh
      refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · refine sum_congr rfl fun n _ => ?_
        simp only [forall_mem_insert, w']
        split_ifs <;> first | ring1 | tauto
      · ring
    simp only [prod_insert ha, ← mul_assoc]
    exact ih w' _ η hr' ht

lemma high_sieve (I H : Finset ℕ) (E : ℕ → Finset ℕ) (w u b : ℕ → ℝ) (K : ℝ)
    (hw : ∀ n ∈ I, 0 ≤ w n) (hk : 0 ≤ K) (hb : ∀ q ∈ H, 0 ≤ b q)
    (he : ∀ n ∈ I, E n ⊆ H ∧ ∑ q ∈ E n, u q ≤ 1)
    (h : ∀ B ⊆ H, (∑ q ∈ B, u q) ≤ 1/2 →
      (∑ n ∈ I, if B ⊆ E n then w n else 0) ≤ K * ∏ q ∈ B, b q) :
    (∑ n ∈ I, w n * 2^(E n).card) ≤ 2 * (K * ∏ q ∈ H, (1 + b q)) := by
  classical
  let F (B : Finset ℕ) (n : ℕ) :=
    if (∑ q ∈ B, u q) ≤ 1/2 then (if B ⊆ E n then w n else 0) else 0
  calc
    _ ≤ 2 * ∑ n ∈ I, ∑ B ∈ H.powerset, F B n := by
      rw [mul_sum]
      refine sum_le_sum fun n hn => ?_
      refine (mul_le_mul_of_nonneg_left (pair_short _ _ (he n hn).2) (hw n hn)).trans ?_
      rw [mul_left_comm, mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (he n hn).1)
        (f := fun B => F B n) ?_)
      · refine sum_le_sum fun B hB => ?_
        simp only [F, ite_eq_left (mem_powerset.mp hB)]
        split <;> simp
      · intro B _ _
        unfold F
        split_ifs <;> first | exact hw n hn | exact le_rfl
    _ ≤ _ := by
      rw [sum_comm, prod_one_add, mul_sum _ _ K]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun B hB => ?_
      have hbh := mem_powerset.mp hB
      by_cases hc : (∑ q ∈ B, u q) ≤ 1/2
      · simpa only [F, ite_eq_left hc] using h B hbh hc
      · simp only [F, ite_eq_right hc, sum_const_zero]
        exact mul_nonneg hk (prod_nonneg fun q hq => hb q (hbh hq))
end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan

def v (p : ℕ) := 1 - 1 / (p:ℝ)
def β (p : ℕ) := 1 / ((p:ℝ)-1)
def V (P : Finset ℕ) := ∏ p ∈ P, v p
def ps (z : ℝ) := (range (⌊z⌋₊+1)).filter Nat.Prime
def z (x : ℕ) (R : ℝ) := Real.exp (Real.log x / (16*R))
def low (x : ℕ) (R : ℝ) (p : ℕ) := (ps (z x R)).erase p
def high (x : ℕ) (R : ℝ) (p : ℕ) := ((ps x).erase p) \ low x R p
def med (x : ℕ) (R : ℝ) (p n : ℕ) := (high x R p).filter (· ∣ n)
def J (x p : ℕ) := (Ioc (x/2) x).filter (fun n => p ∣ n)
def U (x : ℕ) (R : ℝ) (p n : ℕ) :=
  ∏ q ∈ low x R p, (if q ∣ n then R*t x q else 1)
def T (x : ℕ) (R : ℝ) (p : ℕ) :=
  ∏ q ∈ low x R p, ((1-R*t x q)*v q + R*t x q)

variable {x p q n : ℕ} {R K : ℝ}

lemma vp (h : p.Prime) : 0 < v p := by
  have hp : (1:ℝ) < p := by exact_mod_cast h.one_lt
  unfold v
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)

lemma bp (h : p.Prime) : 0 < β p :=
  one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast h.one_lt))

lemma mps {y : ℝ} (hy : 0 ≤ y) : q ∈ ps y ↔ q.Prime ∧ (q:ℝ) ≤ y := by
  simp only [ps, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hy, and_comm]

lemma pL (h : q ∈ low x R p) : q.Prime :=
  (mem_filter.mp (mem_of_mem_erase h)).2

lemma pH (h : q ∈ high x R p) : q.Prime :=
  (mem_filter.mp (mem_of_mem_erase (mem_sdiff.mp h).1)).2

lemma lowle (hx : 2 ≤ x) (_hr : 1 ≤ R) (h : q ∈ low x R p) :
    t x q ≤ 1/(16*R) := by
  have hq := ((mps (Real.exp_pos _).le).mp (mem_of_mem_erase h)).2
  have hp : 0 < (q:ℝ) := by exact_mod_cast (pL h).pos
  have hm := Real.log_le_log hp hq
  rw [Real.log_exp] at hm
  rw [t, div_le_iff₀ (logpos hx)]
  convert hm using 1
  ring

lemma rL (hx : 2 ≤ x) (hr : 1 ≤ R) (q : ℕ) (h : q ∈ low x R p) :
    0 ≤ R*t x q ∧ R*t x q ≤ 1 := by
  have hr0 : 0 < R := by linarith
  have hh := (le_div_iff₀ (by positivity : 0 < 16*R)).mp (lowle hx hr h)
  exact ⟨mul_nonneg hr0.le (tn hx (pL h)),by linarith⟩

lemma mU (hx : 2 ≤ x) (hr : 1 ≤ R) (p n : ℕ) : 0 ≤ U x R p n := by
  refine prod_nonneg fun q hq => ?_
  split
  · exact (rL hx hr _ hq).1
  · exact zero_le_one

lemma mT (hx : 2 ≤ x) (hr : 1 ≤ R) (p : ℕ) : 0 ≤ T x R p := by
  refine prod_nonneg fun q hq => ?_
  obtain ⟨h0,h1⟩ := rL hx hr _ hq
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (vp (pL hq)).le) h0

lemma low_sub (hx : 2 ≤ x) (hr : 1 ≤ R) : low x R p ⊆ (ps x).erase p := by
  intro q hq
  have hl := logpos hx
  have hd : 0 < 16*R := by linarith
  have hz : z x R ≤ x := by
    rw [z, ← Real.le_log_iff_exp_le (by positivity)]
    exact div_le_self hl.le (by linarith)
  exact mem_erase.mpr ⟨(mem_erase.mp hq).1,(mps (by positivity)).mpr
    ⟨pL hq, (((mps (Real.exp_pos _).le).mp (mem_of_mem_erase hq)).2.trans hz)⟩⟩

lemma med_sub (hn : n ∈ J x p) : med x R p n ⊆ n.primeFactors := by
  intro q h
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  have := (mem_Ioc.mp (mem_filter.mp hn).1).1
  exact Nat.mem_primeFactors.mpr ⟨pH h1,h2,by omega⟩

lemma boundM (hx : 2 ≤ x) (hr : 1 ≤ R) (hn : n ∈ J x p) :
    M x R p n ≤ U x R p n * 2^(med x R p n).card := by
  let L := (low x R p).filter (· ∣ n)
  have hdis : Disjoint L (med x R p n) := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact (mem_sdiff.mp (mem_filter.mp hq').1).2 (mem_filter.mp hq).1
  have hpn := (mem_Ioc.mp (mem_filter.mp hn).1)
  have he : n.primeFactors.erase p = L ∪ med x R p n := by
    ext q
    have heq : q ∈ n.primeFactors.erase p ↔ q ∈ (ps x).erase p ∧ q ∣ n := by
      simp only [mem_erase, Nat.mem_primeFactors, mps (by positivity : 0 ≤ (x:ℝ)), Nat.cast_le]
      exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨⟨h1,h2,(Nat.le_of_dvd (by omega) h3).trans hpn.2⟩,h3⟩,
        fun ⟨⟨h1,h2,_⟩,h3⟩ => ⟨h1,h2,h3,by omega⟩⟩
    have hsub : q ∈ low x R p → q ∈ (ps x).erase p := fun h => low_sub hx hr h
    rw [heq]
    simp only [L, med, high, mem_union, mem_filter, mem_sdiff]
    tauto
  have hl : ∏ q ∈ L, f x R q = U x R p n := by
    unfold U
    rw [← prod_filter]
    exact prod_congr rfl fun q hq => min_eq_right ((rL hx hr q (mem_filter.mp hq).1).2.trans
      (by norm_num))
  rw [M, he, prod_union hdis, hl]
  apply mul_le_mul_of_nonneg_left _ (mU hx hr p n)
  rw [← prod_const]
  exact prod_le_prod₀ (fun q hq => fnn hx hr (Nat.prime_of_mem_primeFactors (med_sub hn hq)))
    (fun _ _ => min_le_left ..)

def Hard (x : ℕ) (R : ℝ) (p : ℕ) (K : ℝ) :=
  ∀ B ⊆ high x R p, (∑ q ∈ B, t x q) ≤ 1/2 → ∀ A ⊆ low x R p,
    (∑ n ∈ J x p, if ∀ q ∈ A, ¬ q ∣ n then
      (if B ⊆ med x R p n then weight x n else 0) else 0) ≤
    (K * ∏ q ∈ B, β q) * V A

theorem combine (hx : 2 ≤ x) (hr : 1 ≤ R) (hk : 0 ≤ K) (h : Hard x R p K) :
    (∑ n ∈ J x p, weight x n * M x R p n) ≤
      2 * (K * T x R p * ∏ q ∈ high x R p, (1 + β q)) := by
  classical
  calc
    _ ≤ ∑ n ∈ J x p, weight x n * U x R p n * 2^(med x R p n).card := by
      refine sum_le_sum fun n hn => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (boundM hx hr hn) (weight_nonneg x n)
    _ ≤ _ := by
      refine high_sieve _ _ _ _ (fun q => t x q) _ _
        (fun n _ => mul_nonneg (weight_nonneg _ _) (mU hx hr p n))
        (mul_nonneg hk (mT hx hr p)) (fun q hq => (bp (pH hq)).le) ?_ ?_
      · intro n hn
        obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        exact ⟨filter_subset _ _,(sum_le_sum_of_subset_of_nonneg (med_sub hn)
          (fun q hq _ => tn hx (Nat.prime_of_mem_primeFactors hq))).trans
          (ttotal hx (by omega) hn2)⟩
      · intro B hb hc
        have hh := low_sieve (J x p) (low x R p)
          (fun n => if B ⊆ med x R p n then weight x n else 0)
          (fun q => R*t x q) v (K * ∏ q ∈ B, β q) 0 (rL hx hr)
          (fun A ha => by rw [add_zero]; exact h B hb hc A ha)
        rw [add_zero, mul_right_comm K] at hh
        simpa only [ite_mul, zero_mul, U, T] using hh

lemma t_upper (hx : 2 ≤ x) (hr : 1 ≤ R) (p : ℕ) :
    T x R p ≤ V (low x R p) * Real.exp 1 := by
  have hr0 : 0 < R := by linarith
  have hh := sum_small_primes hx (by positivity : 0 ≤ 1/(8*R)) (low x R p)
    (fun q h => ⟨pL h,(lowle hx hr h).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))⟩)
  calc
    _ ≤ ∏ q ∈ low x R p, (v q * Real.exp (2*R*(t x q/q))) := by
      apply prod_le_prod₀
      · intro q h
        obtain ⟨h0,h1⟩ := rL hx hr q h
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (vp (pL h)).le) h0
      · intro q h
        have hq : (2:ℝ) ≤ q := by exact_mod_cast (pL h).two_le
        have hv : 1/2 ≤ v q := by
          unfold v
          linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hq]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (vp (pL h)).le)
        have he : (1 - R*t x q) * v q + R*t x q = v q + R*(t x q/q) := by
          unfold v
          ring
        rw [he]
        have ht := tn hx (pL h)
        linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ R*(t x q/q))]
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (prod_nonneg fun q h => (vp (pL h)).le)
      refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*R)).trans ?_
      field_simp
      linarith
end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan
variable {x p q : ℕ} {R C : ℝ}

lemma v_le (p : ℕ) : v p ≤ 1 := sub_le_self _ (by positivity)

lemma Vpos {S : Finset ℕ} (h : ∀ q ∈ S, q.Prime) : 0 < V S :=
  prod_pos fun q hq => vp (h q hq)

lemma Vsub {S T : Finset ℕ} (h : S ⊆ T) (ht : ∀ q ∈ T, q.Prime) : V T ≤ V S :=
  prod_le_prod_of_subset_of_le_one₀ h (fun _ hq => (vp (ht _ hq)).le) (fun q _ _ => v_le q)

lemma pp {a : ℝ} (q : ℕ) (h : q ∈ ps a) : q.Prime := (mem_filter.mp h).2

lemma ps_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ps a ⊆ ps b := by
  intro q h
  rw [mps ha] at h
  exact (mps (ha.trans hab)).mpr ⟨h.1,h.2.trans hab⟩

def EulerBound (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ a : ℝ, 1 < a → V (ps a) ≤ C / Real.log a) ∧
    (∀ a : ℝ, 2 ≤ a → 1 ≤ C * Real.log a * V (ps a))

lemma euler : ∃ C, EulerBound C := by
  obtain ⟨k,hk⟩ := Mertens.E₃.abs_le
  let d := |Real.eulerMascheroniConstant| + |k| / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ d := by unfold d; positivity
  have hh (a : ℝ) (ha : 2 ≤ a) :
      Real.exp (-d) ≤ Real.log a * V (ps a) ∧
      Real.log a * V (ps a) ≤ Real.exp d := by
    have heq : ps a = (Ioc 0 ⌊a⌋₊).filter Nat.Prime := by
      ext q
      simp only [ps, mem_filter, mem_range, mem_Ioc, Nat.lt_succ_iff]
      exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.pos,h⟩,hp⟩,fun h => ⟨h.1.2,h.2⟩⟩
    have hl : 0 < Real.log a := Real.log_pos (by linarith)
    have hE := (hk a ha).trans ((div_le_div_of_nonneg_right (le_abs_self k) hl.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg k) hl2 (Real.log_le_log (by norm_num) ha)))
    rw [heq, V]
    unfold v
    rw [Mertens.prod_one_minus_div_prime_eq (by linarith : 1 < a), mul_div_cancel₀ _ hl.ne',
      ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    unfold d
    constructor <;> linarith [abs_le.mp hE, le_abs_self Real.eulerMascheroniConstant,
      neg_le_abs Real.eulerMascheroniConstant]
  have hc := Real.one_le_exp_iff.mpr hd
  refine ⟨Real.exp d,hc,?_,?_⟩
  · intro a ha
    rw [le_div_iff₀ (Real.log_pos ha), mul_comm]
    by_cases ha2 : 2 ≤ a
    · exact (hh a ha2).2
    have h1 : V (ps a) ≤ 1 := by simpa [V] using Vsub (empty_subset (ps a)) pp
    exact (mul_le_of_le_one_right (Real.log_pos ha).le h1).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  · intro a ha
    have h := (hh a ha).1
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at h
    rwa [mul_assoc, mul_comm]

lemma v_erase (y : ℝ) (p : ℕ) : V ((ps y).erase p) ≤ 2 * V (ps y) := by
  by_cases hp : p ∈ ps y
  · have h2 : (2:ℝ) ≤ p := by exact_mod_cast (pp p hp).two_le
    have h1 : 1 ≤ 2*v p := by
      unfold v
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h2]
    unfold V
    rw [← mul_prod_erase _ v hp, ← mul_assoc]
    exact le_mul_of_one_le_left (Vpos (S := (ps y).erase p)
      (fun q h => pp q (mem_of_mem_erase h))).le h1
  · rw [erase_eq_of_notMem hp]
    exact le_mul_of_one_le_left (Vpos pp).le (by norm_num)

lemma high_eq (hx : 2 ≤ x) (hr : 1 ≤ R) (p : ℕ) :
    (∏ q ∈ high x R p, (1 + β q)) * V ((ps x).erase p) = V (low x R p) := by
  have he : V (high x R p) * V (low x R p) = V ((ps x).erase p) :=
    prod_sdiff (low_sub hx hr) (f := v)
  rw [← he, ← mul_assoc]
  suffices (∏ q ∈ high x R p, (1+β q)) * V (high x R p) = 1 by rw [this,one_mul]
  rw [V, ← prod_mul_distrib]
  refine prod_eq_one fun q hq => ?_
  have hq' : (1:ℝ) < q := by exact_mod_cast (pH hq).one_lt
  have h0 : 0 < (q:ℝ)-1 := by linarith
  unfold β v
  field_simp
  ring

lemma low_v (he : EulerBound C) (hx : 2 ≤ x) (hr : 1 ≤ R) (p : ℕ) :
    V (low x R p) ≤ 32 * C * R / Real.log x := by
  have hl := logpos hx
  have hr0 : 0 < R := by linarith
  have hz : 1 < z x R := Real.one_lt_exp_iff.mpr (by positivity)
  refine (v_erase _ _).trans ((mul_le_mul_of_nonneg_left (he.2.1 _ hz)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [z, Real.log_exp]
  field_simp
  ring

lemma high_upper (he : EulerBound C) (hx : 2 ≤ x) (hr : 1 ≤ R) (p : ℕ) :
    (∏ q ∈ high x R p, (1 + β q)) ≤ 32 * C^2 * R := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one he.1
  have hl := logpos hx
  have hm := (he.2.2 x (by exact_mod_cast hx)).trans (mul_le_mul_of_nonneg_left
    (Vsub (erase_subset p (ps x)) pp) (by positivity))
  have hn : 0 ≤ ∏ q ∈ high x R p, (1+β q) := prod_nonneg fun q hq =>
    (add_nonneg zero_le_one (bp (pH hq)).le)
  refine (le_mul_of_one_le_right hn hm).trans ?_
  rw [mul_left_comm, high_eq hx hr p]
  refine (mul_le_mul_of_nonneg_left (low_v he hx hr p) (by positivity : 0 ≤ C*Real.log x)).trans_eq ?_
  field_simp

def RawEstimate : Prop := ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧
  ∀ x ≥ x₀, ∀ R : ℝ, 1 ≤ R → ∀ p : ℕ, p = 1 ∨ (p.Prime ∧ t x p < 1/4) →
    Hard x R p (K*x/p)

theorem raw_to_uniform (h : RawEstimate) : UniformEstimate := by
  obtain ⟨K,hk,x₀,h0,hs⟩ := h
  obtain ⟨C,hC⟩ := euler
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC.1
  refine ⟨4096*K*C^3*Real.exp 1,by positivity,x₀,h0,?_⟩
  intro x hx R hr p hp
  have hx' := h0.trans hx
  have hl := logpos hx'
  have hr0 : 0 < R := by linarith
  have ht := (t_upper hx' hr p).trans (mul_le_mul_of_nonneg_right (low_v hC hx' hr p)
    (Real.exp_pos _).le)
  have hb : 0 ≤ ∏ q ∈ high x R p, (1+β q) := prod_nonneg fun q hq =>
    (add_nonneg zero_le_one (bp (pH hq)).le)
  refine (combine hx' hr (by positivity) (hs x hx R hr p hp)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K*x/p))
    (high_upper hC hx' hr p) hb (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ = 4096*K*C^3*Real.exp 1 * ((x:ℝ)/(2*Real.log x)) * R^2 / p := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by positivity)) (by positivity)

end ReflectedJordan
end

namespace ReflectedJordan
-- Interval CRT lemmas from the verified Goldbach modules KcTargetThm12Asymptotic.EdgeSieve
-- and KcOmegaTargetMobiusRate.AtypicalPrimes. Twin factors from KcTargetThm12Asymptotic.MainTerm.
open Finset

/-! ### The level of distribution of an interval

The next three results are taken, with their proofs, from the verified module
`Conjectures.Goldbach.KcOmegaTargetMobiusRate.AtypicalPrimes` (only the names are changed).
-/

/-- CRT residue count modulo a squarefree integer `d`. -/
theorem edgeSieve_crt_residue_card (d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ((Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)).card =
      ∏ p ∈ d.primeFactors, ρ p := by
  induction n_pf : d.primeFactors.card generalizing d with
  | zero =>
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd.ne_zero⟩
      have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hd1
    simp
  | succ m ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨d', hd_eq⟩ := hpdvd
    have hnotdvd : ¬ p ∣ d' := by
      intro hpd'
      have hsq : p * p ∣ d := by rw [hd_eq]; exact mul_dvd_mul_left p hpd'
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hd'_sq : Squarefree d' := (hd_eq ▸ hd : Squarefree (p * d')).of_mul_right
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, Nat.primeFactors_mul hp.ne_zero hd'_sq.ne_zero, hp.primeFactors]
      simp
    have hp_not_d' : p ∉ d'.primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at n_pf
      omega
    have hCls_d' : ∀ q ∈ d'.primeFactors, (Cls q).card = ρ q ∧ ∀ c ∈ Cls q, c < q := by
      intro q hq
      exact hCls q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
    have ih_d' := ih d' hd'_sq hCls_d' hcard_d'
    -- Bijection between filtered range d and (Cls p) ×ˢ (filtered range d')
    set S_d := (Finset.range d).filter (fun r => ∀ q ∈ d.primeFactors, r % q ∈ Cls q)
    set S_d' := (Finset.range d').filter (fun r => ∀ q ∈ d'.primeFactors, r % q ∈ Cls q)
    have hbij : S_d.card = ((Cls p) ×ˢ S_d').card := by
      refine Finset.card_bij (fun r _ => (r % p, r % d')) ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨hcond p hp_mem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r (Nat.pos_of_ne_zero hd'_sq.ne_zero)), fun q hq => ?_⟩⟩
        have hqd' : q ∣ d' := Nat.dvd_of_mem_primeFactors hq
        rw [Nat.mod_mod_of_dvd r hqd']
        exact hcond q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
      · intro r₁ hr₁ r₂ hr₂ heq
        have hr₁_lt : r₁ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hr₂_lt : r₂ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have h1 : r₁ ≡ r₂ [MOD p] := (Prod.mk.inj heq).1
        have h2 : r₁ ≡ r₂ [MOD d'] := (Prod.mk.inj heq).2
        have h3 : r₁ ≡ r₂ [MOD p * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        change r₁ % (p * d') = r₂ % (p * d') at h3
        rwa [Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hr₂_lt] at h3
      · intro ab hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have ha_lt : ab.1 < p := (hCls p hp_mem).2 ab.1 ha
        have hcrt := Nat.chineseRemainder hcop ab.1 ab.2
        set r := hcrt.1 % (p * d')
        refine ⟨r, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun q hq => ?_⟩
          · rw [hd_eq]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hd'_sq.ne_zero))
          · rw [hpf_eq] at hq
            rcases Finset.mem_insert.mp hq with hqp | hqd'
            · rw [hqp]
              have hmod : r % p = ab.1 := by
                have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
                rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
              rwa [hmod]
            · have hmod : r % q = ab.2 % q := by
                have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
                have h2 : r % d' = ab.2 := by
                  rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
                rw [← Nat.mod_mod_of_dvd r (Nat.dvd_of_mem_primeFactors hqd'), h2]
              rw [hmod]
              exact hb_cond q hqd'
        · ext
          · dsimp only
            have h1 : r % p = hcrt.1 % p := Nat.mod_mod_of_dvd _ (dvd_mul_right p d')
            rw [h1, hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
          · dsimp only
            have h1 : r % d' = hcrt.1 % d' := Nat.mod_mod_of_dvd _ (dvd_mul_left d' p)
            rw [h1, hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
    rw [hbij, Finset.card_product, (hCls p hp_mem).1, ih_d', hpf_eq,
      Finset.prod_insert hp_not_d']

/-- Exact count of `k ∈ Finset.range N` with `k % d = r` deviates from `N / d` by at most `1`. -/
theorem edgeSieve_card_range_mod_err (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  set q := N / d
  set rem := N % d
  have hN : N = q * d + rem := (Nat.div_add_mod' N d).symm
  have hrem_lt : rem < d := Nat.mod_lt N hd
  have hcard : ((Finset.range N).filter (fun k => k % d = r)).card =
      if r < rem then q + 1 else q := by
    set S := (Finset.range N).filter (fun k => k % d = r)
    set T := Finset.range (if r < rem then q + 1 else q)
    have hbij : S.card = T.card := by
      refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkN, hkmod⟩
        have hklt : k < N := Finset.mem_range.mp hkN
        have hkd : k = (k / d) * d + r := by
          have := (Nat.div_add_mod' k d).symm; rwa [hkmod] at this
        refine Finset.mem_range.mpr ?_
        split_ifs with hrr
        · by_contra hge
          have : q + 1 ≤ k / d := by omega
          have : (q + 1) * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
        · by_contra hge
          have : q ≤ k / d := by omega
          have : q * d ≤ (k / d) * d := Nat.mul_le_mul_right d this
          nlinarith
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        have e1 := (Nat.div_add_mod' k₁ d).symm
        have e2 := (Nat.div_add_mod' k₂ d).symm
        nlinarith
      · intro j hj
        refine ⟨j * d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hjlt := Finset.mem_range.mp hj
          split_ifs at hjlt with hrr
          · have h1 : j ≤ q := by omega
            by_cases hjq : j = q
            · subst hjq; omega
            · have : j + 1 ≤ q := by omega
              have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
              linarith
          · have : j + 1 ≤ q := by omega
            have : (j + 1) * d ≤ q * d := Nat.mul_le_mul_right d this
            linarith
        · rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
        · rw [Nat.mul_comm j d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_div : (N : ℝ) / (d : ℝ) = (q : ℝ) + (rem : ℝ) / (d : ℝ) := by
    have hcast : (N : ℝ) = (q : ℝ) * (d : ℝ) + (rem : ℝ) := by exact_mod_cast hN
    rw [hcast]; field_simp [hd_pos.ne']
  have hrem_nn : 0 ≤ (rem : ℝ) / (d : ℝ) := by positivity
  have hrem_le : (rem : ℝ) / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd_pos]; exact_mod_cast hrem_lt.le
  rw [hN_div]
  split_ifs
  · push_cast
    rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- Sieve level-of-distribution hypothesis for `K = Finset.Ico (0 : ℤ) (N : ℤ)` and `X = N`. -/
theorem edgeSieve_ico_sieve_level (N d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
      ((((Finset.Ico (0 : ℤ) (N : ℤ)).filter
        (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
        (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  set K := Finset.Ico (0 : ℤ) (N : ℤ)
  set S_int := K.filter (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)
  set S_nat := (Finset.range N).filter (fun k => ∀ p ∈ d.primeFactors, k % p ∈ Cls p)
  have hcard_eq : S_int.card = S_nat.card := by
    refine Finset.card_bij (fun m _ => m.toNat) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmK, hcond⟩
      rcases Finset.mem_Ico.mp hmK with ⟨hm0, hmN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun p hp => ?_⟩
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hmod : (m.toNat % p : ℕ) = Int.toNat (m % (p : ℤ)) := by
        rw [← hcast]
        norm_cast
      rw [hmod]
      exact hcond p hp
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1
      omega
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hcond⟩
      refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by
        exact_mod_cast Finset.mem_range.mp hkN⟩, fun p hp => ?_⟩, Int.toNat_natCast k⟩
      have hmod : Int.toNat ((k : ℤ) % (p : ℤ)) = k % p := by norm_cast
      rw [hmod]
      exact hcond p hp
  set R_d := (Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)
  have hpart : S_nat.card = ∑ r ∈ R_d, ((Finset.range N).filter (fun k => k % d = r)).card := by
    have hdisj : S_nat = R_d.biUnion (fun r => (Finset.range N).filter (fun k => k % d = r)) := by
      ext k
      simp only [S_nat, R_d, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hkN, hcond⟩
        refine ⟨k % d, ⟨Nat.mod_lt k hd_pos, fun p hp => ?_⟩, ⟨hkN, rfl⟩⟩
        rw [Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp)]
        exact hcond p hp
      · rintro ⟨r, ⟨_, hrcond⟩, ⟨hkN, hkr⟩⟩
        refine ⟨hkN, fun p hp => ?_⟩
        rw [← Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp), hkr]
        exact hrcond p hp
    rw [hdisj, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => hne ?_
    rw [← (Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2]
  have hRcard : R_d.card = ∏ p ∈ d.primeFactors, ρ p := edgeSieve_crt_residue_card d hd Cls ρ hCls
  let rd : ℝ := (S_int.card : ℝ) - (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ)
  refine ⟨rd, ?_, by dsimp [rd]; ring⟩
  dsimp [rd]
  rw [hcard_eq, hpart, Nat.cast_sum]
  have hRcard_R : (R_d.card : ℝ) = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hRcard
  have hmain : (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) =
      ∑ _r ∈ R_d, (N : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard_R]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R_d, ((((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R_d, |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R_d, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr => edgeSieve_card_range_mod_err N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = (R_d.card : ℝ) := by simp
    _ = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := hRcard_R
noncomputable def mainTerm_twinF (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

/-- The twin prime constant, the infinite product in `SN`. -/
noncomputable def mainTerm_C2 : ℝ := ∏' p : ℕ, mainTerm_twinF p
theorem mainTerm_twinF_lower (p : ℕ) : 3 / 4 ≤ mainTerm_twinF p := by
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · norm_num

theorem mainTerm_twinF_pos (p : ℕ) : 0 < mainTerm_twinF p :=
  lt_of_lt_of_le (by norm_num) (mainTerm_twinF_lower p)

theorem mainTerm_abs_log_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    |Real.log (1 - u)| ≤ 2 * u := by
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu_pos.le (by linarith)
  rw [abs_of_nonpos hlog_neg]
  have hinv_le : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
  have hfrac_le : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu_pos]
    nlinarith
  linarith

theorem mainTerm_summable_log_twinF :
    Summable (fun p : ℕ => Real.log (mainTerm_twinF p)) := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  show ‖Real.log (mainTerm_twinF p)‖ ≤ (8 : ℝ) * (1 / (p : ℝ) ^ 2)
  unfold mainTerm_twinF
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1 : 0 < (p : ℝ) - 1 := by linarith
    have hppos : 0 < (p : ℝ) := by linarith
    have hsq : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos hp1 2
    have hu0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hu_le : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hsq (by norm_num)]; nlinarith
    have h2u_le : 2 * (1 / ((p : ℝ) - 1) ^ 2) ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ hsq (pow_pos hppos 2)]
      nlinarith
    rw [Real.norm_eq_abs]
    exact le_trans (mainTerm_abs_log_le hu0 hu_le) h2u_le
  · rw [Real.log_one, norm_zero]; positivity

theorem mainTerm_C2_pos : 0 < mainTerm_C2 :=
  lt_of_lt_of_eq (Real.exp_pos _)
    (Real.rexp_tsum_eq_tprod mainTerm_twinF_pos mainTerm_summable_log_twinF)

end ReflectedJordan

open Finset
noncomputable section
namespace ReflectedJordan

def j (N q : ℕ) : ℝ :=
  if q = 2 then 2 else if 2 < q ∧ q ∣ N then ((q:ℝ)-1)/(q-2:ℝ) else 1
def corr (N : ℕ) (F : Finset ℕ) := ∏ q ∈ F, j N q
def rho (N : ℕ) := ∏ q ∈ N.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1)/(q-2:ℝ)
def base (N d q : ℕ) := ((N : ZMod q) * (d : ZMod q)⁻¹).val
def bad (N d : ℕ) (A F : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (if q ∈ A then {0} else ∅) ∪
    (if q ∈ F ∧ ¬ q ∣ d then {base N d q} else ∅)
def Vloc (N d : ℕ) (A F : Finset ℕ) (q : ℕ) : ℝ :=
  1 - ((bad N d A F q).card:ℝ)/q

variable {N d q x : ℕ} {A F : Finset ℕ}

lemma j1 (N q : ℕ) : 1 ≤ j N q := by
  unfold j
  split
  · norm_num
  split
  next h =>
    have h2 : (2:ℝ) < q := by exact_mod_cast h.1
    rw [le_div_iff₀ (by linarith)]
    linarith
  next => exact le_rfl

lemma corr1 (N : ℕ) (F : Finset ℕ) : 1 ≤ corr N F :=
  one_le_prod₀ fun q _ => j1 N q

lemma rho1 (N : ℕ) : 1 ≤ rho N := by
  apply one_le_prod₀
  intro q hq
  have h2 : (2:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma corr_le (hN : N ≠ 0) (hF : ∀ q ∈ F, q.Prime) :
    corr N F ≤ 2 * rho N := by
  let D := N.primeFactors.filter (fun q => 2 < q)
  have hh : (∏ q ∈ insert 2 D, j N q) = 2 * rho N := by
    rw [prod_insert (show 2 ∉ D from by simp [D]), show j N 2 = 2 by simp [j]]
    congr 1
    apply prod_congr rfl
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    simp [j,h2.ne',h2,(Nat.mem_primeFactors.mp h1).2.1]
  rw [← hh]
  have h1 : corr N F = ∏ q ∈ F ∩ insert 2 D, j N q := by
    symm
    refine prod_subset inter_subset_left fun q hq h => ?_
    have h2 : q ≠ 2 := fun he => h (mem_inter.mpr ⟨hq,mem_insert.mpr (Or.inl he)⟩)
    have h3 : ¬ (2 < q ∧ q ∣ N) := fun he =>
      h (mem_inter.mpr ⟨hq,mem_insert_of_mem (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hF q hq,he.2,hN⟩,he.1⟩)⟩)
    simp [j,h2,h3]
  rw [h1]
  exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    (fun q _ => zero_le_one.trans (j1 N q)) (fun q _ _ => j1 N q)

lemma base_eq (hq : q.Prime) (h : ¬ q ∣ d) :
    (base N d q : ZMod q) * d = N := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  have hd : (d:ZMod q) ≠ 0 := fun he => h ((ZMod.natCast_eq_zero_iff d q).mp he)
  rw [base, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd, mul_one]

lemma base_zero (hq : q.Prime) (h : ¬ q ∣ d) :
    base N d q = 0 ↔ q ∣ N := by
  constructor
  · intro he
    have hm := base_eq (N := N) hq h
    rw [he, Nat.cast_zero, zero_mul] at hm
    exact (ZMod.natCast_eq_zero_iff N q).mp hm.symm
  · intro he
    rw [base, (ZMod.natCast_eq_zero_iff N q).mpr he, zero_mul, ZMod.val_zero]

lemma bad_spec (N d : ℕ) (A F : Finset ℕ) (he : 2 ∣ N) (hq : q.Prime) :
    (bad N d A F q).card ≤ min 2 (q-1) ∧ ∀ c ∈ bad N d A F q, c < q := by
  let : NeZero q := ⟨hq.ne_zero⟩
  have hq2 := hq.two_le
  constructor
  · by_cases hd : q ∈ F ∧ ¬ q ∣ d
    · by_cases hq' : q = 2
      · have hz := (base_zero hq hd.2).mpr (show q ∣ N from hq' ▸ he)
        unfold bad
        rw [ite_eq_left hd,hz]
        split <;> simp <;> omega
      · have hc : (bad N d A F q).card ≤ 2 := by
          unfold bad
          refine (card_union_le _ _).trans ?_
          split_ifs <;> simp
        omega
    · unfold bad
      rw [ite_eq_right hd]
      split <;> simp <;> omega
  · intro c hc
    obtain h|h := mem_union.mp hc
    · split at h
      · exact (mem_singleton.mp h).symm ▸ hq.pos
      · simp at h
    · split at h
      · rw [mem_singleton.mp h]; exact ZMod.val_lt _
      · simp at h

lemma vl_nn (he : 2 ∣ N) (hq : q.Prime) : 0 ≤ Vloc N d A F q := by
  have h := (bad_spec N d A F he hq).1
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  unfold Vloc
  rw [sub_nonneg,div_le_iff₀ hp,one_mul]
  exact_mod_cast (show (bad N d A F q).card ≤ q by omega)

lemma collision (hq : q.Prime) (hn : q ∣ N) : 1 ≤ v q * j N q := by
  by_cases h2 : q = 2
  · subst q; norm_num [v,j]
  have h3 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm h2)
  have hr : (2:ℝ) < q := by exact_mod_cast h3
  have hh : 0 < (q:ℝ)-2 := by linarith
  simp only [v,j,ite_eq_right h2,ite_eq_left (And.intro h3 hn)]
  field_simp
  nlinarith

lemma local_bound (hq : q.Prime) (hd : d ≠ 0) (ha : ∀ l ∈ A, ¬ l ∣ d) :
    Vloc N d A F q * (if q ∈ d.primeFactors then v q else 1) ≤
      (if q ∈ A then v q else 1) * (if q ∈ F then v q else 1) *
      (if q ∈ F then j N q else 1) := by
  have hv := (vp hq).le
  have hj := j1 N q
  have hu := le_mul_of_one_le_right hv hj
  have hm : q ∈ d.primeFactors ↔ q ∣ d := by simp [Nat.mem_primeFactors,hq,hd]
  simp only [hm]
  by_cases hqd : q ∣ d
  · have hqa : q ∉ A := fun h => ha q h hqd
    by_cases hf : q ∈ F
    · simpa [Vloc,bad,hqa,hqd,hf] using hu
    · simpa [Vloc,bad,hqa,hqd,hf] using v_le q
  rw [ite_eq_right hqd, mul_one]
  by_cases hf : q ∈ F
  · by_cases hqa : q ∈ A
    · by_cases hn : q ∣ N
      · have hh := mul_le_mul_of_nonneg_left (collision hq hn) hv
        rw [mul_one, ← mul_assoc] at hh
        simpa [Vloc,bad,hqa,hf,hqd,(base_zero hq hqd).mpr hn,v] using hh
      · have hne : (0:ℕ) ≠ base N d q := Ne.symm (mt (base_zero hq hqd).mp hn)
        have hcard : (bad N d A F q).card = 2 := by simp [bad,hqa,hf,hqd,hne]
        rw [Vloc,hcard,ite_eq_left hqa,ite_eq_left hf,ite_eq_left hf]
        refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hv hv) hj)
        have hp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
        unfold v
        push_cast
        field_simp
        nlinarith
    · simpa [Vloc,bad,hqa,hf,hqd,v] using hu
  · by_cases hqa : q ∈ A <;> simp [Vloc,bad,hqa,hf,v]

lemma prod_ift {Z S : Finset ℕ} (hs : S ⊆ Z) (g : ℕ → ℝ) :
    (∏ q ∈ Z, (if q ∈ S then g q else 1)) = ∏ q ∈ S, g q := by
  rw [← prod_filter, show Z.filter (· ∈ S) = S from by ext q; simp; exact fun h => hs h]

lemma density (he : 2 ∣ N) (hd : d ≠ 0) (ha : ∀ l ∈ A, ¬ l ∣ d)
    {Z : Finset ℕ} (hz : ∀ q ∈ Z, q.Prime) (hA : A ⊆ Z) (hF : F ⊆ Z) :
    (∏ q ∈ Z, Vloc N d A F q) * V d.primeFactors ≤ V A * V F * corr N F := by
  have hp : 0 ≤ ∏ q ∈ Z, Vloc N d A F q :=
    prod_nonneg fun q h => vl_nn he (hz q h)
  have hv := Vsub (filter_subset (fun q => q ∈ Z) d.primeFactors)
    (fun q h => Nat.prime_of_mem_primeFactors h)
  have hm : d.primeFactors.filter (· ∈ Z) = Z.filter (· ∈ d.primeFactors) := by
    ext q; simp [and_comm]
  rw [hm] at hv
  refine (mul_le_mul_of_nonneg_left hv hp).trans ?_
  rw [V,prod_filter,← prod_mul_distrib,V,V,corr,← prod_ift hA v,← prod_ift hF v,← prod_ift hF (j N),
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀
  · intro q h
    apply mul_nonneg (vl_nn he (hz q h))
    split
    · exact (vp (hz q h)).le
    · exact zero_le_one
  exact fun q h => local_bound (hz q h) hd ha

end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan

def sift (x d : ℕ) (A F : Finset ℕ) : Finset ℕ :=
  (Ioc (x/2) x).filter fun n =>
    d ∣ n ∧ (∀ q ∈ A, ¬ q ∣ n) ∧ ∀ q ∈ F, ¬ q ∣ 2*x-n

variable {x d n q : ℕ} {A F : Finset ℕ}

lemma no_bad (hn : n ∈ sift x d A F) (hq : q.Prime) :
    (n/d) % q ∉ bad (2*x) d A F q := by
  obtain ⟨hi,hd,ha,hf⟩ := mem_filter.mp hn
  have hnx := (mem_Ioc.mp hi).2
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  intro hb
  obtain h|h := mem_union.mp hb
  · split at h
    next hqa =>
      have hdv := Nat.dvd_of_mod_eq_zero (mem_singleton.mp h)
      exact ha q hqa ((dvd_mul_of_dvd_left hdv d).trans (by rw [Nat.div_mul_cancel hd]))
    next => simp at h
  · split at h
    next hqf =>
      have hmod := mem_singleton.mp h
      have hz : ((n/d : ℕ) : ZMod q) = (base (2*x) d q : ZMod q) := by
        rw [← hmod, ZMod.natCast_mod]
      have he : (n:ZMod q) = ((2*x : ℕ):ZMod q) := by
        calc
          _ = (((n/d)*d : ℕ) : ZMod q) := by rw [Nat.div_mul_cancel hd]
          _ = _ := by rw [Nat.cast_mul,hz,base_eq hq hqf.2]
      exact hf q hqf.1 ((Nat.modEq_iff_dvd' (by omega : n ≤ 2*x)).mp
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp he))
    next => simp at h

def survivors (N d m : ℕ) (A F Z : Finset ℕ) :=
  (Ico (0:ℤ) (m:ℤ)).filter fun t =>
    ∀ q ∈ Z, (t % (q:ℤ)).toNat ∉ bad N d A F q

lemma count_le (A F : Finset ℕ) {Z : Finset ℕ} (hz : ∀ q ∈ Z, q.Prime) :
    (sift x d A F).card ≤ (survivors (2*x) d (x/d+1) A F Z).card := by
  apply card_le_card_of_injOn (fun n => ((n/d : ℕ):ℤ))
  · intro n hn
    have hnx := (mem_Ioc.mp (mem_filter.mp hn).1).2
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by positivity,?_⟩,?_⟩
    · dsimp only; exact_mod_cast (show n/d < x/d+1 from Nat.lt_succ_of_le (Nat.div_le_div_right hnx))
    · intro q hq
      rw [← Int.natCast_emod, Int.toNat_natCast]
      exact no_bad hn (hz q hq)
  · intro a ha b hb h
    dsimp only at h
    have he : a/d = b/d := by exact_mod_cast h
    exact (Nat.div_mul_cancel (mem_filter.mp ha).2.1).symm.trans
      ((congrArg (· * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hb).2.1))

def MainCount (x d : ℕ) (A F : Finset ℕ) :=
  ((x:ℝ) / d) * (V A * V F * corr (2*x) F) / V d.primeFactors

lemma count_sieve : ∃ c : ℝ, 0 < c ∧ ∀ x d : ℕ, 0 < d → d ≤ x →
    ∀ (A F : Finset ℕ) (u y : ℝ), 2 ≤ u → u < y →
    A ⊆ ps u → F ⊆ ps u → (∀ q ∈ A, ¬ q ∣ d) →
    ((sift x d A F).card:ℝ) ≤ 2 * (1+c) * MainCount x d A F + c * (y*Real.log y) := by
  obtain ⟨c,hc,hs⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨c,hc,?_⟩
  intro x d hd hdx A F u y hu hy hA hF ha
  let m := x/d+1
  let B := bad (2*x) d A F
  let D := ∏ q ∈ ps u, Vloc (2*x) d A F q
  have he : 2 ∣ 2*x := dvd_mul_right _ _
  have hm : 0 < (m:ℝ) := by unfold m; positivity
  have hml : (m:ℝ) ≤ 2*((x:ℝ)/d) := by
    have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
    have h1 : (1:ℝ) ≤ (x:ℝ)/d := by rw [le_div_iff₀ hdr,one_mul]; exact_mod_cast hdx
    have h2 : ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d := by
      rw [le_div_iff₀ hdr]
      exact_mod_cast Nat.div_mul_le_self x d
    unfold m
    push_cast
    linarith
  have hv := Vpos (S := d.primeFactors) (fun _ h => Nat.prime_of_mem_primeFactors h)
  have hD : 0 ≤ D := prod_nonneg fun q hq => vl_nn he (pp q hq)
  have hmain : (m:ℝ) * D ≤ 2 * MainCount x d A F := by
    refine (mul_le_mul_of_nonneg_right hml hD).trans ?_
    unfold MainCount
    rw [mul_assoc,← mul_div_assoc,le_div_iff₀ hv]
    have ht : D * V d.primeFactors ≤ V A * V F * corr (2*x) F :=
      density he hd.ne' ha pp hA hF
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (x:ℝ)/d)]
  have ht := hs u y (fun q => (B q).card) B (Ico (0:ℤ) (m:ℤ)) m hu hy hm
    (fun q hq _ => ⟨rfl,bad_spec _ _ _ _ he hq⟩)
    (fun a hsq _ _ => edgeSieve_ico_sieve_level m a hsq B (fun q => (B q).card)
      (fun q hq => ⟨rfl,(bad_spec _ _ _ _ he (Nat.prime_of_mem_primeFactors hq)).2⟩))
  have hs' : ((survivors (2*x) d m A F (ps u)).card:ℝ) - m * D ≤
      c * (m * D * Real.exp (-(Real.log y / Real.log u)) + y * Real.log y) :=
    (le_abs_self _).trans ht
  have hh : Real.exp (-(Real.log y / Real.log u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))))
  have hcard : ((sift x d A F).card:ℝ) ≤ (survivors (2*x) d m A F (ps u)).card :=
    by exact_mod_cast count_le A F pp
  linarith only [hcard,hs',mul_le_mul_of_nonneg_left hh (show 0 ≤ c*m*D by positivity),
    hmain,mul_le_mul_of_nonneg_left hmain hc.le]

def top (x : ℕ) : ℝ := (x:ℝ)^((1:ℝ)/16)
def level (x : ℕ) : ℝ := (x:ℝ)^((1:ℝ)/8)
def cap (x : ℕ) : ℝ := (x:ℝ)^((3:ℝ)/4)
def cut (x : ℕ) : ℝ := Real.exp (Real.rpow (Real.log (x:ℝ)) (1/10))
def model (x : ℕ) := (range (Nat.ceil (cut x))).filter Nat.Prime

structure Large (x : ℕ) (C : ℝ) : Prop where
  hx : 2 ≤ x
  hl : 256 ≤ Real.log x
  hc : C^2 * Real.log x ^ 3 ≤ level x

open Filter in
lemma eventually_large {C : ℝ} (hc : 0 < C) : ∃ X : ℕ, 2 ≤ X ∧ ∀ x ≥ X, Large x C := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1/8)).bound
    (by positivity : 0 < (C^2)⁻¹)
  have hh : ∀ᶠ x : ℕ in atTop, Large x C := by
    filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop 256),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs] with x hx h1 h2
    change 256 ≤ Real.log x at h1
    have h3 : 0 < Real.log x := by linarith
    change ‖Real.log (x:ℝ) ^ (3:ℝ)‖ ≤ (C^2)⁻¹ * ‖level x‖ at h2
    have hy : 0 ≤ level x := by unfold level; positivity
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hy,abs_of_pos (by positivity),
      Real.rpow_ofNat, le_inv_mul_iff₀ (by positivity)] at h2
    exact ⟨hx,h1,h2⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hh
  exact ⟨X,(hX X le_rfl).hx,hX⟩

variable {C : ℝ}
lemma top_log (hx : 2 ≤ x) : Real.log (top x) = Real.log x / 16 := by
  rw [top, Real.log_rpow (by positivity)]; ring

lemma top_bounds (h : Large x C) :
    2 ≤ top x ∧ top x < level x ∧ top x < x ∧ cut x ≤ top x := by
  have hx := h.hx
  have h1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hl := h.hl
  have hp : 0 < top x := by unfold top; positivity
  refine ⟨?_, Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num), ?_, ?_⟩
  · apply (Real.log_le_log_iff (by norm_num) hp).mp
    rw [top_log hx]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · apply (Real.log_lt_log_iff hp (by positivity)).mp
    rw [top_log hx]
    linarith
  · rw [cut, ← Real.le_log_iff_exp_le hp, top_log hx]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Real.log x)
      (by norm_num : (1:ℝ)/10 ≤ 1/2)).trans ?_
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    constructor <;> nlinarith

lemma model_sub (h : Large x C) : model x ⊆ ps (top x) := by
  intro q hq
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  have hu := (Nat.lt_ceil.mp (mem_range.mp h1))
  exact (mps (by unfold top; positivity)).mpr ⟨h2,hu.le.trans (top_bounds h).2.2.2⟩

lemma error_small (h : Large x C) (hd : (d:ℝ) ≤ cap x) :
    (level x * Real.log (level x)) * (C*Real.log x)^2 * d ≤ x := by
  have hx := h.hx
  have h0 : 0 < (x:ℝ) := by positivity
  have hl := logpos hx
  have hy : 0 < level x := by unfold level; positivity
  have ht : Real.log (level x) ≤ Real.log x := by
    rw [level, Real.log_rpow h0]
    linarith
  calc
    _ ≤ (level x * Real.log x) * (C*Real.log x)^2 * d := by gcongr
    _ = level x * (C^2 * Real.log x ^ 3) * d := by ring
    _ ≤ level x * level x * cap x := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h.hc hy.le) hd (by positivity) (by positivity)
    _ = _ := by
      unfold level cap
      rw [← Real.rpow_add h0,← Real.rpow_add h0,show (1:ℝ)/8+1/8+3/4=1 by norm_num, Real.rpow_one]

lemma absorb (h : Large x C) (he : EulerBound C) (hd : 0 < d) (hd' : (d:ℝ) ≤ cap x)
    (hA : A ⊆ ps (top x)) (hF : F ⊆ ps (top x)) :
    level x * Real.log (level x) ≤ MainCount x d A F := by
  have hx := h.hx
  have hc := he.1
  have hl := logpos hx
  have hp := (top_bounds h).1
  have ht : ps (top x) ⊆ ps x :=
    ps_mono (by linarith) (top_bounds h).2.2.1.le
  have hm (S : Finset ℕ) (hs : S ⊆ ps (top x)) :
      1 ≤ C * Real.log x * V S :=
    (he.2.2 x (by exact_mod_cast hx)).trans (mul_le_mul_of_nonneg_left
      (Vsub (hs.trans ht) pp) (by positivity))
  have hv : 1 ≤ (C * Real.log x)^2 * (V A * V F * corr (2*x) F) := by
    have hb := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hm A hA) (hm F hF)) (corr1 (2*x) F)
    convert hb using 1
    ring
  have hy : 0 ≤ level x * Real.log (level x) := by
    have ht' := (top_bounds h).2.1
    exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have hvd := Vpos (S := d.primeFactors) (fun _ hh => Nat.prime_of_mem_primeFactors hh)
  have hvd' : V d.primeFactors ≤ 1 := by
    simpa [V] using Vsub (empty_subset d.primeFactors)
      (fun _ hh => Nat.prime_of_mem_primeFactors hh)
  have ht' : 0 ≤ V A * V F * corr (2*x) F :=
    mul_nonneg (mul_nonneg (Vpos (fun q hq => pp q (hA hq))).le
      (Vpos (fun q hq => pp q (hF hq))).le) (zero_le_one.trans (corr1 _ _))
  rw [MainCount, le_div_iff₀ hvd]
  refine (mul_le_of_le_one_right hy hvd').trans ?_
  refine (le_mul_of_one_le_right hy hv).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    (error_small h hd')) ht'

def Sieve (x : ℕ) (K : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → (d:ℝ) ≤ cap x → ∀ A F : Finset ℕ, A ⊆ ps (top x) →
    F ⊆ ps (top x) → (∀ q ∈ A, ¬ q ∣ d) →
    ((sift x d A F).card:ℝ) ≤ K * MainCount x d A F

lemma sieve_exists : ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, EulerBound C → ∀ x, Large x C → Sieve x K := by
  obtain ⟨c,hc,hs⟩ := count_sieve
  refine ⟨2*(1+c)+c,by positivity,?_⟩
  intro C he x h d hd hd' A F hA hF ha
  have hx : 2 ≤ (x:ℝ) := by exact_mod_cast h.hx
  have hdx : d ≤ x := by
    have hh : cap x ≤ (x:ℝ) := by
      unfold cap
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x)
        (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast hd'.trans hh
  obtain ⟨hu,hy,_⟩ := top_bounds h
  rw [add_mul]
  exact (hs x d hd hdx A F _ _ hu hy hA hF ha).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (absorb h he hd hd' hA hF) hc.le))

end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan

def S (x : ℕ) := 2 * mainTerm_C2 * rho (2*x)
def a (x n : ℕ) := if (2*x-n).Prime then Real.log (2*x-n : ℕ) / S x else 0
def b (x n : ℕ) := if ∀ q ∈ model x, ¬ q ∣ 2*x-n then (V (model x))⁻¹ / S x else 0
def unitMass (x d : ℕ) (A : Finset ℕ) := ((x:ℝ)/d) * V A / V d.primeFactors

lemma weight_eq (x n : ℕ) : weight x n = a x n + b x n + 1 := by
  unfold weight a b
  dsimp only
  rw [prod_inv_distrib]
  rfl

lemma sp (x : ℕ) : 0 < S x :=
  mul_pos (mul_pos (by norm_num) mainTerm_C2_pos) (lt_of_lt_of_le zero_lt_one (rho1 _))

variable {x d n : ℕ} {C K : ℝ} {A F : Finset ℕ}

lemma induced (hF : F ⊆ ps (top x)) (hx : 2 ≤ x) :
    corr (2*x) F ≤ S x / mainTerm_C2 := by
  rw [le_div_iff₀ mainTerm_C2_pos]
  refine (mul_le_mul_of_nonneg_right
    (corr_le (by omega : 2*x ≠ 0) (fun q hq => pp q (hF hq))) mainTerm_C2_pos.le).trans_eq ?_
  unfold S; ring

lemma mpos (hA : A ⊆ ps (top x)) : 0 ≤ unitMass x d A :=
  div_nonneg (mul_nonneg (by positivity) (Vpos fun q hq => pp q (hA hq)).le)
    (Vpos fun _ h => Nat.prime_of_mem_primeFactors h).le

lemma pay (h : Large x C) (hk : 0 < K) (hs : Sieve x K)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ cap x)
    (hA : A ⊆ ps (top x)) (ha : ∀ q ∈ A, ¬ q ∣ d)
    (hF : F ⊆ ps (top x)) (w : ℕ → ℝ) (B M : ℝ) (hb : 0 ≤ B)
    (hm : B * V F ≤ M)
    (hw : ∀ n ∈ sift x d A ∅, w n ≤ if ∀ q ∈ F, ¬ q ∣ 2*x-n then B / S x else 0) :
    (∑ n ∈ sift x d A ∅, w n) ≤ K * unitMass x d A * (M / mainTerm_C2) := by
  classical
  have he : (sift x d A ∅).filter (fun n => ∀ q ∈ F, ¬ q ∣ 2*x-n) = sift x d A F := by
    ext n
    simp [sift,and_assoc]
  have hv := Vpos (S := F) (fun q hq => pp q (hF hq))
  have hp := sp x
  have ht := mainTerm_C2_pos
  have hmf := mul_nonneg hb hv.le
  have hmc := mul_le_mul_of_nonneg_left (induced hF h.hx) hmf
  have h1 : B * V F * corr (2*x) F / S x ≤ M / mainTerm_C2 := by
    refine (div_le_div_of_nonneg_right hmc hp.le).trans ?_
    rw [← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hp.ne']
    exact div_le_div_of_nonneg_right hm ht.le
  refine (sum_le_sum hw).trans ?_
  rw [← sum_filter,he,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hs d hd hd' A F hA hF ha) (div_nonneg hb hp.le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
    (mul_nonneg hk.le (mpos (d:=d) hA)))
  unfold MainCount unitMass
  ring

lemma asp (h : Large x C) (n : ℕ) (hn : n ∈ sift x d A ∅) :
    a x n ≤ if ∀ q ∈ ps (top x), ¬ q ∣ 2*x-n then (2 * Real.log x) / S x else 0 := by
  have hx := h.hx
  have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).2
  have hs := sp x
  unfold a
  split
  next hp =>
    have hf : ∀ q ∈ ps (top x), ¬ q ∣ 2*x-n := by
      intro q hq hq'
      have hh := ((mps (by unfold top; positivity)).mp hq).2
      have hqx : q < x := by exact_mod_cast hh.trans_lt (top_bounds h).2.2.1
      have he := (Nat.prime_dvd_prime_iff_eq (pp q hq) hp).mp hq'
      omega
    rw [ite_eq_left hf]
    apply div_le_div_of_nonneg_right _ hs.le
    have hx2 : 2*x-n ≤ x*x := (Nat.sub_le _ _).trans (Nat.mul_le_mul_right x hx)
    have hz : (0:ℝ) < (2*x-n : ℕ) := by exact_mod_cast hp.pos
    refine (Real.log_le_log hz (by exact_mod_cast hx2 : ((2*x-n:ℕ):ℝ) ≤ (x:ℝ)*x)).trans_eq ?_
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  next =>
    have hl := logpos hx
    split <;> positivity

def weightedK (C K : ℝ) := K * ((32*C)/mainTerm_C2 + 1/mainTerm_C2 + 1)

lemma weightedK_pos (hc : 0 < C) (hk : 0 < K) : 0 < weightedK C K := by
  have := mainTerm_C2_pos
  unfold weightedK
  positivity

lemma weighted (h : Large x C) (he : EulerBound C) (hk : 0 < K) (hs : Sieve x K)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ cap x)
    (hA : A ⊆ ps (top x)) (ha : ∀ q ∈ A, ¬ q ∣ d) :
    (∑ n ∈ sift x d A ∅, weight x n) ≤ weightedK C K * unitMass x d A := by
  have hl := logpos h.hx
  have ht : 2 * Real.log x * V (ps (top x)) ≤ 32*C := by
    have hu : 1 < top x := lt_of_lt_of_le (by norm_num) (top_bounds h).1
    refine (mul_le_mul_of_nonneg_left (he.2.1 _ hu)
      (by positivity : 0 ≤ 2*Real.log x)).trans_eq ?_
    rw [top_log h.hx]
    field_simp
    ring
  have h1 := pay h hk hs hd hd' hA ha (Subset.refl _) (a x) _ _ (by positivity) ht (asp h)
  have hv := Vpos (S := model x) (fun q hq => pp q (model_sub h hq))
  have h2 := pay h hk hs hd hd' hA ha (model_sub h) (b x) (V (model x))⁻¹ 1
    (by positivity) (inv_mul_cancel₀ hv.ne').le (fun _ _ => le_rfl)
  have h3 := hs d hd hd' A ∅ hA (empty_subset _) ha
  have hem : MainCount x d A ∅ = unitMass x d A := by simp [MainCount,unitMass,V,corr]
  rw [hem] at h3
  simp only [weight_eq, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  unfold weightedK
  linarith only [h1,h2,h3]
end ReflectedJordan
end

open Finset
noncomputable section
namespace ReflectedJordan

variable {x p q n : ℕ} {A B : Finset ℕ} {R K C : ℝ}

def tag (p : ℕ) (B : Finset ℕ) := p * ∏ q ∈ B, q

lemma hlt (h : B ⊆ high x R p) (q : ℕ) (hq : q ∈ B) : q.Prime := pH (h hq)

lemma hne (h : B ⊆ high x R p) : p ∉ B :=
  fun hp => (mem_erase.mp (mem_sdiff.mp (h hp)).1).1 rfl

lemma product_pos (h : B ⊆ high x R p) : 0 < ∏ q ∈ B, q :=
  prod_pos (fun q hq => (hlt h q hq).pos)

lemma tag_pos (h : B ⊆ high x R p) (hp : 0 < p) : 0 < tag p B :=
  Nat.mul_pos hp (product_pos h)

lemma tag_cap (hx : 2 ≤ x) (h : B ⊆ high x R p)
    (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4)) (hc : (∑ q ∈ B, t x q) ≤ 1/2) :
    (tag p B:ℝ) ≤ cap x := by
  have hp' : 0 < p := hp.elim (fun he => by omega) (fun hh => hh.1.pos)
  have h1 : t x p ≤ 1/4 := hp.elim (fun he => by simp [he,t]) (fun hh => hh.2.le)
  have h2 : 0 < (tag p B:ℝ) := by exact_mod_cast tag_pos h hp'
  have h3 : ∀ q ∈ B, (q:ℝ) ≠ 0 := fun q hq => by exact_mod_cast (hlt h q hq).ne_zero
  have h4 : 0 < ((∏ q ∈ B, q : ℕ):ℝ) := by exact_mod_cast product_pos h
  rw [cap, Real.le_rpow_iff_log_le h2 (by positivity),tag,Nat.cast_mul,
    Real.log_mul (by positivity) h4.ne',Nat.cast_prod, Real.log_prod h3]
  unfold t at hc h1
  rw [← sum_div,div_le_iff₀ (logpos hx)] at hc
  rw [div_le_iff₀ (logpos hx)] at h1
  linarith

lemma tag_pf (h : B ⊆ high x R p) (hp : 0 < p) :
    (tag p B).primeFactors = p.primeFactors ∪ B := by
  rw [tag,Nat.primeFactors_mul hp.ne' (product_pos h).ne',Nat.primeFactors_prod (hlt h)]

lemma tag_free (h : B ⊆ high x R p) (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4))
    (ha : A ⊆ low x R p) (q : ℕ) (hq : q ∈ A) : ¬ q ∣ tag p B := by
  intro hd
  have hp' : 0 < p := hp.elim (fun he => by omega) (fun hh => hh.1.pos)
  have hm := Nat.mem_primeFactors.mpr ⟨pL (ha hq),hd,(tag_pos h hp').ne'⟩
  rw [tag_pf h hp',mem_union] at hm
  rcases hm with hh | hh
  · rcases hp with rfl|hh'
    · simp at hh
    rw [hh'.1.primeFactors,mem_singleton] at hh
    exact (mem_erase.mp (ha hq)).1 hh
  · exact (mem_sdiff.mp (h hh)).2 (ha hq)

lemma tag_dvd (h : B ⊆ high x R p) (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4))
    (hd : p ∣ n) (hb : B ⊆ med x R p n) : tag p B ∣ n := by
  have hd' (q : ℕ) (hq : q ∈ B) : q ∣ n := (mem_filter.mp (hb hq)).2
  rcases hp with rfl|hh
  · rw [tag,one_mul]
    exact prod_primes_dvd n (fun q hq => (hlt h q hq).prime) hd'
  rw [tag,← prod_insert (f := fun q : ℕ => q) (hne h)]
  apply prod_primes_dvd n
  · rw [forall_mem_insert]; exact ⟨hh.1.prime,fun q hq => (hlt h q hq).prime⟩
  · rw [forall_mem_insert]; exact ⟨hd,hd'⟩

lemma Vtag (h : B ⊆ high x R p) (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4)) :
    V B ≤ 2 * V (tag p B).primeFactors := by
  have hv := Vpos (hlt h)
  rcases hp with rfl | hh
  · rw [tag_pf h (by decide)]
    simp only [Nat.primeFactors_one, empty_union]
    linarith
  · rw [tag_pf h hh.1.pos,hh.1.primeFactors,singleton_union,V,V,prod_insert (hne h),← mul_assoc]
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hh.1.two_le
    apply le_mul_of_one_le_left hv.le
    unfold v
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h2]

lemma prod_beta (h : B ⊆ high x R p) :
    (∏ q ∈ B, β q) * (∏ q ∈ B, (q:ℝ)) * V B = 1 := by
  rw [V,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_eq_one fun q hq => ?_
  have h1 : (1:ℝ) < q := by exact_mod_cast (hlt h q hq).one_lt
  have h2 : 0 < (q:ℝ)-1 := by linarith
  unfold β v
  field_simp

lemma mass_bound (h : B ⊆ high x R p) (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4))
    (ha : A ⊆ low x R p) :
    unitMass x (tag p B) A ≤ (2 * x / (p:ℝ) * ∏ q ∈ B, β q) * V A := by
  have hp' : 0 < p := hp.elim (fun he => by omega) (fun hh => hh.1.pos)
  have hA := Vpos (S := A) (fun q hq => pL (ha hq))
  have hb : 0 ≤ ∏ q ∈ B, β q := prod_nonneg fun q hq => (bp (hlt h q hq)).le
  have hd : 0 < (tag p B:ℝ) := by exact_mod_cast tag_pos h hp'
  have hv := Vpos (S := (tag p B).primeFactors) (fun _ hh => Nat.prime_of_mem_primeFactors hh)
  rw [unitMass,div_le_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hd]
  have htag : ((tag p B):ℝ) = p * ∏ q ∈ B, (q:ℝ) := by simp [tag]
  rw [htag]
  calc
    _ = (x:ℝ) * V A * ((∏ q ∈ B, β q) * (∏ q ∈ B, (q:ℝ)) * V B) := by
      rw [prod_beta h,mul_one]
    _ ≤ (x:ℝ) * V A * ((∏ q ∈ B, β q) * (∏ q ∈ B, (q:ℝ)) *
        (2 * V (tag p B).primeFactors)) := by
      have hm : 0 ≤ ∏ q ∈ B, (q:ℝ) := prod_nonneg fun _ _ => by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Vtag h hp)
        (mul_nonneg hb hm)) (by positivity)
    _ = _ := by field_simp

lemma hard_est (hl : Large x C) (he : EulerBound C) (hk : 0 < K) (hs : Sieve x K)
    (hr : 1 ≤ R) (hp : p = 1 ∨ (p.Prime ∧ t x p < 1/4)) :
    Hard x R p (2 * weightedK C K * x / p) := by
  classical
  intro B h hc A ha
  have hp' : 0 < p := hp.elim (fun he' => by omega) (fun hh => hh.1.pos)
  have hd := tag_pos h hp'
  have hcap := tag_cap hl.hx h hp hc
  have hA : A ⊆ ps (top x) := by
    have hlog := logpos hl.hx
    have hz : z x R ≤ top x := by
      have htop := (top_bounds hl).1
      rw [z,← Real.le_log_iff_exp_le (by linarith),top_log hl.hx]
      exact div_le_div_of_nonneg_left hlog.le (by norm_num) (by linarith)
    exact (ha.trans (erase_subset p _)).trans (ps_mono (Real.exp_pos _).le hz)
  have hw := weighted hl he hk hs hd hcap hA (tag_free h hp ha)
  rw [← sum_filter,← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => weight_nonneg x n)).trans (hw.trans ?_)
  · intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨hn,hnA⟩ := mem_filter.mp hn
    obtain ⟨hi,hpn⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,tag_dvd h hp hpn hb,hnA,by simp⟩
  · have hc' := weightedK_pos (lt_of_lt_of_le zero_lt_one he.1) hk
    exact (mul_le_mul_of_nonneg_left (mass_bound h hp ha) hc'.le).trans_eq (by ring)

theorem raw : RawEstimate := by
  obtain ⟨C,he⟩ := euler
  obtain ⟨K,hk,hs⟩ := sieve_exists
  have hc := lt_of_lt_of_le zero_lt_one he.1
  obtain ⟨X,hX,h⟩ := eventually_large hc
  refine ⟨2 * weightedK C K,mul_pos (by norm_num) (weightedK_pos hc hk),X,hX,?_⟩
  intro x hx R hR p hp
  exact hard_est (h x hx) he hk (hs C he x (h x hx)) hR hp

end ReflectedJordan
end

open ReflectedJordan Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.FixedEvenReflectedJordanFrequencySmallFactorDomination : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧
    ∀ (x : ℕ) (R δ s : ℝ), x₀ ≤ x → 1 ≤ R → 0 ≤ δ → 1 ≤ s →
      let N := 2*x
      let L := Real.log (x : ℝ)
      let t := fun v : ℝ => Real.log v / L
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C₀ := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C₀/S else 0
      let D := fun n : ℕ => ∏ p ∈ n.primeFactors, min 2 (R*t p)
      let W := fun n => a n+b n+1
      let I := Finset.Ioc (x/2) x
      let P := (x : ℝ)/(2*L)
      (∑ n ∈ I, W n*D n) ≤ C*P*R^16 ∧
      (∑ n ∈ I.filter (fun n => ∃ p : ℕ, p ∈ n.primeFactors ∧ t p < δ), W n*D n) ≤ C*P*δ*R^17 ∧
      (∑ n ∈ I, W n * ∑ p ∈ n.primeFactors,
        (1-Real.exp (-s*t ((x : ℝ)/(n/p : ℕ))))*D (n/p)) ≤ C*s*P*R^17) := by
  classical
  have h := raw_to_uniform raw
  obtain ⟨K,hk,x₀,h0,he⟩ := h
  refine ⟨262144*K, by positivity, x₀, h0, ?_⟩
  intro x R δ s hx hR hd hs
  have hx' := h0.trans hx
  have hw : ∀ n ∈ Ioc (x/2) x, 0 ≤ weight x n := fun n _ => weight_nonneg x n
  have hp : 0 ≤ (x:ℝ)/(2*Real.log x) := by have := logpos hx'; positivity
  have hr : 0 ≤ R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (first (he x hx) hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show K ≤ 262144*K by linarith) hp) (pow_nonneg hr _))
  · exact (small hx' hw hk.le (he x hx) hR hd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show 4*K ≤ 262144*K by linarith) hp) hd) (pow_nonneg hr _))
  · exact third_of_first hx' _ hw K hk.le (fun _ h => first (he x hx) h) hR hs
