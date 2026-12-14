import Mathlib

namespace PrivatePrime
open Finset

private lemma norm_all (f : ℕ → ℂ) (h1 : f 1 = 1)
    (hm : ∀ x y : ℕ, f (x*y) = f x * f y)
    (hp : ∀ p : ℕ, Nat.Prime p → ‖f p‖ = 1) (n : ℕ) (hn : n ≠ 0) :
    ‖f n‖ = 1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => rw [h1,norm_one]
  | prime p h => exact hp p h
  | mul a b ha hb =>
    rw [hm,norm_mul,ha (left_ne_zero_of_mul hn),hb (right_ne_zero_of_mul hn),one_mul]

private lemma align (a b : ℂ) (k : ℕ) (hk : 0 < k) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖b * w^k + a‖ = ‖b‖ + ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨1,norm_one,by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1,norm_one,by simp [hb]⟩
  have ha' : (‖a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (((‖b‖:ℂ)*a)/((‖a‖:ℂ)*b)) hk
  refine ⟨w,?_,?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk.ne').mp
    rw [← norm_pow,hw,one_pow,norm_div,norm_mul,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _),mul_comm ‖b‖,
      div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb))]
  have he : b*w^k+a = ((‖b‖+‖a‖:ℝ):ℂ) * (a / (‖a‖:ℂ)) := by
    rw [hw,Complex.ofReal_add]
    field_simp
  rw [he,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ ‖b‖ + ‖a‖),
    div_self (norm_ne_zero_iff.mpr ha),mul_one]

private lemma flip_core (I S : Finset ℕ) (h : ℕ) (g f0 : ℕ → ℂ) (p : ℕ → ℕ)
    (hs : S ⊆ I)
    (hp : ∀ n ∈ S, 1 ≤ n + h ∧ (p n).Prime ∧ p n ∣ n+h)
    (hu : ∀ n ∈ S, ∀ m ∈ I, p n ∣ m+h → m=n)
    (hf : f0 1 = 1) (hm : ∀ x y : ℕ, f0 (x*y) = f0 x * f0 y)
    (hg : ∀ q : ℕ, q.Prime → ‖f0 q‖ = 1) :
    ∃ f : ℕ → ℂ,
    f 1 = 1 ∧ (∀ x y : ℕ, f (x*y) = f x * f y) ∧
    (∀ q : ℕ, q.Prime → ‖f q‖ = 1) ∧
    (∀ q : ℕ, q.Prime → q ∉ S.image p → f q = f0 q) ∧
    (∑ n ∈ S, ‖g n‖) ≤ ‖∑ n ∈ I, g n * f (n+h)‖ := by
  induction S using Finset.induction_on generalizing I with
  | empty =>
    exact ⟨f0,hf,hm,hg,fun _ _ _ => rfl,by rw [sum_empty]; exact norm_nonneg _⟩
  | @insert n S hn ih =>
    have hi : n ∈ I := hs (mem_insert_self _ _)
    have hsi : S ⊆ I.erase n := by
      intro i h
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs (mem_insert_of_mem h)⟩
    obtain ⟨f,hf1,hfm,hfg,he,hl⟩ := ih (I.erase n) hsi
      (fun i hi => hp i (mem_insert_of_mem hi))
      (fun i hi m hmi => hu i (mem_insert_of_mem hi) m (mem_of_mem_erase hmi))
    obtain ⟨hpos,hp',hd⟩ := hp n (mem_insert_self _ _)
    have hne : n+h ≠ 0 := by omega
    obtain ⟨w,hw,hal⟩ := align (∑ i ∈ I.erase n, g i * f (i+h)) (g n * f (n+h)) _
      (hp'.factorization_pos_of_dvd hne hd)
    let F (x : ℕ) := if x = 0 then (0:ℂ) else f x * w^(x.factorization (p n))
    have hoff (x : ℕ) (hx : ¬p n ∣ x) : F x = f x := by
      have hx' : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
      simp [F,hx',Nat.factorization_eq_zero_of_not_dvd hx]
    refine ⟨F,by simp [F,hf1],?_,?_,?_,?_⟩
    · intro x y
      by_cases hx : x = 0
      · simp [F,hx]
      by_cases hy : y = 0
      · simp [F,hy]
      simp only [F,ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy),
        hfm,Nat.factorization_mul hx hy,Finsupp.add_apply,pow_add]
      ring
    · intro q hq
      rw [show F q = _ from ite_eq_right hq.ne_zero,norm_mul,hfg q hq,norm_pow,hw,one_pow,one_mul]
    · intro q hq hqS
      have hpn : p n ≠ q := by
        rintro rfl
        exact hqS (mem_image_of_mem p (mem_insert_self _ _))
      rw [hoff _ (mt (Nat.prime_dvd_prime_iff_eq hp' hq).mp hpn)]
      exact he q hq (fun hq' => hqS (image_mono p (subset_insert _ _) hq'))
    rw [sum_insert hn,← add_sum_erase I _ hi]
    have e : ∑ i ∈ I.erase n, g i * F (i+h) = ∑ i ∈ I.erase n, g i * f (i+h) := by
      apply sum_congr rfl
      intro i hmi
      rw [hoff _ (fun hv => (mem_erase.mp hmi).1
        (hu n (mem_insert_self _ _) i (mem_of_mem_erase hmi) hv))]
    rw [e,show F (n+h) = f (n+h)*w^((n+h).factorization (p n)) from ite_eq_right hne,← mul_assoc,hal,norm_mul,norm_all f hf1 hfm hfg _ hne,mul_one]
    exact add_le_add le_rfl hl

theorem flip : (
letI := Classical.propDecidable;
(∀ (I S : Finset ℕ) (h : ℕ) (g f0 : ℕ → ℂ) (p_priv : ℕ → ℕ),
  S ⊆ I →
  (∀ n ∈ S, 1 ≤ n + h ∧ (p_priv n).Prime ∧ (p_priv n) ∣ (n + h)) →
  (∀ n ∈ S, ∀ m ∈ I, (p_priv n) ∣ (m + h) → m = n) →
  f0 1 = 1 → (∀ x y : ℕ, f0 (x * y) = f0 x * f0 y) →
  (∀ q : ℕ, q.Prime → ‖f0 q‖ = 1) →
  ∃ f : ℕ → ℂ,
    f 1 = 1 ∧ (∀ x y : ℕ, f (x * y) = f x * f y) ∧
    (∀ q : ℕ, q.Prime → ‖f q‖ = 1) ∧
    (∀ q : ℕ, q.Prime → q ∉ S.image p_priv → f q = f0 q) ∧
    S.sum (fun n => ‖g n‖) ≤ ‖I.sum (fun n => g n * f (n + h))‖)
) := by
  intro I S h g f0 p hs hp hu hf hm hg
  have he : @Finset.image ℕ ℕ (fun a b => Classical.propDecidable (a=b)) p S = S.image p := by
    congr!
  rw [he]
  exact flip_core I S h g f0 p hs hp hu hf hm hg

lemma use_flip (X H : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, X < n ∧ n ≤ X+H ∧ Squarefree n ∧
      ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1) :
    ∃ f : ℕ → ℂ, f 1 = 1 ∧ (∀ a b : ℕ, f (a * b) = f a * f b) ∧
      (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
      (S.card:ℝ) ≤ ‖(Finset.Ioc X (X + H)).sum
        (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * f (n + 1))‖ := by
  have he (n : ℕ) (hn : n ∈ S) := (hs n hn).2.2.2
  choose! p hp using he
  have hsub : S ⊆ Ioc X (X+H) := fun n hn => mem_Ioc.mpr ⟨(hs n hn).1,(hs n hn).2.1⟩
  have hu (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ Ioc X (X+H)) (hd : p n ∣ m + 1) :
      m = n := by
    obtain ⟨_,hbig,hd'⟩ := hp n hn
    obtain ⟨a,b⟩ := mem_Ioc.mp hm
    obtain ⟨c,d⟩ := mem_Ioc.mp (hsub hn)
    rcases lt_trichotomy m n with h | h | h
    · have hv := Nat.le_of_dvd (by omega : 0 < (n+1)-(m+1)) (Nat.dvd_sub hd' hd)
      omega
    · exact h
    have hv := Nat.le_of_dvd (by omega : 0 < (m+1)-(n+1)) (Nat.dvd_sub hd hd')
    omega
  obtain ⟨f,h1,hm,hp',_,hle⟩ := flip (Ioc X (X+H)) S 1
    (fun n => ((ArithmeticFunction.moebius n : ℤ):ℂ)) (fun _ => 1) p hsub
    (fun n hn => ⟨by omega,(hp n hn).1,(hp n hn).2.2⟩) hu rfl (by simp) (by simp)
  refine ⟨f,h1,hm,hp',le_trans ?_ hle⟩
  apply le_of_eq
  calc
    _ = ∑ _n ∈ S, (1:ℝ) := by simp
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.moebius_apply_of_squarefree (hs n hn).2.2.1]
      simp

end PrivatePrime

namespace PrivateBig
open Finset
open scoped Classical

private lemma count (X H : ℕ) (hh : 2 ≤ H) (hx : H ≤ X) (hs : 3*X ≤ H^2) :
    let S := (Finset.Ioc X (X+H)).filter (fun n => ∃ p : ℕ, Nat.Prime p ∧ H < p ∧ p ∣ n+1)
    ((X+H+1).choose H).primeFactors.card ≤ S.card + H.primeCounting := by
  intro S
  let P := ((X+H+1).choose H).primeFactors
  have hlarge : (P.filter (fun p => H < p)).card ≤ S.card := by
    have hm (p : ℕ) (hp : p ∈ P.filter (fun p => H < p)) : ∃ n ∈ S, p ∣ n+1 := by
      obtain ⟨hm,hp'⟩ := mem_filter.mp hp
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
      have h : p ∣ (X+H+1).descFactorial H := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact hd.trans (dvd_mul_left _ _)
      rw [Nat.descFactorial_eq_prod_range] at h
      obtain ⟨i,hi,hi'⟩ := (hpr.prime.dvd_finsetProd_iff _).mp h
      have := mem_range.mp hi
      have he : p ∣ X+H-i+1 := by rw [show X+H-i+1=X+H+1-i by omega]; exact hi'
      exact ⟨X+H-i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,p,hpr,hp',he⟩,he⟩
    choose! g hg hdiv using hm
    refine card_le_card_of_injOn g (fun p hp => hg p hp) ?_
    intro p hp q hq he
    by_contra hne
    have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
    have hqr := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    have hc := (Nat.coprime_primes hpr hqr).mpr hne
    have h := hc.mul_dvd_of_dvd_of_dvd (hdiv p hp) (by rw [he];exact hdiv q hq)
    have h1 := Nat.le_of_dvd (Nat.succ_pos _) h
    have h2 := (mem_Ioc.mp (mem_filter.mp (hg p hp)).1).2
    have h3 : H^2 < p*q := by
      rw [sq]
      exact Nat.mul_lt_mul_of_lt_of_lt (mem_filter.mp hp).2 (mem_filter.mp hq).2
    omega
  have hsmall : (P.filter (fun p => ¬ H < p)).card ≤ H.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt hp',(Nat.mem_primeFactors.mp hm).1⟩
  exact (card_filter_add_card_filter_not (s:=P) (fun p => H < p)).symm.trans_le
    (Nat.add_le_add hlarge hsmall)

private lemma choose_log (X H : ℕ) (hh : 2 ≤ H) (hx : H ≤ X) :
    (H:ℝ)*Real.log ((X:ℝ)/H) ≤
      (((X+H+1).choose H).primeFactors.card : ℝ) * Real.log (3*(X:ℝ)) := by
  let N := X+H+1
  let b := N.choose H
  have hn : 0 < N := by unfold N;omega
  have hb : 0 < b := Nat.choose_pos (by unfold N;omega)
  have h1 : 0 < H := by omega
  have h2 : 0 < X := by omega
  have he : ((X:ℝ)/H)^H ≤ b := by
    rw [div_pow]
    apply le_trans _ (Nat.pow_le_choose H N)
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact_mod_cast Nat.pow_le_pow_left (show X ≤ N+1-H by unfold N;omega) H
    · exact_mod_cast H.factorial_le_pow
  have hu : b ≤ (3*X)^b.primeFactors.card := by
    exact (Nat.prod_primeFactors_pow_factorization hb.ne').trans_le
      (prod_le_pow_card _ _ _ (fun p _ =>
        (Nat.pow_factorization_choose_le (p:=p) (k:=H) hn).trans (by unfold N;omega)))
  have hlt : ((X:ℝ)/H)^H ≤ (3*(X:ℝ))^b.primeFactors.card :=
    he.trans (by exact_mod_cast hu)
  have hlog := Real.log_le_log (by positivity) hlt
  rw [Real.log_pow,Real.log_pow] at hlog
  exact hlog

theorem lower : ∃ H₀ : ℕ, ∀ X H : ℕ, H₀ ≤ H → H ≤ X → 3*X ≤ H^2 →
    let S := (Finset.Ioc X (X+H)).filter (fun n => ∃ p : ℕ, Nat.Prime p ∧ H < p ∧ p ∣ n+1)
    (H:ℝ)*Real.log ((X:ℝ)/H) ≤ Real.log (3*(X:ℝ)) * (S.card:ℝ) + 8*(H:ℝ) := by
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  refine ⟨⌈Y⌉₊+2,?_⟩
  intro X H hH hx hs S
  have hh : 2 ≤ H := by omega
  have hh' : (1:ℝ) < H := by exact_mod_cast (show 1 < H by omega)
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hp := hY H ((Nat.le_ceil Y).trans (Nat.cast_le.mpr (by omega)))
  rw [Nat.floor_natCast] at hp
  have ha := (le_div_iff₀ (Real.log_pos hh')).mp hp
  have hb : Real.log (3*(X:ℝ)) ≤ 2*Real.log H := by
    have h := Real.log_le_log (show (0:ℝ) < 3*X by linarith)
      (show 3*(X:ℝ) ≤ (H:ℝ)^2 by exact_mod_cast hs)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have hc : (H.primeCounting:ℝ) * Real.log (3*(X:ℝ)) ≤ 8*H := by
    have hl : Real.log 4 + 1 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) H.primeCounting),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) H)]
  have hlog : 0 ≤ Real.log (3*(X:ℝ)) := Real.log_nonneg (by linarith)
  apply (choose_log X H hh hx).trans
  have ht : (((X+H+1).choose H).primeFactors.card:ℝ) ≤ (S.card:ℝ) + H.primeCounting := by
    exact_mod_cast count X H hh hx hs
  linarith [mul_le_mul_of_nonneg_right ht hlog]

end PrivateBig

namespace PrivatePrime
open Finset Real

private theorem fac_interval (a L d : ℕ) :
    L.factorial ∣ d^L * ∏ i ∈ range L, (d*(a+i)+1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpow
  by_cases hpd : p ∣ d
  · have hk : k ≤ L :=
      ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mp hpow).trans
        ((Nat.factorization_factorial_le_div_pred hp L).trans (Nat.div_le_self _ _))
    exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd hpd k).trans
      (pow_dvd_pow d hk)) _
  · have hc : d.Coprime (p^k) := ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right k
    have hpn := hp.pos
    have hnz : 0 < p^k := by positivity
    let _ : NeZero (p^k) := ⟨hnz.ne'⟩
    let u := ZMod.unitOfCoprime d hc
    let s := (↑(u⁻¹) : ZMod (p^k)).val
    have hs : (d:ZMod (p^k)) * s = 1 := by
      unfold s
      rw [ZMod.natCast_zmod_val]
      exact Units.mul_inv u
    have hv : p^k ∣ d^L * (a+s).ascFactorial L :=
      dvd_mul_of_dvd_right (hpow.trans (Nat.factorial_dvd_ascFactorial _ _)) _
    apply dvd_mul_of_dvd_right
    rw [← ZMod.natCast_eq_zero_iff]
    refine Eq.trans ?_ ((ZMod.natCast_eq_zero_iff _ _).mpr hv)
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
      Nat.cast_prod, ← card_range L, ← prod_const, card_range, ← prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    linear_combination -hs

private theorem fac_row (a b d : ℕ) :
    (b-a).factorial ∣ d^(b-a) * ∏ i ∈ Ioc a b, (d*i+1) := by
  have e : Ioc a b = Ico (a+1) (b+1) := by
    ext x
    rw [mem_Ioc,mem_Ico]
    omega
  rw [e,prod_Ico_eq_prod_range,Nat.add_sub_add_right]
  exact fac_interval _ _ _

private theorem row_product (X H d : ℕ) (hH : 1 ≤ H) (hHX : H ≤ X) (hd : 1 ≤ d)
    (S : Finset ℕ) (hS : ∀ n ∈ S, X < n ∧ n ≤ X+H ∧ d ∣ n ∧
      ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1) :
    let L := (X+H)/d - X/d
    L.factorial * H ^ S.card ≤ d ^ L * (3*X)^L := by
  intro L
  let I := Ioc (X/d) ((X+H)/d)
  have hl : L ≤ H := by
    have h := Nat.div_le_div_right (c:=d)
      (Nat.add_le_add_left (show H ≤ H*d by simpa using Nat.mul_le_mul_left H hd) X)
    rw [Nat.add_mul_div_right _ _ hd] at h
    unfold L
    omega
  have hpr : ∀ n : ℕ, ∃ p : ℕ, n ∈ S → p.Prime ∧ H < p ∧ p ∣ n+1 := by
    intro n
    by_cases hn : n ∈ S
    · obtain ⟨p,hp⟩ := (hS n hn).2.2.2
      exact ⟨p,fun _ => hp⟩
    · exact ⟨1,fun e => False.elim (hn e)⟩
  choose P hP using hpr
  have hp : H ^ S.card ≤ ∏ n ∈ S, P n := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun n hn => (hP n hn).2.1.le)
  have hc : L.factorial.Coprime (∏ n ∈ S, P n) := by
    refine Nat.Coprime.prod_right (fun n hn => ?_)
    obtain ⟨h1,h2,_⟩ := hP n hn
    exact (h1.coprime_iff_not_dvd.mpr (fun e => (not_le.mpr (hl.trans_lt h2))
      (h1.dvd_factorial.mp e))).symm
  have hmul (n) (hn : n ∈ S) : d*(n/d) = n := Nat.mul_div_cancel' (hS n hn).2.2.1
  have hin : Set.InjOn (fun n => n/d) (↑S : Set ℕ) := by
    intro n hn m hm e
    calc
      n = d * (n/d) := (hmul n hn).symm
      _ = d * (m/d) := congrArg (d*·) e
      _ = m := hmul m hm
  have hsub : S.image (fun n => n/d) ⊆ I := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr ?_,
      Nat.div_le_div_right (hS n hn).2.1⟩
    rw [mul_comm,hmul n hn]
    exact (hS n hn).1
  let W := ∏ i ∈ I, (d*i+1)
  have hud : (∏ n ∈ S, P n) ∣ W := by
    have he := Finset.prod_dvd_prod_of_subset _ I (fun i => d*i+1) hsub
    rw [Finset.prod_image hin] at he
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ (fun n hn => ?_)) he
    rw [hmul n hn]
    exact (hP n hn).2.2
  have hw : 0 < W := Finset.prod_pos (fun i _ => Nat.succ_pos _)
  have hub : W ≤ (3*X)^L := by
    have e : L = I.card := (Nat.card_Ioc _ _).symm
    rw [e,← Finset.prod_const]
    refine Finset.prod_le_prod (fun i hi => ?_)
    have h := (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hi).2
    rw [mul_comm d]
    omega
  calc
    _ ≤ L.factorial * ∏ n ∈ S, P n := Nat.mul_le_mul_left _ hp
    _ ≤ d^L * W := Nat.le_of_dvd (Nat.mul_pos (pow_pos hd L) hw)
      (hc.mul_dvd_of_dvd_of_dvd (fac_row _ _ _) (dvd_mul_of_dvd_right hud _))
    _ ≤ _ := Nat.mul_le_mul_left _ hub

private theorem log_fac (L : ℕ) (Y : ℝ) (hy : 0 < Y) :
    (L:ℝ)*log Y - Y ≤ log (L.factorial:ℝ) := by
  by_cases h : L = 0
  · subst L
    simp [hy.le]
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0:ℝ) < L := by linarith
  have he := log_le_sub_one_of_pos (show 0 < Y/(L:ℝ) by positivity)
  rw [log_div hy.ne' hL0.ne'] at he
  have he' := mul_le_mul_of_nonneg_right he hL0.le
  rw [sub_mul (Y/(L:ℝ)),div_mul_cancel₀ _ hL0.ne'] at he'
  have h2 : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  linarith [Stirling.le_log_factorial_stirling h, log_nonneg hL, log_nonneg h2]

private theorem row_len (X H d : ℕ) (hd : 0 < d) :
    ((((X+H)/d - X/d : ℕ) : ℝ)) ≤ (H:ℝ)/d + 1 := by
  have h1 : (X+H)/d * d ≤ X+H := Nat.div_mul_le_self _ _
  have h2 : X < d*(X/d+1) := Nat.lt_mul_div_succ X hd
  have hu : ((X+H)/d - X/d) * d ≤ H + d := by
    rw [Nat.sub_mul]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (X/d)] at h2
    omega
  have hu' : ((((X+H)/d-X/d:ℕ):ℝ)) * d ≤ H + (d:ℝ) := by exact_mod_cast hu
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← sub_le_iff_le_add,le_div_iff₀ hd',sub_mul,one_mul]
  linarith

set_option maxHeartbeats 750000 in
theorem bad_bound (X H q : ℕ) (hH : 1 ≤ H) (hHX : H ≤ X) (hq : 2 ≤ q) (hqx : q^2 ≤ 2*X)
    (S : Finset ℕ) (hS : ∀ n ∈ S, X < n ∧ n ≤ X+H ∧ q^2 ∣ n ∧
      ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1) :
    (S.card:ℝ) * Real.log H ≤ ((H:ℝ)/(q:ℝ)^2) *
      (Real.log (3*(X:ℝ)) - Real.log H + 4*Real.log q + 2) + 4 * Real.log (3*(X:ℝ)) := by
  let L := (X+H)/q^2 - X/q^2
  let Y := (H:ℝ)/(q:ℝ)^2
  have hQ : 0 < q := by omega
  have hX : 0 < X := by omega
  have hH0 : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hQ
  have hx0 : (0:ℝ) < X := by exact_mod_cast hX
  have hy : 0 < Y := by unfold Y; positivity
  have hxH : (H:ℝ) ≤ 3*X := by exact_mod_cast (show H ≤ 3*X by omega)
  have hxq : (q:ℝ)^2 ≤ 3*X := by exact_mod_cast (show q^2 ≤ 3*X by omega)
  have lr : (L:ℝ) ≤ Y+1 := by
    unfold Y
    rw [← Nat.cast_pow]
    exact row_len X H (q^2) (pow_pos hQ 2)
  have hq1 : 0 ≤ log (q:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hh1 : 0 ≤ log (H:ℝ) := log_nonneg (by exact_mod_cast hH)
  have hq2 := log_le_log (by positivity) hxq
  rw [log_pow] at hq2
  have hl := log_le_log hH0 hxH
  have hm : (L:ℝ) * (log (3*(X:ℝ)) - log H + 4*log q) ≤
      (Y+1) * (log (3*(X:ℝ)) - log H + 4*log q) :=
    mul_le_mul_of_nonneg_right lr (by linarith)
  have hr : (L.factorial:ℝ) * (H:ℝ) ^ S.card ≤ ((q:ℝ)^2)^L * (3*(X:ℝ))^L := by
    have he : L.factorial * H ^ S.card ≤ (q^2)^L * (3*X)^L :=
      row_product X H (q^2) hH hHX (pow_pos hQ 2) S hS
    exact_mod_cast he
  have hf : 0 < (L.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos L
  have hf' := log_fac L Y hy
  have hy' : log Y = log H - 2*log q := by
    unfold Y
    rw [log_div (by positivity) (by positivity),log_pow]
    norm_num
  rw [hy'] at hf'
  have hb := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hq2 hb
  change (S.card:ℝ) * log H ≤ Y * _ + _
  linarith

end PrivatePrime

namespace PrivateSieve
open Real Finset
noncomputable section

lemma reciprocal (Q : ℕ) : (∑ q ∈ Icc 2 Q, (1:ℝ)/(q:ℝ)^2) ≤ 3/4 := by
  have step (n : ℕ) (hn : 2 ≤ n) :
      (∑ q ∈ Icc 2 n, (1:ℝ)/(q:ℝ)^2) ≤ 3/4 - 1/(n:ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      push_cast
      have hh : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
        field_simp
        linarith
      linarith
  by_cases h : 2 ≤ Q
  · exact (step Q h).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty_of_lt (by omega : Q < 2),sum_empty]
    norm_num

def cost : ℝ := 8 * ∑' n : ℕ, (n:ℝ)^(-(3/2:ℝ))
lemma cost_nn : 0 ≤ cost := by unfold cost; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

lemma log_mass (Q : ℕ) :
    (∑ q ∈ Icc 2 Q, 4*log (q:ℝ)/(q:ℝ)^2) ≤ cost := by
  have h : Summable (fun n : ℕ => (n:ℝ)^(-(3/2:ℝ))) := summable_nat_rpow.mpr (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h.sum_le_tsum (Icc 2 Q) (fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 < (q:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hq).1
  have he := log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/2)
  rw [show -(3/2:ℝ) = 1/2 - 2 by norm_num,rpow_sub hp,rpow_two]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma sum_mass (Q : ℕ) (H Z L : ℝ) (hH : 0 ≤ H) (hz : 0 ≤ Z) (hl : 0 ≤ L) :
    (∑ q ∈ Icc 2 Q, (H / (q:ℝ)^2 * (Z + 4 * log (q:ℝ) + 2) + 4 * L)) ≤
    (3/4) * H * (Z + 2) + cost * H + Q * (4 * L) := by
  have he (q : ℕ) : H / (q:ℝ)^2 * (Z + 4 * log (q:ℝ) + 2) =
      (H*(Z+2)) * (1/(q:ℝ)^2) + H * (4*log (q:ℝ)/(q:ℝ)^2) := by ring
  simp only [he,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · apply add_le_add
    · rw [show 3/4*H*(Z+2) = H*(Z+2)*(3/4) by ring]
      exact mul_le_mul_of_nonneg_left (reciprocal _) (by positivity)
    · rw [mul_comm cost H]
      exact mul_le_mul_of_nonneg_left (log_mass _) hH
  · rw [mul_left_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : Q + 1 - 2 ≤ Q)
end
end PrivateSieve

namespace PrivateSieve
open Finset Real
open scoped Classical
noncomputable section

lemma finite_sieve
    (bad : ∀ (X H q : ℕ), 1 ≤ H → H ≤ X → 2 ≤ q → q^2 ≤ 2*X →
      ∀ S : Finset ℕ, (∀ n ∈ S, X < n ∧ n ≤ X+H ∧ q^2 ∣ n ∧
        ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1) →
      (S.card:ℝ) * log H ≤ ((H:ℝ)/(q:ℝ)^2) *
        (log (3*(X:ℝ)) - log H + 4*log q + 2) + 4*log (3*(X:ℝ)))
    (X H : ℕ) (S : Finset ℕ) (D : ℝ) (hx : 3 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (hS : ∀ n ∈ S, X < n ∧ n ≤ X+H ∧ ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1)
    (hbig : (H:ℝ)*log ((X:ℝ)/H) ≤ log (3*(X:ℝ)) * (S.card:ℝ) + 8*(H:ℝ))
    (hlog : 9*log (3*(X:ℝ)) ≤ 10*log (H:ℝ))
    (hsq : (Nat.sqrt (2*X):ℝ) * (4*log (3*(X:ℝ))) ≤ (H:ℝ))
    (ht : 1000 + 100 * cost ≤ D * log (log (X:ℝ)))
    (hup : D * log (log (X:ℝ)) ≤ log (3*(X:ℝ)) - log (H:ℝ)) :
    (D/18) * (H:ℝ) * (log (log (X:ℝ)) / log (X:ℝ)) ≤
      ((S.filter Squarefree).card:ℝ) := by
  let Q := Nat.sqrt (2*X)
  let R := Icc 2 Q
  let E (q : ℕ) := S.filter (fun n => q^2 ∣ n)
  let T := S.filter (fun n => ¬Squarefree n)
  let G := S.filter Squarefree
  have htq : T ⊆ R.biUnion E := by
    intro n hn
    obtain ⟨h,hnq⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnq
    push Not at hnq
    obtain ⟨q,hq,hd⟩ := hnq
    have hv := hS n h
    have hqn := Nat.le_of_dvd (by omega : 0 < n) hd
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨hq.two_le,Nat.le_sqrt.mpr (by omega)⟩,
      mem_filter.mpr ⟨h, by rw [sq];exact hd⟩⟩
  have htc : (T.card:ℝ) ≤ ∑ q ∈ R, ((E q).card:ℝ) := by
    exact_mod_cast (card_le_card htq).trans card_biUnion_le
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hX : 3 ≤ (X:ℝ) := by exact_mod_cast hx
  have hpos : 0 < (X:ℝ) := by linarith
  have hH0 : 0 < (H:ℝ) := by linarith
  have hl : 0 ≤ log (3*(X:ℝ)) := log_nonneg (by linarith)
  have hz : 0 ≤ log (3*(X:ℝ)) - log (H:ℝ) := by linarith [cost_nn]
  have row : (T.card:ℝ)*log H ≤ (3/4)*(H:ℝ)*(log (3*(X:ℝ))-log (H:ℝ)+2) +
      cost * H + Q * (4*log (3*(X:ℝ))) := by
    refine (mul_le_mul_of_nonneg_right htc (log_nonneg hH)).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (sum_mass Q H _ _ hH0.le hz hl)
    refine sum_le_sum fun q hq => ?_
    have hq' := mem_Icc.mp hq
    refine bad X H q hh hhx hq'.1 (by rw [sq];exact Nat.le_sqrt.mp hq'.2) (E q) ?_
    intro n hn
    obtain ⟨hh',hd⟩ := mem_filter.mp hn
    have he := hS n hh'
    exact ⟨he.1,he.2.1,hd,he.2.2⟩
  have split : (S.card:ℝ) = G.card + (T.card:ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s:=S) Squarefree).symm
  have lx := log_pos (show 1 < (X:ℝ) by linarith)
  have lm : log (3*(X:ℝ)) ≤ 2*log (X:ℝ) := by
    rw [log_mul (by norm_num) hpos.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<3) hX]
  have lg : log (3*(X:ℝ)) ≤ 2 + log (X:ℝ) := by
    rw [log_mul (by norm_num) hpos.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  rw [log_div hpos.ne' hH0.ne',split] at hbig
  rw [← mul_div_assoc,div_le_iff₀ lx]
  change _ ≤ (G.card:ℝ) * _
  change (Q:ℝ) * (4*log (3*(X:ℝ))) ≤ (H:ℝ) at hsq
  linarith only [hbig,row,hsq,hH0,
    mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg T.card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_right lm (Nat.cast_nonneg G.card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left lg hH0.le, mul_le_mul_of_nonneg_left ht hH0.le,
    mul_le_mul_of_nonneg_left hup hH0.le,mul_nonneg cost_nn hH0.le]
end
end PrivateSieve

namespace PrivateSieve
open Filter Real

lemma eventual_size (D C : ℝ) (hD : 0 < D) (N : ℕ) :
    Filter.Eventually (fun X : ℕ =>
      let H : ℕ := ⌊(X:ℝ) / (Real.log (X:ℝ))^D⌋₊
      let L := Real.log (3*(X:ℝ))
      3 ≤ X ∧ 1 ≤ H ∧ N ≤ H ∧ H ≤ X ∧ 3*X ≤ H^2 ∧ 9*L ≤ 10*Real.log (H:ℝ) ∧
      (Nat.sqrt (2*X):ℝ) * (4*L) ≤ (H:ℝ) ∧ C ≤ D*Real.log (Real.log (X:ℝ)) ∧
      D*Real.log (Real.log (X:ℝ)) ≤ L-Real.log (H:ℝ)) Filter.atTop := by
  have l : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun X : ℕ => D*log (log (X:ℝ))) atTop atTop :=
    (tendsto_log_atTop.comp l).const_mul_atTop hD
  have h := l.eventually (isLittleO_log_id_atTop.bound
    (by positivity : (0:ℝ) < 1/(50*(D+1))))
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop (N^2),l.eventually_ge_atTop 1000,
    ll.eventually_ge_atTop C,h] with X hX hN hy hc hy'
  let y := log (X:ℝ)
  let z := (X:ℝ)/y^D
  let H := ⌊z⌋₊
  let L := log (3*(X:ℝ))
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hy0 : 0 < y := by change 1000 ≤ y at hy; linarith
  have hy1 : 1 ≤ y := by change 1000 ≤ y at hy; linarith
  change 1000 ≤ y at hy
  have hyl := log_nonneg hy1
  change ‖log y‖ ≤ 1/(50*(D+1))*‖y‖ at hy'
  rw [Real.norm_of_nonneg hyl, Real.norm_of_nonneg hy0.le,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at hy'
  have hdy : D*log y ≤ y/50 := by linarith
  have hly : log y ≤ y/50 := by linarith [mul_nonneg hD.le hyl]
  have hz0 : 0 < z := by unfold z;positivity
  have hz : log z = y-D*log y := by
    unfold z
    rw [log_div hx.ne' (by positivity),log_rpow hy0]
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h3 : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hL : L = log 3 + y := log_mul (by norm_num) hx.ne'
  have hLp : 0 < L := by linarith [log_pos (by norm_num : (1:ℝ)<3)]
  have hz2 : 2 ≤ z := (log_le_log_iff (by norm_num) hz0).mp (by linarith)
  have hH0 : 1 ≤ H := Nat.floor_pos.mpr (by linarith : 1 ≤ z)
  have hH : 0 < (H:ℝ) := by exact_mod_cast hH0
  have he : z/2 ≤ (H:ℝ) := by
    have ht : z < (H:ℝ)+1 := Nat.lt_floor_add_one z
    linarith
  have hu : log z - log 2 ≤ log (H:ℝ) := by
    rw [←log_div hz0.ne' (by norm_num)]
    exact log_le_log (by positivity) he
  have hv : 3*X ≤ H^2 := by
    have h : 3*(X:ℝ) ≤ (H:ℝ)^2 := by
      rw [←log_le_log_iff (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
      change L ≤ _
      linarith
    exact_mod_cast h
  refine ⟨hX,hH0,?_,?_,hv,?_,?_,hc,?_⟩
  · change N ≤ H
    nlinarith
  · exact Nat.cast_le.mp ((Nat.floor_le hz0.le).trans
      (div_le_self hx.le (one_le_rpow hy1 hD.le)))
  · change 9*L ≤ 10*log (H:ℝ)
    linarith
  · change (Nat.sqrt (2*X):ℝ) * (4*L) ≤ (H:ℝ)
    have ht : (Nat.sqrt (2*X):ℝ) ≤ √(2*(X:ℝ)) := by
      apply le_sqrt_of_sq_le
      rw [sq]
      exact_mod_cast Nat.sqrt_le (2*X)
    apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4*L)).trans
    rw [←log_le_log_iff (by positivity) hH,log_mul (by positivity) (by positivity),
      log_sqrt (by positivity),log_mul (by norm_num) hx.ne']
    have hq : log (4*L) ≤ log 8 + log y := by
      rw [←log_mul (by norm_num) hy0.ne']
      exact log_le_log (by positivity) (by linarith)
    have h8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    change (log 2+y)/2+log (4*L) ≤ _
    linarith
  · change D*log y ≤ L-log (H:ℝ)
    have hh := log_le_log hH (show (H:ℝ) ≤ z by exact Nat.floor_le hz0.le)
    linarith [log_pos (by norm_num : (1:ℝ)<3)]

end PrivateSieve

open PrivatePrime

theorem Conjectures.Goldbach.Ms03PrivatePrimeFlipAndShortWindowLowerBound : (letI := Classical.propDecidable;
(∀ (I S : Finset ℕ) (h : ℕ) (g f0 : ℕ → ℂ) (p_priv : ℕ → ℕ),
  S ⊆ I →
  (∀ n ∈ S, 1 ≤ n + h ∧ (p_priv n).Prime ∧ (p_priv n) ∣ (n + h)) →
  (∀ n ∈ S, ∀ m ∈ I, (p_priv n) ∣ (m + h) → m = n) →
  f0 1 = 1 → (∀ x y : ℕ, f0 (x * y) = f0 x * f0 y) →
  (∀ q : ℕ, q.Prime → ‖f0 q‖ = 1) →
  ∃ f : ℕ → ℂ,
    f 1 = 1 ∧ (∀ x y : ℕ, f (x * y) = f x * f y) ∧
    (∀ q : ℕ, q.Prime → ‖f q‖ = 1) ∧
    (∀ q : ℕ, q.Prime → q ∉ S.image p_priv → f q = f0 q) ∧
    S.sum (fun n => ‖g n‖) ≤ ‖I.sum (fun n => g n * f (n + h))‖) ∧
(∀ D : ℝ, 0 < D →
  ∃ c_D : ℝ, 0 < c_D ∧
    Filter.Eventually (fun X : ℕ =>
      let L : ℝ := Real.log (X : ℝ)
      let H : ℕ := ⌊(X : ℝ) / (L ^ D)⌋₊
      ∃ f : ℕ → ℂ,
        f 1 = 1 ∧ (∀ a b : ℕ, f (a * b) = f a * f b) ∧
        (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
        c_D * (H : ℝ) * (Real.log L / L) ≤
          ‖(Finset.Ioc X (X + H)).sum
            (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ) * f (n + 1))‖)
      Filter.atTop)) := by
  classical
  refine ⟨PrivatePrime.flip,?_⟩
  intro D hD
  obtain ⟨N,hN⟩ := PrivateBig.lower
  refine ⟨D/18,by positivity,?_⟩
  filter_upwards [PrivateSieve.eventual_size D (1000+100*PrivateSieve.cost) hD N] with X hx
  let H := ⌊(X:ℝ) / (Real.log (X:ℝ))^D⌋₊
  obtain ⟨hx,hh,hn,hhx,hsq,hl,hq,ht,hup⟩ := hx
  let S := (Finset.Ioc X (X+H)).filter (fun n => ∃ p : ℕ, Nat.Prime p ∧ H < p ∧ p ∣ n+1)
  have hs (n : ℕ) (h : n ∈ S) : X < n ∧ n ≤ X+H ∧ ∃ p : ℕ, p.Prime ∧ H < p ∧ p ∣ n+1 := by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_Ioc.mp ha).1,(Finset.mem_Ioc.mp ha).2,hb⟩
  have hf := PrivateSieve.finite_sieve PrivatePrime.bad_bound X H S D hx hh hhx hs
    (hN X H hn hhx hsq) hl hq ht hup
  obtain ⟨f,h1,h2,h3,h4⟩ := PrivatePrime.use_flip X H (S.filter Squarefree) (by
    intro n h
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
    have he := hs n ha
    exact ⟨he.1,he.2.1,hb,he.2.2⟩)
  exact ⟨f,h1,h2,h3,hf.trans h4⟩
