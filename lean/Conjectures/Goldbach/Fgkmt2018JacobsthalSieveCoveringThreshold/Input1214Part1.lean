import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Hypotheses121
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Bertrand
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

namespace FgkmtInput1214
noncomputable section
namespace OMA_FGKMT_H4
open Finset Real MeasureTheory
open Filter (Tendsto atTop eventually_ge_atTop)
open scoped BigOperators Classical
open Nat (Coprime totient_mul totient_prime totient_pos totient_one totient_le coprime_prod_left_iff coprime_prod_right_iff coprime_primes mul_div_cancel' div_pos div_dvd_of_dvd div_dvd_div floor_le le_floor mem_divisors mem_primesLE mem_primeFactors cast_prod cast_sub cast_one cast_zero cast_mul sub_le lcm_pos prime_two zero_le mod_lt)
open Fintype (card_coe card_prod mem_piFinset)
open Real (log_two_lt_d9 log_two_gt_d9 volume_Ioo norm_eq_abs)
abbrev Γ {n:ℕ} (h:Squarefree n):=ArithmeticFunction.moebius_apply_of_squarefree h
abbrev Δ {a b:ℕ} (h:Nat.Coprime a b):=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
abbrev Θ:=ArithmeticFunction.moebius
abbrev Ξ:=Finset
abbrev Φ:=ZMod
abbrev Ψ:=Fin
abbrev ϑ:=Nat.primesLE
abbrev ϕ {a b:ℕ} (h:Squarefree (a*b)):=Nat.squarefree_mul_iff.mp h
abbrev ϱ {n p:ℕ} (h:p∈n.primeFactors):=Nat.prime_of_mem_primeFactors h
abbrev ϖ {n p:ℕ} (h:p∈n.primeFactors):=Nat.dvd_of_mem_primeFactors h
abbrev ϵ {n:ℕ} (h:Squarefree n):=Nat.prod_primeFactors_of_squarefree h
abbrev ϰ {n:ℕ} (h:n≠0):=Nat.pos_of_ne_zero h
abbrev ς {a b c:ℕ} (h1:a∣b) (h2:a∣c):=Nat.dvd_gcd h1 h2
abbrev À (n k:ℕ):=Nat.div_le_self n k
abbrev Á (n:ℕ):=(Nat.cast_nonneg n:0≤(n:ℝ))
abbrev Â {m n:ℕ} (h:0<n) (d:m∣n):=Nat.le_of_dvd h d
abbrev Ã (a b:ℕ):=Nat.lcm_dvd_mul a b
abbrev Ä (a b:ℕ):=Nat.gcd_dvd_left a b
abbrev Å (a b:ℕ):=Nat.gcd_dvd_right a b
abbrev Æ:=@Fintype.piFinset
abbrev Ç (n:ℕ):=Fintype.card_fin n
abbrev È:=@Finset.induction_on
abbrev É {ι} {α:ι→ Type*} [Fintype ι] [DecidableEq ι] [∀ i,DecidableEq (α i)] {t:∀ i,Finset (α i)} {f:∀ i,α i} (h:f∈Fintype.piFinset t):=Fintype.mem_piFinset.mp h
abbrev Ê {ι} {α:ι→ Type*} [Fintype ι] [DecidableEq ι] [∀ i,DecidableEq (α i)] {t:∀ i,Finset (α i)} {f:∀ i,α i} (h:∀ i,f i∈t i):=Fintype.mem_piFinset.mpr h
abbrev Ë {α} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a} (h:a∈s.filter p):=mem_filter.mp h
abbrev Ì {α} {s:Finset α} {p:α→ Prop} [DecidablePred p] {a} (h:a∈s∧p a):=mem_filter.mpr h
abbrev Í {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:x∈Icc a b):=mem_Icc.mp h
abbrev Î {α} [Preorder α] [LocallyFiniteOrder α] {a b x:α} (h:a≤x∧x≤b):=mem_Icc.mpr h
abbrev Ï {α β} {s:Finset α} {t:Finset β} {p:α×β} (h:p∈s×ˢt):=mem_product.mp h
abbrev Ð {α β} {s:Finset α} {t:Finset β} {p:α×β} (h:p.1∈s∧p.2∈t):=mem_product.mpr h
abbrev Ñ {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s.erase b):=mem_erase.mp h
abbrev Ò {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a≠b∧a∈s):=mem_erase.mpr h
abbrev Ó {α} {s t:Finset α} (h:s∈t.powerset):=mem_powerset.mp h
abbrev Ô {α} {s t:Finset α} (h:s⊆t):=mem_powerset.mpr h
abbrev Õ {n p:ℕ} (h:p∈Nat.primesLE n):=Nat.mem_primesLE.mp h
abbrev Ö {n p:ℕ} (h:p≤n∧p.Prime):=Nat.mem_primesLE.mpr h
abbrev Ø {α} [DecidableEq α] {a b:α} {s:Finset α} (h:a∈s):=mem_insert_of_mem (b:=b) h
abbrev Ù {α} [DecidableEq α] (a:α) (s:Finset α):=mem_insert_self a s
abbrev Ú {α} {s t:Finset α} {f:α→ ℝ} (h:s⊆t) (g:∀ x∈t,x∉s→0≤f x):=sum_le_sum_of_subset_of_nonneg h g
abbrev Û {a b c:ℝ} (h:a≤b) (hc:0≤c):=mul_le_mul_of_nonneg_right h hc
abbrev Ü {a b c:ℝ} (h:a≤b) (hc:0≤c):=mul_le_mul_of_nonneg_left h hc
abbrev Ý {a b c:ℝ} (h:a≤b) (hc:0≤c):=div_le_div_of_nonneg_right h hc
abbrev Þ {a b c:ℝ} (ha:0≤a) (hc:0<c) (h:c≤b):=div_le_div_of_nonneg_left ha hc h
abbrev ß {α} [Fintype α] (x:α):=Finset.mem_univ x
abbrev à {α} {s:Finset α} (f:α→ℕ) {a:α} (h:a∈s):=Finset.dvd_prod_of_mem f h
abbrev á {α β} [AddCommMonoid β] {s t:Finset α} {f g:α→ β} (h:s=t) (e:∀ x∈t,f x=g x):=Finset.sum_congr h e
abbrev â {α β} [CommMonoid β] {s t:Finset α} {f g:α→ β} (h:s=t) (e:∀ x∈t,f x=g x):=Finset.prod_congr h e
abbrev ã {a b:ℝ} (ha:0≤a) (hb:0≤b):=div_nonneg ha hb
abbrev ä {a b:ℝ} (ha:0≤a) (hb:0≤b):=mul_nonneg ha hb
abbrev å {α} {s:Finset α} {f:α→ ℝ} (h:∀ x∈s,0≤f x):=Finset.sum_nonneg h
abbrev æ {α} {s:Finset α} {f:α→ ℝ} (h:∀ x∈s,0≤f x):=Finset.prod_nonneg h
abbrev ç {α} {s:Finset α} {f g:α→ ℝ} (h:∀ x∈s,f x≤g x):=Finset.sum_le_sum h
abbrev è {α} {s:Finset α} {f g:α→ ℝ} (h0:∀ x∈s,0≤f x) (h1:∀ x∈s,f x≤g x):=Finset.prod_le_prod₀ h0 h1
abbrev é {a b c d:ℝ} (h1:a≤b) (h2:c≤d) (hc:0≤c) (hb:0≤b):=mul_le_mul h1 h2 hc hb
abbrev ê {a b:ℝ} (ha:0≤a) (h:a≤b) (n:ℕ):=pow_le_pow_left₀ ha h n
abbrev ë {n m:ℕ} (h:n∣m):=Nat.mul_div_cancel' h
abbrev ì {α} (f:α→ ℝ) (s:Finset α):=Finset.abs_sum_le_sum_abs f s
abbrev í (a:ℝ):=sq_nonneg a
abbrev î {a:ℝ} (ha:0≤a) (n:ℕ):=pow_nonneg ha n
abbrev ï (a:ℝ):=abs_nonneg a
abbrev ð {a b:ℝ} (h:a≤b):=exp_le_exp.mpr h
abbrev ñ {a b:ℝ} (ha:0<a) (h:a≤b):=log_le_log ha h
abbrev ò {a:ℝ} (ha:1≤a):=log_nonneg ha
abbrev ó (x:ℝ):=add_one_le_exp x
abbrev ô {a b c d:ℝ} (hb:0<b) (hd:0<d):=div_le_div_iff₀ (a:=a) (c:=c) hb hd
abbrev õ {a b c:ℝ} (hc:0<c):=le_div_iff₀ (a:=a) (b:=b) hc
abbrev ö {a b c:ℝ} (hc:0<c):=div_le_iff₀ (a:=a) (b:=b) hc
abbrev ø {a b:ℝ} (hb:0<b):=div_le_one (a:=a) hb
abbrev ù {α} (f g:α→ℕ) {s:Finset α} (h:∀ a∈s,f a∣g a):=Finset.prod_dvd_prod_of_dvd f g h
abbrev ú {α} (s t:Finset α) (f:α→ℕ) (h:s⊆t):=Finset.prod_dvd_prod_of_subset s t f h
abbrev û {α} {t:Finset α} {s:α→ℕ} {x:ℕ} (h:∀ i∈t,Coprime (s i) x):=Nat.coprime_prod_left_iff.mpr h
abbrev ü {α} {t:Finset α} {s:α→ℕ} {x:ℕ} (h:∀ i∈t,Coprime x (s i)):=Nat.coprime_prod_right_iff.mpr h
abbrev ý {α} (s:Finset α) (p:α→ Prop) [DecidablePred p] (f:α→ ℝ):=sum_filter_add_sum_filter_not s p f
abbrev þ:=(zero_le_one:0≤(1:ℝ))
abbrev ÿ {a:ℝ} (h:0≤a):=abs_of_nonneg h
abbrev Ā (a b:ℝ):=abs_add_le a b
abbrev ā (x:ℝ):=exp_pos x
abbrev Ă {a b:ℕ} (h:a∣b):=Nat.div_dvd_of_dvd h
abbrev ă {n:ℕ} (h:0<n):=Nat.totient_pos.mpr h
abbrev Ą (a b:ℕ):=dvd_mul_left a b
abbrev ą (a b:ℕ):=dvd_mul_right a b
abbrev Ć {α β} (f:α→ β) {a b:α} (h:a=b):=congrArg f h
abbrev ć:=DecidableEq
abbrev Ĉ:=@AntitoneOn
abbrev ĉ:=@Set.InjOn
abbrev Ċ:=@Set.Icc
abbrev ċ:=@Set.Ioo
abbrev Č:=@Set.Ici
abbrev č:=@MeasureTheory.Integrable.of_bound
abbrev Ď:=Real.log_two_lt_d9
abbrev ď {a:ℝ} (h:0≤a):=Nat.floor_le h
abbrev Đ (m:ℕ) {n:ℕ} (h:0<n):=Nat.mul_div_cancel_left m h
abbrev đ:=@Finset.mem_filter
abbrev Ē:=@Finset.mul_sum
abbrev ē:=@Finset.sum_mul
abbrev Ĕ:=@Finset.sum_filter
abbrev ĕ:=@Finset.sum_sub_distrib
abbrev Ė:=@Nat.cast_prod
abbrev ė:=@Nat.cast_mul
abbrev Ę:=@Nat.cast_one
abbrev ę:=@Nat.cast_zero
abbrev Ě:=@Finset.card_univ
abbrev ě:=@Fintype.mem_piFinset
abbrev Ĝ:=@nsmul_eq_mul
abbrev ĝ:=@one_mul
abbrev Ğ:=@mul_one
abbrev ğ:=@mul_zero
abbrev Ġ:=@zero_add
abbrev ġ:=@Finset.mem_Icc
abbrev Ģ:=@Nat.mem_primesLE
abbrev ģ:=@Finset.prod_const
abbrev Ĥ:=@Finset.prod_const_one
abbrev ĥ:=@Finset.sum_const
abbrev Ħ:=@abs_mul
abbrev ħ:=@abs_div
abbrev Ĩ:=@mul_assoc
abbrev ĩ:=@mul_comm
abbrev Ī:=@Finset.prod_inv_distrib
abbrev ī:=@Finset.prod_mul_distrib
abbrev Ĭ:=@Finset.prod_div_distrib
abbrev ĭ:=@Finset.prod_pow
abbrev Į:=@one_div
abbrev į:=@pow_zero
abbrev İ:=@Real.exp_nat_mul
abbrev ı:=@Real.exp_add
abbrev Ĳ:=@Finset.sum_comm
abbrev ĳ:=@Finset.prod_one_add
abbrev Ĵ:=@sub_add_sub_cancel
abbrev ĵ:=@true_and
abbrev Ķ:=@smul_eq_mul
abbrev ķ:=@Real.rpow_natCast
abbrev ĸ:=@div_mul_eq_mul_div
abbrev Ĺ:=@Nat.squarefree_iff_prime_squarefree
abbrev ĺ:=@Nat.squarefree_mul_iff
lemma Ų (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp; omega
lemma ŷ (N : ℕ) : ∏ p ∈ ϑ N, (p : ℝ) ≤ 4 ^ N := by
  have h : ∏ p ∈ ϑ N, p = primorial N := by
    rw [primorial]; exact â (by ext p; simp [mem_primesLE]) λ _ _ ↦ rfl
  simpa using (show ((∏ p ∈ ϑ N, p : ℕ) : ℝ) ≤ ((4 ^ N : ℕ) : ℝ) by exact_mod_cast h.symm ▸ primorial_le_four_pow N)
lemma ŉ {s : Ξ ℕ} (h : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s ∧ (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) ∧ Squarefree (∏ p ∈ s, p) := by
  induction s using È with
  | empty => simp
  | @insert p t hpt ih =>
    have d := h p (Ù _ _); have f := λ q b ↦ h q (Ø b)
    obtain ⟨j, c, g⟩ := ih f
    have a : Coprime p (∏ q ∈ t, q) := ü λ q b ↦ (coprime_primes d (f q b)).mpr λ e ↦ hpt (e ▸ b)
    refine ⟨?_, ?_, ?_⟩
    · rw [prod_insert hpt, Nat.primeFactors_mul d.ne_zero (prod_pos λ q b ↦ (f q b).pos).ne', d.primeFactors, j, insert_eq]
    · rw [prod_insert hpt, totient_mul a, totient_prime d, c, prod_insert hpt]
    · rw [prod_insert hpt, ĺ]; exact ⟨a, d.squarefree, g⟩
lemma Ἁ (N : ℕ) : log (N + 1 : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / n := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Ų, sum_insert (by simp)]
    have a : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have b := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (m : ℝ) + 2) a)
    rw [log_div (by positivity) a.ne'] at b
    have : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by field_simp; ring
    rw [show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]; push_cast; linarith
lemma ŭ (m : ℕ) (a : 1 ≤ m) :
    (1 : ℝ) / ((m : ℝ) + 1) ≤ log ((m : ℝ) + 1) - log (m : ℝ) := by
  have b : (0 : ℝ) < m := by positivity
  have c := log_le_sub_one_of_pos (div_pos b (by positivity : (0 : ℝ) < (m : ℝ) + 1))
  rw [log_div b.ne' (by positivity)] at c
  have : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
  linarith
lemma ų (M N : ℕ) (a : M ≤ N) :
    ∑ n ∈ Ioc M N, (1 : ℝ) / n ≤ if M = 0 then log ((max N 1 : ℕ) : ℝ) + 1 else log ((N : ℝ) / M) := by
  induction N with
  | zero =>
    obtain rfl : M = 0 := by omega
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le a with rfl | hlt
    · rw [Ioc_self, sum_empty, ite_eq_right (Nat.succ_ne_zero m), div_self (by positivity), log_one]
    · rw [show Ioc M (m + 1) = insert (m + 1) (Ioc M m) by ext k; simp; omega, sum_insert (by simp)]
      have b := ih (by omega); split_ifs at b ⊢ with h0
      · subst h0; rcases Nat.eq_zero_or_pos m with rfl | c; · simp
        rw [max_eq_left c] at b; rw [max_eq_left (by omega : 1 ≤ m + 1)]
        have := ŭ m c; push_cast at b this ⊢; linarith
      · have c : 1 ≤ m := by omega
        have d : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have := ŭ m c
        rw [log_div (by positivity) d.ne'] at b ⊢; push_cast at b this ⊢; linarith
lemma ţ (B : ℕ) :
    (∑ p ∈ ϑ B, log (p : ℝ) / p ≤ 3 * (Nat.log 2 B + 1 : ℝ)) ∧
    (∑ p ∈ ϑ B, (1 : ℝ) / p ≤ 4 * log (log ((B + 3 : ℕ) : ℝ)) + 10) := by
  have n : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have g : ∀ k : ℕ, ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p ≤ 2 * log 4 := λ k ↦ by
    have u : ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p ≤ (∑ p ∈ ϑ (2 ^ (k + 1)), log (p : ℝ)) / (2 ^ k : ℝ) := by
      rw [sum_div]
      refine (ç λ p a ↦ ?_).trans (Ú sdiff_subset λ _ _ _ ↦ by positivity)
      simp only [mem_sdiff, Ģ, not_and] at a
      exact Þ (ò (by exact_mod_cast a.1.2.one_le)) (by positivity) (by exact_mod_cast (not_le.mp λ h ↦ a.2 h a.1.2).le)
    have w : ∑ p ∈ ϑ (2 ^ (k + 1)), log (p : ℝ) ≤ log 4 * (2 ^ (k + 1) : ℝ) := by
      have v := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
      rw [Chebyshev.theta_eq_sum_primesLE_log] at v; simpa using v
    refine u.trans ((Ý w (by positivity)).trans ?_); rw [pow_succ]; field_simp; linarith
  have d : ∀ k : ℕ, 1 ≤ k → ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), (1 : ℝ) / p ≤ 4 / k := λ k γ ↦ by
    have b : 0 < log 2 := log_pos (by norm_num); have t : (0 : ℝ) < k := by positivity
    have u : ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), (1 : ℝ) / p ≤
        (∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), log (p : ℝ) / p) / (k * log 2) := by
      rw [sum_div]; refine ç λ p a ↦ ?_; simp only [mem_sdiff, Ģ, not_and] at a
      have y : (k : ℝ) * log 2 ≤ log (p : ℝ) := by rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast (not_le.mp λ h ↦ a.2 h a.1.2).le)
      have q : (0 : ℝ) < p := by exact_mod_cast a.1.2.pos
      rw [div_div, õ (mul_pos q (mul_pos t b))]; have : (1 : ℝ) / p * (p * (k * log 2)) = k * log 2 := by field_simp [q.ne']
      linarith
    refine u.trans ((Ý (g k) (mul_pos t b).le).trans ?_); rw [n]; field_simp [b.ne']; linarith
  set K := Nat.log 2 B
  have e : ϑ B ⊆ ϑ (2 ^ (K + 1)) := λ p a ↦
    Ö ⟨(Õ a).1.trans (Nat.lt_pow_succ_log_self (by norm_num) B).le, (Õ a).2⟩
  have c : ∀ f : ℕ → ℝ, ∑ p ∈ ϑ (2 ^ (K + 1)), f p = f 2 + ∑ k ∈ Icc 1 K, ∑ p ∈ ϑ (2 ^ (k + 1)) \ ϑ (2 ^ k), f p := λ f ↦ by
    have s : ϑ 2 = {2} := by ext p; simp only [Ģ, mem_singleton]; exact ⟨λ ⟨u, v⟩ ↦ le_antisymm u v.two_le, λ h ↦ by subst h; exact ⟨le_rfl, prime_two⟩⟩
    induction K with
    | zero => simp [s]
    | succ m ih =>
      rw [Ų, sum_insert (by simp)]
      have δ : ϑ (2 ^ (m + 1)) ⊆ ϑ (2 ^ (m + 2)) := λ p a ↦
        Ö ⟨(Õ a).1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)), (Õ a).2⟩
      linarith [ih, sum_sdiff δ (f := f)]
  constructor
  · refine (Ú e λ _ _ _ ↦ by positivity).trans ((c _).trans_le ?_)
    have ζ : 2 * log (4 : ℝ) ≤ 3 := by linarith [Ď]
    refine (add_le_add (by linarith [Ď] : log (2 : ℝ) / 2 ≤ 3) (ç λ k _ ↦ (g k).trans ζ)).trans_eq ?_
    simp; ring
  · have ε : (3 : ℝ) ≤ ((B + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ B + 3)
    have α : 1 ≤ log ((B + 3 : ℕ) : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have o : (K : ℝ) ≤ 2 * log ((B + 3 : ℕ) : ℝ) := by
      rcases eq_or_ne B 0 with rfl | hB; · simp only [K, Nat.log_zero_right, ę]; linarith
      have : (K : ℝ) * log 2 ≤ log ((B + 3 : ℕ) : ℝ) := by rw [← log_pow]; exact ñ (by positivity) (by exact_mod_cast (Nat.pow_log_le_self 2 hB).trans (by omega : B ≤ B + 3))
      nlinarith [log_two_gt_d9]
    have β : ∑ k ∈ Icc 1 K, (1 : ℝ) / k ≤ log ((max K 1 : ℕ) : ℝ) + 1 := by
      simpa [show Icc 1 K = Ioc 0 K by ext j; simp; omega] using ų 0 K (zero_le K)
    have z : log ((max K 1 : ℕ) : ℝ) ≤ log (log ((B + 3 : ℕ) : ℝ)) + 1 := by
      have r : ((max K 1 : ℕ) : ℝ) ≤ 2 * log ((B + 3 : ℕ) : ℝ) := by rw [Nat.cast_max, Ę, max_le_iff]; exact ⟨o, by linarith⟩
      linarith [ñ (by exact_mod_cast (by omega : 0 < max K 1)) r, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : log ((B + 3 : ℕ) : ℝ) ≠ 0), Ď]
    refine (Ú e λ _ _ _ ↦ by positivity).trans ((c _).trans_le ?_)
    have l : ∑ k ∈ Icc 1 K, (4 : ℝ) / k = 4 * ∑ k ∈ Icc 1 K, (1 : ℝ) / k := by rw [Ē]; exact á rfl λ _ _ ↦ by ring
    refine (add_le_add le_rfl (ç λ k γ ↦ d k (Í γ).1)).trans ?_
    rw [l]; simp only [Nat.cast_ofNat]; linarith
def ŏ (P : Ξ ℕ) (N : ℕ) : ℝ := ∑ m ∈ (Icc 1 N).filter (λ m ↦ ∀ p ∈ P, ¬ p ∣ m), (1 : ℝ) / m
lemma ἢ (P : Ξ ℕ) {M N : ℕ} (h : M ≤ N) : ŏ P M ≤ ŏ P N :=
  Ú (λ m hm ↦ by simp only [đ, ġ] at hm ⊢; exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩) λ _ _ _ ↦ by positivity
lemma Ἔ {P : Ξ ℕ} {p : ℕ} (a : p.Prime) (b : p ∉ P) (c : ∀ q ∈ P, q.Prime) (N : ℕ) :
    ŏ (insert p P) N = ŏ P N - (1 / (p : ℝ)) * ŏ P (N / p) := by
  have g := ý ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)) (λ m ↦ p ∣ m) (f := λ m : ℕ ↦ (1 : ℝ) / m)
  have n : ∑ m ∈ ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)).filter (λ m ↦ ¬ p ∣ m), (1 : ℝ) / m = ŏ (insert p P) N :=
    á (by ext m; simp only [đ, mem_insert]; exact ⟨λ ⟨⟨hI, j⟩, n⟩ ↦ ⟨hI, λ q d ↦ by rcases d with rfl | d; exact n; exact j q d⟩, λ ⟨hI, j⟩ ↦ ⟨⟨hI, λ q d ↦ j q (Or.inr d)⟩, j p (Or.inl rfl)⟩⟩) λ _ _ ↦ rfl
  have j : ∑ m ∈ ((Icc 1 N).filter (λ m ↦ ∀ q ∈ P, ¬ q ∣ m)).filter (λ m ↦ p ∣ m), (1 : ℝ) / m = (1 / (p : ℝ)) * ŏ P (N / p) := by
    rw [ŏ, Ē]
    refine sum_nbij' (· / p) (p * ·) ?_ ?_ (λ m e ↦ ë (Ë e).2) (λ k _ ↦ Đ k a.pos) λ m e ↦ by
      rw [show (m : ℝ) = (p : ℝ) * ((m / p : ℕ) : ℝ) by exact_mod_cast (ë (Ë e).2).symm]; ring
    · intro m e; simp only [đ, ġ] at e ⊢
      exact ⟨⟨div_pos (Â (by omega) e.2) a.pos, Nat.div_le_div_right e.1.1.2⟩, λ q d h ↦ e.1.2 q d (h.trans (Ă e.2))⟩
    · intro k l; simp only [đ, ġ] at l ⊢
      refine ⟨⟨⟨Nat.mul_pos a.pos l.1.1, (Nat.mul_le_mul_left p l.1.2).trans (Nat.mul_div_le N p)⟩, λ q d h ↦ ?_⟩, ą p k⟩
      rcases (c q d).dvd_mul.mp h with hqp | hqk
      · exact b (((a.eq_one_or_self_of_dvd q hqp).resolve_left (c q d).ne_one) ▸ d)
      · exact l.2 q d hqk
  rw [j, n] at g; change _ = ŏ P N at g; linarith
lemma Ŵ (P : Ξ ℕ) (a : ∀ q ∈ P, q.Prime) (N : ℕ) :
    (∏ p ∈ P, (1 - 1 / (p : ℝ))) * log (N + 1 : ℝ) ≤ ŏ P N ∧
    ŏ P N ≤ (∏ p ∈ P, (1 - 1 / (p : ℝ))) * (log ((max N 1 : ℕ) : ℝ) + 1) + 2 * ∑ p ∈ P, log (p : ℝ) / ((p : ℝ) - 1) := by
  induction P using È generalizing N with
  | empty =>
    simp only [prod_empty, ĝ, sum_empty, ğ, add_zero, ŏ, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true]
    exact ⟨Ἁ N, by simpa [show Icc 1 N = Ioc 0 N by ext j; simp; omega] using ų 0 N (zero_le N)⟩
  | @insert p s hp ih =>
    have b := a p (Ù _ _); have r := λ q t ↦ a q (Ø t)
    rw [Ἔ b hp r N, prod_insert hp, sum_insert hp]
    have w : (2 : ℝ) ≤ p := by exact_mod_cast b.two_le
    have l : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by linarith [show (1 : ℝ) / p ≤ 1 by rw [ø (by linarith)]; linarith]
    have k := ih r N
    constructor
    · have := Ü k.1 l
      have := Ü (ἢ s (À N p)) (by positivity : (0 : ℝ) ≤ 1 / p)
      nlinarith
    · have d : ŏ s N - ŏ s (N / p) ≤ log (p : ℝ) + 1 := by
        have g : ŏ s N - ŏ s (N / p) ≤ ∑ m ∈ Ioc (N / p) N, (1 : ℝ) / m := by
          dsimp only [ŏ]
          have o : (Icc 1 (N / p)).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m) ⊆ (Icc 1 N).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m) := λ m c ↦ by
            simp only [đ, ġ] at c ⊢; exact ⟨⟨c.1.1, c.1.2.trans (À N p)⟩, c.2⟩
          rw [← sum_sdiff o]
          have y : ((Icc 1 N).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m)) \ ((Icc 1 (N / p)).filter (λ m ↦ ∀ q ∈ s, ¬ q ∣ m)) ⊆ Ioc (N / p) N := λ m c ↦ by
            simp only [mem_sdiff, đ, ġ, mem_Ioc] at c ⊢
            exact ⟨by by_contra h; exact c.2 ⟨⟨c.1.1.1, by omega⟩, c.1.2⟩, c.1.1.2⟩
          linarith [Ú y (f := λ m : ℕ ↦ (1 : ℝ) / m) λ _ _ _ ↦ by positivity]
        refine g.trans ((ų (N / p) N (À N p)).trans ?_)
        split_ifs with h0
        · have v : N < p := by by_contra hge; exact (div_pos (not_lt.mp hge) b.pos).ne' h0
          linarith [ñ (by exact_mod_cast (by omega : 0 < max N 1)) (by exact_mod_cast max_le v.le b.one_le : ((max N 1 : ℕ) : ℝ) ≤ p)]
        · have x : 1 ≤ N / p := ϰ h0
          have u : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le x (À N p))
          have h : (N : ℝ) / ((N / p : ℕ) : ℝ) ≤ 2 * p := by
            rw [ö (by positivity)]; have := Nat.div_add_mod N p; have := mod_lt N b.pos
            exact_mod_cast (by nlinarith : N ≤ 2 * p * (N / p))
          linarith [ñ (by positivity) h, log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : (p : ℝ) ≠ 0), Ď]
      have n : (1 / (p : ℝ)) * (log (p : ℝ) + 1) ≤ 2 * (log (p : ℝ) / ((p : ℝ) - 1)) := by
        rw [mul_div_assoc', one_div_mul_eq_div, ô (by linarith) (by linarith)]
        rcases eq_or_lt_of_le b.two_le with rfl | hp3
        · norm_num; linarith [log_two_gt_d9]
        · have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          have : (1 : ℝ) ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
          nlinarith
      have e : 0 ≤ ∑ q ∈ s, log (q : ℝ) / ((q : ℝ) - 1) :=
        å λ q t ↦ by
          have : (2 : ℝ) ≤ q := by exact_mod_cast (r q t).two_le
          exact ã (ò (by linarith)) (by linarith)
      have := Ü k.2 l
      have := Ü d (by positivity : (0 : ℝ) ≤ 1 / p)
      have : (0 : ℝ) ≤ 1 / p := by positivity
      nlinarith
abbrev ŀ (K N : ℕ) := (Icc 1 N).filter (λ n ↦ Squarefree n ∧ n.Coprime K)
def Ş (K N : ℕ) : ℝ := ∑ n ∈ ŀ K N, (1 : ℝ) / n.totient
lemma Ō (n : ℕ) (a : n ≠ 0) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := Ć ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n); push_cast at h
  have b : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by simpa [one_sub_div, Rat.cast_prod] using h
  rw [b, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a)]
lemma ś {n : ℕ} (a : Squarefree n) :
    (1 : ℝ) / n.totient = (1 / (n : ℝ)) * ∑ d ∈ n.divisors, (1 : ℝ) / d.totient := by
  have c : n ≠ 0 := a.ne_zero
  have o : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    rw [← inv_div, Ō n c, ← Ī]
    refine â rfl λ p b ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ b).two_le
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  have m : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 1)) = ∑ d ∈ n.divisors, (1 : ℝ) / d.totient := by
    rw [ĳ]
    refine sum_nbij (λ s ↦ ∏ p ∈ s, p) ?_ ?_ ?_ λ s j ↦ ?_
    · intro s j; exact mem_divisors.mpr ⟨(ϵ a) ▸ ú _ _ id (Ó j), c⟩
    · intro s₁ h s₂ g k
      rw [← (ŉ λ p b ↦ ϱ (Ó h b)).1,
        ← (ŉ λ p b ↦ ϱ (Ó g b)).1]; exact Ć Nat.primeFactors k
    · intro d l; obtain ⟨f, _⟩ := mem_divisors.mp (mem_coe.mp l)
      exact ⟨d.primeFactors, mem_coe.mpr (Ô (Nat.primeFactors_mono f c)), ϵ (a.squarefree_of_dvd f)⟩
    · have e : ∀ p ∈ s, p.Prime := λ _ b ↦ ϱ (Ó j b)
      rw [(ŉ e).2.1, Ė, Į, ← Ī]
      exact â rfl λ p b ↦ by rw [cast_sub (e p b).one_le, Ę, Į]
  rw [← m, ← o]; field_simp [Nat.cast_ne_zero.mpr c]
lemma ŵ (K a N : ℕ) (e : 1 ≤ K) (c : 2 ≤ a)
    (b : ∀ p : ℕ, p.Prime → p ≤ a → p ∣ K) :
    ŏ K.primeFactors N ≤ Ş K N ∧ Ş K N ≤ (1 + 2 / (a : ℝ)) * ŏ K.primeFactors N := by
  have ζ : ∀ m : ℕ, (∀ p ∈ K.primeFactors, ¬ p ∣ m) ↔ m.Coprime K := λ m ↦ by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    exact ⟨λ h ↦ by_contra λ h0 ↦ by obtain ⟨p, g, z⟩ := Nat.exists_prime_and_dvd h0; exact h p (mem_primeFactors.mpr ⟨g, z.trans (Ä K m), by omega⟩) (z.trans (Å K m)),
      λ h p g υ ↦ (ϱ g).not_dvd_one (h ▸ ς (ϖ g) υ)⟩
  set S := ŀ K N; set C := (Icc 1 N).filter (λ m ↦ m.Coprime K)
  have l : ŏ K.primeFactors N = ∑ m ∈ C, (1 : ℝ) / m := by dsimp only [ŏ, C]; congr 1; ext m; simp only [đ, ζ]
  constructor
  · rw [l, Ş]
    let u : ℕ → ℕ := λ m ↦ ∏ p ∈ m.primeFactors, p
    have γ : ∀ m ∈ C, u m ∈ S := λ m ν ↦ by
      simp only [C, S, đ, ġ] at ν ⊢; have y := Nat.prod_primeFactors_dvd m
      have v : ∀ p ∈ m.primeFactors, p.Prime := λ _ g ↦ ϱ g
      exact ⟨⟨prod_pos λ p g ↦ (v p g).pos, (Â (by omega) y).trans ν.1.2⟩, (ŉ v).2.2, ν.2.coprime_dvd_left y⟩
    rw [← sum_fiberwise_of_maps_to γ]; refine ç λ n o ↦ ?_
    have ψ : n ≠ 0 := (Ë o).2.1.ne_zero
    have ι : ∀ (P : Ξ ℕ), (∀ p ∈ P, p.Prime) → ∀ M : ℕ, ∑ q ∈ (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ P), (1 : ℝ) / q ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
      intro P; induction P using È with
      | empty =>
        intro _ M; simp only [prod_empty]
        have θ : (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ ∅) ⊆ {1} := λ q σ ↦ by
          simp only [đ, ġ, subset_empty, mem_singleton] at σ ⊢; by_contra H
          obtain ⟨p, g, z⟩ := Nat.exists_prime_and_dvd H
          exact notMem_empty p (σ.2 ▸ mem_primeFactors.mpr ⟨g, z, by omega⟩)
        exact (Ú θ λ _ _ _ ↦ by positivity).trans (by simp)
      | @insert p s hps ih =>
        intro v M; have w := v p (Ù _ _); have Z := λ q σ ↦ v q (Ø σ)
        let f : ℕ × ℕ → ℕ := λ x ↦ p ^ x.1 * x.2
        have T : (Icc 1 M).filter (λ q ↦ q.primeFactors ⊆ insert p s) ⊆ ((range (M + 1)) ×ˢ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s)).image f := λ q σ ↦ by
          simp only [đ, ġ] at σ; set k := q.factorization p; set r := q / p ^ k
          have φ : p ^ k ∣ q := Nat.ordProj_dvd q p; have B : p ^ k * r = q := ë φ
          have h9 : k < M + 1 := by have := Nat.lt_two_pow_self (n := k); have := Nat.pow_le_pow_left w.two_le k; have := Â (by omega) φ; omega
          have L : r.primeFactors ⊆ s := λ t W ↦ by
            rcases mem_insert.mp (σ.2 (Nat.primeFactors_mono (Ă φ) (by omega) W)) with rfl | hts
            · exfalso
              have O : t ^ (k + 1) ∣ q := by rw [pow_succ, ← B]; exact mul_dvd_mul_left _ (ϖ W)
              have := (w.pow_dvd_iff_le_factorization (by omega)).mp O; omega
            · exact hts
          exact mem_image.mpr ⟨(k, r), Ð ⟨mem_range.mpr h9, Ì ⟨Î ⟨div_pos (Â (by omega) φ) (pow_pos w.pos _), (À q _).trans σ.1.2⟩, L⟩⟩, B⟩
        have k1 : (2 : ℝ) ≤ p := by exact_mod_cast w.two_le
        have D : 0 < 1 - 1 / (p : ℝ) := by linarith [show (1 : ℝ) / p ≤ 1 / 2 by rw [ô (by linarith) (by norm_num)]; linarith]
        have E : ∑ k ∈ range (M + 1), ((1 : ℝ) / p) ^ k ≤ (1 - 1 / (p : ℝ))⁻¹ := by
          rw [geom_sum_eq (by linarith : (1 : ℝ) / p ≠ 1), div_eq_mul_inv, show ((1 : ℝ) / p) ^ (M + 1) - 1 = -(1 - ((1 : ℝ) / p) ^ (M + 1)) by ring, show (1 : ℝ) / p - 1 = -(1 - 1 / (p : ℝ)) by ring, inv_neg, neg_mul_neg]
          exact mul_le_of_le_one_left (inv_nonneg.mpr D.le) (by linarith [î (by positivity : (0 : ℝ) ≤ 1 / p) (M + 1)])
        have ε : ∑ x ∈ (range (M + 1)) ×ˢ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s), (1 : ℝ) / f x =
            (∑ k ∈ range (M + 1), ((1 : ℝ) / p) ^ k) * ∑ r ∈ (Icc 1 M).filter (λ r ↦ r.primeFactors ⊆ s), (1 : ℝ) / r := by
          rw [sum_product, ē]; exact á rfl λ k _ ↦ by rw [Ē]; exact á rfl λ r _ ↦ by dsimp only [f]; push_cast; rw [one_div_pow]; ring
        refine (Ú T λ _ _ _ ↦ by positivity).trans ((sum_image_le_of_nonneg λ _ _ ↦ by positivity).trans ?_)
        rw [ε, prod_insert hps]; exact é E (ih Z M) (å λ _ _ ↦ by positivity) (inv_nonneg.mpr D.le)
    have Q : (C.filter (λ m ↦ u m = n)).image (· / n) ⊆ (Icc 1 N).filter (λ q ↦ q.primeFactors ⊆ n.primeFactors) := λ q σ ↦ by
      obtain ⟨m, ν, rfl⟩ := mem_image.mp σ; obtain ⟨h7, A⟩ := Ë ν
      have h6 := Í (Ë h7).1; have χ : n ∣ m := A ▸ Nat.prod_primeFactors_dvd m
      refine Ì ⟨Î ⟨div_pos (Â (by omega) χ) (ϰ ψ), (À m n).trans h6.2⟩, λ p g ↦ ?_⟩
      have υ := Nat.primeFactors_mono (Ă χ) (by omega) g
      exact mem_primeFactors.mpr ⟨ϱ υ, A ▸ à _ υ, ψ⟩
    have ξ : ĉ (· / n) (C.filter (λ m ↦ u m = n) : Set ℕ) := λ V h5 U h4 ω ↦ by
      have H : n ∣ V := (Ë h5).2 ▸ (Nat.prod_primeFactors_dvd V : u V ∣ V)
      have h2 : n ∣ U := (Ë h4).2 ▸ (Nat.prod_primeFactors_dvd U : u U ∣ U)
      dsimp only at ω; rw [← ë H, ← ë h2, ω]
    have R : ∑ m ∈ C.filter (λ m ↦ u m = n), (1 : ℝ) / m = (1 / (n : ℝ)) * ∑ q ∈ (C.filter (λ m ↦ u m = n)).image (· / n), (1 : ℝ) / q := by
      rw [sum_image ξ, Ē]; refine á rfl λ m ν ↦ ?_
      have χ : n ∣ m := (Ë ν).2 ▸ (Nat.prod_primeFactors_dvd m : u m ∣ m)
      rw [show (m : ℝ) = (n : ℝ) * ((m / n : ℕ) : ℝ) by exact_mod_cast (ë χ).symm]; ring
    rw [R]
    refine (Ü ((Ú Q λ _ _ _ ↦ by positivity).trans (ι n.primeFactors (λ _ g ↦ ϱ g) N)) (by positivity)).trans_eq ?_
    rw [Ī, ← Ō n ψ]; field_simp [Nat.cast_ne_zero.mpr ψ]
  · rw [l, Ş]
    have G : S ⊆ C := λ n o ↦ Ì ⟨(Ë o).1, (Ë o).2.2⟩
    have τ : ∑ n ∈ S, (1 : ℝ) / n.totient = ∑ d ∈ S, (1 / ((d : ℝ) * d.totient)) * ∑ m ∈ S.filter (λ m ↦ d * m ∈ S), (1 : ℝ) / m := by
      have H : ∑ n ∈ S, (1 : ℝ) / n.totient = ∑ n ∈ S, ∑ d ∈ S, if d ∣ n then (1 : ℝ) / ((n : ℝ) * d.totient) else 0 := by
        refine á rfl λ n o ↦ ?_; rw [ś (Ë o).2.1, Ē, ← Ĕ]
        refine á ?_ λ _ _ ↦ by ring
        ext d; simp only [đ, mem_divisors]
        refine ⟨λ ⟨α, _⟩ ↦ ⟨?_, α⟩, λ ⟨_, α⟩ ↦ ⟨α, (Ë o).2.1.ne_zero⟩⟩
        simp only [S, đ, ġ] at o ⊢
        exact ⟨⟨Nat.pos_of_dvd_of_pos α (by omega), (Â (by omega) α).trans o.1.2⟩, o.2.1.squarefree_of_dvd α, o.2.2.coprime_dvd_left α⟩
      rw [H, Ĳ]; refine á rfl λ d α ↦ ?_; rw [← Ĕ, Ē]
      refine sum_nbij' (· / d) (d * ·) ?_ (λ m ν ↦ Ì ⟨(Ë ν).2, ą d m⟩)
        (λ n o ↦ ë (Ë o).2) (λ m _ ↦ Đ m (Í (Ë α).1).1) λ n o ↦ by
          rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) by exact_mod_cast (ë (Ë o).2).symm]; ring
      intro n o; obtain ⟨κ, F⟩ := Ë o
      have h3 : n / d ∈ S := by
        simp only [S, đ, ġ] at κ α ⊢; have y := Ă F
        exact ⟨⟨div_pos (Â (by omega) F) (by omega), (À n d).trans κ.1.2⟩, κ.2.1.squarefree_of_dvd y, κ.2.2.coprime_dvd_left y⟩
      exact Ì ⟨h3, (ë F).symm ▸ κ⟩
    have η : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * d.totient) ≤ 1 + 2 / (a : ℝ) := by
      set P := (ϑ N).filter (λ p ↦ a < p)
      have β : ∀ p ∈ P, p.Prime := λ p g ↦ (Õ (Ë g).1).2
      have δ : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * d.totient) ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [ĳ]
        have θ : S ⊆ P.powerset.image (λ s ↦ ∏ p ∈ s, p) := λ d α ↦ by
          simp only [S, đ, ġ] at α
          refine mem_image.mpr ⟨d.primeFactors, Ô λ p g ↦ ?_, ϵ α.2.1⟩
          have w := ϱ g; have z := ϖ g
          refine Ì ⟨Ö ⟨(Â (by omega) z).trans α.1.2, w⟩, by_contra λ h8 ↦
            w.not_dvd_one (α.2.2.gcd_eq_one ▸ ς z (b p w (not_lt.mp h8)))⟩
        have ξ : ĉ (λ s ↦ ∏ p ∈ s, p) (P.powerset : Set (Ξ ℕ)) := λ s₁ Y s₂ X ω ↦ by
          rw [← (ŉ λ p g ↦ β p (Ó Y g)).1, ← (ŉ λ p g ↦ β p (Ó X g)).1]; exact Ć Nat.primeFactors ω
        refine (Ú θ λ _ _ _ ↦ by positivity).trans ?_; rw [sum_image ξ]
        refine ç λ s Z ↦ le_of_eq ?_; have v := λ p g ↦ β p (Ó Z g)
        rw [(ŉ v).2.1, Ė, Ė, ← ī, Į, ← Ī]
        exact â rfl λ p g ↦ by rw [cast_sub (v p g).one_le, Ę, Į]
      have J : ∑ m ∈ Ioc a N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / (a : ℝ) := by
        have k0 : ∀ n, a ≤ n → ∑ m ∈ Ioc a n, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 / (a : ℝ) - 1 / (n : ℝ) := λ n o ↦ by
          induction n with
          | zero => omega
          | succ j ihj =>
            rcases eq_or_lt_of_le o with rfl | hlt; · simp
            rw [show Ioc a (j + 1) = insert (j + 1) (Ioc a j) by ext m; simp; omega, sum_insert (by simp), ihj (by omega)]
            have hj : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
            push_cast; field_simp [hj.ne', show (j : ℝ) + 1 ≠ 0 by linarith]; ring
        rcases le_or_gt N a with hND | hND
        · rw [show Ioc a N = ∅ by ext m; simp; omega, sum_empty]; positivity
        · rw [k0 N hND.le]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      have ρ : exp (1 / (a : ℝ)) ≤ 1 + 2 / (a : ℝ) := by
        have k3 : (2 : ℝ) ≤ a := by exact_mod_cast c
        have W : 1 / (a : ℝ) ≤ 1 / 2 := by rw [ô (by linarith) (by norm_num)]; linarith
        have H : 1 - 1 / (a : ℝ) ≤ (exp (1 / (a : ℝ)))⁻¹ := by have := ó (-(1 / (a : ℝ))); rw [exp_neg] at this; linarith
        refine ((le_inv_comm₀ (by linarith) (ā _)).mp H).trans ?_; rw [inv_le_iff_one_le_mul₀' (by linarith)]
        have : (0 : ℝ) < 1 / (a : ℝ) := by positivity
        have : 2 / (a : ℝ) = 2 * (1 / (a : ℝ)) := by ring
        nlinarith
      refine δ.trans ((è (λ p g ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (β p g).two_le
          linarith [ã þ (by nlinarith : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1))])
        λ p _ ↦ by linarith [ó (1 / ((p : ℝ) * ((p : ℝ) - 1)))]).trans ((exp_sum _ _).symm.trans_le ((ð
          ((Ú (λ p g ↦ mem_Ioc.mpr ⟨(Ë g).2, (Õ (Ë g).1).1⟩)
            λ m ν _ ↦ ã þ (by
              have : (2 : ℝ) ≤ m := by exact_mod_cast (by have := (mem_Ioc.mp ν).1; omega : 2 ≤ m)
              nlinarith)).trans J)).trans ρ)))
    rw [τ]
    exact (ç λ _ _ ↦ Ü (Ú ((filter_subset _ _).trans G) λ _ _ _ ↦ by positivity) (by positivity)).trans
      ((sum_mul _ _ _).symm.trans_le (Û η (å λ _ _ ↦ by positivity)))
lemma Ἐ {a b : ℝ} (d : 0 ≤ a) (c : a ≤ b) (k : ℕ) :
    (k : ℝ) / (k + 1 : ℝ) * (b ^ (k + 1) - a ^ (k + 1)) ≤ b * (b ^ k - a ^ k) := by
  rw [ĸ, ö (by positivity)]
  suffices h : (k + 1 : ℝ) * b * a ^ k ≤ b ^ (k + 1) + k * a ^ (k + 1) by nlinarith [pow_succ' b k]
  induction k with
  | zero => simp
  | succ m ih =>
    have j := ä (by linarith : 0 ≤ b - a) (sub_nonneg.mpr (ê d c (m + 1)))
    have g := Ü ih d
    have f : a * ((m + 1 : ℝ) * b * a ^ m) = (m + 1 : ℝ) * b * a ^ (m + 1) := by rw [pow_succ']; ring
    have e : a * (b ^ (m + 1) + m * a ^ (m + 1)) = a * b ^ (m + 1) + m * a ^ (m + 1 + 1) := by rw [pow_succ' a (m + 1)]; ring
    rw [pow_succ' b (m + 1), pow_succ' a (m + 1)]; push_cast; nlinarith
lemma ἔ {K c : ℕ} (e : 1 ≤ K) (d : 2 ≤ c)
    (b : ∀ p : ℕ, p.Prime → p ≤ c → p ∣ K) (N k : ℕ) :
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
    let cK := (K.totient : ℝ) / K
    ∑ n ∈ ŀ K N, (log (n : ℝ)) ^ k / n.totient ≤
      (1 + 2 * ((k + 1 : ℕ) : ℝ) / c) * cK * (log ((max N 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (log ((max N 1 : ℕ) : ℝ)) ^ k := by
  intro E₀ cK
  have o : ∀ p ∈ K.primeFactors, p.Prime := λ _ y ↦ ϱ y
  have g : ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) = cK := (Ō K (by omega)).symm
  have x : 1 ≤ E₀ := le_add_of_nonneg_right (å λ p y ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (o p y).two_le
    exact ã (ò (by linarith)) (by linarith))
  have s : ∀ m : ℕ, cK * log (m + 1 : ℝ) ≤ Ş K m := λ m ↦ (g ▸ (Ŵ K.primeFactors o m).1).trans (ŵ K c m e d b).1
  have h : ∀ m : ℕ, Ş K m ≤ (1 + 2 / (c : ℝ)) * cK * log ((max m 1 : ℕ) : ℝ) + 4 * E₀ := λ m ↦ by
    have ζ := (Ŵ K.primeFactors o m).2; rw [g] at ζ
    have ι : (2 : ℝ) ≤ c := by exact_mod_cast d
    have : 2 / (c : ℝ) ≤ 1 := by rw [ø (by linarith)]; linarith
    have ε : cK ≤ 1 := by dsimp only [cK]; rw [ø (by positivity)]; exact_mod_cast totient_le K
    have γ : ŏ K.primeFactors m ≤ cK * log ((max m 1 : ℕ) : ℝ) + 2 * E₀ := by dsimp only [E₀] at ζ ⊢; linarith
    have := (ŵ K c m e d b).2.trans (Ü γ (by positivity))
    nlinarith
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [į, pow_one, ę, Ġ, Ę, Ğ, div_one]; exact h N
  · rcases le_or_gt N 1 with hN1 | hN2
    · rw [sum_eq_zero λ n η ↦ by
        have := Í (Ë η).1
        have : n = 1 := by omega
        simp [this, zero_pow hk0]]
      have : 0 ≤ log ((max N 1 : ℕ) : ℝ) := ò (by exact_mod_cast le_max_right N 1); positivity
    · let a : ℕ → ℝ := λ m ↦ if Squarefree m ∧ m.Coprime K then (1 : ℝ) / m.totient else 0
      have l : ∀ m, Ş K m = ∑ j ∈ Icc 1 m, a j := λ m ↦ by dsimp only [Ş, a]; rw [Ĕ]
      have w : ∑ n ∈ ŀ K N, (log (n : ℝ)) ^ k / n.totient = ∑ m ∈ Icc 1 N, a m * (log (m : ℝ)) ^ k := by
        rw [Ĕ]; exact á rfl λ _ _ ↦ by dsimp only [a]; split_ifs <;> ring
      have q : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 M, a m * (log (m : ℝ)) ^ k =
          Ş K M * (log (M : ℝ)) ^ k - ∑ m ∈ Icc 1 (M - 1), Ş K m * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := λ M θ ↦ by
        induction M with
        | zero => omega
        | succ j ih =>
          rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [zero_pow hk0]
          rw [Ų, sum_insert (by simp), ih hj, Nat.add_sub_cancel, show Icc 1 j = insert j (Icc 1 (j - 1)) by ext m; simp; omega, sum_insert (by simp; omega)]
          have β : Ş K (j + 1) = Ş K j + a (j + 1) := by rw [l, l, Ų, sum_insert (by simp)]; ring
          rw [β]; push_cast; ring
      rw [w, q N (by omega), max_eq_left (by omega : 1 ≤ N)]
      have t : (k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1) ≤ ∑ m ∈ Icc 1 (N - 1), log (m + 1 : ℝ) * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := by
        have f : ∀ M : ℕ, 1 ≤ M → ∑ m ∈ Icc 1 (M - 1), ((log (m + 1 : ℝ)) ^ (k + 1) - (log (m : ℝ)) ^ (k + 1)) = (log (M : ℝ)) ^ (k + 1) := λ M θ ↦ by
          induction M with
          | zero => omega
          | succ j ih =>
            rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [zero_pow (Nat.succ_ne_zero k)]
            rw [Nat.add_sub_cancel, show Icc 1 j = insert j (Icc 1 (j - 1)) by ext m; simp; omega, sum_insert (by simp; omega), ih hj]; push_cast; ring
        rw [← f N (by omega), Ē]
        exact ç λ m z ↦ by
          have r : (1 : ℝ) ≤ m := by exact_mod_cast (Í z).1
          exact Ἐ (ò r) (ñ (by linarith) (by linarith)) k
      have u : cK * ((k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1)) ≤ ∑ m ∈ Icc 1 (N - 1), Ş K m * ((log (m + 1 : ℝ)) ^ k - (log (m : ℝ)) ^ k) := by
        refine (Ü t (by positivity)).trans ?_; rw [Ē]
        refine ç λ m z ↦ ?_; have r : (1 : ℝ) ≤ m := by exact_mod_cast (Í z).1
        rw [← Ĩ]; exact Û (s m) (sub_nonneg.mpr (ê (ò r) (ñ (by linarith) (by linarith)) k))
      have v := h N; rw [max_eq_left (by omega : 1 ≤ N)] at v
      have δ := Û v (î (ò (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))) k)
      have α : ((1 + 2 / (c : ℝ)) * cK * log (N : ℝ) + 4 * E₀) * (log (N : ℝ)) ^ k - cK * ((k : ℝ) / (k + 1 : ℝ) * (log (N : ℝ)) ^ (k + 1)) =
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / c) * cK * (log (N : ℝ)) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (log (N : ℝ)) ^ k := by
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        have : (c : ℝ) ≠ 0 := by positivity
        push_cast; rw [pow_succ]; field_simp; ring
      linarith
lemma ἒ (a : ℝ) (c : 0 ≤ a) (b : a ≤ 1) (v : ℝ) :
    ∫ l in ċ (0 : ℝ) 1, (if l < a then v else 0) = a * v := by
  rw [show (λ l : ℝ ↦ if l < a then v else 0) = (Set.Iio a).indicator (λ _ ↦ v) by ext l; simp [Set.indicator],
    integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, setIntegral_const, Ķ,
    show Set.Iio a ∩ ċ (0 : ℝ) 1 = ċ 0 a by ext l; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]; exact ⟨λ ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, λ ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le b⟩⟩,
    Measure.real, volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
def Ť (h : ℝ → ℝ) (M l : ℝ) : ℝ := sSup ({0} ∪ {u ∈ Ċ 0 M | l < h u})
lemma ἓ {h : ℝ → ℝ} {M : ℝ} (b : 0 < M) (a : Ĉ h (Č 0)) :
    (∀ l, 0 ≤ Ť h M l ∧ Ť h M l ≤ M) ∧ Antitone (Ť h M) ∧
    (∀ {l u}, 0 ≤ u → u < Ť h M l → l < h u) ∧ (∀ {l u}, u ∈ Ċ 0 M → l < h u → u ≤ Ť h M l) := by
  have c : ∀ l, BddAbove ({0} ∪ {u ∈ Ċ 0 M | l < h u}) := λ _ ↦ ⟨M, λ u d ↦ by rcases d with rfl | ⟨⟨_, h2⟩, _⟩; exact b.le; exact h2⟩
  have e : ∀ l, ({0} ∪ {u ∈ Ċ 0 M | l < h u}).Nonempty := λ _ ↦ ⟨0, Or.inl rfl⟩
  refine ⟨λ l ↦ ⟨le_csSup (c l) (Or.inl rfl), csSup_le (e l) λ u d ↦ by rcases d with rfl | ⟨⟨_, h2⟩, _⟩; exact b.le; exact h2⟩,
    λ j g m ↦ csSup_le_csSup (c j) (e g) λ u d ↦ by rcases d with rfl | ⟨h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, m.trans_lt h2⟩,
    λ {l u} d hlt ↦ by obtain ⟨v, k, f⟩ := (lt_csSup_iff (c l) (e l)).mp hlt; rcases k with rfl | ⟨⟨hv0, _⟩, hlv⟩; linarith; exact hlv.trans_le (a d hv0 f.le),
    λ {l u} d hlt ↦ le_csSup (c l) (Or.inr ⟨d, hlt⟩)⟩
lemma Ÿ {h : ℝ → ℝ} {M : ℝ} (f : 0 < M)
    (c : Measurable h) (e : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (d : Ĉ h (Č 0)) (b : ∀ u, u < 0 ∨ M ≤ u → h u = 0) (k : ℕ) :
    ∫ l in ċ (0 : ℝ) 1, (Ť h M l) ^ (k + 1) / (k + 1 : ℝ) = ∫ u : ℝ, u ^ k * h u := by
  obtain ⟨m, _, g, j⟩ := ἓ f d
  have t : ∫ u in Ċ (0 : ℝ) M, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) =
      ∫ l in ċ (0 : ℝ) 1, ∫ u in Ċ (0 : ℝ) M, (if l < h u then u ^ k else 0) := by
    have : IsFiniteMeasure (volume.restrict (Ċ (0 : ℝ) M)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (ċ (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    refine integral_integral_swap (č (Measurable.ite (measurableSet_lt measurable_snd (c.comp measurable_fst)) (measurable_fst.pow_const k) measurable_const).aestronglyMeasurable (M ^ k) ?_)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
    dsimp only [Function.uncurry]; rw [norm_eq_abs]; split_ifs
    · rw [ÿ (î hp.1.1 k)]; exact ê hp.1.1 hp.1.2 k
    · rw [abs_zero]; positivity
  have q : ∫ u in Ċ (0 : ℝ) M, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) = ∫ u : ℝ, u ^ k * h u := by
    simp_rw [show ∀ u, ∫ l in ċ (0 : ℝ) 1, (if l < h u then u ^ k else 0) = u ^ k * h u from λ u ↦ by rw [ἒ (h u) (e u).1 (e u).2, mul_comm]]
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall λ u ↦ ?_)
    by_cases hu : u ∈ Ċ 0 M; · simp [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]; simp only [Set.mem_Icc, not_and_or, not_le] at hu
      dsimp only; rw [b u (hu.imp id le_of_lt), ğ]
  have o : ∫ l in ċ (0 : ℝ) 1, ∫ u in Ċ (0 : ℝ) M, (if l < h u then u ^ k else 0) =
      ∫ l in ċ (0 : ℝ) 1, (Ť h M l) ^ (k + 1) / (k + 1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo λ l _ ↦ ?_
    have n := m l
    have r : (λ u : ℝ ↦ if l < h u then u ^ k else 0) =ᵐ[volume.restrict (Ċ 0 M)] (Set.Iio (Ť h M l)).indicator (λ u ↦ u ^ k) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.mpr (Real.volume_singleton (a := Ť h M l)))] with u hu hne
      by_cases hlt : u < Ť h M l
      · rw [ite_eq_left (g hu.1 hlt), Set.indicator_of_mem (show u ∈ Set.Iio (Ť h M l) from hlt)]
      · rw [ite_eq_right λ s ↦ hlt (lt_of_le_of_ne (j hu s) hne), Set.indicator_of_notMem (show u ∉ Set.Iio (Ť h M l) from hlt)]
    rw [integral_congr_ae r, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      show Set.Iio (Ť h M l) ∩ Ċ (0 : ℝ) M = Set.Ico 0 (Ť h M l) by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]; exact ⟨λ ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, λ ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans n.2⟩⟩,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le n.1, integral_pow]; simp
  rw [← o, ← t, q]
lemma ť {K o : ℕ} (r : 2 ≤ o) {a M : ℝ} (m : 0 < a) (q : 0 < M)
    (e : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    {h : ℝ → ℝ} (j : Measurable h) (d : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (b : Ĉ h (Č 0)) (g : ∀ u, u < 0 ∨ M ≤ u → h u = 0) :
    let U : Ξ ℕ := (Icc 1 ⌊exp (M * a)⌋₊).filter (λ n : ℕ ↦ Squarefree n ∧ n.Coprime K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1)
    ((K.totient : ℝ) / K) * a * (∫ u : ℝ, h u) - 2 ≤
      ∑ n ∈ U, h (log (n : ℝ) / a) / (n.totient : ℝ) ∧
    ∀ k : ℕ,
      ∑ n ∈ U, (log (n : ℝ) / a) ^ k * h (log (n : ℝ) / a) / (n.totient : ℝ) ≤
        (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * a * (∫ u : ℝ, u ^ k * h u) + 4 * M ^ k * E₀ := by
  intro U E₀
  have E : 1 ≤ E₀ := le_add_of_nonneg_right (å λ p F ↦ by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (ϱ F).two_le
    exact ã (ò (by linarith)) (by linarith))
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Nat.totient_zero, ę, div_zero, zero_mul, zero_sub]
    refine ⟨by linarith [sum_nonneg (s := U) λ n _ ↦ ã (d (log (n : ℝ) / a)).1 (Á n.totient)], λ k ↦ ?_⟩
    have φ : U ⊆ {1} := λ n x ↦ by simp only [U, đ, Nat.coprime_zero_right, mem_singleton] at x ⊢; exact x.2.2
    refine (Ú φ λ n x _ ↦ by
      rw [mem_singleton.mp x]; simp; exact ä (î le_rfl _) (d 0).1).trans ?_
    simp only [sum_singleton, Ę, log_one, zero_div, totient_one, div_one]
    rcases eq_or_ne k 0 with rfl | hk0; · simp; linarith [(d 0).2]
    · simp [zero_pow hk0]; positivity
  · set c := Ť h M
    obtain ⟨t, β, τ, υ⟩ := ἓ q b
    have : IsFiniteMeasure (volume.restrict (ċ (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have η : volume.real (ċ (0 : ℝ) 1) = 1 := by rw [Measure.real, volume_Ioo]; norm_num
    have z : ∀ f : ℕ → ℝ, IntegrableOn (λ l ↦ ∑ n ∈ U, if l < h (log (n : ℝ) / a) then f n else 0) (ċ 0 1) := λ f ↦
      MeasureTheory.integrable_finsetSum _ λ n _ ↦ č (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable |f n|
        (Filter.Eventually.of_forall λ _ ↦ by rw [norm_eq_abs]; split_ifs <;> simp)
    have y : ∀ k : ℕ, ∑ n ∈ U, (log (n : ℝ) / a) ^ k * h (log (n : ℝ) / a) / (n.totient : ℝ) =
        ∫ l in ċ (0 : ℝ) 1, ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (log (n : ℝ) / a) ^ k / (n.totient : ℝ) else 0 := λ k ↦ by
      rw [MeasureTheory.integral_finsetSum]
      · exact á rfl λ n _ ↦ by rw [ἒ (h (log (n : ℝ) / a)) (d _).1 (d _).2]; ring
      · exact λ n _ ↦ č (Measurable.ite measurableSet_Iio measurable_const measurable_const).aestronglyMeasurable
          |(log (n : ℝ) / a) ^ k / (n.totient : ℝ)| (Filter.Eventually.of_forall λ _ ↦ by rw [norm_eq_abs]; split_ifs <;> simp)
    have D : ∀ p ∈ K.primeFactors, p.Prime := λ _ F ↦ ϱ F
    have ν : ∏ p ∈ K.primeFactors, (1 - 1 / (p : ℝ)) = (K.totient : ℝ) / K := (Ō K (by omega)).symm
    have ε : ∀ n ∈ U, log (n : ℝ) / a ∈ Ċ 0 M := λ n x ↦ by
      have ⟨hn1, hnM⟩ := Í (Ë x).1
      exact ⟨ã (ò (by exact_mod_cast hn1)) m.le, by rw [ö m, log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (show (n : ℝ) ≤ ⌊exp (M * a)⌋₊ by exact_mod_cast hnM).trans (ď (exp_nonneg _))⟩
    constructor
    · have χ := y 0; simp only [į, ĝ, Į] at χ
      have C := Ÿ q j d b g 0; simp only [pow_one, į, ĝ, ę, Ġ, div_one] at C
      rw [show (∑ n ∈ U, h (log (n : ℝ) / a) / (n.totient : ℝ)) = ∫ l in ċ (0 : ℝ) 1, ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 by simpa [one_div] using χ]
      have κ : ∀ l ∈ ċ (0 : ℝ) 1, ((K.totient : ℝ) / K) * a * c l - 1 ≤ ∑ n ∈ U, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 := λ l _ ↦ by
        set γ : ℕ := ⌊exp (c l * a)⌋₊; set ζ := ŀ K γ
        have θ : ζ ⊆ U := λ n x ↦ by
          simp only [ζ, U, đ, ġ] at x ⊢
          exact ⟨⟨x.1.1, x.1.2.trans (Nat.floor_mono (ð (Û (t l).2 m.le)))⟩, x.2⟩
        have ρ : ∀ n ∈ ζ, ¬ l < h (log (n : ℝ) / a) → n = γ := λ n x A ↦ by
          have B := Í (Ë x).1
          have H : log (n : ℝ) / a ≤ c l := by rw [ö m, log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (show (n : ℝ) ≤ γ by exact_mod_cast B.2).trans (ď (exp_nonneg _))
          have J : c l ≤ log (n : ℝ) / a := by_contra λ G ↦ A (τ (ã (ò (by exact_mod_cast B.1)) m.le) (not_le.mp G))
          have L : (n : ℝ) = exp (c l * a) := by rw [← (div_eq_iff m.ne').mp (le_antisymm H J), exp_log (by exact_mod_cast (by omega : 0 < n))]
          exact (show ⌊exp (c l * a)⌋₊ = n by rw [← L, Nat.floor_natCast]).symm
        have N : Ş K γ - 1 ≤ ∑ n ∈ ζ, if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0 := by
          have ψ : Ş K γ - ∑ n ∈ ζ, (if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0) = ∑ n ∈ ζ.filter (λ n : ℕ ↦ ¬ l < h (log (n : ℝ) / a)), (n.totient : ℝ)⁻¹ := by
            change ∑ n ∈ ζ, (1 : ℝ) / n.totient - _ = _; rw [← ĕ, sum_filter (s := ζ)]
            exact á rfl λ _ _ ↦ by split_ifs <;> simp [one_div]
          have Q : ∑ n ∈ ζ.filter (λ n : ℕ ↦ ¬ l < h (log (n : ℝ) / a)), (n.totient : ℝ)⁻¹ ≤ 1 := by
            refine (Ú (λ n x ↦ mem_singleton.mpr (ρ n (Ë x).1 (Ë x).2)) λ _ _ _ ↦ by positivity).trans ?_
            simp only [sum_singleton]; rcases eq_or_ne γ 0 with χ | χ; · simp [χ]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast ă (ϰ χ))
          linarith
        have O : ((K.totient : ℝ) / K) * a * c l ≤ Ş K γ := by
          rw [show ((K.totient : ℝ) / K) * a * c l = ((K.totient : ℝ) / K) * (c l * a) by ring]
          exact (Ü (by rw [le_log_iff_exp_le (by positivity)]; exact (Nat.lt_floor_add_one _).le) (by positivity)).trans
            ((ν ▸ (Ŵ K.primeFactors D γ).1).trans (ŵ K o γ hK r e).1)
        linarith [Ú θ (f := λ n : ℕ ↦ if l < h (log (n : ℝ) / a) then (n.totient : ℝ)⁻¹ else 0) λ _ _ _ ↦ by split_ifs <;> positivity]
      have v : IntegrableOn (λ l ↦ ((K.totient : ℝ) / K) * a * c l) (ċ 0 1) :=
        (č β.measurable.aestronglyMeasurable M (Filter.Eventually.of_forall λ l ↦ by rw [norm_eq_abs, ÿ (t l).1]; exact (t l).2)).const_mul _
      have α := setIntegral_mono_on (v.sub (integrable_const 1)) (z λ n ↦ (n.totient : ℝ)⁻¹) measurableSet_Ioo κ
      dsimp only [Pi.sub_apply] at α
      rw [integral_sub v (integrable_const 1), integral_const_mul, C, setIntegral_const, Ķ, η] at α; linarith
    · intro k; rw [y k, ← Ÿ q j d b g k]
      have κ : ∀ l ∈ ċ (0 : ℝ) 1, (∑ n ∈ U, if l < h (log (n : ℝ) / a) then (log (n : ℝ) / a) ^ k / (n.totient : ℝ) else 0) ≤
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * a * ((c l) ^ (k + 1) / (k + 1 : ℝ)) + 4 * M ^ k * E₀ := λ l _ ↦ by
        set γ : ℕ := ⌊exp (c l * a)⌋₊; set ζ := ŀ K γ
        have ω : U.filter (λ n : ℕ ↦ l < h (log (n : ℝ) / a)) ⊆ ζ := λ n x ↦ by
          obtain ⟨ξ, P⟩ := Ë x; have ⟨hn1, _⟩ := Í (Ë ξ).1
          exact Ì ⟨Î ⟨hn1, le_floor <| by rw [← log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < n))]; exact (ö m).mp (υ (ε n ξ) P)⟩, (Ë ξ).2⟩
        rw [← Ĕ]
        have ι : ∑ n ∈ U.filter (λ n : ℕ ↦ l < h (log (n : ℝ) / a)), (log (n : ℝ) / a) ^ k / (n.totient : ℝ) ≤ (1 / a ^ k) * ∑ n ∈ ζ, (log (n : ℝ)) ^ k / (n.totient : ℝ) := by
          rw [Ē]
          exact (Ú ω λ n x _ ↦ ã (î (ã (ò (by exact_mod_cast (Í (Ë x).1).1)) m.le) k) (Á _)).trans_eq
            (á rfl λ _ _ ↦ by rw [div_pow]; ring)
        have δ : log ((max γ 1 : ℕ) : ℝ) ≤ c l * a := by
          rcases le_or_gt γ 1 with h1 | h2; · rw [max_eq_right h1, Ę, log_one]; exact ä (t l).1 m.le
          · rw [max_eq_left (by omega : 1 ≤ γ), log_le_iff_le_exp (by positivity)]; exact ď (exp_nonneg _)
        have w : 0 ≤ log ((max γ 1 : ℕ) : ℝ) := ò (by exact_mod_cast le_max_right γ 1)
        have σ : ∑ n ∈ ζ, (log (n : ℝ)) ^ k / (n.totient : ℝ) ≤
            (1 + 2 * ((k + 1 : ℕ) : ℝ) / o) * ((K.totient : ℝ) / K) * (c l * a) ^ (k + 1) / (k + 1 : ℝ) + 4 * E₀ * (M * a) ^ k :=
          (ἔ hK r e γ k).trans (add_le_add
            (Ý (Ü (ê w δ (k + 1)) (by positivity)) (by positivity))
            (Ü (ê w (δ.trans (Û (t l).2 m.le)) k) (by positivity)))
        refine ι.trans ((Ü σ (by positivity)).trans_eq ?_)
        rw [mul_pow, mul_pow, pow_succ a k]; field_simp [m.ne']
      have v : IntegrableOn (λ l ↦ (c l) ^ (k + 1) / (k + 1 : ℝ)) (ċ 0 1) :=
        č ((β.measurable.pow_const (k + 1)).div_const _).aestronglyMeasurable (M ^ (k + 1) / (k + 1 : ℝ))
          (Filter.Eventually.of_forall λ l ↦ by rw [norm_eq_abs, ÿ (ã (î (t l).1 _) (by positivity))]; exact Ý (ê (t l).1 (t l).2 _) (by positivity))
      have α := setIntegral_mono_on (z λ n ↦ (log (n : ℝ) / a) ^ k / (n.totient : ℝ)) ((v.const_mul _).add (integrable_const _)) measurableSet_Ioo κ
      dsimp only [Pi.add_apply] at α
      rwa [integral_add (v.const_mul _) (integrable_const _), integral_const_mul, setIntegral_const, Ķ, η, ĝ] at α
lemma Ľ {ι : Type*} (s : Ξ ι) (d : ι → ℕ) (b : ∀ i ∈ s, 1 ≤ d i) :
    Squarefree (∏ i ∈ s, d i) ↔
      (∀ i ∈ s, Squarefree (d i)) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (d i) (d j)) := by
  induction s using È with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, ĺ, ih λ i g ↦ b i (Ø g), coprime_prod_right_iff]
    constructor
    · rintro ⟨h, m, l, c⟩
      refine ⟨λ i g ↦ by rcases mem_insert.mp g with rfl | hit; exact m; exact l i hit, λ i g j k f ↦ ?_⟩
      rcases mem_insert.mp g with rfl | hit <;> rcases mem_insert.mp k with rfl | hjt
      · exact (f rfl).elim
      · exact h j hjt
      · exact (h i hit).symm
      · exact c i hit j hjt f
    · rintro ⟨n, c⟩
      exact ⟨λ j k ↦ c a (Ù _ _) j (Ø k) (λ e ↦ ha (e ▸ k)),
        n a (Ù _ _), λ i g ↦ n i (Ø g),
        λ i g j k f ↦ c i (Ø g) j (Ø k) f⟩
lemma ń {ι M : Type*} [CommMonoid M] (f : ℕ → M) (g : f 1 = 1)
    (e : ∀ a b, Coprime a b → f (a * b) = f a * f b)
    (s : Ξ ι) (d : ι → ℕ) (c : Squarefree (∏ i ∈ s, d i)) :
    f (∏ i ∈ s, d i) = ∏ i ∈ s, f (d i) := by
  induction s using È with
  | empty => simp [g]
  | @insert a t ha ih =>
    rw [prod_insert ha] at c ⊢
    obtain ⟨j, _, h⟩ := ϕ c
    rw [e _ _ j, prod_insert ha, ih h]
abbrev ἁ {ι : Type*} [Fintype ι] {d : ι → ℕ} (hsq : Squarefree (∏ i, d i)) :=
  ń Nat.totient totient_one (λ _ _ ↦ totient_mul) univ d hsq
lemma ň {s : Ξ ℕ} (a : ∀ p ∈ s, p.Prime) : (∏ p ∈ s, p).primeFactors = s := by
  induction s using È with
  | empty => simp
  | @insert p t hp ih =>
    have b := a p (Ù _ _); have d : ∀ q ∈ t, q.Prime := λ q c ↦ a q (Ø c)
    rw [prod_insert hp, Nat.primeFactors_mul b.ne_zero (prod_pos λ q c ↦ (d q c).pos).ne', b.primeFactors, ih d, insert_eq]
lemma ņ {n : ℕ} (a : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (λ s ↦ ∏ p ∈ s, p) := by
  ext d; rw [mem_divisors, mem_image]
  exact ⟨λ ⟨hd, hn0⟩ ↦ ⟨d.primeFactors, Ô (Nat.primeFactors_mono hd hn0), ϵ (a.squarefree_of_dvd hd)⟩,
    λ ⟨s, hs, h⟩ ↦ ⟨h ▸ (ϵ a) ▸ ú _ _ id (Ó hs), a.ne_zero⟩⟩
lemma Ŋ {P : Ξ ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ĉ (λ s : Ξ ℕ ↦ ∏ p ∈ s, p) (P.powerset : Set (Ξ ℕ)) := λ s₁ hs₁ s₂ hs₂ heq ↦ by
  rw [← ň λ p hp ↦ hP p (Ó hs₁ hp), ← ň λ p hp ↦ hP p (Ó hs₂ hp)]
  exact Ć Nat.primeFactors heq
def ľ (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 2)
lemma Ἄ {a b : ℕ} (c : Coprime a b) : ľ (a * b) = ľ a * ľ b := by
  by_cases ha : a = 0; · subst ha; rw [(Nat.coprime_zero_left b).mp c]; simp [ľ]
  by_cases hb : b = 0; · subst hb; rw [(Nat.coprime_zero_right a).mp c]; simp [ľ]
  dsimp only [ľ]; rw [Nat.primeFactors_mul ha hb]
  exact prod_union (disjoint_left.mpr λ p d e ↦ (ϱ d).not_dvd_one
    (c.gcd_eq_one ▸ ς (ϖ d) (ϖ e)))
lemma ἂ {n : ℕ} (h2 : ¬ 2 ∣ n) : 0 < ľ n :=
  prod_pos λ p hp ↦ by
    have hne2 : p ≠ 2 := λ h ↦ h2 (h ▸ ϖ hp)
    have := (ϱ hp).two_le; omega
lemma Ń {n : ℕ} (a : Squarefree n) : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← ϵ a]
  rw [ń Nat.totient totient_one (λ _ _ ↦ totient_mul) _ _ (by rwa [ϵ a])]
  exact â rfl λ p b ↦ totient_prime (ϱ b)
lemma ἆ {n : ℕ} (a : Squarefree n) (b : ¬ 2 ∣ n) :
    ∑ u ∈ n.divisors, (ľ u : ℝ) = (n.totient : ℝ) := by
  have d : ∀ p ∈ n.primeFactors, p.Prime := λ p c ↦ ϱ c
  rw [ņ a, sum_image (Ŋ d)]
  rw [á rfl λ s f ↦ show (ľ (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 2) by
    have e := λ p c ↦ d p (Ó f c)
    dsimp only [ľ]; rw [ň e, cast_prod]
    exact â rfl λ p c ↦ by
      have g : p ≠ 2 := λ h ↦ b (h ▸ ϖ (Ó f c))
      have := (e p c).two_le; rw [cast_sub (by omega)]; norm_num,
    ← ĳ, Ń a, Ė]
  exact â rfl λ p c ↦ by rw [cast_sub (d p c).one_le, Ę]; ring
lemma Ŭ {n : ℕ} (a : Squarefree n) (b : ¬ 2 ∣ n) :
    (1 : ℝ) / ľ n = (1 / (n.totient : ℝ)) * ∑ d ∈ n.divisors, (1 : ℝ) / ľ d := by
  have f : ∀ p ∈ n.primeFactors, p.Prime := λ p c ↦ ϱ c
  have e : ∀ p ∈ n.primeFactors, 3 ≤ p := λ p c ↦ by
    have m : p ≠ 2 := λ h ↦ b (h ▸ ϖ c)
    have := (f p c).two_le; omega
  have o : (n.totient : ℝ) / ľ n = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) := by
    rw [Ń a, ľ, Ė, Ė, ← Ĭ]
    refine â rfl λ p c ↦ ?_
    have q : (3 : ℝ) ≤ p := by exact_mod_cast e p c
    rw [cast_sub (by have := e p c; omega), cast_sub (by have := e p c; omega)]
    push_cast; field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
  have j : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) - 2)) = ∑ d ∈ n.divisors, (1 : ℝ) / ľ d := by
    rw [ĳ, ņ a, sum_image (Ŋ f)]
    refine á rfl λ s k ↦ ?_
    dsimp only [ľ]; rw [ň λ p c ↦ f p (Ó k c), Ė, Į, ← Ī]
    exact â rfl λ p c ↦ by have := e p (Ó k c); rw [cast_sub (by omega), Į]; norm_num
  have g : (n.totient : ℝ) ≠ 0 := by exact_mod_cast (ă (ϰ a.ne_zero)).ne'
  have l : (ľ n : ℝ) ≠ 0 := by exact_mod_cast (ἂ b).ne'
  rw [← j, ← o]; field_simp
lemma Ő (a R c : ℕ) (b : c + 2 ≤ a) :
    ∑ p ∈ (ϑ R).filter (λ p ↦ a < p), (1 : ℝ) / ((p : ℝ) - c) ^ 2 ≤ 1 / ((a : ℝ) - c - 1) := by
  have f : (ϑ R).filter (λ p ↦ a < p) ⊆ Ioc a R := λ p g ↦ by
    simp only [đ, Ģ, mem_Ioc] at g ⊢; exact ⟨g.2, g.1.1⟩
  have e : ∀ n, a ≤ n → ∑ m ∈ Ioc a n, (1 : ℝ) / (((m : ℝ) - c) * ((m : ℝ) - c - 1)) = 1 / ((a : ℝ) - c) - 1 / ((n : ℝ) - c) := λ n h ↦ by
    induction n with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp
      · rw [show Ioc a (j + 1) = insert (j + 1) (Ioc a j) by ext m; simp; omega, sum_insert (by simp), ih (by omega)]
        have l : (c : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : c + 2 ≤ j)
        push_cast; rw [show (j : ℝ) + 1 - c - 1 = (j : ℝ) - c by ring]
        field_simp [show (j : ℝ) - c ≠ 0 by linarith, show (j : ℝ) + 1 - c ≠ 0 by linarith]; ring
  have d : ∑ m ∈ Ioc a R, (1 : ℝ) / ((m : ℝ) - c) ^ 2 ≤ ∑ m ∈ Ioc a R, 1 / (((m : ℝ) - c) * ((m : ℝ) - c - 1)) :=
    ç λ m k ↦ by
      have : (c : ℝ) + 3 ≤ m := by have := (mem_Ioc.mp k).1; exact_mod_cast (by omega : c + 3 ≤ m)
      rw [sq]; exact Þ þ (by nlinarith) (by nlinarith)
  refine (Ú f λ _ _ _ ↦ by positivity).trans (d.trans ?_)
  have q : (c : ℝ) + 2 ≤ a := by exact_mod_cast b
  rcases le_or_gt R a with hRD | hRD
  · rw [show Ioc a R = ∅ by ext m; simp; omega, sum_empty]; exact ã þ (by linarith)
  · rw [e R hRD.le]; have o : (c : ℝ) + 2 ≤ R := by exact_mod_cast (by omega : c + 2 ≤ R)
    linarith [Þ þ (by linarith : (0 : ℝ) < (a : ℝ) - c - 1) (by linarith : (a : ℝ) - c - 1 ≤ (a : ℝ) - c),
      ã þ (by linarith : (0 : ℝ) ≤ (R : ℝ) - c)]
lemma Ŧ {K e R c : ℕ} (l : c + 2 ≤ e)
    (d : ∀ p : ℕ, p.Prime → p ≤ e → p ∣ K)
    (g : ℕ → ℝ) (k : g 1 = 1) (j : ∀ a b, Coprime a b → g (a * b) = g a * g b)
    (h : ∀ p : ℕ, p.Prime → e < p → (p : ℝ) - c ≤ g p) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (g n) ^ 2 ≤ exp (1 / ((e : ℝ) - c - 1)) := by
  set P := (ϑ R).filter (λ p ↦ e < p)
  have m : ∀ p ∈ P, p.Prime := λ p o ↦ (Õ (Ë o).1).2
  have v : ŀ K R ⊆ P.powerset.image (λ s ↦ ∏ p ∈ s, p) := λ n ε ↦ by
    obtain ⟨γ, r, z⟩ := Ë ε
    refine mem_image.mpr ⟨n.primeFactors, Ô λ p o ↦ ?_, ϵ r⟩
    have t := ϱ o; have x := ϖ o
    have β : e < p := by by_contra hle; exact t.not_dvd_one (z.gcd_eq_one ▸ ς x (d p t (not_lt.mp hle)))
    exact Ì ⟨Ö ⟨(Â (Í γ).1 x).trans (Í γ).2, t⟩, β⟩
  refine (Ú v λ _ _ _ ↦ by positivity).trans ?_
  rw [sum_image (Ŋ m)]
  refine (ç λ s w ↦ ?_).trans ((prod_one_add (f := λ p : ℕ ↦ (1 : ℝ) / ((p : ℝ) - c) ^ 2) P).symm.trans_le ((è (λ _ _ ↦ by positivity)
    λ p _ ↦ by linarith [ó (1 / ((p : ℝ) - c) ^ 2)]).trans ((exp_sum _ _).symm.trans_le (ð (Ő e R c l)))))
  have r : Squarefree (∏ p ∈ s, p) := (Ľ s id λ p o ↦ (m p (Ó w o)).one_le).mpr
    ⟨λ p o ↦ (m p (Ó w o)).squarefree, λ p o q δ α ↦ (coprime_primes (m p (Ó w o)) (m q (Ó w δ))).mpr α⟩
  rw [show ∏ p ∈ s, p = ∏ p ∈ s, id p from rfl, ń g k j s id r, ← ĭ, Į, ← Ī]
  refine è (λ _ _ ↦ by positivity) λ p o ↦ ?_
  have u := Ë (Ó w o)
  have y : (0 : ℝ) < (p : ℝ) - c := by have := u.2; exact_mod_cast (by omega : 0 < (p : ℤ) - c)
  rw [← Į]; exact Þ þ (sq_pos_of_pos y) (ê y.le (h p (Õ u.1).2 u.2) 2)
lemma ŧ {K d R : ℕ} (f : 4 ≤ d) (e : ∀ p : ℕ, p.Prime → p ≤ d → p ∣ K) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (n.totient : ℝ) ^ 2 ≤ exp (2 / (d : ℝ)) := by
  have k := Ŧ (R := R) (c := 1) (by omega) e (λ n ↦ (n.totient : ℝ)) (by simp)
    (λ a b h ↦ by rw [totient_mul h, ė]) (λ p g _ ↦ by rw [totient_prime g, cast_sub g.one_le, Ę])
  have j : (4 : ℝ) ≤ d := by exact_mod_cast f
  exact k.trans (ð (by push_cast; rw [ô (by linarith) (by linarith)]; linarith))
lemma ş {K d R : ℕ} (f : 6 ≤ d) (e : ∀ p : ℕ, p.Prime → p ≤ d → p ∣ K) :
    ∑ n ∈ ŀ K R, (1 : ℝ) / (ľ n : ℝ) ^ 2 ≤ exp (4 / (d : ℝ)) := by
  have k := Ŧ (R := R) (c := 2) (by omega) e (λ n ↦ (ľ n : ℝ)) (by simp [ľ])
    (λ a b h ↦ by rw [Ἄ h, ė]) (λ p g _ ↦ by dsimp only [ľ]; rw [g.primeFactors, prod_singleton, cast_sub (by omega)])
  have j : (6 : ℝ) ≤ d := by exact_mod_cast f
  exact k.trans (ð (by push_cast; rw [ô (by linarith) (by linarith)]; linarith))
lemma ź {ι : Type*} (s : Ξ ι) (a : ι → ℝ) (b : ∀ i ∈ s, 0 ≤ a i) (c : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using È with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have := b i (Ù _ _); have := c i (Ù _ _)
    have := ih (λ j d ↦ b j (Ø d)) (λ j d ↦ c j (Ø d))
    have := å λ j d ↦ b j (Ø d)
    nlinarith
lemma š {n K b : ℕ} (e : 4 ≤ b)
    (a : ∀ p : ℕ, p.Prime → p ≤ b → p ∣ K) (c : Squarefree n) (d : n.Coprime K) :
    1 - 2 / (b : ℝ) ≤ (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 ∧ (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 ≤ 1 := by
  have j : ∀ p ∈ n.primeFactors, p.Prime := λ p g ↦ ϱ g
  have f : ∀ p ∈ n.primeFactors, b < p := λ p g ↦ by
    by_contra hle; exact (j p g).not_dvd_one (d.gcd_eq_one ▸ ς (ϖ g) (a p (j p g) (not_lt.mp hle)))
  have h : (ľ n : ℝ) * n / (n.totient : ℝ) ^ 2 = ∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have l : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by conv_lhs => rw [← ϵ c]; rw [Ė]
    rw [Ń c, l]; dsimp only [ľ]
    rw [Ė, Ė, ← ī, ← ĭ, ← Ĭ]
    refine â rfl λ p g ↦ ?_
    have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
    rw [cast_sub (by have := f p g; omega), cast_sub (by have := f p g; omega)]
    push_cast; field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [h]; constructor
  · have s := ź n.primeFactors (λ p ↦ 1 / ((p : ℝ) - 1) ^ 2) (λ _ _ ↦ by positivity) λ p g ↦ by
      have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
      rw [ø (by nlinarith)]; nlinarith
    have k : n.primeFactors ⊆ (ϑ n).filter (λ p ↦ b < p) := λ p g ↦
      Ì ⟨Ö ⟨Â (ϰ c.ne_zero) (ϖ g), j p g⟩, f p g⟩
    have m := (Ú k λ _ _ _ ↦ by positivity).trans (Ő b n 1 (by omega))
    have q : (4 : ℝ) ≤ b := by exact_mod_cast e
    have r : 1 / ((b : ℝ) - 1 - 1) ≤ 2 / (b : ℝ) := by rw [ô (by linarith) (by linarith)]; linarith
    linarith
  · exact prod_le_one₀ (λ p g ↦ by
      have o : (4 : ℝ) ≤ p := by have := f p g; exact_mod_cast (by omega : 4 ≤ p)
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [ø (by nlinarith)]; nlinarith
      linarith) λ p _ ↦ by linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 by positivity]
lemma Œ (n : ℕ) :
    ∑ d ∈ n.divisors, (Θ d : ℝ) = if n = 1 then 1 else 0 := by
  have c : (∑ d ∈ n.divisors, Θ d : ℤ) = if n = 1 then 1 else 0 := by
    have a := Ć (λ f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at a
  have b := Ć ((↑) : ℤ → ℝ) c; push_cast at b; split_ifs at b ⊢ <;> simpa using b
lemma Ņ {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : exp t - 1 ≤ 2 * t := by
  have c := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by linarith : 0 ≤ 1 - t) a (by ring)
  simp only [Ķ, ğ, Ğ, Ġ, exp_zero] at c
  have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
  nlinarith
lemma Ň {α β : Type*} [ć β] (I : Ξ α) (S : α → Ξ β)
    (F : β → ℝ) (a : ∀ x, 0 ≤ F x) : ∑ x ∈ I.biUnion S, F x ≤ ∑ p ∈ I, ∑ x ∈ S p, F x := by
  induction I using È with
  | empty => simp
  | @insert p t hp ih =>
    rw [biUnion_insert, sum_insert hp]
    have := sum_union_inter (s₁ := S p) (s₂ := t.biUnion S) (f := F)
    linarith [sum_nonneg (s := S p ∩ t.biUnion S) λ x _ ↦ a x]
lemma ἃ {α : Type*} [ć α] (U : Ξ α)
    (w Y : α → ℝ) (d : ∀ a ∈ U, 0 ≤ w a) (m : ℕ) (b : ℝ)
    (e : 0 < ∑ a ∈ U, w a) (c : (m : ℝ) * ((∑ a ∈ U, w a * Y a) / ∑ a ∈ U, w a) < b) :
    let S := ∑ a ∈ U, w a
    let μ := (∑ a ∈ U, w a * Y a) / S
    let σ2 := (∑ a ∈ U, w a * (Y a) ^ 2) / S
    ∑ u ∈ (Æ (λ _ : Ψ m ↦ U)).filter (λ u ↦ b < ∑ i, Y (u i)), ∏ i, w (u i) ≤
      (m : ℝ) * σ2 / (b - m * μ) ^ 2 * S ^ m := by
  intro S μ σ2
  set Ω := Æ (λ _ : Ψ m ↦ U)
  have n : 0 < b - m * μ := sub_pos.mpr c
  have q : ∑ a ∈ U, w a * Y a = μ * S := (div_eq_iff e.ne').mp rfl
  have β : ∑ u ∈ Ω, (∏ i, w (u i)) * (∑ i, (Y (u i) - μ)) ^ 2 = (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
    have l : ∑ a ∈ U, w a * (Y a - μ) = 0 := by simp_rw [mul_sub, ĕ, ← ē]; rw [q]; change μ * S - S * μ = 0; ring
    rw [á rfl λ u _ ↦ by rw [sq, sum_mul_sum, mul_sum], Ĳ]
    have o : ∀ i : Ψ m, ∑ u ∈ Ω, (∏ k, w (u k)) * ∑ j, (Y (u i) - μ) * (Y (u j) - μ) =
        (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := λ i ↦ by
      simp_rw [Ē]; rw [Ĳ]
      have z : ∀ j : Ψ m, ∑ u ∈ Ω, (∏ k, w (u k)) * ((Y (u i) - μ) * (Y (u j) - μ)) =
          if j = i then (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) else 0 := λ j ↦ by
        let g : Ψ m → α → ℝ := λ k a ↦ if k = i ∧ k = j then w a * (Y a - μ) ^ 2 else if k = i ∨ k = j then w a * (Y a - μ) else w a
        have v : ∀ u : Ψ m → α, (∏ k, w (u k)) * ((Y (u i) - μ) * (Y (u j) - μ)) = ∏ k, g k (u k) := λ u ↦ by
          by_cases hji : j = i
          · subst hji; rw [← mul_prod_erase univ _ (ß j), ← mul_prod_erase univ (λ k ↦ g k (u k)) (ß j),
              â rfl λ k p ↦ show g k (u k) = w (u k) by simp [g, (Ñ p).1]]
            simp only [g, and_self, ↓reduceIte]; ring
          · rw [← mul_prod_erase univ _ (ß i), ← mul_prod_erase (univ.erase i) _ (Ò ⟨hji, ß j⟩),
              ← mul_prod_erase univ (λ k ↦ g k (u k)) (ß i), ← mul_prod_erase (univ.erase i) _ (Ò ⟨hji, ß j⟩),
              â rfl λ k p ↦ show g k (u k) = w (u k) by simp [g, (Ñ p).1, (Ñ (Ñ p).2).1]]
            simp only [g, hji, Ne.symm hji, and_false, false_and, true_or, or_true, ↓reduceIte]; ring
        rw [á rfl λ u _ ↦ v u]; dsimp only [Ω]; rw [← prod_univ_sum (t := λ _ : Ψ m ↦ U) (f := g)]
        split_ifs with hji
        · subst hji; rw [← mul_prod_erase univ _ (ß j)]; congr 1
          · exact á rfl λ a _ ↦ by simp [g]
          · rw [â rfl λ k p ↦ show ∑ a ∈ U, g k a = S from á rfl λ a _ ↦ by simp [g, (Ñ p).1],
              ģ, card_erase_of_mem (ß j), Ě, Ç]
        · exact prod_eq_zero (ß i) (by convert l using 1; exact á rfl λ a _ ↦ by simp [g, Ne.symm hji])
      rw [á rfl λ j _ ↦ z j, sum_ite_eq' univ i, ite_eq_left (ß i)]
    rw [á rfl λ i _ ↦ o i, ĥ, Ě, Ç, Ĝ]; ring
  have h : ∑ a ∈ U, w a * (Y a - μ) ^ 2 ≤ S * σ2 := by
    have x : ∑ a ∈ U, w a * (Y a - μ) ^ 2 = (∑ a ∈ U, w a * (Y a) ^ 2) - S * μ ^ 2 := by
      simp_rw [show ∀ a, w a * (Y a - μ) ^ 2 = w a * (Y a) ^ 2 - 2 * μ * (w a * Y a) + μ ^ 2 * w a from λ a ↦ by ring]
      rw [sum_add_distrib, ĕ, ← Ē, ← Ē, q]; change _ - 2 * μ * (μ * S) + μ ^ 2 * S = _; ring
    rw [x, mul_div_cancel₀ _ e.ne']; nlinarith [í μ]
  have r : (b - m * μ) ^ 2 * ∑ u ∈ Ω.filter (λ u ↦ b < ∑ i, Y (u i)), ∏ i, w (u i) ≤
      ∑ u ∈ Ω, (∏ i, w (u i)) * (∑ i, (Y (u i) - μ)) ^ 2 := by
    rw [Ē]
    refine (ç λ u y ↦ ?_).trans (Ú (filter_subset _ _) λ u y _ ↦
      ä (æ λ i _ ↦ d _ ((É y) i)) (í _))
    have γ := (Ë y).2
    rw [show ∑ i : Ψ m, (Y (u i) - μ) = (∑ i, Y (u i)) - m * μ by rw [sum_sub_distrib, ĥ, Ě, Ç, nsmul_eq_mul], ĩ]
    exact Ü (ê n.le (by linarith) 2) (æ λ i _ ↦ d _ ((É (Ë y).1) i))
  have s : (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) ≤ (m : ℝ) * σ2 * S ^ m := by
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    refine (Û (Ü h (Á m)) (by positivity)).trans_eq ?_
    rw [show (m : ℝ) * (S * σ2) * S ^ (m - 1) = (m : ℝ) * σ2 * (S * S ^ (m - 1)) by ring, ← pow_succ', Nat.sub_add_cancel (ϰ hm0)]
  rw [ĸ, õ (sq_pos_of_pos n), ĩ]; linarith
lemma ř {K l N : ℕ} (o : 4 ≤ l)
    (e : ∀ p : ℕ, p.Prime → p ≤ l → p ∣ K)
    (k j : ℕ → ℝ) (d : ∀ n, 0 ≤ k n) (c : ∀ n, 0 ≤ j n)
    (h : ∀ a b, 1 ≤ a → a ≤ b → k b ≤ k a) (g : ∀ a b, 1 ≤ a → a ≤ b → j b ≤ j a) :
    let U := ŀ K N
    ∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      (2 / (l : ℝ)) * (∑ a ∈ U, k a / a.totient) * (∑ b ∈ U, j b / b.totient) := by
  intro U
  set P := (ϑ N).filter (λ p ↦ l < p)
  have ι : (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2) ⊆
      P.biUnion (λ p ↦ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b))) := λ ab τ ↦ by
    obtain ⟨κ, ξ⟩ := Ë τ; obtain ⟨z, B⟩ := Ï κ
    obtain ⟨p, q, β⟩ := Nat.exists_prime_and_dvd ξ
    have r := β.trans (Ä _ _); have ν := β.trans (Å _ _)
    have ⟨u, _, t⟩ := Ë z
    have ρ : l < p := by by_contra hle; exact q.not_dvd_one (t.gcd_eq_one ▸ ς r (e p q (not_lt.mp hle)))
    exact mem_biUnion.mpr ⟨p, Ì ⟨Ö ⟨(Â (Í u).1 r).trans (Í u).2, q⟩, ρ⟩,
      Ð ⟨Ì ⟨z, r⟩, Ì ⟨B, ν⟩⟩⟩
  have s : ∀ p ∈ P, ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n) → (∀ a b, 1 ≤ a → a ≤ b → f b ≤ f a) →
      ∑ a ∈ U.filter (λ a ↦ p ∣ a), f a / a.totient ≤ (1 / ((p : ℝ) - 1)) * ∑ a ∈ U, f a / a.totient := λ p δ f η σ ↦ by
    have q := (Õ (Ë δ).1).2
    have ε : (U.filter (λ a ↦ p ∣ a)).image (· / p) ⊆ U := λ m A ↦ by
      obtain ⟨a, z, rfl⟩ := mem_image.mp A; obtain ⟨y, r⟩ := Ë z
      obtain ⟨u, w, t⟩ := Ë y; have φ := Ă r
      exact Ì ⟨Î ⟨div_pos (Â (Í u).1 r) q.pos, (À a p).trans (Í u).2⟩,
        w.squarefree_of_dvd φ, t.coprime_dvd_left φ⟩
    have ζ : ĉ (· / p) (U.filter (λ a ↦ p ∣ a) : Set ℕ) := λ F ω E ψ θ ↦ by
      dsimp only at θ; rw [← ë (Ë ω).2, ← ë (Ë ψ).2, θ]
    trans ∑ a ∈ U.filter (λ a ↦ p ∣ a), (1 / ((p : ℝ) - 1)) * (f (a / p) / (a / p).totient)
    · refine ç λ a z ↦ ?_
      obtain ⟨y, r⟩ := Ë z; obtain ⟨u, w, _⟩ := Ë y
      have x : p * (a / p) = a := ë r
      have α : (a.totient : ℝ) = ((p : ℝ) - 1) * (a / p).totient := by
        have υ : a.totient = (p - 1) * (a / p).totient := by conv_lhs => rw [← x]; rw [totient_mul (ϕ (x.symm ▸ w)).1, totient_prime q]
        rw [υ, ė, cast_sub q.one_le, Ę]
      rw [α, one_div_mul_eq_div, div_div, mul_comm ((a / p).totient : ℝ)]
      have γ : (2 : ℝ) ≤ p := by exact_mod_cast q.two_le
      exact Ý (σ _ _ (div_pos (Â (Í u).1 r) q.pos) (À a p))
        (ä (by linarith) (Á _))
    · rw [← Ē, ← sum_image (f := λ m : ℕ ↦ f m / m.totient) ζ]
      have γ : (2 : ℝ) ≤ p := by exact_mod_cast q.two_le
      exact Ü (Ú ε λ _ _ _ ↦ ã (η _) (Á _)) (ã þ (by linarith))
  have υ : ∑ ab ∈ (U ×ˢ U).filter (λ ab ↦ ¬ Coprime ab.1 ab.2), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      ∑ p ∈ P, ∑ ab ∈ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b)), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) :=
    (Ú ι λ _ _ _ ↦ ä (ã (d _) (Á _)) (ã (c _) (Á _))).trans
      (Ň P _ _ λ _ ↦ ä (ã (d _) (Á _)) (ã (c _) (Á _)))
  have D : ∑ p ∈ P, ∑ ab ∈ (U.filter (λ a ↦ p ∣ a)) ×ˢ (U.filter (λ b ↦ p ∣ b)), (k ab.1 / ab.1.totient) * (j ab.2 / ab.2.totient) ≤
      (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) * (∑ a ∈ U, k a / a.totient) * (∑ b ∈ U, j b / b.totient) := by
    rw [ē, ē]; refine ç λ p δ ↦ ?_
    rw [sum_product]; dsimp only; rw [← sum_mul_sum]
    have γ : (2 : ℝ) ≤ p := by exact_mod_cast (Õ (Ë δ).1).2.two_le
    refine (é (s p δ k d h) (s p δ j c g)
      (å λ _ _ ↦ ã (c _) (Á _))
      (ä (ã þ (by linarith)) (å λ _ _ ↦ ã (d _) (Á _)))).trans_eq ?_
    rw [mul_mul_mul_comm, ← sq, one_div_pow]; ring
  have v : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 / (l : ℝ) := by
    have χ := Ő l N 1 (by omega); simp only [Ę] at χ
    have C : (4 : ℝ) ≤ l := by exact_mod_cast o
    exact χ.trans (by rw [ô (by linarith) (by linarith)]; linarith)
  exact υ.trans (D.trans (Û (Û v
    (å λ _ _ ↦ ã (d _) (Á _))) (å λ _ _ ↦ ã (c _) (Á _))))
lemma Ἅ {K o N m : ℕ} (q : 4 ≤ o)
    (l : ∀ p : ℕ, p.Prime → p ≤ o → p ∣ K)
    (c : ℕ → ℝ) (d : ∀ n, 0 ≤ c n) (e : ∀ a b, 1 ≤ a → a ≤ b → c b ≤ c a) :
    let U := ŀ K N
    let Ω := Æ (λ _ : Ψ m ↦ U)
    ∑ u ∈ Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)), ∏ i, (c (u i) / (u i).totient) ≤
      (2 * (m : ℝ) ^ 2 / (o : ℝ)) * (∑ n ∈ U, c n / n.totient) ^ m := by
  intro U Ω
  set S := ∑ n ∈ U, c n / n.totient
  have ι : 0 ≤ S := å λ _ _ ↦ ã (d _) (Á _)
  set r := (univ : Ξ (Ψ m × Ψ m)).filter (λ s ↦ s.1 ≠ s.2)
  have ν : Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)) ⊆
      r.biUnion (λ s ↦ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2))) := λ u τ ↦ by
    obtain ⟨γ, z⟩ := Ë τ; have w := É γ
    rw [Ľ univ u (λ i _ ↦ (Í (Ë (w i)).1).1)] at z; push Not at z
    obtain ⟨i, _, j, _, θ, β⟩ := z (λ i _ ↦ (Ë (w i)).2.1)
    exact mem_biUnion.mpr ⟨(i, j), Ì ⟨ß _, θ⟩, Ì ⟨γ, β⟩⟩
  have y : ∀ s ∈ r, ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) ≤ (2 / (o : ℝ)) * S ^ m := λ s θ ↦ by
    have α : s.1 ≠ s.2 := (Ë θ).2
    let η := {k : Ψ m // k ≠ s.1 ∧ k ≠ s.2}; let σ := Æ (λ _ : η ↦ U)
    have ζ : Fintype.card η = m - 2 := by
      have : Fintype.card η = ((univ.erase s.1).erase s.2).card := by
        rw [← card_coe]; exact Fintype.card_congr
          ⟨λ x ↦ ⟨x.1, Ò ⟨x.2.2, Ò ⟨x.2.1, ß _⟩⟩⟩,
           λ x ↦ ⟨x.1, (Ñ (Ñ x.2).2).1, (Ñ x.2).1⟩, λ _ ↦ rfl, λ _ ↦ rfl⟩
      rw [this, card_erase_of_mem (Ò ⟨α.symm, ß _⟩), card_erase_of_mem (ß _), Ě, Ç]; omega
    have ω : 2 ≤ m := by
      simpa using Fintype.card_le_of_injective (λ b : Bool ↦ if b then s.1 else s.2) (λ a b ξ ↦ by cases a <;> cases b <;> simp_all [α.symm])
    have δ : ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) =
        (∑ κ ∈ (U ×ˢ U).filter (λ κ ↦ ¬ Coprime κ.1 κ.2), (c κ.1 / κ.1.totient) * (c κ.2 / κ.2.totient)) *
        ∑ v ∈ σ, ∏ k : η, (c (v k) / (v k).totient) := by
      rw [ē]; simp_rw [Ē, ← sum_product']
      refine sum_nbij' (λ u ↦ ((u s.1, u s.2), λ k : η ↦ u k.1))
        (λ x k ↦ if ρ : k = s.1 then x.1.1 else if h2 : k = s.2 then x.1.2 else x.2 ⟨k, ρ, h2⟩) ?_ ?_ ?_ ?_ ?_
      · intro u τ; obtain ⟨γ, β⟩ := Ë τ; have w := É γ
        exact Ð ⟨Ì ⟨Ð ⟨w _, w _⟩, β⟩, Ê λ k ↦ w k.1⟩
      · intro x χ; obtain ⟨ξ, ψ⟩ := Ï χ; obtain ⟨υ, β⟩ := Ë ξ; obtain ⟨B, A⟩ := Ï υ
        refine Ì ⟨Ê λ k ↦ ?_, by simp [α.symm, β]⟩
        split_ifs <;> [exact B; exact A; exact É ψ _]
      · intro u _; funext k; dsimp only; split_ifs with ρ h2; rw [ρ]; rw [h2]; rfl
      · intro x _; exact Prod.ext (Prod.ext (by simp) (by simp [α.symm])) (funext λ k ↦ by dsimp only; simp [k.2.1, k.2.2])
      · intro u _
        rw [← mul_prod_erase univ _ (ß s.1), ← mul_prod_erase (univ.erase s.1) _ (Ò ⟨α.symm, ß s.2⟩), ← Ĩ]
        congr 1; exact prod_bij (λ k φ ↦ (⟨k, (Ñ (Ñ φ).2).1, (Ñ φ).1⟩ : η))
          (λ _ _ ↦ ß _) (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ k _ ↦ ⟨k.1, Ò ⟨k.2.2, Ò ⟨k.2.1, ß _⟩⟩, rfl⟩) (λ _ _ ↦ rfl)
    rw [δ, show ∑ v ∈ σ, ∏ k : η, (c (v k) / (v k).totient) = S ^ (m - 2) by
      dsimp only [σ]; rw [← prod_univ_sum (t := λ _ : η ↦ U) (f := λ _ n ↦ c n / (n.totient : ℝ)), ģ, Ě, ζ]]
    refine (Û (ř (N := N) q l c c d d e e) (î ι _)).trans_eq ?_
    rw [show (2 / (o : ℝ)) * S * S * S ^ (m - 2) = (2 / (o : ℝ)) * (S ^ 2 * S ^ (m - 2)) by ring, ← pow_add, show 2 + (m - 2) = m by omega]
  have ρ : ∑ u ∈ Ω.filter (λ u ↦ ¬ Squarefree (∏ i, u i)), ∏ k, (c (u k) / (u k).totient) ≤
      ∑ s ∈ r, ∑ u ∈ Ω.filter (λ u ↦ ¬ Coprime (u s.1) (u s.2)), ∏ k, (c (u k) / (u k).totient) :=
    (Ú ν λ _ _ _ ↦ æ λ _ _ ↦ ã (d _) (Á _)).trans
      (Ň r _ _ λ _ ↦ æ λ _ _ ↦ ã (d _) (Á _))
  have ε : (r.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : r.card ≤ (univ : Ξ (Ψ m × Ψ m)).card := card_filter_le _ _
    simp only [Ě, card_prod, Ç] at this
    exact_mod_cast (by simpa [sq] using this : r.card ≤ m ^ 2)
  exact (ρ.trans ((ç y).trans_eq (by rw [ĥ, Ĝ]))).trans
    ((Û ε (by positivity)).trans_eq (by ring))
structure Ŏ (K : ℕ) where
  f : ℕ → ℝ
  g : ℕ → ℝ
  f1 : f 1 = 1
  g1 : g 1 = 1
  fpos : ∀ n, Squarefree n → n.Coprime K → 0 < f n
  gpos : ∀ n, Squarefree n → n.Coprime K → 0 < g n
  fmul : ∀ a b, Squarefree (a * b) → (a * b).Coprime K → f (a * b) = f a * f b
  gmul : ∀ a b, Squarefree (a * b) → (a * b).Coprime K → g (a * b) = g a * g b
  fg : ∀ n, Squarefree n → n.Coprime K → f n = ∑ u ∈ n.divisors, g u
lemma Ŏ.ἣ {ι : Type*} {K : ℕ} (M : Ŏ K) (s : Ξ ι) (d : ι → ℕ)
    (c : Squarefree (∏ i ∈ s, d i)) (b : (∏ i ∈ s, d i).Coprime K) : M.f (∏ i ∈ s, d i) = ∏ i ∈ s, M.f (d i) := by
  induction s using È with
  | empty => simp [M.f1]
  | @insert a t ha ih => rw [prod_insert ha] at c b ⊢; rw [M.fmul _ _ c b, prod_insert ha, ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
lemma Ŏ.Ἕ {ι : Type*} {K : ℕ} (M : Ŏ K) (s : Ξ ι) (d : ι → ℕ)
    (c : Squarefree (∏ i ∈ s, d i)) (b : (∏ i ∈ s, d i).Coprime K) : M.g (∏ i ∈ s, d i) = ∏ i ∈ s, M.g (d i) := by
  induction s using È with
  | empty => simp [M.g1]
  | @insert a t ha ih => rw [prod_insert ha] at c b ⊢; rw [M.gmul _ _ c b, prod_insert ha, ih (ϕ c).2.2 (Nat.coprime_mul_iff_left.mp b).2]
def Ŀ (ι : Type*) [Fintype ι] (K R : ℕ) : Ξ (ι → ℕ) :=
  (Æ (λ _ : ι ↦ Icc 1 R)).filter (λ d ↦ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
lemma ļ {ι : Type*} [Fintype ι] {K R : ℕ} {d : ι → ℕ} (a : d ∈ Ŀ ι K R) :
    (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R := by
  obtain ⟨e, c, b, f⟩ := Ë a
  exact ⟨λ i ↦ (Í (É e i)).1, c, b, f⟩
lemma Ŕ {ι : Type*} [Fintype ι] {K R : ℕ} {v d : ι → ℕ}
    (b : v ∈ Ŀ ι K R) (a : ∀ i, 1 ≤ d i ∧ d i ∣ v i) : d ∈ Ŀ ι K R := by
  obtain ⟨k, g, f, h⟩ := ļ b
  have c : (∏ i, d i) ∣ (∏ i, v i) := ù _ _ λ i _ ↦ (a i).2
  have e : ∏ i, d i ≤ R := (Â (prod_pos λ i _ ↦ k i) c).trans h
  exact Ì ⟨Ê λ i ↦ Î ⟨(a i).1,
    (Â (prod_pos λ j _ ↦ (a j).1) (à d (ß i))).trans e⟩,
    g.squarefree_of_dvd c, f.coprime_dvd_left c, e⟩
def Ļ {r : ℕ} (i₀ : Ψ r) (d : {i : Ψ r // i ≠ i₀} → ℕ) (w0 : ℕ) : Ψ r → ℕ :=
  λ i ↦ if h : i = i₀ then w0 else d ⟨i, h⟩
lemma Ł {r : ℕ} (a : Ψ r) (d : {i : Ψ r // i ≠ a} → ℕ) (b : ℕ) :
    ∏ i : Ψ r, Ļ a d b i = b * ∏ i : {i : Ψ r // i ≠ a}, d i := by
  rw [← mul_prod_erase univ _ (ß a)]; congr 1
  · simp [Ļ]
  · exact prod_bij (λ i c ↦ (⟨i, (Ñ c).1⟩ : {i : Ψ r // i ≠ a})) (λ _ _ ↦ ß _)
      (λ _ _ _ _ h ↦ Ć Subtype.val h) (λ i _ ↦ ⟨i.1, Ò ⟨i.2, ß _⟩, rfl⟩)
      (λ i c ↦ by simp [Ļ, (Ñ c).1])
lemma ŋ {r : ℕ} (a : Ψ r) : Fintype.card {i : Ψ r // i ≠ a} = r - 1 := by
  simp [Fintype.card_subtype_compl]
lemma œ {ι : Type*} (s : Ξ ι) (f : ι → ℕ) (m : ℕ)
    (c : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Coprime (f i) (f j)) (b : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  induction s using È with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha]
    exact (ü λ j d ↦ c a (Ù _ _) j (Ø d) (λ e ↦ ha (e ▸ d))).mul_dvd_of_dvd_of_dvd
      (b a (Ù _ _)) (ih (λ i h j d g ↦ c i (Ø h) j (Ø d) g) λ i h ↦ b i (Ø h))
lemma Ŝ {n : ℕ} (a : Squarefree n) : (Θ n : ℝ) ^ 2 = 1 := by
  rw [Γ a]; push_cast; simp [← pow_mul]
lemma ū {ι α : Type*} [Fintype ι] [ć ι] [CommMonoid α] (F : ι × ι → α) :
    ∏ p : ι × ι, F p = (∏ i, F (i, i)) * ∏ p ∈ univ.filter (λ p : ι × ι ↦ p.1 ≠ p.2), F p := by
  rw [← prod_filter_mul_prod_filter_not univ (λ p : ι × ι ↦ p.1 = p.2) F]; congr 1
  symm; exact prod_nbij (λ i ↦ (i, i)) (λ _ _ ↦ by simp) (λ _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (λ p a ↦ by simp only [mem_coe, đ, ß, ĵ] at a; exact ⟨p.1, mem_coe.mpr (ß _), Prod.ext rfl a⟩)
    (λ _ _ ↦ rfl)
lemma ŕ {ι : Type*} [Fintype ι] [ć ι] {K R : ℕ}
    {v u : ι → ℕ} (f : v ∈ Ŀ ι K R) (c : u ∈ Ŀ ι K R) (b : ∀ i, v i ∣ u i) (F : ℕ → ℝ) :
    ∑ d ∈ (Ŀ ι K R).filter (λ d ↦ (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)), F (∏ i, d i / v i) =
      ∑ k ∈ (∏ i, u i / v i).divisors, F k := by
  obtain ⟨m, _, _, _⟩ := ļ f; obtain ⟨z, y, _, _⟩ := ļ c
  let q : ι → ℕ := λ i ↦ u i / v i
  have g : ∀ i, v i * q i = u i := λ i ↦ ë (b i)
  have r : (∏ i, v i) * (∏ i, q i) = ∏ i, u i := by rw [← ī]; exact â rfl λ i _ ↦ g i
  have l := (ϕ (r.symm ▸ y)).2.2
  have h := (Ľ univ q λ i _ ↦ div_pos (Â (z i) (b i)) (m i)).mp l
  refine sum_nbij (λ d ↦ ∏ i, d i / v i) ?_ ?_ ?_ (λ _ _ ↦ rfl)
  · intro d τ; obtain ⟨_, n, o⟩ := Ë τ
    exact mem_divisors.mpr ⟨ù _ _ λ i _ ↦ div_dvd_div (n i) (o i), l.ne_zero⟩
  · intro ν ρ κ ξ β; dsimp only at β
    obtain ⟨_, x, δ⟩ := Ë ρ; obtain ⟨_, w, γ⟩ := Ë ξ
    funext i
    have p : ∀ d : ι → ℕ, (∀ j, v j ∣ d j) → (∀ j, d j ∣ u j) → d i / v i = Nat.gcd (∏ j, d j / v j) (q i) := λ d n o ↦ by
      rw [← mul_prod_erase univ (λ j ↦ d j / v j) (ß i), ĩ,
        (û λ j ζ ↦ (h.2 j (ß _) i (ß _) (Ñ ζ).1).coprime_dvd_left (div_dvd_div (n j) (o j))).gcd_mul_left_cancel,
        Nat.gcd_eq_left (div_dvd_div (n i) (o i))]
    have η : ν i / v i = κ i / v i := by rw [p ν x δ, p κ w γ, β]
    rw [← ë (x i), ← ë (w i), η]
  · intro k σ; obtain ⟨ε, _⟩ := mem_divisors.mp σ
    let d : ι → ℕ := λ i ↦ v i * Nat.gcd k (q i)
    have θ : d ∈ Ŀ ι K R := Ŕ c λ i ↦ ⟨Nat.mul_pos (m i) (Nat.gcd_pos_of_pos_right _ (div_pos (Â (z i) (b i)) (m i))),
      g i ▸ mul_dvd_mul_left (v i) (Å _ _)⟩
    refine ⟨d, mem_coe.mpr (Ì ⟨θ, λ i ↦ ą _ _, λ i ↦ g i ▸ mul_dvd_mul_left _ (Å _ _)⟩), ?_⟩
    dsimp only; rw [â rfl λ i _ ↦ Đ _ (m i)]
    have α : ∀ s : Ξ ι, ∏ i ∈ s, Nat.gcd k (q i) = Nat.gcd k (∏ i ∈ s, q i) := λ s ↦ by
      induction s using È with
      | empty => simp
      | @insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, (ü λ j ζ ↦ h.2 a (ß _) j (ß _) (λ e ↦ ha (e ▸ ζ))).gcd_mul]
    exact (α univ).trans (Nat.gcd_eq_left ε)
end OMA_FGKMT_H4
end
end FgkmtInput1214
