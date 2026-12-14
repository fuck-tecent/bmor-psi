import Mathlib
import Conjectures.Goldbach.Anon06Mobius.Transfer

/- Use prime denominators larger than the square root of the frequency range.
A nonzero frequency then contributes to at most one of the aliases. -/


noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace DeltaShift

def phase (r : ℕ) (v : ℤ) : ℂ :=
  Complex.exp (((v:ℂ) / (r:ℂ)) * (2 * Real.pi * I))

lemma phase_zero (r : ℕ) : phase r 0 = 1 := by simp [phase]

lemma phase_norm (r : ℕ) (v : ℤ) : ‖phase r v‖ = 1 := by
  rw [phase, Complex.norm_exp]
  have h : ((v:ℂ) / r) = (((v:ℝ) / r : ℝ):ℂ) := by push_cast; rfl
  rw [h]
  simp [Complex.mul_re, Complex.mul_im]

lemma phase_add (r : ℕ) (v w : ℤ) : phase r (v+w) = phase r v * phase r w := by
  rw [phase, phase, phase, Int.cast_add, add_div, add_mul, Complex.exp_add]

lemma phase_neg (r : ℕ) (v : ℤ) : phase r (-v) = conj (phase r v) := by
  have h := Complex.mul_conj (phase r v)
  rw [Complex.normSq_eq_norm_sq, phase_norm, one_pow, Complex.ofReal_one] at h
  apply mul_left_cancel₀ (show phase r v ≠ 0 from Complex.exp_ne_zero _)
  rw [h, ← phase_add, add_neg_cancel, phase_zero]

lemma phase_iff {r : ℕ} (hr : 0 < r) (v : ℤ) : phase r v = 1 ↔ (r:ℤ) ∣ v := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi : (2 * (Real.pi:ℂ) * I) ≠ 0 := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    have he := (div_eq_iff hr0).mp (mul_right_cancel₀ hi hn)
    rw [mul_comm] at he
    exact ⟨n,by exact_mod_cast he⟩
  · rintro ⟨n,rfl⟩
    refine ⟨n,?_⟩
    push_cast
    rw [mul_div_cancel_left₀ _ hr0]

lemma orthogonality {r : ℕ} (hr : 0 < r) (v : ℤ) :
    ∑ m ∈ range r, phase r (v*m) = if (r:ℤ) ∣ v then (r:ℂ) else 0 := by
  have hpow (m : ℕ) : phase r (v*m) = phase r v ^ m := by
    rw [phase, phase, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp_rw [hpow]
  by_cases h : (r:ℤ) ∣ v
  · rw [ite_eq_left h, (phase_iff hr v).mpr h]
    simp
  · rw [ite_eq_right h, geom_sum_eq (mt (phase_iff hr v).mp h), ← hpow,
      (phase_iff hr _).mpr (dvd_mul_left _ _), sub_self, zero_div]

def spectrum (D : ℕ) := Icc (-(D:ℤ)) (D:ℤ)

def evaluate (D : ℕ) (c : ℤ → ℂ) (r m : ℕ) : ℂ :=
  ∑ j ∈ spectrum D, c j * phase r (j*m)

def average (r : ℕ) (f : ℕ → ℂ) : ℂ := (∑ m ∈ range r, f m) / (r:ℂ)

lemma quadrature (D : ℕ) (c : ℤ → ℂ) {r : ℕ} (hr : 0 < r) :
    average r (evaluate D c r) = ∑ j ∈ (spectrum D).filter (fun j => (r:ℤ) ∣ j), c j := by
  simp only [average, evaluate, sum_filter]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, orthogonality hr]
  split
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne')
  · simp

lemma energy_identity (D : ℕ) (c : ℤ → ℂ) {r : ℕ} (hr : 2*D < r) :
    ∑ m ∈ range r, ‖evaluate D c r m‖^2 = (r:ℝ) * ∑ j ∈ spectrum D, ‖c j‖^2 := by
  have hr0 : 0 < r := by omega
  have hd (i j : ℤ) (hi : i ∈ spectrum D) (hj : j ∈ spectrum D) :
      (r:ℤ) ∣ i-j ↔ i = j := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    obtain ⟨h3,h4⟩ := mem_Icc.mp hj
    refine ⟨fun h => ?_,fun e => by rw [e,sub_self]; exact dvd_zero _⟩
    by_contra hne
    have hdv := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
    have hu := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hdv
    omega
  apply Complex.ofReal_injective
  have he (z : ℂ) : ((‖z‖^2 : ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, mul_sum]
  simp only [he, evaluate, map_sum, map_mul, ← phase_neg, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sum_eq_single_of_mem i hi]
  · simp_rw [show ∀ m : ℕ, c i * phase r (i*m) * (conj (c i) * phase r (-(i*m))) =
        c i * conj (c i) from fun m => by
      rw [mul_mul_mul_comm, ← phase_add, add_neg_cancel, phase_zero, mul_one]]
    rw [sum_const, card_range, nsmul_eq_mul]
  · intro j hj hne
    have hv (m : ℕ) : c i * phase r (i*m) * (conj (c j) * phase r (-(j*m))) =
        c i * conj (c j) * phase r ((i-j)*m) := by
      rw [mul_mul_mul_comm, ← phase_add, sub_mul, sub_eq_add_neg]
    simp_rw [hv]
    rw [← mul_sum, orthogonality hr0, ite_eq_right (mt (hd i j hi hj).mp (Ne.symm hne)), mul_zero]

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

lemma coeff_energy {D : ℕ} {c : ℤ → ℂ} {A : ℝ} (_ha : 0 ≤ A)
    (h : ∀ r m : ℕ, 0 < r → ‖evaluate D c r m‖ ≤ A) :
    ∑ j ∈ spectrum D, ‖c j‖^2 ≤ A^2 := by
  let r := 2*D+1
  have hr : 2*D < r := Nat.lt_succ_self _
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [← mul_le_mul_iff_right₀ hr', ← energy_identity D c hr]
  refine (sum_le_card_nsmul (range r) (fun m => ‖evaluate D c r m‖^2) (A^2)
    (fun m _ => pow_le_pow_left₀ (norm_nonneg _) (h r m (by omega)) 2)).trans_eq ?_
  rw [card_range, nsmul_eq_mul]

lemma coeff_norm {D : ℕ} {c : ℤ → ℂ} {A S : ℝ} (ha : 0 ≤ A)
    (h : ∀ r m : ℕ, 0 < r → ‖evaluate D c r m‖ ≤ A)
    (hs : 0 ≤ S) (hD : 2 * (D:ℝ) + 1 ≤ S^2) :
    ∑ j ∈ spectrum D, ‖c j‖ ≤ S * A := by
  have hc : (spectrum D).card = 2*D+1 := by
    rw [spectrum, Int.card_Icc]
    omega
  apply le_of_sq_le_sq _ (mul_nonneg hs ha)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [mul_pow, hc]
  push_cast
  exact mul_le_mul hD (coeff_energy ha h) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

def aliases (D r : ℕ) := ((spectrum D).filter (fun j => (r:ℤ) ∣ j)).erase 0

lemma alias_mem {D r : ℕ} {j : ℤ} (hj : j ∈ aliases D r) :
    j ≠ 0 ∧ j ∈ spectrum D ∧ (r:ℤ) ∣ j := by
  simpa only [aliases, mem_erase, mem_filter] using hj

lemma rare {r s L D : ℕ} (hd : D ≤ L^2) (hr : r.Prime) (hs : s.Prime)
    (hrl : L < r) (hsl : L < s) (hne : r ≠ s) {j : ℤ} (hj : j ≠ 0)
    (hb : j.natAbs ≤ D) (hrj : (r:ℤ) ∣ j) (hsj : (s:ℤ) ∣ j) : False := by
  have h1 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hrj)
  have h2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hsj)
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hj)
    (((Nat.coprime_primes hr hs).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2)
  have hmul : L^2 < r*s := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt hrl hsl
  omega

lemma alias_total {D L : ℕ} (hD : D ≤ L^2) {P : Finset ℕ}
    (hp : ∀ r ∈ P, Nat.Prime r ∧ L < r) (c : ℤ → ℂ) :
    ∑ r ∈ P, ∑ j ∈ aliases D r, ‖c j‖ ≤ ∑ j ∈ spectrum D, ‖c j‖ := by
  have hd : (P : Set ℕ).PairwiseDisjoint (aliases D) := by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨hn,hm,hdiv⟩ := alias_mem hj
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hm
    exact rare hD (hp r hr).1 (hp s hs).1 (hp r hr).2 (hp s hs).2 hne hn (by omega)
      hdiv (alias_mem hj').2.2
  rw [← sum_biUnion hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro j hj
  obtain ⟨r,_,hh⟩ := mem_biUnion.mp hj
  exact (alias_mem hh).2.1

lemma zero_mode {D L : ℕ} (hD : D ≤ L^2) {P : Finset ℕ}
    (hp : ∀ r ∈ P, Nat.Prime r ∧ L < r) {c : ℤ → ℂ} {B : ℝ}
    (hb : ∀ r ∈ P, ‖average r (evaluate D c r)‖ ≤ B) :
    (P.card:ℝ) * ‖c 0‖ ≤ (P.card:ℝ) * B + ∑ j ∈ spectrum D, ‖c j‖ := by
  have hs (r : ℕ) (hr : r ∈ P) :
      ‖c 0‖ ≤ B + ∑ j ∈ aliases D r, ‖c j‖ := by
    have hz : (0:ℤ) ∈ (spectrum D).filter (fun j => (r:ℤ) ∣ j) :=
      mem_filter.mpr ⟨mem_Icc.mpr (by omega), dvd_zero _⟩
    have he : c 0 = average r (evaluate D c r) - ∑ j ∈ aliases D r, c j := by
      rw [quadrature D c (hp r hr).1.pos, ← add_sum_erase _ c hz, aliases, add_sub_cancel_right]
    calc
      ‖c 0‖ = _ := congrArg norm he
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hb r hr) (norm_sum_le _ _))
  have hu := sum_le_sum hs
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at hu
  exact hu.trans (add_le_add le_rfl (alias_total hD hp c))

theorem quadrature_bound {D L : ℕ} (hD : D ≤ L^2) {P : Finset ℕ}
    (hp : ∀ r ∈ P, Nat.Prime r ∧ L < r) (hpos : 0 < P.card)
    {c : ℤ → ℂ} {A B S E : ℝ} (ha : 0 ≤ A)
    (h : ∀ r m : ℕ, 0 < r → ‖evaluate D c r m‖ ≤ A)
    (hb : ∀ r ∈ P, ‖average r (evaluate D c r)‖ ≤ B)
    (hs : 0 ≤ S) (hS : 2 * (D:ℝ) + 1 ≤ S^2)
    (he : S * A ≤ P.card * E) : ‖c 0‖ ≤ B + E := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hpos)).mp
  rw [mul_add]
  exact (zero_mode hD hp hb).trans (add_le_add le_rfl ((coeff_norm ha h hs hS).trans he))

end DeltaShift
end

noncomputable section
open Finset
namespace DeltaShift

def denominators (T : ℕ) (H : ℤ) : Finset ℕ :=
  (range (T^257+1)).filter (fun r => r.Prime ∧ T^254 < r ∧ ¬ (r:ℤ) ∣ H)

lemma denom_mem {T r : ℕ} {H : ℤ} (hr : r ∈ denominators T H) :
    r.Prime ∧ T^254 < r ∧ r ≤ T^257 ∧ ¬ (r:ℤ) ∣ H := by
  obtain ⟨h1,h2,h3,h4⟩ := mem_filter.mp hr
  exact ⟨h2,h3,Nat.le_of_lt_succ (mem_range.mp h1),h4⟩

lemma num_primes {T : ℕ} (ht : 4000 ≤ T) : 4*T^255 ≤ (T^257).primeCounting := by
  have hT : (4000:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : 0 < (T:ℝ) := by linarith
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have ha : 4 ≤ T^257 := by
    have hb : 4 ≤ T^1 := by rw [pow_one]; omega
    exact hb.trans (Nat.pow_le_pow_right (n := T) (i := 1) (j := 257) (by omega) (by decide))
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Chebyshev.pi_ge_of_four_le ha)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [le_div_iff₀ (by positivity)]
  have htlog : (4:ℝ) * (257 * Real.log T) ≤ (T:ℝ)^2 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos ht0
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (T:ℝ)),
      mul_le_mul_of_nonneg_right hT ht0.le]
  have h3 := mul_le_mul_of_nonneg_left htlog (by positivity : (0:ℝ) ≤ T^255)
  convert h3 using 1 <;> ring

lemma freq_le {T : ℕ} (ht : 4000 ≤ T) : 4*T^502 ≤ (T^254)^2 := by
  have ht0 : 0 < T := by omega
  rw [← pow_mul, show 254*2 = 6 + 502 by decide, pow_add]
  exact Nat.mul_le_mul_right _ ((by omega : 4 ≤ T).trans (Nat.le_self_pow (by decide) T))

lemma many_denominators {T : ℕ} {H : ℤ} (ht : 4000 ≤ T) (hn : H ≠ 0)
    (hb : H.natAbs ≤ 4*T^502) : T^255 ≤ (denominators T H).card := by
  let P := (range (T^257+1)).filter Nat.Prime
  let B := P.filter (fun r => T^254 < r ∧ (r:ℤ) ∣ H)
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hrP,hrl,hrd⟩ := mem_filter.mp hr
    obtain ⟨hsP,hsl,hsd⟩ := mem_filter.mp hs
    by_contra hne
    exact rare (freq_le ht) (mem_filter.mp hrP).2 (mem_filter.mp hsP).2 hrl hsl hne hn hb hrd hsd
  have hP : 4*T^255 ≤ P.card := by
    simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, P]
      using num_primes ht
  have hs : P ⊆ denominators T H ∪ B ∪ range (T^254+1) := by
    intro r hr
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    by_cases he : T^254 < r
    · refine mem_union_left _ ?_
      by_cases hd : (r:ℤ) ∣ H
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,he,hd⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h1,h2,he,hd⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have hbound := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_range] at hbound
  have hi := Nat.pow_le_pow_right (by omega : 0 < T) (show 254 ≤ 255 by decide)
  have hlo : 2 ≤ T^255 := le_trans (by omega : 2 ≤ T) (Nat.le_self_pow (by decide) T)
  omega

theorem extract {T : ℕ} {H : ℤ} (ht : 4000 ≤ T) (hn : H ≠ 0) (hb : H.natAbs ≤ 4*T^502)
    {c : ℤ → ℂ} {A B : ℝ} (ha : 0 ≤ A)
    (h : ∀ r m : ℕ, 0 < r → ‖evaluate (4*T^502) c r m‖ ≤ A)
    (hm : ∀ r : ℕ, r.Prime → T^254 < r → r ≤ T^257 → ¬ (r:ℤ) ∣ H →
      ‖average r (evaluate (4*T^502) c r)‖ ≤ B) :
    ‖c 0‖ ≤ B + 3 * A / (T:ℝ)^4 := by
  let P := denominators T H
  have hc : T^255 ≤ P.card := many_denominators ht hn hb
  have ht0 : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hp : 0 < P.card := lt_of_lt_of_le (pow_pos (by omega) _) hc
  refine quadrature_bound (freq_le ht) (P := P)
    (fun _ hr => ⟨(denom_mem hr).1,(denom_mem hr).2.1⟩) hp ha h ?_
    (S := 3*(T:ℝ)^251) (by positivity) ?_ ?_
  · intro r hr
    obtain ⟨hrp,h1,h2,h3⟩ := denom_mem hr
    exact hm r hrp h1 h2 h3
  · push_cast
    have hx : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    rw [mul_pow, ← pow_mul]
    norm_num only [show 251*2 = 502 by decide]
    linarith [one_le_pow₀ hx (n := 502)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity : 0 ≤ 3 * A / (T:ℝ)^4))
    rw [Nat.cast_pow, show 255 = 251+4 by decide, pow_add, mul_assoc ((T:ℝ)^251),
      mul_div_cancel₀ _ (by positivity : (T:ℝ)^4 ≠ 0)]
    exact le_of_eq (by ring)

end DeltaShift
end

noncomputable section
open Finset Complex
namespace DeltaShift

def polynomial (N : ℕ) (b : ℕ → ℂ) (r : ℕ) (u : ℤ) : ℂ :=
  ∑ n ∈ Icc 1 N, b n * phase r (u * n)

def coeff (b : ℕ → ℂ) (N p q : ℕ) (H j : ℤ) : ℂ :=
  ∑ uv ∈ (Icc 1 N ×ˢ Icc 1 N).filter
    (fun uv => (q:ℤ) * uv.1 - (p:ℤ) * uv.2 - H = j), b uv.1 * b uv.2

def sample (b : ℕ → ℂ) (N p q : ℕ) (H : ℤ) (r m : ℕ) : ℂ :=
  phase r (-H*m) * polynomial N b r (q*(m:ℤ)) * polynomial N b r (- (p:ℤ)*m)

lemma coeff_eval (b : ℕ → ℂ) {D N p q : ℕ} {H : ℤ}
    (hsize : (q+p)*N + H.natAbs ≤ D) (r m : ℕ) :
    evaluate D (coeff b N p q H) r m = sample b N p q H r m := by
  let S := Icc 1 N ×ˢ Icc 1 N
  let f := fun uv : ℕ × ℕ => (q:ℤ)*uv.1 - (p:ℤ)*uv.2 - H
  have hm (uv : ℕ × ℕ) (huv : uv ∈ S) : f uv ∈ spectrum D := by
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have h1 := Nat.mul_le_mul_left q (mem_Icc.mp hu).2
    have h2 := Nat.mul_le_mul_left p (mem_Icc.mp hv).2
    rw [add_mul] at hsize
    have hq : (q:ℤ)*uv.1 ≤ (q*N:ℕ) := by exact_mod_cast h1
    have hp : (p:ℤ)*uv.2 ≤ (p*N:ℕ) := by exact_mod_cast h2
    have hu0 : (0:ℤ) ≤ (q:ℤ)*uv.1 := by positivity
    have hv0 : (0:ℤ) ≤ (p:ℤ)*uv.2 := by positivity
    apply mem_Icc.mpr
    unfold f
    omega
  calc
    _ = ∑ uv ∈ S, b uv.1 * b uv.2 * phase r (f uv * m) := by
      rw [evaluate, ← sum_fiberwise_of_maps_to hm
        (fun uv => b uv.1 * b uv.2 * phase r (f uv * m))]
      refine sum_congr rfl fun j hj => ?_
      rw [coeff, sum_mul]
      refine sum_congr rfl fun uv huv => ?_
      rw [show f uv = j from (mem_filter.mp huv).2]
    _ = _ := by
      rw [sample, polynomial, polynomial, mul_sum _ _ (phase r (-H*m)), sum_mul_sum]
      unfold S
      rw [sum_product]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      dsimp [f]
      rw [show ((q:ℤ)*u - p*v - H)*m = -H*m + q*(m:ℤ)*u + (-(p:ℤ)*m)*v by ring,
        phase_add, phase_add]
      ring

lemma sample_norm {b : ℕ → ℂ} {N : ℕ} {A : ℝ}
    (h : ∀ (r : ℕ) (u : ℤ), 0 < r → ‖polynomial N b r u‖ ≤ A)
    (p q : ℕ) (H : ℤ) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    ‖sample b N p q H r m‖ ≤ A^2 := by
  rw [sample, norm_mul, norm_mul, phase_norm, one_mul, sq]
  exact mul_le_mul (h r _ hr) (h r _ hr) (norm_nonneg _) ((norm_nonneg _).trans (h r 0 hr))

end DeltaShift
end

noncomputable section
open Finset Complex ModularForm Filter
open UpperHalfPlane hiding I
open scoped MatrixGroups Real
namespace DeltaShift

def point (r : ℕ) (u : ℤ) (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(u:ℂ)/r + y*I, by
    have h : (u:ℂ) / r = (((u:ℝ)/r:ℝ):ℂ) := by push_cast; rfl
    rw [h]
    simpa [Complex.mul_im] using hy⟩

lemma point_im (r : ℕ) (u : ℤ) {y : ℝ} (hy : 0 < y) : (point r u y hy).im = y := by
  change ((u:ℂ)/r + y*I).im = y
  have h : (u:ℂ) / r = (((u:ℝ)/r:ℝ):ℂ) := by push_cast; rfl
  rw [h]
  simp [Complex.mul_im]

def damped (y : ℝ) (n : ℕ) : ℂ := DeltaProof.t n * (Real.exp (-(2*π*n*y)) : ℂ)

lemma damped_zero (y : ℝ) : damped y 0 = 0 := by
  have h : DeltaProof.t 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  simp [damped,h]

lemma q_expansion (r : ℕ) (u : ℤ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => damped y n * phase r (u*n)) (DeltaProof.D (point r u y hy)) := by
  have ha := DeltaProof.tsumD (point r u y hy)
  refine ha.congr_fun fun n => ?_
  rw [damped, phase, Function.Periodic.qParam, ← Complex.exp_nat_mul,
    Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  apply congrArg (DeltaProof.t n * ·)
  apply congrArg Complex.exp
  symm
  change (n:ℂ) * (2 * (π:ℂ) * I * ((u:ℂ)/r + y*I) / (↑(1:ℝ):ℂ)) = _
  push_cast
  linear_combination (2 * (π:ℂ) * n * y) * Complex.I_sq

lemma raw_growth : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ‖DeltaProof.t n‖ ≤ C * (n:ℝ)^6 := by
  obtain ⟨B,hB,H⟩ := DeltaMean.rawBound
  refine ⟨(B+1)*2^6,by positivity,?_⟩
  intro n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ‖DeltaProof.t n‖^2 ≤ B * ((n:ℝ)+1)^12 := by
    rw [DeltaProof.tpoly n hn, Complex.norm_intCast, sq_abs]
    exact (single_le_sum (f := fun i => (DeltaMean.tau i:ℝ)^2) (fun _ _ => sq_nonneg _)
      (mem_Ioc.mpr ⟨hn,le_rfl⟩)).trans (H n)
  apply le_of_sq_le_sq _ (by positivity)
  refine h2.trans ?_
  rw [mul_assoc, ← mul_pow, mul_pow, ← pow_mul]
  exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) (by linarith) 12)
    (by positivity) (by positivity)

lemma sup_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, ‖DeltaProof.D z‖ ≤ C / z.im^6 := by
  obtain ⟨B,hB⟩ := CuspFormClass.petersson_bounded_left 12 𝒮ℒ CuspForm.discriminant CuspForm.discriminant
  refine ⟨|B|+1,by positivity,fun z => ?_⟩
  have h : ‖DeltaProof.D z‖^2 * z.im^12 ≤ B := by
    simpa [DeltaProof.D,petersson,sq,abs_of_pos z.im_pos] using hB z
  rw [le_div_iff₀ (pow_pos z.im_pos 6)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul]
  exact h.trans ((le_abs_self B).trans (by nlinarith [abs_nonneg B]))

lemma damped_norm (y : ℝ) (n : ℕ) :
    ‖damped y n‖ = ‖DeltaProof.t n‖ * Real.exp (-(2*π*n*y)) := by
  rw [damped, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]

lemma damped_le {C y : ℝ} (h : ∀ n : ℕ, 0 < n → ‖DeltaProof.t n‖ ≤ C * (n:ℝ)^6)
    (hy : 0 < y) (n : ℕ) (hn : 0 < n) :
    ‖damped y n‖ ≤ C * (n:ℝ)^6 := by
  rw [damped_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans (h n hn)

end DeltaShift
end

noncomputable section
open Finset Complex UpperHalfPlane Filter
open scoped Real
namespace DeltaShift

lemma decay_kernel {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    u^8 * Real.exp (-(2*π*u)) ≤ (Nat.factorial 8 : ℝ) * Real.exp (-t) := by
  have hu0 : 0 ≤ u := ht.trans hu
  have h := Real.pow_div_factorial_le_exp u hu0 8
  rw [div_le_iff₀ (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [mul_comm (Real.exp u), mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith [Real.pi_gt_three]

lemma tail_term {C : ℝ} (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → ‖DeltaProof.t n‖ ≤ C * (n:ℝ)^6)
    {T n J : ℕ} {y : ℝ} (ht : 0 < T) (hy : 1 / (T:ℝ)^J ≤ y) (hn : T^(J+1) < n) :
    ‖damped y n‖ ≤ C * (Nat.factorial 8:ℝ) * ((T:ℝ)^(J*8) * Real.exp (-(T:ℝ))) *
      (1 / (n:ℝ)^2) := by
  have ht0 : (0:ℝ) < T := Nat.cast_pos.mpr ht
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hn1 : (0:ℝ) < n := Nat.cast_pos.mpr hn0
  have hy0 : 0 < y := (by positivity : 0 < 1 / (T:ℝ)^J).trans_le hy
  have hu : (T:ℝ) ≤ (n:ℝ)*y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy hn1.le)
    rw [mul_one_div, le_div_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast hn.le
  have hd := decay_kernel ht0.le hu
  have hscale : (n:ℝ)^8 ≤ ((n:ℝ)*y)^8 * (T:ℝ)^(J*8) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ hn1.le (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hn1.le ((div_le_iff₀ (by positivity)).mp hy)) 8
  rw [damped_norm, mul_assoc (2*π)]
  refine (mul_le_mul_of_nonneg_right (h n hn0) (Real.exp_pos _).le).trans ?_
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc
    _ = C * (n:ℝ)^8 * Real.exp (-(2*π*(n*y))) := by ring
    _ ≤ C * (((n:ℝ)*y)^8 * (T:ℝ)^(J*8)) * Real.exp (-(2*π*(n*y))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC.le) (Real.exp_pos _).le
    _ = C * (T:ℝ)^(J*8) * (((n:ℝ)*y)^8 * Real.exp (-(2*π*(n*y)))) := by ring
    _ ≤ C * (T:ℝ)^(J*8) * ((Nat.factorial 8:ℝ)*Real.exp (-(T:ℝ))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem truncate (J : ℕ) : ∀ᶠ T : ℕ in atTop, ∀ (r : ℕ) (u : ℤ) (y : ℝ) (hy : 0 < y),
    1 / (T:ℝ)^J ≤ y →
    ‖DeltaProof.D (point r u y hy) - polynomial (T^(J+1)) (damped y) r u‖ ≤ 1 := by
  obtain ⟨C,hC,h⟩ := raw_growth
  let g := fun n : ℕ => 1 / (n:ℝ)^2
  have hsum : Summable g := Real.summable_one_div_nat_pow.mpr (by decide)
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (J*8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C * (Nat.factorial 8:ℝ))
  have hv := ht.mul_const (∑' n, g n)
  simp only [mul_zero, zero_mul, Function.comp_apply] at hv
  filter_upwards [hv.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with T ht' ht
  intro r u y hy hY
  let K := C * (Nat.factorial 8:ℝ) * ((T:ℝ)^(J*8) * Real.exp (-(T:ℝ)))
  let F := fun n : ℕ => if n ∈ Icc 1 (T^(J+1)) then damped y n * phase r (u*n) else 0
  have hpart : HasSum F (polynomial (T^(J+1)) (damped y) r u) := by
    have hs : HasSum F (∑ n ∈ Icc 1 (T^(J+1)), F n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => ite_eq_right hn)
    convert hs using 1
    exact sum_congr rfl fun n hn => (ite_eq_left hn).symm
  refine le_trans ?_ ht'
  refine ((q_expansion r u hy).sub hpart).norm_le_of_bounded (hsum.hasSum.mul_left K) ?_
  intro n
  have hk : 0 ≤ K * g n := by unfold K g; positivity
  dsimp only [F]
  split
  · rw [sub_self, norm_zero]
    exact hk
  · rename_i hn
    rw [sub_zero, norm_mul, phase_norm, mul_one]
    rcases n.eq_zero_or_pos with rfl | nh
    · rw [damped_zero, norm_zero]
      exact hk
    · exact tail_term hC h ht hY (lt_of_not_ge fun hle => hn (mem_Icc.mpr ⟨nh,hle⟩))

set_option maxRecDepth 4096 in
theorem polynomial_uniform : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ r : ℕ, ∀ u : ℤ,
    ‖polynomial (T^501) (damped (1/(T:ℝ)^500)) r u‖ ≤ C * (T:ℝ)^3000 := by
  obtain ⟨C,hC,h⟩ := sup_bound
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [truncate 500, eventually_ge_atTop 1] with T htr ht r u
  have hx : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have hx0 : 0 < (T:ℝ) := by linarith
  let y := 1 / (T:ℝ)^500
  have hy : 0 < y := by unfold y; positivity
  have hu := h (point r u y hy)
  rw [point_im] at hu
  have he : C / y^6 = C * (T:ℝ)^3000 := by
    unfold y
    rw [one_div, inv_pow, div_inv_eq_mul, ← pow_mul]
  rw [he] at hu
  have htr' := htr r u y hy le_rfl
  rw [norm_sub_rev] at htr'
  have hh := (norm_le_norm_sub_add _ _).trans (add_le_add htr' hu)
  refine hh.trans ?_
  rw [add_mul, one_mul, add_comm (C * (T:ℝ)^3000)]
  exact add_le_add (one_le_pow₀ hx) le_rfl

end DeltaShift
end
