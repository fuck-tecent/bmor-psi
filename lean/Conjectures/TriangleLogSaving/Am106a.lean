import Mathlib

namespace Jordan106
open Finset Filter Topology
open scoped ComplexConjugate
noncomputable section

def I (q : ℕ) := (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)
def v (q : ℕ) : ℝ := if Squarefree q then 1/(q.totient:ℝ)^2 else 0
def J (q : ℕ) : ℝ := (q:ℝ)^2 * ∏ p ∈ q.primeFactors, (1-1/(p:ℝ)^2)
def E (t : ℝ) := Complex.exp (Complex.I*(t:ℂ))
def root (q a : ℕ) : ℂ := E (2*Real.pi*a/q)
def coeff (q a : ℕ) : ℂ := 1 / (1-E (-2*Real.pi*a/q))
def B (Q n : ℕ) := ∑ q ∈ Finset.Icc 2 Q, (v q:ℂ) *
  ∑ a ∈ I q, E (2*Real.pi*a*n/q) / (1-E (-2*Real.pi*a/q))

end
end Jordan106


/- Finite Fourier energy of the sawtooth, then prime-factor inclusion-exclusion. -/
namespace Jordan106
open Finset Filter Topology
open scoped ComplexConjugate
noncomputable section

def W (q a : ℕ) := ‖coeff q a‖^2
def zeta (q a : ℕ) := E (-2*Real.pi*a/q)
def Psum (q a : ℕ) := ∑ n ∈ range q, (n:ℂ)*zeta q a^n

lemma orth_geom {m n q : ℕ} (hm : m < q) (hn : n < q) :
    (∑ a ∈ range q, zeta q a^m * conj (zeta q a^n)) =
    if m = n then (q:ℂ) else 0 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  let t : ℝ := ((n:ℝ)-m)/q
  let w := E (2*Real.pi*t)
  have he (a : ℕ) : zeta q a^m * conj (zeta q a^n) = w^a := by
    unfold zeta w E t
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [map_mul,map_div₀,map_neg,map_ofNat,Complex.conj_ofReal,Complex.conj_I,
      Complex.conj_natCast]
    ring
  simp_rw [he]
  by_cases heq : m = n
  · simp [heq,w,t,E]
  rw [ite_eq_right heq]
  have hw : w ≠ 1 := by
    intro h
    obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp h
    have ht : t = (j:ℝ) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ (show 2*(Real.pi:ℂ)*Complex.I ≠ 0 by
        exact mul_ne_zero (by exact_mod_cast (show 2*Real.pi ≠ 0 by positivity)) Complex.I_ne_zero)
      push_cast at hj ⊢
      rw [← hj]
      ring
    have hm' : (m:ℝ) < q := by exact_mod_cast hm
    have hn' : (n:ℝ) < q := by exact_mod_cast hn
    have hj1 : (-1:ℝ) < j := by rw [← ht];unfold t;rw [lt_div_iff₀ hq];linarith
    have hj2 : (j:ℝ) < 1 := by rw [← ht];unfold t;rw [div_lt_iff₀ hq];linarith
    have hjz : j = 0 := by
      have h₁ : -1 < j := by exact_mod_cast hj1
      have h₂ : j < 1 := by exact_mod_cast hj2
      omega
    rw [hjz,Int.cast_zero] at ht
    have heq' : (n:ℝ) = m := sub_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hq.ne')
    exact heq (by exact_mod_cast heq'.symm)
  have hwq : w^q = 1 := by
    unfold w E t
    rw [← Complex.exp_nat_mul]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨(n:ℤ)-m,?_⟩
    push_cast
    have hqc : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  exact (mul_eq_zero.mp ((geom_sum_mul w q).trans (sub_eq_zero.mpr hwq))).resolve_right
    (sub_ne_zero.mpr hw)

lemma pgeom (z : ℂ) (q : ℕ) :
    (1-z)*(∑ n ∈ range q, (n:ℂ)*z^n) = z*(∑ n ∈ range q, z^n) - (q:ℂ)*z^q := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,ih,pow_succ]
    push_cast
    ring

lemma pzero (q : ℕ) : Psum q 0 = (q:ℂ)*((q:ℂ)-1)/2 := by
  simp only [Psum,zeta,E,Nat.cast_zero,mul_zero,zero_div,Complex.ofReal_zero,
    Complex.exp_zero,one_pow,mul_one]
  induction q with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

lemma pval {q a : ℕ} (ha : a ∈ Ico 1 q) : Psum q a = -(q:ℂ)*coeff q a := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp ha
  have h : (∑ n ∈ range q, zeta q a^n) = 0 := by
    have ho := orth_geom h2 (show 0 < q by omega)
    have he (n : ℕ) : zeta q n^a = zeta q a^n := by
      unfold zeta E
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simpa only [pow_zero,map_one,mul_one, ite_eq_right (show a ≠ 0 by omega),he] using ho
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hz : 1-zeta q a ≠ 0 := by
    intro he
    simp [(sub_eq_zero.mp he).symm,hq] at h
  have hp := pgeom (zeta q a) q
  have hm := geom_sum_mul (zeta q a) q
  rw [h,zero_mul,eq_comm,sub_eq_zero] at hm
  rw [h,hm,mul_one,mul_zero,zero_sub] at hp
  unfold Psum
  change _ = -(q:ℂ)*(1/(1-zeta q a))
  apply mul_left_cancel₀ hz
  rw [hp]
  field_simp

lemma parseval (q : ℕ) : ∑ a ∈ range q, ‖Psum q a‖^2 =
    (q:ℝ) * ∑ n ∈ range q, (n:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Psum, map_sum,
    sum_mul_sum,map_mul,Complex.conj_natCast,Complex.ofReal_natCast,Complex.ofReal_pow]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range q, (if m = n then (q:ℂ)*(n:ℂ)^2 else 0) := by
      apply sum_congr rfl
      intro n hn
      calc
        _ = (m:ℂ)*n * ∑ a ∈ range q, zeta q a^m * conj (zeta q a^n) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          ring
        _ = _ := by
          rw [orth_geom (mem_range.mp hm) (mem_range.mp hn)]
          by_cases h : m = n
          · simp only [h,ite_true];ring
          · simp [h]
    _ = _ := sum_ite_eq_of_mem _ _ _ hm

lemma squares (q : ℕ) : ∑ n ∈ range q, (n:ℝ)^2 =
    (q:ℝ)*((q:ℝ)-1)*(2*(q:ℝ)-1)/6 := by
  induction q with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih];push_cast;ring

lemma total {q : ℕ} (hq : 1 ≤ q) : ∑ a ∈ Ico 1 q, W q a = ((q:ℝ)^2-1)/12 := by
  have h := parseval q
  have h0 : ‖Psum q 0‖^2 = ((q:ℝ)*((q:ℝ)-1)/2)^2 := by
    rw [pzero,show ((q:ℂ)*((q:ℂ)-1)/2) = (((q:ℝ)*((q:ℝ)-1)/2:ℝ):ℂ) by push_cast;rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h1 : (∑ a ∈ Ico 1 q, ‖Psum q a‖^2) = (q:ℝ)^2 * ∑ a ∈ Ico 1 q, W q a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    rw [pval ha,norm_mul,norm_neg,Complex.norm_natCast,mul_pow,W]
  rw [← sum_range_add_sum_Ico _ hq,sum_range_one,h0,h1,squares] at h
  apply mul_left_cancel₀ (show (q:ℝ)^2 ≠ 0 by positivity)
  linear_combination h

end
end Jordan106


namespace Jordan106
open Finset Filter Topology
open scoped ComplexConjugate
noncomputable section

def keep (q : ℕ) (S : Finset ℕ) := (Ico 1 q).filter (fun a => ∀ p ∈ S, ¬ p ∣ a)
def energy (q : ℕ) (S : Finset ℕ) := ∑ a ∈ keep q S, W q a

lemma mem_keep_mul {q p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hps : p ∉ S)
    (hs : ∀ r ∈ S, r.Prime) (b : ℕ) :
    p*b ∈ keep (p*q) S ↔ b ∈ keep q S := by
  have pp := hp.pos
  have h1 : 1 ≤ p*b ↔ 1 ≤ b := by
    change 0 < p*b ↔ 0 < b
    exact ⟨fun h => Nat.pos_of_ne_zero (by intro he;simp [he] at h),Nat.mul_pos pp⟩
  have h2 (r : ℕ) (hr : r ∈ S) : ¬ r ∣ p := by
    intro h
    have he := (hp.dvd_iff_eq (hs r hr).ne_one).mp h
    exact hps (he.symm ▸ hr)
  simp only [keep,mem_filter,mem_Ico,h1,Nat.mul_lt_mul_left pp]
  constructor
  · intro h
    exact ⟨h.1,fun r hr hd => h.2 r hr (dvd_mul_of_dvd_right hd _)⟩
  · intro h
    exact ⟨h.1,fun r hr hd => h.2 r hr (((hs r hr).dvd_mul.mp hd).resolve_left (h2 r hr))⟩

lemma scaled {q p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hps : p ∉ S)
    (hs : ∀ r ∈ S, r.Prime) :
    energy q S = ∑ a ∈ (keep (p*q) S).filter (fun a => p ∣ a), W (p*q) a := by
  unfold energy
  have pp := hp.pos
  refine sum_bij' (fun b _ => p*b) (fun a _ => a/p) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨(mem_keep_mul hp hps hs _).mpr hb,dvd_mul_right _ _⟩
  · intro a ha
    have h := mem_filter.mp ha
    apply (mem_keep_mul hp hps hs _).mp
    rw [Nat.mul_div_cancel' h.2]
    exact h.1
  · intro b _
    exact Nat.mul_div_cancel_left _ pp
  · intro a ha
    exact Nat.mul_div_cancel' (mem_filter.mp ha).2
  · intro b _
    have he : -2*Real.pi*((p*b:ℕ):ℝ)/((p*q:ℕ):ℝ) = -2*Real.pi*b/q := by
      push_cast
      have h : (p:ℝ) ≠ 0 := by positivity
      rw [show -2*Real.pi*((p:ℝ)*b) = p*(-2*Real.pi*b) by ring, mul_div_mul_left _ _ h]
    simp only [W,coeff,he]

lemma incl {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ) (hs : ∀ r ∈ S, Nat.Prime r ∧ r ∣ q) :
    energy q S = ((q:ℝ)^2 * (∏ p ∈ S, (1-1/(p:ℝ)^2)) - (if S = ∅ then 1 else 0))/12 := by
  induction S using Finset.induction_on generalizing q with
  | empty => simpa [energy,keep] using total hq
  | @insert p S hp ih =>
    obtain ⟨hpr,hpd⟩ := hs p (mem_insert_self _ _)
    obtain ⟨m,rfl⟩ := hpd
    have h0 (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r ∣ p*m :=
      hs r (mem_insert_of_mem hr)
    have h1 (r : ℕ) (hr : r ∈ S) : r.Prime ∧ r ∣ m := by
      have hr' := h0 r hr
      refine ⟨hr'.1,(hr'.1.dvd_mul.mp hr'.2).resolve_left ?_⟩
      intro h
      have he := (hpr.dvd_iff_eq hr'.1.ne_one).mp h
      exact hp (he.symm ▸ hr)
    have hm : 1 ≤ m := Nat.pos_of_ne_zero (by intro h;simp [h] at hq)
    have he : energy (p*m) (insert p S) = energy (p*m) S - energy m S := by
      rw [eq_sub_iff_add_eq,add_comm,scaled hpr hp (fun r hr => (h0 r hr).1)]
      have hj : keep (p*m) (insert p S) = (keep (p*m) S).filter (fun a => ¬ p ∣ a) := by
        ext a
        simp only [keep,mem_filter,forall_mem_insert]
        tauto
      unfold energy
      rw [hj]
      exact sum_filter_add_sum_filter_not _ _ _
    rw [he,ih hq h0,ih hm h1,prod_insert hp,ite_eq_right (insert_ne_empty _ _),
      Nat.cast_mul]
    have hpp : (p:ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    field_simp
    ring

lemma jordan {q : ℕ} (hq : 2 ≤ q) : (∑ a ∈ I q, ‖coeff q a‖^2) = J q/12 := by
  have hs (p : ℕ) (hp : p ∈ q.primeFactors) : p.Prime ∧ p ∣ q :=
    ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
  have he : I q = keep q q.primeFactors := by
    ext a
    simp only [I,keep,mem_filter]
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro h p hp hd
      have h1 := Nat.dvd_gcd hd (hs _ hp).2
      rw [h.gcd_eq_one] at h1
      exact (hs _ hp).1.ne_one (Nat.eq_one_of_dvd_one h1)
    · intro h
      apply Nat.coprime_iff_gcd_eq_one.mpr
      by_contra h'
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h'
      exact h p (Nat.mem_primeFactors.mpr
        ⟨hp, hd.trans (Nat.gcd_dvd_right _ _),by omega⟩) (hd.trans (Nat.gcd_dvd_left _ _))
  rw [he]
  change energy q q.primeFactors = _
  rw [incl (by omega : 1 ≤ q) _ hs,ite_eq_right (Nat.nonempty_primeFactors.mpr hq).ne_empty,
    sub_zero,J]

end
end Jordan106



namespace Jordan106
open Set Filter
open scoped BigOperators
noncomputable section

def w106 (k : ℕ) : ℝ := 16 / (k:ℝ)^2

lemma w106_nn (p : ℕ) : 0 ≤ w106 p := by unfold w106; positivity

lemma w106_sum : Summable w106 := by
  have h := (Real.summable_nat_rpow (p := -(2:ℝ))).2 (by norm_num)
  convert h.mul_left (16:ℝ) using 1
  funext n
  unfold w106
  rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]

lemma phi106 {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
  rw [Nat.totient_eq_prod_factorization hq.ne_zero]
  change ((∏ p ∈ q.factorization.support, p ^ (q.factorization p - 1) * (p - 1) : ℕ) : ℝ) = _
  rw [Nat.support_factorization, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hq hp'.1 hp'.2.1]
  simp [Nat.cast_sub hp'.1.one_lt.le]

lemma J106_le (q : ℕ) : 0 ≤ J q ∧ J q ≤ (q:ℝ)^2 := by
  have h1 (p : ℕ) (hp : p ∈ q.primeFactors) : 0 ≤ 1-1/(p:ℝ)^2 ∧ 1-1/(p:ℝ)^2 ≤ 1 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hd : (0:ℝ) < (p:ℝ)^2 := by positivity
    have hs : (1:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr hs), sub_le_self _ (by positivity)⟩
  have hn := Finset.prod_nonneg (fun i hi => (h1 i hi).1)
  have hp : (∏ p ∈ q.primeFactors, (1-1/(p:ℝ)^2)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => (h1 i hi).1) (fun i hi => (h1 i hi).2)
  unfold J
  exact ⟨mul_nonneg (sq_nonneg _) hn, mul_le_of_le_one_right (sq_nonneg _) hp⟩

lemma pp106 {p : ℕ} (hp : Nat.Prime p) :
    (p:ℝ)^2/((p:ℝ)-1)^4 ≤ w106 p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0 < (p:ℝ)-1 := by linarith
  have hb : 0 < (p:ℝ) := by linarith
  unfold w106
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hc := pow_le_pow_left₀ hb.le (show (p:ℝ) ≤ 2*((p:ℝ)-1) by linarith) 4
  convert hc using 1 <;> ring

lemma vj106 {q : ℕ} (hq : Squarefree q) :
    (v q)^2 * J q ≤ ∏ p ∈ q.primeFactors, w106 p := by
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))
  have ha : (v q)^2 * J q ≤ (q:ℝ)^2 / (q.totient:ℝ)^4 := by
    have hv : v q = 1/(q.totient:ℝ)^2 := by simp [v,hq]
    rw [hv]
    have hs := (J106_le q).2
    calc
      (1 / (q.totient:ℝ)^2)^2 * J q ≤ (1 / (q.totient:ℝ)^2)^2 * (q:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by field_simp
  refine ha.trans ?_
  rw [phi106 hq]
  have hq' : (q:ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_of_squarefree hq).symm
  rw [hq', ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀ (fun p hp => by positivity)
     (fun p hp => pp106 (Nat.prime_of_mem_primeFactors hp))

lemma sum_v : Summable (fun q : ℕ => (v q)^2 * J q) := by
  classical
  apply summable_of_sum_le (c:=Real.exp (∑' n, w106 n))
  · intro n
    exact mul_nonneg (sq_nonneg _) (J106_le n).1
  intro S
  let A := S.filter Squarefree
  let U := A.biUnion Nat.primeFactors
  let W : Finset ℕ → ℝ := fun v => ∏ p ∈ v, w106 p
  have hA : ∑ n ∈ S, (v n)^2 * J n = ∑ n ∈ A, (v n)^2 * J n := by
    simp only [A, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : Squarefree n <;> simp [v, h]
  have hInj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro a ha b hb he
    have hqa := (Finset.mem_filter.mp ha).2
    have hqb := (Finset.mem_filter.mp hb).2
    rw [← Nat.prod_primeFactors_of_squarefree hqa, ← Nat.prod_primeFactors_of_squarefree hqb, he]
  calc
    _ = ∑ n ∈ A, (v n)^2 * J n := hA
    _ ≤ ∑ n ∈ A, W n.primeFactors := Finset.sum_le_sum (fun n hn => vj106 (Finset.mem_filter.mp hn).2)
    _ = ∑ s ∈ A.image Nat.primeFactors, W s := (Finset.sum_image hInj).symm
    _ ≤ ∑ s ∈ U.powerset, W s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_powerset.mpr (fun p hp => Finset.mem_biUnion.mpr ⟨q,hq,hp⟩)
      · intro s _ _
        exact Finset.prod_nonneg (fun p _ => w106_nn p)
    _ = ∏ p ∈ U, (1 + w106 p) := (Finset.prod_one_add U).symm
    _ ≤ ∏ p ∈ U, Real.exp (w106 p) := Finset.prod_le_prod₀
      (fun p _ => by linarith [w106_nn p]) (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (w106 p))
    _ = Real.exp (∑ p ∈ U, w106 p) := (Real.exp_sum U w106).symm
    _ ≤ _ := Real.exp_monotone (w106_sum.sum_le_tsum U (fun p _ => w106_nn p))

end
end Jordan106


namespace Jordan106
open Finset Filter
open scoped Topology ComplexConjugate
noncomputable section

lemma norm_root106 (q a : ℕ) : ‖root q a‖ = 1 := by
  unfold root E
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

lemma root_eq106 {q a r b : ℕ} (ha : a ∈ I q) (hb : b ∈ I r)
    (h : root q a = root r b) : q = r ∧ a = b := by
  simp only [I, Finset.mem_filter, Finset.mem_Ico] at ha hb
  have q0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have r0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have a0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have b0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have a1 : (a:ℝ)/q < 1 := (div_lt_one q0).mpr (by exact_mod_cast ha.1.2)
  have b1 : (b:ℝ)/r < 1 := (div_lt_one r0).mpr (by exact_mod_cast hb.1.2)
  unfold root E at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have he := congrArg Complex.im hk
  norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re] at he
  have hk' : (a:ℝ)/q = (b:ℝ)/r + k := by
    have hpi : (0:ℝ) < 2 * Real.pi := by positivity
    apply mul_left_cancel₀ hpi.ne'
    linear_combination he
  have ka : -(1:ℝ) < k := by linarith [div_pos a0 q0]
  have kb : (k:ℝ) < 1 := by linarith [div_pos b0 r0]
  have kz : k = 0 := by
    have hj : (-1 : ℤ) < k := by exact_mod_cast ka
    have hℓ : k < (1:ℤ) := by exact_mod_cast kb
    omega
  simp only [kz, Int.cast_zero, add_zero] at hk'
  have hprod : a*r = b*q := by
    exact_mod_cast (div_eq_div_iff q0.ne' r0.ne').mp hk'
  have hq : q ∣ r := ha.2.symm.dvd_of_dvd_mul_left (by rw [hprod]; exact dvd_mul_left q b)
  have hr : r ∣ q := hb.2.symm.dvd_of_dvd_mul_left (by rw [← hprod]; exact dvd_mul_left r a)
  have hqr := Nat.dvd_antisymm hq hr
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) hprod⟩

def A106 (z : ℂ) (X : ℕ) : ℂ := (∑ n ∈ Finset.Icc 1 X, z^n)/(X:ℂ)

lemma A106_one : Tendsto (A106 1) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hX' : (X:ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  simp [A106, Nat.card_Icc, hX']

lemma A106_zero {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (A106 z) atTop (𝓝 0) := by
  have hi : Tendsto (fun X : ℕ => (X:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (f := A106 z) (a := fun X : ℕ => (2/‖z-1‖) * (X:ℝ)⁻¹) ?_ ?_
  swap
  · simpa using hi.const_mul (2/‖z-1‖)
  intro X
  have he : (∑ n ∈ Finset.Icc 1 X, z^n) = z * (∑ n ∈ Finset.range X, z^n) := by
    rw [Finset.mul_sum]
    simp_rw [← pow_succ']
    have h := Finset.sum_Ico_add (fun n : ℕ => z^n) 0 X 1
    rw [Nat.Ico_zero_eq_range] at h
    have hs : Finset.Ico 1 (X+1) = Finset.Icc 1 X := by ext n; simp only [mem_Ico,mem_Icc]; omega
    simpa only [Nat.add_comm 1, zero_add, hs] using h.symm
  rw [A106, he, geom_sum_eq hne, norm_div, norm_mul, hz, one_mul, norm_div, Complex.norm_natCast,
    div_eq_mul_inv (‖z ^ X - 1‖ / ‖z - 1‖)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖z^X‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

lemma rootsZ106 {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x * star y‖ = 1 ∧ (x * star y = 1 ↔ x = y) := by
  have hh : y * star y = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]
    norm_num
  refine ⟨by simp [hx, hy], ?_⟩
  constructor
  · intro he
    apply mul_right_cancel₀ (show star y ≠ 0 by
      have hn : ‖star y‖ = 1 := by simpa
      exact norm_ne_zero_iff.mp (by rw [hn]; norm_num))
    rw [hh,he]
  · rintro rfl
    exact hh

lemma finite_mean106 {ι : Type*} [DecidableEq ι] (s : Finset ι) (r c : ι → ℂ)
    (hr : ∀ i ∈ s, ‖r i‖ = 1) (hj : Set.InjOn r (s : Set ι)) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ‖∑ i ∈ s, c i * r i ^ n‖^2)/(X:ℝ))
       atTop (𝓝 (∑ i ∈ s, ‖c i‖^2)) := by
  let Z (i j : ι) := r i * star (r j)
  let C (i j : ι) := c i * star (c j)
  let L (i j : ι) := if i = j then C i j else 0
  have hl : ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun X => C i j * A106 (Z i j) X) atTop (𝓝 (L i j)) := by
    intro i hi j hj'
    have hz := rootsZ106 (hr i hi) (hr j hj')
    by_cases h : i=j
    · subst j
      have hz' : Z i i = 1 := hz.2.mpr rfl
      rw [hz']
      simpa [L] using A106_one.const_mul (C i i)
    · have hn : Z i j ≠ 1 := fun hZ => h (hj hi hj' (hz.2.mp hZ))
      simpa [L,h,Z] using (A106_zero hz.1 hn).const_mul (C i j)
  have hm := tendsto_finsetSum s (fun i hi => tendsto_finsetSum s (hl i hi))
  have hE (X : ℕ) :
      ((∑ n ∈ Finset.Icc 1 X, ‖∑ i ∈ s, c i * r i ^ n‖^2)/(X:ℝ)) =
        (∑ i ∈ s, ∑ j ∈ s, C i j * A106 (Z i j) X).re := by
    have hC (n : ℕ) :
        ((‖∑ i ∈ s, c i * r i ^ n‖^2 : ℝ):ℂ) =
            ∑ i ∈ s, ∑ j ∈ s, C i j * Z i j^n := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [C,Z, ← starRingEnd_apply, map_mul,map_pow,mul_pow]
      ring
    have hh : ((↑((∑ n ∈ Finset.Icc 1 X, ‖∑ i ∈ s, c i * r i ^ n‖^2)/(X:ℝ))):ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, C i j * A106 (Z i j) X := by
      rw [Complex.ofReal_div, Complex.ofReal_sum]
      simp_rw [hC, A106, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    simpa only [Complex.ofReal_re] using congrArg Complex.re hh
  have hL : (∑ i ∈ s, ∑ j ∈ s, L i j).re = ∑ i ∈ s, ‖c i‖^2 := by
    have he (i : ι) (hi : i ∈ s) : (∑ j ∈ s, L i j) = C i i := by
      simp only [L, Finset.sum_ite_eq, hi, ite_true]
    rw [Finset.sum_congr rfl he]
    simp only [C, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [← hL]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hm).congr (fun X => (hE X).symm)

lemma mean {P Q : ℕ} (hp : 1 ≤ P) (hq : P ≤ Q) :
    Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ‖B Q n - B P n‖^2)/(X:ℝ))
      atTop (𝓝 (∑ q ∈ Finset.Ioc P Q, (v q)^2 * (∑ a ∈ I q, ‖coeff q a‖^2))) := by
  classical
  let S := (Finset.Ioc P Q).sigma I
  let r (i : Σ _:ℕ,ℕ) := root i.1 i.2
  let c (i : Σ _:ℕ,ℕ) := (v i.1 : ℂ)*coeff i.1 i.2
  have hm := finite_mean106 S r c (fun i _ => norm_root106 _ _) ?_ 
  · have he (n : ℕ) : B Q n - B P n = ∑ i ∈ S, c i * r i ^ n := by
      unfold B
      have hs : Finset.Icc 2 P ⊆ Finset.Icc 2 Q :=
        fun x hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hq⟩
      have hh : Finset.Icc 2 Q \ Finset.Icc 2 P = Finset.Ioc P Q := by
        ext x; simp only [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Ioc]; omega
      rw [← Finset.sum_sdiff hs, hh, add_sub_cancel_right]
      rw [show (∑ i ∈ S, c i * r i ^ n) = ∑ q ∈ Finset.Ioc P Q,
        ∑ a ∈ I q, c ⟨q,a⟩ * r ⟨q,a⟩ ^ n from
          (Finset.sum_sigma' (Finset.Ioc P Q) I (fun q a => c ⟨q,a⟩ * r ⟨q,a⟩ ^ n)).symm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro a _
      have hex : E (2 * Real.pi * a * n / q) = root q a ^ n := by
        simp only [E, root, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hex]
      unfold c r coeff
      ring
    have hR : (∑ i ∈ S, ‖c i‖^2) =
        ∑ q ∈ Finset.Ioc P Q, (v q)^2 * (∑ a ∈ I q, ‖coeff q a‖^2) := by
      rw [show (∑ i ∈ S, ‖c i‖^2) = ∑ q ∈ Finset.Ioc P Q, ∑ a ∈ I q, ‖c ⟨q,a⟩‖^2 from
        (Finset.sum_sigma' (Finset.Ioc P Q) I (fun q a => ‖c ⟨q,a⟩‖^2)).symm]
      simp only [c, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    simpa only [he,hR] using hm
  · rintro ⟨q,a⟩ hi ⟨r,b⟩ hj h
    obtain ⟨rfl,rfl⟩ := root_eq106 (Finset.mem_sigma.mp hi).2 (Finset.mem_sigma.mp hj).2 h
    rfl

end
end Jordan106

theorem Conjectures.TriangleLogSaving.Am106a : (open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let I := fun q : ℕ => (Finset.Ico 1 q).filter (fun a => Nat.Coprime a q)
let v : ℕ → ℝ := fun q => if Squarefree q then 1/(q.totient:ℝ)^2 else 0
let B := fun Q n : ℕ => ∑ q ∈ Finset.Icc 2 Q, (v q:ℂ) *
 ∑ a ∈ I q, e (2*Real.pi*a*n/q) / (1-e (-2*Real.pi*a/q))

let J : ℕ → ℝ := fun q => (q:ℝ)^2 * ∏ p ∈ q.primeFactors, (1-1/(p:ℝ)^2)
Summable (fun q : ℕ => (v q)^2*J q) ∧
∀ P Q : ℕ, 1 ≤ P → P ≤ Q →
 Filter.Tendsto (fun X : ℕ =>
  (∑ n ∈ Finset.Icc 1 X, ‖B Q n - B P n‖^2)/(X:ℝ))
 Filter.atTop (nhds ((∑ q ∈ Finset.Ioc P Q, (v q)^2*J q)/12))) := by
  intro e I v B J
  refine ⟨Jordan106.sum_v, ?_⟩
  intro P Q hp hq
  have hh := Jordan106.mean hp hq
  have he : (∑ q ∈ Finset.Ioc P Q, (Jordan106.v q)^2 *
      (∑ a ∈ Jordan106.I q, ‖Jordan106.coeff q a‖^2)) =
      (∑ q ∈ Finset.Ioc P Q, (Jordan106.v q)^2 * Jordan106.J q)/12 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q h
    rw [Jordan106.jordan (by have := (Finset.mem_Ioc.mp h).1;omega : 2 ≤ q),mul_div_assoc]
  rw [he] at hh
  exact hh
