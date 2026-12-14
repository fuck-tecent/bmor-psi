import Mathlib
open Finset
noncomputable section
namespace ForcedTail

def m (d : ℕ) := (ArithmeticFunction.moebius d : ℝ)
def v (d : ℕ) := (d.totient : ℝ)
def c (q r : ℕ) := ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d:ℝ)*m (q/d)
def X (a r : ℕ) : ℝ := if a ∣ r then a else 0
def L (q r : ℕ) := m q*c q r/v q

theorem expand (q r : ℕ) : c q r = ∑ a ∈ q.divisors, m (q/a)*X a r := by
  unfold c X
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  split <;> ring

theorem invert (f g : ℕ → ℝ) (h : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n)
    {q : ℕ} (hq : 0 < q) : (∑ a ∈ q.divisors, m (q/a)*g a) = f q := by
  have e := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h q hq
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (ArithmeticFunction.moebius i:ℝ)*g j)] at e
  exact e

theorem multiples {d T : ℕ} (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ r ∈ (Icc 1 T).filter (fun r => d ∣ r), f r) =
      ∑ i ∈ Icc 1 (T/d), f (d*i) := by
  symm
  apply sum_bij (fun i _ => d*i)
  · intro i hi
    obtain ⟨hi,hj⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hi, by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hj⟩,dvd_mul_right _ _⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro r hr
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    obtain ⟨hr',hr''⟩ := mem_Icc.mp h1
    refine ⟨r/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr' h2) hd,Nat.div_le_div_right hr''⟩,
      Nat.mul_div_cancel' h2⟩
  · intros; rfl

theorem dotX {a b T : ℕ} (ha : 0 < a) (hb : 0 < b) (h1 : a ∣ T) (h2 : b ∣ T) :
    (∑ r ∈ Icc 1 T, X a r*X b r) = (T:ℝ)*(a.gcd b:ℝ) := by
  have hl := Nat.lcm_pos ha hb
  have hd := Nat.lcm_dvd h1 h2
  have he : (∑ r ∈ Icc 1 T, X a r*X b r) =
      ∑ r ∈ (Icc 1 T).filter (fun r => a.lcm b ∣ r), (a:ℝ)*b := by
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    by_cases h : a ∣ r <;> by_cases k : b ∣ r <;> simp [X,Nat.lcm_dvd_iff,h,k]
  rw [he,multiples hl,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have e : (T/a.lcm b)*(a*b) = T*a.gcd b := by
    rw [← Nat.gcd_mul_lcm a b,mul_comm (a.gcd b),← mul_assoc,Nat.div_mul_cancel hd]
  exact_mod_cast e

theorem half {q b T : ℕ} (hq : 0 < q) (hb : 0 < b) (h1 : q ∣ T) (h2 : b ∣ T) :
    (∑ r ∈ Icc 1 T, c q r*X b r) = (T:ℝ)*(if q ∣ b then v q else 0) := by
  have h (n : ℕ) (hn : 0 < n) : (∑ d ∈ n.divisors, if d ∣ b then v d else 0) =
      (n.gcd b:ℝ) := by
    have hh : n.divisors.filter (fun d => d ∣ b) = (n.gcd b).divisors := by
      ext d
      simp [Nat.mem_divisors,hn.ne', (Nat.gcd_pos_of_pos_left b hn).ne',Nat.dvd_gcd_iff]
    rw [← sum_filter,hh]
    unfold v
    exact_mod_cast Nat.sum_totient _
  simp_rw [expand,sum_mul]
  rw [sum_comm,← invert (fun d => if d ∣ b then v d else 0) (fun a => (a.gcd b:ℝ)) h hq,mul_sum]
  apply sum_congr rfl
  intro a ha
  simp_rw [mul_assoc,← mul_sum]
  rw [dotX (Nat.pos_of_mem_divisors ha) hb ((Nat.dvd_of_mem_divisors ha).trans h1) h2]
  ring

theorem dot {q s T : ℕ} (hq : 0 < q) (hs : 0 < s) (h1 : q ∣ T) (h2 : s ∣ T) :
    (∑ r ∈ Icc 1 T, c q r*c s r) = if q=s then (T:ℝ)*v q else 0 := by
  have h (n : ℕ) (hn : 0 < n) : (∑ d ∈ n.divisors, if q=d then v q else 0) =
      if q ∣ n then v q else 0 := by simp [Nat.mem_divisors,hn.ne']
  have he := invert (fun d => if q=d then v q else 0)
    (fun a => if q ∣ a then v q else 0) h hs
  calc
    _ = (T:ℝ)*(∑ a ∈ s.divisors, m (s/a)*(if q ∣ a then v q else 0)) := by
      simp_rw [expand s, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      simp_rw [mul_left_comm (c q _) (m (s/a)),← mul_sum]
      rw [half hq (Nat.pos_of_mem_divisors ha) h1 ((Nat.dvd_of_mem_divisors ha).trans h2)]
      ring
    _ = _ := by rw [he]; split <;> simp

def Xf (r : ℕ) : ArithmeticFunction ℝ := ⟨fun a => X a r,by simp [X]⟩

theorem mul_c {i j : ℕ} (h : i.Coprime j) (r : ℕ) : c (i*j) r = c i r * c j r := by
  have hx : (Xf r).IsMultiplicative := by
    constructor
    · change X 1 r = 1
      simp [X]
    intro a b hab
    change X (a*b) r = X a r * X b r
    have H : a*b ∣ r ↔ a ∣ r ∧ b ∣ r := ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases ha : a ∣ r <;> by_cases hb : b ∣ r <;> simp [X,H,ha,hb]
  let mf : ArithmeticFunction ℝ := ArithmeticFunction.moebius
  have he (n : ℕ) : (mf*Xf r) n = c n r := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun i j => mf i*Xf r j),expand]
    rfl
  rw [← he,← he,← he]
  exact (ArithmeticFunction.isMultiplicative_moebius.intCast.mul hx).map_mul_of_coprime h

theorem cancel {p j r : ℕ} (hp : p.Prime) (hr : p ∣ r) :
    L (p*j) r = if p ∣ j then 0 else -L j r := by
  by_cases hj : p ∣ j
  · have hs : ¬ Squarefree (p*j) := fun h => hp.not_isUnit (h p (mul_dvd_mul_left p hj))
    simp [L,m, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,hj]
  have hc := hp.coprime_iff_not_dvd.mpr hj
  have h1 : c p r = (p:ℝ)-1 := by
    rw [expand,hp.divisors,sum_insert (by simpa using (Ne.symm hp.ne_one)),sum_singleton]
    simp [X,m,hr,Nat.div_self hp.pos,ArithmeticFunction.moebius_apply_prime hp]
    ring
  have h2 : m (p*j) = -m j := by
    unfold m
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp]
    simp
  have h3 : v (p*j) = ((p:ℝ)-1)*v j := by
    unfold v
    rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
  have hn : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [ite_eq_right hj,L,L,h2,h3,mul_c hc,h1]
  field_simp

def J (R p : ℕ) := (Icc 1 R).filter (fun j => R < p*j ∧ ¬ p ∣ j)

theorem cutoff {p r : ℕ} (R : ℕ) (hp : p.Prime) (hr : p ∣ r) :
    (∑ q ∈ Icc 1 R, L q r) = ∑ j ∈ J R p, L j r := by
  let f := fun j => if p ∣ j then 0 else L j r
  have h : (∑ q ∈ (Icc 1 R).filter (fun q => p ∣ q), L q r) =
      -(∑ j ∈ (Icc 1 R).filter (fun j => p*j ≤ R), f j) := by
    rw [multiples hp.pos]
    have e : (Icc 1 R).filter (fun j => p*j ≤ R) = Icc 1 (R/p) := by
      ext j
      simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hp.pos,mul_comm j p]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left j hp.pos).trans h.2⟩,h.2⟩⟩
    rw [e,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [cancel hp hr]
    unfold f
    split <;> simp
  rw [← sum_filter_add_sum_filter_not (Icc 1 R) (fun q => p ∣ q),h]
  have e : (∑ q ∈ (Icc 1 R).filter (fun q => ¬ p ∣ q), L q r) = ∑ j ∈ Icc 1 R, f j := by
    rw [sum_filter]
    simp [f]
  rw [e,← sum_filter_add_sum_filter_not (Icc 1 R) (fun j => p*j ≤ R) f,← add_assoc,neg_add_cancel,zero_add]
  unfold J f
  simp only [sum_filter,not_le]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem shift {p j : ℕ} (hp : p.Prime) (hj : ¬ p ∣ j) (r : ℕ) : L j (p*r) = L j r := by
  have hc := hp.coprime_iff_not_dvd.mpr hj
  have h : c j (p*r) = c j r := by
    unfold c
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter]
    refine and_congr_right fun hd => ?_
    exact ⟨fun h => (hc.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).dvd_of_dvd_mul_left h,
      fun h => dvd_mul_of_dvd_right h _⟩
  rw [L,L,h]

theorem energy (U : Finset ℕ) (T : ℕ) (G : ℝ) (hU : ∀ q ∈ U, 0 < q ∧ q ∣ T) :
    (∑ r ∈ Icc 1 T, ((∑ q ∈ U, L q r)/G)^2) =
      (T:ℝ)/G^2 * ∑ q ∈ U, (m q)^2 / v q := by
  have hprod (q s : ℕ) (hq : q ∈ U) (hs : s ∈ U) :
      (∑ r ∈ Icc 1 T, L q r * L s r) = if q=s then (T:ℝ)*((m q)^2/v q) else 0 := by
    have e (r : ℕ) : L q r * L s r = (m q*m s/(v q*v s))*(c q r*c s r) := by
      unfold L; ring
    simp_rw [e,← mul_sum]
    rw [dot (hU q hq).1 (hU s hs).1 (hU q hq).2 (hU s hs).2]
    split
    · rename_i e
      subst s
      have hv : 0 < v q := by unfold v; exact_mod_cast Nat.totient_pos.mpr (hU q hq).1
      field_simp
    · ring
  simp_rw [div_pow,← sum_div]
  have hsum : (∑ r ∈ Icc 1 T, (∑ q ∈ U, L q r)^2) = ∑ q ∈ U, (T:ℝ)*((m q)^2/v q) := by
    simp_rw [sq (∑ q ∈ U, L q _),sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_comm]
    exact (sum_congr rfl (fun s hs => hprod q s hq hs)).trans (by simp [hq])
  rw [hsum,← mul_sum]
  ring

end ForcedTail
end

open ForcedTail in
theorem Conjectures.Goldbach.FixedEvenSelbergForcedPrimeTail : (by
  classical
  exact ∀ (R T : ℕ), 0 < R → 0 < T →
    let U := Finset.Icc 1 R
    (∀ d ∈ U, d ∣ T) →
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let φ := fun d : ℕ => (d.totient : ℝ)
    let c := fun q r : ℕ =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ r), (d : ℝ) * μ (q/d)
    let G := ∑ q ∈ U, (μ q)^2 / φ q
    let g := fun r : ℕ => (∑ q ∈ U, μ q * c q r / φ q) / G
    let W := fun r : ℕ => (g r)^2
    let I := Finset.Icc 1 T
    (∀ q ∈ U, ∀ s ∈ U, Squarefree q → Squarefree s →
      (∑ r ∈ I, c q r * c s r) = if q = s then (T : ℝ) * φ q else 0) ∧
    (∑ r ∈ I, W r) = (T : ℝ) / G ∧
    (∀ ℓ ∈ U, Nat.Prime ℓ →
      let J := U.filter (fun j => R < ℓ*j ∧ ¬ ℓ ∣ j)
      (∀ r ∈ I, ℓ ∣ r → g r = (∑ j ∈ J, μ j * c j r / φ j) / G) ∧
      (∑ r ∈ I.filter (fun r => ℓ ∣ r), W r) =
        (T : ℝ) / ((ℓ : ℝ) * G^2) * (∑ j ∈ J, (μ j)^2 / φ j))) := by
  classical
  intro R T _hR _hT U hu μ φ c G g W I
  have hu' (q : ℕ) (hq : q ∈ U) : 0 < q ∧ q ∣ T := ⟨(mem_Icc.mp hq).1,hu q hq⟩
  refine ⟨fun q hq s hs _ _ => dot (hu' q hq).1 (hu' s hs).1 (hu q hq) (hu s hs),?_,?_⟩
  · have h := energy U T G hu'
    change _ = (T:ℝ)/G^2*G at h
    refine h.trans ?_
    by_cases hG : G = 0
    · simp [hG]
    rw [sq,div_mul_eq_div_div,div_mul_cancel₀ _ hG]
  intro p hp hpr J
  have h1 (r : ℕ) (hr : p ∣ r) : g r = (∑ j ∈ J, L j r)/G := by
    exact congrArg (fun x : ℝ => x/G) (cutoff R hpr hr)
  refine ⟨fun r _ hr => h1 r hr,?_⟩
  have hd := hu p hp
  have h2 (j : ℕ) (hj : j ∈ J) : 0 < j ∧ j ∣ T/p := by
    obtain ⟨hmem,_,hne⟩ := mem_filter.mp hj
    have hc := hpr.coprime_iff_not_dvd.mpr hne
    have hjT := hu j hmem
    have hmul : p*j ∣ T := hc.mul_dvd_of_dvd_of_dvd hd hjT
    obtain ⟨k,hk⟩ := hmul
    rw [hk,mul_assoc,Nat.mul_div_cancel_left _ hpr.pos]
    exact ⟨(hu' j hmem).1,dvd_mul_right _ _⟩
  have h3 (i : ℕ) : W (p*i) = ((∑ j ∈ J, L j i)/G)^2 := by
    unfold W
    rw [h1 _ (dvd_mul_right _ _)]
    have eq : (∑ j ∈ J, L j (p*i)) = ∑ j ∈ J, L j i :=
      sum_congr rfl (fun j hj => shift hpr (mem_filter.mp hj).2.2 i)
    rw [eq]
  unfold I
  rw [multiples hpr.pos]
  simp_rw [h3]
  rw [energy J (T/p) G h2,Nat.cast_div hd (by exact_mod_cast hpr.ne_zero : (p:ℝ) ≠ 0)]
  rw [div_mul_eq_div_div (T:ℝ) (p:ℝ) (G^2)]
  <;> rfl
