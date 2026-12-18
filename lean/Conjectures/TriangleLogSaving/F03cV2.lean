import Mathlib
import Conjectures.TriangleLogSaving.F01a
import Conjectures.TriangleLogSaving.F02aV2
import Conjectures.TriangleLogSaving.F02b
import Conjectures.TriangleLogSaving.F03b
import Conjectures.TriangleLogSaving.F03c

/- Use the Ramanujan expansion of the singular series and dyadically
   decompose the denominators. A fourth-power Fourier envelope and the
   unweighted separation bound from F03b give a Cauchy--Schwarz estimate:
   all arithmetic weights go into the *squared* side. F01a then bounds
   that side on average, removing any need for a pointwise totient loss.

   Below the window threshold we retain an extra squared Fourier envelope.
   Above N³ the complete Ramanujan sum bound makes the remainder uniformly
   bounded. The resulting estimates are stronger than the stated ones:
   no iterated logarithm is needed, and the range starts at 1/N. -/

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

def e (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def b (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def C₂ := ∏' p, b p
def S (n : ℕ) : ℝ := if 2 ∣ n then
  2*C₂*(∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) else 0
def a (q : ℕ) : ℝ := if 2 ≤ q ∧ Squarefree q then 1/(Nat.totient q:ℝ)^2 else 0
def res (q : ℕ) := (range q).filter (fun r => Nat.Coprime r q)
def cq (q n : ℕ) := ∑ r ∈ res q, e (-(2*Real.pi*(n:ℝ)*((r:ℝ)/(q:ℝ))))
def F (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*x)
def energy (W : ℝ → ℝ) (θ : ℝ) (f : ℝ → ℂ) :=
  ∫ x in Set.Icc (0:ℝ) 1, W (x/θ) * ‖f x‖^2
def peak (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Icc 1 (2*N), (Φ ((n:ℝ)/(N:ℝ)):ℂ)*e (2*Real.pi*(n:ℝ)*x)
def P (Φ : ℝ → ℝ) (N q r : ℕ) (x : ℝ) := (a q:ℂ)*peak Φ N (x-(r:ℝ)/(q:ℝ))
def index (u v : ℕ) := ((Icc u v) ×ˢ (range v)).filter
  (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)
def block (Φ : ℝ → ℝ) (N u v : ℕ) (x : ℝ) :=
  ∑ p ∈ index u v, P Φ N p.1 p.2 x
def valid (Φ : ℝ → ℝ) :=
  (∀ n : ℕ, ContDiff ℝ n Φ) ∧ (∀ x : ℝ, x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0)
def weight (W : ℝ → ℝ) :=
  Continuous W ∧ (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1)

end FreqBlock
end
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open private TriangleF2.phase TriangleF2.primitive_sum TriangleF2.moebius_indicator TriangleF2.range_multiples from Conjectures.TriangleLogSaving.F02aV2
noncomputable section
namespace FreqBlock

open scoped ComplexConjugate

private def ramFactor (n : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d ∣ n then (d:ℝ) else 0
  map_zero' := by simp

private lemma ramFactor_mult (n : ℕ) : (ramFactor n).IsMultiplicative := by
  refine ⟨by simp [ramFactor],?_⟩
  intro x y h
  have he : x*y ∣ n ↔ x ∣ n ∧ y ∣ n :=
    ⟨fun u => ⟨(dvd_mul_right _ _).trans u,(dvd_mul_left _ _).trans u⟩,
      fun u => Nat.Coprime.mul_dvd_of_dvd_of_dvd h u.1 u.2⟩
  change (if x * y ∣ n then ((x*y:ℕ):ℝ) else 0) =
    (if x ∣ n then (x:ℝ) else 0) * (if y ∣ n then (y:ℝ) else 0)
  simp only [he,Nat.cast_mul]
  by_cases hx : x ∣ n <;> by_cases hy : y ∣ n <;> simp [hx,hy]

private def ramConv (n : ℕ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * ramFactor n

private lemma ramConv_mult (n : ℕ) : (ramConv n).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (ramFactor_mult n)

private lemma ramConv_apply (n q : ℕ) :
    ramConv n q = ∑ d ∈ q.divisors, (μ d : ℝ) * (if q/d ∣ n then ((q/d:ℕ):ℝ) else 0) := by
  rw [ramConv, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => ((μ : ArithmeticFunction ℝ) x) * ramFactor n y)]
  rfl

private lemma ramConv_prime (n p : ℕ) (hp : p.Prime) :
    ramConv n p = (if p ∣ n then (p:ℝ) else 0) - 1 := by
  rw [ramConv_apply,hp.divisors,sum_insert (by simp [hp.ne_one.symm]),sum_singleton]
  simp [moebius_apply_prime hp,Nat.div_self hp.pos,sub_eq_add_neg]

-- The expansion here adapts the divisor interchange from TriangleF2.ramanujan_bound_quotient,
-- in the published F02aV2 module, and retains the exact value before the triangle inequality.
private lemma ram_cq (q n : ℕ) (hq : 0 < q) : cq q n = (ramConv n q:ℂ) := by
  have hexpand :
      (∑ a ∈ (range q).filter (fun a => a.Coprime q), TriangleF2.phase q a n) =
        ∑ d ∈ q.divisors, (μ d : ℂ) * (if (q/d) ∣ n then ((q/d : ℕ) : ℂ) else 0) := by
    calc
      _ = ∑ a ∈ range q, (∑ d ∈ q.divisors.filter (fun d => d ∣ a), (μ d : ℂ)) * TriangleF2.phase q a n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro a ha
        rw [TriangleF2.moebius_indicator q a hq]
        split_ifs <;> simp
      _ = ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ a ∈ (range q).filter (fun a => d ∣ a), TriangleF2.phase q a n := by
        simp only [sum_filter, sum_mul, mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        have hdq := Nat.dvd_of_mem_divisors hd
        have hpos := Nat.pos_of_mem_divisors hd
        have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hpos
        let : NeZero (q/d) := ⟨hdiv.ne'⟩
        rw [TriangleF2.range_multiples q d hpos hdq]
        congr 1
        rw [← TriangleF2.primitive_sum (q/d) n]
        apply sum_congr rfl
        intro b hb
        unfold TriangleF2.phase
        have he : (q : ℂ) = (d : ℂ) * ((q/d : ℕ) : ℂ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdq).symm
        rw [he]
        push_cast
        congr 1
        have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
  have he : (∑ a ∈ (range q).filter (fun a => a.Coprime q), TriangleF2.phase q a n) =
      (ramConv n q:ℂ) := by
    rw [hexpand, ramConv_apply]
    push_cast
    refine sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have hc := congrArg (fun z : ℂ => conj z) he
  rw [map_sum,Complex.conj_ofReal] at hc
  refine Eq.trans ?_ hc
  unfold cq res
  refine sum_congr rfl fun r _ => ?_
  unfold e TriangleF2.phase
  rw [← Complex.exp_conj]
  simp only [map_div₀,map_mul,Complex.conj_I,map_ofNat,Complex.conj_ofReal,map_natCast]
  push_cast
  congr 1
  ring

private def ramPrime (n p : ℕ) : ℝ :=
  if p.Prime then ((if p ∣ n then (p:ℝ) else 0) - 1) / ((p:ℝ)-1)^2 else 0

private def ramWeight (n q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, ramPrime n p else 0

private def phiFun : ArithmeticFunction ℝ where
  toFun q := (q.totient:ℝ)
  map_zero' := by simp

private lemma phi_mult : phiFun.IsMultiplicative := by
  refine ⟨by simp [phiFun],?_⟩
  intro x y h
  change ((x*y).totient:ℝ) = (x.totient:ℝ) * (y.totient:ℝ)
  rw [Nat.totient_mul h,Nat.cast_mul]

private lemma ramWeight_eq (n q : ℕ) (hq : Squarefree q) :
    ramWeight n q = ramConv n q / (q.totient:ℝ)^2 := by
  rw [ramWeight,ite_eq_left hq]
  have he : ∏ p ∈ q.primeFactors, ramPrime n p =
      ∏ p ∈ q.primeFactors, ramConv n p / (phiFun p)^2 := by
    refine prod_congr rfl fun p hp => ?_
    have h := Nat.prime_of_mem_primeFactors hp
    rw [ramPrime, ite_eq_left h, ramConv_prime n p h]
    change _ = _ / (p.totient:ℝ)^2
    rw [Nat.totient_prime h,Nat.cast_sub h.one_le,Nat.cast_one]
  rw [he,prod_div_distrib, prod_pow, phi_mult.prod_primeFactors hq,
    (ramConv_mult n).prod_primeFactors hq]
  rfl

private lemma ram_term (n q : ℕ) :
    (a q:ℂ) * cq q n = ((ramWeight n q - if q = 1 then 1 else 0:ℝ):ℂ) := by
  by_cases hq : Squarefree q
  · have hq0 := Nat.pos_of_ne_zero hq.ne_zero
    rcases (show q = 1 ∨ 2 ≤ q by omega) with rfl | h2
    · simp [a,ramWeight]
    rw [a,ite_eq_left ⟨h2,hq⟩,ram_cq q n hq0,ramWeight_eq n q hq,ite_eq_right (by omega : q ≠ 1)]
    push_cast
    ring
  · have h : q ≠ 1 := by rintro rfl; exact hq squarefree_one
    simp [a,hq,ramWeight,h]

private lemma ram_b_summable : Summable (fun p => ‖b p - 1‖) := by
  refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 4).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => ?_)
  unfold b
  by_cases hp : p.Prime ∧ 2 < p
  · have hp2 : 2 < (p:ℝ) := by exact_mod_cast hp.2
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    rw [ite_eq_left hp, sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_of_nonneg (by positivity)]
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  · rw [ite_eq_right hp,sub_self,norm_zero]
    positivity

private lemma ram_b : Multipliable b ∧ 0 < C₂ := by
  have hbp (p : ℕ) : 0 < b p := by
    unfold b
    split_ifs with h
    · have hp2 : 2 < (p:ℝ) := by exact_mod_cast h.2
      have h1 : 1 < ((p:ℝ)-1)^2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)
    · norm_num
  have he : (fun p => 1 + (b p - 1)) = b := by funext p; ring
  have hn := tprod_one_add_ne_zero_of_summable (f := fun p => b p-1)
    (fun p => by rw [show 1+(b p-1)=b p by ring]; exact (hbp p).ne') ram_b_summable
  have hm := multipliable_one_add_of_summable (f := fun p => b p-1) ram_b_summable
  rw [he] at hn hm
  exact ⟨hm,lt_of_le_of_ne (tprod_nonneg fun p => (hbp p).le) (Ne.symm hn)⟩

private lemma ram_summable (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun p => ‖ramPrime n p‖) := by
  refine ram_b_summable.congr_atTop ?_
  filter_upwards [Filter.eventually_gt_atTop n,Filter.eventually_gt_atTop 2] with p hp hp2
  have hpn : ¬ p ∣ n := fun h => hp.not_ge (Nat.le_of_dvd hn h)
  by_cases h : p.Prime <;> simp [b,ramPrime,h,hp2,hpn,neg_div]

private lemma ram_euler (n : ℕ) (hn : 1 ≤ n) :
    HasProd (fun p => 1 + ramPrime n p) (S n) := by
  let evenPart : ℕ → ℝ := fun p => if p = 2 then (if 2 ∣ n then 2 else 0) else 1
  let correction : ℕ → ℝ := fun p =>
    if p ∈ n.primeFactors ∧ 2 < p then 1 + 1 / ((p:ℝ)-2) else 1
  have hc : HasProd correction
      (∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) := by
    have h := hasProd_prod_of_ne_finset_one (f := correction) (s := n.primeFactors)
      (L := SummationFilter.unconditional ℕ) (fun p hp => by simp only [correction,hp,false_and,ite_false])
    convert h using 1
    refine prod_congr rfl fun p hp => ?_
    simp only [correction,hp,true_and]
  have he : HasProd evenPart (if 2 ∣ n then 2 else 0) := by
    have h := hasProd_prod_of_ne_finset_one (f := evenPart) (s := {2})
      (L := SummationFilter.unconditional ℕ) (fun p hp => by simp only [mem_singleton] at hp; simp [evenPart,hp])
    simpa [evenPart] using h
  have hr : S n = (if 2 ∣ n then (2:ℝ) else 0) * C₂ *
      (∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) := by
    unfold S
    split_ifs <;> simp
  rw [hr]
  refine ((he.mul ram_b.1.hasProd).mul hc).congr_fun ?_
  intro p
  by_cases h2 : p = 2
  · subst p
    by_cases heven : 2 ∣ n <;> norm_num [ramPrime,evenPart,b,correction,heven]
  by_cases hpr : p.Prime
  · have hp2 : 2 < p := lt_of_le_of_ne hpr.two_le (Ne.symm h2)
    by_cases hpn : p ∣ n
    · have hm := Nat.mem_primeFactors.mpr ⟨hpr,hpn,by omega⟩
      have hp : 2 < (p:ℝ) := by exact_mod_cast hp2
      have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
      have h2' : (p:ℝ) - 2 ≠ 0 := by linarith
      simp only [ramPrime,ite_eq_left hpr,ite_eq_left hpn,evenPart,ite_eq_right h2,b,
        ite_eq_left (And.intro hpr hp2),correction,ite_eq_left (And.intro hm hp2)]
      field_simp
      ring
    · simp [ramPrime,hpr,hpn,evenPart,h2,b,hp2,correction,sub_eq_add_neg,neg_div]
  · simp [ramPrime,hpr,evenPart,h2,b,correction]

private lemma ram_hasSum (n : ℕ) (hn : 1 ≤ n) : HasSum (ramWeight n) (S n) := by
  let fn := fun s : Finset ℕ => ∏ p ∈ s, ramPrime n p
  have hs : Summable fn := summable_finsetProd_of_summable_norm (ram_summable n hn)
  have ht : HasSum fn (S n) := by
    have he := (ram_euler n hn).tprod_eq
    rw [tprod_one_add hs] at he
    exact he ▸ hs.hasSum
  let i : Function.support (ramWeight n) → Finset ℕ := fun q => q.val.primeFactors
  have hsq (q : Function.support (ramWeight n)) : Squarefree q.val := by
    by_contra h
    exact q.property (by simp [ramWeight,h])
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact (Nat.prod_primeFactors_of_squarefree (hsq x)).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans
        (Nat.prod_primeFactors_of_squarefree (hsq y)))
  have hr : Function.support fn ⊆ Set.range i := by
    intro s hs'
    have hpr (p : ℕ) (hp : p ∈ s) : p.Prime := by
      by_contra h
      exact (prod_ne_zero_iff.mp (show (∏ p ∈ s, ramPrime n p) ≠ 0 from hs') p hp)
        (by simp [ramPrime,h])
    let q := ∏ p ∈ s, p
    have he : q.primeFactors = s := Nat.primeFactors_prod hpr
    have hq := Nat.squarefree_prod_primeFactors q
    rw [he] at hq
    have hw : ramWeight n q ≠ 0 := by
      rw [ramWeight,ite_eq_left (show Squarefree q from hq),he]
      exact hs'
    exact ⟨⟨q,hw⟩,he⟩
  exact (hasSum_iff_hasSum_of_ne_zero_bij i hi hr
    (fun q => by simp [i,fn,ramWeight,hsq q])).mp ht

theorem ram : Multipliable b ∧ 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
    HasSum (fun q : ℕ => (a q:ℂ)*cq q n) (((S n-1):ℝ):ℂ) := by
  refine ⟨ram_b.1, ram_b.2, ?_⟩
  intro n hn
  have h := (ram_hasSum n hn).sub (hasSum_ite_eq 1 (1:ℝ))
  exact (Complex.hasSum_ofReal.mpr h).congr_fun (ram_term n)

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset Filter
open scoped ComplexConjugate Topology

private def qt (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (q : ℕ) : ℂ :=
  ∑ n ∈ Icc 1 (2*N), (Φ ((n:ℝ)/N):ℂ) * cq q n * e (2*Real.pi*n*x)

private def qv (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (q : ℕ) : ℂ :=
  (a q:ℂ) * qt Φ N x q

private lemma qc_norm (q n : ℕ) (hq : 0 < q) :
    ‖cq q n‖ ≤ ∑ d ∈ q.divisors, if d ∣ n then (d : ℝ) else 0 := by
  have h := TriangleF2.ramanujan_bound q n hq
  rw [← Complex.norm_conj]
  unfold cq res
  rw [map_sum]
  apply le_trans _ h
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [e,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1
  ring

private lemma qt_norm {Φ : ℝ → ℝ} (hΦ : valid Φ) {M : ℝ} (hm : 0 ≤ M)
    (hM : ∀ t, ‖Φ t‖ ≤ M) (N q : ℕ) (hN : 0 < N) (hq : 0 < q) (x : ℝ) :
    ‖qt Φ N x q‖ ≤ 2*M*N*(q.divisors.card:ℝ) := by
  let z := fun n : ℕ => e (2*Real.pi*n*x)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hb := TriangleF2.weighted_bound (fun t => (Φ t:ℂ)) 2 M N q (by norm_num) hm hn
    (by intro t ht;rw [hΦ.2 t (by simp only [Set.mem_Ioo];rcases ht with h|h <;> grind)];simp)
    (fun t => by simpa using hM t) (cq q) z
    (fun n => by simp [z,e,Complex.norm_exp]) (fun n => qc_norm q n hq)
  rw [tsum_eq_sum (s:=Icc 1 (2*N))] at hb
  · exact hb
  · intro n hn'
    have hzero := hΦ.2 ((n:ℝ)/N) (by
      intro h
      have h₁ := (lt_div_iff₀ hn).mp h.1
      have h₂ := (div_lt_iff₀ hn).mp h.2
      rw [one_mul] at h₁
      have hu : n < 2*N := by exact_mod_cast h₂
      have hl : N < n := by exact_mod_cast h₁
      exact hn' (mem_Icc.mpr ⟨by omega,hu.le⟩))
    simp [hzero]

private lemma div_bound (q : ℕ) (hq : 0 < q) : q.divisors.card ≤ 2*q.sqrt := by
  let s := Icc 1 q.sqrt
  have hs : q.divisors ⊆ s ∪ s.image (fun i => q/i) := by
    intro i hi
    have hd := Nat.dvd_of_mem_divisors hi
    have hi0 := Nat.pos_of_mem_divisors hi
    rw [Finset.mem_union]
    by_cases hle : i ≤ q.sqrt
    · exact Or.inl (mem_Icc.mpr ⟨hi0,hle⟩)
    refine Or.inr (mem_image.mpr ⟨q/i,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq hd) hi0,?_⟩,
      Nat.div_div_self hd hq.ne'⟩)
    by_contra! h
    have ht := Nat.sqrt_lt.mp (lt_min (lt_of_not_ge hle) h)
    have hv := Nat.mul_le_mul (min_le_right i (q/i)) (min_le_left i (q/i))
    rw [Nat.div_mul_cancel hd] at hv
    exact ht.not_ge hv
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left (card_image_le (s:=s) (f:=fun i => q/i)) _).trans
  simp [s,Nat.card_Icc,two_mul]

private lemma qv_res (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (q : ℕ) :
    qv Φ N x q = ∑ r ∈ res q, P Φ N q r x := by
  unfold qv qt cq P peak
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s:=res q)]
  apply sum_congr rfl
  intro n _
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_assoc,e,e,e,← Complex.exp_add]
  push_cast
  congr 2
  ring

private lemma qv_block (Φ : ℝ → ℝ) (N R : ℕ) (x : ℝ) (_hR : 1 ≤ R) :
    block Φ N (R+1) (2*R) x = ∑ q ∈ Icc (R+1) (2*R), qv Φ N x q := by
  unfold block index
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  rw [qv_res,← sum_filter]
  apply sum_congr _ (fun r _ => rfl)
  ext r
  simp only [mem_filter,mem_range,res]
  have hz : r.Coprime q → 0 < r := by
    intro h
    by_contra! h'
    have : r = 0 := by omega
    rw [this,Nat.coprime_zero_left] at h
    omega
  grind


private def partialQ (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (K : ℕ) :=
  ∑ q ∈ range (2^K+1), qv Φ N x q

private lemma partial_step (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (K : ℕ) :
    partialQ Φ N x (K+1) - partialQ Φ N x K =
      ∑ q ∈ Icc (2^K+1) (2*2^K), qv Φ N x q := by
  unfold partialQ
  rw [pow_succ',← Finset.sum_Ico_eq_sub _ (by omega : 2^K+1 ≤ 2*2^K+1)]
  congr 1


private lemma partial_block (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) (K : ℕ) :
    partialQ Φ N x K = ∑ j ∈ range K, block Φ N (2^j+1) (2*2^j) x := by
  induction K with
  | zero =>
    simp [partialQ,qv,a,show (2:ℕ) = 1+1 from rfl, sum_range_succ]
  | succ k ih =>
    rw [sum_range_succ,← ih,qv_block _ _ _ _ (pow_pos (by decide : 0 < (2:ℕ)) k),← partial_step]
    abel

private lemma partial_lim
    (hRam : ∀ n : ℕ, 1 ≤ n → HasSum (fun q : ℕ => (a q:ℂ)*cq q n) (((S n-1):ℝ):ℂ))
    (Φ : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    Tendsto (partialQ Φ N x) atTop (𝓝 (F Φ N x)) := by
  have h : HasSum (qv Φ N x) (F Φ N x) := by
    unfold F
    let g := fun (n q : ℕ) => ((Φ ((n:ℝ)/N)):ℂ) * ((a q:ℂ)*cq q n) * e (2*Real.pi*n*x)
    have h' (n : ℕ) (hn : n ∈ Icc 1 (2*N)) :
        HasSum (g n) (((Φ ((n:ℝ)/N) * (S n-1) : ℝ):ℂ) * e (2*Real.pi*n*x)) := by
      rw [Complex.ofReal_mul]
      exact ((hRam n (mem_Icc.mp hn).1).mul_left _).mul_right _
    apply (hasSum_sum h').congr_fun
    intro q
    rw [qv,qt,mul_sum]
    apply sum_congr rfl
    intro n _
    unfold g
    ring
  have hf : Tendsto (fun k : ℕ => 2^k+1) atTop (atTop : Filter ℕ) :=
    tendsto_atTop_mono (f:=fun k : ℕ => (2:ℕ)^k) (fun _ => by omega)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact h.tendsto_sum_nat.comp hf

private lemma a_sum {R : ℕ} (hR : 1 ≤ R) {C : ℝ} (hc : 0 < C)
    (ha : (∑ q ∈ Icc (R+1) (2*R), (a q)^2) ≤ C/(R:ℝ)^3) :
    (∑ q ∈ Icc (R+1) (2*R), |a q|) ≤ Real.sqrt C / R := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have b := sum_mul_sq_le_sq_mul_sq (Icc (R+1) (2*R)) (fun q => |a q|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,sum_const,nsmul_eq_mul,Nat.card_Icc,
    show 2*R+1-(R+1)=R by omega] at b
  have h' := b.trans (mul_le_mul_of_nonneg_right ha hr.le)
  have eq : C/(R:ℝ)^3*R = (Real.sqrt C / R)^2 := by
    rw [div_pow,Real.sq_sqrt hc.le]
    field_simp
  rw [eq] at h'
  exact le_of_sq_le_sq h' (by positivity)

private lemma one_block {Φ : ℝ → ℝ} (hΦ : valid Φ) {M : ℝ} (hm : 0 < M)
    (hM : ∀ t, ‖Φ t‖ ≤ M) {C : ℝ} (hc : 0 < C)
    (ha : ∀ R : ℕ, 1 ≤ R → (∑ q ∈ Icc (R+1) (2*R), (a q)^2) ≤ C/(R:ℝ)^3)
    (N R : ℕ) (hN : 0 < N) (hR : 1 ≤ R) (x : ℝ) :
    ‖∑ q ∈ Icc (R+1) (2*R), qv Φ N x q‖ ≤
      8*M*Real.sqrt C*N/Real.sqrt R := by
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hq (q : ℕ) (hq : q ∈ Icc (R+1) (2*R)) :
      ‖qv Φ N x q‖ ≤ |a q| * (8*M*N*Real.sqrt R) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    have hq0 : 0 < q := by omega
    rw [qv,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (qt_norm hΦ hm.le hM N q hN hq0 x).trans
    have h' : (q.divisors.card:ℝ) ≤ 2*q.sqrt := by exact_mod_cast div_bound q hq0
    have h'' : (q.sqrt:ℝ)^2 ≤ 2*R := by exact_mod_cast (Nat.sqrt_le' q).trans h₂
    have hroot : (q.sqrt:ℝ) ≤ 2*Real.sqrt R := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hr.le]
      linarith
    have hh : (q.divisors.card:ℝ) ≤ 4*Real.sqrt R := by linarith
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*M*N)).trans
    exact le_of_eq (by ring)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum hq).trans
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (a_sum hR hc (ha R hR)) (by positivity)).trans
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hr.le]


private def feeT (A : ℝ) (k : ℕ) := A / Real.sqrt ((2:ℝ)^k)
private lemma feeT_succ (A : ℝ) (ha : 0 ≤ A) (k : ℕ) :
    feeT A (k+1) ≤ 3/4 * feeT A k := by
  unfold feeT
  rw [pow_succ,Real.sqrt_mul (by positivity),div_mul_eq_div_div,
    div_eq_mul_inv _ (Real.sqrt 2),mul_comm]
  have h : 4/3 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [inv_eq_one_div,div_le_iff₀ (by positivity)]
  linarith

theorem tail
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      (∑ q ∈ Finset.Icc (R+1) (2*R), (a q)^2) ≤ C/(R:ℝ)^3)
    (hRam : ∀ n : ℕ, 1 ≤ n → HasSum (fun q : ℕ => (a q:ℂ)*cq q n) (((S n-1):ℝ):ℂ))
    (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N K : ℕ, 3 ≤ N → N^3 ≤ 2^K → ∀ x : ℝ,
      ‖F Φ N x - ∑ j ∈ Finset.range K, block Φ N (2^j+1) (2*2^j) x‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := hA
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(1:ℝ)) (b:=2)).exists_bound_of_continuousOn
    ((hΦ.1 0).continuous.continuousOn)
  let M := max B 1
  have hm : 0 < M := lt_max_of_lt_right zero_lt_one
  have hM (t : ℝ) : ‖Φ t‖ ≤ M := by
    by_cases h : t ∈ Set.Ioo (1:ℝ) 2
    · exact (hB t ⟨h.1.le,h.2.le⟩).trans (le_max_left _ _)
    · rw [hΦ.2 t h,norm_zero];exact hm.le
  let D := 32*M*Real.sqrt C
  have hd : 0 < D := by unfold D;positivity
  refine ⟨D,hd,?_⟩
  intro N K hN hK x
  rw [← partial_block]
  have hstep (k : ℕ) :
      ‖partialQ Φ N x (k+1) - partialQ Φ N x k‖ ≤ feeT (D*N) k - feeT (D*N) (k+1) := by
    rw [partial_step]
    have ha := one_block hΦ hm hM hC hc N (2^k) (by omega)
      (pow_pos (by decide : 0 < (2:ℕ)) _) x
    push_cast at ha
    have hb := feeT_succ (D*N) (by positivity) k
    apply ha.trans
    unfold feeT D at hb ⊢
    linear_combination hb
  have htel (j : ℕ) (hj : K ≤ j) :
      ‖partialQ Φ N x j - partialQ Φ N x K‖ ≤ feeT (D*N) K - feeT (D*N) j := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      apply (norm_sub_le_norm_sub_add_norm_sub _ (partialQ Φ N x j) _).trans
      linarith only [hstep j,ih]
  have hle : feeT (D*N) K ≤ D := by
    have hsq : (N:ℝ)^2 ≤ (2:ℝ)^K := by
      exact_mod_cast (pow_le_pow_right₀ (show 1 ≤ N by omega) (show 2 ≤ 3 by omega)).trans hK
    have hv := (Real.le_sqrt (Nat.cast_nonneg N) (by positivity)).mpr hsq
    unfold feeT
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hv hd.le
  apply le_of_tendsto ((partial_lim hRam Φ N x).sub_const _).norm
  filter_upwards [eventually_ge_atTop K] with j hj
  exact (htel j hj).trans ((sub_le_self _ (by unfold feeT; positivity)).trans hle)
end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open MeasureTheory Finset

private lemma compact_energy {W : ℝ → ℝ} (hw : weight W) {θ : ℝ} (hp : 0 < θ)
    (hu : θ ≤ 1/8) (f : ℝ → ℂ) :
    energy W θ f = ∫ x in Set.Icc θ (2*θ), W (x/θ) * ‖f x‖^2 := by
  have hz (x : ℝ) (hx : x ∉ Set.Icc θ (2*θ)) : W (x/θ) * ‖f x‖ ^2 = 0 := by
    rw [(hw.2 _).1 (by
       intro h
       apply hx
       exact ⟨by linarith [(lt_div_iff₀ hp).mp h.1], ((div_lt_iff₀ hp).mp h.2).le⟩),zero_mul]
  unfold energy
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  apply hz
  intro h
  exact hx ⟨by linarith [h.1],by linarith [h.2]⟩

private lemma energy_cs {W : ℝ → ℝ} (hw : weight W) {θ : ℝ} (hp : 0 < θ)
    (hu : θ ≤ 1/8) (f : ℝ → ℂ) (g : ℕ → ℝ → ℂ) (K : ℕ) (C : ℝ)
    (hf : Continuous f) (hg : ∀ j, Continuous (g j))
    (ht : ∀ x, ‖f x - ∑ j ∈ range K, g j x‖ ≤ C) :
    energy W θ f ≤ 2*C^2*θ + 2*(K:ℝ)*(∑ j ∈ range K, energy W θ (g j)) := by
  let d := fun (j : ℕ) (x : ℝ) => W (x/θ)*‖g j x‖^2
  have hc : Continuous (fun x => W (x/θ)) := hw.1.comp (continuous_id.div_const θ)
  have hdc (j : ℕ) : Continuous (d j) := hc.mul ((hg j).norm.pow 2)
  have hsum : Continuous (fun x => ∑ j ∈ range K, d j x) :=
    continuous_finsetSum _ (fun i _ => hdc i)
  have hmain (x : ℝ) :
      W (x/θ) * ‖f x‖^2 ≤ 2*C^2 + 2*(K:ℝ)*(∑ j ∈ range K, d j x) := by
    let b := ∑ j ∈ range K, g j x
    have hnorm := (norm_sub_le_norm_sub_add_norm_sub (f x) b 0)
    rw [sub_zero,sub_zero] at hnorm
    have hbound := norm_sum_le (range K) (fun j => g j x)
    have hh : ‖f x‖ ≤ C + ∑ j ∈ range K, ‖g j x‖ :=
      hnorm.trans (add_le_add (ht x) hbound)
    have hs := sum_mul_sq_le_sq_mul_sq (range K) (fun _ => (1:ℝ)) (fun j => ‖g j x‖)
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
    have hsq : ‖f x‖ ^ 2 ≤ 2*C^2 + 2*(K:ℝ)*(∑ j ∈ range K, ‖g j x‖^2) := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,hs,
        sq_nonneg (C-∑ j ∈ range K, ‖g j x‖)]
    have hwx := (hw.2 (x/θ)).2
    apply (mul_le_mul_of_nonneg_left hsq hwx.1).trans
    unfold d
    rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_right hwx.2 (sq_nonneg C)]
  rw [compact_energy hw hp hu f]
  have hq : IntegrableOn (fun x => 2*C^2 + 2*(K:ℝ)*(∑ j ∈ range K, d j x))
      (Set.Icc θ (2*θ)) := (continuous_const.add (continuous_const.mul hsum)).integrableOn_Icc
  apply (setIntegral_mono_on (hc.mul (hf.norm.pow 2)).integrableOn_Icc hq
    measurableSet_Icc (fun x _ => hmain x)).trans
  have hi : IntegrableOn (fun x => 2*(K:ℝ)*(∑ j ∈ range K, d j x)) (Set.Icc θ (2*θ)) :=
    (continuous_const.mul hsum).integrableOn_Icc
  rw [integral_add continuous_const.integrableOn_Icc hi,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (by linarith),smul_eq_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => (hdc j).integrableOn_Icc)]
  simp_rw [compact_energy hw hp hu]
  exact le_of_eq (by unfold d; ring)

private lemma high_sum {C θ : ℝ} {N K : ℕ} (hc : 0 < C)
    (hN : 3 ≤ N) (ht : 1/(N:ℝ) ≤ θ) (hu : θ ≤ 1/8)
    (he : K = ⌊3 * Real.logb 2 (N:ℝ)⌋₊+1)
    (g : ℕ → ℝ)
    (hg : ∀ j : ℕ, g j ≤ C * (if 1/(6*θ) ≤ (2:ℝ)^j then
      ((N:ℝ)/((2:ℝ)^j)^2+1)*(θ+1/(N:ℝ)+1/(2:ℝ)^j) else θ)) :
    (K:ℝ) * (∑ j ∈ range K, g j) ≤
      2536*C*Real.log N*((N:ℝ)*θ^3+θ*Real.log N) := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have ht0 : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hl : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hn0).mpr (Real.exp_one_lt_three.le.trans hn)
  have hl0 : 0 < Real.log N := by linarith
  have h₂ := Real.log_two_gt_d9
  have h20 : 0 < Real.log 2 := by linarith
  have hk : (K:ℝ) ≤ 6*Real.log N := by
    rw [he, Real.logb, Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (show 0 ≤ 3 * (Real.log N / Real.log 2) by positivity)
    have hd : Real.log N / Real.log 2 ≤ 5/3 * Real.log N := by
      rw [div_le_iff₀ h20]
      nlinarith
    linarith
  let d := fun j : ℕ =>
    ((N:ℝ)/((2:ℝ)^j)^2+1)*(θ+1/(N:ℝ)+1/(2:ℝ)^j)
  let r := fun j : ℕ => 1/(6*θ) ≤ (2:ℝ)^j
  have hsum : (∑ j ∈ range K, g j) ≤ C * ((∑ j ∈ (range K).filter r, d j) + (K:ℝ)*θ) := by
    rw [show (K:ℝ)*θ = ∑ _ ∈ range K, θ by simp, sum_filter,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => (hg j).trans ?_
    dsimp [r,d]
    split <;> nlinarith
  have hb : (K:ℝ) * (∑ j ∈ (range K).filter r, d j) ≤
      2500*Real.log N*((N:ℝ)*θ^3+θ*Real.log N) := by
    subst K
    exact (Conjectures.TriangleLogSaving.F03c N θ hN ht hu).2
  have hl' : (K:ℝ)^2 * θ ≤ 36*Real.log N*((N:ℝ)*θ^3+θ*Real.log N) := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg K) hk 2) ht0.le,
      show 0 ≤ Real.log N * N * θ^3 by positivity]
  apply (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans
  linear_combination C*hb + C*hl'


theorem final_energy (Φ W : ℝ → ℝ) (hw : weight W)
    (hTail : ∃ C : ℝ, 0 < C ∧ ∀ N K : ℕ, 3 ≤ N → N^3 ≤ 2^K → ∀ x : ℝ,
      ‖F Φ N x - ∑ j ∈ Finset.range K, block Φ N (2^j+1) (2*2^j) x‖ ≤ C)
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ) (θ : ℝ), 3 ≤ N → 1 ≤ R → 1/(N:ℝ) ≤ θ →
      θ ≤ 1/8 → energy W θ (block Φ N (R+1) (2*R)) ≤ C *
        (if 1/(6*θ) ≤ (R:ℝ) then ((N:ℝ)/(R:ℝ)^2+1)*(θ+1/(N:ℝ)+1/(R:ℝ)) else θ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ θ : ℝ, 3 ≤ N → 1/(N:ℝ) ≤ θ → θ ≤ 1/8 →
      energy W θ (F Φ N) ≤ C * Real.log N * ((N:ℝ)*θ^3+θ*Real.log N) := by
  obtain ⟨A,ha,hA⟩ := hTail
  obtain ⟨B,hb,hbnd⟩ := hB
  refine ⟨2*A^2+5072*B,by positivity,?_⟩
  intro N θ hN ht hu
  let K := ⌊3*Real.logb 2 (N:ℝ)⌋₊+1
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have ht0 : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hl : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hn0).mpr (Real.exp_one_lt_three.le.trans hn)
  have hl0 : 0 < Real.log N := by linarith
  have hK : N^3 ≤ 2^K := by
    have he : Real.logb 2 ((N:ℝ)^3) < K := by
      rw [Real.logb_pow]
      unfold K
      push_cast
      exact Nat.lt_floor_add_one _
    have h := (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp he
    rw [Real.rpow_natCast] at h
    exact_mod_cast h.le
  let g := fun j : ℕ => block Φ N (2^j+1) (2*2^j)
  have hc : Continuous (F Φ N) := by unfold F e;fun_prop
  have hc' (j : ℕ) : Continuous (g j) := by unfold g block P peak e;fun_prop
  apply (energy_cs hw ht0 hu _ g K A hc hc' (hA N K hN hK)).trans
  have hs := high_sum hb hN ht hu (K:=K) rfl (fun j => energy W θ (g j)) (by
    intro j
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hbnd N (2^j) θ hN
      (pow_pos (by decide : 0 < (2:ℕ)) _) ht hu)
  have hx : θ ≤ Real.log N*((N:ℝ)*θ^3+θ*Real.log N) := by
    nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n:=2)) ht0.le,
      show 0 ≤ Real.log N*N*θ^3 by positivity]
  linear_combination 2*hs + 2*A^2*hx

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset

def ratio : ArithmeticFunction ℝ := ⟨fun q => if q = 0 then 0
  else (if Squarefree q then 1 else 0)*((q:ℝ)/(Nat.totient q:ℝ))^4*
    (if Nat.Coprime q 1 then 1 else 0), by simp⟩
def delta : ArithmeticFunction ℝ := ratio * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

lemma delta_sum (n : ℕ) : ratio n = ∑ d ∈ n.divisors, delta d := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply,delta,mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta,mul_one]

lemma delta_abs : Summable (fun n : ℕ => |delta n|/(n:ℝ)) := by
  obtain ⟨B,_,hb⟩ := Conjectures.TriangleLogSaving.F01a 1 (by norm_num)
  rw [← summable_nat_add_iff 1]
  have he (n : ℕ) : delta n =
      ∑ d ∈ n.divisors, ratio d*(ArithmeticFunction.moebius (n/d):ℝ) := by
    rw [delta,ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal (fun d e => ratio d*(ArithmeticFunction.moebius e:ℝ))
  have hs := (hb 1 (by decide)).1
  apply hs.congr
  intro n
  rw [he,Real.rpow_one]
  rfl

lemma multiple_count (N d : ℕ) :
    (((Icc 1 N).filter (fun n => d ∈ n.divisors)).card:ℝ) ≤ (N:ℝ)/d := by
  apply le_trans _ Nat.cast_div_le
  norm_cast
  have hb : ((Icc 1 N).filter (fun n => d ∈ n.divisors)).card ≤ (Icc 1 (N/d)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      obtain ⟨hn,hd⟩ := mem_filter.mp hn
      have hn0 := (mem_Icc.mp hn).1
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdn := (Nat.mem_divisors.mp hd).1
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd0).mpr (by
        rw [one_mul];exact Nat.le_of_dvd hn0 hdn),Nat.div_le_div_right (mem_Icc.mp hn).2⟩
    · intro n hn m hm h
      have hn' := (Nat.mem_divisors.mp (mem_filter.mp hn).2).1
      have hm' := (Nat.mem_divisors.mp (mem_filter.mp hm).2).1
      exact (Nat.div_mul_cancel hn').symm.trans ((congrArg (fun z => z*d) h).trans
        (Nat.div_mul_cancel hm'))
  simpa [Nat.card_Icc] using hb

def CA := 1 + ∑' n : ℕ, |delta n|/(n:ℝ)

lemma CA_pos : 0 < CA := by
  unfold CA
  exact add_pos_of_pos_of_nonneg one_pos (tsum_nonneg fun _ => by positivity)

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by
  change 0 ≤ (if n=0 then 0 else (if Squarefree n then 1 else 0)*
    ((n:ℝ)/(Nat.totient n:ℝ))^4*(if Nat.Coprime n 1 then 1 else 0))
  split_ifs <;> positivity

lemma ratio_sum (N : ℕ) : (∑ q ∈ Icc 1 N, ratio q) ≤ N*CA := by
  let J := Icc 1 N
  calc
    _ ≤ ∑ q ∈ J, ∑ d ∈ J, if d ∈ q.divisors then |delta d| else 0 := by
      apply sum_le_sum
      intro q hq
      rw [delta_sum,← sum_filter]
      have he : J.filter (fun d => d ∈ q.divisors) = q.divisors := by
        ext d
        rw [mem_filter]
        refine and_iff_right_of_imp (fun hd => ?_)
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd
          (mem_Icc.mp hq).1 (Nat.mem_divisors.mp hd).1).trans (mem_Icc.mp hq).2⟩
      rw [he]
      exact sum_le_sum fun d _ => le_abs_self _
    _ ≤ ∑ d ∈ J, (N:ℝ)*(|delta d|/(d:ℝ)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro d _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (multiple_count N d) (abs_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (delta_abs.sum_le_tsum J (fun _ _ => by positivity)).trans
        (le_add_of_nonneg_left (by norm_num))

theorem mean_a : ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    (∑ q ∈ Finset.Icc (R+1) (2*R), (a q)^2) ≤ C/(R:ℝ)^3 := by
  refine ⟨2*CA,mul_pos (by norm_num) CA_pos,?_⟩
  intro R hr
  have hp : (0:ℝ) < R := by exact_mod_cast hr
  have hsup : Icc (R+1) (2*R) ⊆ Icc 1 (2*R) := Icc_subset_Icc (by omega) le_rfl
  have hu := (sum_le_sum_of_subset_of_nonneg hsup (fun q _ _ => ratio_nonneg q)).trans
    (ratio_sum (2*R))
  calc
    _ ≤ ∑ q ∈ Icc (R+1) (2*R), ratio q / (R:ℝ)^4 := by
      apply sum_le_sum
      intro q hq
      have h := (mem_Icc.mp hq).1
      have hq0 : q ≠ 0 := by omega
      have hqr : (R:ℝ) ≤ q := by exact_mod_cast (show R ≤ q by omega)
      have hq' : (0:ℝ) < q := by linarith
      refine le_trans ?_ (div_le_div_of_nonneg_left (ratio_nonneg q) (by positivity)
        (pow_le_pow_left₀ (by positivity) hqr 4))
      change a q ^ 2 ≤ (if q=0 then 0 else (if Squarefree q then 1 else 0)*
        ((q:ℝ)/(Nat.totient q:ℝ))^4*(if Nat.Coprime q 1 then 1 else 0))/(q:ℝ)^4
      simp only [a,ite_eq_right hq0,ite_eq_left (show Nat.Coprime q 1 by simp),show 2 ≤ q by omega,true_and,mul_one]
      split
      · have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
        rw [one_mul]
        apply le_of_eq
        field_simp
      · simp
    _ ≤ _ := by
      rw [← sum_div]
      exact (div_le_div_of_nonneg_right hu (by positivity : (0:ℝ) ≤ R^4)).trans_eq
        (by push_cast;field_simp)

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock

def gap (t : ℝ) := min |t| |t+1|
def profile (N t : ℝ) := 1/(1+N*gap t)^2

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := le_min (abs_nonneg _) (abs_nonneg _)
theorem gap_cont : Continuous gap := continuous_id.abs.min (continuous_id.add continuous_const).abs
theorem profile_nonneg (N t : ℝ) : 0 ≤ profile N t := by unfold profile; positivity
theorem profile_cont {N : ℝ} (hn : 0 ≤ N) : Continuous (profile N) :=
  continuous_const.div ((continuous_const.add (continuous_const.mul gap_cont)).pow 2)
    (fun t => pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hn (gap_nonneg t)))))

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory
open scoped FourierTransform SchwartzMap

lemma profile_pos {N : ℝ} (hN : 0 ≤ N) (t : ℝ) : 0 < profile N t := by
  have := gap_nonneg t
  unfold profile
  positivity

lemma decay (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ,
      ‖TriangleP.Φhat (fun t => (Φ t:ℂ)) u‖ ≤ D/(1+|u|)^4 := by
  have hs : HasCompactSupport Φ := by
    apply HasCompactSupport.of_support_subset_isCompact (K:=Set.Icc (1:ℝ) 2) isCompact_Icc
    intro t ht
    exact Set.Ioo_subset_Icc_self (by_contra fun h => ht (hΦ.2 t h))
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => (Φ x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  let f : 𝓢(ℝ, ℂ) := (hs.comp_left (g:=Complex.ofReal) Complex.ofReal_zero).toSchwartzMap hc
  let D := 2^(4:ℕ) * ((Iic ((4,0):ℕ × ℕ)).sup fun m => SchwartzMap.seminorm ℝ m.1 m.2) (𝓕 f)
  refine ⟨1+|D|,by positivity,?_⟩
  intro u
  have he : TriangleP.Φhat (fun t => (Φ t:ℂ)) u = (𝓕 f) u := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    have h : inner ℝ t u = u*t := by simp [inner]
    rw [smul_eq_mul,h,mul_comm (Φ t:ℂ)]
    change _ = _ * (Φ t:ℂ)
    congr 2
    push_cast
    ring
  have hb : (1+‖u‖)^4 * ‖(𝓕 f) u‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜:=ℝ) (m:=(4,0)) (k:=4) (n:=0) le_rfl le_rfl (𝓕 f) u
  rw [he,le_div_iff₀ (by positivity),mul_comm,← Real.norm_eq_abs]
  exact hb.trans ((le_abs_self D).trans (le_add_of_nonneg_left one_pos.le))

lemma gap_grid {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1/4) (m : ℤ) :
    gap t ≤ |(m:ℝ)-t| := by
  rcases lt_trichotomy m 0 with h|he|h
  · have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    refine (min_le_right _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t+1),abs_of_nonpos (by linarith : (m:ℝ)-t ≤ 0)]
    linarith
  · subst m
    simp [gap]
  · have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    refine (min_le_left _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ (m:ℝ)-t),abs_le]
    constructor <;> linarith

lemma lattice_le {t N : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 1/4) (hN : 1 ≤ N) (m : ℤ) :
    (1+N*gap t)*(1+|(m:ℝ)|) ≤ 4*(1+|N*((m:ℝ)-t)|) := by
  have hz : 0 ≤ N := by linarith
  have hb : |t| ≤ 1 := abs_le.mpr ⟨ht,by linarith⟩
  have ha : |(m:ℝ)| ≤ 1+|(m:ℝ)-t| := by
    linarith [abs_sub_abs_le_abs_sub (m:ℝ) t]
  have hd : gap t ≤ 1 := (min_le_left _ _).trans hb
  have hd' := gap_grid ht ht' m
  have hf := gap_nonneg t
  have hm := abs_nonneg ((m:ℝ)-t)
  rw [abs_mul,abs_of_nonneg hz]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ha 1)
    (by positivity : 0 ≤ 1+N*gap t))
  linarith [mul_le_mul_of_nonneg_left hd' hz, mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ N*|(m:ℝ)-t|),le_mul_of_one_le_left hm hN]

def lat (m : ℤ) := 1/(1+|(m:ℝ)|)^4

lemma lat_sum : Summable lat := by
  have hs : Summable (fun n : ℕ => 1/((n+1:ℕ):ℝ)^4) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hs.congr fun n => by simp [lat,add_comm]
  · exact hs.congr fun n => by simp [lat,add_comm]

lemma peak_bound (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ, -1 ≤ t → t ≤ 1/4 →
      ‖peak Φ N t‖ ≤ C*N*(profile N t)^2 := by
  obtain ⟨D,hD,hd⟩ := decay Φ hΦ
  have hlat : 0 < ∑' m, lat m :=
    (show 0 < lat 0 by norm_num [lat]).trans_le
      (lat_sum.le_tsum 0 (fun _ _ => by unfold lat;positivity))
  refine ⟨D*4^4*(∑' m, lat m), by positivity, ?_⟩
  intro N hn t ht ht'
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  let f := fun x => (Φ x:ℂ)
  have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ.1)
  have hz (x : ℝ) (hx : x ≤ 0 ∨ 2 < x) : f x = 0 := by
    unfold f
    rw [hΦ.2 x (by rcases hx with h|h <;> intro hm <;> linarith [hm.1,hm.2]),
      Complex.ofReal_zero]
  obtain ⟨hs,he⟩ := TriangleP.single f 2 (N:ℝ) t (by norm_num) hp hc hz
  have hfin : peak Φ N t = (N:ℂ) * ∑' m : ℤ, TriangleP.Φhat f (N*((m:ℝ)-t)) := by
    push_cast at he
    refine Eq.trans ?_ he
    rw [tsum_eq_sum (s:=Icc 1 (2*N)) ?_]
    · apply sum_congr rfl
      intro n _
      unfold e f
      push_cast
      congr 2
      ring
    · intro n hn'
      have ho : (n:ℝ)/N ≤ 0 ∨ 2 < (n:ℝ)/N := by
        simp only [mem_Icc] at hn'
        by_cases h : n=0
        · simp [h]
        · right
          rw [lt_div_iff₀ hp]
          exact_mod_cast (show 2*N < n by omega)
      rw [hz _ ho,zero_mul]
  rw [hfin,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hp.le).trans ?_
  have hgap := gap_nonneg t
  have hw (m : ℤ) : ‖TriangleP.Φhat f (N*((m:ℝ)-t))‖ ≤
      D*4^4*(profile N t)^2 * lat m := by
    apply (hd _).trans
    have hz := pow_le_pow_left₀ (show 0 ≤ (1+N*gap t)*(1+|(m:ℝ)|) by positivity)
      (lattice_le ht ht' hn' m) 4
    unfold profile lat
    rw [mul_pow,mul_pow] at hz
    field_simp
    nlinarith
  apply (mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hw (lat_sum.mul_left _)) hp.le).trans_eq
  rw [tsum_mul_left]
  ring

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset

def slab (R : ℕ) := index (R+1) (2*R)
def loc (p : ℕ × ℕ) : ℝ := (p.2:ℝ)/p.1

lemma slab_spec {R : ℕ} {p : ℕ × ℕ} (hp : p ∈ slab R) :
    R+1 ≤ p.1 ∧ p.1 ≤ 2*R ∧ 0 < p.2 ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp h1).1
  exact ⟨hl,hu,h2⟩

lemma loc_range {R : ℕ} {p : ℕ × ℕ} (hp : p ∈ slab R) : 0 < loc p ∧ loc p < 1 := by
  obtain ⟨_,_,hr,hq,_⟩ := slab_spec hp
  have hq0 : 0 < (p.1:ℝ) := by exact_mod_cast (hr.trans hq)
  unfold loc
  exact ⟨div_pos (by exact_mod_cast hr) hq0,(div_lt_one hq0).mpr (by exact_mod_cast hq)⟩

lemma loc_inj {R : ℕ} {p q : ℕ × ℕ} (hp : p ∈ slab R) (hq : q ∈ slab R)
    (he : loc p = loc q) : p = q := by
  obtain ⟨h1,_,_,_,hpc⟩ := slab_spec hp
  obtain ⟨h2,_,_,_,hqc⟩ := slab_spec hq
  have hp0 : 0 < p.1 := by omega
  have hq0 : 0 < q.1 := by omega
  have hpe : (p.1:ℝ) ≠ 0 := by positivity
  have hqe : (q.1:ℝ) ≠ 0 := by positivity
  have heq : p.2 * q.1 = q.2 * p.1 := by
    exact_mod_cast (div_eq_div_iff hpe hqe).mp he
  have hf1 : p.1 ∣ q.1 := hpc.symm.dvd_of_dvd_mul_left (by rw [heq];exact dvd_mul_left _ _)
  have hf2 : q.1 ∣ p.1 := hqc.symm.dvd_of_dvd_mul_left (by rw [←heq];exact dvd_mul_left _ _)
  have ht := Nat.dvd_antisymm hf1 hf2
  rw [ht] at heq
  exact Prod.ext ht (Nat.mul_right_cancel hq0 heq)

lemma loc_sep {R : ℕ} {p q : ℕ × ℕ} (hp : p ∈ slab R) (hq : q ∈ slab R)
    (hne : p ≠ q) : 1/(4*(2*(R:ℝ))^2) ≤ |loc p - loc q| := by
  obtain ⟨h1,hp',_⟩ := slab_spec hp
  obtain ⟨h2,hq',_⟩ := slab_spec hq
  have he : loc p ≠ loc q := fun h => hne (loc_inj hp hq h)
  have ht := Conjectures.TriangleLogSaving.F02b (p.2:ℤ) (q.2:ℤ) p.1 q.1 (2*R)
    (by omega) (by omega) hp' hq' (by push_cast;exact he)
  push_cast at ht
  by_cases h : R = 0
  · omega
  refine le_trans ?_ ht
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (2*(R:ℝ))])

lemma incidence (R : ℕ) {N : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (x : ℝ) :
    (∑ p ∈ slab R, 1/(1+N*|x-loc p|)^2) ≤ 4*(1+16*(R:ℝ)^2/N) := by
  let E := (slab R).equivFin.symm
  let Y := fun i => loc (E i)
  let T := 2*(R:ℝ)
  have ht : 2 ≤ T := by unfold T;exact_mod_cast (show 2 ≤ 2*R by omega)
  have ht' : 0 < T := by linarith
  have hsep (i j : Fin (slab R).card) (hne : i ≠ j) : 1/(4*T^2) ≤ |Y i - Y j| := by
    apply loc_sep (E i).property (E j).property
    exact fun h => hne (E.injective (Subtype.ext h))
  have h := (Conjectures.TriangleLogSaving.F03b T N 0 (T^2) 0 0 _ Y
    (fun _ => 1) (fun _ => 0) ht hn le_rfl (sq_nonneg _) le_rfl hsep
    (fun i => ⟨zero_le_one,by rw [div_self (by positivity)]⟩)
    (fun _ => by simp) (fun _ _ => by simp)).1 x
  have hval : (∑ p ∈ slab R, 1/(1+N*|x-loc p|)^2) =
      ∑ i : Fin (slab R).card, 1/(1+N*|Y i-x|)^2 := by
    have hh := E.sum_comp (fun p => 1/(1+N*|x-loc p.val|)^2)
    rw [← sum_attach (slab R) (fun p => 1/(1+N*|x-loc p|)^2)]
    conv_rhs => simp only [Y, abs_sub_comm (loc _)]
    exact hh.symm
  rw [hval]
  apply h.trans_eq
  have he : 4*T^2 = 16*(R:ℝ)^2 := by unfold T;ring
  rw [he]
  field_simp
  linarith

lemma profile_sum (R : ℕ) {N : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (x : ℝ) :
    (∑ p ∈ slab R, profile N (x-loc p)) ≤ 8*(1+16*(R:ℝ)^2/N) := by
  calc
    _ ≤ ∑ p ∈ slab R, (1/(1+N*|x-loc p|)^2 + 1/(1+N*|x+1-loc p|)^2) := by
      apply sum_le_sum
      intro p _
      unfold profile gap
      rw [show x-loc p+1 = x+1-loc p by ring]
      rcases le_total |x-loc p| |x+1-loc p| with h|h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith [incidence R hr hn x,incidence R hr hn (x+1)]

end FreqBlock
end
end

section
open private massBound from Conjectures.TriangleLogSaving.F03b

noncomputable section
namespace FreqBlock
open Finset MeasureTheory

private lemma win_mass (N : ℝ) (hn : 0 < N) :
    (∫ x in Set.Icc (-1:ℝ) 1, profile N x) ≤ 8/N := by
  let k := fun (y x : ℝ) => 1/(1+N*|y-x|)^2
  have hk (y : ℝ) : Continuous (k y) := by unfold k; fun_prop (disch := intro; positivity)
  have hb (y : ℝ) : (∫ x in Set.Icc (-1:ℝ) 1, k y x) ≤ 4/N := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact massBound N (-1) 1 y hn (by norm_num)
  calc
    _ ≤ ∫ x in Set.Icc (-1:ℝ) 1, k 0 x + k (-1) x := by
      apply setIntegral_mono_on (profile_cont hn.le).integrableOn_Icc
        ((hk 0).add (hk (-1))).integrableOn_Icc measurableSet_Icc
      intro x _
      have h : |-1-x| = |x+1| := by rw [show (-1:ℝ)-x = -(x+1) by ring,abs_neg]
      unfold profile gap k
      rw [Pi.add_apply,zero_sub, abs_neg,h]
      rcases le_total |x| |x+1| with h1 | h1
      · rw [min_eq_left h1]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h1]
        exact le_add_of_nonneg_left (by positivity)
    _ = (∫ x in Set.Icc (-1:ℝ) 1, k 0 x) + (∫ x in Set.Icc (-1:ℝ) 1, k (-1) x) :=
      integral_add (hk _).integrableOn_Icc (hk _).integrableOn_Icc
    _ ≤ 4/N+4/N := add_le_add (hb _) (hb _)
    _ = _ := by ring

private def shifted (θ : ℝ) (q r : ℕ) : Set ℝ := Set.Icc (θ-(r:ℝ)/q) (2*θ-(r:ℝ)/q)

private lemma win_count (θ : ℝ) (q : ℕ) (ht : 0 < θ) (hq : 1 ≤ q) (x : ℝ) :
    letI : DecidablePred (fun r => x ∈ shifted θ q r) := Classical.decPred _
    (((range q).filter (fun r => x ∈ shifted θ q r)).card:ℝ) ≤ (q:ℝ)*θ+1 := by
  classical
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  let W := (range q).filter (fun r => x ∈ shifted θ q r)
  change (W.card:ℝ) ≤ _
  rcases W.eq_empty_or_nonempty with h | h
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have hsub : W ⊆ Icc (W.min' h) (W.max' h) := by
    intro i hi
    exact mem_Icc.mpr ⟨W.min'_le i hi,W.le_max' i hi⟩
  have hu : (W.card:ℝ) ≤ ((Icc (W.min' h) (W.max' h)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  have hm : W.min' h ≤ W.max' h := W.min'_le _ (W.max'_mem h)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hu
  have hl : x ∈ shifted θ q (W.min' h) := (mem_filter.mp (W.min'_mem h)).2
  have hr : x ∈ shifted θ q (W.max' h) := (mem_filter.mp (W.max'_mem h)).2
  have hsep : ((W.max' h:ℝ) - W.min' h) / (q:ℝ) ≤ θ := by
    rw [sub_div]
    linarith [hl.1,hr.2]
  linarith [(div_le_iff₀ hq0).mp hsep]

theorem window : ∃ C : ℝ, 0 < C ∧ ∀ (N θ : ℝ) (q : ℕ),
    1 ≤ N → 0 < θ → θ ≤ 1/8 → 1 ≤ q →
    (∑ r ∈ Finset.range q, ∫ x in Set.Icc θ (2*θ), profile N (x-(r:ℝ)/q)) ≤
      C*((q:ℝ)*θ+1)/N := by
  classical
  refine ⟨8, by norm_num, ?_⟩
  intro N θ q hn ht ht' hq
  have hn0 : 0 < N := by linarith
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  let I := Set.Icc (-1:ℝ) 1
  let F := fun (r : ℕ) => (shifted θ q r).indicator (profile N)
  have hi : IntegrableOn (profile N) I := (profile_cont hn0.le).integrableOn_Icc
  have hf (r : ℕ) (_ : r ∈ range q) : IntegrableOn (F r) I := hi.indicator measurableSet_Icc
  have he (r : ℕ) (hr : r ∈ range q) :
      (∫ x in Set.Icc θ (2*θ), profile N (x-(r:ℝ)/q)) = (∫ x in I, F r x) := by
    have hrq : (r:ℝ) / (q:ℝ) ≤ 1 :=
      (div_le_one hq0).mpr (by exact_mod_cast (mem_range.mp hr).le)
    have hr0 : 0 ≤ (r:ℝ) / (q:ℝ) := by positivity
    have hsub : shifted θ q r ⊆ I := by
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    unfold F
    rw [setIntegral_indicator (show MeasurableSet (shifted θ q r) from measurableSet_Icc),
      Set.inter_eq_right.mpr hsub,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show θ ≤ 2*θ by linarith),
      intervalIntegral.integral_comp_sub_right (profile N),
      intervalIntegral.integral_of_le (by linarith : θ-(r:ℝ)/q ≤ 2*θ-(r:ℝ)/q)]
    exact integral_Icc_eq_integral_Ioc.symm
  calc
    _ = ∑ r ∈ range q, ∫ x in I, F r x := sum_congr rfl he
    _ = ∫ x in I, ∑ r ∈ range q, F r x := (integral_finsetSum _ hf).symm
    _ ≤ ∫ x in I, ((q:ℝ)*θ+1)*profile N x := by
      apply setIntegral_mono_on (integrable_finsetSum _ hf) (hi.const_mul _) measurableSet_Icc
      intro x _
      have hc := win_count θ q ht hq x
      let _ : DecidablePred (fun r => x ∈ shifted θ q r) := Classical.decPred _
      have hsum : (∑ r ∈ range q, F r x) =
          ∑ _r ∈ (range q).filter (fun r => x ∈ shifted θ q r), profile N x := by
        rw [sum_filter]
        refine sum_congr rfl fun r _ => ?_
        by_cases h : x ∈ shifted θ q r
        · rw [ite_eq_left h]
          exact Set.indicator_of_mem h _
        · rw [ite_eq_right h]
          exact Set.indicator_of_notMem h _
      rw [hsum,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (profile_nonneg N x)
    _ = ((q:ℝ)*θ+1) * (∫ x in I, profile N x) := integral_const_mul _ _
    _ ≤ ((q:ℝ)*θ+1) * (8/N) := mul_le_mul_of_nonneg_left (win_mass N hn0) (by positivity)
    _ = _ := by ring

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open Finset MeasureTheory

def pen (R N θ : ℝ) := if 1/(6*θ) ≤ R then 1 else (6*R/N)^2
def cost (R : ℕ) (N x : ℝ) :=
  ∑ p ∈ slab R, (a p.1)^2 * profile N (x-loc p)

lemma cost_nn (R : ℕ) (N x : ℝ) : 0 ≤ cost R N x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (profile_nonneg _ _)

lemma prof_ct {N : ℝ} (hn : 0 ≤ N) (y : ℝ) :
    Continuous (fun x : ℝ => profile N (x-y)) :=
  (profile_cont hn).comp (continuous_id.sub continuous_const)

lemma cost_ct (R : ℕ) {N : ℝ} (hn : 0 ≤ N) : Continuous (cost R N) := by
  apply continuous_finsetSum
  intro p _
  exact continuous_const.mul (prof_ct hn _)

lemma pen_nn (R N θ : ℝ) : 0 ≤ pen R N θ := by unfold pen; split <;> positivity

lemma loc_edge {R : ℕ} {p : ℕ × ℕ} (hp : p ∈ slab R) :
    1/(2*(R:ℝ)) ≤ loc p ∧ loc p + 1/(2*(R:ℝ)) ≤ 1 := by
  obtain ⟨_,hu,hl,ht,_⟩ := slab_spec hp
  have hq : (0:ℝ) < p.1 := by exact_mod_cast (hl.trans ht)
  have hh : 1/(2*(R:ℝ)) ≤ 1/(p.1:ℝ) :=
    one_div_le_one_div_of_le hq (by exact_mod_cast hu)
  unfold loc
  constructor
  · exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast hl) hq.le)
  · apply (add_le_add le_rfl hh).trans
    rw [← add_div,div_le_iff₀ hq,one_mul]
    exact_mod_cast ht

lemma profile_pen {R : ℕ} {p : ℕ × ℕ} (hp : p ∈ slab R)
    {N θ x : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (ht : 0 < θ) (hx : x ∈ Set.Icc θ (2*θ)) :
    profile N (x-loc p) ≤ pen R N θ := by
  have hz := gap_nonneg (x-loc p)
  have hp' : 0 < (R:ℝ) := by exact_mod_cast hr
  unfold profile pen
  split
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  · next h =>
    have h1 : θ < 1/(6*(R:ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h' := (lt_div_iff₀ (by positivity : 0 < 6*θ)).mp (lt_of_not_ge h)
      linarith
    have h2 : 1/(2*(R:ℝ)) = 3*(1/(6*(R:ℝ))) := by field_simp; norm_num
    obtain ⟨ha,hb⟩ := loc_edge hp
    have hd : 1/(6*(R:ℝ)) ≤ gap (x-loc p) := by
      unfold gap
      exact le_min (by linarith [neg_le_abs (x-loc p),hx.2])
        (by linarith [le_abs_self (x-loc p+1),hx.1])
    have ht' : N/(6*(R:ℝ)) ≤ 1+N*gap (x-loc p) := by
      rw [← mul_one_div]
      linarith [mul_le_mul_of_nonneg_left hd hn.le]
    have hdiv : 1/(1+N*gap (x-loc p)) ≤ 6*(R:ℝ)/N := by
      rw [one_div,← inv_div N (6*(R:ℝ))]
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr ht'
    simpa only [div_pow,one_pow] using (pow_le_pow_left₀ (by positivity) hdiv 2)

lemma weighted_cauchy {ι : Type} (s : Finset ι) (d w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, d i * w i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, (d i)^2*w i := by
  have he (i : ι) : Real.sqrt (w i)*(d i*Real.sqrt (w i)) = d i*w i := by
    rw [mul_left_comm,Real.mul_self_sqrt (hw i)]
  have hs := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => d i*Real.sqrt (w i))
  simp only [he,mul_pow,Real.sq_sqrt (hw _)] at hs
  exact hs

lemma coeff_nn (q : ℕ) : 0 ≤ a q := by unfold a; split <;> positivity

theorem point_cost (Φ : ℝ → ℝ) (hΦ : valid Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ) (θ x : ℝ),
    1 ≤ N → 1 ≤ R → 0 < θ → θ ≤ 1/8 → x ∈ Set.Icc θ (2*θ) →
    ‖block Φ N (R+1) (2*R) x‖^2 ≤
     (C*(N:ℝ)*pen R N θ)^2 * (8*(1+16*(R:ℝ)^2/N))*cost R N x := by
  obtain ⟨C,hC,hp⟩ := peak_bound Φ hΦ
  refine ⟨C,hC,?_⟩
  intro N R θ x hn hr ht hu hx
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let w := fun p => profile N (x-loc p)
  let d := fun p : ℕ × ℕ => a p.1
  have hpoint (p : ℕ × ℕ) (hp' : p ∈ slab R) :
      ‖P Φ N p.1 p.2 x‖ ≤ C*N*pen R N θ * (d p * w p) := by
    obtain ⟨h1,h2⟩ := loc_range hp'
    have hx1 := hx.1
    have hx2 := hx.2
    have hb := hp N hn (x-loc p) (by linarith) (by linarith)
    have hw := profile_pen hp' hr hn' ht hx
    rw [P,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coeff_nn _)]
    apply (mul_le_mul_of_nonneg_left hb (coeff_nn _)).trans
    change d p * (C*N*(w p)^2) ≤ _
    have hd : 0 ≤ d p := coeff_nn _
    have hw' : 0 ≤ w p := profile_nonneg _ _
    convert mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*N*d p*w p) using 1
    · change _ = _ * w p
      ring
    · ring
  have hlin : ‖block Φ N (R+1) (2*R) x‖ ≤ C*N*pen R N θ *
      (∑ p ∈ slab R, d p * w p) := by
    rw [mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hpoint)
  apply (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans
  rw [mul_pow (C*N*pen R N θ),mul_assoc ((C*N*pen R N θ)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (weighted_cauchy (slab R) d w (fun _ => profile_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_right (profile_sum R hr hn' x) (cost_nn R N x))

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock
open MeasureTheory Finset

lemma slab_sum {R : ℕ} (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ slab R, f p) ≤ ∑ q ∈ Icc (R+1) (2*R), ∑ r ∈ range q, f (q,r) := by
  unfold slab index
  rw [sum_filter,sum_product]
  apply sum_le_sum
  intro q _
  let T := (range (2*R)).filter (fun r => 0 < r ∧ r < q ∧ r.Coprime q)
  have ht : T ⊆ range q := fun r hr => mem_range.mpr (mem_filter.mp hr).2.2.1
  change (∑ r ∈ range (2*R), if 0 < r ∧ r < q ∧ r.Coprime q then f (q,r) else 0) ≤ _
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg ht (fun r _ _ => hf _)

lemma cost_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N θ : ℝ) (R : ℕ),
    1 ≤ N → 1 ≤ R → 0 < θ → θ ≤ 1/8 →
    (∫ x in Set.Icc θ (2*θ), cost R N x) ≤ C*(2*R*θ+1)/(N*(R:ℝ)^3) := by
  obtain ⟨B,hB,hb⟩ := window
  obtain ⟨M,hM,hm⟩ := mean_a
  refine ⟨B*M,by positivity,?_⟩
  intro N θ R hn hr ht hu
  have hn' : 0 ≤ N := by linarith
  let I := Set.Icc θ (2*θ)
  let f (p : ℕ × ℕ) := ∫ x in I, (a p.1)^2 * profile N (x-loc p)
  have hf (p : ℕ × ℕ) : 0 ≤ f p := integral_nonneg (fun _ => mul_nonneg
    (sq_nonneg _) (profile_nonneg _ _))
  have he : (∫ x in I, cost R N x) = ∑ p ∈ slab R, f p := by
    unfold cost f
    exact integral_finsetSum _ (fun p _ => (continuous_const.mul
      (prof_ct hn' (loc p))).integrableOn_Icc)
  rw [he]
  apply (slab_sum f hf).trans
  calc
    _ ≤ ∑ q ∈ Icc (R+1) (2*R), (a q)^2*(B*(2*R*θ+1)/N) := by
      apply sum_le_sum
      intro q hq
      have h := mem_Icc.mp hq
      unfold f loc
      simp only [integral_const_mul, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply (hb N θ q hn ht hu (by omega)).trans
      have hle : (q:ℝ) ≤ 2*R := by exact_mod_cast h.2
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hle ht.le) le_rfl)
          hB.le) hn'
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hm R hr)
        (show 0 ≤ B*(2*R*θ+1)/N by positivity)).trans_eq (by ring)

lemma windowed {θ : ℝ} {W : ℝ → ℝ} (hw : weight W) (ht : 0 < θ) (hu : θ ≤ 1/8)
    (f : ℝ → ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc θ (2*θ), ‖f x‖^2 ≤ g x) :
    energy W θ f ≤ ∫ x in Set.Icc θ (2*θ), g x := by
  have hzero (x : ℝ) (hx : x ∉ Set.Icc θ (2*θ)) : W (x/θ) * ‖f x‖^2 = 0 := by
    have hw' : x/θ ∉ Set.Ioo (1:ℝ) 2 := by
      intro h'
      have hl := (lt_div_iff₀ ht).mp h'.1
      have hh := (div_lt_iff₀ ht).mp h'.2
      exact hx ⟨by linarith,hh.le⟩
    rw [(hw.2 _).1 hw',zero_mul]
  have hsub : Set.Icc θ (2*θ) ⊆ Set.Icc (0:ℝ) 1 :=
    Set.Icc_subset_Icc ht.le (by linarith)
  rw [energy,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      hzero x (fun hm => hx (hsub hm))),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => mul_nonneg
    (hw.2 _).2.1 (sq_nonneg _))) hg.integrableOn_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (mul_le_of_le_one_left (sq_nonneg _) (hw.2 _).2.2).trans (h x hx)

def shape (R N θ : ℝ) := (N/R^2+1)*(θ+1/N+1/R)

theorem energy_rough (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ) (θ : ℝ), 1 ≤ N → 1 ≤ R → 0 < θ → θ ≤ 1/8 →
       energy W θ (block Φ N (R+1) (2*R)) ≤ C * (pen R N θ)^2 * shape R N θ := by
  obtain ⟨A,hA,ha⟩ := point_cost Φ hΦ
  obtain ⟨B,hB,hb⟩ := cost_bound
  refine ⟨256*A^2*B,by positivity,?_⟩
  intro N R θ hn hr ht hu
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hr0 : (0:ℝ) < R := by exact_mod_cast hr
  let K := (A*(N:ℝ)*pen R N θ)^2 * (8*(1+16*(R:ℝ)^2/N))
  have hK : 0 ≤ K := by unfold K; positivity
  apply (windowed hw ht hu _ (fun x => K*cost R N x)
    (continuous_const.mul (cost_ct R hn0.le)) (fun x hx => ha N R θ x hn hr ht hu hx)).trans
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (hb N θ R hn' hr ht hu) hK).trans
  have h₁ : (N:ℝ)/(R:ℝ)^2+16 ≤ 16*((N:ℝ)/(R:ℝ)^2+1) := by
    linarith [show 0 ≤ (N:ℝ)/(R:ℝ)^2 by positivity]
  have h₂ : 2*θ+1/(R:ℝ) ≤ 2*(θ+1/N+1/R) := by
    linarith [show (0:ℝ) < 1/N by positivity,show (0:ℝ) < 1/R by positivity]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 8*A^2*B*(pen R N θ)^2)
  unfold K shape
  convert h₄ using 1
  · field_simp
  · ring

end FreqBlock
end
end

section
noncomputable section
namespace FreqBlock

lemma shape_pos {R N θ : ℝ} (hr : 0 < R) (hn : 0 < N) (ht : 0 < θ) :
    0 < shape R N θ := by unfold shape; positivity

lemma pen_edge {R N θ : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (ht : 1/N ≤ θ)
    (h : R < 1/(6*θ)) : 6*R ≤ N ∧ θ ≤ 1/(6*R) ∧ R ≤ N := by
  have ht0 : 0 < θ := (one_div_pos.mpr hn).trans_le ht
  have hr0 : 0 < R := by linarith
  have h₀ := (lt_div_iff₀ (by positivity : 0 < 6*θ)).mp h
  have h₁ : θ ≤ 1/(6*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h₂ := (one_div_le_one_div hn (by positivity : 0 < 6*R)).mp (ht.trans h₁)
  exact ⟨h₂,h₁,by linarith⟩

lemma pen_le {R N θ : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (ht : 1/N ≤ θ) : pen R N θ ≤ 1 := by
  unfold pen
  split
  · exact le_rfl
  · next h =>
    have hh := (pen_edge hr hn ht (lt_of_not_ge h)).1
    exact pow_le_one₀ (by positivity) ((div_le_one hn).mpr hh)

lemma shape_small {R N θ : ℝ} (hr : 1 ≤ R) (hn : 0 < N) (ht : 1/N ≤ θ)
    (h : R < 1/(6*θ)) : pen R N θ ^ 2 * shape R N θ ≤ 5184 * θ := by
  have ht0 : 0 < θ := (one_div_pos.mpr hn).trans_le ht
  have hr0 : 0 < R := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := pen_edge hr hn ht h
  have ha : N/R^2+1 ≤ 2*N/R := by
    have ha₁ : N/R^2 ≤ N/R := div_le_div_of_nonneg_left hn.le hr0 (by nlinarith)
    have ha₂ : 1 ≤ N/R := (one_le_div hr0).mpr h₃
    rw [mul_div_assoc]
    linarith
  have hb : θ+1/N+1/R ≤ 2/R := by
    have hb₁ : 1/R = 6*(1/(6*R)) := by field_simp
    rw [show 2/R = 2*(1/R) by ring]
    linarith
  unfold shape pen
  rw [ite_eq_right (not_le.mpr h)]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul ha hb (by positivity) (by positivity))
    (sq_nonneg _)).trans
  calc
    _ = 5184*(R/N)^2*(1/N) := by field_simp; ring
    _ ≤ 5184*1*θ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀
        (by positivity) ((div_le_one hn).mpr h₃)) (by norm_num)) ht (by positivity) (by norm_num)
    _ = _ := by ring

theorem energy_inputs (Φ W : ℝ → ℝ) (hΦ : valid Φ) (hw : weight W) :
    (∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ) (θ : ℝ), 3 ≤ N → 1 ≤ R → 1/(N:ℝ) ≤ θ → θ ≤ 1/8 →
      energy W θ (block Φ N (R+1) (2*R)) ≤ C * shape R N θ) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ) (θ : ℝ), 3 ≤ N → 1 ≤ R → 1/(N:ℝ) ≤ θ → θ ≤ 1/8 →
      energy W θ (block Φ N (R+1) (2*R)) ≤ C *
        (if 1/(6*θ) ≤ (R:ℝ) then shape R N θ else θ)) := by
  obtain ⟨C,hC,hc⟩ := energy_rough Φ W hΦ hw
  have he (N R : ℕ) (θ : ℝ) (hn : 3 ≤ N) (hr : 1 ≤ R) (ht : 1/(N:ℝ) ≤ θ) (hu : θ ≤ 1/8) :
      energy W θ (block Φ N (R+1) (2*R)) ≤ C * shape R N θ := by
    have hn0 : 0 < (N:ℝ) := by positivity
    have hθ : 0 < θ := lt_of_lt_of_le (by positivity) ht
    apply (hc N R θ (by omega) hr hθ hu).trans
    have hp := pen_le (R:=(R:ℝ)) (by exact_mod_cast hr) hn0 ht
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le
      (pow_le_one₀ (pen_nn _ _ _) hp)) (shape_pos (by positivity) hn0 hθ).le
  refine ⟨⟨C,hC,he⟩,⟨C*5184,by positivity,?_⟩⟩
  intro N R θ hn hr ht hu
  have hn0 : 0 < (N:ℝ) := by positivity
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) ht
  split
  · exact (he N R θ hn hr ht hu).trans (mul_le_mul_of_nonneg_right (by linarith)
      (shape_pos (by positivity) hn0 hθ).le)
  · next h =>
    apply (hc N R θ (by omega) hr hθ hu).trans
    rw [mul_assoc,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (shape_small (by exact_mod_cast hr) hn0 ht
      (lt_of_not_ge h)) hC.le

end FreqBlock
end
end

open FreqBlock in
theorem Conjectures.TriangleLogSaving.F03cV2 :
∀ Φ W : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) → (∀ n : ℕ, ContDiff ℝ n W) →
 (∀ x : ℝ, (x ∉ Set.Ioo (1:ℝ) 2 → Φ x = 0) ∧
  (x ∉ Set.Ioo (1:ℝ) 2 → W x = 0) ∧ 0 ≤ W x ∧ W x ≤ 1) →
 (∃ x, Φ x ≠ 0) → (∃ x, 0 < W x) →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let b : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
let C₂ : ℝ := ∏' p, b p
let S : ℕ → ℝ := fun n => if 2 ∣ n then
 2*C₂*(∏ p ∈ n.primeFactors, if 2 < p then 1+1/((p:ℝ)-2) else 1) else 0
let I := Set.Icc (0:ℝ) 1
let w : ℝ → ℝ → ℝ := fun θ x => W (x/θ)
let F : ℕ → ℝ → ℂ := fun N x =>
 ∑ n ∈ Finset.Icc 1 (2*N), ((Φ ((n:ℝ)/(N:ℝ))*(S n-1):ℝ):ℂ)*e (2*Real.pi*(n:ℝ)*x)
let energy : ℝ → (ℝ → ℂ) → ℝ := fun θ f => ∫ x in I, w θ x * ‖f x‖^2
Multipliable b ∧ 0 < C₂ ∧
let a : ℕ → ℝ := fun q => if 2 ≤ q ∧ Squarefree q then 1/(Nat.totient q:ℝ)^2 else 0
let P : ℕ → ℕ → ℕ → ℝ → ℂ := fun N q r x =>
 (a q:ℂ)*∑ n ∈ Finset.Icc 1 (2*N),
  (Φ ((n:ℝ)/(N:ℝ)):ℂ)*e (2*Real.pi*(n:ℝ)*(x-(r:ℝ)/(q:ℝ)))
let index : ℕ → ℕ → Finset (ℕ × ℕ) := fun u v =>
 ((Finset.Icc u v) ×ˢ (Finset.range v)).filter
 (fun p => 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)
let block : ℕ → ℕ → ℕ → ℝ → ℂ := fun N u v x =>
 ∑ p ∈ index u v, P N p.1 p.2 x
∀ c : ℝ, 0 < c → c < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (θ : ℝ),
 3 ≤ N → (N:ℝ)^(-1+c) ≤ θ → θ ≤ 1/8 →
 (∀ R : ℕ, 2 ≤ R →
  energy θ (block N (R+1) (2*R)) ≤ C*Real.log (Real.log (4*(R:ℝ)))^2*
    ((N:ℝ)/(R:ℝ)^2+1)*(θ+1/(N:ℝ)+1/(R:ℝ))) ∧
 energy θ (F N) ≤ C*Real.log N*Real.log (Real.log N)^2*((N:ℝ)*θ^3+θ*Real.log N) := by
  intro Φ W hs hw hz _ _
  have hΦ : valid Φ := ⟨hs, fun t => (hz t).1⟩
  have hW : weight W := ⟨(hw 0).continuous, fun t => (hz t).2⟩
  obtain ⟨hb,hC,hRam⟩ := ram
  refine ⟨hb,hC,?_⟩
  dsimp only
  intro c hc _
  obtain ⟨⟨A,hA,hB⟩,hrough⟩ := energy_inputs Φ W hΦ hW
  obtain ⟨B,hB',hfin⟩ := final_energy Φ W hW (tail mean_a hRam Φ hΦ) hrough
  let z := Real.log (Real.log 3)
  have hz' : 0 < z := Real.log_pos ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (by linarith [Real.exp_one_lt_d9]))
  let C := (A+B)/z^2
  have hcp : 0 < C := by unfold C; positivity
  have hbound (u : ℝ) (hu : 3 ≤ u) : A+B ≤ C * Real.log (Real.log u)^2 := by
    have hu' : z ≤ Real.log (Real.log u) :=
      Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hu)
    have he : A+B = C * z^2 := by unfold C;field_simp
    exact he.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'.le hu' 2) hcp.le)
  refine ⟨C,hcp,?_⟩
  intro N θ hN ht hθ
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := by linarith
  have htn : 1/(N:ℝ) ≤ θ := by
    apply le_trans _ ht
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have htp : 0 < θ := lt_of_lt_of_le (by positivity) htn
  constructor
  · intro R hr
    have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
    refine (hB N R θ hN (by omega) htn hθ).trans ?_
    have hi := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hB'.le).trans
      (hbound (4*R) (by linarith))) (shape_pos (by linarith : (0:ℝ) < R) hn0 htp).le
    simpa only [shape, mul_assoc] using hi
  · apply (hfin N θ hN htn hθ).trans
    have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
    have hb' : B ≤ C * Real.log (Real.log N)^2 :=
      (le_add_of_nonneg_left hA.le).trans (hbound N hn)
    have hh := mul_le_mul_of_nonneg_right hb' hl
    rw [mul_right_comm C] at hh
    exact mul_le_mul_of_nonneg_right hh (by positivity)
