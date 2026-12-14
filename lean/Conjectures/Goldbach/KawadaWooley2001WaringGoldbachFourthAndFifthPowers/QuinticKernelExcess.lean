import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanMinor
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticCompletion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicStationary
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.CubicWeyl
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticMordellCRT
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanShift
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPruning

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLocal
open Finset Polynomial AnalyticNumberTheory.ExponentialSums QuinticVaughanMinor
open QuarticCompletion (linearPhase_integer)

def phase {q : ℕ} [NeZero q] (a h : ℤ) (x : ZMod q) : ℂ :=
  ZMod.stdAddChar ((a:ZMod q)*((x+(h:ZMod q))^5-x^5))
def coeff {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) := ZMod.dft (phase a h) b

theorem phase_integer {q : ℕ} [NeZero q] (a h : ℤ) (n : ℕ) :
    phase (q := q) a h n=e (shiftPhase ((a:ℝ)/q) h n) := by
  rw [phase,show (a:ZMod q)*(((n:ZMod q)+(h:ZMod q))^5-(n:ZMod q)^5) =
    ((a*(((n:ℤ)+h)^5-(n:ℤ)^5):ℤ):ZMod q) by simp,
    ZMod.stdAddChar_coe]
  unfold e shiftPhase
  push_cast
  congr 1
  ring

private theorem summand {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (-((n:ZMod q)*b)) • phase (q := q) a h n =
      e (shiftPhase ((a:ℝ)/q) h n+((-b).val:ℝ)/q*n) := by
  rw [show -((n:ZMod q)*b)=(-b)*(n:ZMod q) by ring,
    linearPhase_integer,phase_integer,smul_eq_mul,e_add,mul_comm]

private def shiftPoly (θ h t : ℝ) : ℝ[X] :=
  C (5*θ*h)*X^4 + C (10*θ*h^2)*X^3 + C (10*θ*h^3)*X^2 +
    C (5*θ*h^4+t)*X + C (θ*h^5)

private theorem shiftPoly_eval (θ t : ℝ) (h : ℤ) (x : ℝ) :
    (shiftPoly θ h t).eval x = shiftPhase θ h x+t*x := by simp [shiftPoly,shiftPhase];ring

private theorem shiftPoly_degree (θ h t : ℝ) : (shiftPoly θ h t).natDegree ≤ 4 := by
  unfold shiftPoly
  compute_degree

private theorem shiftPoly_coeff (θ h t : ℝ) : (shiftPoly θ h t).coeff 4 = 5*θ*h := by
  norm_num only [shiftPoly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ite_false,ite_true,
    Nat.reduceEqDiff,mul_one,mul_zero,add_zero]

private theorem sum_over_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ range q, f n := by
  symm
  apply sum_bij (s := range q) (fun (n : ℕ) _ => (n:ZMod q)) (fun _ _ => mem_univ _)
  · intro n hn m hm he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),ZMod.val_natCast_of_lt (mem_range.mp hm)] using congrArg ZMod.val he
  · exact fun z _ => ⟨z.val,mem_range.mpr z.val_lt,by simp⟩
  · exact fun _ _ => rfl

private theorem sum_over_interval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ Ioc 0 q, f n := by
  rw [sum_over_range]
  have hs := Finset.sum_range_succ (fun n : ℕ => f (n:ZMod q)) q
  rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le q)] at hs
  simp only [Nat.cast_zero, ZMod.natCast_self] at hs
  linear_combination -hs

private theorem complete_as_weyl {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) :
    coeff a h b=∑ n ∈ Ioc 0 q,e ((shiftPoly ((a:ℝ)/q) h (((-b).val:ℝ)/q)).eval n) := by
  rw [coeff,ZMod.dft_apply,sum_over_interval]
  apply sum_congr rfl
  intro n _
  rw [shiftPoly_eval]
  exact summand _ _ _ _

/-- Weyl bound for every twisted complete shifted quartic, in terms of the reduced denominator
of its leading coefficient. -/
theorem coefficient_reduced {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q) (u : ℤ) (d : ℕ),
      0 < d → u.natAbs.Coprime d → 5*((a:ℝ)/q)*h = (u:ℝ)/d →
      ‖coeff a h b‖ ≤ C*(q:ℝ)^(1+ε)*
        ((d:ℝ)⁻¹ + (q:ℝ)⁻¹ + (d:ℝ)*(q:ℝ)^(-(4:ℝ)))^(1/8:ℝ) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k := 4) (by decide) hε
  refine ⟨C,hC,?_⟩
  intro q hq0 a h b u d hd hcop he
  let θ := (a:ℝ)/q
  let t := ((-b).val:ℝ)/q
  have hcoeff : |(shiftPoly θ h t).coeff 4-(u:ℝ)/d| ≤ 1/(d:ℝ)^2 := by
    rw [shiftPoly_coeff,show 5*θ*(h:ℝ) = (u:ℝ)/d from he,sub_self,abs_zero]
    positivity
  have h := hw (shiftPoly θ h t) (shiftPoly_degree ..) u d hd hcop hcoeff 0 q (NeZero.pos q)
  rw [complete_as_weyl]
  norm_num only [zero_add, Nat.cast_ofNat, Int.reduceSub, zpow_neg,zpow_ofNat,
    Nat.reducePow,one_div] at h ⊢
  exact h


/-- Uniform in the linear twist. No coprimality is required of the numerator. -/
theorem coefficient_gcd {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ) (b : ZMod q),
      ‖coeff a h b‖ ≤ C*(q:ℝ)^(7/8+ε)*(((5*a*h).natAbs.gcd q:ℕ):ℝ)^(1/8:ℝ) := by
  obtain ⟨C,hC,hw⟩ := coefficient_reduced hε
  refine ⟨C*(3:ℝ)^(1/8:ℝ),by positivity,?_⟩
  intro q hq0 a h b
  let k := (5*a*h:ℤ)
  let g := k.natAbs.gcd q
  have hq : 0 < q := NeZero.pos q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have heq : k.gcd (q:ℤ) = g := by simp [Int.gcd_def,g]
  obtain ⟨u,v,hcop,hk,hv⟩ := Int.exists_gcd_one (m := k) (n := (q:ℤ)) (heq ▸ hg)
  rw [heq] at hk hv
  have hv0 : 0 < v := by
    by_contra! hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg g)
    omega
  let d := v.toNat
  have hvd : (d:ℤ) = v := Int.toNat_of_nonneg hv0.le
  have hd : 0 < d := by dsimp [d]; omega
  have hc : u.natAbs.Coprime d := by rw [← hvd,Int.gcd_def] at hcop; simpa [Nat.Coprime] using hcop
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hkd : (k:ℝ) = (u:ℝ)*g := by exact_mod_cast hk
  have hqd : (q:ℝ) = (d:ℝ)*g := by rw [← hvd] at hv; exact_mod_cast hv
  have hf : 5*((a:ℝ)/q)*h = (u:ℝ)/d := by
    dsimp [k] at hkd
    push_cast at hkd
    field_simp
    rw [hqd]
    nlinarith only [congrArg (fun x : ℝ => x*d) hkd]
  have hbound := hw a h b u d hd hc hf
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hdq : (d:ℝ) ≤ q := by rw [hqd]; nlinarith [mul_nonneg hd'.le (sub_nonneg.mpr hg1)]
  have hinv : (q:ℝ)⁻¹ ≤ (d:ℝ)⁻¹ := inv_anti₀ hd' hdq
  have ht : (d:ℝ)*(q:ℝ)^(-(4:ℝ)) ≤ (d:ℝ)⁻¹ := by
    rw [Real.rpow_neg hq'.le,show (q:ℝ)^(4:ℝ) = (q:ℝ)^4 by norm_num,← div_eq_mul_inv,← one_div]
    apply (div_le_div_iff₀ (pow_pos hq' 4) hd').mpr
    have s₁ := pow_le_pow_left₀ hd'.le hdq 2
    have s₂ := pow_le_pow_right₀ hq1 (show (2:ℕ) ≤ 4 by decide)
    nlinarith only [s₁,s₂]
  have hbr : (d:ℝ)⁻¹+(q:ℝ)⁻¹+(d:ℝ)*(q:ℝ)^(-(4:ℝ)) ≤ 3*g/q := by
    have he : (g:ℝ)/q = (d:ℝ)⁻¹ := by rw [hqd]; field_simp
    rw [mul_div_assoc,he]
    linarith
  apply hbound.trans
  calc _ ≤ C*(q:ℝ)^(1+ε)*(3*g/(q:ℝ))^(1/8:ℝ) := by
           exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbr (by norm_num)) (by positivity)
       _ = _ := by
           rw [Real.div_rpow (by positivity) hq'.le,Real.mul_rpow (by norm_num) hg'.le]
           have hp := Real.rpow_sub hq' (1+ε) (1/8)
           rw [show 1+ε-1/8 = 7/8+ε by ring] at hp
           dsimp only [g,k] at *
           rw [hp]
           ring


end KawadaWooley.QuinticVaughanLocal
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset
open CubicStationary (range_residues)
open scoped Classical

def G {R : Type*} [CommRing R] (h x : R) := x^4+2*h*x^3+2*h^2*x^2+h^3*x
def D {R : Type*} [CommRing R] (h x : R) := (2*x+h)*(2*x^2+2*h*x+h^2)

theorem fifth_shift {R : Type*} [CommRing R] (h x : R) : (x+h)^5-x^5=h^5+5*h*G h x := by
  unfold G;ring

def natPhase {q : ℕ} [NeZero q] (a h : ℤ) (n : ℕ) :=
  ZMod.stdAddChar ((a:ZMod q)*G (h:ZMod q) (n:ZMod q))

def shiftRange (q : ℕ) [NeZero q] (a h : ℤ) := ∑ n ∈ range q, natPhase (q := q) a h n

theorem sum_blocks {m : ℕ} (d : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ range (m*d),f n)=∑ r ∈ range m,∑ j ∈ range d,f (r+m*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [add_comm]

theorem scale_char {q p M : ℕ} [NeZero q] [NeZero p] (hq : q=M*p) (z : ℤ) :
    ZMod.stdAddChar ((M:ZMod q)*(z:ZMod q))=ZMod.stdAddChar (z:ZMod p) := by
  rw [← Int.cast_natCast M,←Int.cast_mul,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hm : M≠0 := fun h => NeZero.ne q (by simpa [h] using hq)
  have hm' : (M:ℂ)≠0 := by exact_mod_cast hm
  rw [hq,Nat.cast_mul]
  field_simp

theorem translate_phase {q p T d : ℕ} [NeZero q] [NeZero p]
    (hq : q=T*(p*d)) (hT : q∣T^2) (a h c : ℤ) (r j : ℕ) (hD : a*D h (r:ℤ)=d*c) :
    natPhase (q := q) a h (r+T*j)=natPhase (q := q) a h r*ZMod.stdAddChar ((j:ZMod p)*(c:ZMod p)) := by
  have hchar := scale_char (q := q) (p := p) (M := T*d) (by rw [hq];ring) ((j:ℤ)*c)
  push_cast at hchar
  rw [←hchar, natPhase,natPhase,← AddChar.map_add_eq_mul]
  congr 1
  have hsq : (T:ZMod q)^2=0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff ..).mpr hT
  have hz : (a:ZMod q)*D (h:ZMod q) r=(d:ZMod q)*(c:ZMod q) := by
    have hh := congrArg (fun x : ℤ => (x:ZMod q)) hD
    simpa [D] using hh
  unfold G D at *
  push_cast
  linear_combination (T:ZMod q)*j*hz+
    ((a:ZMod q)*(j:ZMod q)^2*(6*(r:ZMod q)^2+6*h*r+2*(h:ZMod q)^2+
      (T:ZMod q)*j*(4*r+2*h)+(T:ZMod q)^2*j^2))*hsq

/-- Cancellation of every residue class whose first derivative has valuation exactly
that of d. The linear prime-modulus sums vanish before absolute values are taken. -/
theorem stationary_restrict {q p T d : ℕ} [NeZero q] [NeZero p]
    (hq : q=T*(p*d)) (hT : q∣T^2) (a h : ℤ) (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ r j : ℕ,S (r+T*j) ↔ S r)
    (hD : ∀ r : ℕ, ¬S r → ∃ c : ℤ,a*D h (r:ℤ)=d*c ∧ (c:ZMod p)≠0) :
    shiftRange q a h=∑ n ∈ range q,if S n then natPhase (q := q) a h n else 0 := by
  unfold shiftRange
  conv_lhs => arg 1; rw [hq]
  conv_rhs => arg 1; rw [hq]
  rw [sum_blocks (p*d),sum_blocks (p*d)]
  apply sum_congr rfl
  intro r _
  by_cases hr : S r
  · apply sum_congr rfl
    intro j _
    rw [ite_eq_left ((hS r j).mpr hr)]
  · have hh (j : ℕ) : ¬S (r+T*j) := fun h => hr ((hS r j).mp h)
    simp only [hh,ite_false,sum_const_zero]
    obtain ⟨c,hc,huc⟩ := hD r hr
    simp_rw [translate_phase hq hT a h c r _ hc]
    rw [←mul_sum,sum_blocks d]
    have hchar : (∑ j ∈ range p,ZMod.stdAddChar ((j:ZMod p)*(c:ZMod p)))=0 := by
      rw [←range_residues (fun j : ZMod p => ZMod.stdAddChar (j*(c:ZMod p)))]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      simp [huc]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,sum_const,card_range,nsmul_eq_mul]
    rw [←mul_sum,hchar,mul_zero,mul_zero]

private theorem phase_scaled {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p^4*q)] (a h : ℤ) (u : ℕ) :
    natPhase (q := p^4*q) a ((p:ℤ)*h) (p*u)=natPhase (q := q) a h u := by
  unfold natPhase
  have hh := scale_char (q := p^4*q) (p := q) (M := p^4) rfl (a*G h (u:ℤ))
  unfold G at *
  push_cast at hh
  rw [←hh]
  congr 1
  push_cast
  ring

/-- The contribution from multiples of p recurses without a loss at the quartic scale. -/
theorem multiples_reduction {p q : ℕ} [NeZero p] [NeZero q] (a h : ℤ) :
    (∑ n ∈ range (p^4*q),if p∣n then natPhase (q := p^4*q) a ((p:ℤ)*h) n else 0) =
    (p:ℂ)^3*shiftRange q a h := by
  have hp := NeZero.pos p
  conv_lhs => arg 1; rw [show p^4*q=p*(q*p^3) by ring]
  rw [sum_blocks (q*p^3)]
  have hh (r : ℕ) (hr : r∈range p) (u : ℕ) : p∣r+p*u ↔ r=0 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (mem_range.mp hr)]
  calc
    _ = ∑ r ∈ range p,if r=0 then ∑ u ∈ range (q*p^3),natPhase (q := q) a h u else 0 := by
      apply sum_congr rfl
      intro r hr
      by_cases hz : r=0
      · subst r
        simp [phase_scaled]
      · simp [hh r hr,hz]
    _ = ∑ u ∈ range (q*p^3),natPhase (q := q) a h u := by simp [hp]
    _ = _ := by
      rw [sum_blocks (p^3)]
      simp only [natPhase,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
        sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,←mul_sum,shiftRange]

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset Polynomial
open scoped Classical

private theorem real_sum_blocks {m : ℕ} (d : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (m*d),f n)=∑ r ∈ range m,∑ j ∈ range d,f (r+m*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [add_comm]

/-- The derivative restrictions on all complete normalized quartic sums.
Here d divides m, allowing every Taylor term beyond the first to disappear. -/
theorem stationary_bound (m d : ℕ) [NeZero m] [NeZero d] (hd : d ∣ m) (a h : ℤ) :
    ‖shiftRange (m*d) a h‖ ≤ (m:ℝ)*
      (((range d).filter (fun r : ℕ => ((a*D h (r:ℤ):ℤ):ZMod d)=0)).card:ℝ) := by
  let R (r : ℕ) := ((a*D h (r:ℤ):ℤ):ZMod d)=0
  have hm : (m:ZMod d)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
  have stable (s : ℕ) (hs : (s:ZMod d)=0) (r j : ℕ) : R (r+s*j) ↔ R r := by
    simp only [R,D,Nat.cast_add,Nat.cast_mul,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast,hs,zero_mul,add_zero]
  have hres := stationary_restrict (q := m*d) (p := d) (T := m) (d := 1) (by simp)
    (show m*d ∣ m^2 by simpa only [sq] using Nat.mul_dvd_mul_left m hd)
    a h R (stable m hm) (fun r hr => ⟨a*D h r,by simp,hr⟩)
  rw [hres]
  apply (norm_sum_le _ _).trans
  have hnorm (n : ℕ) : ‖(if R n then natPhase (q := m*d) a h n else 0)‖ = if R n then (1:ℝ) else 0 := by
    split_ifs <;> simp [natPhase]
  simp_rw [hnorm]
  conv_lhs => arg 1;rw [Nat.mul_comm]
  rw [real_sum_blocks m]
  simp_rw [stable d (ZMod.natCast_self d)]
  have hinner (r : ℕ) : (∑ _j ∈ range m, if R r then (1:ℝ) else 0)=if R r then (m:ℝ) else 0 := by
    by_cases hr : R r <;> simp [hr]
  simp_rw [hinner]
  rw [← sum_filter]
  simp [R,mul_comm]

private theorem root_simple {p : ℕ} [Fact p.Prime] (h x : ZMod p)
    (h₂ : (2:ZMod p) ≠ 0) (hh : h ≠ 0) (hd : D h x=0) :
    12*x^2+12*h*x+4*h^2 ≠ 0 := by
  let L := 2*x+h
  let V := 2*x^2+2*h*x+h^2
  have hzero : L*V=0 := hd
  have hsq : 2*V=L^2+h^2 := by dsimp [L,V];ring
  have hb : 12*x^2+12*h*x+4*h^2=2*V+2*L^2 := by dsimp [L,V];ring
  rw [hb]
  intro hneg
  rcases mul_eq_zero.mp hzero with hl|hv
  · rw [hl] at hneg hsq
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add] at hneg hsq
    exact (pow_ne_zero 2 hh) (hsq.symm.trans hneg)
  · rw [hv,mul_zero,zero_add] at hneg
    have hl := (mul_eq_zero.mp hneg).resolve_left h₂
    rw [hv,mul_zero,hl,zero_add] at hsq
    exact (pow_ne_zero 2 hh) hsq.symm

private theorem prime_roots {p : ℕ} [Fact p.Prime] (a h : ℤ) (h₂ : (2:ZMod p) ≠ 0)
    (ha : (a:ZMod p) ≠ 0) (S : Finset ℕ) (hroot : ∀ r ∈ S, ((a*D h (r:ℤ):ℤ):ZMod p)=0)
    (hinj : Set.InjOn (fun r : ℕ => (r:ZMod p)) S) : S.card ≤ 3 := by
  let F : (ZMod p)[X] := C (4*(a:ZMod p))*X^3+C (6*(a:ZMod p)*h)*X^2+
    C (4*(a:ZMod p)*(h:ZMod p)^2)*X+C ((a:ZMod p)*(h:ZMod p)^3)
  have he {r : ℕ} (hr : r ∈ S) : F.eval (r:ZMod p)=0 := by
    have hx := hroot r hr
    simp only [D,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast] at hx
    simp only [F,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination hx
  have hF : F ≠ 0 := by
    intro hz
    have hx := congrArg (fun f : (ZMod p)[X] => f.coeff 3) hz
    simp only [F,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero,ite_true,ite_false,
      Nat.reduceEqDiff,add_zero] at hx
    exact (mul_ne_zero (show (4:ZMod p)≠0 by rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero h₂ h₂) ha) hx
  have hdeg : F.natDegree ≤ 3 := by dsimp [F];compute_degree
  have hc : S.card ≤ F.roots.toFinset.card := by
    apply card_le_card_of_injOn (fun r : ℕ => (r:ZMod p))
    · intro r hr;exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr (he hr))
    · exact hinj
  exact hc.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hdeg))

theorem stationary_class_card {p : ℕ} [Fact p.Prime] (a h : ℤ) {s : ℕ} (hs : 0 < s)
    (h₂ : (2:ZMod p) ≠ 0) (ha : (a:ZMod p) ≠ 0) (hh : (h:ZMod p) ≠ 0) :
    ((range (p^s)).filter fun r : ℕ => ((a*D h (r:ℤ):ℤ):ZMod (p^s))=0).card ≤ 3 := by
  let d := p^s
  let S := (range d).filter fun r : ℕ => ((a*D h (r:ℤ):ℤ):ZMod d)=0
  have hdiv : p ∣ d := dvd_pow_self _ hs.ne'
  let π := ZMod.castHom hdiv (ZMod p)
  have hroot (r : ℕ) (hr : r ∈ S) : ((a*D h (r:ℤ):ℤ):ZMod p)=0 := by
    have hx := congrArg π (mem_filter.mp hr).2
    simpa only [map_intCast,map_zero] using hx
  apply prime_roots a h h₂ ha S hroot
  intro x hx y hy hxy
  let k : ℤ := a*(4*((x:ℤ)^2+x*y+(y:ℤ)^2)+6*h*(x+y)+4*h^2)
  have hk : (k:ZMod p) ≠ 0 := by
    dsimp [k]
    push_cast
    apply mul_ne_zero ha
    change (x:ZMod p)=(y:ZMod p) at hxy
    rw [←hxy]
    have hr := hroot x hx
    have hr' : D (h:ZMod p) (x:ZMod p)=0 := by
      apply (mul_eq_zero.mp _).resolve_left ha
      simpa [D] using hr
    convert root_simple _ _ h₂ hh hr' using 1 <;> ring
  have hu : IsUnit (k:ZMod d) := by
    have hp0 := (ZMod.isUnit_intCast_iff_isCoprime k p).mp (isUnit_iff_ne_zero.mpr hk)
    apply (ZMod.isUnit_intCast_iff_isCoprime k d).mpr
    simpa [d] using (hp0.pow_left (m := s))
  have hm : ((x:ZMod d)-(y:ZMod d))*(k:ZMod d)=0 := by
    have h₁ := (mem_filter.mp hx).2
    have h₂' := (mem_filter.mp hy).2
    dsimp [D] at h₁ h₂'
    dsimp [k]
    push_cast at h₁ h₂' ⊢
    linear_combination h₁-h₂'
  have he : (x:ZMod d)=(y:ZMod d) := sub_eq_zero.mp (hu.mul_left_inj.mp (by simpa only [zero_mul] using hm))
  have hx' := mem_range.mp (mem_filter.mp hx).1
  have hy' := mem_range.mp (mem_filter.mp hy).1
  simpa only [ZMod.val_natCast_of_lt hx',ZMod.val_natCast_of_lt hy'] using congrArg ZMod.val he

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset
open scoped Classical

private theorem restricted_transport {q n p : ℕ} [NeZero q] [NeZero n] (hq : q=n) (a h : ℤ) :
    (∑ j ∈ range q,if p∣j then natPhase (q := q) a h j else 0) =
      ∑ j ∈ range n,if p∣j then natPhase (q := n) a h j else 0 := by subst n;rfl

theorem period_data {p k v : ℕ} (hk : 2*v+2 ≤ k) :
    p^k=p^(k-v-1)*(p*p^v) ∧ p^k∣(p^(k-v-1))^2 ∧ p∣p^(k-v-1) := by
  have ht : 0 < k-v-1 := by omega
  refine ⟨?_,?_,dvd_pow_self _ ht.ne'⟩
  · rw [←pow_succ',←pow_add]
    congr 1
    omega
  · rw [←pow_mul]
    exact pow_dvd_pow _ (by omega)

/-- At odd primes dividing the shift only multiples of p survive the sum.
Its restriction then lowers the modulus by four powers. -/
theorem odd_restriction {p k : ℕ} [Fact p.Prime] (hk : 2≤k)
    (a u : ℤ) (hp₂ : (2:ZMod p)≠0) (ha : (a:ZMod p)≠0) :
    shiftRange (p^k) a ((p:ℤ)*u) =
      ∑ j ∈ range (p^k),if p∣j then natPhase (q := p^k) a ((p:ℤ)*u) j else 0 := by
  obtain ⟨hQ,hT,hpT⟩ := period_data (p := p) (v := 0) (by omega : 2*0+2≤k)
  apply stationary_restrict hQ hT a ((p:ℤ)*u) (fun n => p∣n) (by
    intro x j
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpT _)).symm)
  intro x hx
  refine ⟨a*D ((p:ℤ)*u) x,by simp,?_⟩
  have hxc : (x:ZMod p)≠0 := fun hz => hx ((ZMod.natCast_eq_zero_iff ..).mp hz)
  simp only [D,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow,
    ZMod.natCast_self,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
  exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero hp₂ hxc) (mul_ne_zero hp₂ (pow_ne_zero _ hxc)))

theorem odd_singular_step {p k : ℕ} [Fact p.Prime] (hk : 4≤k)
    (a u : ℤ) (hp₂ : (2:ZMod p)≠0) (ha : (a:ZMod p)≠0) :
    shiftRange (p^k) a ((p:ℤ)*u) = (p:ℂ)^3*shiftRange (p^(k-4)) a u := by
  rw [odd_restriction (by omega) _ _ hp₂ ha]
  have hQ : p^4*p^(k-4)=p^k := by rw [←pow_add];congr 1;omega
  exact (restricted_transport hQ.symm a ((p:ℤ)*u)).trans (multiples_reduction (q := p^(k-4)) a u)

private theorem power_divisible_card {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ((range (p^k)).filter (fun j => p∣j)).card ≤ p^(k-1) := by
  apply le_trans (b := (range (p^(k-1))).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun j => j/p)
  · intro j hj
    obtain ⟨hj,_⟩ := mem_filter.mp hj
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [←pow_succ,show k-1+1=k by omega]
    exact mem_range.mp hj
  · intro x hx y hy hxy
    have h₁ := Nat.div_mul_cancel (mem_filter.mp hx).2
    have h₂ := Nat.div_mul_cancel (mem_filter.mp hy).2
    change x/p=y/p at hxy
    rw [hxy] at h₁
    exact h₁.symm.trans h₂

theorem odd_short_power {p k : ℕ} [Fact p.Prime] (hk : 2≤k)
    (a u : ℤ) (hp₂ : (2:ZMod p)≠0) (ha : (a:ZMod p)≠0) :
    ‖shiftRange (p^k) a ((p:ℤ)*u)‖ ≤ (p:ℝ)^(k-1) := by
  rw [odd_restriction hk a u hp₂ ha,←sum_filter]
  calc
    _ ≤ ∑ j ∈ (range (p^k)).filter (fun j => p∣j), ‖natPhase (q := p^k) a ((p:ℤ)*u) j‖ := norm_sum_le _ _
    _ = (((range (p^k)).filter (fun j => p∣j)).card:ℝ) := by simp [natPhase]
    _ ≤ _ := by exact_mod_cast power_divisible_card (Fact.out : p.Prime).pos (by omega : 1≤k)

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset
open scoped Classical

/-- At 2 the centered shift with valuation one has at most eight stationary residues,
uniformly in the exponent. Four of them suffice once the exponent reaches four. -/
theorem twice_odd_classes (a u : ℤ) (ha : (a:ZMod 2) ≠ 0) (hu : (u:ZMod 2) ≠ 0) (s : ℕ) :
    ((range (2^s)).filter fun r : ℕ => ((a*D (2*u) (r:ℤ):ℤ):ZMod (2^s))=0).card ≤ 8 := by
  by_cases hs : s ≤ 3
  · exact (card_filter_le ..).trans ((card_range _).le.trans (by norm_num [show 8=2^3 by decide];exact Nat.pow_le_pow_right (by decide) hs))
  let m := 2^(s-2)
  have hm : 0 < m := pow_pos (by decide) _
  have hpow : 2^s=m*4 := by dsimp [m];rw [show 4=2^2 by decide,←pow_add];congr 1;omega
  have hpow' : (2:ℤ)^s=4*m := by exact_mod_cast (hpow.trans (Nat.mul_comm ..))
  have h₁₆ : 16 ∣ 2^s := pow_dvd_pow 2 (by omega : 4 ≤ s)
  let S := (range (2^s)).filter fun r : ℕ => ((a*D (2*u) (r:ℤ):ℤ):ZMod (2^s))=0
  have hroot (r : ℕ) (hr : r∈S) : (r:ZMod m) = -(u:ZMod m) := by
    let y : ℤ := r+u
    have hD : a*D (2*u) r = 4*(a*y*(y^2+u^2)) := by dsimp [D,y];ring
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (mem_filter.mp hr).2
    rw [hD] at hd
    have hd₁₆ : (16:ℤ) ∣ 4*(a*y*(y^2+u^2)) := (show (16:ℤ) ∣ (2^s:ℕ) by exact_mod_cast h₁₆).trans hd
    have hd₄ : (4:ℤ) ∣ a*y*(y^2+u^2) := by
      obtain ⟨k,hk⟩ := hd₁₆
      exact ⟨k,by linarith⟩
    have hz₄ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd₄
    push_cast at hz₄
    have odd_cast (n : ℤ) (hn : (n:ZMod 2) ≠ 0) : ((n:ZMod 4)=1 ∨ (n:ZMod 4)=3) := by
      have hn' : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (n:ZMod 4) ≠ 0 := by simpa using hn
      have tab : ∀ r : ZMod 4,ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) r ≠ 0 → r=1 ∨ r=3 := by decide
      exact tab _ hn'
    have hunit : IsUnit ((y^2+u^2:ℤ):ZMod m) := by
      have hk : ((y^2+u^2:ℤ):ZMod 2) ≠ 0 := by
        have hye : (y:ZMod 2)=0 := by
          by_contra hy
          have tab : ∀ a u y : ZMod 4,(a=1 ∨ a=3) → (u=1 ∨ u=3) → (y=1 ∨ y=3) →
              a*y*(y^2+u^2) ≠ 0 := by decide
          exact tab _ _ _ (odd_cast a ha) (odd_cast u hu) (odd_cast y hy) hz₄
        push_cast
        have tab : ∀ r : ZMod 2, r ≠ 0 → r=1 := by decide
        have hu' := tab (u:ZMod 2) hu
        simp [hye,hu']
      apply (ZMod.isUnit_intCast_iff_isCoprime _ m).mpr
      simpa [m] using ((ZMod.isUnit_intCast_iff_isCoprime _ 2).mp (isUnit_iff_ne_zero.mpr hk)).pow_left (m := s-2)
    have hau : IsUnit (a:ZMod m) := by
      apply (ZMod.isUnit_intCast_iff_isCoprime _ m).mpr
      simpa [m] using ((ZMod.isUnit_intCast_iff_isCoprime _ 2).mp (isUnit_iff_ne_zero.mpr ha)).pow_left (m := s-2)
    have hdiv : (m:ℤ) ∣ a*y*(y^2+u^2) := by
      obtain ⟨k,hk⟩ := hd
      push_cast at hk
      rw [hpow'] at hk
      exact ⟨k,by linarith only [hk]⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdiv
    rw [Int.cast_mul,Int.cast_mul] at hz
    have hy0 : (y:ZMod m)=0 := by
      apply hau.mul_right_inj.mp
      apply hunit.mul_left_inj.mp
      simpa only [mul_zero,zero_mul] using hz
    apply eq_neg_of_add_eq_zero_left
    simpa [y] using hy0
  apply le_trans (b := (range 4).card) _ (by decide)
  apply card_le_card_of_injOn (fun r => r/m)
  · intro r hr
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    simpa [hpow,mul_comm] using mem_range.mp (mem_filter.mp hr).1
  · intro r hr t ht he
    have hmod := (ZMod.natCast_eq_natCast_iff' r t m).mp ((hroot r hr).trans (hroot t ht).symm)
    have hr' := Nat.mod_add_div r m
    have ht' := Nat.mod_add_div t m
    change r/m=t/m at he
    rw [hmod,he] at hr'
    omega

theorem odd_shift_two_vanish {k : ℕ} (hk : 2 ≤ k) (a h : ℤ) (ha : (a:ZMod 2) ≠ 0) (hh : (h:ZMod 2) ≠ 0) :
    shiftRange (2^k) a h=0 := by
  obtain ⟨hQ,hT,-⟩ := period_data (p := 2) (v := 0) (by omega : 2*0+2 ≤ k)
  have he := stationary_restrict hQ hT a h (fun _ => False) (by simp) (by
    intro r _
    refine ⟨a*D h r,by simp,?_⟩
    have h₂ : (2:ZMod 2)=0 := by decide
    simp [D,h₂,ha,hh])
  simpa using he

theorem four_shift_two_step {k : ℕ} (hk : 6 ≤ k) (a u : ℤ) (ha : (a:ZMod 2) ≠ 0) :
    shiftRange (2^k) a (4*u) = (2:ℂ)^3*shiftRange (2^(k-4)) a (2*u) := by
  obtain ⟨hQ,hT,h₂T⟩ := period_data (p := 2) (v := 2) (by omega : 2*2+2 ≤ k)
  have he := stationary_restrict hQ hT a (4*u) (fun r => 2 ∣ r) (by
    intro x j
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h₂T _)).symm) (by
    intro r hr
    have hx : (r:ZMod 2) ≠ 0 := fun hz => hr ((ZMod.natCast_eq_zero_iff ..).mp hz)
    refine ⟨a*((r:ℤ)+2*u)*((r:ℤ)^2+4*u*r+8*u^2),by dsimp [D];ring,?_⟩
    have h₂ : (2:ZMod 2)=0 := by decide
    have h₄ : (4:ZMod 2)=0 := by decide
    have h₈ : (8:ZMod 2)=0 := by decide
    simp [h₂,h₄,h₈,ha,hx])
  rw [he,show (4:ℤ)*u=2*(2*u) by ring]
  have hQ' : 2^4*2^(k-4)=2^k := by rw [←pow_add];congr 1;omega
  have hcast (N M : ℕ) [NeZero N] [NeZero M] (h : N=M) :
      (∑ j ∈ range N,if 2 ∣ j then natPhase (q := N) a (2*(2*u)) j else 0)=
      ∑ j ∈ range M,if 2 ∣ j then natPhase (q := M) a (2*(2*u)) j else 0 := by subst M;rfl
  exact (hcast _ _ hQ'.symm).trans (multiples_reduction (p := 2) (q := 2^(k-4)) a (2*u))

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticCenteredQuartic
open Finset Polynomial
open AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.ExponentialSums
open scoped Classical

/-- The even quartic sum over the complete residue system. -/
def binomial {p : ℕ} [NeZero p] (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (a*x^4+b*x^2)

private def moments {p : ℕ} (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (v.1^4+v.2^4,v.1^2+v.2^2)

private def dot {p : ℕ} (k u : ZMod p × ZMod p) := k.1*u.1+k.2*u.2

private theorem fiber_bound {p : ℕ} [Fact p.Prime] (htwo : (2:ZMod p) ≠ 0)
    (t : ZMod p × ZMod p) : ((univ : Finset (ZMod p × ZMod p)).filter fun v => moments v=t).card ≤ 16 := by
  let F : (ZMod p)[X] := C (2:ZMod p)*X^4-C (2*t.2)*X^2+C (t.2^2-t.1)
  have hf : F ≠ 0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 4) hz
    simp only [F,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C,coeff_zero,
      Nat.reduceEqDiff,ite_true,ite_false,sub_zero,add_zero] at h
    exact htwo h
  have hd : F.natDegree ≤ 4 := by dsimp [F]; compute_degree
  let R := F.roots.toFinset
  have hR : R.card ≤ 4 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd)
  have hsub : (univ.filter fun v => moments v=t) ⊆ R ×ˢ R := by
    intro v hv
    have ht := (mem_filter.mp hv).2
    apply mem_product.mpr
    constructor <;> apply Multiset.mem_toFinset.mpr <;> apply (Polynomial.mem_roots hf).mpr <;>
      simp [Polynomial.IsRoot.def,F,←ht,moments] <;> ring
  exact (card_le_card hsub).trans ((card_product R R).le.trans (Nat.mul_le_mul hR hR))

private theorem binomial_sq {p : ℕ} [NeZero p] (k : ZMod p × ZMod p) :
    binomial k.1 k.2 ^ 2 = ∑ v : ZMod p × ZMod p, ZMod.stdAddChar (dot k (moments v)) := by
  rw [binomial,pow_two,sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  dsimp [dot,moments]
  ring

private theorem orth {p : ℕ} [NeZero p] (u v : ZMod p × ZMod p) :
    ∑ k : ZMod p × ZMod p, ZMod.stdAddChar (dot k u-dot k v) =
    if v=u then (p:ℂ)^2 else 0 := by
  have he (s t : ZMod p) : dot (s,t) u-dot (s,t) v=s*(u.1-v.1)+t*(u.2-v.2) := by dsimp [dot]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [he,AddChar.map_add_eq_mul,← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card,← Finset.sum_mul,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  by_cases h₁ : v.1=u.1 <;> by_cases h₂ : v.2=u.2
  · simp [Prod.ext h₁ h₂,pow_two]
  · simp [sub_eq_zero,h₁,Ne.symm h₂,show v≠u from fun h => h₂ (congrArg Prod.snd h)]
  · simp [sub_eq_zero,h₂,Ne.symm h₁,show v≠u from fun h => h₁ (congrArg Prod.fst h)]
  · simp [sub_eq_zero,Ne.symm h₂,Ne.symm h₁,show v≠u from fun h => h₁ (congrArg Prod.fst h)]

/-- The sum of fourth powers over the entire pair of coefficients is at most sixteen times
the fourth power of the field size. -/
theorem fourth_moment {p : ℕ} [Fact p.Prime] (htwo : (2:ZMod p) ≠ 0) :
    ∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4 ≤ 16*(p:ℝ)^4 := by
  let T := fun u : ZMod p × ZMod p => ((univ : Finset (ZMod p × ZMod p)).filter fun v => moments v=moments u).card
  have he (k : ZMod p × ZMod p) : ((‖binomial k.1 k.2‖^4 : ℝ):ℂ) =
      ∑ u : ZMod p × ZMod p, ∑ v : ZMod p × ZMod p, ZMod.stdAddChar (dot k (moments u)-dot k (moments v)) := by
    rw [show 4=2*2 by decide,pow_mul,← norm_pow,hlWaring_vmv_norm_sq_eq_mul_star,binomial_sq,star_sum,sum_mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    rw [show star (ZMod.stdAddChar (dot k (moments v))) = ZMod.stdAddChar (-(dot k (moments v))) from
      (AddChar.map_neg_eq_conj _ _).symm,← AddChar.map_add_eq_mul,sub_eq_add_neg]
  have hs : ((∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4 : ℝ):ℂ) =
      (p:ℂ)^2 * ∑ u : ZMod p × ZMod p,(T u:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [sum_comm,Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    rw [sum_comm]
    simp_rw [orth]
    simp [T,sum_ite,mul_comm]
  have hs' : (∑ k : ZMod p × ZMod p, ‖binomial k.1 k.2‖^4) =
      (p:ℝ)^2 * ∑ u : ZMod p × ZMod p,(T u:ℝ) := by exact_mod_cast hs
  rw [hs']
  have ht (u : ZMod p × ZMod p) : (T u:ℝ) ≤ 16 := by exact_mod_cast fiber_bound htwo (moments u)
  calc
    _ ≤ (p:ℝ)^2 * ∑ _u : ZMod p × ZMod p, (16:ℝ) := by gcongr with u; exact ht u
    _ = _ := by simp [Fintype.card_prod,ZMod.card]; ring



private theorem dilation {p : ℕ} [Fact p.Prime] (a b u : ZMod p) (hu : u≠0) :
    binomial (a*u^4) (b*u^2) = binomial a b := by
  let E := (Units.mk0 u hu).mulLeft
  calc
    _ = ∑ x : ZMod p, ZMod.stdAddChar (a*(E x)^4+b*(E x)^2) := by
      apply sum_congr rfl
      intro x _
      change ZMod.stdAddChar (a*u^4*x^4+b*u^2*x^2) = ZMod.stdAddChar (a*(u*x)^4+b*(u*x)^2)
      congr 1
      ring
    _ = _ := Equiv.sum_comp E (fun x : ZMod p => ZMod.stdAddChar (a*x^4+b*x^2))

private theorem orbit_bound {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a ≠ 0)
    (t : ZMod p × ZMod p) :
    (((univ : Finset (ZMod p)).erase 0).filter (fun u => (a*u^4,b*u^2)=t)).card ≤ 4 := by
  let F : (ZMod p)[X] := C a*X^4-C t.1
  have hf : F ≠ 0 := by
    intro hz
    have h := congrArg (fun G : (ZMod p)[X] => G.coeff 4) hz
    simp [F,ha] at h
  have hd : F.natDegree ≤ 4 := by dsimp [F]; compute_degree
  refine le_trans (Finset.card_le_card (show _ ⊆ F.roots.toFinset from ?_))
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans hd))
  intro u hu
  have hh : a*u^4=t.1 := congrArg Prod.fst (mem_filter.mp hu).2
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hf).mpr
  simp [Polynomial.IsRoot.def,F,hh]

/-- Dilation by all nonzero residues yields a uniform Mordell bound for all twists.
For the general method, see Todd Cochrane, Jeremy Coffelt and Christopher Pinner,
“A Further Refinement of Mordell’s Bound on Exponential Sums”, §3. The argument here
uses all pairs of field elements for the exponent pair (4,2). -/
theorem prime_binomial {p : ℕ} [Fact p.Prime] (a b : ZMod p) (ha : a≠0) :
    ‖binomial a b‖ ≤ 4*(p:ℝ)^(3/4:ℝ) := by
  have hp : p.Prime := Fact.out
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0<(p:ℝ) := by positivity
  have hp1 : 1≤(p:ℝ) := by linarith
  by_cases ht : (2:ZMod p) = 0
  · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
    have hle := Nat.le_of_dvd (by decide : 0<2) hd
    have hn : ‖binomial a b‖ ≤ p := by
      calc
        _ ≤ ∑ x : ZMod p, ‖ZMod.stdAddChar (a*x^4+b*x^2)‖ := norm_sum_le _ _
        _ = _ := by simp [ZMod.card]
    have hr := Real.one_le_rpow hp1 (show (0:ℝ)≤3/4 by norm_num)
    have htwo : (p:ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  let D := (univ : Finset (ZMod p)).erase 0
  let f := fun u : ZMod p => (a*u^4,b*u^2)
  let w := fun t : ZMod p × ZMod p => ‖binomial t.1 t.2‖^4
  have hm : Set.MapsTo f D (univ : Finset (ZMod p × ZMod p)) := fun _ _ => mem_univ _
  have hc : (D.card:ℝ) = (p:ℝ)-1 := by
    simp [D,card_erase_of_mem,ZMod.card,Nat.cast_sub (show 1≤p from hp.pos)]
  have hs : ((p:ℝ)-1)*‖binomial a b‖^4 = ∑ u ∈ D,w (f u) := by
    rw [←hc]
    symm
    calc
      _ = ∑ _u ∈ D, ‖binomial a b‖^4 := by
        apply sum_congr rfl
        intro u hu
        dsimp [w,f]
        rw [dilation a b u (mem_erase.mp hu).1]
      _ = _ := by simp
  have htotal : ((p:ℝ)-1)*‖binomial a b‖^4 ≤ 4*∑ t : ZMod p × ZMod p, w t := by
    rw [hs,←sum_fiberwise_of_maps_to hm (fun u => w (f u)),Finset.mul_sum]
    apply sum_le_sum
    intro t _
    calc
      _ = ∑ _u ∈ D.filter (fun u => f u=t), w t := by
        apply sum_congr rfl
        intro u hu
        rw [(mem_filter.mp hu).2]
      _ = (((D.filter fun u => f u=t).card:ℕ):ℝ)*w t := by simp
      _ ≤ 4*w t := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [w]; positivity)
        exact_mod_cast orbit_bound a b ha t
  have hfour := fourth_moment ht
  change (∑ t : ZMod p × ZMod p,w t) ≤ _ at hfour
  have hs' : ‖binomial a b‖^4 ≤ 128*(p:ℝ)^3 := by
    apply le_of_mul_le_mul_left (a := (p:ℝ)-1) _ (by linarith)
    calc
      _ ≤ 4*(16*(p:ℝ)^4) := htotal.trans (by linarith)
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hpos.le 3) (sub_nonneg.mpr hp')]
  have hr : ((p:ℝ)^(3/4:ℝ))^4 = (p:ℝ)^3 := by
    rw [←Real.rpow_mul_natCast hpos.le]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow,hr]
  nlinarith only [hs',pow_nonneg hpos.le 3]

end KawadaWooley.QuinticCenteredQuartic
end
end

section
noncomputable section
namespace KawadaWooley.QuinticCenteredQuartic
open Finset QuinticVaughanLocal

private theorem prime_translate {p : ℕ} [Fact p.Prime] (A B C t : ZMod p) (hA : A≠0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (A*(x+t)^4+B*(x+t)^2+C)‖ ≤ 4*(p:ℝ)^(3/4:ℝ) := by
  let E := Equiv.addRight t
  have heq : (∑ x : ZMod p, ZMod.stdAddChar (A*(x+t)^4+B*(x+t)^2+C)) =
      binomial A B*ZMod.stdAddChar C := by
    rw [binomial,sum_mul]
    simp_rw [AddChar.map_add_eq_mul (ZMod.stdAddChar) _ C]
    exact Equiv.sum_comp E (fun x : ZMod p => ZMod.stdAddChar (A*x^4+B*x^2)*ZMod.stdAddChar C)
  rw [heq,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
  exact prime_binomial _ _ hA

/-- After dividing the nonconstant part of the fifth difference by 5h,
its leading coefficient is a unit at every odd prime including 5. -/
theorem prime_normalized {p : ℕ} [Fact p.Prime] (h₂ : (2:ZMod p)≠0)
    (a h : ZMod p) (ha : a≠0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (a*(x^4+2*h*x^3+2*h^2*x^2+h^3*x))‖ ≤
      4*(p:ℝ)^(3/4:ℝ) := by
  let t := h/2
  have ht : 2*t=h := by dsimp [t]; field_simp
  have he (x : ZMod p) : a*(x^4+2*h*x^3+2*h^2*x^2+h^3*x) =
      a*(x+t)^4+(2*a*t^2)*(x+t)^2+(-3*a*t^4) := by rw [←ht];ring
  simp_rw [he]
  exact prime_translate _ _ _ _ ha

/-- Translating a fifth difference by half its shift yields an even quartic.
Its complete zero-frequency coefficient has the bound 4p^(3/4). -/
theorem prime_shift {p : ℕ} [Fact p.Prime] (a h : ℤ) (hp : ¬(p:ℤ) ∣ 10*a*h) :
    ‖coeff a h (0:ZMod p)‖ ≤ 4*(p:ℝ)^(3/4:ℝ) := by
  have hn : (10:ZMod p)*(a:ZMod p)*(h:ZMod p) ≠ 0 := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (10*a*h) p).not.mpr hp)
  have htwo : (2:ZMod p) ≠ 0 := by
    intro h₂
    exact hn (by linear_combination 5*(a:ZMod p)*(h:ZMod p)*h₂)
  let t := (h:ZMod p)/2
  have ht : 2*t=(h:ZMod p) := by dsimp [t]; field_simp
  let A := (10:ZMod p)*a*t
  let B := (20:ZMod p)*a*t^3
  let C := (2:ZMod p)*a*t^5
  have hA : A≠0 := by
    intro he
    apply hn
    rw [←ht]
    change (10:ZMod p)*a*t=0 at he
    linear_combination 2*he
  have he (x : ZMod p) : (a:ZMod p)*((x+(h:ZMod p))^5-x^5)=A*(x+t)^4+B*(x+t)^2+C := by
    rw [←ht]
    dsimp only [A,B,C]
    ring
  rw [coeff,ZMod.dft_apply_zero]
  simp only [phase,he]
  exact prime_translate _ _ _ _ hA

end KawadaWooley.QuinticCenteredQuartic
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset QuinticCenteredQuartic
open CubicStationary (range_residues)
open scoped Classical

theorem normalized_trivial {q : ℕ} [NeZero q] (a h : ℤ) :
    ‖shiftRange q a h‖ ≤ q := by
  apply (norm_sum_le _ _).trans_eq
  simp [natPhase]

/-- Translation of the normalized fifth difference includes all shifts, even when
the leading coefficient of the original fifth difference vanishes modulo p. -/
theorem normalized_prime {p : ℕ} [Fact p.Prime] (a h : ℤ) (ha : (a:ZMod p) ≠ 0) :
    ‖shiftRange p a h‖ ≤ 4*(p:ℝ)^(3/4:ℝ) := by
  by_cases hp : p=2
  · subst p
    apply (normalized_trivial a h).trans
    have he := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 3/4)
    norm_num at *
    linarith
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have h := Nat.le_of_dvd (by decide) hd
    have := (Fact.out : p.Prime).two_le
    omega
  rw [shiftRange]
  change ‖∑ n ∈ range p, ZMod.stdAddChar ((a:ZMod p)*G (h:ZMod p) (n:ZMod p))‖ ≤ _
  rw [←range_residues (fun x : ZMod p => ZMod.stdAddChar ((a:ZMod p)*G (h:ZMod p) x))]
  exact prime_normalized h₂ _ _ ha

theorem normalized_scale (p k : ℕ) : ((p^k:ℕ):ℝ)^(3/4:ℝ)=(p:ℝ)^((k:ℝ)*(3/4)) := by
  rw [Nat.cast_pow,Real.rpow_natCast_mul (Nat.cast_nonneg _)]

private theorem stationary_to_power {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (a h : ℤ)
    (hc : ((range (p^(k/2))).filter fun r : ℕ => ((a*D h (r:ℤ):ℤ):ZMod (p^(k/2)))=0).card ≤ 8) :
    ‖shiftRange (p^k) a h‖ ≤ 8*((p^k:ℕ):ℝ)^(3/4:ℝ) := by
  let s := k/2
  let t := k-s
  have hst : s ≤ t := by dsimp [s,t];omega
  have hpq : p^t*p^s=p^k := by rw [←pow_add];congr 1;dsimp [t,s];omega
  have hb := stationary_bound (p^t) (p^s) (pow_dvd_pow p hst) a h
  have htr {m n : ℕ} [NeZero m] [NeZero n] (he : m=n) : shiftRange m a h=shiftRange n a h := by subst n;rfl
  rw [←htr hpq]
  apply hb.trans
  have ht : 4*t ≤ 3*k := by dsimp [t,s];omega
  have ht' : (t:ℝ) ≤ (k:ℝ)*(3/4) := by
    have he : (4:ℝ)*t ≤ 3*k := by exact_mod_cast ht
    linarith
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hscl : ((p^t:ℕ):ℝ) ≤ ((p^k:ℕ):ℝ)^(3/4:ℝ) := by
    rw [normalized_scale,Nat.cast_pow,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hp1 ht'
  have hc' : ((((range (p^s)).filter fun r : ℕ => ((a*D h (r:ℤ):ℤ):ZMod (p^s))=0).card):ℝ) ≤ 8 := by exact_mod_cast hc
  exact (mul_le_mul hscl hc' (by positivity) (by positivity)).trans_eq (mul_comm ..)

private theorem power_reduction {p k : ℕ} [Fact p.Prime] (hk : 4 ≤ k) (a h h' : ℤ)
    (he : shiftRange (p^k) a h=(p:ℂ)^3*shiftRange (p^(k-4)) a h')
    (hi : ‖shiftRange (p^(k-4)) a h'‖ ≤ 8*((p^(k-4):ℕ):ℝ)^(3/4:ℝ)) :
    ‖shiftRange (p^k) a h‖ ≤ 8*((p^k:ℕ):ℝ)^(3/4:ℝ) := by
  rw [he,norm_mul,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
  rw [normalized_scale,normalized_scale,←Real.rpow_natCast (p:ℝ) 3]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [mul_left_comm _ 8,←Real.rpow_add hp0,Nat.cast_sub hk]
  congr 2
  ring

/-- Uniform local quarter saving at prime powers, with a single factor of eight per
distinct prime. The p³ factor of each singular reduction is exactly balanced. -/
theorem normalized_prime_power {p : ℕ} [Fact p.Prime] (a : ℤ) (ha : (a:ZMod p) ≠ 0) (k : ℕ) :
    ∀ h : ℤ, ‖shiftRange (p^k) a h‖ ≤ 8*((p^k:ℕ):ℝ)^(3/4:ℝ) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro h
    by_cases hk₀ : k=0
    · subst k
      simpa using (normalized_trivial (q := 1) a h).trans (by norm_num : (1:ℝ) ≤ 8)
    by_cases hk₁ : k=1
    · subst k
      simpa using (normalized_prime a h ha).trans
        (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8) (by positivity))
    have hk : 2 ≤ k := by omega
    by_cases hp₂ : p=2
    · subst p
      by_cases hk₅ : k ≤ 5
      · apply (normalized_trivial a h).trans
        have hnorm : ((2^k:ℕ):ℝ) = (2:ℝ)^((k:ℝ)*(1/4))*(2:ℝ)^((k:ℝ)*(3/4)) := by
          rw [←Real.rpow_add (by norm_num),show (k:ℝ)*(1/4)+(k:ℝ)*(3/4)=k by ring,Real.rpow_natCast,Nat.cast_pow];norm_num
        have he : (k:ℝ)*(1/4) ≤ 3 := by
          have he' : (k:ℝ) ≤ 5 := by exact_mod_cast hk₅
          linarith
        rw [normalized_scale,hnorm]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he).trans_eq (by norm_num)) (by positivity)
      by_cases h₂ : (h:ZMod 2)=0
      · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h₂
        rw [show h=2*u by simpa using hu]
        by_cases hu₂ : (u:ZMod 2)=0
        · obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hu₂
          rw [show u=2*v by simpa using hv,show (2:ℤ)*(2*v)=4*v by ring]
          exact power_reduction (by omega) a _ _ (four_shift_two_step (by omega) a v ha) (ih (k-4) (by omega) (2*v))
        · exact stationary_to_power hk a _ (twice_odd_classes a u ha hu₂ _)
      · rw [odd_shift_two_vanish hk a h ha h₂,norm_zero]
        positivity
    have htwo : (2:ZMod p) ≠ 0 := by
      intro hz
      have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide) hdiv
      have := (Fact.out : p.Prime).two_le
      omega
    by_cases hh : (h:ZMod p)=0
    · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh
      rw [hu]
      by_cases hk₄ : 4 ≤ k
      · exact power_reduction hk₄ a _ _ (odd_singular_step hk₄ a u htwo ha) (ih (k-4) (by omega) u)
      apply (odd_short_power hk a u htwo ha).trans
      rw [normalized_scale,←Real.rpow_natCast]
      have he : ((k-1:ℕ):ℝ) ≤ (k:ℝ)*(3/4) := by
        rw [Nat.cast_sub (by omega)]
        have he' : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
        linarith
      have hh' := Real.rpow_le_rpow_of_exponent_le hp1 he
      linarith only [hh',Real.rpow_nonneg (Nat.cast_nonneg p) ((k:ℝ)*(3/4))]
    · apply stationary_to_power hk a h
      exact (stationary_class_card a h (show 0 < k/2 by omega) htwo ha hh).trans (by decide)

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset
open CubicStationary (range_residues)
open scoped Classical

def normalizedSum {q : ℕ} [NeZero q] (a : ZMod q) (h : ℤ) :=
  ∑ x : ZMod q, ZMod.stdAddChar (a*G (h:ZMod q) x)

theorem to_normalized_sum {q : ℕ} [NeZero q] (a h : ℤ) :
    shiftRange q a h=normalizedSum (a:ZMod q) h := by
  rw [normalizedSum,range_residues,shiftRange]
  rfl

private theorem normalized_crt {m n : ℕ} [NeZero m] [NeZero n] (hc : m.Coprime n)
    (a : ZMod (m*n)) (h : ℤ) :
    normalizedSum a h =
      normalizedSum ((m.gcdB n:ZMod m)*(ZMod.chineseRemainder hc a).1) h*
      normalizedSum ((m.gcdA n:ZMod n)*(ZMod.chineseRemainder hc a).2) h := by
  let f := QuarticMordell.leftMap hc
  let g := QuarticMordell.rightMap hc
  let F := fun u : ZMod m × ZMod n =>
    ZMod.stdAddChar ((m.gcdB n:ZMod m)*f a*G (h:ZMod m) u.1)*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g a*G (h:ZMod n) u.2)
  unfold normalizedSum
  rw [sum_mul_sum]
  change _ = ∑ x : ZMod m,∑ y : ZMod n,F (x,y)
  rw [←Fintype.sum_prod_type]
  apply Fintype.sum_equiv (ZMod.chineseRemainder hc).toEquiv
  intro x
  rw [QuarticMordell.character_crt hc]
  change ZMod.stdAddChar ((m.gcdB n:ZMod m)*f (a*G (h:ZMod (m*n)) x))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g (a*G (h:ZMod (m*n)) x)) =
    ZMod.stdAddChar ((m.gcdB n:ZMod m)*f a*G (h:ZMod m) (f x))*
    ZMod.stdAddChar ((m.gcdA n:ZMod n)*g a*G (h:ZMod n) (g x))
  simp only [G,map_mul,map_add,map_pow,map_intCast,map_ofNat,mul_assoc]

/-- CRT multiplication of the explicit prime-power quarter saving. -/
theorem normalized_unit_bound {q : ℕ} [hq : NeZero q] (a : ZMod q) (ha : IsUnit a) (h : ℤ) :
    ‖normalizedSum a h‖ ≤ (q.divisors.card:ℝ)^3*(q:ℝ)^(3/4:ℝ) := by
  revert hq a ha
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => intro hn;exact (NeZero.ne (0:ℕ) rfl).elim
  | one =>
    intro _ a _
    simpa [normalizedSum,G] using (le_refl (1:ℝ))
  | prime_pow p e hp he =>
    intro _ a ha
    let _ : Fact p.Prime := ⟨hp⟩
    have hap : a.val.Coprime p := (((ZMod.isUnit_iff_coprime a.val (p^e)).mp (by simpa using ha))).of_dvd_right (dvd_pow_self _ he.ne')
    have ha' : (a.val:ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime ..).mpr hap).ne_zero
    have hb := normalized_prime_power (a.val:ℤ) (by simpa using ha') e h
    rw [to_normalized_sum,Int.cast_natCast,ZMod.natCast_zmod_val] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hc : 2 ≤ (p^e).divisors.card := by rw [Nat.divisors_prime_pow hp,card_map,card_range];omega
    have hc' : (2:ℝ) ≤ (p^e).divisors.card := by exact_mod_cast hc
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hc' _)
  | coprime m n hm hn hc ih ih' =>
    intro _ a ha
    let _ : NeZero m := ⟨by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨hu,hv⟩ := QuarticMordell.unit_factors hc
    have hx := hu.mul (ha.map (QuarticMordell.leftMap hc))
    have hy := hv.mul (ha.map (QuarticMordell.rightMap hc))
    rw [normalized_crt hc,norm_mul]
    apply (mul_le_mul (ih _ hx) (ih' _ hy) (norm_nonneg _) (by positivity)).trans_eq
    rw [hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem normalized_dilate {q d g : ℕ} [NeZero q] [NeZero d] (hq : q=d*g) (u h : ℤ) :
    shiftRange q (u*g) h = (g:ℂ)*shiftRange d u h := by
  have he (r j : ℕ) : natPhase (q := q) (u*g) h (r+d*j)=natPhase (q := d) u h r := by
    let n := r+d*j
    have hchar := scale_char (p := d) (M := g) (hq.trans (Nat.mul_comm ..)) (u*G h (n:ℤ))
    calc
      _ = ZMod.stdAddChar ((g:ZMod q)*((u*G h (n:ℤ):ℤ):ZMod q)) := by
        unfold natPhase
        congr 1
        push_cast
        simp only [G,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,n,Nat.cast_add,Nat.cast_mul]
        ring
      _ = _ := by
        rw [hchar]
        congr 1
        simp [G,n,natPhase]
  rw [shiftRange,shiftRange]
  conv_lhs => arg 1;rw [hq]
  rw [sum_blocks g]
  simp_rw [he]
  simp [mul_sum]

theorem zero_coefficient_norm {q : ℕ} [NeZero q] (a h : ℤ) :
    ‖QuinticVaughanLocal.coeff a h (0:ZMod q)‖ = ‖shiftRange q (5*a*h) h‖ := by
  rw [QuinticVaughanLocal.coeff,ZMod.dft_apply_zero,to_normalized_sum]
  have he : (∑ x : ZMod q,QuinticVaughanLocal.phase a h x)=
      ZMod.stdAddChar ((a:ZMod q)*(h:ZMod q)^5)*normalizedSum ((5*a*h:ℤ):ZMod q) h := by
    rw [normalizedSum,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [QuinticVaughanLocal.phase,←AddChar.map_add_eq_mul,fifth_shift]
    congr 1
    push_cast
    ring
  rw [he,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLifting
open Finset QuarticDifference
open scoped Classical

theorem normalized_coprime_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (u h : ℤ),u.natAbs.Coprime q →
      ‖shiftRange q u h‖ ≤ C*(q:ℝ)^(3/4+ε) := by
  obtain ⟨C,hC,hd⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow (show 0 < ε/3 by positivity)
  refine ⟨C^3,by positivity,?_⟩
  intro q _ u h hu
  have hq := NeZero.pos q
  have hqR : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hau : IsUnit (u:ZMod q) := by
    have hx : IsUnit (u.natAbs:ZMod q) := (ZMod.isUnit_iff_coprime ..).mpr hu
    have hcoe : ((u.natAbs:ℤ):ZMod q)=(u.natAbs:ZMod q) := by simp
    rw [←hcoe,Int.natCast_natAbs] at hx
    rcases le_or_gt 0 u with h0|h0
    · simpa [abs_of_nonneg h0] using hx
    · simpa [abs_of_nonpos h0.le] using hx
  rw [to_normalized_sum]
  apply (normalized_unit_bound _ hau h).trans
  calc
    _ ≤ (C*(q:ℝ)^(ε/3))^3*(q:ℝ)^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd q hq) _) (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hqR.le _ 3,mul_assoc,←Real.rpow_add hqR]
      congr 2
      norm_num
      ring

/-- Vaughan's untwisted fifth difference loses only a quarter power of the common
divisor of its leading coefficient and its modulus. All positive moduli are allowed. -/
theorem zero_coefficient_gcd {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ),
      ‖QuinticVaughanLocal.coeff a h (0:ZMod q)‖ ≤ C*(q:ℝ)^(3/4+ε)*(((5*a*h).natAbs.gcd q:ℕ):ℝ)^(1/4:ℝ) := by
  obtain ⟨C,hC,hw⟩ := normalized_coprime_bound hε
  refine ⟨C,hC,?_⟩
  intro q _ a h
  let k := (5*a*h:ℤ)
  let g := k.natAbs.gcd q
  have hq : 0 < q := NeZero.pos q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have heq : k.gcd (q:ℤ)=g := by simp [Int.gcd_def,g]
  obtain ⟨u,v,hcop,hk,hv⟩ := Int.exists_gcd_one (m := k) (n := (q:ℤ)) (heq ▸ hg)
  rw [heq] at hk hv
  have hv0 : 0 < v := by
    by_contra! hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg g)
    omega
  let d := v.toNat
  have hvd : (d:ℤ)=v := Int.toNat_of_nonneg hv0.le
  have hd : 0 < d := by dsimp [d];omega
  let _ : NeZero d := ⟨hd.ne'⟩
  have hc : u.natAbs.Coprime d := by rw [←hvd,Int.gcd_def] at hcop;simpa [Nat.Coprime] using hcop
  have hqd : q=d*g := by rw [←hvd] at hv;exact_mod_cast hv
  rw [zero_coefficient_norm]
  change ‖shiftRange q k h‖ ≤ C*(q:ℝ)^(3/4+ε)*(g:ℝ)^(1/4:ℝ)
  rw [hk,normalized_dilate hqd,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (hw u h hc) (Nat.cast_nonneg g)).trans
  have hgR : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  have hgp : (g:ℝ) ≤ (g:ℝ)^((3/4+ε)+(1/4)) := (Real.rpow_one _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (g:ℝ) by exact_mod_cast hg) (by linarith))
  rw [Real.rpow_add hgR] at hgp
  rw [hqd,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) hgR.le]
  calc
    _ ≤ ((g:ℝ)^(3/4+ε)*(g:ℝ)^(1/4:ℝ))*(C*(d:ℝ)^(3/4+ε)) :=
      mul_le_mul_of_nonneg_right hgp (by positivity)
    _ = _ := by ring

end KawadaWooley.QuinticVaughanLifting
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLocal
open Finset Polynomial AnalyticNumberTheory.ExponentialSums QuinticVaughanMinor
open QuarticCompletion (linearPhase_integer sum_inv_dist)

def twist {q : ℕ} [NeZero q] (h : ℤ) (A L : ℕ) (β : ℝ) (b : ZMod q) :=
  ∑ n ∈ Ioc A (A+L),e (shiftPhase β h n+(b.val:ℝ)/q*n)

theorem shift_completion {q : ℕ} [NeZero q] (a h : ℤ) (A L : ℕ) (β : ℝ) :
    (∑ n ∈ Ioc A (A+L), e (shiftPhase ((a:ℝ)/q+β) h n)) =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, coeff a h b * twist h A L β b := by
  have hinv (n : ℕ) : phase (q := q) a h n =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, e ((b.val:ℝ)/q*n) * coeff a h b := by
    have hh := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (phase a h)) (n:ZMod q)
    simpa only [ZMod.invDFT_apply,smul_eq_mul,linearPhase_integer,coeff] using hh.symm
  have hsum (n : ℕ) : e (shiftPhase ((a:ℝ)/q+β) h n) =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, coeff a h b * e (shiftPhase β h n+(b.val:ℝ)/q*n) := by
    rw [show shiftPhase ((a:ℝ)/q+β) h n = shiftPhase ((a:ℝ)/q) h n + shiftPhase β h n by unfold shiftPhase;ring,
      e_add,←phase_integer,hinv,mul_assoc,sum_mul]
    apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
    apply sum_congr rfl
    intro b _
    rw [e_add]
    ring
  simp_rw [hsum]
  rw [← mul_sum]
  apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (mul_sum ..).symm

def slope (h x : ℝ) := 20*x^3+30*h*x^2+20*h^2*x+5*h^3

theorem shift_derivative (β t : ℝ) (h : ℤ) (x : ℝ) :
    deriv (fun y => shiftPhase β h y+t*y) x = β*h*slope h x+t := by
  have h₁ := ((((hasDerivAt_id x).add_const (h:ℝ)).pow 5).sub (hasDerivAt_pow 5 x)).const_mul β
  have h₂ := (hasDerivAt_id x).const_mul t
  have hh := h₁.add h₂
  change HasDerivAt (fun y : ℝ => shiftPhase β h y+t*y) _ x at hh
  rw [hh.deriv]
  unfold slope
  norm_num
  ring

theorem slope_le {P h x : ℝ} (hP : 0 ≤ P) (hh₀ : 0 ≤ h) (hh : h ≤ P)
    (hx₀ : 0 ≤ x) (hx : x ≤ 2*P) : slope h x ≤ 325*P^3 := by
  calc
    _ ≤ slope P (2*P) := by dsimp [slope];gcongr
    _ = _ := by unfold slope;ring

private theorem positive_twist {q m a b : ℕ} (hm : 0 < m) (hmq : m < q) (hab : a ≤ b)
    (h : ℤ) {P β : ℝ} (hP : 0 < P) (hh : 0 ≤ (h:ℝ)) (hhP : (h:ℝ) ≤ P) (hβ : 0 ≤ β)
    (hb : (b:ℝ) ≤ 2*P) (hsmall : β*h*P^3*q ≤ 1/650) :
    ‖∑ n ∈ Icc a b, e (shiftPhase β h n+(m:ℝ)/q*n)‖ ≤ 2*(q:ℝ)/(min m (q-m):ℕ) := by
  let d := min m (q-m)
  let l := (d:ℝ)/(2*q)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hd₁ : (d:ℝ) ≤ m := by exact_mod_cast min_le_left m (q-m)
  have hd₂ : (d:ℝ) ≤ (q:ℝ)-m := by rw [← Nat.cast_sub hmq.le]; exact_mod_cast min_le_right m (q-m)
  have hm₁ : (m:ℝ)+1 ≤ q := by exact_mod_cast hmq
  have hl : 0 < l := div_pos hd (by positivity)
  have hl' : l ≤ 1/2 := by apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr; linarith
  let g := fun y : ℝ => shiftPhase β h y+(m:ℝ)/q*y
  have hg : ContDiff ℝ 1 g := by unfold g shiftPhase;fun_prop
  have hmon : MonotoneOn (deriv g) (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro u hu v hv huv
    have hu' := (Nat.cast_nonneg a).trans hu.1
    simp only [g,shift_derivative,slope]
    gcongr
  have hband x (hxa : (a:ℝ) ≤ x) (hxb : x ≤ b) : l ≤ deriv g x ∧ deriv g x ≤ 1-l := by
    rw [show deriv g x = _ from shift_derivative ..]
    have hx := (Nat.cast_nonneg a).trans hxa
    have hz : 0 ≤ β*h*slope h x*(q:ℝ) := by unfold slope;positivity
    have hu := mul_le_mul_of_nonneg_left (slope_le hP.le hh hhP hx (hxb.trans hb))
      (show 0 ≤ β*h*(q:ℝ) by positivity)
    dsimp only [l]
    constructor <;> field_simp <;> nlinarith only [hu,hz,hd₁,hd₂,hm₁,hsmall]
  have he := KusminLandau.continuous_estimate a b hab g hg hmon l hl hl' hband
  change ‖∑ n ∈ Icc a b, Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/l at he
  have heq (n : ℕ) : e (shiftPhase β h n+(m:ℝ)/q*n) = Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold e g
    congr 1
    ring
  simp_rw [heq]
  exact he.trans_eq (by dsimp [l,d]; rw [one_div,inv_div])

/-- Decay of nonconstant Fourier modes on every positive offset slice.
The bound extends to negative offsets by conjugation. -/
theorem twist_nonzero {q : ℕ} [NeZero q] (b : ZMod q) (hb : b ≠ 0) (h : ℤ) {A L : ℕ}
    {P β : ℝ} (hP : 0 < P) (hh : 0 ≤ (h:ℝ)) (hhP : (h:ℝ) ≤ P)
    (hB : ((A+L:ℕ):ℝ) ≤ 2*P) (hsmall : |β| *h*P^3*q ≤ 1/650) :
    ‖twist h A L β b‖ ≤ 2*(q:ℝ)/(min b.val (q-b.val):ℕ) := by
  let m := b.val
  have hm : 0 < m := Nat.pos_of_ne_zero (fun u => hb ((ZMod.val_eq_zero b).mp u))
  have hmq : m < q := b.val_lt
  have hi : Ioc A (A+L) = Icc (A+1) (A+L) := by ext; simp
  unfold twist
  rw [hi]
  by_cases hz : L=0
  · subst L; simpa only [Nat.add_zero,Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A),Finset.sum_empty,norm_zero] using (show 0 ≤ 2*(q:ℝ)/((min b.val (q-b.val):ℕ):ℝ) by positivity)
  have hab : A+1 ≤ A+L := by omega
  by_cases hβ : 0 ≤ β
  · exact positive_twist hm hmq hab h hP hh hhP hβ hB (by simpa [abs_of_nonneg hβ] using hsmall)
  have hn : 0 ≤ -β := neg_nonneg.mpr (le_of_not_ge hβ)
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he (n : ℕ) : e (shiftPhase β h n+(m:ℝ)/q*n) =
      star (e (shiftPhase (-β) h n+((q-m:ℕ):ℝ)/q*n)) := by
    rw [star_e]
    have hx : shiftPhase β h n+(m:ℝ)/q*n =
        (n:ℝ)-(shiftPhase (-β) h n+((q-m:ℕ):ℝ)/q*n) := by
      rw [Nat.cast_sub hmq.le]
      unfold shiftPhase
      field_simp
      ring
    rw [hx,sub_eq_add_neg,e_add,e_natCast,one_mul]
  change ‖∑ n ∈ Icc (A+1) (A+L), e (shiftPhase β h n+(m:ℝ)/q*n)‖ ≤ _
  simp_rw [he]
  rw [← star_sum,norm_star]
  have hx := positive_twist (q := q) (m := q-m) (by omega) (by omega) hab h hP hh hhP hn hB
    (by simpa [abs_of_nonpos (le_of_not_ge hβ)] using hsmall)
  simpa only [Nat.sub_sub_self hmq.le,min_comm (q-m) m] using hx

end KawadaWooley.QuinticVaughanLocal
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanLocal
open Finset AnalyticNumberTheory.ExponentialSums QuinticVaughanMinor
open QuarticCompletion (sum_inv_dist)

theorem local_approximation {q : ℕ} [NeZero q] (a h : ℤ) (A L : ℕ) {P β M : ℝ}
    (hP : 0 < P) (hh : 0 ≤ (h:ℝ)) (hhP : (h:ℝ) ≤ P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *h*P^3*(q:ℝ) ≤ 1/650)
    (hM : ∀ b : ZMod q, b ≠ 0 → ‖coeff a h b‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖(∑ n ∈ Ioc A (A+L), e (shiftPhase ((a:ℝ)/q+β) h n)) -
      (q:ℂ)⁻¹ * coeff a h (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (shiftPhase β h n))‖ ≤
        4*M*(1+Real.log q) := by
  classical
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : Finset (ZMod q) := univ.erase 0
  let F := fun b : ZMod q => coeff a h b*twist h A L β b
  have h0 : twist h A L β (0:ZMod q) = (∑ n ∈ Ioc A (A+L), e (shiftPhase β h n)) := by simp [twist]
  have he := sum_erase_add (s := (univ : Finset (ZMod q))) F (mem_univ (0:ZMod q))
  change (∑ b ∈ S, F b) + F 0 = ∑ b, F b at he
  have he' : (∑ n ∈ Ioc A (A+L), e (shiftPhase ((a:ℝ)/q+β) h n)) - (q:ℂ)⁻¹ * coeff a h (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (shiftPhase β h n)) =
      (q:ℂ)⁻¹ * ∑ b ∈ S, F b := by
    rw [shift_completion (q := q) a h A L β]
    change (q:ℂ)⁻¹*(∑ b, F b)-_ = _
    rw [← he]
    dsimp only [F]
    rw [h0]
    ring
  rw [he', norm_mul]
  have hnorm : ‖(q:ℂ)⁻¹‖ = (q:ℝ)⁻¹ := by simp
  rw [hnorm]
  have hcoeff : (∑ b ∈ S, ‖F b‖) ≤ (2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [show ‖F b‖ = ‖coeff a h b‖*‖twist h A L β b‖ by simp [F]]
    exact (mul_le_mul (hM b (mem_erase.mp hb).1) (twist_nonzero b (mem_erase.mp hb).1 h hP hh hhP hB hsmall)
      (norm_nonneg _) hM0).trans_eq (by ring)
  calc _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hcoeff) (by positivity)
       _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*(2*(1+Real.log q))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum_inv_dist (by positivity)) (by positivity)
       _ = _ := by field_simp; ring

/-- Uniform complete-sum error for an individual nonnegative shift. -/
theorem shift_approximation {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a h : ℤ) (A L : ℕ) (P β : ℝ),
      0 < P → 0 ≤ (h:ℝ) → (h:ℝ) ≤ P → ((A+L:ℕ):ℝ) ≤ 2*P → |β| *h*P^3*q ≤ 1/650 →
      ‖(∑ n ∈ Ioc A (A+L),e (shiftPhase ((a:ℝ)/q+β) h n))-
        (q:ℂ)⁻¹*coeff a h (0:ZMod q)*(∑ n ∈ Ioc A (A+L),e (shiftPhase β h n))‖ ≤
        C*(q:ℝ)^(7/8+ε)*(((5*a*h).natAbs.gcd q:ℕ):ℝ)^(1/8:ℝ)*(1+Real.log q) := by
  obtain ⟨C,hC,hcoeff⟩ := coefficient_gcd hε
  refine ⟨4*C,by positivity,?_⟩
  intro q _ a h A L P β hP hh hhP hB hsmall
  apply (local_approximation a h A L hP hh hhP hB hsmall (fun b _ => hcoeff a h b) (by positivity)).trans_eq
  ring

private theorem central_positive (h : ℤ) {P β : ℝ} {A L : ℕ}
    (hP : 0 < P) (hh : 0 < (h:ℝ)) (hhP : (h:ℝ) ≤ P) (hβ : 0 ≤ β)
    (ha : P ≤ ((A+1:ℕ):ℝ)) (hb : ((A+L:ℕ):ℝ) ≤ 2*P) (hsmall : β*h*P^3 ≤ 1/650) :
    ‖∑ n ∈ Ioc A (A+L), e (shiftPhase β h n)‖ ≤ 4*P/(1+β*h*P^4) := by
  have hden : 0 < 1+β*h*P^4 := by positivity
  have ht : ‖∑ n ∈ Ioc A (A+L),e (shiftPhase β h n)‖ ≤ 2*P := by
    calc
      _ ≤ ∑ n ∈ Ioc A (A+L), ‖e (shiftPhase β h n)‖ := norm_sum_le _ _
      _ = L := by simp [norm_e]
      _ ≤ _ := by push_cast at hb;linarith
  by_cases hs : β*h*P^4 ≤ 1
  · apply ht.trans ((le_div_iff₀ hden).mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hs hP.le]
  have hβ' : 0 < β := by
    rcases eq_or_lt_of_le hβ with he|he
    · subst β;norm_num at hs
    · exact he
  have hl : 0 < β*h*P^3 := by positivity
  have hl' : β*h*P^3 ≤ 1/2 := by linarith
  by_cases hzero : L=0
  · subst L;simp;positivity
  have hab : A+1 ≤ A+L := by omega
  let g (y : ℝ) := shiftPhase β h y+(0:ℝ)*y
  have hg : ContDiff ℝ 1 g := by dsimp [g,shiftPhase];fun_prop
  have hmon : MonotoneOn (deriv g) (Set.Icc ((A+1:ℕ):ℝ) ((A+L:ℕ):ℝ)) := by
    intro u hu v hv huv
    have hu' := hP.le.trans (ha.trans hu.1)
    simp only [g,shift_derivative,slope]
    gcongr
  have hband x (hxa : ((A+1:ℕ):ℝ) ≤ x) (hxb : x ≤ ((A+L:ℕ):ℝ)) :
      β*h*P^3 ≤ deriv g x ∧ deriv g x ≤ 1-β*h*P^3 := by
    rw [show deriv g x = _ from shift_derivative ..,add_zero]
    have hpx := ha.trans hxa
    have hx := hP.le.trans hpx
    have hu := mul_le_mul_of_nonneg_left (slope_le hP.le hh.le hhP hx (hxb.trans hb))
      (show 0 ≤ β*h by positivity)
    constructor
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hs := pow_le_pow_left₀ hP.le hpx 3
      unfold slope
      nlinarith only [hs,pow_nonneg hx 3,mul_nonneg hh.le (sq_nonneg x),
        mul_nonneg (sq_nonneg (h:ℝ)) hx,pow_nonneg hh.le 3]
    · nlinarith only [hu,hsmall]
  have he := KusminLandau.continuous_estimate (A+1) (A+L) hab g hg hmon _ hl hl' hband
  change ‖∑ n ∈ Icc (A+1) (A+L),Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/(β*h*P^3) at he
  have heq (n : ℕ) : e (shiftPhase β h n)=Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold e g;simp;congr 1;ring
  rw [show Ioc A (A+L)=Icc (A+1) (A+L) by ext;simp]
  simp_rw [heq]
  apply he.trans
  apply (div_le_div_iff₀ hl hden).mpr
  linarith

theorem central_shift (h : ℤ) {P β : ℝ} {A L : ℕ}
    (hP : 0 < P) (hh : 0 < (h:ℝ)) (hhP : (h:ℝ) ≤ P)
    (ha : P ≤ ((A+1:ℕ):ℝ)) (hb : ((A+L:ℕ):ℝ) ≤ 2*P) (hsmall : |β| *h*P^3 ≤ 1/650) :
    ‖∑ n ∈ Ioc A (A+L),e (shiftPhase β h n)‖ ≤ 4*P/(1+|β| *h*P^4) := by
  rcases le_total 0 β with hβ|hβ
  · rw [abs_of_nonneg hβ] at hsmall ⊢
    exact central_positive h hP hh hhP hβ ha hb hsmall
  rw [abs_of_nonpos hβ] at hsmall ⊢
  have he (n : ℕ) : e (shiftPhase β h n)=star (e (shiftPhase (-β) h n)) := by
    rw [star_e];congr 1;unfold shiftPhase;ring
  simp_rw [he]
  rw [←star_sum,norm_star]
  exact central_positive h hP hh hhP (neg_nonneg.mpr hβ) ha hb hsmall

end KawadaWooley.QuinticVaughanLocal
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset QuinticVaughanLocal QuinticVaughanLifting QuarticPruning
open AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.AdditiveNumberTheory
open QuinticVaughanMinor (shiftPhase)
open scoped Classical

def slice (P α : ℝ) (h : ℤ) :=
  ∑ x ∈ Ioc (sliceStart P h) (sliceStart P h+sliceLength P h),AnalyticNumberTheory.ExponentialSums.e (shiftPhase α h x)

theorem signed_slice_norm (P α : ℝ) (h : ℤ) :
    ‖slice P α h‖=‖slice P α (h.natAbs:ℤ)‖ := by
  rcases le_or_gt 0 h with hn|hn
  · rw [Int.natCast_natAbs,abs_of_nonneg hn]
  let u := h.natAbs
  have he : h=-(u:ℤ) := by dsimp [u];rw [Int.natCast_natAbs,abs_of_neg hn,neg_neg]
  have hstar : slice P α (-(u:ℤ))=star (slice P α (u:ℤ)) := by
    rw [slice,slice,star_sum]
    symm
    apply sum_bij (fun x _ => x+u)
    · intro x hx
      simp only [sliceStart,sliceLength,Int.neg_neg,Int.toNat_natCast,Int.toNat_neg_natCast,
        Nat.add_zero,Nat.sub_zero,mem_Ioc] at hx ⊢
      omega
    · intro x hx y hy hxy
      omega
    · intro y hy
      refine ⟨y-u,?_,?_⟩
      all_goals simp only [sliceStart,sliceLength,Int.neg_neg,Int.toNat_natCast,Int.toNat_neg_natCast,
        Nat.add_zero,Nat.sub_zero,mem_Ioc] at hy ⊢
      all_goals omega
    · intro x hx
      rw [AnalyticNumberTheory.ExponentialSums.star_e]
      congr 1
      dsimp [shiftPhase]
      push_cast
      ring
  calc
    ‖slice P α h‖ = ‖star (slice P α (u:ℤ))‖ := congrArg norm ((congrArg (slice P α) he).trans hstar)
    _ = _ := norm_star _

private theorem shift_gcd_le {q : ℕ} (hq : 0 < q) (a h : ℤ) (ha : a.natAbs.Coprime q) :
    (5*a*h).natAbs.gcd q ≤ 5*(q.gcd h.natAbs) := by
  have he : (5*a*h).natAbs=a.natAbs*(5*h.natAbs) := by simp [Int.natAbs_mul];ring
  rw [he,Nat.Coprime.gcd_mul_left_cancel _ ha]
  have hdiv := gcd_mul_dvd_mul_gcd q 5 h.natAbs
  change q.gcd (5*h.natAbs) ∣ q.gcd 5*q.gcd h.natAbs at hdiv
  rw [Nat.gcd_comm]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left 5 hq) (Nat.gcd_pos_of_pos_left _ hq)) hdiv).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide : 0 < 5) (Nat.gcd_dvd_right q 5)))

theorem individual_major {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {q : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q →
      ∀ (P β : ℝ) (h : ℕ), 0 < P → 0 < h → (h:ℝ) ≤ P → |β| *h*P^3*q ≤ 1/650 →
      ‖slice P ((a:ℝ)/q+β) (h:ℤ)‖ ≤
        C*(q.gcd h:ℝ)*((q:ℝ)^(-1/4+ε)*P/(1+|β| *h*P^4)+(q:ℝ)^(7/8+ε)*(1+Real.log q)) := by
  obtain ⟨C,hC,hzero⟩ := zero_coefficient_gcd hε
  obtain ⟨E,hE,herr⟩ := shift_approximation hε
  refine ⟨20*C+5*E,by positivity,?_⟩
  intro q _ a ha P β h hP hh hhP hβ
  let A := sliceStart P (h:ℤ)
  let L := sliceLength P (h:ℤ)
  have hq := NeZero.pos q
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hA : P ≤ ((A+1:ℕ):ℝ) := by simpa [A,sliceStart] using (Nat.lt_floor_add_one P).le
  have hAL : ((A+L:ℕ):ℝ) ≤ 2*P := by
    have hp := Nat.floor_mono (by linarith : P ≤ 2*P)
    have hN : A+L ≤ ⌊2*P⌋₊ := by dsimp [A,L,sliceStart,sliceLength];simp;omega
    exact (show ((A+L:ℕ):ℝ) ≤ (⌊2*P⌋₊:ℕ) by exact_mod_cast hN).trans (Nat.floor_le (by positivity))
  have hb : |β| *h*P^3 ≤ 1/650 := by
    exact (le_mul_of_one_le_right (by positivity) hq1).trans hβ
  let d := (5*a*(h:ℤ)).natAbs.gcd q
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right (5*a*(h:ℤ)).natAbs hq
  have hd (e : ℝ) (he : e ≤ 1) : (d:ℝ)^e ≤ 5*(q.gcd h:ℝ) := by
    have hx : d ≤ 5*q.gcd h := by simpa [d] using shift_gcd_le hq a (h:ℤ) ha
    exact (Real.rpow_le_rpow_of_exponent_le hd1 he).trans ((Real.rpow_one _).le.trans (by exact_mod_cast hx))
  have hZ := hzero a (h:ℤ) (q := q)
  have hE' := herr a (h:ℤ) A L P β hP (by exact_mod_cast hh.le) (by exact_mod_cast hhP) hAL (by simpa using hβ)
  have hI := central_shift (h:ℤ) hP (by exact_mod_cast hh) (by exact_mod_cast hhP) hA hAL (by simpa using hb)
  let v := slice P β (h:ℤ)
  let u := (q:ℂ)⁻¹*coeff a (h:ℤ) (0:ZMod q)
  change ‖slice P ((a:ℝ)/q+β) (h:ℤ)-u*v‖ ≤ E*(q:ℝ)^(7/8+ε)*(d:ℝ)^(1/8:ℝ)*(1+Real.log q) at hE'
  have hlog : 0 ≤ 1+Real.log q := by linarith [Real.log_nonneg hq1]
  have hden : 0 < 1+|β| *h*P^4 := by positivity
  have hu : ‖u‖ ≤ (5*C)*(q.gcd h:ℝ)*(q:ℝ)^(-1/4+ε) := by
    dsimp [u]
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (hZ.trans (mul_le_mul_of_nonneg_left (hd _ (by norm_num)) (by positivity))) (by positivity : 0 ≤ (q:ℝ)⁻¹)).trans_eq
    have hx : (q:ℝ)⁻¹*(q:ℝ)^(3/4+ε)=(q:ℝ)^(-1/4+ε) := by
      rw [←Real.rpow_neg_one,←Real.rpow_add hqr];congr 1;ring
    linear_combination C*(5*(q.gcd h:ℝ))*hx
  have hI' : ‖v‖ ≤ 4*P/(1+|β| *h*P^4) := by simpa [v,slice,A,L] using hI
  have hmain := mul_le_mul hu hI' (norm_nonneg _) (by positivity)
  rw [←norm_mul] at hmain
  have he' := hE'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd _ (by norm_num)) (by positivity)) hlog)
  have ht := norm_sub_norm_le (slice P ((a:ℝ)/q+β) (h:ℤ)) (u*v)
  have hn₁ : 0 ≤ (q.gcd h:ℝ)*(q:ℝ)^(-1/4+ε)*P/(1+|β| *h*P^4) := by positivity
  have hn₂ : 0 ≤ (q.gcd h:ℝ)*(q:ℝ)^(7/8+ε)*(1+Real.log q) := by positivity
  let U := (q.gcd h:ℝ)*(q:ℝ)^(-1/4+ε)*P/(1+|β| *h*P^4)
  let V := (q.gcd h:ℝ)*(q:ℝ)^(7/8+ε)*(1+Real.log q)
  have hU : 0 ≤ E*U := mul_nonneg hE.le hn₁
  have hV : 0 ≤ C*V := mul_nonneg hC.le hn₂
  calc
    _ ≤ ‖slice P ((a:ℝ)/q+β) (h:ℤ)-u*v‖+‖u*v‖ := by linarith only [ht]
    _ ≤ _ := add_le_add he' hmain
    _ = 5*E*V+20*C*U := by dsimp [U,V];ring
    _ ≤ (20*C+5*E)*(U+V) := by linarith only [hU,hV]
    _ = _ := by dsimp [U,V];ring

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset QuinticVaughanLocal QuarticPruning
open scoped Classical

/-- Vaughan's small-denominator envelope, with the full dependence on the displacement
retained in the untwisted term. A single uniform remainder covers all other modes. -/
theorem major_kernel {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ), a.natAbs.Coprime q →
      ∀ {P W β : ℝ},0 < P → (H:ℝ) ≤ P → ⌊cutoff P W⌋ ≤ (H:ℤ) → |β| *H*P^3*q ≤ 1/650 →
      ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ C*(q.divisors.card:ℝ)*(1+Real.log H)*H*
        ((q:ℝ)^(-1/4+ε)*P/(1+|β| *H*P^4)+(q:ℝ)^(7/8+ε)*(1+Real.log q)) := by
  obtain ⟨C,hC,hs⟩ := individual_major hε
  refine ⟨2*C,by positivity,?_⟩
  intro q H _ a ha P W β hp hHP hcut hβ
  let A := (q:ℝ)^(-1/4+ε)*P
  let E := (q:ℝ)^(7/8+ε)*(1+Real.log q)
  let t := |β| *P^4
  let f (n : ℕ) := C*(q.gcd n:ℝ)*(A/(1+t*n)+E)
  have hlogq : 0 ≤ 1+Real.log q := by linarith [Real.log_natCast_nonneg q]
  have hE : 0 ≤ E := by dsimp [E];positivity
  have hA : 0 ≤ A := by dsimp [A];positivity
  have ht : 0 ≤ t := by dsimp [t];positivity
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f];positivity
  have hn (h : ℤ) (hh : h∈allowedShifts P W) : h ≠ 0 ∧ h.natAbs ≤ H := by
    obtain ⟨h0,hb⟩ := mem_erase.mp hh
    obtain ⟨hl,hu⟩ := mem_Icc.mp hb
    exact ⟨h0,by omega⟩
  have hsingle (h : ℤ) (hh : h∈allowedShifts P W) : ‖slice P ((a:ℝ)/q+β) h‖ ≤ f h.natAbs := by
    obtain ⟨h0,hH⟩ := hn h hh
    have hH' : (h.natAbs:ℝ) ≤ H := by exact_mod_cast hH
    have hsm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH' (abs_nonneg β)) (by positivity : 0 ≤ P^3)) (Nat.cast_nonneg q)).trans hβ
    rw [signed_slice_norm]
    have := hs a ha P β h.natAbs hp (Int.natAbs_pos.mpr h0) (hH'.trans hHP) hsm
    simpa [f,t,E,A,mul_assoc,mul_left_comm,mul_comm] using this
  rw [kernel_as_slices]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hsingle).trans
  apply (sum_abs_shifts hn f hf).trans
  have hgcd := sum_gcd_damped (H := H) (NeZero.pos q) (le_refl (0:ℝ))
  simp only [zero_mul,add_zero,div_one] at hgcd
  have hdam := sum_gcd_damped (H := H) (NeZero.pos q) ht
  have hsplit : (∑ n ∈ Icc 1 H, f n) =
      (C*A)*(∑ n ∈ Icc 1 H,(q.gcd n:ℝ)/(1+t*n))+(C*E)*∑ n ∈ Icc 1 H,(q.gcd n:ℝ) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [f]
    ring
  rw [hsplit]
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hdam (by positivity : 0 ≤ C*A))
    (mul_le_mul_of_nonneg_left hgcd (by positivity : 0 ≤ C*E))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  dsimp [A,E,t]
  ring

end KawadaWooley.QuinticVaughanShift
end
end

section
noncomputable section
namespace KawadaWooley.QuinticVaughanShift
open Finset QuarticDifference
open scoped Classical

/-- A uniform subtraction bounds the nonzero twists on every outer major arc.
The remaining term carries the full quarter power of its denominator. -/
theorem kernel_excess_power {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ C : ℝ,0 < C ∧ ∀ {q H : ℕ} [NeZero q] (a : ℤ),a.natAbs.Coprime q →
      ∀ {P W β X : ℝ}, 0 < P → 0 < H → (H:ℝ) ≤ P → P ≤ X → (q:ℝ) ≤ X →
      (H:ℝ) ≤ D*X^(1/8:ℝ) → ⌊cutoff P W⌋ ≤ (H:ℤ) → |β| *H*P^3*q ≤ 1/650 →
      max 0 (‖shortKernel P W ((a:ℝ)/q+β)‖-C*X^(1+ε)) ≤
        C*X^ε*(q:ℝ)^(-1/4:ℝ)*(P*H)/(1+|β| *H*P^4) := by
  let δ := ε/4
  have hδ : 0 < δ := by dsimp [δ];positivity
  obtain ⟨C,hC,hw⟩ := major_kernel hδ
  obtain ⟨B,hB,hdiv⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hδ
  let A := 1+δ⁻¹
  have hA : 0 < A := by dsimp [A];positivity
  let K := C*B*A*(1+A*D)
  have hK : 0 < K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  intro q H _ a ha P W β X hp hH hHP hPX hqX hHX hcut hβ
  have hq := NeZero.pos q
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hH1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hx1 : 1 ≤ X := hq1.trans hqX
  have hx : 0 < X := zero_lt_one.trans_le hx1
  have hqr : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hlog (n : ℕ) (hn : 1 ≤ (n:ℝ)) (hnX : (n:ℝ) ≤ X) : 1+Real.log n ≤ A*X^δ := by
    have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hnX hδ.le
    have hXδ := Real.one_le_rpow hx1 hδ.le
    dsimp [A]
    rw [div_eq_mul_inv] at hh
    nlinarith only [hh,hXδ,mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hδ.le)]
  have hτ := (hdiv q hq).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hqr.le hqX hδ.le) hB.le)
  let d := 1+|β| *H*P^4
  have hd : 0 < d := by dsimp [d];positivity
  have hlH : 0 ≤ 1+Real.log H := by linarith [Real.log_natCast_nonneg H]
  have hlq : 0 ≤ 1+Real.log q := by linarith [Real.log_natCast_nonneg q]
  let M := C*(q.divisors.card:ℝ)*(1+Real.log H)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) hlH
  have hM' : M ≤ C*(B*X^δ)*(A*X^δ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hτ hC.le) (hlog H hH1 (hHP.trans hPX)) hlH (by positivity)
  have h₁ : M*(q:ℝ)^(-1/4+δ) ≤ K*X^ε*(q:ℝ)^(-1/4:ℝ) := by
    rw [Real.rpow_add hqr]
    have he := mul_le_mul hM' (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hqr.le hqX hδ.le) (by positivity : 0 ≤ (q:ℝ)^(-1/4:ℝ))) (by positivity) (by positivity)
    apply he.trans
    have hpow : X^δ*X^δ*X^δ ≤ X^ε := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      dsimp [δ];linarith
    have hconst : C*B*A ≤ K := le_mul_of_one_le_right (by positivity) (by linarith only [mul_pos hA hD])
    calc
      _ = (C*B*A)*(X^δ*X^δ*X^δ)*(q:ℝ)^(-1/4:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hconst hpow (by positivity) hK.le) (by positivity)
  have h₂ : M*H*((q:ℝ)^(7/8+δ)*(1+Real.log q)) ≤ K*X^(1+ε) := by
    have he := mul_le_mul (mul_le_mul hM' hHX (Nat.cast_nonneg H) (by positivity))
      (mul_le_mul (Real.rpow_le_rpow hqr.le hqX (by linarith : 0 ≤ 7/8+δ)) (hlog q hq1 hqX) hlq (by positivity))
      (mul_nonneg (Real.rpow_nonneg hqr.le _) hlq) (by positivity)
    apply he.trans
    have hpow : X^δ*X^δ*X^(1/8:ℝ)*X^(7/8+δ)*X^δ=X^(1+ε) := by
      rw [←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx,←Real.rpow_add hx]
      dsimp [δ];congr 1;ring
    calc
      _ = C*B*A*(A*D)*(X^δ*X^δ*X^(1/8:ℝ)*X^(7/8+δ)*X^δ) := by ring
      _ ≤ _ := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : A*D ≤ 1+A*D) (by positivity)) (by positivity)
  have hraw := hw a ha hp hHP hcut hβ
  change ‖shortKernel P W ((a:ℝ)/q+β)‖ ≤ M*H*((q:ℝ)^(-1/4+δ)*P/d+(q:ℝ)^(7/8+δ)*(1+Real.log q)) at hraw
  apply max_le (by positivity)
  have hmain := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ P*H/d by positivity)
  change _ ≤ K*X^ε*(q:ℝ)^(-1/4:ℝ)*(P*H)/d
  have heq : M*H*((q:ℝ)^(-1/4+δ)*P/d+(q:ℝ)^(7/8+δ)*(1+Real.log q)) =
      M*(q:ℝ)^(-1/4+δ)*(P*H/d)+M*H*((q:ℝ)^(7/8+δ)*(1+Real.log q)) := by ring
  rw [heq] at hraw
  have hh := hraw.trans (add_le_add hmain h₂)
  apply (sub_le_iff_le_add).mpr
  convert hh using 1 <;> ring

end KawadaWooley.QuinticVaughanShift
end
end
