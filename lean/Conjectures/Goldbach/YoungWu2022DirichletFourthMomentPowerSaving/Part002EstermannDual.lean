import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic
import Mathlib.NumberTheory.LSeries.Convolution
import Conjectures.SieveParity.KloostermanGeneralWeilBound
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Cuts.Taskaff37cc2582121318628cf4b
import Conjectures.Goldbach.ReciprocalChordSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

-- EstermannDual
section
open Complex Finset HurwitzZeta
namespace YoungWu

noncomputable def residueL {q : ℕ} [NeZero q] (r : ZMod q) (s : ℂ) : ℂ :=
  (q:ℂ)^(-s)*hurwitzZeta (ZMod.toAddCircle r) s

noncomputable def additiveL {q : ℕ} [NeZero q] (r : ZMod q) (s : ℂ) : ℂ :=
  ZMod.LFunction (fun n => ZMod.stdAddChar (r*n)) s

noncomputable def estermann {q : ℕ} [NeZero q] (a : ZMod q) (s t : ℂ) : ℂ :=
  ∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar (a*u*v)*residueL u s*residueL v t

lemma additiveL_residues {q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) :
    additiveL a s = ∑ r : ZMod q,ZMod.stdAddChar (a*r)*residueL r s := by
  simp only [additiveL,ZMod.LFunction,residueL,mul_sum]
  apply sum_congr rfl; intro r _; ring

theorem bilinear_phase_transform {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x y : ZMod q) :
    (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v+u*x+v*y)) =
      (q:ℂ)*ZMod.stdAddChar (-((↑a⁻¹:ZMod q)*x*y)) := by
  classical
  have row (u : ZMod q) :
      (∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v+u*x+v*y)) =
        if u = -(↑a⁻¹:ZMod q)*y then (q:ℂ)*ZMod.stdAddChar (u*x) else 0 := by
    have e (v : ZMod q) : (a:ZMod q)*u*v+u*x+v*y=u*x+v*((a:ZMod q)*u+y) := by ring
    simp_rw [e,AddChar.map_add_eq_mul,← mul_sum]
    have h := AddChar.sum_mulShift ((a:ZMod q)*u+y) (ZMod.isPrimitive_stdAddChar q)
    simp only [ZMod.card,Nat.cast_ite,Nat.cast_zero] at h
    rw [h]
    have hz : (a:ZMod q)*u+y=0 ↔ u= -(↑a⁻¹:ZMod q)*y := by
      constructor
      · intro h
        have e := congrArg ((↑a⁻¹:ZMod q)*·) (eq_neg_of_add_eq_zero_left h)
        simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_neg,neg_mul] using e
      · intro he; rw [he]; simp [← mul_assoc]
    simp only [hz]; split_ifs <;> ring
  simp_rw [row]
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]
  congr 2
  ring

theorem additiveL_dual {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (b c : ZMod q) (s t : ℂ) :
    (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v)*additiveL (b*u) s*additiveL (c*v) t) =
      (q:ℂ)*estermann (-(↑a⁻¹:ZMod q)*b*c) s t := by
  classical
  let F (u v x y : ZMod q) := ZMod.stdAddChar ((a:ZMod q)*u*v+u*(b*x)+v*(c*y)) *
        residueL x s*residueL y t
  have e (u v : ZMod q) :
      ZMod.stdAddChar ((a:ZMod q)*u*v)*additiveL (b*u) s*additiveL (c*v) t = ∑ x,∑ y,F u v x y := by
    simp_rw [additiveL_residues,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    dsimp only [F]; simp only [AddChar.map_add_eq_mul]
    rw [show b*u*x=u*(b*x) by ring,show c*v*y=v*(c*y) by ring]; ring
  simp_rw [e]
  calc
    _ = ∑ x : ZMod q,∑ y : ZMod q,∑ u : ZMod q,∑ v : ZMod q,F u v x y := by
      conv_lhs => enter [2,u]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      conv_lhs => enter [2,u]; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      simp only [estermann,mul_sum]; apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      dsimp only [F]; simp_rw [← sum_mul]; rw [bilinear_phase_transform]
      rw [show -((↑a⁻¹:ZMod q)*(b*x)*(c*y)) = (-(↑a⁻¹:ZMod q)*b*c)*x*y by ring]; ring

end YoungWu
end

-- EstermannSeries
section
open Complex Finset
namespace YoungWu

private def cell {q : ℕ} (u v : ZMod q) : ℂ := if v=u then 1 else 0

private lemma cell_series {q : ℕ} [NeZero q] (u : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => cell u n) s (residueL u s) := by
  have h : ZMod.LFunction (cell u) s = residueL u s := by
    simp [ZMod.LFunction,cell,residueL,ite_mul]
  rw [← h,ZMod.LFunction_eq_LSeries _ hs]
  exact (ZMod.LSeriesSummable_of_one_lt_re _ hs).LSeriesHasSum

private lemma cell_convolution {q : ℕ} [NeZero q] (a : ZMod q) (n : ℕ) :
    (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar (a*u*v)*
      ((LSeries.convolution (fun k : ℕ => cell u k) (fun k : ℕ => cell v k)) n)) =
      (n.divisors.card:ℂ)*ZMod.stdAddChar (a*(n:ZMod q)) := by
  classical
  simp_rw [LSeries.convolution_def,mul_sum]
  conv_lhs => enter [2,u]; rw [sum_comm]
  rw [sum_comm]
  have onePair (d : ℕ × ℕ) (hd : d ∈ n.divisorsAntidiagonal) :
      (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar (a*u*v)*(cell u d.1*cell v d.2)) =
        ZMod.stdAddChar (a*(n:ZMod q)) := by
    have hm := (Nat.mem_divisorsAntidiagonal.mp hd).1
    simp [cell,mul_ite, mul_assoc, ← Nat.cast_mul,hm]
  rw [sum_congr rfl onePair,sum_const,nsmul_eq_mul,← Nat.map_div_right_divisors,card_map]

theorem estermann_divisor_series {q : ℕ} [NeZero q] (a : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (n.divisors.card:ℂ)*ZMod.stdAddChar (a*(n:ZMod q))) s
      (estermann a s s) := by
  let E (u v : ZMod q) := ZMod.stdAddChar (a*u*v)
  let f (u : ZMod q) (n : ℕ) := cell u n
  have h (u v : ZMod q) : HasSum (fun n => E u v * LSeries.term (LSeries.convolution (f u) (f v)) s n)
      (E u v * (residueL u s * residueL v s)) :=
    (show HasSum _ _ from (cell_series u hs).convolution (cell_series v hs)).mul_left _
  have total := hasSum_sum (s := univ) (fun u _ => hasSum_sum (s := univ) (fun v _ => h u v))
  unfold estermann LSeriesHasSum
  simp only [E,← mul_assoc] at total
  apply total.congr_fun; intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn,← mul_div_assoc,← sum_div]
    rw [cell_convolution]

end YoungWu
end

-- EstermannEquation
section
open Complex Finset HurwitzZeta
namespace YoungWu

noncomputable def estGamma (q : ℕ) (s : ℂ) :=
  (q:ℂ)^(s-1)*(2*(Real.pi:ℂ))^(-s)*Gamma s

private def signResidue (q : ℕ) (i : Bool) : ZMod q := if i then -1 else 1

private noncomputable def estPhase (i : Bool) (s : ℂ) : ℂ :=
  if i then exp ((Real.pi:ℂ)*I*s/2) else exp (-(Real.pi:ℂ)*I*s/2)

private lemma residue_one_sub {q : ℕ} [NeZero q] (r : ZMod q) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs₁ : s ≠ 1) :
    residueL r (1-s) = estGamma q s *
      ∑ i : Bool,estPhase i s*additiveL (signResidue q i*r) s := by
  simp only [residueL,hurwitzZeta_one_sub _ hs (Or.inr hs₁),estGamma,Fintype.sum_bool,
    signResidue,estPhase,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]
  simp only [additiveL,ZMod.LFunction_stdAddChar_eq_expZeta _ s (Or.inr hs₁),map_neg,neg_sub]
  ring

theorem estermann_functional_equation {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {s t : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (ht : ∀ n : ℕ, t ≠ -n) (hs₁ : s ≠ 1) (ht₁ : t ≠ 1) :
    estermann (a:ZMod q) (1-s) (1-t) =
      estGamma q s*estGamma q t*(q:ℂ)*
      (((exp (-(Real.pi:ℂ)*I*s/2)*exp (-(Real.pi:ℂ)*I*t/2) +
        exp ((Real.pi:ℂ)*I*s/2)*exp ((Real.pi:ℂ)*I*t/2))*estermann (-(↑a⁻¹:ZMod q)) s t) +
       (exp (-(Real.pi:ℂ)*I*s/2)*exp ((Real.pi:ℂ)*I*t/2) +
        exp ((Real.pi:ℂ)*I*s/2)*exp (-(Real.pi:ℂ)*I*t/2))*estermann (↑a⁻¹:ZMod q) s t) := by
  let A (u v : ZMod q) := ZMod.stdAddChar ((a:ZMod q)*u*v)
  let H (i j : Bool) (u v : ZMod q) :=
    estPhase i s*estPhase j t*(A u v*additiveL (signResidue q i*u) s*additiveL (signResidue q j*v) t)
  have e (u v : ZMod q) :
      A u v*residueL u (1-s)*residueL v (1-t) = estGamma q s*estGamma q t * ∑ i : Bool,∑ j : Bool,H i j u v := by
    rw [residue_one_sub u hs hs₁,residue_one_sub v ht ht₁]
    simp only [Fintype.sum_bool,H]; ring
  have hsum (i j : Bool) :
      (∑ u : ZMod q,∑ v : ZMod q,H i j u v) =
        estPhase i s*estPhase j t*((q:ℂ)*estermann (-(↑a⁻¹:ZMod q)*signResidue q i*signResidue q j) s t) := by
    dsimp only [H,A]; simp_rw [← mul_sum]; rw [additiveL_dual]
  change (∑ u : ZMod q,∑ v : ZMod q,A u v*residueL u (1-s)*residueL v (1-t)) = _
  simp_rw [e,← mul_sum]
  have reord : (∑ u : ZMod q,∑ v : ZMod q,∑ i : Bool,∑ j : Bool,H i j u v) =
      ∑ i : Bool,∑ j : Bool,∑ u : ZMod q,∑ v : ZMod q,H i j u v := by
    conv_lhs => enter [2,u]; rw [sum_comm]
    rw [sum_comm]; apply sum_congr rfl; intro i _
    conv_lhs => enter [2,u]; rw [sum_comm]
    rw [sum_comm]
  rw [reord]
  simp only [hsum,Fintype.sum_bool,estPhase,signResidue,ite_true,Bool.false_eq_true,ite_false,
    mul_one,mul_neg,neg_neg]; ring

end YoungWu
end

-- EstermannKloosterman
section
open Complex Finset
namespace YoungWu

noncomputable def estKloosterman {q : ℕ} [NeZero q] (r m : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (r*(u:ZMod q)+m*(↑u⁻¹:ZMod q))

noncomputable def estDualSum {q : ℕ} [NeZero q] (r b : ZMod q) (s : ℂ) : ℂ :=
  ∑ u : (ZMod q)ˣ,ZMod.stdAddChar (r*(u:ZMod q))*estermann (b*(↑u⁻¹:ZMod q)) s s

theorem est_dual_kloosterman_series {q : ℕ} [NeZero q] (r b : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (n.divisors.card:ℂ)*estKloosterman r (b*n)) s (estDualSum r b s) := by
  let H (u : (ZMod q)ˣ) (n : ℕ) := (n.divisors.card:ℂ)*ZMod.stdAddChar (b*(↑u⁻¹:ZMod q)*(n:ZMod q))
  have hs' (u : (ZMod q)ˣ) (_ : u ∈ (univ : Finset (ZMod q)ˣ)) :
      HasSum (fun n => ZMod.stdAddChar (r*(u:ZMod q))*LSeries.term (H u) s n)
        (ZMod.stdAddChar (r*(u:ZMod q))*estermann (b*(↑u⁻¹:ZMod q)) s s) :=
    (show HasSum _ _ from estermann_divisor_series (b*(↑u⁻¹:ZMod q)) hs).mul_left _
  apply (hasSum_sum hs').congr_fun; intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn,← mul_div_assoc,← sum_div,estKloosterman,mul_sum,H]
    apply congrArg (· / (n:ℂ)^s)
    apply sum_congr rfl; intro u _
    rw [AddChar.map_add_eq_mul,show b*(n:ZMod q)*(↑u⁻¹:ZMod q)=b*(↑u⁻¹:ZMod q)*n by ring]
    ring

theorem est_primitive_reciprocity {q : ℕ} [NeZero q] (r : ZMod q) {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -n) (hs₁ : s ≠ 1) :
    (∑ u : (ZMod q)ˣ,ZMod.stdAddChar (r*(u:ZMod q))*estermann (u:ZMod q) (1-s) (1-s)) =
      (estGamma q s)^2*(q:ℂ)*((exp (-(Real.pi:ℂ)*I*s)+exp ((Real.pi:ℂ)*I*s))*estDualSum r (-1) s +
        2*estDualSum r 1 s) := by
  let z := (Real.pi:ℂ)*I*s/2
  have hp : exp z*exp z = exp ((Real.pi:ℂ)*I*s) := by rw [← exp_add]; congr 1; dsimp [z]; ring
  have hm : exp (-z)*exp (-z) = exp (-(Real.pi:ℂ)*I*s) := by rw [← exp_add]; congr 1; dsimp [z]; ring
  have hx : -(Real.pi:ℂ)*I*s/2 = -z := by dsimp [z]; ring
  unfold estDualSum
  have hmixed : exp (-z)*exp z = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  have hmixed' : exp z*exp (-z) = 1 := by rw [mul_comm,hmixed]
  let K := (estGamma q s)^2*(q:ℂ)
  let C := exp (-(Real.pi:ℂ)*I*s)+exp ((Real.pi:ℂ)*I*s)
  have eqn (u : (ZMod q)ˣ) : estermann (u:ZMod q) (1-s) (1-s) =
      K*(C*estermann (-(↑u⁻¹:ZMod q)) s s+2*estermann (↑u⁻¹:ZMod q) s s) := by
    rw [estermann_functional_equation _ hs hs hs₁ hs₁,hx]
    change _*((exp (-z)*exp (-z)+exp z*exp z)*_+(exp (-z)*exp z+exp z*exp (-z))*_) = _
    rw [hp,hm,hmixed,hmixed']; dsimp only [K,C]; ring
  change _ = K*(C*_+2*_)
  simp only [eqn,neg_one_mul,one_mul,mul_add,mul_sum,sum_add_distrib]
  apply congrArg₂ (· + ·)
  all_goals
    apply sum_congr rfl
    intro u _
    ring

end YoungWu
end

-- RamanujanProjection
section
open Complex Finset
namespace YoungWu

private def reducedNumerators (q : ℕ) := (range q).filter (fun a => q.Coprime a)

private lemma gcd_fibre {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) (F : ℝ → ℂ) :
    (∑ a ∈ (range q).filter (fun a => q.gcd a = d), F ((a:ℝ)/q)) =
      ∑ b ∈ reducedNumerators (q/d), F ((b:ℝ)/(q/d:ℕ)) := by
  obtain ⟨Q,rfl⟩ := hd
  have hd' : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hq.ne')
  rw [Nat.mul_div_cancel_left Q hd']
  symm
  apply sum_bij (fun b _ => d*b)
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb₁) hd'),
      by rw [Nat.gcd_mul_left,hb₂.gcd_eq_one,mul_one]⟩
  · intro b _ c _ he; exact Nat.eq_of_mul_eq_mul_left hd' he
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    have hdiv : d ∣ a := ha₂ ▸ Nat.gcd_dvd_right _ _
    obtain ⟨b,rfl⟩ := hdiv
    refine ⟨b,mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hd').mp (mem_range.mp ha₁)),?_⟩,rfl⟩
    rw [Nat.gcd_mul_left] at ha₂
    exact (Nat.mul_eq_left hd'.ne').mp ha₂
  · intro b _; congr 1; push_cast
    field_simp

theorem sum_reduced_denominators {q : ℕ} (hq : 0 < q) (F : ℝ → ℂ) :
    (∑ a ∈ range q,F ((a:ℝ)/q)) =
      ∑ d ∈ q.divisors,∑ a ∈ reducedNumerators d,F ((a:ℝ)/d) := by
  have hm (a : ℕ) (_ : a ∈ range q) : q.gcd a ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm (fun a => F ((a:ℝ)/q))]
  conv_rhs => rw [← Nat.sum_div_divisors q (fun d => ∑ a ∈ reducedNumerators d,F ((a:ℝ)/d))]
  exact sum_congr rfl (fun d hd => gcd_fibre hq (Nat.dvd_of_mem_divisors hd) F)

noncomputable def ramPhase (q : ℕ) (k : ℤ) : ℂ :=
  ∑ a ∈ reducedNumerators q,exp ((2*(Real.pi:ℂ)*I)*(k:ℂ)*(((a:ℝ)/q:ℝ):ℂ))

private lemma phase_eq {q : ℕ} [NeZero q] (k : ℤ) (a : ℕ) :
    exp ((2*(Real.pi:ℂ)*I)*(k:ℂ)*(((a:ℝ)/q:ℝ):ℂ)) = ZMod.stdAddChar ((k:ZMod q)*(a:ZMod q)) := by
  rw [show (k:ZMod q)*(a:ZMod q)=((k*(a:ℤ):ℤ):ZMod q) by push_cast; rfl,ZMod.stdAddChar_coe]
  push_cast; congr 1; ring

theorem ram_phase_units {q : ℕ} [NeZero q] (k : ℤ) : ramPhase q k =
    ∑ u : (ZMod q)ˣ,ZMod.stdAddChar ((k:ZMod q)*(u:ZMod q)) := by
  rw [ramPhase]; simp_rw [phase_eq]
  symm
  apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q).val)
  · intro u _; exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      ((ZMod.unitsEquivCoprime u).property).symm⟩
  · intro u _ v _ e; apply Units.ext; simpa using congrArg (fun n : ℕ => (n:ZMod q)) e
  · intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    have hv := ZMod.val_natCast_of_lt (mem_range.mp ha₁)
    exact ⟨ZMod.unitOfCoprime a ha₂.symm,mem_univ _,hv⟩
  · intro u _; simp

theorem ram_phase_divisors {q : ℕ} [NeZero q] (k : ℤ) :
    (∑ d ∈ q.divisors,ramPhase d k) = if (k:ZMod q)=0 then (q:ℂ) else 0 := by
  rw [show (∑ d ∈ q.divisors,ramPhase d k) = _ from
    (sum_reduced_denominators (NeZero.pos q) (fun x => exp ((2*(Real.pi:ℂ)*I)*(k:ℂ)*(x:ℂ)))).symm]
  simp_rw [phase_eq]
  have h : (∑ a ∈ range q,ZMod.stdAddChar ((k:ZMod q)*(a:ZMod q))) =
      ∑ u : ZMod q,ZMod.stdAddChar ((k:ZMod q)*u) := by
    symm; apply sum_bij (fun u _ => u.val)
    · intro u _; exact mem_range.mpr (ZMod.val_lt _)
    · intro u _ v _ e; simpa using congrArg (fun n : ℕ => (n:ZMod q)) e
    · intro a ha; exact ⟨a,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
    · intro u _; simp
  rw [h]
  simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero,mul_comm _ (k:ZMod q)] using
    AddChar.sum_mulShift (k:ZMod q) (ZMod.isPrimitive_stdAddChar q)

end YoungWu
end

-- EstermannPole
section
open Complex Finset HurwitzZeta Filter
open scoped Topology
namespace YoungWu

noncomputable def regularResidueL {q : ℕ} [NeZero q] (u : ZMod q) (s : ℂ) :=
  residueL u s-residueL (0:ZMod q) s

noncomputable def regularEstermann {q : ℕ} [NeZero q] (a : ZMod q) (s t : ℂ) : ℂ :=
  ∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar (a*u*v)*regularResidueL u s*regularResidueL v t

theorem regular_residue_entire {q : ℕ} [NeZero q] (u : ZMod q) : Differentiable ℂ (regularResidueL u) := by
  have he : regularResidueL u = fun s : ℂ => (q:ℂ)^(-s)*
      (hurwitzZeta (ZMod.toAddCircle u) s-hurwitzZeta (ZMod.toAddCircle (0:ZMod q)) s) := by
    funext s; unfold regularResidueL residueL; ring
  rw [he]
  exact (differentiable_neg.const_cpow (Or.inl (NeZero.ne (q:ℂ)))).mul
    (differentiable_hurwitzZeta_sub_hurwitzZeta _ _)

theorem regular_estermann_entire {q : ℕ} [NeZero q] (a : ZMod q) :
    Differentiable ℂ (fun s => regularEstermann a s s) := by
  intro s; unfold regularEstermann
  apply DifferentiableAt.fun_sum; intro u _
  apply DifferentiableAt.fun_sum; intro v _
  exact ((regular_residue_entire u s).const_mul _).mul (regular_residue_entire v s)

private lemma additive_row {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (u : ZMod q) :
    (∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v)) = if u=0 then (q:ℂ) else 0 := by
  have hb := AddChar.sum_mulShift ((a:ZMod q)*u) (ZMod.isPrimitive_stdAddChar q)
  have he : (a:ZMod q)*u=0 ↔ u=0 := a.isUnit.mul_right_eq_zero
  simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero,he,mul_comm _ ((a:ZMod q)*u)] using hb

private lemma sum_left {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (f : ZMod q → ℂ) :
    (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v)*f u) = (q:ℂ)*f 0 := by
  simp_rw [← sum_mul,additive_row,ite_mul,zero_mul]
  simp

private lemma sum_right {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (f : ZMod q → ℂ) :
    (∑ u : ZMod q,∑ v : ZMod q,ZMod.stdAddChar ((a:ZMod q)*u*v)*f v) = (q:ℂ)*f 0 := by
  rw [sum_comm]
  simpa only [mul_right_comm (a:ZMod q)] using sum_left a f

theorem estermann_polar_part {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (s t : ℂ) :
    estermann (a:ZMod q) s t =
      (q:ℂ)^(1-s-t)*riemannZeta s*riemannZeta t + regularEstermann (a:ZMod q) s t := by
  let E (u v : ZMod q) := ZMod.stdAddChar ((a:ZMod q)*u*v)
  let z (s : ℂ) := residueL (0:ZMod q) s
  have row (u v : ZMod q) : E u v*residueL u s*residueL v t =
      E u v*(residueL u s*z t) + E u v*(z s*residueL v t) - E u v*(z s*z t) +
      E u v*regularResidueL u s*regularResidueL v t := by dsimp [regularResidueL,z]; ring
  have h₁ := sum_left a (fun u => residueL u s*z t)
  have h₂ := sum_right a (fun v => z s*residueL v t)
  have h₃ := sum_left a (fun _ => z s*z t)
  have hz : (q:ℂ)*(z s*z t) = (q:ℂ)^(1-s-t)*riemannZeta s*riemannZeta t := by
    dsimp only [z,residueL]; rw [map_zero,hurwitzZeta_zero]
    have hc : (q:ℂ) ≠ 0 := NeZero.ne _
    rw [show 1-s-t = (1+ -s)+ -t by ring,Complex.cpow_add _ _ hc,Complex.cpow_add _ _ hc,Complex.cpow_one]; ring
  change (∑ u,∑ v,E u v*residueL u s*residueL v t) = _
  simp_rw [row,sum_add_distrib,sum_sub_distrib]
  simp_rw [sum_add_distrib]
  rw [h₁,h₂,h₃]
  change (q:ℂ)*(z s*z t)+(q:ℂ)*(z s*z t)-(q:ℂ)*(z s*z t)+_ = _
  rw [hz]; simp only [add_sub_cancel_right]; rfl

end YoungWu
end

-- EstermannLaurent
section
open Complex
namespace YoungWu

noncomputable def estermannNumerator {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (s : ℂ) : ℂ :=
  (q:ℂ)^(1-s-s)*riemannZeta₁ s^2+(s-1)^2*regularEstermann (a:ZMod q) s s

lemma estermann_numerator_eq {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {s : ℂ} (hs : s ≠ 1) :
    estermannNumerator a s = (s-1)^2*estermann (a:ZMod q) s s := by
  rw [estermannNumerator,estermann_polar_part,riemannZeta_eq_inv_sub_mul hs]
  field_simp [sub_ne_zero.mpr hs]

lemma estermann_numerator_entire {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    Differentiable ℂ (estermannNumerator a) := by
  have h : Differentiable ℂ (fun s : ℂ => (q:ℂ)^(1-s-s)) :=
    (((differentiable_const (1:ℂ)).sub differentiable_id).sub differentiable_id).const_cpow (Or.inl (NeZero.ne _))
  exact (h.mul (differentiable_riemannZeta₁.pow 2)).add
    (((differentiable_id.sub (differentiable_const (1:ℂ))).pow 2).mul (regular_estermann_entire _))

@[simp] lemma estermann_numerator_one {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    estermannNumerator a 1 = (q:ℂ)⁻¹ := by simp [estermannNumerator,Complex.cpow_neg]

end YoungWu
end

-- ProgressionDivisors
section
open Complex Finset
namespace YoungWu

noncomputable def primitiveEst (d : ℕ) (r : ℤ) (s : ℂ) : ℂ :=
  if hd : d=0 then 0 else
    letI : NeZero d := ⟨hd⟩
    ∑ u : (ZMod d)ˣ,ZMod.stdAddChar (-(r:ZMod d)*(u:ZMod d))*estermann (u:ZMod d) s s

noncomputable def progressionEst (q : ℕ) (r : ℤ) (s : ℂ) : ℂ :=
  (q:ℂ)⁻¹*∑ d ∈ q.divisors,primitiveEst d r s

lemma primitive_est_series {d : ℕ} [NeZero d] (r : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => (n.divisors.card:ℂ)*ramPhase d ((n:ℤ)-r)) s
      (primitiveEst d r s) := by
  rw [primitiveEst,dite_eq_right (NeZero.ne d)]
  have h (u : (ZMod d)ˣ) (_ : u ∈ (univ : Finset (ZMod d)ˣ)) :=
    (show HasSum (LSeries.term _ s) _ from estermann_divisor_series (u:ZMod d) hs).mul_left
      (ZMod.stdAddChar (-(r:ZMod d)*(u:ZMod d)))
  apply (hasSum_sum h).congr_fun; intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn,← mul_div_assoc,← sum_div,ram_phase_units,mul_sum]
    apply congrArg (·/(n:ℂ)^s); apply sum_congr rfl; intro u _
    have he : (((n:ℤ)-r:ℤ):ZMod d)*(u:ZMod d) = -(r:ZMod d)*(u:ZMod d)+(u:ZMod d)*n := by
      push_cast; ring
    rw [he,AddChar.map_add_eq_mul]; ring

theorem progression_divisor_series {q : ℕ} [NeZero q] (r : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ => if (n:ZMod q)=(r:ZMod q) then (n.divisors.card:ℂ) else 0)
      s (progressionEst q r s) := by
  have h (d : ℕ) (hd : d ∈ q.divisors) :
      HasSum (LSeries.term (fun n : ℕ => (n.divisors.card:ℂ)*ramPhase d ((n:ℤ)-r)) s)
        (primitiveEst d r s) := by
    letI : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
    exact primitive_est_series r hs
  apply ((hasSum_sum h).mul_left (q:ℂ)⁻¹).congr_fun; intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn,← sum_div,← mul_sum,ram_phase_divisors,Int.cast_sub,
      Int.cast_natCast,sub_eq_zero]
    split_ifs <;> simp [field, NeZero.ne (q:ℂ)]

end YoungWu
end

-- LogHarmonics
section
open Finset Real

namespace YoungWu

noncomputable def hurwitzLogTerm (j : ℕ) (x : ℝ) : ℝ := (log x)^j/x

noncomputable def hurwitzLogPrimitive (j : ℕ) (x : ℝ) : ℝ := (log x)^(j+1)/(j+1)

noncomputable def hurwitzLogHarmonic (j N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, hurwitzLogTerm j n

noncomputable def hurwitzLogEnvelope (j : ℕ) (x : ℝ) : ℝ := (1+log x)^j/x

private theorem hz_log_term_nonneg {x : ℝ} (hx : 1 ≤ x) (j : ℕ) :
    0 ≤ hurwitzLogTerm j x := div_nonneg (pow_nonneg (log_nonneg hx) _) (zero_le_one.trans hx)

private theorem hz_log_deriv (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hurwitzLogPrimitive j) (hurwitzLogTerm j x) x := by
  have h := ((Real.hasDerivAt_log hx.ne').pow (j+1)).div_const ((j:ℝ)+1)
  apply h.congr_deriv
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,hurwitzLogTerm]
  field_simp

private theorem hz_log_antitone (j : ℕ) : AntitoneOn (hurwitzLogTerm j) (Set.Ici (exp j)) := by
  cases j with
  | zero =>
    intro x hx y _ hxy
    simp only [hurwitzLogTerm,pow_zero,one_div]
    exact inv_anti₀ ((exp_pos _).trans_le hx) hxy
  | succ j =>
    let d : ℝ := (j:ℝ)+1
    have dp : 0 < d := by dsimp [d];positivity
    have hh := Real.log_div_self_rpow_antitoneOn (inv_pos.mpr dp)
    rw [inv_inv] at hh
    intro x hx y hy hxy
    have xp : 0 < x := (exp_pos _).trans_le hx
    have yp : 0 < y := xp.trans_le hxy
    have l1 : 1 ≤ exp d := Real.one_le_exp dp.le
    simp only [Set.mem_Ici,Nat.cast_add,Nat.cast_one] at hx hy
    have mono := hh hx hy hxy
    have pos : 0 ≤ log y/y^d⁻¹ := div_nonneg (log_nonneg (l1.trans hy)) (rpow_nonneg yp.le _)
    have pw := pow_le_pow_left₀ pos mono (j+1)
    have cancel (z : ℝ) (zp : 0 < z) : (z^d⁻¹)^(j+1)=z := by
      rw [←rpow_mul_natCast zp.le]
      simp only [Nat.cast_add,Nat.cast_one]
      change z^(d⁻¹*d)=z
      rw [inv_mul_cancel₀ dp.ne',rpow_one]
    simpa only [div_pow,cancel x xp,cancel y yp,hurwitzLogTerm] using pw

private theorem hz_log_increment (j : ℕ) {x y : ℝ} (hx : exp j ≤ x) (hxy : x ≤ y) :
    (y-x)*hurwitzLogTerm j y ≤ hurwitzLogPrimitive j y-hurwitzLogPrimitive j x ∧
    hurwitzLogPrimitive j y-hurwitzLogPrimitive j x ≤ (y-x)*hurwitzLogTerm j x := by
  rcases hxy.eq_or_lt with rfl|hl
  · simp
  have der (t : ℝ) (xt : x ≤ t) := hz_log_deriv j ((exp_pos _).trans_le (hx.trans xt))
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (hurwitzLogPrimitive j) (hurwitzLogTerm j) hl
    (fun t ht => (der t ht.1).continuousAt.continuousWithinAt) (fun t ht => der t ht.1.le)
  have e' := (eq_div_iff (sub_pos.mpr hl).ne').mp e
  rw [←e',mul_comm (hurwitzLogTerm j z)]
  exact ⟨mul_le_mul_of_nonneg_left (hz_log_antitone j (hx.trans hz.1.le) (hx.trans hxy) hz.2.le)
    (sub_nonneg.mpr hxy),mul_le_mul_of_nonneg_left (hz_log_antitone j hx (hx.trans hz.1.le) hz.1.le)
    (sub_nonneg.mpr hxy)⟩

private theorem hz_log_step (j N : ℕ) :
    hurwitzLogHarmonic j (N+1)=hurwitzLogHarmonic j N+hurwitzLogTerm j (N+1:ℝ) := by
  simp [hurwitzLogHarmonic,sum_Icc_succ_top]

private theorem hz_log_integer_tail (j L : ℕ) (hL : exp j ≤ (L:ℝ)) :
    ∃ c : ℝ, ∀ N : ℕ,L ≤ N →
      c ≤ hurwitzLogHarmonic j N-hurwitzLogPrimitive j N ∧
      hurwitzLogHarmonic j N-hurwitzLogPrimitive j N ≤ c+hurwitzLogTerm j N := by
  let D (k : ℕ) := hurwitzLogHarmonic j (L+k)-hurwitzLogPrimitive j (L+k:ℕ)
  let w (k : ℕ) := hurwitzLogTerm j (L+k:ℕ)
  have hz (k : ℕ) : exp j ≤ ((L+k:ℕ):ℝ) := hL.trans (by exact_mod_cast Nat.le_add_right L k)
  have step (k : ℕ) : D (k+1) ≤ D k ∧ D k-w k ≤ D (k+1)-w (k+1) := by
    have h := hz_log_increment j (hz k) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))
    dsimp only [D,w]
    rw [←Nat.add_assoc L k 1,hz_log_step]
    push_cast at h ⊢
    rcases h with ⟨h₁,h₂⟩
    simp only [add_sub_cancel_left,one_mul] at h₁ h₂
    constructor <;> linarith
  have am : Antitone D := antitone_nat_of_succ_le fun k => (step k).1
  have bm : Monotone (fun k => D k-w k) := monotone_nat_of_le_succ fun k => (step k).2
  have wn (k : ℕ) : 0 ≤ w k := hz_log_term_nonneg ((one_le_exp (Nat.cast_nonneg j)).trans (hz k)) _
  have bottom (k n : ℕ) : D k-w k ≤ D n := by
    rcases le_total k n with h|h
    · exact (bm h).trans (sub_le_self _ (wn n))
    · exact (sub_le_self _ (wn k)).trans (am h)
  have bdd : BddBelow (Set.range D) := ⟨D 0-w 0,by rintro _ ⟨k,rfl⟩;exact bottom 0 k⟩
  refine ⟨⨅ k, D k, fun N hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨ciInf_le bdd k,sub_le_iff_le_add.mp (le_ciInf (bottom k))⟩

private theorem hz_log_early (j L : ℕ) (c : ℝ) {t : ℝ} (ht : 1 ≤ t) (tl : t ≤ L) :
    |hurwitzLogHarmonic j ⌊t⌋₊-hurwitzLogPrimitive j t-c| ≤
      hurwitzLogHarmonic j L+hurwitzLogPrimitive j L+|c| := by
  have mono : Monotone (hurwitzLogHarmonic j) := monotone_nat_of_le_succ fun n => by
    rw [hz_log_step];exact le_add_of_nonneg_right (hz_log_term_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]) _)
  have hf := mono (Nat.floor_le_of_le tl)
  have h0 : 0 ≤ hurwitzLogHarmonic j ⌊t⌋₊ := by simpa [hurwitzLogHarmonic] using mono (Nat.zero_le ⌊t⌋₊)
  have p0 : 0 ≤ hurwitzLogPrimitive j t := by unfold hurwitzLogPrimitive;positivity [log_nonneg ht]
  have pb : hurwitzLogPrimitive j t ≤ hurwitzLogPrimitive j L := by
    unfold hurwitzLogPrimitive
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (log_nonneg ht) (log_le_log (zero_lt_one.trans_le ht) tl) _) (by positivity)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le c,le_abs_self c]

private theorem hz_log_floor_bound (j : ℕ) :
    ∃ c C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      |hurwitzLogHarmonic j ⌊t⌋₊-hurwitzLogPrimitive j t-c| ≤ C*hurwitzLogEnvelope j t := by
  let L := ⌈exp j⌉₊
  have base : exp j ≤ (L:ℝ) := Nat.le_ceil _
  have L1 := (one_le_exp (Nat.cast_nonneg j)).trans base
  obtain ⟨c,hc⟩ := hz_log_integer_tail j L base
  let A := hurwitzLogHarmonic j L+hurwitzLogPrimitive j L+|c|
  have a0 : 0 ≤ A := (abs_nonneg _).trans (hz_log_early j L c L1 le_rfl)
  let C := max 2 ((L:ℝ)*A)
  have cp : 0 ≤ C := (by norm_num : (0:ℝ)≤2).trans (le_max_left ..)
  refine ⟨c,C,cp,fun t ht => ?_⟩
  have tp := zero_lt_one.trans_le ht
  have env : 0 ≤ hurwitzLogEnvelope j t := by unfold hurwitzLogEnvelope;positivity [log_nonneg ht]
  by_cases large : (L:ℝ) ≤ t
  · let N := ⌊t⌋₊
    have nl : L ≤ N := Nat.le_floor large
    have nr : (N:ℝ) ≤ t := Nat.floor_le tp.le
    have nr1 : 1 ≤ (N:ℝ) := L1.trans (Nat.cast_le.mpr nl)
    have np := zero_lt_one.trans_le nr1
    have up : t < (N:ℝ)+1 := Nat.lt_floor_add_one t
    have hi := hc N nl
    have inc := hz_log_increment j (base.trans (Nat.cast_le.mpr nl)) nr
    have w0 := hz_log_term_nonneg nr1 j
    have ft0 := hz_log_term_nonneg ht j
    have p0 : 0 ≤ hurwitzLogPrimitive j t-hurwitzLogPrimitive j N := (mul_nonneg (sub_nonneg.mpr nr) ft0).trans inc.1
    have p1 := inc.2.trans (mul_le_of_le_one_left w0 (by linarith : t-(N:ℝ) ≤ 1))
    have bound : |hurwitzLogHarmonic j N-hurwitzLogPrimitive j t-c| ≤ hurwitzLogTerm j N :=
      abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
    have pw := pow_le_pow_left₀ (log_nonneg nr1) (show log (N:ℝ) ≤ 1+log t by linarith [log_le_log np nr]) j
    have inv : (1:ℝ)/N ≤ 2/t := (div_le_div_iff₀ np tp).mpr (by linarith)
    apply bound.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left (2:ℝ) ((L:ℝ)*A)) env)
    unfold hurwitzLogTerm hurwitzLogEnvelope
    calc
      _ = (log (N:ℝ))^j*(1/(N:ℝ)) := by ring
      _ ≤ (1+log t)^j*(2/t) := mul_le_mul pw inv (by positivity) (by positivity [log_nonneg ht])
      _ = _ := by ring
  · have tl := le_of_not_ge large
    have b := hz_log_early j L c ht tl
    apply b.trans
    change A ≤ C*((1+log t)^j/t)
    rw [←mul_div_assoc,le_div_iff₀ tp]
    have pow1 := one_le_pow₀ (by linarith [log_nonneg ht] : 1 ≤ 1+log t) (n:=j)
    calc
      A*t ≤ (L:ℝ)*A := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left tl a0
      _ ≤ C := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right cp pow1

theorem hurwitz_log_harmonic_bounds (j : ℕ) :
    ∃ c C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, 1 ≤ t →
        |hurwitzLogHarmonic j ⌊t⌋₊-hurwitzLogPrimitive j t-c| ≤ C*hurwitzLogEnvelope j t) ∧
      (∀ k : ℕ, 1 ≤ k →
        |hurwitzLogHarmonic j (k-1)-hurwitzLogPrimitive j k-c| ≤ C*hurwitzLogEnvelope j k) := by
  obtain ⟨c,C,cp,cb⟩ := hz_log_floor_bound j
  refine ⟨c,C+1,by linarith,?_,?_⟩
  · intro t ht
    exact (cb t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by
      unfold hurwitzLogEnvelope;positivity [log_nonneg ht]))
  · intro k hk
    have kr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have v := cb (k:ℝ) kr
    rw [Nat.floor_natCast] at v
    have exactK : hurwitzLogHarmonic j k=hurwitzLogHarmonic j (k-1)+hurwitzLogTerm j k := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      simpa using hz_log_step j n
    have term : |hurwitzLogTerm j k| ≤ hurwitzLogEnvelope j k := by
      rw [abs_of_nonneg (hz_log_term_nonneg kr _)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (log_nonneg kr) (by linarith) j) (Nat.cast_nonneg _)
    rw [show hurwitzLogHarmonic j (k-1)-hurwitzLogPrimitive j k-c =
      (hurwitzLogHarmonic j k-hurwitzLogPrimitive j k-c)-hurwitzLogTerm j k by rw [exactK];ring]
    apply (abs_sub ..).trans
    linarith only [v,term]

theorem hurwitz_log_harmonic_quartic :
    ∃ c : ℕ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ 3 →
      (∀ t : ℝ, 1 ≤ t →
        |hurwitzLogHarmonic j ⌊t⌋₊-hurwitzLogPrimitive j t-c j| ≤ C*hurwitzLogEnvelope j t) ∧
      (∀ k : ℕ, 1 ≤ k →
        |hurwitzLogHarmonic j (k-1)-hurwitzLogPrimitive j k-c j| ≤ C*hurwitzLogEnvelope j k) := by
  classical
  choose c K pos bounds using hurwitz_log_harmonic_bounds
  let C := ∑ j ∈ range 4,K j
  refine ⟨c,C,sum_nonneg (fun j _ => pos j),fun j hj => ?_⟩
  have cap : K j ≤ C := single_le_sum (fun k _ => pos k) (mem_range.mpr (by omega : j<4))
  have env {t : ℝ} (ht : 1 ≤ t) : 0 ≤ hurwitzLogEnvelope j t := by
    unfold hurwitzLogEnvelope;positivity [log_nonneg ht]
  exact ⟨fun t ht => ((bounds j).1 t ht).trans (mul_le_mul_of_nonneg_right cap (env ht)),
    fun k hk => ((bounds j).2 k hk).trans (mul_le_mul_of_nonneg_right cap (env (by exact_mod_cast hk)))⟩

end YoungWu
end

-- LogChamber
section
open Finset Real MeasureTheory

namespace YoungWu

noncomputable def hurwitzStieltjes : ℕ → ℝ := Classical.choose hurwitz_log_harmonic_quartic

noncomputable def hurwitzLowerLogError (j k : ℕ) : ℝ :=
  hurwitzLogHarmonic j (k-1)-hurwitzLogPrimitive j k-hurwitzStieltjes j

noncomputable def hurwitzUpperLogError (j : ℕ) (x : ℝ) : ℝ :=
  hurwitzLogHarmonic j ⌊x⌋₊-hurwitzLogPrimitive j x-hurwitzStieltjes j

theorem hurwitz_log_error_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, j ≤ 3 →
      (∀ t : ℝ, 1 ≤ t → |hurwitzUpperLogError j t| ≤ D*hurwitzLogEnvelope j t) ∧
      (∀ k : ℕ, 1 ≤ k → |hurwitzLowerLogError j k| ≤ D*hurwitzLogEnvelope j k) :=
  Classical.choose_spec hurwitz_log_harmonic_quartic

private theorem hz_sum_invsqrt (N : ℕ) :
    (∑ k∈Icc 1 N,1/sqrt (k:ℝ)) ≤ 2*sqrt (N:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1),Nat.cast_succ]
    have y0 : 0 < (N:ℝ)+1 := by positivity
    let a := sqrt ((N:ℝ)+1)
    let b := sqrt (N:ℝ)
    have ap : 0 < a := sqrt_pos.mpr y0
    have ba : b ≤ a := sqrt_le_sqrt (by linarith)
    have aa := sq_sqrt y0.le
    have bb := sq_sqrt (Nat.cast_nonneg N)
    have e : (a-b)*(a+b)=1 := by dsimp only [a,b];nlinarith
    have delta : 1/a ≤ 2*(a-b) := by
      apply (div_le_iff₀ ap).mpr
      calc
        1 = (a-b)*(a+b) := e.symm
        _ ≤ (a-b)*(2*a) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ba)
        _ = _ := by ring
    change _+1/a ≤ 2*a
    change _ ≤ 2*b at ih
    linarith

end YoungWu
end

-- BoundaryMoments
section
open Finset Real

namespace YoungWu

noncomputable def hurwitzBoundaryTerm (i j k : ℕ) : ℝ :=
  (log k)^i*hurwitzLowerLogError j k/k

noncomputable def hurwitzBoundaryMoment (i j : ℕ) : ℝ :=
  ∑' n : ℕ, hurwitzBoundaryTerm i j (n+1)

end YoungWu
end

-- HalfPolynomial
section
open Finset Real

namespace YoungWu

noncomputable def hurwitzChamberCoeffs (L T c : ℝ) : Fin 4 → ℝ :=
  ![(L^3-(L-T/2)^3)/3+c^2*T/2, -2*L^2+(L-T/2)^2/2-3*c^2/2,
    4*L-(L-T/2)/4, -(21/8)]

def hurwitzBoundaryIndices : Fin 6 → ℕ×ℕ :=
  ![(0,0),(1,0),(2,0),(0,1),(1,1),(0,2)]

noncomputable def hurwitzBoundaryCoeffs (L c : ℝ) : Fin 6 → ℝ :=
  ![L^2+c^2,-2*L,1,-2*L,2,1]

noncomputable def hurwitzHalfPolynomial (L T c : ℝ) : ℝ :=
  (∑ j : Fin 4, hurwitzChamberCoeffs L T c j *
    ((T/3)^((j:ℕ)+1)/((j:ℝ)+1)+hurwitzStieltjes j)) -
  ∑ a : Fin 6, hurwitzBoundaryCoeffs L c a *
    hurwitzBoundaryMoment (hurwitzBoundaryIndices a).1 (hurwitzBoundaryIndices a).2

end YoungWu
end

-- AffineQuartic
section
open Finset

namespace YoungWu

noncomputable def hurwitzHalfLeading (a b : ℝ) : ℝ :=
  a^2*b^2/12-(7/108)*a*b^3+(37/2592)*b^4

noncomputable def hurwitzHalfAffineCoeffs (L₀ a T₀ b c : ℝ) : Fin 5 → ℝ :=
  let f (x : ℝ) := hurwitzHalfPolynomial (L₀+a*x) (T₀+b*x) c
  let q4 := hurwitzHalfLeading a b
  let q3 := (f 2-f (-2)-2*(f 1-f (-1)))/12
  let q2 := (f 1+f (-1))/2-f 0-q4
  let q1 := (f 1-f (-1))/2-q3
  ![f 0,q1,q2,q3,q4]

private noncomputable def quarticInterpolationError (f : ℝ→ℝ) (g x : ℝ) : ℝ :=
  let d := (f 2-f (-2)-2*(f 1-f (-1)))/12
  f x-(f 0+((f 1-f (-1))/2-d)*x+((f 1+f (-1))/2-f 0-g)*x^2+d*x^3+g*x^4)

private theorem hz_interpolation_add (f h : ℝ → ℝ) (a b x : ℝ) :
    quarticInterpolationError (fun t => f t+h t) (a+b) x=
    quarticInterpolationError f a x+quarticInterpolationError h b x := by
  unfold quarticInterpolationError;ring

private theorem hz_interpolation_sub (f h : ℝ → ℝ) (a b x : ℝ) :
    quarticInterpolationError (fun t => f t-h t) (a-b) x=
    quarticInterpolationError f a x-quarticInterpolationError h b x := by
  unfold quarticInterpolationError;ring

end YoungWu
end

-- ModelCoefficients
section
open Finset Real

namespace YoungWu

private def hzQuarticGrowth (f : ℝ → ℝ) : Prop :=
  ∃ B : ℝ,0≤B ∧ ∀ z : ℝ,0≤z → |f z|≤B*(1+z)^4

private theorem hz_growth_const (a : ℝ) : hzQuarticGrowth (fun _ => a) := by
  refine ⟨|a|,abs_nonneg _,fun z zp => ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith : 1≤1+z))

private theorem hz_growth_sub {f g : ℝ → ℝ} (h : hzQuarticGrowth f) (k : hzQuarticGrowth g) :
    hzQuarticGrowth (fun z => f z-g z) := by
  obtain ⟨A,ap,H⟩ := h
  obtain ⟨B,bp,K⟩ := k
  refine ⟨A+B,by positivity,fun z zp => ?_⟩
  exact (abs_sub ..).trans ((add_le_add (H z zp) (K z zp)).trans_eq (add_mul ..).symm)

private theorem hz_growth_add {f g : ℝ → ℝ} (h : hzQuarticGrowth f) (k : hzQuarticGrowth g) :
    hzQuarticGrowth (fun z => f z+g z) := by
  obtain ⟨A,ap,H⟩ := h
  obtain ⟨B,bp,K⟩ := k
  refine ⟨A+B,by positivity,fun z zp => ?_⟩
  exact (abs_add_le ..).trans ((add_le_add (H z zp) (K z zp)).trans_eq (add_mul ..).symm)

private theorem hz_growth_smul {f : ℝ → ℝ} (a : ℝ) (h : hzQuarticGrowth f) :
    hzQuarticGrowth (fun z => a*f z) := by
  obtain ⟨B,bp,H⟩ := h
  refine ⟨|a| *B,by positivity,fun z zp => ?_⟩
  change |a*f z| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (H z zp) (abs_nonneg _)

private theorem hz_growth_div {f : ℝ → ℝ} (a : ℝ) (h : hzQuarticGrowth f) :
    hzQuarticGrowth (fun z => f z/a) := by
  simpa only [div_eq_inv_mul] using hz_growth_smul a⁻¹ h

end YoungWu
end

-- ProgressionDual
section
open Complex Finset
namespace YoungWu

end YoungWu
end

-- EstermannGrowth
section
open Complex Finset HurwitzZeta
open Conjectures.Goldbach.GmDirichletZeroCountAux
namespace YoungWu

def stripExpBound (F : ℂ → ℂ) : Prop :=
  ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
    ‖F s‖ ≤ C*Real.exp (A*|s.im|)

private lemma bounded_strip {F : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖F s‖ ≤ C) : stripExpBound F :=
  ⟨C,0,hC,le_rfl,fun s h₁ h₂ h₃ => by simpa using h s h₁ h₂ h₃⟩

private lemma const_strip (c : ℂ) : stripExpBound (fun _ => c) := bounded_strip (norm_nonneg _) (by intros; rfl)

lemma mul_strip {F G : ℂ → ℂ} (hf : stripExpBound F) (hg : stripExpBound G) :
    stripExpBound (fun s => F s*G s) := by
  obtain ⟨C,A,hC,hA,h⟩ := hf; obtain ⟨D,B,hD,hB,j⟩ := hg
  refine ⟨C*D,A+B,by positivity,by positivity,fun s h₁ h₂ h₃ => ?_⟩
  rw [norm_mul,add_mul,Real.exp_add]
  exact (mul_le_mul (h s h₁ h₂ h₃) (j s h₁ h₂ h₃) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma add_strip {F G : ℂ → ℂ} (hf : stripExpBound F) (hg : stripExpBound G) :
    stripExpBound (fun s => F s+G s) := by
  obtain ⟨C,A,hC,hA,h⟩ := hf; obtain ⟨D,B,hD,hB,j⟩ := hg
  refine ⟨C+D,max A B,by positivity,hA.trans (le_max_left ..),fun s h₁ h₂ h₃ => ?_⟩
  apply (norm_add_le ..).trans
  apply (add_le_add (h s h₁ h₂ h₃) (j s h₁ h₂ h₃)).trans
  have h₁ := le_max_left A B
  have h₂ := le_max_right A B
  rw [add_mul]; gcongr

lemma sum_strip {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (h : ∀ i ∈ S, stripExpBound (F i)) : stripExpBound (fun s => ∑ i ∈ S,F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const_strip 0
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact add_strip (h a (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem hurwitz_strip_growth (a : UnitAddCircle) : stripExpBound (hurwitzZeta a) := by
  obtain ⟨E,hE⟩ := GammaRatioAllT.norm_completedHurwitzZetaEven₀_strip_bounded a
    (show (-1:ℝ) ≤ 2 by norm_num)
  obtain ⟨O,hO⟩ := GammaRatioAllT.norm_completedHurwitzZetaOdd_strip_bounded a
    (show (-1:ℝ) ≤ 2 by norm_num)
  obtain ⟨C,A,hC,hA,hΓ⟩ := GammaRatioAllT.norm_Gammaℝ_inv_strip_le
    (σ₁ := -1) (σ₂ := 3) le_rfl le_rfl
  have hev : stripExpBound (completedHurwitzZetaEven a) := by
    apply bounded_strip (C := max E 0+2) (by positivity)
    intro s hs₁ hs₂ ht
    have hsn := ht.trans (abs_im_le_norm s)
    have h1 : 1 ≤ ‖1-s‖ := ht.trans (by simpa using abs_im_le_norm (1-s))
    have hfrac : ‖(if a=0 then (1:ℂ) else 0)/s‖ ≤ 1 := by
      split_ifs
      · rw [norm_div,norm_one]; exact (div_le_one (by linarith)).mpr hsn
      · simp
    have hinv : ‖1/(1-s)‖ ≤ 1 := by rw [norm_div,norm_one]; exact (div_le_one (by linarith)).mpr h1
    rw [completedHurwitzZetaEven_eq]
    apply (norm_sub_le _ _).trans
    linarith only [norm_sub_le (completedHurwitzZetaEven₀ a s) ((if a=0 then (1:ℂ) else 0)/s), hfrac, hinv, hE s hs₁ hs₂,le_max_left E 0]
  have hod : stripExpBound (completedHurwitzZetaOdd a) :=
    bounded_strip (le_max_right O 0) (fun s h₁ h₂ _ => (hO s h₁ h₂).trans (le_max_left ..))
  have hg₀ : stripExpBound (fun s => (Gammaℝ s)⁻¹) :=
    ⟨C,A,hC,hA,fun s h₁ h₂ ht => hΓ s h₁ (by linarith) ht⟩
  have hg₁ : stripExpBound (fun s => (Gammaℝ (s+1))⁻¹) := by
    refine ⟨C,A,hC,hA,fun s h₁ h₂ ht => ?_⟩
    simpa using hΓ (s+1) (by simp; linarith) (by simp; linarith) (by simpa)
  obtain ⟨B,D,hB,hD,h⟩ := add_strip (mul_strip hev hg₀) (mul_strip hod hg₁)
  refine ⟨B,D,hB,hD,fun s h₁ h₂ ht => ?_⟩
  have hn : s ≠ 0 := by rintro rfl; norm_num at ht
  simpa [hurwitzZeta,hurwitzZetaEven_def_of_ne_or_ne (Or.inr hn),hurwitzZetaOdd,div_eq_mul_inv] using h s h₁ h₂ ht

end YoungWu
end

-- DyadicWindow
section
open Finset Real
namespace YoungWu

noncomputable def dyadicWindow (x : ℝ) : ℝ :=
  smoothTransition (2-x)-smoothTransition (2-2*x)

lemma window_zero_left {x : ℝ} (hx : x ≤ 1/2) : dyadicWindow x = 0 := by
  simp [dyadicWindow,smoothTransition.one_of_one_le (by linarith : 1≤2-x),
    smoothTransition.one_of_one_le (by linarith : 1≤2-2*x)]

lemma window_zero_right {x : ℝ} (hx : 2 ≤ x) : dyadicWindow x = 0 := by
  simp [dyadicWindow,smoothTransition.zero_of_nonpos (by linarith : 2-x≤0),
    smoothTransition.zero_of_nonpos (by linarith : 2-2*x≤0)]

theorem window_smooth (k : ℕ) : ContDiff ℝ k dyadicWindow := by
  unfold dyadicWindow
  exact (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ k (fun x : ℝ => 2-x))).sub
    (smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ k (fun x : ℝ => 2-2*x)))

theorem window_support : Function.support dyadicWindow ⊆ Set.Ioo (1/2) 2 := by
  intro x hx
  change dyadicWindow x ≠ 0 at hx
  exact ⟨lt_of_not_ge (fun h => hx (window_zero_left h)),lt_of_not_ge (fun h => hx (window_zero_right h))⟩

lemma window_nonneg (x : ℝ) : 0 ≤ dyadicWindow x := by
  by_cases hx : x ≤ 1/2
  · rw [window_zero_left hx]
  exact sub_nonneg.mpr (smoothTransition.monotone (by linarith : 2-2*x≤2-x))

noncomputable def scaleWindow (i m : ℕ) := dyadicWindow ((m:ℝ)/2^i)

end YoungWu
end

-- Reciprocal pairs. Four auxiliary bounds adapted from ji-jia,
-- ShparlinskiKswx2023IncompleteBilinearKloosterman, 04b6d329b, Apache-2.0.
-- The signed differences specialize Heath-Brown in Kerr et al., Lemma 5.1.
section
open Finset

namespace YoungWu.ReciprocalPairs

private theorem layer_card {p : ℕ} (hp : 0 < p) (S : Finset ℤ) (R : ℝ) (a : ℤ)
    (hR : 0 ≤ R) (hsize : ∀ w ∈ S, |(w:ℝ)| ≤ R)
    (hmod : ∀ w ∈ S, w ≡ a [ZMOD (p:ℤ)]) :
    (S.card:ℝ) ≤ 1 + 2*R/(p:ℝ) := by
  classical
  obtain hempty | hS := S.eq_empty_or_nonempty
  · simp [hempty]
    positivity
  let lo := S.min' hS
  let hi := S.max' hS
  have hlo : lo ∈ S := S.min'_mem hS
  have hhi : hi ∈ S := S.max'_mem hS
  let index := fun w : ℤ => ((w-lo)/(p:ℤ)).toNat
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp
  have reconstruct (w : ℤ) (hw : w ∈ S) : (index w : ℤ)*p+lo = w := by
    have hl : lo ≤ w := S.min'_le _ hw
    have hd : (p:ℤ) ∣ w-lo := Int.modEq_iff_dvd.mp ((hmod lo hlo).trans (hmod w hw).symm)
    dsimp [index]
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hpz.le), Int.ediv_mul_cancel hd]
    omega
  have hinj : (S : Set ℤ).InjOn index := by
    intro w hw z hz he
    have hw' := reconstruct w hw
    have hz' := reconstruct z hz
    rw [he] at hw'
    omega
  have hmap : Set.MapsTo index (S : Set ℤ) (Finset.range (index hi + 1)) := by
    intro w hw
    have hupper : w ≤ hi := S.le_max' _ hw
    have hm : (index w:ℤ)*p ≤ (index hi:ℤ)*p := by linarith [reconstruct w hw,reconstruct hi hhi]
    have hi' : (index w:ℤ) ≤ (index hi:ℤ) := le_of_mul_le_mul_right hm hpz
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by exact_mod_cast hi')
  have hcard : S.card ≤ index hi+1 := by
    simpa using Finset.card_le_card_of_injOn index hmap hinj
  have hcard' : (S.card:ℝ) ≤ (index hi:ℝ)+1 := by exact_mod_cast hcard
  have hdiam : (index hi:ℝ)*(p:ℝ)+(lo:ℝ)=(hi:ℝ) := by exact_mod_cast reconstruct hi hhi
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hi' : (index hi:ℝ) ≤ 2*R/(p:ℝ) := (le_div_iff₀ hp').mpr (by
    linarith [(abs_le.mp (hsize lo hlo)).1,(abs_le.mp (hsize hi hhi)).2])
  linarith

private theorem smallMultiplier {p K : ℕ} (hp : 3 ≤ p) (hK : 1 ≤ K) (hKp : K ≤ p) (c : ZMod p) :
    ∃ t b : ℤ, 0 < t ∧ t < (p : ℤ) ∧ (b : ZMod p) = (t : ZMod p) * c ∧
      (t : ℝ) ≤ Real.sqrt ((p : ℝ) / K) ∧ |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K) := by
  let _ : NeZero p := ⟨by omega⟩
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0 : ℝ) < K := by linarith
  have hpr0 : (0 : ℝ) < p := by linarith
  have hkp : (K : ℝ) ≤ p := by exact_mod_cast hKp
  let R := Real.sqrt ((p : ℝ) / K)
  let M : ℕ := ⌊R⌋₊
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr ((le_div_iff₀ hk).mpr (by linarith))
  have hM : 0 < M := (Nat.one_le_floor_iff R).mpr hR
  obtain ⟨j, t, ht, htm, err⟩ := Real.exists_int_int_abs_mul_sub_le ((c.val : ℝ) / p) hM
  let b : ℤ := t * c.val - j * p
  have htR : (t : ℝ) ≤ R := (show (t : ℝ) ≤ M by exact_mod_cast htm).trans (Nat.floor_le (by linarith))
  have hRlt : R < (p : ℝ) := by
    apply (Real.sqrt_lt (by positivity) hpr0.le).mpr
    have ha : (p : ℝ)/K ≤ p := div_le_self hpr0.le hk1
    nlinarith
  refine ⟨t,b,ht,by exact_mod_cast htR.trans_lt hRlt, ?_, htR, ?_⟩
  · simp [b]
  have heq : (b : ℝ) = ((t : ℝ) * ((c.val : ℝ) / p) - (j : ℝ)) * p := by
    dsimp [b]; push_cast; field_simp
  rw [heq, abs_mul, abs_of_pos hpr0]
  calc
    _ ≤ (1 / ((M : ℝ)+1)) * p := mul_le_mul_of_nonneg_right err hpr0.le
    _ = (p : ℝ) / (M+1) := by ring
    _ ≤ (p : ℝ) / R := div_le_div_of_nonneg_left hpr0.le (by linarith) (Nat.lt_floor_add_one R).le
    _ = Real.sqrt ((p : ℝ) * K) := by
      rw [Real.sqrt_mul hpr0.le, div_eq_iff (by linarith : R ≠ 0)]
      dsimp [R]
      rw [Real.sqrt_div hpr0.le]
      field_simp [(Real.sqrt_pos.2 hk).ne']
      nlinarith [Real.sq_sqrt hpr0.le,
        congrArg (fun z : ℝ => z * Real.sqrt (K : ℝ)) (Real.sq_sqrt hpr0.le)]

private theorem radius_le {p K : ℕ} (hp : 0 < p) (hK : 0 < K) {t b : ℤ} (ht : 0 < t)
    (htr : (t : ℝ) ≤ Real.sqrt ((p : ℝ) / K)) (hbr : |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K)) :
    (t.natAbs : ℝ) * (K : ℝ)^2 + 2 * (b.natAbs : ℝ) * K ≤
      3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have he : Real.sqrt ((p : ℝ) / K) * K = Real.sqrt ((p : ℝ) * K) := by
    rw [Real.sqrt_div hp0, Real.sqrt_mul hp0]
    field_simp [(Real.sqrt_pos.2 hk).ne']
    nlinarith [Real.sq_sqrt hk.le, congrArg (fun z : ℝ => Real.sqrt (p : ℝ) * z) (Real.sq_sqrt hk.le)]
  simp only [Nat.cast_natAbs, Int.cast_abs, abs_of_pos ht0]
  calc
    _ ≤ Real.sqrt ((p : ℝ) / K) * (K : ℝ)^2 + 2 * Real.sqrt ((p : ℝ) * K) * K := by gcongr
    _ = 3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K) := by rw [sq, ← mul_assoc, he]; ring

private theorem divisor_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (p K : ℕ) (t b : ℤ), 3 ≤ p → K ≤ p → 0 < t → t < (p : ℤ) →
      |(b : ℝ)| ≤ Real.sqrt ((p : ℝ) * K) → ∀ w : ℤ, w ≠ 0 →
      w.natAbs ≤ (t.natAbs * K + b.natAbs)^2 → (w.divisors.card : ℝ) ≤ A * (p : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := QuarticEqualGapDivisors.card_divisors_le_rpow (show 0 < ε/6 by linarith)
  refine ⟨2*C, by positivity, ?_⟩
  intro p K t b hp hK ht htp hbr w hw hwsize
  have hKp : (K : ℝ) ≤ p := by exact_mod_cast hK
  have hbp : b.natAbs ≤ p := by
    have hs : Real.sqrt ((p : ℝ)*K) ≤ (p : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by rw [sq]; gcongr⟩
    have hb' : (b.natAbs : ℝ) ≤ p := by simpa only [Nat.cast_natAbs, Int.cast_abs] using hbr.trans hs
    exact_mod_cast hb'
  have htn : t.natAbs ≤ p := by
    have := htp.le
    rwa [← abs_of_nonneg ht.le, ← Int.natCast_natAbs, Int.ofNat_le] at this
  have hpow : t.natAbs * K + b.natAbs ≤ p^3 := by
    calc
      _ ≤ p*p+p := Nat.add_le_add (Nat.mul_le_mul htn hK) hbp
      _ ≤ p^3 := by nlinarith [Nat.mul_le_mul_left (p*p) (show 2 ≤ p by omega), Nat.le_mul_self p]
  have hz : w.natAbs ≤ p^6 := by
    calc
      _ ≤ (t.natAbs * K + b.natAbs)^2 := hwsize
      _ ≤ (p^3)^2 := by gcongr
      _ = p^6 := by ring
  have hr : (w.natAbs : ℝ) ≤ (p : ℝ)^6 := by exact_mod_cast hz
  have hτw := hτ w.natAbs (Int.natAbs_ne_zero.mpr hw)
  rw [QuarticEqualGapDivisors.int_card]; push_cast
  calc
    _ ≤ 2 * (C * (w.natAbs : ℝ)^(ε/6)) := by gcongr
    _ ≤ 2 * (C * (((p : ℝ)^6 : ℝ)^(ε/6))) := by gcongr
    _ = (2*C)*(p : ℝ)^ε := by
      rw [← Real.rpow_natCast (p : ℝ) 6, ← Real.rpow_mul (by positivity)]
      norm_num
      ring_nf

private def level (t b : ℤ) (v : ℕ × ℕ) : ℤ :=
  t * (v.1 : ℤ) * v.2 + b * ((v.1 : ℤ) - v.2)

private lemma factorization (t b : ℤ) (v : ℕ × ℕ) :
    (t * v.1 - b) * (t * v.2 + b) = t * level t b v - b^2 := by
  unfold level
  ring

private lemma level_card (A : Finset (ℕ × ℕ)) (t b w : ℤ) (ht : 0 < t)
    (hn : t * w - b^2 ≠ 0) :
    (A.filter (fun v => level t b v = w)).card ≤ (t * w - b^2).divisors.card := by
  apply Finset.card_le_card_of_injOn (fun v : ℕ × ℕ => t * v.1 - b)
  · intro v hv
    have hf := factorization t b v
    rw [(mem_filter.mp hv).2] at hf
    exact Int.mem_divisors.mpr ⟨⟨_, hf.symm⟩, hn⟩
  · intro v hv u hu he
    change t * (v.1 : ℤ) - b = t * u.1 - b at he
    have hf := factorization t b v
    have hf' := factorization t b u
    rw [(mem_filter.mp hv).2] at hf
    rw [(mem_filter.mp hu).2] at hf'
    have hne : t * (v.1 : ℤ) - b ≠ 0 := fun h => hn (by simpa [h] using hf.symm)
    have h₂ : t * (v.2 : ℤ) + b = t * u.2 + b :=
      mul_left_cancel₀ hne (hf.trans (by simpa only [he] using hf'.symm))
    apply Prod.ext
    · exact_mod_cast mul_left_cancel₀ ht.ne' (sub_left_inj.mp he)
    · exact_mod_cast mul_left_cancel₀ ht.ne' (add_right_cancel h₂)

def pairs (p K : ℕ) (z : ZMod p) : Finset (ℕ × ℕ) :=
  ((Icc 1 K) ×ˢ (Icc 1 K)).filter (fun v => (v.1 : ZMod p)⁻¹ - (v.2 : ZMod p)⁻¹ = z)

theorem count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p K : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ K → K < p →
      ∀ z : ZMod p, z ≠ 0 → ((pairs p K z).card : ℝ) ≤
        (1 + 2 * (3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K)) / p) * (C * (p : ℝ)^ε) := by
  obtain ⟨C,hC,hdiv⟩ := divisor_budget hε
  refine ⟨C,hC,?_⟩
  intro p K _ hp hK hKp z hz
  obtain ⟨t,b,ht,htp,hb,htr,hbr⟩ := smallMultiplier hp hK hKp.le z⁻¹
  let A := pairs p K z
  let S := A.image (level t b)
  let R := 3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K)
  have htZ : (t : ZMod p) ≠ 0 := by
    intro he
    exact (not_le_of_gt htp) (Int.le_of_dvd ht ((ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp he))
  have hbZ : (b : ZMod p) ≠ 0 := by rw [hb]; exact mul_ne_zero htZ (inv_ne_zero hz)
  have data (v : ℕ × ℕ) (hv : v ∈ A) :=
    (show v.1 ∈ Icc 1 K ∧ v.2 ∈ Icc 1 K ∧
        (v.1 : ZMod p)⁻¹ - (v.2 : ZMod p)⁻¹ = z by
      simpa only [A, pairs, mem_filter, mem_product, and_assoc] using hv)
  have nz (x : ℕ) (hx : x ∈ Icc 1 K) : (x : ZMod p) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hx).1 ((mem_Icc.mp hx).2.trans_lt hKp)
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have residue (w : ℤ) (hw : w ∈ S) : (w : ZMod p) = 0 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy,hz'⟩ := data v hv
    have hid : z * (v.1 : ZMod p) * v.2 = (v.2 : ZMod p) - v.1 := by
      rw [← hz']
      field_simp [nz _ hx, nz _ hy]
    unfold level
    push_cast
    rw [hb]
    field_simp [hz]
    linear_combination (t : ZMod p) * hid
  have size (w : ℤ) (hw : w ∈ S) : |(w : ℝ)| ≤ R := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy,_⟩ := data v hv
    have hx' : (v.1 : ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hx).2
    have hy' : (v.2 : ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hy).2
    unfold level
    push_cast
    apply (abs_add_le _ _).trans
    simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.1),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v.2)]
    apply le_trans _ (radius_le (show 0 < p by omega) hK ht htr hbr)
    simp only [Nat.cast_natAbs, Int.cast_abs, pow_two]
    have hd : |(v.1 : ℝ) - v.2| ≤ (K : ℝ) := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v.1], by linarith [Nat.cast_nonneg (α := ℝ) v.2]⟩
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul hx' hy' (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg (t : ℝ)),
      mul_le_mul_of_nonneg_left hd (abs_nonneg (b : ℝ)), mul_nonneg (abs_nonneg (b : ℝ)) (Nat.cast_nonneg (α := ℝ) K)]
  have hlevels := layer_card (Fact.out : p.Prime).pos S R 0 (by dsimp [R]; positivity) size
    (fun w hw => (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using residue w hw))
  have hfiber (w : ℤ) (hw : w ∈ S) :
      ((A.filter (fun v => level t b v = w)).card : ℝ) ≤ C * (p : ℝ)^ε := by
    have hn : t * w - b^2 ≠ 0 := by
      intro he
      have he' := congrArg (fun k : ℤ => (k : ZMod p)) he
      push_cast at he'
      simp [residue w hw, hbZ] at he'
    obtain ⟨v,hv,he⟩ := mem_image.mp hw
    obtain ⟨hx,hy,_⟩ := data v hv
    have hleft : (t * v.1 - b).natAbs ≤ t.natAbs*K + b.natAbs := by
      rw [sub_eq_add_neg]
      apply (Int.natAbs_add_le _ _).trans
      simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.add_le_add_right (Nat.mul_le_mul_left t.natAbs (mem_Icc.mp hx).2) b.natAbs
    have hright : (t * v.2 + b).natAbs ≤ t.natAbs*K + b.natAbs := by
      apply (Int.natAbs_add_le _ _).trans
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
        Nat.add_le_add_right (Nat.mul_le_mul_left t.natAbs (mem_Icc.mp hy).2) b.natAbs
    have hf := factorization t b v
    rw [he] at hf
    have hs : (t*w-b^2).natAbs ≤ (t.natAbs*K+b.natAbs)^2 := by
      rw [← hf, Int.natAbs_mul, pow_two]
      exact Nat.mul_le_mul hleft hright
    have hcard := level_card A t b w ht hn
    exact (Nat.cast_le.mpr hcard).trans (hdiv p K t b hp hKp.le ht htp hbr _ hn hs)
  have hpartition : A.card = ∑ w ∈ S, (A.filter (fun v => level t b v = w)).card :=
    card_eq_sum_card_fiberwise fun _ hv => mem_image_of_mem _ hv
  change (A.card : ℝ) ≤ _
  calc
    _ = ∑ w ∈ S, ((A.filter (fun v => level t b v = w)).card : ℝ) := by exact_mod_cast hpartition
    _ ≤ ∑ _ ∈ S, C * (p : ℝ)^ε := sum_le_sum hfiber
    _ = (S.card : ℝ) * (C * (p : ℝ)^ε) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hlevels (by positivity)

end YoungWu.ReciprocalPairs
end

-- IntervalKernel
section
open Finset

namespace YoungWu

noncomputable def intervalKernel {p : ℕ} [NeZero p] (L : ℕ) (z : ZMod p) : ℂ :=
  ∑ i ∈ range L, (ZMod.stdAddChar z) ^ (i+1)

private theorem kernel_cap {p : ℕ} [NeZero p] (L : ℕ) (z : ZMod p) :
    ‖intervalKernel L z‖ ≤
      if ZMod.stdAddChar z = 1 then (L : ℝ) else min (L : ℝ) (2 / ‖1 - ZMod.stdAddChar z‖) := by
  let u := ZMod.stdAddChar z
  have hu : ‖u‖ = 1 := Circle.norm_coe (ZMod.toCircle z)
  have hL : ‖intervalKernel L z‖ ≤ L := by
    unfold intervalKernel
    apply (norm_sum_le _ _).trans
    simp only [show ‖ZMod.stdAddChar z‖ = 1 from hu, norm_pow, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    exact le_rfl
  split_ifs with h
  · exact hL
  apply le_min hL
  change ‖∑ i ∈ range L, u ^ (i+1)‖ ≤ 2 / ‖1 - u‖
  simp_rw [pow_succ, ← sum_mul]
  rw [norm_mul, hu, mul_one, geom_sum_eq h, norm_div, norm_sub_rev (1 : ℂ) u]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hb := norm_sub_le (u ^ L) (1 : ℂ)
  norm_num [norm_pow, hu] at hb
  exact hb

theorem sum_intervalKernel {p : ℕ} [NeZero p] (L : ℕ) :
    (∑ z : ZMod p, ‖intervalKernel L z‖) ≤
      6 * ((L : ℝ) + (p : ℝ) * Real.log (2 * p)) := by
  classical
  let E (y : ℝ) := Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
  let cap (y : ℝ) := if E y = 1 then (L : ℝ) else min (L : ℝ) (2 / ‖1 - E y‖)
  have hangle (n : ℕ) : ZMod.stdAddChar (n : ZMod p) = E ((n : ℝ) * (1 / p)) := by
    have he := ZMod.stdAddChar_coe (N := p) (n : ℤ)
    simp only [Int.cast_natCast] at he
    rw [he]
    unfold E
    congr 1
    push_cast
    ring
  have hq : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : (∑ r ∈ range p, cap ((r : ℝ) * (1 / p))) ≤
      6 * ((L : ℝ) + (p : ℝ) * Real.log (2 * p)) := by
    simpa only [E, cap, Nat.cast_one, zero_add] using
      Conjectures.Goldbach.ReciprocalChordSum 1 p (1 / (p : ℝ)) 0 L hq (by simp)
        (by positivity) (by simp)
  have hf (i : Fin p) : (ZMod.finEquiv p) i = (i.val : ZMod p) := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ n => exact (Fin.cast_val_eq_self i).symm
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp (fun z => ‖intervalKernel L z‖)]
  change (∑ i : Fin p, ‖intervalKernel L ((ZMod.finEquiv p) i)‖) ≤ _
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ‖intervalKernel L (n : ZMod p)‖) p]
  apply le_trans _ hc
  apply sum_le_sum
  intro i _
  simpa only [cap, ← hangle] using kernel_cap L (i : ZMod p)

end YoungWu
end

-- IntervalBilinear
section
open Finset
open scoped ComplexConjugate

namespace YoungWu

private theorem square_expand (s : Finset ℕ) (f : ℕ → ℂ) :
    (‖∑ n ∈ s, f n‖ : ℂ)^2 = ∑ v ∈ s ×ˢ s, f v.1 * conj (f v.2) := by
  rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]

noncomputable def inverseRow {p : ℕ} [NeZero p] (K : ℕ) (a : ZMod p) (γ : ℕ → ℂ)
    (m : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 K, γ k * ZMod.stdAddChar (a * (k : ZMod p)⁻¹) ^ m

private theorem phase_difference {p : ℕ} [NeZero p] (a x y : ZMod p) :
    ZMod.stdAddChar (a*x) * conj (ZMod.stdAddChar (a*y)) = ZMod.stdAddChar (a*(x-y)) := by
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  exact congrArg (ZMod.stdAddChar (a*x) * ·)
    (Complex.inv_eq_conj (show ‖ZMod.stdAddChar (a*y)‖ = 1 from Circle.norm_coe _)).symm

theorem inverse_energy {p : ℕ} [NeZero p] (K L : ℕ) (a : ZMod p) (γ : ℕ → ℂ)
    (hγ : ∀ k ∈ Icc 1 K, ‖γ k‖ ≤ 1) :
    (∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖^2) ≤
      ∑ z : ZMod p, ((ReciprocalPairs.pairs p K z).card : ℝ) * ‖intervalKernel L (a*z)‖ := by
  classical
  let s := Icc 1 K
  let d (v : ℕ × ℕ) := (v.1 : ZMod p)⁻¹ - (v.2 : ZMod p)⁻¹
  have hterm (m k j : ℕ) :
      (γ k * ZMod.stdAddChar (a * (k : ZMod p)⁻¹)^m) *
        conj (γ j * ZMod.stdAddChar (a * (j : ZMod p)⁻¹)^m) =
      (γ k * conj (γ j)) * (ZMod.stdAddChar (a * d (k,j)))^m := by
    dsimp [d]
    rw [← phase_difference, mul_pow, map_mul (starRingEnd ℂ), map_pow (starRingEnd ℂ)]
    ring
  have hexp : ((∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖^2 : ℝ) : ℂ) =
      ∑ v ∈ s ×ˢ s, (γ v.1 * conj (γ v.2)) * intervalKernel L (a*d v) := by
    push_cast
    simp_rw [inverseRow, square_expand, hterm]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← mul_sum]
    rfl
  calc
    _ = ‖((∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖^2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ v ∈ s ×ˢ s, ‖intervalKernel L (a*d v)‖ := by
      rw [hexp]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro v hv
      rw [norm_mul, norm_mul, Complex.norm_conj]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact mul_le_one₀ (hγ _ (mem_product.mp hv).1) (norm_nonneg _) (hγ _ (mem_product.mp hv).2)
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := d) (t := univ) (fun _ _ => mem_univ _)]
      apply sum_congr rfl
      intro z _
      calc
        _ = ∑ _v ∈ (s ×ˢ s).filter (fun v => d v = z), ‖intervalKernel L (a*z)‖ := by
          apply sum_congr rfl
          intro v hv
          rw [(mem_filter.mp hv).2]
        _ = _ := by simp [ReciprocalPairs.pairs, s, d]

private theorem zero_card {p K : ℕ} [Fact p.Prime] (hK : K < p) :
    (ReciprocalPairs.pairs p K 0).card ≤ K := by
  have h := Finset.card_le_card_of_injOn (s := ReciprocalPairs.pairs p K 0)
    (t := Icc 1 K) Prod.fst (fun v hv => (mem_product.mp (mem_filter.mp hv).1).1)
  have same (v : ℕ × ℕ) (hv : v ∈ ReciprocalPairs.pairs p K 0) : v.1 = v.2 := by
    have hb := mem_product.mp (mem_filter.mp hv).1
    have he := inv_injective (sub_eq_zero.mp (mem_filter.mp hv).2)
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    simpa only [Nat.mod_eq_of_lt ((mem_Icc.mp hb.1).2.trans_lt hK),
      Nat.mod_eq_of_lt ((mem_Icc.mp hb.2).2.trans_lt hK)] using hmod
  simpa using h (fun v hv u hu he => Prod.ext he ((same v hv).symm.trans (he.trans (same u hu))))

theorem inverse_interval_of_count {p K : ℕ} [Fact p.Prime] (hKp : K < p)
    (L : ℕ) (a : ZMod p) (ha : a ≠ 0) (γ : ℕ → ℂ) (hγ : ∀ k ∈ Icc 1 K, ‖γ k‖ ≤ 1)
    (D : ℝ) (hD : 0 ≤ D) (hcount : ∀ z : ZMod p, z ≠ 0 → ((ReciprocalPairs.pairs p K z).card : ℝ) ≤ D) :
    (∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖)^2 ≤ (L : ℝ) *
      ((K : ℝ)*L + D * (6 * (L + (p : ℝ) * Real.log (2*p)))) := by
  have term (z : ZMod p) :
      ((ReciprocalPairs.pairs p K z).card : ℝ) * ‖intervalKernel L (a*z)‖ ≤
        (if z = 0 then (K : ℝ)*L else 0) + D * ‖intervalKernel L (a*z)‖ := by
    by_cases hz : z = 0
    · subst z
      have h0 : ‖intervalKernel L (0 : ZMod p)‖ = (L : ℝ) := by
        simp [intervalKernel, AddChar.map_zero_eq_one]
      simp only [mul_zero, h0, ite_true]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zero_card hKp)) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hD (Nat.cast_nonneg _)))
    · simp only [ite_eq_right hz, zero_add]
      exact mul_le_mul_of_nonneg_right (hcount z hz) (norm_nonneg _)
  have hc := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i => ‖inverseRow K a γ (i+1)‖)
  rw [card_range] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (inverse_energy K L a γ hγ).trans
  apply (sum_le_sum (fun z _ => term z)).trans
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_ite_eq', mem_univ, ite_true]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hD
  have he := Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun z : ZMod p => ‖intervalKernel L z‖)
  exact (le_of_eq he).trans (sum_intervalKernel L)

theorem inverse_interval_square {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p K L : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ K → K < p →
      ∀ a : ZMod p, a ≠ 0 → ∀ γ : ℕ → ℂ, (∀ k ∈ Icc 1 K, ‖γ k‖ ≤ 1) →
        (∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖)^2 ≤ (L : ℝ) *
          ((K : ℝ)*L + ((1 + 2 * (3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K)) / p) *
            (C * (p : ℝ)^ε)) * (6 * (L + (p : ℝ) * Real.log (2*p)))) := by
  obtain ⟨C,hC,hpairs⟩ := ReciprocalPairs.count hε
  refine ⟨C,hC,?_⟩
  intro p K L _ hp hK hKp a ha γ hγ
  let D := (1 + 2 * (3 * (K : ℝ) * Real.sqrt ((p : ℝ) * K)) / p) * (C * (p : ℝ)^ε)
  exact inverse_interval_of_count hKp L a ha γ hγ D (by dsimp [D]; positivity)
    (hpairs p K hp hK hKp)

end YoungWu
end

-- IntervalSaving
section
open Finset

namespace YoungWu

theorem reciprocal_interval_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p K L : ℕ) [Fact p.Prime], 3 ≤ p → 1 ≤ K → K < p →
      L ≤ p → ∀ a : ZMod p, a ≠ 0 →
      ∀ γ : ℕ → ℂ, (∀ k ∈ Icc 1 K, ‖γ k‖ ≤ 1) →
      (∑ i ∈ range L, ‖inverseRow K a γ (i+1)‖)^2 ≤
        C * (p : ℝ)^ε * ((L : ℝ)^2*K + L*(p+K*Real.sqrt ((p : ℝ)*K))) := by
  let δ := ε/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A,hA,hraw⟩ := inverse_interval_square hδ
  let E := 6 * (1 + (2 : ℝ)^δ / δ)
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨1+7*A*E, by positivity, ?_⟩
  intro p K L _ hp hK hKp hL a ha γ hγ
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpow : 1 ≤ (p : ℝ)^δ := Real.one_le_rpow hp₁ hδ.le
  have hP : (p : ℝ)^δ * (p : ℝ)^δ = (p : ℝ)^ε := by
    rw [← Real.rpow_add hp₀, show δ+δ=ε by dsimp [δ]; ring]
  let B := (p : ℝ) + K * Real.sqrt ((p : ℝ)*K)
  have hB₀ : 0 ≤ B := by dsimp [B]; positivity
  have hlevel : 1 + 2 * (3 * (K : ℝ) * Real.sqrt ((p : ℝ)*K)) / p ≤ 7*B/p := by
    rw [le_div_iff₀ hp₀, add_mul, div_mul_cancel₀ _ hp₀.ne', one_mul]
    dsimp [B]; linarith [show (0:ℝ)≤K*Real.sqrt ((p:ℝ)*K) by positivity]
  have hlog : Real.log (2 * (p : ℝ)) ≤ ((2 : ℝ)^δ / δ) * (p : ℝ)^δ := by
    apply (Real.log_le_rpow_div (by positivity) hδ).trans_eq
    rw [Real.mul_rpow (by norm_num) hp₀.le]
    ring
  have hLp : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hL
  have hl : (L : ℝ) ≤ (p : ℝ) * (p : ℝ)^δ :=
    hLp.trans (le_mul_of_one_le_right hp₀.le hpow)
  have hchord : 6 * ((L : ℝ) + (p : ℝ)*Real.log (2*p)) ≤ E * p * (p : ℝ)^δ := by
    dsimp [E]
    nlinarith only [hl, mul_le_mul_of_nonneg_left hlog hp₀.le]
  have hpos : 0 ≤ 6 * ((L : ℝ) + p * Real.log (2 * (p : ℝ))) := by
    have h₂ : 0 ≤ Real.log (2 * (p : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hmain := hraw p K L hp hK hKp a ha γ hγ
  apply hmain.trans
  calc
    _ ≤ (L : ℝ) * (K*L + (7*B/p * (A*(p : ℝ)^δ)) * (E*p*(p : ℝ)^δ)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply add_le_add le_rfl
      exact mul_le_mul (mul_le_mul_of_nonneg_right hlevel (by positivity)) hchord hpos (by positivity)
    _ = (L : ℝ) * (K*L + 7*B*A*E * ((p : ℝ)^δ*(p : ℝ)^δ)) := by field_simp
    _ ≤ _ := by
      rw [hP]
      have hεp := Real.one_le_rpow hp₁ hε.le
      dsimp [B]
      nlinarith only [mul_le_mul_of_nonneg_right hεp (by positivity : 0 ≤ (L : ℝ)^2*K),
        (by positivity : 0 ≤ 7*A*E*(p : ℝ)^ε*(L : ℝ)^2*K),
        (by positivity : 0 ≤ (p : ℝ)^ε*L*(p+K*Real.sqrt ((p : ℝ)*K)))]

end YoungWu
end

-- ProductIntegrals
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzLogMomentAt (j : ℕ) (a : ℝ) : ℝ := a^(j+1)/(j+1)

noncomputable def hurwitzSquareValue (L c h₀ h₁ h₂ : ℝ) : ℝ :=
  (L^2+c^2)*h₀^2-4*L*h₀*h₁+2*h₀*h₂+2*h₁^2

end YoungWu
end

-- CornerRows
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzGridEnvelope (L c Y : ℝ) := 1+|L|+|c|+log Y

end YoungWu
end

-- PrimitiveRectangle
section
open Finset
namespace YoungWu

private theorem select_common {R : Type*} [CommRing R] {k : ℕ} (kp : 0<k) (h : ℕ) :
    (∑ d∈k.divisors.filter (fun d => d∣h),(ArithmeticFunction.moebius d:R))=if h.Coprime k then 1 else 0 := by
  have reg : k.divisors.filter (fun d => d∣h)=(h.gcd k).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have gn : h.gcd k≠0 := Nat.gcd_ne_zero_right kp.ne'
    exact ⟨fun ⟨⟨dk,_⟩,dh⟩ => ⟨⟨dh,dk⟩,gn⟩,fun ⟨⟨dh,dk⟩,_⟩ => ⟨⟨dk,kp.ne'⟩,dh⟩⟩
  rw [reg]
  have H := DFunLike.congr_fun (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=R)) (h.gcd k)
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply,
    ArithmeticFunction.intCoe_apply,Nat.Coprime] using H

theorem hurwitz_divisor_window {R : Type*} [AddCommMonoid R] {d : ℕ} (dp : 0<d) (A B : ℕ) (f : ℕ→R) :
    (∑ h∈(Ioc A B).filter (fun h => d∣h),f h)=∑ x∈Ioc (A/d) (B/d),f (d*x) := by
  have window (x : ℕ) : d*x∈Ioc A B ↔ x∈Ioc (A/d) (B/d) := by
    simp only [mem_Ioc,Nat.div_lt_iff_lt_mul dp,Nat.le_div_iff_mul_le dp,Nat.mul_comm d x]
  symm
  apply sum_bij (fun x _ => d*x)
  · intro x hx;exact mem_filter.mpr ⟨(window x).mpr hx,dvd_mul_right ..⟩
  · intro x _ y _ eq;exact Nat.eq_of_mul_eq_mul_left dp eq
  · intro h hh;obtain ⟨hw,⟨x,rfl⟩⟩ := mem_filter.mp hh
    exact ⟨x,(window x).mp hw,rfl⟩
  · intro x _;rfl

theorem hurwitz_primitive_window_moebius {R : Type*} [CommRing R] {k : ℕ} (kp : 0<k) (A B : ℕ) (f : ℕ→R) :
    (∑ h∈(Ioc A B).filter (fun h => h.Coprime k),f h)=
    ∑ d∈k.divisors,(ArithmeticFunction.moebius d:R)*∑ x∈Ioc (A/d) (B/d),f (d*x) := by
  calc
    _=∑ h∈Ioc A B,∑ d∈k.divisors,if d∣h then (ArithmeticFunction.moebius d:R)*f h else 0 := by
      rw [sum_filter]
      apply sum_congr rfl;intro h _
      rw [←sum_filter,←sum_mul,select_common kp h]
      split <;> simp
    _=_ := by
      rw [sum_comm]
      apply sum_congr rfl;intro d hd
      rw [←sum_filter,←mul_sum,hurwitz_divisor_window (Nat.pos_of_mem_divisors hd)]

theorem hurwitz_primitive_rectangle_moebius {R : Type*} [CommRing R] {k u : ℕ} (kp : 0<k) (up : 0<u)
    (A B C D : ℕ) (f : ℕ→ℕ→R) :
    (∑ h∈(Ioc A B).filter (fun h => h.Coprime k),∑ v∈(Ioc C D).filter (fun v => v.Coprime u),f h v)=
    ∑ d∈k.divisors,∑ e∈u.divisors,(ArithmeticFunction.moebius d:R)*(ArithmeticFunction.moebius e:R)*
      (∑ x∈Ioc (A/d) (B/d),∑ y∈Ioc (C/e) (D/e),f (d*x) (e*y)) := by
  rw [hurwitz_primitive_window_moebius kp]
  apply sum_congr rfl;intro d _
  simp_rw [hurwitz_primitive_window_moebius up]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro e _
  rw [←mul_sum,mul_assoc]

end YoungWu
end

-- RectangleAbel
section
open Finset
namespace YoungWu

noncomputable def hurwitzWindowVariation (A B : ℕ) (f : ℕ→ℂ) : ℝ :=
  ‖f B‖+∑ i∈Ioc A (B-1),‖f (i+1)-f i‖

theorem hurwitz_window_variation_nonneg (A B : ℕ) (f : ℕ→ℂ) : 0≤hurwitzWindowVariation A B f := add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

theorem hurwitz_window_abel (A B : ℕ) (f c : ℕ→ℂ) {M : ℝ} (mp : 0≤M)
    (bound : ∀ i∈Ioc A B,‖∑ h∈Ioc A i,c h‖≤M) :
    ‖∑ h∈Ioc A B,f h*c h‖≤M*hurwitzWindowVariation A B f := by
  by_cases ab : A<B
  · let g (h : ℕ) := if A<h then c h else 0
    have ps (i : ℕ) : (∑ h∈range (i+1),g h)=∑ h∈Ioc A i,c h := by
      have id : (range (i+1)).filter (fun h => A<h)=Ioc A i := by ext h;simp;omega
      dsimp [g];rw [←sum_filter,id]
    have eq := sum_Ioc_by_parts f g ab
    simp only [smul_eq_mul,ps,Ioc_self,sum_empty,mul_zero,sub_zero] at eq
    have lhs : (∑ i∈Ioc A B,f i*g i)=∑ i∈Ioc A B,f i*c i := sum_congr rfl (fun i hi => by simp [g,(mem_Ioc.mp hi).1])
    rw [lhs] at eq;rw [eq]
    apply (norm_sub_le ..).trans
    rw [norm_mul,hurwitzWindowVariation,mul_add]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left (bound B (mem_Ioc.mpr ⟨ab,le_rfl⟩)) (norm_nonneg _)).trans_eq (mul_comm ..)
    · rw [mul_sum]
      apply (norm_sum_le ..).trans;apply sum_le_sum
      intro i hi
      have sub : i∈Ioc A B := mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans (Nat.sub_le ..)⟩
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (bound i sub) (norm_nonneg _)).trans_eq (mul_comm ..)
  · rw [Ioc_eq_empty ab,sum_empty,norm_zero]
    exact mul_nonneg mp (hurwitz_window_variation_nonneg ..)

theorem hurwitz_rectangle_abel (A B C D : ℕ) (f g : ℕ→ℂ) (c : ℕ→ℕ→ℂ) {M : ℝ} (mp : 0≤M)
    (bound : ∀ x∈Ioc A B,∀ y∈Ioc C D,‖∑ i∈Ioc A x,∑ j∈Ioc C y,c i j‖≤M) :
    ‖∑ i∈Ioc A B,∑ j∈Ioc C D,(f i*g j)*c i j‖≤M*hurwitzWindowVariation A B f*hurwitzWindowVariation C D g := by
  let z (i) := ∑ j∈Ioc C D,g j*c i j
  have row (x) (hx : x∈Ioc A B) : ‖∑ i∈Ioc A x,z i‖≤M*hurwitzWindowVariation C D g := by
    let a (j) := ∑ i∈Ioc A x,c i j
    have b (y) (hy : y∈Ioc C D) : ‖∑ j∈Ioc C y,a j‖≤M := by dsimp [a];rw [sum_comm];exact bound x hx y hy
    dsimp only [z];rw [sum_comm]
    simpa only [a,mul_sum] using hurwitz_window_abel C D g a mp b
  have h := hurwitz_window_abel A B f z (mul_nonneg mp (hurwitz_window_variation_nonneg ..)) row
  simp only [z,mul_sum,←mul_assoc] at h
  exact h.trans_eq (by ring)

end YoungWu
end

-- DeterminantDensity
section
open Finset
namespace YoungWu

noncomputable def hurwitzDeterminantDensity (n k l : ℕ) : ℝ :=
  ∑ d∈k.divisors,∑ e∈l.divisors,
    let g:=(k/d).gcd (l/e)
    if d*e*g∣n then (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*g else 0

theorem hurwitz_determinant_conductor_dvd {p n k l d e : ℕ} (hp : p.Prime)
    (uk : ¬p∣k) (ul : ¬p∣l) (dk : d∣k) (el : e∣l) :
    let g:=(k/d).gcd (l/e)
    d*e*g∣p*n ↔ d*e*g∣n := by
  intro g
  have cd:=hp.coprime_iff_not_dvd.mpr (fun h=>uk (h.trans dk))
  have ce:=hp.coprime_iff_not_dvd.mpr (fun h=>ul (h.trans el))
  have cg : p.Coprime g := hp.coprime_iff_not_dvd.mpr (fun h=>uk ((h.trans (Nat.gcd_dvd_left _ _)).trans (Nat.div_dvd_of_dvd dk)))
  exact ((cd.mul_right ce).mul_right cg).symm.dvd_mul_left

end YoungWu
end

-- DeterminantTriples
section
open Finset
open scoped Classical
namespace YoungWu

abbrev HurwitzDeterminantIndex := Σ _ : ℕ,Σ _ : ℕ,ℕ

def hurwitzDeterminantTriples (n : ℕ) : Finset HurwitzDeterminantIndex :=
  n.divisors.sigma (fun m=>m.divisors.sigma (fun d=>(m/d).divisors))

def hurwitzDeterminantG (z : HurwitzDeterminantIndex) := z.1/z.2.1/z.2.2

def hurwitzDeterminantHit (k l : ℕ) (z : HurwitzDeterminantIndex) : Prop :=
  let g:=hurwitzDeterminantG z
  z.2.1*g∣k ∧ z.2.2*g∣l ∧ (k/(z.2.1*g)).Coprime (l/(z.2.2*g))

noncomputable def hurwitzDeterminantWeight (z : HurwitzDeterminantIndex) : ℝ :=
  (ArithmeticFunction.moebius z.2.1:ℝ)*(ArithmeticFunction.moebius z.2.2:ℝ)*hurwitzDeterminantG z

theorem hurwitz_determinant_index_facts {z : HurwitzDeterminantIndex} {n : ℕ} (hz : z∈hurwitzDeterminantTriples n) :
    0<z.2.1 ∧ 0<z.2.2 ∧ 0<hurwitzDeterminantG z ∧ z.2.1*z.2.2*hurwitzDeterminantG z=z.1 ∧ z.1∣n := by
  obtain ⟨m,d,e⟩ := z
  obtain ⟨hm,hd,he⟩:=show m∈n.divisors ∧ d∈m.divisors ∧ e∈(m/d).divisors by simpa [hurwitzDeterminantTriples] using hz
  have dp:=Nat.pos_of_mem_divisors hd
  have ep:=Nat.pos_of_mem_divisors he
  have g:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.mem_divisors.mp he).1) ep
  refine ⟨dp,ep,g,?_,(Nat.mem_divisors.mp hm).1⟩
  dsimp [hurwitzDeterminantG]
  rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_divisors.mp he).1,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

private theorem recover {m d e : ℕ} {g : ℕ} (dp : 0<d) (ep : 0<e) (eq : d*e*g=m) :
    m/d/e=g := by rw [←eq,mul_assoc,Nat.mul_div_cancel_left _ dp,Nat.mul_div_cancel_left _ ep]

private theorem hit_iff {k l d e g : ℕ} (dp : 0<d) (ep : 0<e) (gp : 0<g) :
    d*g∣k ∧ e*g∣l ∧ (k/(d*g)).Coprime (l/(e*g)) ↔
      d∣k ∧ e∣l ∧ (k/d).gcd (l/e)=g := by
  constructor
  · rintro ⟨⟨u,ku⟩,⟨v,lv⟩,co⟩
    rw [ku,lv,Nat.mul_div_cancel_left _ (Nat.mul_pos dp gp),Nat.mul_div_cancel_left _ (Nat.mul_pos ep gp)] at co
    rw [ku,lv,mul_assoc,mul_assoc,Nat.mul_div_cancel_left _ dp,Nat.mul_div_cancel_left _ ep,Nat.gcd_mul_left,co.gcd_eq_one,mul_one]
    exact ⟨dvd_mul_right ..,dvd_mul_right ..,rfl⟩
  · rintro ⟨dk,el,eq⟩
    have gk : g∣k/d := eq ▸ Nat.gcd_dvd_left _ _
    have gl : g∣l/e := eq ▸ Nat.gcd_dvd_right _ _
    refine ⟨?_,?_,?_⟩
    · exact ⟨k/d/g,by rw [mul_assoc,Nat.mul_div_cancel' gk,Nat.mul_div_cancel' dk]⟩
    · exact ⟨l/e/g,by rw [mul_assoc,Nat.mul_div_cancel' gl,Nat.mul_div_cancel' el]⟩
    · simpa only [←Nat.div_div_eq_div_mul,←eq] using Nat.coprime_div_gcd_div_gcd (eq.symm ▸ gp : 0<(k/d).gcd (l/e))

theorem hurwitz_determinant_triples_formula {n k l : ℕ} (np : 0<n) (kp : 0<k) (lp : 0<l) :
    hurwitzDeterminantDensity n k l=
      ∑ z∈(hurwitzDeterminantTriples n).filter (hurwitzDeterminantHit k l),hurwitzDeterminantWeight z := by
  classical
  let g (x : ℕ×ℕ) := (k/x.1).gcd (l/x.2)
  let m (x : ℕ×ℕ) := x.1*x.2*g x
  let S := (k.divisors×ˢl.divisors).filter fun x=>m x∣n
  let f (x : ℕ×ℕ) : HurwitzDeterminantIndex := ⟨m x,⟨x.1,x.2⟩⟩
  let w (x : ℕ×ℕ) := (ArithmeticFunction.moebius x.1:ℝ)*(ArithmeticFunction.moebius x.2:ℝ)*g x
  have raw : hurwitzDeterminantDensity n k l=∑ x∈S,w x := by
    dsimp only [S];rw [sum_filter,sum_product];rfl
  rw [raw]
  apply sum_bij (fun x _=>f x)
  · intro x hx
    obtain ⟨x0,mn⟩:=mem_filter.mp hx
    obtain ⟨hd,he⟩:=mem_product.mp x0
    have dp:=Nat.pos_of_mem_divisors hd;have ep:=Nat.pos_of_mem_divisors he
    have dk:=(Nat.mem_divisors.mp hd).1;have el:=(Nat.mem_divisors.mp he).1
    have gp : 0<g x := Nat.gcd_pos_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd kp dk) dp)
    have md : m x/x.1=x.2*g x := by dsimp only [m];rw [mul_assoc,Nat.mul_div_cancel_left _ dp]
    have r : hurwitzDeterminantG (f x)=g x := recover dp ep rfl
    apply mem_filter.mpr
    constructor
    · change (⟨m x,⟨x.1,x.2⟩⟩ : HurwitzDeterminantIndex)∈n.divisors.sigma _
      simp only [mem_sigma,Nat.mem_divisors,md]
      exact ⟨⟨mn,np.ne'⟩,⟨⟨x.2*g x,by dsimp only [m];ring⟩,(Nat.mul_pos (Nat.mul_pos dp ep) gp).ne'⟩,
        dvd_mul_right ..,(Nat.mul_pos ep gp).ne'⟩
    · dsimp only [hurwitzDeterminantHit];rw [r]
      exact (hit_iff dp ep gp).mpr ⟨dk,el,rfl⟩
  · intro a _ b _ h
    exact Prod.ext (congrArg (fun z : HurwitzDeterminantIndex=>z.2.1) h) (congrArg (fun z : HurwitzDeterminantIndex=>z.2.2) h)
  · intro z hz
    obtain ⟨i,h⟩:=mem_filter.mp hz
    obtain ⟨dp,ep,gp,id,mn⟩:=hurwitz_determinant_index_facts i
    obtain ⟨dk,el,gr⟩:=(hit_iff dp ep gp).mp h
    let x:ℕ×ℕ:=(z.2.1,z.2.2)
    have eq : m x=z.1 := by dsimp only [m,g,x];rw [gr];exact id
    refine ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dk,kp.ne'⟩,Nat.mem_divisors.mpr ⟨el,lp.ne'⟩⟩,eq.symm ▸ mn⟩,?_⟩
    rcases z with ⟨j,a,b⟩;change (⟨m x,⟨a,b⟩⟩ : HurwitzDeterminantIndex)=⟨j,⟨a,b⟩⟩
    rw [eq]
  · intro x hx
    obtain ⟨hd,he⟩:=mem_product.mp (mem_filter.mp hx).1
    have gg : hurwitzDeterminantG (f x)=g x := recover (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he) rfl
    dsimp only [hurwitzDeterminantWeight];rw [gg]

end YoungWu
end

-- FkmCoprimeBox
section
open Finset
namespace YoungWu

theorem hurwitz_fkm_pair_inversion {R : Type*} [CommRing R] (K M H B : ℕ) (f : ℕ→ℕ→R) :
    (∑ k∈Ioc K M,∑ h∈(Ioc H B).filter (fun h=>h.Coprime k),f k h)=
    ∑ d∈Icc 1 M,(ArithmeticFunction.moebius d:R)*∑ m∈Ioc (K/d) (M/d),∑ x∈Ioc (H/d) (B/d),f (d*m) (d*x) := by
  let F (k d : ℕ):=∑ x∈Ioc (H/d) (B/d),f k (d*x)
  have row (k) (h : k∈Ioc K M) : (∑ h∈(Ioc H B).filter (fun h=>h.Coprime k),f k h)=
      ∑ d∈Icc 1 M,if d∣k then (ArithmeticFunction.moebius d:R)*F k d else 0 := by
    have kp:0<k := (Nat.zero_le K).trans_lt (mem_Ioc.mp h).1
    rw [hurwitz_primitive_window_moebius kp,←sum_filter]
    have e : (Icc 1 M).filter (fun d=>d∣k)=k.divisors := by
      ext d;constructor
      · intro hd;exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,kp.ne'⟩
      · intro hd
        have dvd:=(Nat.mem_divisors.mp hd).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd kp dvd).trans (mem_Ioc.mp h).2⟩,dvd⟩
    rw [e]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl;intro d hd
  rw [←sum_filter,←mul_sum,hurwitz_divisor_window (mem_Icc.mp hd).1]

theorem hurwitz_fkm_double_inversion {R : Type*} [CommRing R] (K M H B L U V E : ℕ) (f : ℕ→ℕ→ℕ→ℕ→R) :
    (∑ k∈Ioc K M,∑ h∈(Ioc H B).filter (fun h=>h.Coprime k),
      ∑ u∈Ioc L U,∑ v∈(Ioc V E).filter (fun v=>v.Coprime u),f k h u v)=
    ∑ d∈Icc 1 M,∑ e∈Icc 1 U,(ArithmeticFunction.moebius d:R)*(ArithmeticFunction.moebius e:R)*
      (∑ m∈Ioc (K/d) (M/d),∑ x∈Ioc (H/d) (B/d),
        ∑ n∈Ioc (L/e) (U/e),∑ y∈Ioc (V/e) (E/e),f (d*m) (d*x) (e*n) (e*y)) := by
  rw [hurwitz_fkm_pair_inversion]
  apply sum_congr rfl;intro d _
  simp_rw [hurwitz_fkm_pair_inversion L U V E]
  simp_rw [sum_comm (s:=Ioc (H/d) (B/d)) (t:=Icc 1 U)]
  rw [sum_comm (s:=Ioc (K/d) (M/d)) (t:=Icc 1 U),mul_sum]
  apply sum_congr rfl;intro e _
  simp only [mul_assoc,mul_sum]

end YoungWu
end

-- FkmSieveBudget
section
open Finset Real
namespace YoungWu

private theorem inverse_square_tail {Z N : ℕ} (zp : 0<Z) :
    (∑ d∈Ioc Z N,1/(d:ℝ)^2)≤1/(Z:ℝ) := by
  rcases le_total Z N with h|h
  · suffices (∑ d∈Ioc Z N,1/(d:ℝ)^2)≤1/(Z:ℝ)-1/(N:ℝ) by linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) N)]
    induction N,h using Nat.le_induction with
    | base => simp
    | succ n zn ih =>
      rw [sum_Ioc_succ_top zn,Nat.cast_succ]
      have n0:=Nat.cast_pos (α:=ℝ).mpr (zp.trans_le zn)
      have diff : 1/((n:ℝ)+1)^2≤1/(n:ℝ)-1/((n:ℝ)+1) := by
        field_simp [n0.ne',(by positivity : (n:ℝ)+1≠0)];nlinarith
      linarith only [ih,diff]
  · rw [Ioc_eq_empty (not_lt.mpr h),sum_empty];positivity

private theorem inverse_square_total (N : ℕ) :
    (∑ d∈Icc 1 N,1/(d:ℝ)^2)≤2 := by
  by_cases n0:N=0
  · simp [n0]
  · have en : Icc 1 N=insert 1 (Ioc 1 N) := by ext i;simp only [mem_Icc,mem_insert,mem_Ioc];omega
    rw [en,sum_insert (by simp)]
    have h:=inverse_square_tail (Z:=1) (N:=N) (by decide)
    norm_num at h ⊢;linarith

set_option maxHeartbeats 750000 in

theorem hurwitz_fkm_sieve_budget {M U Z : ℕ} (zp : 0<Z) (F : ℕ→ℕ→ℂ) {B T : ℝ} (bp : 0≤B) (tp : 0≤T)
    (early : ∀ d∈Icc 1 M,∀ e∈Icc 1 U,d≤Z → e≤Z → ‖F d e‖≤B)
    (late : ∀ d∈Icc 1 M,∀ e∈Icc 1 U,Z<d ∨ Z<e → ‖F d e‖≤T/((d:ℝ)*e)^2) :
    ‖∑ d∈Icc 1 M,∑ e∈Icc 1 U,(ArithmeticFunction.moebius d:ℂ)*(ArithmeticFunction.moebius e:ℂ)*F d e‖≤
      (Z:ℝ)^2*B+4*T/Z := by
  let f (d : ℕ):ℝ:=1/(d:ℝ)^2
  have row (N : ℕ) : (∑ d∈Icc 1 N,if Z<d then f d else 0)≤1/(Z:ℝ) := by
    rw [←sum_filter]
    have eq : (Icc 1 N).filter (fun d=>Z<d)=Ioc Z N := by ext;simp;omega
    rw [eq];exact inverse_square_tail zp
  have card (N : ℕ) : (∑ d∈Icc 1 N,if d≤Z then (1:ℝ) else 0)≤Z := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have inc : (Icc 1 N).filter (fun d=>d≤Z)⊆Icc 1 Z := fun d hd=>mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
    exact Nat.cast_le.mpr ((card_le_card inc).trans_eq (by simp))
  have mu (d : ℕ) : ‖(ArithmeticFunction.moebius d:ℂ)‖≤1 := by
    rw [Complex.norm_intCast];exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  let h (d : ℕ):ℝ:=if d≤Z then 1 else 0
  let t (d : ℕ):ℝ:=if Z<d then f d else 0
  have f0 (d : ℕ):0≤f d := by dsimp [f];positivity
  have t0 (d : ℕ):0≤t d := by
    dsimp only [t];split
    · exact f0 d
    · exact le_rfl
  have h0 (d : ℕ):0≤h d := by dsimp [h];split <;> norm_num
  have summ (a b : ℕ→ℝ) (D : ℝ) : (∑ d∈Icc 1 M,∑ e∈Icc 1 U,D*(a d*b e))=D*((∑ d∈Icc 1 M,a d)*(∑ e∈Icc 1 U,b e)) := by simp only [mul_sum,sum_mul];rw [sum_comm (s:=Icc 1 U) (t:=Icc 1 M)]
  calc
    _ ≤ ∑ d∈Icc 1 M,∑ e∈Icc 1 U,(B*(h d*h e)+T*(t d*f e)+T*(f d*t e)) := by
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro d hd
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro e he
      rw [norm_mul,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul (mu d) (mu e) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))).trans
      by_cases both:d≤Z ∧ e≤Z
      · obtain ⟨dz,ez⟩:=both
        simpa only [h,t,dz,ez,not_lt.mpr dz,not_lt.mpr ez,ite_true,ite_false,one_mul,mul_one,zero_mul,mul_zero,add_zero] using early d hd e he dz ez
      · have l : Z<d ∨ Z<e := by omega
        have q:=late d hd e he l
        have r : T/((d:ℝ)*e)^2=T*(f d*f e) := by dsimp [f];ring
        rw [r] at q
        have nn:=mul_nonneg bp (mul_nonneg (h0 d) (h0 e))
        rcases l with ld|le
        · have eq:t d=f d := ite_eq_left ld
          rw [eq];linarith only [q,nn,mul_nonneg tp (mul_nonneg (f0 d) (t0 e))]
        · have eq:t e=f e := ite_eq_left le
          rw [eq];linarith only [q,nn,mul_nonneg tp (mul_nonneg (t0 d) (f0 e))]
    _ = B*((∑ d∈Icc 1 M,h d)*(∑ e∈Icc 1 U,h e))+T*((∑ d∈Icc 1 M,t d)*(∑ e∈Icc 1 U,f e))+T*((∑ d∈Icc 1 M,f d)*(∑ e∈Icc 1 U,t e)) := by simp only [sum_add_distrib,summ]
    _ ≤ B*((Z:ℝ)*Z)+T*((1/(Z:ℝ))*2)+T*(2*(1/(Z:ℝ))) := by
      have a:=inverse_square_total M
      have b:=inverse_square_total U
      apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (card M) (card U) (sum_nonneg fun d _=>h0 d) (Nat.cast_nonneg _)) bp)
        (mul_le_mul_of_nonneg_left (mul_le_mul (row M) b (sum_nonneg fun d _=>f0 d) (by positivity)) tp))
        (mul_le_mul_of_nonneg_left (mul_le_mul a (row U) (sum_nonneg fun d _=>t0 d) (by norm_num)) tp)
    _ = _ := by ring

end YoungWu
end

-- HeckeHalfDisk
section
open Real MeasureTheory Set
open scoped Classical ENNReal
namespace YoungWu

def hurwitzDisk (R:ℝ):Set (ℝ×ℝ):={v|v.1^2+v.2^2<R}
def hurwitzDiskPlus (R:ℝ):Set (ℝ×ℝ):={v |v∈hurwitzDisk R ∧ 0<v.2}

theorem hurwitz_disk_measurable (R:ℝ):MeasurableSet (hurwitzDisk R):=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

theorem hurwitz_disk_plus_measurable (R:ℝ):MeasurableSet (hurwitzDiskPlus R):=
  (hurwitz_disk_measurable R).inter (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_snd)

theorem hurwitz_disk_volume {R:ℝ} (hr:0<R):(volume:Measure (ℝ×ℝ)) (hurwitzDisk R)=ENNReal.ofReal (π*R):=by
  have eq:Complex.measurableEquivRealProd ⁻¹' hurwitzDisk R=Metric.ball (0:ℂ) (sqrt R):=by
    ext z
    change z.re^2+z.im^2<R ↔ dist z 0<sqrt R
    rw [dist_zero_right,←sq_lt_sq₀ (norm_nonneg z) (sqrt_nonneg R),sq_sqrt hr.le,Complex.sq_norm]
    change _ ↔ z.re*z.re+z.im*z.im<R
    rw [sq,sq]
  have mp:=Complex.volume_preserving_equiv_real_prod.measure_preimage (hurwitz_disk_measurable R).nullMeasurableSet
  rw [eq,Complex.volume_ball] at mp
  rw [←mp,←ENNReal.ofReal_pow (sqrt_nonneg R),sq_sqrt hr.le,mul_comm]
  rw [ENNReal.ofReal_mul pi_nonneg]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p:=NNReal.pi)).symm

theorem hurwitz_half_disk_volume {R:ℝ} (hr:0<R):
    (volume:Measure (ℝ×ℝ)) (hurwitzDiskPlus R)=ENNReal.ofReal (π*R/2):=by
  let P:=hurwitzDiskPlus R
  let N:=fun v:ℝ×ℝ=> -v
  let Q:=N ⁻¹' P
  have mp:(volume:Measure (ℝ×ℝ)) Q=volume P:=
    (Measure.measurePreserving_neg (volume:Measure (ℝ×ℝ))).measure_preimage (hurwitz_disk_plus_measurable R).nullMeasurableSet
  have mem (v:ℝ×ℝ):v∈Q ↔ v∈hurwitzDisk R ∧ v.2<0:=by
    change (-v.1)^2+(-v.2)^2<R ∧ 0< -v.2 ↔ _;simp [hurwitzDisk]
  have dis:Disjoint P Q:=Set.disjoint_left.mpr fun v hv hq=>not_lt_of_ge hv.2.le ((mem v).mp hq).2
  have un:P ∪ Q =ᵐ[volume] hurwitzDisk R:=by
    have nd:∀ᵐ v:ℝ×ℝ ∂volume,v.2≠0:=(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).ae (show ∀ᵐ d:ℝ ∂volume,d≠0 by simp [ae_iff])
    filter_upwards [nd] with v hv
    change (v∈P ∨ v∈Q) ↔ v∈hurwitzDisk R
    rw [mem];change (_ ∧ 0<v.2) ∨ _ ↔ _
    constructor
    · rintro (h|h);exact h.1;exact h.1
    · intro h;rcases lt_or_gt_of_ne hv with h₀|h₀
      · exact Or.inr ⟨h,h₀⟩
      · exact Or.inl ⟨h,h₀⟩
  have fin:(volume:Measure (ℝ×ℝ)) P≠⊤:=((measure_mono (show P⊆hurwitzDisk R from fun _ h=>h.1)).trans_lt ((hurwitz_disk_volume hr) ▸ ENNReal.ofReal_lt_top)).ne
  have h:=measure_congr un
  rw [measure_union dis ((hurwitz_disk_plus_measurable R).preimage measurable_neg),mp,hurwitz_disk_volume hr] at h
  apply (ENNReal.toReal_eq_toReal_iff' fin ENNReal.ofReal_ne_top).mp
  have t:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add fin fin,ENNReal.toReal_ofReal (mul_nonneg pi_nonneg hr.le)] at t
  rw [ENNReal.toReal_ofReal (by positivity)]
  linarith

end YoungWu
end

-- OppositeFactorProduct
section
open Finset Complex
namespace YoungWu

noncomputable def oppositeProductWeight (U H : ℕ) (w : ℕ→ℕ→ℂ) (m : ℕ) : ℂ :=
  ∑ z∈((Icc 1 U) ×ˢ (Icc 1 H)).filter (fun z => z.1*z.2=m),w z.1 z.2

theorem opposite_product_sum (U H : ℕ) (w : ℕ→ℕ→ℂ) (F : ℕ→ℂ) :
    (∑ u∈Icc 1 U,∑ h∈Icc 1 H,w u h*F (u*h))=
      ∑ m∈Icc 1 (U*H),oppositeProductWeight U H w m*F m := by
  classical
  rw [←sum_product']
  let S := (Icc 1 U) ×ˢ (Icc 1 H)
  let f (z : ℕ×ℕ) := z.1*z.2
  have incl (z : ℕ×ℕ) (hz : z∈S) : f z ∈ Icc 1 (U*H) := by
    obtain ⟨hu,hh⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hu).1 (mem_Icc.mp hh).1,
      Nat.mul_le_mul (mem_Icc.mp hu).2 (mem_Icc.mp hh).2⟩
  rw [←sum_fiberwise_of_maps_to incl (fun z => w z.1 z.2*F (f z))]
  apply sum_congr rfl;intro m hm
  unfold oppositeProductWeight;rw [sum_mul]
  exact sum_congr rfl (fun z hz => by dsimp only [f];rw [(mem_filter.mp hz).2])

theorem opposite_product_weight_bound (U H : ℕ) (w : ℕ→ℕ→ℂ) {A : ℝ} (hA : 0≤A)
    (weights : ∀ u∈Icc 1 U,∀ h∈Icc 1 H,‖w u h‖≤A) (m : ℕ) :
    ‖oppositeProductWeight U H w m‖≤(m.divisors.card:ℝ)*A := by
  classical
  let S := ((Icc 1 U) ×ˢ (Icc 1 H)).filter (fun z => z.1*z.2=m)
  have bound : S.card ≤ m.divisors.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro z hz
      obtain ⟨box,prod⟩ := mem_filter.mp hz
      obtain ⟨lo,hi⟩ := mem_product.mp box
      change z.1∈m.divisors
      rw [Nat.mem_divisors,←prod]
      exact ⟨dvd_mul_right ..,(Nat.mul_pos (mem_Icc.mp lo).1 (mem_Icc.mp hi).1).ne'⟩
    · intro z hz q hq h
      obtain ⟨box,eq⟩ := mem_filter.mp hz
      obtain ⟨_,eq'⟩ := mem_filter.mp hq
      have hp : 0<z.1 := (mem_Icc.mp (mem_product.mp box).1).1
      exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hp (by rw [eq,←eq',←h]))
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _z∈S,A := sum_le_sum (fun z hz => by
      have box := mem_product.mp (mem_filter.mp hz).1
      exact weights z.1 box.1 z.2 box.2)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hA

end YoungWu
end

-- EstermannModulusAverage
section
open Finset Complex MeasureTheory
open scoped FourierTransform SchwartzMap
namespace YoungWu

lemma est_kloosterman_neg_first {q : ℕ} [NeZero q] (a b : ZMod q) :
    estKloosterman (-a) b = estKloosterman a (-b) := by
  unfold estKloosterman
  refine sum_bij' (fun u _ => -u) (fun u _ => -u) (by simp) (by simp)
    (by simp) (by simp) ?_
  intro u _; congr 1; simp [neg_mul]

private noncomputable def modulusPhase (t u : ℝ) : ℂ :=
  exp (2*(Real.pi:ℂ)*I*((t*u:ℝ):ℂ))

private lemma modulus_phase_norm (t u : ℝ) : ‖modulusPhase t u‖=1 := by
  simp [modulusPhase,Complex.norm_exp]

private lemma modulus_fourier_inversion (f : 𝓢(ℝ,ℂ)) (u : ℝ) :
    f u = ∫ t : ℝ, (𝓕 f) t * modulusPhase t u := by
  calc
    _ = (𝓕⁻ (𝓕 f)) u := by simp
    _ = (𝓕 (((𝓕 f):𝓢(ℝ,ℂ)):ℝ → ℂ)) (-u) := by
      change ((𝓕⁻ (𝓕 f):𝓢(ℝ,ℂ)):ℝ → ℂ) u = _
      rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg]
    _ = _ := by
      rw [Real.fourier_real_eq_integral_exp_smul]; apply integral_congr_ae; filter_upwards with t
      dsimp only [modulusPhase,smul_eq_mul]; rw [mul_comm]; congr 2; push_cast; ring

theorem modulus_fourier_pointwise (f : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (f : ℝ → ℂ)) (t : ℝ) :
    (1+|t|)^7*‖(𝓕 f) t‖ ≤ (256*((∫ x : ℝ, ‖f x‖) +
      ((2*Real.pi)^9)⁻¹*∫ x : ℝ, ‖iteratedDeriv 9 (f:ℝ → ℂ) x‖))*(1+t^2)⁻¹ := by
  let B := (∫ x : ℝ,‖f x‖)+((2*Real.pi)^9)⁻¹*∫ x : ℝ,‖iteratedDeriv 9 (f:ℝ → ℂ) x‖
  have hcs (k : ℕ) : HasCompactSupport (iteratedDeriv k (f:ℝ → ℂ)) := by
    induction k with
    | zero => simpa using hc
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hint (k : ℕ) (_ : k ≤ 9) : Integrable (iteratedDeriv k (f:ℝ → ℂ)) :=
    (f.smooth'.continuous_iteratedDeriv k (by exact_mod_cast le_top)).integrable_of_hasCompactSupport (hcs k)
  have hpoly (x : ℝ) (hx : 0 ≤ x) : (1+x)^7*(1+x^2) ≤ 256*(1+x^9) := by
    by_cases hh : x ≤ 1
    · have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1+x) (by linarith : 1+x ≤ 2) 7
      have hs := pow_le_pow_left₀ hx hh 2
      nlinarith only [mul_le_mul hp (by linarith : 1+x^2 ≤ 2) (by positivity) (by norm_num),pow_nonneg hx 9]
    · have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1+x) (by linarith : 1+x ≤ 2*x) 7
      have hs : 1 ≤ x^2 := one_le_pow₀ (le_of_not_ge hh)
      have H := mul_le_mul hp (by linarith : 1+x^2 ≤ 2*x^2) (by positivity) (by positivity)
      nlinarith only [H]
  have hb (t : ℝ) : (1+|t|)^7*‖(𝓕 f) t‖ ≤ (256*B)*(1+t^2)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have H := Real.one_add_pow_mul_norm_fourier_le (f.smooth'.of_le (m := (9:ℕ)) (by norm_cast)) hint t
    change (1+|t|^9)*‖(𝓕 f) t‖ ≤ B at H
    have ht := hpoly |t| (abs_nonneg _)
    rw [sq_abs] at ht
    nlinarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg ((𝓕 f) t)),H]
  exact hb t

theorem modulus_family_transfer {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (u : ι → ℝ) (v : κ → ι → ℂ) (f : κ → 𝓢(ℝ,ℂ)) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (h : ∀ t : ℝ, ∀ γ : κ → ℂ, (∀ k∈T, ‖γ k‖≤1) →
      ‖∑ k∈T,γ k*∑ i∈S,v k i*exp (2*(Real.pi:ℂ)*I*((t*u i:ℝ):ℂ))‖≤A*(1+|t|)^7)
    (hf : ∀ k∈T, ∀ t : ℝ, (1+|t|)^7*‖(𝓕 (f k)) t‖≤B*(1+t^2)⁻¹) :
    ‖∑ k∈T,∑ i∈S,v k i*f k (u i)‖≤Real.pi*A*B := by
  classical
  let F (k : κ) : 𝓢(ℝ,ℂ) := 𝓕 (f k)
  let V (k : κ) (t : ℝ) := ∑ i∈S,v k i*modulusPhase t (u i)
  have hint (k : κ) (i : ι) : Integrable (fun t : ℝ => (F k t)*modulusPhase t (u i)) := by
    apply (F k).integrable.norm.mono'
    · apply ((F k).continuous.mul ?_).aestronglyMeasurable
      dsimp only [modulusPhase]; fun_prop
    · filter_upwards with t; simp [modulus_phase_norm]
  have each (k : κ) : (∑ i∈S,v k i*f k (u i))=∫ t : ℝ,(F k t)*V k t := by
    simp_rw [modulus_fourier_inversion (f k),←integral_const_mul]
    rw [←integral_finsetSum _ (fun i _ => (hint k i).const_mul (v k i))]
    apply integral_congr_ae; filter_upwards with t
    dsimp only [V,F]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hv (k : κ) : Integrable (fun t : ℝ => F k t*V k t) := by
    dsimp only [V]; simp_rw [mul_sum,mul_left_comm (F k _)]
    exact integrable_finsetSum _ (fun i _ => (hint k i).const_mul (v k i))
  simp_rw [each]; rw [←integral_finsetSum _ (fun k _ => hv k)]
  apply (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (A*B)) ?_).trans_eq
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]; ring
  filter_upwards with t
  let U := (1+|t|)^7
  let R := B*(1+t^2)⁻¹/U
  have up : 0<U := by dsimp only [U]; positivity
  have rp : 0≤R := by dsimp only [R]; positivity
  have size (k : κ) (hk : k∈T) : ‖F k t‖≤R := (le_div_iff₀ up).mpr (by simpa only [mul_comm ‖F k t‖ U] using hf k hk t)
  by_cases zero : R=0
  · have eq (k : κ) (hk : k∈T) : F k t=0 := norm_le_zero_iff.mp ((size k hk).trans_eq zero)
    rw [sum_eq_zero (fun k hk => by rw [eq k hk,zero_mul]),norm_zero]; positivity
  let γ (k : κ) := F k t/(R:ℂ)
  have unit (k : κ) (hk : k∈T) : ‖γ k‖≤1 := by
    dsimp only [γ]; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp,div_le_one (lt_of_le_of_ne rp (Ne.symm zero))]
    exact size k hk
  have lift : (∑ k∈T,F k t*V k t)=(R:ℂ)*∑ k∈T,γ k*V k t := by
    rw [mul_sum]; apply sum_congr rfl; intro k _; dsimp only [γ]; field_simp [Complex.ofReal_ne_zero.mpr zero]
  rw [lift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
  apply (mul_le_mul_of_nonneg_left (h t γ unit) rp).trans_eq
  dsimp only [R,U]; field_simp

end YoungWu
end

-- LongFactorKloosterman
section
open Finset Complex

namespace YoungWu

noncomputable def longFactorUnitSum {p : ℕ} [NeZero p] (h : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ,ZMod.stdAddChar ((x:ZMod p)*h)

noncomputable def longFactorKernel {p : ℕ} [NeZero p] (w : (ZMod p)ˣ) (h k : ZMod p) : ℂ :=
  estKloosterman h ((w:ZMod p)*k)-
    ((Fintype.card (ZMod p)ˣ:ℂ))⁻¹*longFactorUnitSum h*longFactorUnitSum k

private theorem long_dft_invert {p : ℕ} [NeZero p] (f : ZMod p→ℂ) (x : ZMod p) :
    (∑ h : ZMod p,ZMod.dft f h*ZMod.stdAddChar (x*h))=(p:ℂ)*f x := by
  have a := congrFun (ZMod.dft_dft f) (-x)
  simpa only [ZMod.dft_apply (ZMod.dft f),smul_eq_mul,neg_neg,mul_neg,mul_comm] using a

private theorem long_unit_dft {p : ℕ} [NeZero p] (f : ZMod p→ℂ) :
    (∑ h : ZMod p,ZMod.dft f h*longFactorUnitSum h)=(p:ℂ)*∑ x : (ZMod p)ˣ,f x := by
  simp only [longFactorUnitSum,mul_sum]
  rw [sum_comm]
  simp_rw [long_dft_invert]

theorem long_factor_centered_transform {p : ℕ} [NeZero p] (w : (ZMod p)ˣ) (f g : ZMod p→ℂ) :
    (∑ h : ZMod p,∑ k : ZMod p,ZMod.dft f h*ZMod.dft g k*longFactorKernel w h k)=
      (p:ℂ)^2*((∑ x : (ZMod p)ˣ,f x*g ((w:ZMod p)*(↑x⁻¹:ZMod p)))-
        ((Fintype.card (ZMod p)ˣ:ℂ))⁻¹*(∑ x : (ZMod p)ˣ,f x)*(∑ x : (ZMod p)ˣ,g x)) := by
  let E (x h : ZMod p) := ZMod.stdAddChar (x*h)
  let U (x : (ZMod p)ˣ) := (w:ZMod p)*(↑x⁻¹:ZMod p)
  let F (h : ZMod p) := ZMod.dft f h
  let G (h : ZMod p) := ZMod.dft g h
  let c := ((Fintype.card (ZMod p)ˣ:ℂ))⁻¹
  have row (h k : ZMod p) : estKloosterman h ((w:ZMod p)*k)=
      ∑ x : (ZMod p)ˣ,E x h*E (U x) k := by
    unfold estKloosterman
    apply sum_congr rfl;intro x _
    dsimp only [E,U];rw [←AddChar.map_add_eq_mul];congr 1;ring
  have centered (h k : ZMod p) : F h*G k*longFactorKernel w h k=
      (∑ x : (ZMod p)ˣ,(F h*E x h)*(G k*E (U x) k))-
        c*(F h*longFactorUnitSum h)*(G k*longFactorUnitSum k) := by
    rw [longFactorKernel,row,mul_sub,mul_sum]
    congr 1
    · apply sum_congr rfl;intro x _;ring
    · dsimp only [c];ring
  change (∑ h : ZMod p,∑ k : ZMod p,F h*G k*longFactorKernel w h k)=_
  simp_rw [centered,sum_sub_distrib]
  have direct (h : ZMod p) : (∑ k : ZMod p,∑ x : (ZMod p)ˣ,(F h*E x h)*(G k*E (U x) k))=
      ∑ x : (ZMod p)ˣ,(F h*E x h)*((p:ℂ)*g (U x)) := by
    rw [sum_comm]
    simp only [←mul_sum,E,G,long_dft_invert]
  simp_rw [direct]
  rw [sum_comm]
  have unit (x : (ZMod p)ˣ) : (∑ h : ZMod p,F h*E x h*((p:ℂ)*g (U x)))=
      (p:ℂ)^2*(f x*g (U x)) := by
    rw [←sum_mul];dsimp only [E,F];rw [long_dft_invert];ring
  simp_rw [unit]
  rw [←mul_sum]
  have princ : (∑ h : ZMod p, ∑ k : ZMod p,c*(F h*longFactorUnitSum h)*(G k*longFactorUnitSum k))=
      c*((p:ℂ)*∑ x : (ZMod p)ˣ,f x)*((p:ℂ)*∑ x : (ZMod p)ˣ,g x) := by
    simp only [←mul_sum,←sum_mul,F,G,long_unit_dft]
  rw [princ]
  dsimp only [U,c]
  ring

end YoungWu

namespace YoungWu

theorem long_factor_unit_character {p : ℕ} [Fact p.Prime] (h : ZMod p) :
    longFactorUnitSum h=if h=0 then ((p:ℂ)-1) else -1 := by
  classical
  let f (x : ZMod p) : ℂ := ZMod.stdAddChar (x*h)
  have split := Fintype.sum_eq_add_sum_subtype_ne f 0
  have u : longFactorUnitSum h=∑ x : {x : ZMod p // x≠0},f x := by
    exact (unitsEquivNeZero (G₀ := ZMod p)).sum_comp (fun x => f x)
  have full : (∑ x : ZMod p,f x)=if h=0 then (p:ℂ) else 0 := by
    simpa only [f,ZMod.card,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift h (ZMod.isPrimitive_stdAddChar p)
  have zero : f 0=1 := by simp [f]
  rw [←u,zero,full] at split
  split_ifs at split ⊢ <;> linear_combination -split

theorem long_factor_kernel_axes {p : ℕ} [NeZero p] (w : (ZMod p)ˣ) (h : ZMod p) :
    longFactorKernel w h 0=0 ∧ longFactorKernel w 0 h=0 := by
  have z : longFactorUnitSum (0:ZMod p)=(Fintype.card (ZMod p)ˣ:ℂ) := by simp [longFactorUnitSum]
  have card : (Fintype.card (ZMod p)ˣ:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have ez : estKloosterman h ((w:ZMod p)*0)=longFactorUnitSum h := by
    simp only [estKloosterman,longFactorUnitSum,mul_zero,add_zero,mul_comm]
  let e : (ZMod p)ˣ ≃ (ZMod p)ˣ := (Equiv.inv _).trans (Equiv.mulLeft w)
  have ze : estKloosterman 0 ((w:ZMod p)*h)=longFactorUnitSum h := by
    calc
      _ = ∑ x : (ZMod p)ˣ,ZMod.stdAddChar (((e x:(ZMod p)ˣ):ZMod p)*h) := by
        unfold estKloosterman;apply sum_congr rfl;intro x _
        change ZMod.stdAddChar (0*(x:ZMod p)+(w:ZMod p)*h*(↑x⁻¹:ZMod p))=ZMod.stdAddChar ((↑(w*x⁻¹):ZMod p)*h)
        rw [Units.val_mul];congr 1;ring
      _ = _ := e.sum_comp (fun x => ZMod.stdAddChar ((x:ZMod p)*h))
  simp only [longFactorKernel,z,ez,ze];constructor <;> field_simp <;> ring

theorem long_factor_kernel_nonzero {p : ℕ} [Fact p.Prime] (w : (ZMod p)ˣ)
    {h k : ZMod p} (hh : h≠0) (hk : k≠0) :
    longFactorKernel w h k=estKloosterman h ((w:ZMod p)*k)-((p:ℂ)-1)⁻¹ := by
  have count : (Fintype.card (ZMod p)ˣ:ℂ)=(p:ℂ)-1 := by
    simpa [longFactorUnitSum] using (long_factor_unit_character (0:ZMod p))
  rw [longFactorKernel,long_factor_unit_character,long_factor_unit_character,ite_eq_right hh,ite_eq_right hk,count];ring

end YoungWu

namespace YoungWu

theorem long_factor_kernel_trace {p : ℕ} [Fact p.Prime] (w : (ZMod p)ˣ)
    {h k : ZMod p} (hh : h≠0) (hk : k≠0) :
    longFactorKernel w h k=estKloosterman 1 ((w:ZMod p)*h*k)-((p:ℂ)-1)⁻¹ := by
  rw [long_factor_kernel_nonzero w hh hk]
  apply congrArg (fun t : ℂ => t-((p:ℂ)-1)⁻¹)
  let H : (ZMod p)ˣ := Units.mk0 h hh
  let E := Equiv.mulLeft H
  let F (x : (ZMod p)ˣ) := ZMod.stdAddChar (1*(x:ZMod p)+((w:ZMod p)*h*k)*(↑x⁻¹:ZMod p))
  calc
    _ = ∑ x : (ZMod p)ˣ,F (E x) := by
      unfold estKloosterman
      apply sum_congr rfl;intro x _
      change ZMod.stdAddChar _=ZMod.stdAddChar (1*((↑(H*x)):ZMod p)+((w:ZMod p)*h*k)*(↑(H*x)⁻¹:ZMod p))
      simp only [Units.val_mul,mul_inv_rev,one_mul]
      have cancel : h*(↑H⁻¹:ZMod p)=1 := H.mul_inv
      apply congrArg ZMod.stdAddChar
      change h*(x:ZMod p)+(w:ZMod p)*k*(↑x⁻¹:ZMod p)=h*(x:ZMod p)+_
      linear_combination -(w:ZMod p)*k*(↑x⁻¹:ZMod p)*cancel
    _ = _ := Equiv.sum_comp E F

end YoungWu
end

-- OppositeFactorFourier
section
open Finset Complex
namespace YoungWu

noncomputable def oppositeResidueWeight {p : ℕ} [NeZero p] (S : Finset ℕ) (w : ℕ→ℂ) (x : ZMod p) : ℂ :=
  ∑ n∈S,if (n:ZMod p)=x then w n else 0

end YoungWu
end

-- HeckePeriodUnfold
section
open MeasureTheory
open scoped ENNReal
namespace YoungWu

noncomputable def hurwitzHeckePeriod {Γ X:Type*} [SMul Γ X] (f:X→ℝ≥0∞) (x:X):ℝ≥0∞:=
  ∑'γ:Γ,f (γ • x)

noncomputable def hurwitzHeckePacketOp {I G:Type*} [Mul G] (A:I→G) (f:G→ℝ≥0∞) (x:G):ℝ≥0∞:=
  ∑'i:I,f (A i*x)

theorem hurwitz_hecke_period_unfold {Γ X:Type*} [Group Γ] [MulAction Γ X] [Countable Γ]
    [MeasurableSpace X] [MeasurableConstSMul Γ X] {μ:Measure X} [SMulInvariantMeasure Γ X μ]
    {s:Set X} (fd:IsFundamentalDomain Γ s μ) {f w:X→ℝ≥0∞} (fm:Measurable f) (wm:Measurable w)
    (inv:∀γ:Γ,∀x,w (γ • x)=w x):
    (∫⁻x in s,hurwitzHeckePeriod (Γ:=Γ) f x*w x ∂μ)=∫⁻x,f x*w x ∂μ := by
  rw [fd.lintegral_eq_tsum'' (fun x=>f x*w x)]
  simpa only [hurwitzHeckePeriod,ENNReal.tsum_mul_right,inv] using
    (lintegral_tsum (μ:=μ.restrict s) (f:=fun (γ:Γ) x=>f (γ • x)*w x)
      (fun γ=>((fm.comp (measurable_const_smul γ)).mul wm).aemeasurable))

theorem hurwitz_hecke_packet_pair_symmetry {I G:Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ:Measure G) [μ.IsMulLeftInvariant] (A:I→G) (adj:I≃I) (ai:∀i,A (adj i)=(A i)⁻¹)
    (f g:G→ℝ≥0∞):
    (∑'i:I,∫⁻x,f (A i*x)*g x ∂μ)=(∑'i:I,∫⁻x,g (A i*x)*f x ∂μ) := by
  rw [←adj.tsum_eq (fun i=>∫⁻x,g (A i*x)*f x ∂μ)]
  apply tsum_congr
  intro i
  rw [ai]
  have eq:= (measurePreserving_mul_left μ (A i)).lintegral_comp_emb (measurableEmbedding_mulLeft _)
    (fun x=>g ((A i)⁻¹*x)*f x)
  simpa only [inv_mul_cancel_left, mul_comm (g _) (f _)] using eq

theorem hurwitz_hecke_packet_unfold {Γ I G:Type*} [Group Γ] [Countable Γ] [Countable I] [Group G]
    [MulAction Γ G] [MeasurableSpace G] [MeasurableMul G] [MeasurableConstSMul Γ G]
    {μ:Measure G} [SMulInvariantMeasure Γ G μ] {s:Set G} (fd:IsFundamentalDomain Γ s μ)
    (A:I→G) (right:Γ→I≃I) (action:∀γ i x,A i*(γ • x)=A (right γ i)*x)
    {f g:G→ℝ≥0∞} (fm:Measurable f) (gm:Measurable g) :
    (∫⁻x in s,hurwitzHeckePeriod (Γ:=Γ) g x*hurwitzHeckePacketOp A f x ∂μ)=
      ∑'i:I,∫⁻x,f (A i*x)*g x ∂μ := by
  have row (i:I):Measurable (fun x=>f (A i*x)):=fm.comp (measurable_const_mul _)
  have meas:Measurable (hurwitzHeckePacketOp A f):=by
    unfold hurwitzHeckePacketOp;fun_prop
  have inv (γ:Γ) (x:G):hurwitzHeckePacketOp A f (γ • x)=hurwitzHeckePacketOp A f x:=by
    unfold hurwitzHeckePacketOp;simp_rw [action];exact (right γ).tsum_eq (fun i:I=>f (A i*x))
  rw [hurwitz_hecke_period_unfold fd gm meas inv]
  simpa only [hurwitzHeckePacketOp,ENNReal.tsum_mul_right,mul_comm (g _) (∑'i,f _)] using
    (lintegral_tsum (μ:=μ) (f:=fun (i:I) x=>f (A i*x)*g x) (fun i=>((row i).mul gm).aemeasurable))

end YoungWu
end

-- FourAxisAbel
section
open Finset
namespace YoungWu

private theorem swap_rectangles {E : Type*} [AddCommMonoid E] (I J H L : Finset ℕ) (f : ℕ→ℕ→ℕ→ℕ→E) :
    (∑ i∈I,∑ j∈J,∑ h∈H,∑ l∈L,f i j h l)=∑ h∈H,∑ l∈L,∑ i∈I,∑ j∈J,f i j h l := by
  calc
    _=∑ z∈I×ˢJ,∑ w∈H×ˢL,f z.1 z.2 w.1 w.2 := by simp_rw [sum_product]
    _=_ := by rw [sum_comm];simp_rw [sum_product]

theorem hurwitz_four_axis_abel (a A b B t T u U : ℕ) (f g v w : ℕ→ℂ)
    (c : ℕ→ℕ→ℕ→ℕ→ℂ) {D : ℝ} (d0 : 0 ≤ D)
    (bound : ∀i∈Ioc a A,∀j∈Ioc b B,∀h∈Ioc t T,∀l∈Ioc u U,
      ‖∑ i'∈Ioc a i,∑ j'∈Ioc b j,∑ h'∈Ioc t h,∑ l'∈Ioc u l,c i' j' h' l'‖ ≤ D) :
    ‖∑ i∈Ioc a A,∑ j∈Ioc b B,∑ h∈Ioc t T,∑ l∈Ioc u U,(f i*g j)*(v h*w l)*c i j h l‖ ≤
    D*hurwitzWindowVariation a A f*hurwitzWindowVariation b B g*
      hurwitzWindowVariation t T v*hurwitzWindowVariation u U w := by
  let inner (i j : ℕ) := ∑ h∈Ioc t T,∑ l∈Ioc u U,(v h*w l)*c i j h l
  let E := D*hurwitzWindowVariation t T v*hurwitzWindowVariation u U w
  have e0 : 0 ≤ E := mul_nonneg (mul_nonneg d0 (hurwitz_window_variation_nonneg ..)) (hurwitz_window_variation_nonneg ..)
  have row (i : ℕ) (hi : i∈Ioc a A) (j : ℕ) (hj : j∈Ioc b B) :
      ‖∑ i'∈Ioc a i,∑ j'∈Ioc b j,inner i' j'‖ ≤ E := by
    let k (h l : ℕ) := ∑ i'∈Ioc a i,∑ j'∈Ioc b j,c i' j' h l
    have p (h : ℕ) (hh : h∈Ioc t T) (l : ℕ) (hl : l∈Ioc u U) :
        ‖∑ h'∈Ioc t h,∑ l'∈Ioc u l,k h' l'‖ ≤ D := by
      dsimp only [k];rw [←swap_rectangles];exact bound i hi j hj h hh l hl
    have q := hurwitz_rectangle_abel t T u U v w k d0 p
    dsimp only [inner];rw [swap_rectangles]
    simpa only [k,mul_sum] using q
  have q := hurwitz_rectangle_abel a A b B f g inner e0 row
  simp only [inner,mul_sum,mul_assoc] at q ⊢
  exact q.trans_eq (by dsimp only [E];ring)

end YoungWu
end
