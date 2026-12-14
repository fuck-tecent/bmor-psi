import Mathlib
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.LinearAndWeyl

section
namespace KawadaWooley.Comparison
open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type*}

/-- Uniform complex bilinear bound, stable under arbitrary unit-bounded row
and column weights. -/
def box (S : Finset ι) (T : Finset κ) (F : ι → κ → ℂ)
    (u : ι → ℂ) (v : κ → ℂ) := ∑ i ∈ S,∑ j ∈ T,u i*v j*F i j

def bounded (S : Finset ι) (T : Finset κ) (F : ι → κ → ℂ) (B : ℝ) : Prop :=
  ∀ (u : ι → ℂ) (v : κ → ℂ), (∀ i ∈ S,‖u i‖≤1) → (∀ j ∈ T,‖v j‖≤1) →
    ‖box S T F u v‖≤B

def restrict (C : ι → κ → Prop) (F : ι → κ → ℂ) (i : ι) (j : κ) : ℂ :=
  if C i j then F i j else 0

private theorem modes {K : ℕ} [NeZero K] {a b : ℕ} (ha : a<K) (hb : b<K) :
    (∑ r : ZMod K, ZMod.stdAddChar (r*((a:ZMod K)-(b:ZMod K)))) = if a=b then (K:ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar K),ZMod.card]
  have h : (a:ZMod K)-(b:ZMod K)=0 ↔ a=b := by
    rw [sub_eq_zero]
    exact ⟨fun h => by simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h,
      fun h => by rw [h]⟩
  by_cases he : a=b <;> simp [h,he]

/-- An equality of bounded integer labels costs no factor in a bilinear
estimate: average the corresponding unit characters of a finite cyclic group. -/
theorem eq_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ} {K : ℕ}
    (hK : 0<K) (f : ι → ℕ) (g : κ → ℕ)
    (hf : ∀ i ∈ S,f i<K) (hg : ∀ j ∈ T,g j<K) (h : bounded S T F B) :
    bounded S T (restrict (fun i j => f i=g j) F) B := by
  letI : NeZero K := ⟨hK.ne'⟩
  intro u v hu hv
  let A (r : ZMod K) (i : ι) : ℂ := u i*ZMod.stdAddChar (r*(f i:ZMod K))
  let D (r : ZMod K) (j : κ) : ℂ := v j*ZMod.stdAddChar (-(r*(g j:ZMod K)))
  have hmode (k : ZMod K) : ‖ZMod.stdAddChar k‖=1 := Circle.norm_coe _
  have ha (r : ZMod K) (i : ι) (hi : i∈S) : ‖A r i‖≤1 := by
    simpa only [A,norm_mul,hmode,mul_one] using hu i hi
  have hd (r : ZMod K) (j : κ) (hj : j∈T) : ‖D r j‖≤1 := by
    simpa only [D,norm_mul,hmode,mul_one] using hv j hj
  have hid : (K:ℂ)*box S T (restrict (fun i j => f i=g j) F) u v =
      ∑ r : ZMod K,box S T F (A r) (D r) := by
    unfold box
    rw [mul_sum,sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum,sum_comm]
    apply sum_congr rfl
    intro j hj
    have he (r : ZMod K) : A r i*D r j*F i j = (u i*v j*F i j)*
        ZMod.stdAddChar (r*((f i:ZMod K)-(g j:ZMod K))) := by
      dsimp only [A,D]
      rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]
      ring
    simp_rw [he]
    rw [←mul_sum,modes (hf i hi) (hg j hj)]
    by_cases hfg : f i=g j <;> simp [restrict,hfg,mul_comm]
  have hn := (norm_sum_le univ (fun r : ZMod K => box S T F (A r) (D r))).trans
    (sum_le_sum (fun r _ => h (A r) (D r) (ha r) (hd r)))
  rw [←hid,norm_mul,Complex.norm_natCast,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hn
  exact (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hK)).mp hn

/-- Additional independent row and column predicates are absorbed in the two
coefficients. -/
theorem independent_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ}
    (p : ι → Prop) (q : κ → Prop) (h : bounded S T F B) :
    bounded S T (restrict (fun i j => p i ∧ q j) F) B := by
  intro u v hu hv
  let A i := if p i then u i else 0
  let D j := if q j then v j else 0
  have ha (i : ι) (hi : i∈S) : ‖A i‖≤1 := by dsimp [A];split_ifs <;> simp_all
  have hd (j : κ) (hj : j∈T) : ‖D j‖≤1 := by dsimp [D];split_ifs <;> simp_all
  apply le_trans (b := ‖box S T F A D‖) _ (h A D ha hd)
  apply le_of_eq
  congr 1
  unfold box
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hp : p i <;> by_cases hq : q j <;> simp [restrict,A,D,hp,hq]

/-- Disjoint binary cuts may be estimated separately. -/
theorem union_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B E : ℝ}
    {L R U : ι → κ → Prop}
    (hu : ∀ i ∈ S,∀ j ∈ T,U i j ↔ L i j ∨ R i j)
    (hd : ∀ i ∈ S,∀ j ∈ T,¬(L i j ∧ R i j))
    (hL : bounded S T (restrict L F) B) (hR : bounded S T (restrict R F) E) :
    bounded S T (restrict U F) (B+E) := by
  intro u v hu' hv
  have he : box S T (restrict U F) u v = box S T (restrict L F) u v + box S T (restrict R F) u v := by
    unfold box;rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hh := hd i hi j hj
    have hh' := hu i hi j hj
    by_cases hl : L i j <;> by_cases hr : R i j <;> simp_all [restrict]
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hL u v hu' hv) (hR u v hu' hv))

/-- A strict comparison of two integer labels below 2^l increases the associated
bilinear bound by at most l. This is a finite form of Kumchev's Lemma 2.7. -/
theorem lt_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ}
    (h : bounded S T F B) (l : ℕ) (f : ι → ℕ) (g : κ → ℕ)
    (hf : ∀ i ∈ S,f i<2^l) (hg : ∀ j ∈ T,g j<2^l) :
    bounded S T (restrict (fun i j => f i<g j) F) ((l:ℝ)*B) := by
  induction l generalizing f g with
  | zero =>
    intro u v _ _
    have hz : box S T (restrict (fun i j => f i<g j) F) u v=0 := by
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      have hf' := hf i hi
      have hg' := hg j hj
      simp only [pow_zero] at hf' hg'
      simp [restrict,show ¬f i<g j by omega]
    simp [hz]
  | succ l ih =>
    let f' i := f i/2
    let g' j := g j/2
    have hf' (i : ι) (hi : i∈S) : f' i<2^l := by
      have hh := hf i hi;rw [pow_succ] at hh;dsimp [f'];omega
    have hg' (j : κ) (hj : j∈T) : g' j<2^l := by
      have hh := hg j hj;rw [pow_succ] at hh;dsimp [g'];omega
    let L := fun i j => f' i<g' j
    let R := fun i j => f' i=g' j ∧ f i % 2=0 ∧ g j % 2=1
    have hl : bounded S T (restrict L F) ((l:ℝ)*B) := ih f' g' hf' hg'
    have h₁ := independent_mask (fun i => f i % 2=0) (fun j => g j % 2=1) h
    have h₂ := eq_mask (by positivity : 0<2^l) f' g' hf' hg' h₁
    have he : restrict R F = restrict (fun i j => f' i=g' j) (restrict (fun i j => f i % 2=0 ∧ g j % 2=1) F) := by
      funext i j;by_cases hh : f' i=g' j <;> simp [restrict,R,hh]
    have hr : bounded S T (restrict R F) B := he ▸ h₂
    have hnew := union_mask (U := fun i j => f i<g j) (L := L) (R := R)
      (fun i _ j _ => by dsimp [L,R,f',g'];omega) (fun i _ j _ => by dsimp [L,R,f',g'];omega) hl hr
    simpa only [Nat.cast_succ,add_mul,one_mul] using hnew

end
end KawadaWooley.Comparison
end

section
namespace KawadaWooley.QuarticMonomial
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
noncomputable section

set_option maxHeartbeats 1600000 in
/-- Weyl's bound in the range of large Dirichlet denominators, uniformly over shorter intervals. -/
theorem large_denominator {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {q A L : ℕ} (a : ℤ), 1 ≤ P →
      P ≤ (q:ℝ) → (q:ℝ) ≤ 66*P^3 → (L:ℝ) ≤ 2*P → a.natAbs.Coprime q →
      |θ - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖ ≤ C*P^(7/8+ε) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k := 4) (by decide) hε
  refine ⟨C*(2:ℝ)^ε*(1440:ℝ)^(1/8:ℝ),by positivity,?_⟩
  intro P θ q A L a hP hqlo hqhi hLP hcop happ
  have hp0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hq : 0 < (q:ℝ) := hp0.trans_le hqlo
  by_cases hz : L=0
  · subst L; simp; positivity
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  let f : ℝ[X] := monomial 4 θ
  have hd : f.natDegree ≤ 4 := natDegree_monomial_le _
  have hc : f.coeff 4 = θ := by simp [f]
  have hs := hw f hd a q (Nat.cast_pos.mp hq) hcop (by simpa only [hc] using happ) A L (Nat.pos_of_ne_zero hz)
  have heval (n : ℕ) : f.eval (n:ℝ) = θ*(n:ℝ)^4 := by simp [f,eval_monomial]
  simp only [heval] at hs
  norm_num only [Nat.cast_ofNat,Int.reduceSub,zpow_neg,zpow_ofNat,Nat.reducePow] at hs
  let B := (q:ℝ)⁻¹+(L:ℝ)⁻¹+(q:ℝ)*(L:ℝ)^(-(4:ℝ))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL8 : (L:ℝ)^8 ≤ (2*P)^8 := pow_le_pow_left₀ hL.le hLP 8
  have hL7 : (L:ℝ)^7 ≤ (2*P)^7 := pow_le_pow_left₀ hL.le hLP 7
  have hL4 : (L:ℝ)^4 ≤ (2*P)^4 := pow_le_pow_left₀ hL.le hLP 4
  have hfirst : (L:ℝ)^8/(q:ℝ) ≤ 256*P^7 := by
    apply (div_le_iff₀ hq).mpr
    nlinarith only [hL8,mul_le_mul_of_nonneg_left hqlo (show 0 ≤ 256*P^7 by positivity)]
  have hthird : (q:ℝ)*(L:ℝ)^4 ≤ 1056*P^7 := by
    apply (mul_le_mul hqhi hL4 (by positivity) (by positivity)).trans_eq
    ring
  have hbnd : (L:ℝ)^8*B ≤ 1440*P^7 := by
    have he : (L:ℝ)^8*B = (L:ℝ)^8/(q:ℝ)+(L:ℝ)^7+(q:ℝ)*(L:ℝ)^4 := by
      dsimp [B]
      rw [Real.rpow_neg hL.le,show (L:ℝ)^(4:ℝ)=(L:ℝ)^4 from Real.rpow_natCast ..]
      field_simp <;> ring
    rw [he]
    nlinarith only [hfirst,hthird,hL7]
  have hscale : ((L:ℝ)^8*B)^(1/8:ℝ) = (L:ℝ)*B^(1/8:ℝ) := by
    rw [Real.mul_rpow (by positivity) hB, ← Real.rpow_natCast (L:ℝ) 8, ← Real.rpow_mul hL.le]
    norm_num
  have hb := Real.rpow_le_rpow (mul_nonneg (by positivity) hB) hbnd (show 0 ≤ (1/8:ℝ) by norm_num)
  rw [hscale,Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast P 7,← Real.rpow_mul hp0.le] at hb
  have hep := Real.rpow_le_rpow hL.le hLP hε.le
  rw [Real.mul_rpow (by norm_num) hp0.le] at hep
  apply hs.trans
  change C*((L:ℝ)^(1+ε))*B^(1/8:ℝ) ≤ _
  rw [Real.rpow_add hL,Real.rpow_one]
  calc _ = C*(L:ℝ)^ε*((L:ℝ)*B^(1/8:ℝ)) := by ring
       _ ≤ C*((2:ℝ)^ε*P^ε)*((1440:ℝ)^(1/8:ℝ)*P^(7*(1/8:ℝ))) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hep hC.le) hb (by positivity) (by positivity)
       _ = (C*(2:ℝ)^ε*(1440:ℝ)^(1/8:ℝ))*(P^ε*P^(7*(1/8:ℝ))) := by ring
       _ = _ := by rw [←Real.rpow_add hp0]; ring_nf

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley
open Finset MeasureTheory
noncomputable section

/-- Transfer an estimate for sums up to a real endpoint to a weighted
phase sum. Both endpoint errors occur because the lower endpoint is retained. -/
theorem dyadic_abel_error {a b E F K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (w : ℕ → ℂ) (d : ℂ) (f g : ℝ → ℂ)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Set.Icc a b))
    (hf : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ F)
    (hK : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ K)
    (herr : ∀ x ∈ Set.Icc a b, ‖(∑ n ∈ Icc 0 ⌊x⌋₊, w n)-d*x‖ ≤ E) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * w n) - d * ∫ t in a..b, f t‖ ≤
      E * (2*F + K*(b-a)) := by
  let A (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, w n
  let L (x : ℝ) := d * (x : ℂ)
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl,hab⟩
  have hb' : b ∈ Set.Icc a b := ⟨hab,le_rfl⟩
  have hE := (norm_nonneg _).trans (herr a ha')
  have hG := (norm_nonneg _).trans (hK a ha')
  have hder : Set.EqOn (deriv f) g (Set.Icc a b) := fun x hx => (hd x hx).deriv
  have hgi : IntegrableOn g (Set.Icc a b) volume := hg.integrableOn_compact isCompact_Icc
  have hS := sum_mul_eq_sub_sub_integral_mul w ha hab (fun x hx => (hd x hx).differentiableAt)
    ((hg.congr hder).integrableOn_compact isCompact_Icc)
  have hsum : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n*w n) =
      f b*A b - f a*A a - ∫ x in a..b, g x*A x := by
    rw [hS, intervalIntegral.integral_of_le hab]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun x hx => congrArg (fun z => z*A x) (hder ⟨hx.1.le,hx.2⟩)
  have hL (x : ℝ) : HasDerivAt L d x := by
    simpa [L] using ((hasDerivAt_id x).ofReal_comp.const_mul d)
  have hgi' : IntervalIntegrable g volume a b := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hgi
  have hbyparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := L) (u' := g) (v' := fun _ => d) (a := a) (b := b)
    (fun x hx => hd x (Set.uIcc_of_le hab ▸ hx)) (fun x _ => hL x) hgi'
      (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, mul_comm _ d] at hbyparts
  have hAg : IntervalIntegrable (fun x => g x*A x) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_mul_sum_Icc w ha hgi)
  have hLg : IntervalIntegrable (fun x => g x*L x) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (hg.mul ((by fun_prop : Continuous L).continuousOn)).integrableOn_compact isCompact_Icc
  have he (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖f x*(A x-L x)‖ ≤ F*E := by
    rw [norm_mul]
    exact mul_le_mul (hf x hx) (herr x hx) (norm_nonneg _) ((norm_nonneg _).trans (hf x hx))
  have hint : ‖∫ x in a..b, g x*(A x-L x)‖ ≤ K*E*(b-a) := by
    have hbnd (x : ℝ) (hx : x ∈ Set.uIoc a b) : ‖g x*(A x-L x)‖ ≤ K*E := by
      rw [Set.uIoc_of_le hab] at hx
      rw [norm_mul]
      exact mul_le_mul (hK x ⟨hx.1.le,hx.2⟩) (herr x ⟨hx.1.le,hx.2⟩) (norm_nonneg _) hG
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  have hdiff : (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n*w n) - d * ∫ x in a..b, f x =
      f b*(A b-L b) - f a*(A a-L a) - ∫ x in a..b, g x*(A x-L x) := by
    rw [hsum,hbyparts]
    simp only [mul_sub,intervalIntegral.integral_sub hAg hLg]
    ring
  rw [hdiff]
  have ht := norm_sub_le (f b*(A b-L b) - f a*(A a-L a)) (∫ x in a..b, g x*(A x-L x))
  linarith only [ht, norm_sub_le (f b*(A b-L b)) (f a*(A a-L a)), he b hb', he a ha', hint]

end
end KawadaWooley
end
