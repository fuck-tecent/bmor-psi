import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic
import Conjectures.Goldbach.Anon16Fermat5p19.Cluster020

section
/- Adapted from our verified (5,5,11) Part050 and Part009. -/
namespace F519Good
open Polynomial Finset

abbrev Value := WithZero (Multiplicative ℤ)
variable {K : Type*} [Field K] (v : Valuation K Value)

def VInt (A : K[X]) : Prop := ∀ n, v (A.coeff n) ≤ 1

noncomputable def liftPoly (A : K[X]) (h : VInt v A) : (v.valuationSubring)[X] :=
  ∑ n ∈ A.support, monomial n ⟨A.coeff n, h n⟩

theorem map_liftPoly (A : K[X]) (h : VInt v A) :
    (liftPoly v A h).map (v.valuationSubring.toSubring.subtype) = A := by
  classical
  simp only [liftPoly, Polynomial.map_sum, map_monomial]
  exact sum_monomial_eq A

theorem vint_eval {A : K[X]} (hA : VInt v A) {x : K} (hx : v x ≤ 1) :
    v (A.eval x) ≤ 1 := by
  let z : v.valuationSubring := ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩
  let q := (liftPoly v A hA).eval z
  have hvq := (v.mem_valuationSubring_iff (q : K)).mp q.property
  have hq : v.valuationSubring.toSubring.subtype q = A.eval x := by
    dsimp only [q]
    rw [← eval₂_at_apply, ← eval_map, map_liftPoly]
    rfl
  rw [← hq]
  exact hvq

theorem vint_quot {A C F : K[X]} (ha : A.Monic) (hA : VInt v A)
    (hF : VInt v F) (h : F = A*C) : VInt v C := by
  have hmon : (liftPoly v A hA).Monic := by
    have hne : liftPoly v A hA ≠ 0 := by
      intro h0
      have hm := map_liftPoly v A hA
      rw [h0, Polynomial.map_zero] at hm
      exact ha.ne_zero hm.symm
    let ι := v.valuationSubring.toSubring.subtype
    have hι : Function.Injective ι := Subtype.val_injective
    apply hι
    rw [map_one, ← leadingCoeff_map_of_leadingCoeff_ne_zero ι
      (fun h0 => (leadingCoeff_ne_zero.mpr hne) (hι (h0.trans (map_zero ι).symm)))]
    exact (congrArg Polynomial.leadingCoeff (map_liftPoly v A hA)).trans ha.leadingCoeff
  have hx : F /ₘ A = C := by rw [h, mul_divByMonic_cancel_left _ ha]
  have hy := map_divByMonic (v.valuationSubring.toSubring.subtype)
    (p := liftPoly v F hF) (q := liftPoly v A hA) hmon
  rw [map_liftPoly, map_liftPoly, hx] at hy
  intro n
  rw [← hy, coeff_map]
  apply (v.mem_valuationSubring_iff _).mp
  exact Subtype.prop ((liftPoly v F hF /ₘ liftPoly v A hA).coeff n)

theorem vint_map (T : (v.valuationSubring)[X]) : VInt v (T.map (v.valuationSubring.toSubring.subtype)) := by
  intro n
  rw [coeff_map]
  exact (v.mem_valuationSubring_iff _).mp (T.coeff n).property

theorem vint_mul {A B : K[X]} (hA : VInt v A) (hB : VInt v B) : VInt v (A*B) := by
  simpa only [Polynomial.map_mul, map_liftPoly] using
    vint_map v (liftPoly v A hA * liftPoly v B hB)

theorem vint_sub {A B : K[X]} (hA : VInt v A) (hB : VInt v B) : VInt v (A-B) := by
  simpa only [Polynomial.map_sub, map_liftPoly] using
    vint_map v (liftPoly v A hA - liftPoly v B hB)

theorem vint_C {c : K} (hc : v c ≤ 1) : VInt v (Polynomial.C c) := by
  let z : (v.valuationSubring) := ⟨c, (v.mem_valuationSubring_iff c).mpr hc⟩
  have h := vint_map v (Polynomial.C z)
  rw [map_C] at h
  exact h


private theorem vint_X : VInt v X := by
  intro n
  simp only [coeff_X]
  split <;> simp

theorem eval_near {F : K[X]} {x t : K} (hF : VInt v F) (ht : v t ≤ 1)
    (hf : F.eval t = 0) (hd : v (F.derivative.eval t) = 1) (hx : v (x - t) < 1) :
    v (F.eval x) = v (x - t) := by
  have hxi : v x ≤ 1 := by simpa only [sub_add_cancel] using v.map_add_le hx.le ht
  have hL : VInt v (X-C t) := vint_sub v (vint_X v) (vint_C v ht)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show F.IsRoot t from hf)
  have hQi : VInt v Q := vint_quot v (monic_X_sub_C t) hL hF hQ
  have hQt : v (Q.eval t) = 1 := by
    rw [hQ] at hd
    simpa using hd
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show (Q - C (Q.eval t)).IsRoot t by
    simp [Polynomial.IsRoot])
  have hRi : VInt v R := vint_quot v (monic_X_sub_C t) hL (vint_sub v hQi (vint_C v hQt.le)) hR
  have hRs := congrArg (eval x) hR
  simp only [eval_sub,eval_C,eval_mul,eval_X] at hRs
  have hQx : v (Q.eval x) = 1 := by
    refine (v.map_eq_of_sub_lt ?_).trans hQt
    rw [hQt,hRs,map_mul]
    exact (mul_le_of_le_one_right zero_le (vint_eval v hRi hxi)).trans_lt hx
  rw [hQ,eval_mul,eval_sub,eval_X,eval_C,map_mul,hQx,mul_one]

theorem eval_far {F : K[X]} {x : K} (hF : VInt v F) (hf : F.Monic)
    (hx : 1 < v x) : v (F.eval x) = v x^F.natDegree := by
  rw [eval_eq_sum_range,Finset.sum_range_succ,coeff_natDegree,hf.leadingCoeff,one_mul]
  rw [v.map_add_eq_of_lt_right, map_pow]
  rw [map_pow]
  apply v.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans hx).ne')
  intro i hi
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_left zero_le (hF i)).trans_lt
    (pow_lt_pow_right₀ hx (Finset.mem_range.mp hi))

section
variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  {x y q : E}
def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^4)


variable (u : Valuation E Γ)
theorem near_case (hx : u x ≤ 1) (hy : u y < 1) (hq : u q ≤ u y ^ 2) :
    u (pick x y q) = u y := by
  have hq1 : u q ≤ u y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : u (q-1) = 1 := by rw [u.map_sub_eq_of_lt_right (by rwa [u.map_one]),u.map_one]
  have hden : u (1+q*(q-1)*x^4) = 1 := by
    rw [u.map_add_eq_of_lt_left,u.map_one]
    rw [u.map_mul,u.map_mul,he,mul_one,u.map_pow,u.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hq2
  have hn : u (y*(1-q)^2)=u y := by
    rw [u.map_mul,u.map_pow,u.map_sub_swap,he,one_pow,mul_one]
  rw [pick,u.map_div,hden,div_one]
  by_cases h0 : u y = 0
  · have hh := le_antisymm (hq1.trans_eq h0) zero_le
    have hz : q = 0 := u.zero_iff.mp hh
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp
  · rw [u.map_add_eq_of_lt_left,hn]
    rw [hn,u.map_pow,pow_two]
    exact (mul_le_of_le_one_right zero_le hq2.le).trans_lt
      (hq.trans_lt (by rw [pow_two];exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) hy))

theorem unit_case (hx : u x ≤ 1) (hy : u y ≤ 1) (hq : u q = 1) (hu : u (q-1) < 1) :
    u (pick x y q) = 1 := by
  have hden : u (1+q*(q-1)*x^4)=1 := by
    rw [u.map_add_eq_of_lt_left,u.map_one]
    rw [u.map_mul,u.map_mul,hq,one_mul,u.map_pow,u.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,u.map_div,hden,div_one,u.map_add_eq_of_lt_right,u.map_pow,hq,one_pow]
  rw [u.map_mul,u.map_pow,u.map_pow,hq,one_pow,u.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < u x) (hy : 1 < u y) (hq : 1 < u q) :
    u (pick x y q) = u y / u x^4 := by
  have he : u (q-1) = u q := by rw [u.map_sub_eq_of_lt_left (by rwa [u.map_one])]
  have hden : u (1+q*(q-1)*x^4) = u q ^ 2 * u x ^ 4 := by
    rw [u.map_add_eq_of_lt_right,u.map_mul,u.map_mul,he,pow_two,u.map_pow]
    rw [u.map_one,u.map_mul,u.map_mul,he,u.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : u (y*(1-q)^2)=u y * u q ^ 2 := by rw [u.map_mul,u.map_pow,u.map_sub_swap,he]
  rw [pick,u.map_div,hden,u.map_add_eq_of_lt_left,hn,mul_comm (u q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,u.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

end

theorem pick_parity {F : K[X]} {x y t : K} (hF : VInt v F) (hf : F.Monic)
    (h9 : F.natDegree = 9) (ht : v t ≤ 1) (hr : F.eval t = 0)
    (hd : v (F.derivative.eval t) = 1) (he : y^2 = F.eval x) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [map_pow] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x ≤ 1 := by simpa only [sub_add_cancel] using v.map_add_le h.le ht
    rw [eval_near v hF ht hr hd h] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht
    have hy : v y ≤ 1 := by
      by_contra! hg
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le (vint_eval v hF hx))
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht)
    rw [eval_far v hF hf hx,h9] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 9 = v x * v x ^ (4*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

end F519Good
end

section
/- Adapted from our verified (5,5,11) Part029, now for a general integral nonic. -/
noncomputable section
namespace F519Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^4

theorem resultant_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (P : K[X]) : algebraMap K L (A.resultant P) =
      ((A.map (algebraMap K L)).roots.map (fun x => aeval x P)).prod := by
  rw [←resultant_map_map,←natDegree_map_eq_of_injective (algebraMap K L).injective A,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hs,(hm.map _).leadingCoeff,one_pow,one_mul]
  simp only [eval_map_algebraMap]

theorem signed_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) :
    algebraMap K L ((-1)^A.natDegree * eval t A) =
    ((A.map (algebraMap K L)).roots.map (fun x => x-algebraMap K L t)).prod := by
  have he := resultant_prod hm hs (X-C t)
  rw [natDegree_X_sub_C,resultant_X_sub_C_right A _ _ le_rfl] at he
  simpa only [map_sub,aeval_X,aeval_C] using he

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]


theorem root_eq {x : L} {F : K[X]} (hdiv : A ∣ F - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = (F.map (algebraMap K L)).eval x := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_pow,map_mul,ha,zero_mul] at h
  rw [eval_map_algebraMap]
  exact (sub_eq_zero.mp h).symm

theorem product_parity {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Multiset L) (f g : L → L)
    (h : ∀ x ∈ s, v (f x) = v (g x)^2) :
    v (s.map f).prod = v (s.map g).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        map_mul,map_mul,mul_pow,h a (Multiset.mem_cons_self _ _),
        ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

theorem extend_unit {x : K} (hx : v.valuation K x = 1) :
    w.valuation L (algebraMap K L x) = 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← he,map_mul,hx,hb,one_mul]
  have h := congrArg (algebraMap K L) he
  rw [map_mul] at h
  have hv := congrArg (w.valuation L) h
  rwa [map_mul,unit_extend v w b.property,mul_one,
    unit_extend v w (v.valuation_eq_one_iff_notMem.mp ha)] at hv


theorem extend_le {x : K} (hx : v.valuation K x ≤ 1) :
    w.valuation L (algebraMap K L x) ≤ 1 := by
  rcases lt_or_eq_of_le hx with hl|he
  · exact (extend_lt v w hl).le
  · exact (extend_unit v w he).le

include w in
theorem parity_splits {t : K} {F : K[X]} (hF : VInt (v.valuation K) F)
    (hf : F.Monic) (h9 : F.natDegree = 9) (ht : v.valuation K t ≤ 1) (hr : F.eval t = 0)
    (hd : v.valuation K (F.derivative.eval t) = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ F - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  apply pick_parity (w.valuation L) _ (hf.map (algebraMap K L))
    ((hf.natDegree_map _).trans h9) (extend_le v w ht) _ _ (root_eq hdiv hx) hn (hpow _)
  · intro i
    rw [coeff_map]
    exact extend_le v w (hF i)
  · rw [eval_map_apply,hr,map_zero]
  · rw [derivative_map,eval_map_apply]
    exact extend_unit v w hd

theorem parity {t : K} {F : K[X]} (hF : VInt (v.valuation K) F)
    (hf : F.Monic) (h9 : F.natDegree = 9) (ht : v.valuation K t ≤ 1) (hr : F.eval t = 0)
    (hd : v.valuation K (F.derivative.eval t) = 1)
    (hm : A.Monic) (hdiv : A ∣ F - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u hF hf h9 ht hr hd hm (SplittingField.splits A) hdiv

end F519Good
end
end
