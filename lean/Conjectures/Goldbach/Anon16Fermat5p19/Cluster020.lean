import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Resultant.Basic

section
/- Reworked from our verified (5,5,7) Part051. -/
namespace F519CGood

open Finset

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

theorem slope {n : ℕ} (hn : v (n : E) = 1) (ht : v t = 1) (h : v (x - t) < 1) :
    v (∑ i ∈ range n, x ^ i * t ^ (n - 1 - i)) = 1 := by
  have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x - t) < v t)).trans ht
  have hdiff (k : ℕ) : v (x^k - t^k) < 1 := by
    rw [← geom_sum₂_mul, v.map_mul]
    have hbound : v (∑ i ∈ range k, x^i * t^(k - 1 - i)) ≤ 1 := by
      apply v.map_sum_le
      intro i _
      simp [v.map_mul, v.map_pow, hx, ht]
    exact (mul_le_of_le_one_left zero_le hbound).trans_lt h
  have hbase : v ((n:E) * t^(n-1)) = 1 := by simp [v.map_mul, v.map_pow, hn, ht]
  refine (v.map_eq_of_sub_lt ?_).trans hbase
  rw [hbase, show (n:E) * t^(n-1) = ∑ _i ∈ range n, t^(n-1) by simp,
    ← Finset.sum_sub_distrib]
  apply v.map_sum_lt one_ne_zero
  intro i hi
  have hi' := mem_range.mp hi
  have hpow : t^(n-1) = t^i * t^(n-1-i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ n-1)]
  rw [hpow, ← sub_mul, v.map_mul, v.map_pow, ht, one_pow, mul_one]
  exact hdiff i


def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^9)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^9) = 1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,he,mul_one,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hq2
  have hn : v (y*(1-q)^2)=v y := by
    rw [v.map_mul,v.map_pow,v.map_sub_swap,he,one_pow,mul_one]
  rw [pick,v.map_div,hden,div_one]
  by_cases h0 : v y = 0
  · have hh := le_antisymm (hq1.trans_eq h0) zero_le
    have hz : q = 0 := v.zero_iff.mp hh
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp
  · rw [v.map_add_eq_of_lt_left,hn]
    rw [hn,v.map_pow,pow_two]
    exact (mul_le_of_le_one_right zero_le hq2.le).trans_lt
      (hq.trans_lt (by rw [pow_two];exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) hy))

theorem unit_case (hx : v x ≤ 1) (hy : v y ≤ 1) (hq : v q = 1) (hu : v (q-1) < 1) :
    v (pick x y q) = 1 := by
  have hden : v (1+q*(q-1)*x^9)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^9 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^9) = v q ^ 2 * v x ^9 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h19 : v (19:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^19 - t^19)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=19) (by simpa using h19) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^19-t^19) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^19) < v (x^19) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 19 = v x * v x ^ (9*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

end F519CGood
end

section
/- Reworked from our verified (5,5,11) Part008. -/
noncomputable section
namespace F519Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

theorem common_exponent (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : K, v.valuation K x = 1 → v.valuation K (x^m-1) < 1 := by
  let R := (𝓞 K) ⧸ v.asIdeal
  let : Field R := Ideal.Quotient.field _
  let : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R - 1
  have hp : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨m,hp,?_⟩
  intro x hx
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [←he,map_mul,hx,hb,one_mul]
  have pow1 (u : 𝓞 K) (hu : v.valuation K (algebraMap (𝓞 K) K u) = 1) :
      Ideal.Quotient.mk v.asIdeal u ^ m = 1 := by
    apply FiniteField.pow_card_sub_one_eq_one
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (v.valuation_eq_one_iff_notMem.mp hu)
  have hmem : a^m-(b:𝓞 K)^m ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,map_pow,pow1 a ha,pow1 _ hb,sub_self]
  have hd : v.valuation K (algebraMap (𝓞 K) K (a^m-(b:𝓞 K)^m)) < 1 :=
    (v.valuation_lt_one_iff_mem _).mpr hmem
  rw [map_sub,map_pow,map_pow,←he,mul_pow,←sub_one_mul, map_mul,map_pow,hb,one_pow,mul_one] at hd
  exact hd

variable [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

theorem extend_lt {x : K} (hx : v.valuation K x < 1) :
    w.valuation L (algebraMap K L x) < 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) < 1 := by
    rwa [←he,map_mul,hb,mul_one]
  have hb' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b)) = 1 :=
    w.valuation_eq_one_iff_notMem.mpr
      (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr b.property)
  have ha' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mp
      ((v.valuation_lt_one_iff_mem _).mp ha))
  have h := congrArg (algebraMap K L) he
  rw [map_mul,← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h
  rwa [←h,map_mul,hb',mul_one] at ha'

theorem extend_strict {x y : K} (h : v.valuation K x < v.valuation K y) :
    w.valuation L (algebraMap K L x) < w.valuation L (algebraMap K L y) := by
  have hy := lt_of_le_of_lt zero_le h
  have hn : y ≠ 0 := (v.valuation K).ne_zero_iff.mp hy.ne'
  have hw : 0 < w.valuation L (algebraMap K L y) :=
    pos_iff_ne_zero.mpr ((w.valuation L).ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn))
  have hv := extend_lt v w (x := x/y)
    (by rw [(v.valuation K).map_div]; exact (div_lt_one₀ hy).mpr h)
  rwa [map_div₀,(w.valuation L).map_div,div_lt_one₀ hw] at hv

theorem restrict_eq {x y : K} (h : w.valuation L (algebraMap K L x) =
    w.valuation L (algebraMap K L y)) : v.valuation K x = v.valuation K y := by
  rcases lt_trichotomy (v.valuation K x) (v.valuation K y) with hx|hx|hx
  · exact False.elim ((extend_strict v w hx).ne h)
  · exact hx
  · exact False.elim ((extend_strict v w hx).ne h.symm)

omit [NumberField K] in
theorem unit_extend {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    w.valuation L (algebraMap K L (algebraMap (𝓞 K) K a)) = 1 := by
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L,IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  exact w.valuation_eq_one_iff_notMem.mpr (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr ha)

end F519Good
end
end

section
section
/- Reworked from our verified (5,5,7) Part053. -/
noncomputable section
namespace F519CGood
open NumberField IsDedekindDomain Polynomial F519Good
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^9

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

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^19-C (t^19)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^19-(algebraMap K L t)^19) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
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

include w in
theorem parity_splits {t c : K} (h19 : v.valuation K (19:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^19-C (t^19)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h19)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h19 : v.valuation K (19:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^19-C (t^19)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h19 ht hc hm (SplittingField.splits A) hdiv

end F519CGood

end
end

section
/- Adapted from our (5,5,7) Part101 to the monic twisted degree nineteen model. -/
namespace F519CGood
open NumberField Polynomial IsDedekindDomain
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^19-C (-(5^19/4))) :
    (AdjoinRoot.root F)^19 = -(5^19/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c19_good (hf : F = X^19-C (-(5^19/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (190:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 190) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨95,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨38,by ring⟩
  have h19 : v.valuation K 19 = 1 := by simpa only [map_ofNat] using hu 19 ⟨10,by ring⟩
  have heq : t^19 = -(5^19/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^19 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 19 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 19 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^19-C (t^19)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h19 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F519CGood

end
end
