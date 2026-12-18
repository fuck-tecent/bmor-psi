import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial
open scoped ComplexConjugate BigOperators
namespace FejerPath
noncomputable section

def e (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

lemma unit (t : ℝ) : ‖e t‖ = 1 := by simp [e]

lemma param {z : ℂ} (hz : ‖z‖ = 1) : e z.arg = z := by
  simpa [e,hz] using Complex.norm_mul_exp_arg_mul_I z

lemma on_circle {P Q : ℂ[X]} (h : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = Q.eval z) : P = Q := by
  have ha (t : ℝ) (ht : t ∈ Set.Ioo 0 Real.pi) : (e t).arg = t := by
    unfold e
    rw [Complex.arg_exp_mul_I]
    apply (toIocMod_eq_self _).mpr
    exact ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩
  have hi : Set.InjOn e (Set.Ioo 0 Real.pi) :=
    fun a ha' b hb he => (ha a ha').symm.trans ((congrArg Complex.arg he).trans (ha b hb))
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ioo_infinite Real.pi_pos).image hi).mono
  rintro _ ⟨t,_,rfl⟩
  exact h _ (unit t)

def adj (P : ℂ[X]) := P.reverse.map (starRingEnd ℂ)

lemma adj_eval (P : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    (adj P).eval z = z^P.natDegree * conj (P.eval (conj z)⁻¹) := by
  let _ := invertibleOfNonzero (inv_ne_zero hz)
  have hr := eval₂_reverse_mul_pow (starRingEnd ℂ) z⁻¹ P
  rw [invOf_eq_inv,inv_inv,← eval_map,← eval_map] at hr
  have he : (P.map (starRingEnd ℂ)).eval z⁻¹ = conj (P.eval (conj z)⁻¹) := by
    simpa only [map_inv₀,starRingEnd_self_apply] using
      (eval_map_apply (p := P) (starRingEnd ℂ) ((conj z)⁻¹))
  rw [← he,← hr,inv_pow,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hz),mul_one]
  rfl

def encodes (J : ℕ) (P : ℂ[X]) (f : ℝ → ℝ) :=
  ∀ t, P.eval (e t) = (e t)^J * (f t:ℂ)

lemma symmetric {J : ℕ} {P : ℂ[X]} {f : ℝ → ℝ} (h : encodes J P f) :
    X ^ P.natDegree * P = X ^ (2*J) * adj P := by
  apply on_circle
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he := h z.arg
  rw [param hz] at he
  simp only [eval_mul,eval_pow,eval_X,adj_eval P hn,inv_inv,he,
    map_mul,map_pow,Complex.conj_ofReal,← Complex.inv_eq_conj hz,inv_pow]
  rw [two_mul,pow_add]
  field_simp

lemma reciprocate {J : ℕ} {P : ℂ[X]} {f : ℝ → ℝ} (h : encodes J P f) {a : ℂ}
    (ha : a ≠ 0) (hr : P.eval a = 0) : P.eval (conj a)⁻¹ = 0 := by
  have eq := congrArg (eval a) (symmetric h)
  simp only [eval_mul,eval_pow,eval_X,adj_eval P ha,hr,mul_zero] at eq
  have hc := (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ ha)
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ ha))

lemma ene (t : ℝ) : e t ≠ 0 := Complex.exp_ne_zero _

lemma absent {J : ℕ} {P : ℂ[X]} {f : ℝ → ℝ} (h : encodes J P f) (hf : ∀ t, 0 < f t)
    {a : ℂ} (ha : P.eval a = 0) : ‖a‖ ≠ 1 := by
  intro he
  have hu := h a.arg
  rw [param he,ha] at hu
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  exact mul_ne_zero (pow_ne_zero _ hn) (Complex.ofReal_ne_zero.mpr (hf _).ne') hu.symm

lemma take_pair {J : ℕ} {P : ℂ[X]} {f : ℝ → ℝ} (h : encodes (J+1) P f)
    (hf : ∀ t, 0 < f t) {a : ℂ} (ha : P.eval a = 0) (hn : a ≠ 0) :
    ∃ R : ℂ[X], encodes J R (fun t => f t / ‖e t - a‖^2) := by
  have ha' := absent h hf ha
  have hb : (conj a)⁻¹ ≠ a := by
    intro he
    have he' : a * conj a = 1 := by
      nth_rw 1 [← he]
      exact inv_mul_cancel₀ (by simpa using hn)
    rw [Complex.mul_conj',← Complex.ofReal_pow] at he'
    have hr : ‖a‖^2 = 1 := by exact_mod_cast he'
    exact ha' (by nlinarith [norm_nonneg a])
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from ha)
  have hr := reciprocate h hn ha
  rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hr
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr
    (show Q.IsRoot (conj a)⁻¹ from (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr hb))
  refine ⟨C (-(conj a)⁻¹) * R,?_⟩
  intro t
  have hl : e t ≠ a := fun hh => ha' (hh ▸ unit t)
  have hd : (↑‖e t - a‖:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hl)))
  have hu := h t
  rw [hQ,hR,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,pow_succ] at hu
  rw [eval_mul,eval_C,Complex.ofReal_div,Complex.ofReal_pow,← mul_div_assoc,
    eq_div_iff hd,← Complex.mul_conj',map_sub,← Complex.inv_eq_conj (unit t)]
  apply mul_right_cancel₀ (ene t)
  rw [mul_assoc ((e t)^J),mul_comm (f t:ℂ),← mul_assoc ((e t)^J),← hu]
  have hca : conj a ≠ 0 := by simpa using hn
  field_simp [ene t,hca]
  ring

lemma strict_factor (J : ℕ) (P : ℂ[X]) (f : ℝ → ℝ) (h : encodes J P f)
    (hf : ∀ t, 0 < f t) :
    ∃ Q : ℂ[X], Q.natDegree ≤ J ∧ ∀ t, f t = ‖Q.eval (e t)‖^2 := by
  induction J generalizing P f with
  | zero =>
    have hn : P ≠ 0 := by
      intro he
      have ht := h 0
      simp [he] at ht
      exact (Complex.ofReal_ne_zero.mpr (hf 0).ne') ht.symm
    have hu := congrArg natDegree (symmetric h)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,mul_zero,pow_zero,one_mul] at hu
    have hl : (adj P).natDegree ≤ P.natDegree :=
      natDegree_map_le.trans P.reverse_natDegree_le
    have hc := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    have he (t : ℝ) : P.coeff 0 = (f t:ℂ) := by
      have ht := h t
      rw [hc,eval_C,pow_zero,one_mul] at ht
      exact ht
    refine ⟨C (↑(Real.sqrt (f 0)):ℂ),by simp,?_⟩
    intro t
    rw [eval_C,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hf 0).le]
    exact Complex.ofReal_injective ((he t).symm.trans (he 0))
  | succ J ih =>
    by_cases hz : P.eval 0 = 0
    · obtain ⟨R,hr⟩ := dvd_iff_isRoot.mpr (show P.IsRoot 0 from hz)
      have hh : encodes J R f := by
        intro t
        have he := h t
        rw [hr,map_zero,sub_zero,eval_mul,eval_X,pow_succ',mul_assoc] at he
        exact mul_left_cancel₀ (ene t) he
      obtain ⟨Q,hQ,hF⟩ := ih R f hh hf
      exact ⟨Q,by omega,hF⟩
    have hd : P.degree ≠ 0 := by
      intro he
      have hn : P.natDegree = 0 := natDegree_eq_of_degree_eq_some he
      have ht := congrArg (eval (0:ℂ)) (symmetric h)
      rw [hn,pow_zero,one_mul,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul] at ht
      exact hz ht
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P hd
    have hn : a ≠ 0 := by intro he; subst a; exact hz ha
    obtain ⟨R,hR⟩ := take_pair h hf ha hn
    have he (t : ℝ) : 0 < ‖e t-a‖^2 := by
      have hu : e t ≠ a := fun hh => absent h hf ha (hh ▸ unit t)
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu)) _
    obtain ⟨Q,hQ,hF⟩ := ih R _ hR (fun t => div_pos (hf t) (he t))
    refine ⟨Q * (X-C a),natDegree_mul_le.trans ?_,?_⟩
    · rw [natDegree_X_sub_C]
      omega
    · intro t
      rw [eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_pow]
      exact (div_eq_iff (he t).ne').mp (hF t)

def amp (θ : ℝ) (z : ℂ) : ℝ := (z * e θ).re

lemma harmonic (j : ℕ) (t : ℝ) : e t ^ j = e (j*t) := by
  unfold e
  rw [← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma amp_real (a b θ : ℝ) :
    amp θ ((a:ℂ) - b*Complex.I) = a * Real.cos θ + b * Real.sin θ := by
  unfold amp e
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin]

def trig (J : ℕ) (c : ℝ) (a : ℕ → ℂ) (t : ℝ) :=
  c + 2 * ∑ j ∈ Icc 1 J, amp (j*t) (a j)

def pack (J : ℕ) (c : ℝ) (a : ℕ → ℂ) : ℂ[X] :=
  C (c:ℂ) * X^J + ∑ j ∈ Icc 1 J, (C (a j) * X^(J+j) + C (conj (a j)) * X^(J-j))

lemma pack_eval (J : ℕ) (c : ℝ) (a : ℕ → ℂ) :
    encodes J (pack J c a) (trig J c a) := by
  intro t
  simp only [pack,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum,trig,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,
    mul_add,mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun j hj => ?_
  have he : (2:ℂ) * amp (j*t) (a j) =
      a j * e t ^ j + conj (a j * e t ^ j) := by
    rw [harmonic,Complex.add_conj]
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
    rfl
  rw [he,map_mul,map_pow,← Complex.inv_eq_conj (unit t),inv_pow,
    pow_add]
  have hv : e t ^ (J-j) = e t ^ J * (e t ^ j)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ (ene t)),← pow_add,
      Nat.sub_add_cancel (mem_Icc.mp hj).2]
  rw [hv]
  ring

lemma read_coeffs {J : ℕ} (hj : 1 ≤ J) (c : ℝ) (a : ℕ → ℂ) :
    (pack J c a).coeff J = (c:ℂ) ∧ (pack J c a).coeff (J+1) = a 1 := by
  constructor
  · rw [pack,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,finsetSum_coeff,sum_eq_zero,add_zero]
    intro j h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
        ite_eq_right (by omega),ite_eq_right (by omega),zero_add]
  · rw [pack,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),zero_add,finsetSum_coeff,
      sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hj⟩)]
    · rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
        ite_eq_right (by omega),add_zero]
    · intro j _ h
      rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
        ite_eq_right (by omega),ite_eq_right (by omega),zero_add]

lemma upper_triangle (J : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ Icc 1 J, ∑ i ∈ range (J+1-k), F i (i+k)) =
    ∑ i ∈ range (J+1), ∑ j ∈ range (J+1), if i < j then F i j else 0 := by
  have he (k : ℕ) : range (J+1-k) = (range (J+1)).filter fun i => i+k < J+1 := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [he,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun k _ => i+k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    simp only [mem_filter,mem_range,mem_Icc] at *
    omega
  · intro a _ b _ h
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    refine ⟨j-i,?_,by omega⟩
    simp only [mem_filter,mem_Icc]
    omega

lemma triangle (J : ℕ) (F : ℕ → ℕ → ℝ) (hs : ∀ i j, F i j = F j i) :
    (∑ i ∈ range (J+1), ∑ j ∈ range (J+1), F i j) =
    (∑ i ∈ range (J+1), F i i) +
      2 * ∑ k ∈ Icc 1 J, ∑ i ∈ range (J+1-k), F i (i+k) := by
  let U i j := if i < j then F i j else 0
  have he (i j) : F i j = (if i = j then F i i else 0) + (U i j + U j i) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [U,h,h.ne,h.not_gt]
    · subst j; simp [U]
    · simp [U,h,h.ne',h.not_gt,hs j i]
  let I := range (J+1)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ((if i = j then F i i else 0) + (U i j + U j i)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq]
      have hh : (∑ i ∈ I, if i ∈ I then F i i else 0) = ∑ i ∈ I, F i i :=
        sum_congr rfl fun i hi => ite_eq_left hi
      rw [hh,sum_comm (f := fun i j => U j i),two_mul,upper_triangle]

def wave (J : ℕ) (w : ℕ → ℂ) (t : ℝ) := ∑ i ∈ range (J+1), w i * e t ^ i
def energy (J : ℕ) (w : ℕ → ℂ) := ∑ i ∈ range (J+1), ‖w i‖^2
def lag (J : ℕ) (w : ℕ → ℂ) (j : ℕ) :=
  ∑ i ∈ range (J+1-j), conj (w i) * w (i+j)

lemma expand_wave (J : ℕ) (w : ℕ → ℂ) (t : ℝ) :
    ‖wave J w t‖^2 = trig J (energy J w) (lag J w) t := by
  let z (i : ℕ) := w i * e t ^ i
  let F i j := (conj (z i) * z j).re
  have hs (i j) : F i j = F j i := by
    unfold F
    simp [Complex.mul_re,mul_comm]
  have hd (i) : F i i = ‖w i‖^2 := by
    unfold F
    rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    simp [z,unit]
  have hl (i j : ℕ) : F i (i+j) = amp (j*t) (conj (w i) * w (i+j)) := by
    unfold F z amp
    rw [map_mul,map_pow,pow_add,← harmonic,← Complex.inv_eq_conj (unit t),inv_pow]
    congr 1
    field_simp [ene t]
  have hu : ‖wave J w t‖^2 = ∑ i ∈ range (J+1), ∑ j ∈ range (J+1), F i j := by
    have he : (conj (wave J w t) * wave J w t).re = ‖wave J w t‖^2 := by
      rw [mul_comm,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
    rw [← he]
    simp only [wave,map_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  rw [hu,triangle J F hs]
  simp only [hd,hl,trig,energy,lag,amp,sum_mul,Complex.re_sum]

lemma same_coeff {J : ℕ} (hJ : 1 ≤ J) {c d : ℝ} {a b : ℕ → ℂ}
    (h : ∀ t, trig J c a t = trig J d b t) : c = d ∧ a 1 = b 1 := by
  have he : pack J c a = pack J d b := by
    apply on_circle
    intro z hz
    have hp := pack_eval J c a z.arg
    have hq := pack_eval J d b z.arg
    rw [param hz,h] at hp
    rw [param hz] at hq
    exact hp.trans hq.symm
  have hc := read_coeffs hJ c a
  rw [he] at hc
  have hd := read_coeffs hJ d b
  exact ⟨Complex.ofReal_injective (hc.1.symm.trans hd.1),hc.2.symm.trans hd.2⟩

open Filter Topology

def cut {J : ℕ} (u : Fin (J+1) → ℂ) (i : ℕ) : ℂ :=
  if h : i < J+1 then u ⟨i,h⟩ else 0

lemma compact_factor {J : ℕ} (hJ : 1 ≤ J) (a : ℕ → ℂ)
    (h : ∀ t, 0 ≤ trig J 1 a t) :
    ∃ w : ℕ → ℂ, ∀ t, trig J 1 a t = ‖wave J w t‖^2 := by
  let δ (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hu (n : ℕ) : ∃ u : Fin (J+1) → ℂ, ‖u‖ ≤ 2 ∧
      ∀ t, trig J 1 a t + δ n = ‖wave J (cut u) t‖^2 := by
    have hd : 0 < δ n := by unfold δ; positivity
    have he (t) : trig J (1+δ n) a t = trig J 1 a t + δ n := by unfold trig; ring
    obtain ⟨Q,hQ,hf⟩ := strict_factor J _ _ (pack_eval J (1+δ n) a)
      (fun t => by rw [he]; exact add_pos_of_nonneg_of_pos (h t) hd)
    have hw (t) : trig J (1+δ n) a t = ‖wave J Q.coeff t‖^2 := by
      rw [hf,eval_eq_sum_range' (show Q.natDegree < J+1 by omega)]
      rfl
    have hn : 1+δ n = energy J Q.coeff := (same_coeff hJ (fun t =>
      (hw t).trans (expand_wave J Q.coeff t))).1
    refine ⟨fun i => Q.coeff i.val,?_,?_⟩
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i
      have ha : ‖Q.coeff i.val‖^2 ≤ energy J Q.coeff :=
        single_le_sum (f := fun j => ‖Q.coeff j‖^2) (fun _ _ => sq_nonneg _) (mem_range.mpr i.isLt)
      have hd' : δ n ≤ 1 := by
        unfold δ
        rw [div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      change ‖Q.coeff i.val‖ ≤ 2
      nlinarith
    · intro t
      rw [← he,hw]
      unfold wave
      congr 2
      exact sum_congr rfl fun i hi => by simp [cut,mem_range.mp hi]
  choose u hub huf using hu
  obtain ⟨v,_,φ,hφ,hv⟩ :=
    (isCompact_closedBall (0 : Fin (J+1) → ℂ) 2).tendsto_subseq
      (x := u) (fun n => by simpa [Metric.mem_closedBall] using hub n)
  refine ⟨cut v,fun t => ?_⟩
  have hc : Continuous (fun z : Fin (J+1) → ℂ => ‖wave J (cut z) t‖^2) := by
    have hh (i : ℕ) : Continuous (fun z : Fin (J+1) → ℂ => cut z i) := by
      unfold cut
      by_cases hi : i < J+1 <;> simp [hi] <;> fun_prop
    unfold wave
    fun_prop
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => trig J 1 a t + δ (φ n)) atTop (𝓝 (trig J 1 a t)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := trig J 1 a t)).add
      (hd.comp hφ.tendsto_atTop)
  simp only [huf] at ht
  exact tendsto_nhds_unique ht ((hc.tendsto v).comp hv)

def angle (J : ℕ) := Real.pi / ((J+2:ℕ):ℝ)
def sine (J i : ℕ) := Real.sin ((i:ℝ)*angle J)
def vec (J i : ℕ) := sine J (i+1)
def edge (J i : ℕ) := sine J i * sine J (i+1)

lemma angle_eq (J : ℕ) : ((J+2:ℕ):ℝ) * angle J = Real.pi := by
  unfold angle
  field_simp

lemma last (J : ℕ) : sine J (J+2) = 0 := by rw [sine,angle_eq,Real.sin_pi]

lemma vec_pos (J i : ℕ) (hi : i < J+1) : 0 < vec J i := by
  have ha : 0 < angle J := by unfold angle; positivity
  unfold vec sine
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← angle_eq J]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i+1 < J+2 by omega)) ha

lemma step (J i : ℕ) :
    edge J i + edge J (i+1) = 2 * Real.cos (angle J) * (vec J i)^2 := by
  have hl : sine J i + sine J (i+2) = 2 * Real.cos (angle J) * vec J i := by
    unfold vec sine
    rw [show (i:ℝ)*angle J = ((↑(i+1:ℕ)):ℝ)*angle J - angle J by push_cast; ring,
        show (↑(i+2:ℕ):ℝ)*angle J = (↑(i+1:ℕ):ℝ)*angle J + angle J by push_cast; ring,
        Real.sin_sub,Real.sin_add]
    ring
  unfold vec at hl
  unfold edge vec
  linear_combination sine J (i+1) * hl

lemma edge_sum (J : ℕ) (u : ℕ → ℝ) :
    2 * Real.cos (angle J) * (∑ i ∈ range (J+1), (vec J i * u i)^2) =
    ∑ i ∈ range J, edge J (i+1) * ((u i)^2 + (u (i+1))^2) := by
  have hx (i : ℕ) : 2 * Real.cos (angle J) * (vec J i*u i)^2 =
      edge J i * (u i)^2 + edge J (i+1) * (u i)^2 := by
    rw [mul_pow,← mul_assoc,← step,add_mul]
  rw [mul_sum]
  simp only [hx,sum_add_distrib]
  rw [sum_range_succ' (fun i => edge J i * u i^2),
      sum_range_succ (fun i => edge J (i+1) * u i^2)]
  have h0 : edge J 0 = 0 := by simp [edge,sine]
  have h1 : edge J (J+1) = 0 := by unfold edge; rw [last,mul_zero]
  rw [h0,h1,zero_mul,zero_mul,add_zero,add_zero,add_comm,← sum_add_distrib]
  exact sum_congr rfl fun i _ => (mul_add _ _ _).symm

lemma path (J : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range J, x i * x (i+1) ≤ Real.cos (angle J) * ∑ i ∈ range (J+1), (x i)^2 := by
  let u (i : ℕ) := x i / vec J i
  have he (i : ℕ) (hi : i < J+1) : vec J i * u i = x i := by
    unfold u
    exact mul_div_cancel₀ _ (vec_pos J i hi).ne'
  have hs := edge_sum J u
  rw [sum_congr rfl (show ∀ i ∈ range (J+1), (vec J i*u i)^2 = (x i)^2 from
    fun i hi => by rw [he i (mem_range.mp hi)])] at hs
  suffices hh : 2 * (∑ i ∈ range J, x i * x (i+1)) ≤
      2 * Real.cos (angle J) * ∑ i ∈ range (J+1), (x i)^2 by linarith
  rw [hs,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have hn : 0 ≤ edge J (i+1) :=
    mul_nonneg (vec_pos J i (by omega)).le (vec_pos J (i+1) (by omega)).le
  have hu := mul_nonneg hn (sq_nonneg (u i-u (i+1)))
  rw [← he i (by omega),← he (i+1) (by omega)]
  change 2 * _ ≤ vec J i * vec J (i+1) * _
  change 0 ≤ vec J i * vec J (i+1) * _ at hu
  linarith

lemma first_bound {J : ℕ} {w : ℕ → ℂ} (h : energy J w = 1) :
    ‖lag J w 1‖ ≤ Real.cos (angle J) := by
  unfold lag
  rw [Nat.add_sub_cancel]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,RCLike.norm_conj]
  have hh := path J (fun i => ‖w i‖)
  unfold energy at h
  rw [h,mul_one] at hh
  exact hh

lemma extremal (J : ℕ) :
    ∑ i ∈ range J, vec J i * vec J (i+1) =
      Real.cos (angle J) * ∑ i ∈ range (J+1), (vec J i)^2 := by
  have hs := edge_sum J (fun _ => 1)
  simp only [mul_one,one_pow,one_add_one_eq_two,← sum_mul] at hs
  have hx : ∑ i ∈ range J, edge J (i+1) =
      ∑ i ∈ range J, vec J i * vec J (i+1) := rfl
  rw [hx] at hs
  linarith

lemma size (J : ℕ) :
    ∑ i ∈ range (J+1), (vec J i)^2 = (↑(J+2:ℕ):ℝ)/2 := by
  let u (i : ℕ) := Real.sin ((2*(i:ℝ)+1)*angle J)
  have hx (i : ℕ) :
      4 * Real.sin (angle J) * (vec J i)^2 =
        2 * Real.sin (angle J) - (u (i+1) - u i) := by
    unfold vec sine u
    rw [show (2 * (↑(i+1:ℕ):ℝ)+1)*angle J = 2*((↑(i+1:ℕ):ℝ)*angle J) + angle J by ring,
        show (2*(i:ℝ)+1)*angle J = 2*((↑(i+1:ℕ):ℝ)*angle J) - angle J by push_cast; ring,
        Real.sin_sq_eq_half_sub,Real.sin_add,Real.sin_sub]
    ring
  have hl : u (J+1) = -Real.sin (angle J) := by
    unfold u
    rw [show (2*(↑(J+1:ℕ):ℝ)+1)*angle J = 2*Real.pi - angle J by
      have ha := angle_eq J
      push_cast at ha ⊢
      linarith,Real.sin_two_pi_sub]
  have h0 : u 0 = Real.sin (angle J) := by simp [u]
  have hn : 0 < Real.sin (angle J) := by simpa [vec,sine] using vec_pos J 0 (by omega)
  apply mul_left_cancel₀ (show 4 * Real.sin (angle J) ≠ 0 by positivity)
  rw [mul_sum]
  simp only [hx]
  rw [sum_sub_distrib,sum_range_sub,sum_const,card_range,nsmul_eq_mul,hl,h0]
  push_cast
  ring

lemma exp_eq (i : ℕ) (t : ℝ) :
    Complex.exp (Complex.I * (i:ℂ) * (t:ℂ)) = e t ^ i := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma real_wave (J : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    ‖wave J (fun i => (v i:ℂ)) t‖^2 =
      (∑ i ∈ range (J+1), (v i)^2) + 2 * ∑ j ∈ Icc 1 J,
        (∑ i ∈ range (J+1-j), v i * v (i+j)) * Real.cos (j*t) := by
  rw [expand_wave]
  unfold trig
  congr 1
  · simp [energy,Complex.norm_real]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : lag J (fun i => (v i:ℂ)) j =
      (↑(∑ i ∈ range (J+1-j), v i * v (i+j)):ℂ) := by
    simp [lag]
  rw [he]
  simpa using amp_real (∑ i ∈ range (J+1-j), v i * v (i+j)) 0 (j*t)

lemma realize {J : ℕ} (hJ : 1 ≤ J) (a b : ℕ → ℝ)
    (h : ∀ θ : ℝ, 0 ≤ 1+2 * ∑ j ∈ Icc 1 J,
      (a j * Real.cos (j*θ) + b j * Real.sin (j*θ))) :
    (∃ w : Fin (J+1) → ℂ, (∑ k, ‖w k‖^2) = 1 ∧ ∀ θ : ℝ,
      1 + 2 * ∑ j ∈ Icc 1 J, (a j * Real.cos (j*θ) + b j * Real.sin (j*θ)) =
        ‖∑ k, w k * Complex.exp (Complex.I * (k.val:ℂ) * (θ:ℂ))‖^2) ∧
    Real.sqrt (a 1 ^ 2 + b 1 ^ 2) ≤ Real.cos (angle J) := by
  let z (j : ℕ) := (a j:ℂ) - b j*Complex.I
  obtain ⟨w,hw⟩ := compact_factor hJ z (by simpa only [trig,z,amp_real] using h)
  obtain ⟨hc,ha⟩ := same_coeff hJ fun t => (hw t).trans (expand_wave J w t)
  constructor
  · refine ⟨fun k => w k.val,?_,?_⟩
    · rw [Fin.sum_univ_eq_sum_range (fun k => ‖w k‖^2)]
      exact hc.symm
    · intro θ
      simp only [exp_eq,Fin.sum_univ_eq_sum_range (fun i => w i * e θ^i)]
      simpa only [trig,z,amp_real,wave] using hw θ
  · have hb := first_bound hc.symm
    rw [← ha] at hb
    have hh : ‖z 1‖ = Real.sqrt (a 1 ^ 2 + b 1 ^ 2) := by
      rw [Complex.norm_def]
      simp [z,Complex.normSq_apply,sq]
    rwa [← hh]

end
end FejerPath
open FejerPath

theorem Conjectures.Erdos.Ms14FourShiftTentFourierAndGeneralFejerOptimum : (
∀ (J : ℕ), 1 ≤ J →
  (∀ (a b : ℕ → ℝ),
    (∀ θ : ℝ,
      0 ≤ 1 + 2 * (Finset.Icc 1 J).sum (fun j =>
        a j * Real.cos ((j : ℝ) * θ) + b j * Real.sin ((j : ℝ) * θ))) →
    (∃ w : Fin (J + 1) → ℂ,
      (Finset.univ.sum (fun k : Fin (J + 1) => ‖w k‖ ^ 2) = 1) ∧
      (∀ θ : ℝ,
        1 + 2 * (Finset.Icc 1 J).sum (fun j =>
          a j * Real.cos ((j : ℝ) * θ) + b j * Real.sin ((j : ℝ) * θ)) =
          ‖Finset.univ.sum (fun k : Fin (J + 1) =>
            w k * Complex.exp (Complex.I * (k.val : ℂ) * (θ : ℂ)))‖ ^ 2)) ∧
    Real.sqrt (a 1 ^ 2 + b 1 ^ 2) ≤ Real.cos (Real.pi / ((J + 2 : ℕ) : ℝ))) ∧
  (let v : ℕ → ℝ := fun i => Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi / ((J + 2 : ℕ) : ℝ))
   let S : ℝ := (Finset.range (J + 1)).sum (fun i => (v i) ^ 2)
   let cstar : ℕ → ℝ := fun j =>
     S⁻¹ * (Finset.range (J + 1 - j)).sum (fun i => v i * v (i + j))
   S = ((J + 2 : ℕ) : ℝ) / 2 ∧
   cstar 1 = Real.cos (Real.pi / ((J + 2 : ℕ) : ℝ)) ∧
   ∀ θ : ℝ,
     1 + 2 * (Finset.Icc 1 J).sum (fun j => cstar j * Real.cos ((j : ℝ) * θ)) =
       S⁻¹ * ‖(Finset.range (J + 1)).sum (fun k =>
         (v k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 ∧
     0 ≤ 1 + 2 * (Finset.Icc 1 J).sum (fun j => cstar j * Real.cos ((j : ℝ) * θ)))) := by
  intro J hJ
  refine ⟨realize hJ,?_⟩
  intro v S cstar
  have hv : v = vec J := by
    funext i
    unfold v vec sine angle
    rw [mul_div_assoc]
  have hs : S = (↑(J+2:ℕ):ℝ)/2 := by unfold S; rw [hv,size]
  have hp : 0 < S := by rw [hs]; positivity
  refine ⟨hs,?_,?_⟩
  · have ha : ∑ i ∈ range J, v i * v (i+1) = Real.cos (angle J) * S := by
      unfold S
      rw [hv,extremal]
    unfold cstar
    rw [Nat.add_sub_cancel,ha,mul_comm (Real.cos _),← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    rfl
  · intro θ
    simp only [exp_eq]
    change (1 + 2 * ∑ j ∈ Icc 1 J, cstar j * Real.cos (j*θ) =
      S⁻¹ * ‖wave J (fun i => (v i:ℂ)) θ‖^2) ∧ _
    have he : 1 + 2 * ∑ j ∈ Icc 1 J, cstar j * Real.cos (j*θ) =
        S⁻¹ * ‖wave J (fun i => (v i:ℂ)) θ‖^2 := by
      rw [real_wave,mul_add,show (∑ i ∈ range (J+1), v i ^ 2) = S from rfl,
        inv_mul_cancel₀ hp.ne',mul_left_comm S⁻¹ (2:ℝ)]
      congr 2
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_assoc _ _ _
    exact ⟨he,he.symm ▸ mul_nonneg (inv_nonneg.mpr hp.le) (sq_nonneg _)⟩
