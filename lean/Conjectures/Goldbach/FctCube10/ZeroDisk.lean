import Conjectures.Goldbach.FctCube10.Zero
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
section
-- C10ZeroDirection
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
open Filter Topology IsUltrametricDist Additive
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 1700000 in
abbrev Q := ℚ_[2]
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Disk
end
section
-- C10ZeroMatrix
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
open IsUltrametricDist Disk
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem n2 : ‖(2:Q)‖=1/2 := by simpa [one_div] using (Padic.norm_p (p:=2))
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem n4 : ‖(4:Q)‖=1/4 := by rw [show (4:Q)=2^2 by norm_num,norm_pow,n2];norm_num
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem n8 : ‖(8:Q)‖=1/8 := by rw [show (8:Q)=2^3 by norm_num,norm_pow,n2];norm_num
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem n16 : ‖(16:Q)‖=1/16 := by rw [show (16:Q)=2^4 by norm_num,norm_pow,n2];norm_num
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem close {x:Q} (h:‖x‖≤1/4) : ‖1+x‖=1 := by
  have ht : ‖x‖ < ‖(1:Q)‖ := by rw [norm_one];linarith
  rw [norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le,norm_one]
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem point_unit {x:Q} (h:‖x-1‖≤1/4) : ‖x‖=1 := by simpa using close h
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem sub_le {x y:Q} {B:ℝ} (hx:‖x‖≤B) (hy:‖y‖≤B) : ‖x-y‖≤B :=
  by rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem add_le {x y:Q} {B:ℝ} (hx:‖x‖≤B) (hy:‖y‖≤B) : ‖x+y‖≤B :=
  (norm_add_le_max _ _).trans (max_le hx hy)
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem mul_le {x y:Q} {B:ℝ} (hx:‖x‖≤1) (hy:‖y‖≤B) : ‖x*y‖≤B := by
  rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
def M (b c:Q) : ℝ := max 1 (max ‖b‖ ‖c‖)
set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8000 in
theorem matrix {q b c f d e d' u v w r s:Q}
    (hq:‖q‖≤1) (h0:q≠0) (hd:‖4*(4*q)*d^2‖=1) (he:‖2*d*e‖≤1)
    (hu:‖u‖≤M b c/4) (hv:‖v‖≤M b c/4) (hw:‖w‖≤M b c/4) (hr:‖r‖≤M b c/4)
    (hs:‖s‖≤M b c/4)
    (hc:c+q+q*s=0)
    (hf:c-2*q*(1+q*w)+4*q*(1-2*q*(q*u))=f*d)
    (hg: -2*q*(b+q*r)+4*q*(b-2*q*(q*v))=f*e)
    (hd': c-2*q*(1+q*w)-b*(b-2*q*(q*v))+(b^2-c)*(1-2*q*(q*u))= -f*d') :
    ‖b/q‖≤1/4 ∧ ‖(b^2/4-c)/q-1‖≤1/4 ∧ ‖4*(b^2/4-c)*d'^2‖=1 := by
  have dq : d≠0 := by intro h;rw [h] at hd;norm_num at hd
  let E : Q := 1-s-2*q*w-8*q^2*u
  have hfd : f*d=q*E := by unfold E;linear_combination hc-hf
  have ht : ‖e/(2*q*d)‖≤1/4 := by
    rw [show e/(2*q*d)=4*(2*d*e)/(4*(4*q)*d^2) by field_simp;ring,
      norm_div,hd,div_one,norm_mul,n4]
    linarith
  have hb : b/q=r+4*q*v+E*(e/(2*q*d)) := by
    apply mul_right_cancel₀ (show (2*q*d:Q)≠0 from mul_ne_zero (mul_ne_zero (by norm_num) h0) dq)
    rw [add_mul,mul_assoc E,div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) h0) dq)]
    rw [show b/q*(2*q*d)=2*b*d by field_simp]
    apply mul_left_cancel₀ h0
    linear_combination d*hg+e*hfd
  have hone : 1 ≤ M b c := le_max_left _ _
  have hn : 0 ≤ M b c := by linarith
  have hE : ‖E-1‖≤M b c/4 := by
    rw [show E-1= -s-2*q*w-8*q^2*u by unfold E;ring]
    exact sub_le (sub_le (by rw [norm_neg];exact hs)
      (mul_le (mul_le (by rw [n2];norm_num) hq) hw))
      (mul_le (mul_le (by rw [n8];norm_num) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq)) hu)
  have hE' : ‖E‖≤M b c := by
    have h := add_le (hE.trans (by linarith : M b c/4 ≤ M b c)) (show ‖(1:Q)‖≤M b c by simpa)
    simpa using h
  have hb' : ‖b/q‖≤M b c/4 := by
    rw [hb]
    apply add_le (add_le hr (mul_le (mul_le (by rw [n4];norm_num) hq) hv))
    rw [norm_mul,div_eq_mul_one_div (M b c)]
    exact mul_le_mul hE' ht (norm_nonneg _) hn
  have hb'' : ‖b‖≤M b c/4 := by
    have hh := mul_le hq hb'
    rwa [mul_div_cancel₀ _ h0] at hh
  have hc' : ‖c‖≤max 1 (M b c/4) := by
    conv_lhs => rw [show c= -q-q*s by linear_combination hc]
    exact sub_le (by rw [norm_neg];exact hq.trans (le_max_left _ _))
      ((mul_le hq hs).trans (le_max_right _ _))
  have hM : M b c=1 := by
    apply le_antisymm _ hone
    have h : M b c≤max 1 (M b c/4) :=
      max_le (le_max_left _ _) (max_le (hb''.trans (le_max_right _ _)) hc')
    exact (le_max_iff.mp h).elim id (fun h => by linarith)
  rw [hM] at hu hv hw hr hs hb' hb'' hE hc'
  have hB : ‖b^2/4/q‖ ≤ 1/4 := by
    rw [show b^2/4/q=b*(b/q)/4 by ring,norm_div,norm_mul,n4]
    nlinarith [mul_le_mul hb'' hb' (norm_nonneg _) (by norm_num)]
  have hc'' : ‖(b^2/4-c)/q-1‖ ≤ 1/4 := by
    rw [show (b^2/4-c)/q-1=b^2/4/q+s by field_simp;linear_combination -4*hc]
    exact add_le hB hs
  refine ⟨hb',hc'',?_⟩
  have hf' : ‖f*d‖=‖q‖ := by rw [hfd,norm_mul,point_unit hE,mul_one]
  have hu' : ‖b^2-c‖≤1 := by
    apply sub_le
    · rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (by linarith)
    · rwa [max_eq_left (by norm_num : (1:ℝ)/4≤1)] at hc'
  let R := q*w-b*q*v+(b^2-c)*q*u
  have hR : ‖R‖≤1/4 := by
    exact add_le (sub_le (mul_le hq hw) (mul_le (mul_le (by linarith) hq) hv)) (mul_le (mul_le hu' hq) hu)
  have hd1 : f*d'=2*q*(1+R) := by unfold R;linear_combination hd'
  have hd2 : ‖f*d'‖ = ‖2*q‖ := by rw [hd1,norm_mul,close hR,mul_one]
  have hd3 : ‖d'‖=‖2*d‖ := by
    rw [norm_mul] at hf' hd2
    have hf0 : f ≠ 0 := by intro h;rw [h] at hf';simp at hf';exact (norm_ne_zero_iff.mpr h0) hf'.symm
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hf0)
    rw [hd2,norm_mul,norm_mul,←hf'];ring
  have hc3 : ‖b^2/4-c‖=‖q‖ := by
    have h := point_unit hc''
    rwa [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr h0)] at h
  rw [norm_mul,norm_mul,hc3,norm_pow,hd3,norm_mul,n2,n4]
  rw [norm_mul,norm_mul,norm_mul,norm_pow,n4] at hd
  linarith
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
section
-- C10ZeroValuation
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem A_ne : Pure.A ≠ 0 := by
  intro h
  have hh := Pure.A5
  rw [h] at hh
  norm_num at hh
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem absNorm_A : (Ideal.span {Pure.A}).absNorm = 2 := by
  apply (Nat.pow_left_injective (n:=5) (by decide))
  dsimp only
  rw [←map_pow,Ideal.span_singleton_pow,Pure.A5]
  simpa [RingOfIntegers.rank,degree_L] using (Ideal.absNorm_span_natCast (S:=𝓞 L) 2)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def twoPlace : HeightOneSpectrum (𝓞 L) where
  asIdeal := Ideal.span {Pure.A}
  isPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_A]; exact Nat.prime_two)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp A_ne
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def v (x:L) : ℤ := -log (twoPlace.valuation L x)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def θ : L := γ/4
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
def lam (α:ℚ) : L := (θ - (α:L))⁻¹
variable {x y:L}
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_mul (hx:x≠0) (hy:y≠0) : v (x*y)=v x+v y := by
  rw [v,map_mul,log_mul ((twoPlace.valuation L).ne_zero_iff.mpr hx)
    ((twoPlace.valuation L).ne_zero_iff.mpr hy),neg_add,v,v]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_eq (hx:x≠0) (hy:y≠0) (h:v x<v y) : v (x+y)=v x := by
  rw [v,v,Valuation.map_add_eq_of_lt_left]
  exact (log_lt_log ((twoPlace.valuation L).ne_zero_iff.mpr hy)
    ((twoPlace.valuation L).ne_zero_iff.mpr hx)).mp (neg_lt_neg_iff.mp h)
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_pow (x:L) (n:ℕ) : v (x^n) = n*v x := by
  rw [v,map_pow,log_pow,nsmul_eq_mul,v,mul_neg]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_inv (x:L) : v x⁻¹ = - v x := by rw [v,map_inv₀,log_inv,v]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_neg (x:L) : v (-x) = v x := by rw [v,Valuation.map_neg,v]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_w : v w = 1 := by
  rw [v,show w=(Pure.A:L) from rfl,twoPlace.valuation_of_algebraMap Pure.A,
    twoPlace.intValuation_singleton A_ne rfl,log_exp,neg_neg]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_two : v 2 = 5 := by rw [← w5,v_pow,v_w];norm_num
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_one : v 1 = 0 := by simp [v]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_zero : v 0 = 0 := by simp [v]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_div (hx:x≠0) (hy:y≠0) : v (x/y) = v x - v y := by
  rw [div_eq_mul_inv,v_mul hx (inv_ne_zero hy),v_inv,sub_eq_add_neg]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_odd {n:ℤ} (h:¬2 ∣ n) : v (n:L)=0 := by
  have he : Ideal.span {(2:ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 L)) twoPlace.asIdeal := by
    have h1 := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    apply (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide))).eq_of_le
      (twoPlace.isPrime.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_ofNat,←Pure.A5]
    exact Ideal.mem_span_singleton.mpr (dvd_pow_self Pure.A (by decide : 5≠0))
  have hn : (n:𝓞 L) ∉ twoPlace.asIdeal := by
    rw [← map_intCast (algebraMap ℤ (𝓞 L)) n,←Ideal.mem_comap,←he,Ideal.mem_span_singleton]
    exact h
  rw [v,show (n:L) = algebraMap (𝓞 L) L (n:𝓞 L) from (map_intCast _ _).symm,
      twoPlace.valuation_of_algebraMap,twoPlace.intValuation_eq_one_iff.mpr hn,log_one,neg_zero]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_int {n:ℤ} (hn:n≠0) : v (n:L)=5*(multiplicity (2:ℤ) n:ℤ) := by
  let k := multiplicity (2:ℤ) n
  obtain ⟨r,hr⟩ := pow_multiplicity_dvd (2:ℤ) n
  have hk : ¬2 ∣ r := by
    intro h
    have hm : FiniteMultiplicity (2:ℤ) n := Int.finiteMultiplicity_iff.mpr ⟨by decide,hn⟩
    apply hm.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    conv_rhs => rw [hr]
    exact mul_dvd_mul_left _ h
  have hr0 : r≠0 := fun h => hk (by rw [h];simp)
  have he : (n:L)=2^k*(r:L) := by
    conv_lhs => rw [hr]
    push_cast
    rfl
  rw [he,v_mul (pow_ne_zero k (by norm_num)) (Int.cast_ne_zero.mpr hr0),v_pow,
    v_two,v_odd hk,add_zero,mul_comm]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_rat {q:ℚ} (hq:q≠0) : v (q:L) = 5*padicValRat 2 q := by
  have hn : q.num≠0 := Rat.num_ne_zero.mpr hq
  have hd : (q.den:ℤ)≠0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def,← Int.cast_natCast,v_div (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hd),
    v_int hn,v_int hd,padicValRat.multiplicity_sub_multiplicity, ←Int.natCast_multiplicity 2 q.den, Nat.cast_ofNat,mul_sub]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ne (_hx:x≠0) (_hy:y≠0) (h:v x<v y) : x+y≠0 := by
  intro e
  have he := eq_neg_of_add_eq_zero_left e
  rw [he,v_neg] at h
  exact lt_irrefl _ h
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem w_ne : w≠0 := by
  intro h
  have hh := w5
  rw [h] at hh
  norm_num at hh
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_theta : v θ = -2 := by
  have hx : v (-w) < v 2 := by rw [v_neg,v_w,v_two];decide
  have hw := v_add_eq (neg_ne_zero.mpr w_ne) (by norm_num) hx
  have hw0 := v_add_ne (neg_ne_zero.mpr w_ne) (by norm_num) hx
  rw [add_comm,←sub_eq_add_neg,v_neg,v_w] at hw
  rw [add_comm,←sub_eq_add_neg] at hw0
  have h2 : (2:L)*w ≠ 0 := mul_ne_zero (by norm_num) w_ne
  have hy : v 1 < v (-(2*w)) := by
    rw [v_one,v_neg,v_mul (by norm_num) w_ne,v_two,v_w];decide
  have ho := v_add_eq one_ne_zero (neg_ne_zero.mpr h2) hy
  have ho0 := v_add_ne one_ne_zero (neg_ne_zero.mpr h2) hy
  rw [←sub_eq_add_neg,v_one] at ho
  rw [←sub_eq_add_neg] at ho0
  have he : θ = 75 * (1-2*w)/(2-w)^2 := by
    rw [eq_div_iff (pow_ne_zero _ hw0)]
    unfold θ
    linear_combination root_rational/4
  have h75 : v 75 = 0 := by simpa using v_odd (n:=75) (by decide)
  rw [he,v_div (mul_ne_zero (by norm_num) ho0) (pow_ne_zero _ hw0),
    v_pow,hw,v_mul (by norm_num) ho0,h75,ho];norm_num
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem theta_ne : θ≠0 := by
  intro h
  have h' := v_theta
  rw [h,v_zero] at h'
  contradiction
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_rat_iff {q:ℚ} (hq:q≠0) (k:ℤ) : 5*k ≤ v (q:L) ↔ ‖(q:ℚ_[2])‖ ≤ (2:ℝ)^(-k) := by
  have hq' : (q:ℚ_[2])≠0 := by exact_mod_cast hq
  rw [v_rat hq, Padic.norm_eq_zpow_neg_valuation hq',Padic.valuation_ratCast,Nat.cast_ofNat,
    zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)]
  omega
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_diff {α:ℚ} (h:‖(α:ℚ_[2])‖≤1) : v (θ-(α:L))= -2 ∧ θ-(α:L)≠0 := by
  by_cases hz:α=0
  · simpa [hz] using And.intro v_theta theta_ne
  have hn : (α:L)≠0 := by exact_mod_cast hz
  have hα : 5*0 ≤ v (α:L) := (v_rat_iff hz 0).mpr (by simpa using h)
  have ht : v θ < v (-(α:L)) := by rw [v_theta,v_neg];omega
  rw [sub_eq_add_neg]
  exact ⟨(v_add_eq theta_ne (neg_ne_zero.mpr hn) ht).trans v_theta,
    v_add_ne theta_ne (neg_ne_zero.mpr hn) ht⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_lam {α:ℚ} (h:‖(α:ℚ_[2])‖≤1) : v (lam α) = 2 := by
  rw [lam,v_inv,(v_diff h).1,neg_neg]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem lam_ne {α:ℚ} (h:‖(α:ℚ_[2])‖≤1) : lam α≠0 := inv_ne_zero (v_diff h).2
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ge (hx:x≠0) (hy:y≠0) (hs:x+y≠0) : min (v x) (v y) ≤ v (x+y) := by
  rw [v,v,v,min_le_iff,neg_le_neg_iff,neg_le_neg_iff]
  have h := (twoPlace.valuation L).map_add x y
  rcases le_max_iff.mp h with h|h
  · exact Or.inl ((log_le_log ((twoPlace.valuation L).ne_zero_iff.mpr hs)
      ((twoPlace.valuation L).ne_zero_iff.mpr hx)).mpr h)
  · exact Or.inr ((log_le_log ((twoPlace.valuation L).ne_zero_iff.mpr hs)
      ((twoPlace.valuation L).ne_zero_iff.mpr hy)).mpr h)
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Halve
end
