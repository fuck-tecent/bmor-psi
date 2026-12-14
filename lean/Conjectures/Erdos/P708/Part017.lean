import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Conjectures.Erdos.P708.Part016

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- SlimSeries.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
open Finset
set_option maxHeartbeats 1500000 in
private theorem floor_pair (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
  refine ⟨round_down a b hb, ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  have h := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at h
  have hm := Nat.mod_lt a hb
  have hlt : a ≤ (a/b+1)*b := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact_mod_cast hlt
set_option maxHeartbeats 1500000 in
private theorem scaled_mul {z t a v c : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (ht : t ≤ 1)
    (ha : 0 ≤ a) (hv : v ≤ S*z ∧ S*z ≤ v + 1)
    (hh : a ≤ S*t ∧ S*t ≤ a + c) :
    a*v/S ≤ S*(t*z) ∧ S*(t*z) ≤ a*v/S + (c+1) := by
  have h₁ := mul_le_mul_of_nonneg_left hv.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hv.2 ha
  have h₃ := mul_le_mul_of_nonneg_right hh.1 hz0
  have h₄ := mul_le_mul_of_nonneg_right hh.2 hz0
  have h₅ : a ≤ (S:ℝ) := hh.1.trans (by simpa using mul_le_mul_of_nonneg_left ht Spos.le)
  have hc : 0 ≤ c := by linarith only [hh.1, hh.2]
  constructor
  · apply (div_le_iff₀ Spos).mpr
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ Spos.le]
  · apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ Spos).mpr
    linarith only [h₂,h₅,mul_le_mul_of_nonneg_right h₄ Spos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hc) Spos.le]
set_option maxHeartbeats 1500000 in
private theorem term_pair {v : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hv : (v:ℝ) ≤ S*z ∧ S*z ≤ v + 1) (i : ℕ) :
    (logTerm v i:ℝ) ≤ S*z^(2*i+1) ∧
      S*z^(2*i+1) ≤ (logTerm v i:ℝ)+(3*(i:ℝ)+1) := by
  induction i with
  | zero => simpa only [Nat.cast_zero, mul_zero, zero_add, pow_one, logTerm] using hv
  | succ i ih =>
    have h := scaled_mul hz0 hz1 (pow_le_one₀ hz0 hz1) (Nat.cast_nonneg _) hv ih
    have hh := scaled_mul hz0 hz1 ((mul_le_of_le_one_left hz0 (pow_le_one₀ hz0 hz1)).trans hz1)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Spos.le) hv h
    have he : z^(2*(i+1)+1) = z^(2*i+1)*z*z := by
      rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega, pow_succ, pow_succ]
    have hp := floor_pair (logTerm v i*v*v) (S*S) (by decide)
    rw [logTerm, he]
    push_cast at hp ⊢
    have ee : (logTerm v i:ℝ)*v/S*v/S = (logTerm v i:ℝ)*v*v/(S*S) := by ring
    rw [ee] at hh
    exact ⟨hp.1.trans hh.1, by linarith only [hh.2,hp.2]⟩
set_option maxHeartbeats 1500000 in
private theorem series_pair {v : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hv : (v:ℝ) ≤ S*z ∧ S*z ≤ v + 1) (n : ℕ) :
    let a := nsum (fun i => 2*logTerm v i/(2*i+1)) n
    let t := ∑ i ∈ range n, z^(2*i+1)/(2*(i:ℝ)+1)
    (a:ℝ) ≤ 2*S*t ∧ 2*S*t ≤ a + 5*(n:ℝ) := by
  dsimp only
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    have h := term_pair hz0 hz1 hv n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hn' : 0 < 2*(n:ℝ)+1 := by linarith only [hn]
    have hp := floor_pair (2*logTerm v n) (2*n+1) (by omega)
    push_cast at hp
    have h₁ := (le_div_iff₀ hn').mp hp.1
    have h₂ := (div_le_iff₀ hn').mp hp.2
    have low : (↑(2*logTerm v n/(2*n+1):ℕ):ℝ) ≤ 2*S*(z^(2*n+1)/(2*(n:ℝ)+1)) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hn').mpr
      linarith only [h₁,h.1]
    have high : 2*S*(z^(2*n+1)/(2*(n:ℝ)+1)) ≤ (↑(2*logTerm v n/(2*n+1):ℕ):ℝ)+5 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn').mpr
      linarith only [h₂,h.2,hn]
    rw [nsum, Nat.cast_add, sum_range_succ, Nat.cast_succ]
    constructor
    · linarith only [ih.1,low]
    · linarith only [ih.2,high]
set_option maxHeartbeats 1500000 in
structure LogSeries (L : ℝ → ℝ) : Prop where
  div : ∀ {x y : ℝ}, 0 < x → 0 < y → L (x/y) = L x - L y
  pow : ∀ n : ℕ, L (2^n) = (n:ℝ)*L 2
  lower : ∀ {z : ℝ}, 0 ≤ z → z < 1 →
    ∑ i ∈ range 20, z^(2*i+1)/(2*(i:ℝ)+1) ≤ 1/2*L ((1+z)/(1-z))
  upper : ∀ {z : ℝ}, 0 ≤ z → z < 1 →
    1/2*L ((1+z)/(1-z)) ≤ (∑ i ∈ range 20, z^(2*i+1)/(2*(i:ℝ)+1)) +
      z^(2*20+1)/(1-z^2)
set_option maxHeartbeats 1500000 in
private theorem log_tail {z : ℝ} (h : 0 ≤ z) (hz : z ≤ 1/3) :
    2*S*(z^41/(1-z^2)) ≤ 1 := by
  have h₂ := pow_le_pow_left₀ h hz 2
  have h₄ := pow_le_pow_left₀ h hz 41
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [h₂] : (0:ℝ) < 1-z^2)).mpr
  norm_num [S] at h₂ h₄ ⊢
  linarith only [h₂,h₄]
set_option maxHeartbeats 1500000 in
theorem lowLog_bounds {L : ℝ → ℝ} (H : LogSeries L)
    {x y : ℕ} (hy : 0 < y) (h : y ≤ x) (h' : x ≤ 2*y) :
    (lowLog x y:ℝ) ≤ S*(L x-L y) ∧ S*(L x-L y) ≤ (lowLog x y:ℝ)+10000 := by
  let z := ((x:ℝ)-y)/(x+y)
  have h₀ : (0:ℝ) < y := by exact_mod_cast hy
  have h₁ : (y:ℝ) ≤ x := by exact_mod_cast h
  have h₂ : (x:ℝ) ≤ 2*y := by exact_mod_cast h'
  have h₃ : (0:ℝ) < x+y := by linarith only [h₀,h₁]
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h₁) h₃.le
  have hu : z ≤ 1/3 := (div_le_iff₀ h₃).mpr (by linarith only [h₂])
  have ht : z < 1 := by linarith only [hu]
  have eq : (1+z)/(1-z) = (x:ℝ)/y := by
    apply (div_eq_iff (by linarith only [ht] : 1-z ≠ 0)).mpr
    dsimp only [z]
    field_simp
    ring
  have hf := floor_pair ((x-y)*S) (x+y) (by omega)
  rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add,
    show ((x:ℝ)-y)*S/(x+y) = S*z by unfold z; ring] at hf
  have hs := series_pair hz ht.le hf 20
  have hl := H.lower hz ht
  have hh := H.upper hz ht
  rw [eq, H.div (lt_of_lt_of_le h₀ h₁) h₀] at hl hh
  dsimp only at hs
  rw [show 2*20+1 = (41:ℕ) by decide] at hh
  unfold lowLog
  constructor
  · linarith only [hs.1,mul_le_mul_of_nonneg_left hl Spos.le]
  · linarith only [hs.2,mul_le_mul_of_nonneg_left hh Spos.le,log_tail hz hu]
set_option maxHeartbeats 1500000 in
theorem log_bounds {L : ℝ → ℝ} (H : LogSeries L)
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 1000) :
    (loLog x:ℝ)/S ≤ L x ∧ L x ≤ (hiLog x:ℝ)/S := by
  have cert : span 1 1001 (fun n => decide (2^(lg n) ≤ n ∧ n ≤ 2*2^(lg n))) = true :=
    by decide +kernel
  obtain ⟨h,h'⟩ := of_decide_eq_true (span_elim cert hx (by omega))
  have hm := lowLog_bounds H (Nat.pow_pos (by decide : 0 < 2)) h h'
  have hd := lowLog_bounds H (show 0 < 1 from by decide)
    (show 1 ≤ 2 from by decide) (by decide)
  have h1 := H.pow 0
  norm_num at h1
  rw [Nat.cast_pow,Nat.cast_ofNat,H.pow] at hm
  rw [Nat.cast_ofNat,Nat.cast_one,h1,sub_zero] at hd
  have hn : 0 ≤ (lg x:ℝ) := Nat.cast_nonneg _
  constructor
  · apply (div_le_iff₀ Spos).mpr
    unfold loLog
    push_cast
    linarith only [hm.1,mul_le_mul_of_nonneg_left hd.1 hn]
  · apply (le_div_iff₀ Spos).mpr
    unfold hiLog loLog
    push_cast
    linarith only [hm.2,mul_le_mul_of_nonneg_left hd.2 hn]
end Erdos708.Slim
end

-- SlimAllLog.lean
section
namespace Erdos708.Slim
open Erdos708.ProductClock
def binaryLo (x : ℕ) := lowLog x (2^x.log2) + x.log2*lowLog 2 1
def binaryHi (x : ℕ) := binaryLo x + 10000*(x.log2+1)
theorem binary_bounds {L : ℝ → ℝ} (H : LogSeries L) {x : ℕ} (hx : 0 < x) :
    (binaryLo x:ℝ)/S ≤ L x ∧ L x ≤ (binaryHi x:ℝ)/S := by
  have h := Nat.log2_self_le hx.ne'
  have h' : x ≤ 2*2^x.log2 := by
    simpa only [pow_succ, mul_comm] using (Nat.lt_log2_self (n := x)).le
  have hm := lowLog_bounds H (Nat.pow_pos (by decide : 0 < 2)) h h'
  have hd := lowLog_bounds H (show 0 < 1 from by decide)
    (show 1 ≤ 2 from by decide) (by decide)
  have h1 := H.pow 0
  norm_num at h1
  rw [Nat.cast_pow,Nat.cast_ofNat,H.pow] at hm
  rw [Nat.cast_ofNat,Nat.cast_one,h1,sub_zero] at hd
  have hn : 0 ≤ (x.log2:ℝ) := Nat.cast_nonneg _
  constructor
  · apply (div_le_iff₀ Spos).mpr
    unfold binaryLo
    push_cast
    linarith only [hm.1,mul_le_mul_of_nonneg_left hd.1 hn]
  · apply (le_div_iff₀ Spos).mpr
    unfold binaryHi binaryLo
    push_cast
    linarith only [hm.2,mul_le_mul_of_nonneg_left hd.2 hn]
theorem log_ratio {L : ℝ → ℝ} (H : LogSeries L)
    (hmono : StrictMonoOn L {x | 0 < x})
    (hsub : ∀ {x : ℝ}, 0 < x → L x ≤ x - 1)
    {a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) : L b / b ≤ L a / a := by
  have h₁ : 0 < a := by linarith
  have h₂ := h₁.trans_le hab
  have h₅ : (1:ℝ) ≤ L 5 := by
    have hq := (log_bounds H (show 1 ≤ 5 by decide) (by decide)).1
    rw [Nat.cast_ofNat] at hq
    apply le_trans _ hq
    rw [le_div_iff₀ Spos,one_mul]
    exact_mod_cast (by decide +kernel : S ≤ loLog 5)
  have hₐ := h₅.trans (hmono.monotoneOn (by change (0:ℝ) < 5; norm_num) h₁ ha)
  have h := hsub (div_pos h₂ h₁)
  rw [H.div h₂ h₁, le_sub_iff_add_le] at h
  have hh := (le_div_iff₀ h₁).mp h
  apply (div_le_div_iff₀ h₂ h₁).mpr
  linarith only [hh, mul_le_mul_of_nonneg_right hₐ (sub_nonneg.mpr hab)]
end Erdos708.Slim
end

-- SlimPiFacts.lean
section
namespace Erdos708.ElementaryPi
open Erdos708.Slim
theorem log_facts_of_series {L : ℝ → ℝ} (H : LogSeries L)
    (hmono : StrictMonoOn L {x | 0 < x}) (hsub : ∀ {x : ℝ}, 0 < x → L x ≤ x - 1) :
    LogFacts L where
  lower := fun n hn _ => (binary_bounds H (x := n) (by omega)).1
  upper := fun n hn _ => (binary_bounds H (x := n) (by omega)).2
  ratio := fun a b ha hab => log_ratio H hmono hsub (by exact_mod_cast ha) (by exact_mod_cast hab)
end Erdos708.ElementaryPi
end

-- SlimRealLog.lean
section
namespace Erdos708.Slim
open Real Finset
theorem actual_series : LogSeries Real.log where
  div := fun hx hy => Real.log_div hx.ne' hy.ne'
  pow := Real.log_pow 2
  lower := fun h₀ h₁ => Real.sum_range_le_log_div h₀ h₁ 20
  upper := fun h₀ h₁ => Real.log_div_le_sum_range_add h₀ h₁ 20
theorem actual_log_bounds {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 1000) :
    (loLog x:ℝ)/S ≤ Real.log x ∧ Real.log x ≤ (hiLog x:ℝ)/S :=
  log_bounds actual_series hx hx'
theorem actual_local (x : ℝ) (hx : 1 ≤ x) :
    let z := 1/(2*x+1)
    2*z ≤ log (x+1)-log x ∧ log (x+1)-log x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2) := by
  let z := 1/(2*x+1)
  have hx' : 0 < x := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*x+1)).mpr
    linarith
  have hr : (1+z)/(1-z) = (x+1)/x := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    unfold z
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hz hz' 1
  have hu := Real.log_div_le_sum_range_add hz hz' 2
  rw [hr, Real.log_div (by positivity) hx'.ne'] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  change 2*z ≤ _ ∧ _ ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)
  exact ⟨by linarith only [hl], by rw [mul_div_assoc 2 (z^5)]; linarith only [hu]⟩
end Erdos708.Slim
end

-- SlimPrimeLog.lean
section
namespace Erdos708.ElementaryPi
open Erdos708.Slim
theorem actual_log_facts : LogFacts Real.log :=
  log_facts_of_series actual_series Real.strictMonoOn_log Real.log_le_sub_one_of_pos
end Erdos708.ElementaryPi
end

-- RampOrdered.lean
section
namespace Erdos708.ElementaryRamp
open Finset
noncomputable section
theorem enum_nodup {xs : List ℕ} {a : ℕ} (H : enumerationPage a xs = true) :
    xs.Nodup := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at H
    have hp : p ≤ limit := by tauto
    have hs : enumerationPage p ps = true := by tauto
    refine List.nodup_cons.mpr ⟨?_,ih hs⟩
    intro hm
    exact (Nat.lt_irrefl _) ((enum_exact hs hp).mp hm).1
def under (p : ℕ) : Finset ℕ := (range p).filter Nat.Prime
theorem pre_primes {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    a.Nodup ∧ a.toFinset = under p := by
  have h := (join all_checked linked).2.1
  change enumerationPage 1 allPrimes = true at h
  rw [H,enumeration_append,Bool.and_eq_true] at h
  have ha := h.1
  have hp := h.2
  simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hlt : endAt 1 a < p := by tauto
  have hg : noPrime (endAt 1 a+1) p = true := by tauto
  have hlim : p ≤ limit := by tauto
  refine ⟨enum_nodup ha,?_⟩
  ext q
  simp only [List.mem_toFinset,under,mem_filter,mem_range,enum_exact ha (by decide)]
  constructor
  · rintro ⟨_,hle,hpr⟩
    exact ⟨hle.trans_lt hlt,hpr⟩
  · rintro ⟨hlt',hpr⟩
    have hle : q ≤ endAt 1 a := by
      by_contra! hgt
      exact noPrime_sound hg (by omega) hlt' (by omega) hpr
    exact ⟨hpr.one_lt,hle,hpr⟩
theorem realV_pre {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    realV a = ∏ q ∈ under p, (1-1/(q:ℝ)) := by
  obtain ⟨h1,h2⟩ := pre_primes H
  rw [realV,← List.prod_toFinset _ h1,h2]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (mem_filter.mp hq).2
  have ha : 1 ≤ q := hp.one_le
  unfold vFactor
  rw [Nat.cast_sub ha, Nat.cast_one, sub_div]
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [div_self hq0]
theorem realK_pre {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    realK a = ∑ q ∈ under p, kFactor q := by
  obtain ⟨h1,h2⟩ := pre_primes H
  rw [realK,← List.sum_toFinset _ h1,h2]
end
end Erdos708.ElementaryRamp
end

-- RampLogCertificate.lean
section
namespace Erdos708.ElementaryRamp
open Finset
noncomputable section
private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]
theorem actual_log_scalar {p : ℕ} (hp : 0 < p) :
    (logLo p:ℝ)/scale ≤ Real.log p ∧ Real.log p ≤ (logHi p:ℝ)/scale :=
  Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp
theorem actual_log_enclosure : LogEnclosure Real.log where
  nonneg := fun _ hp ↦ Real.log_nonneg (by exact_mod_cast hp)
  lower := fun p hp _ ↦ by
    have h := (div_le_iff₀ scale_pos).mp (actual_log_scalar (p:=p) (by omega)).1
    simpa only [mul_comm] using h
  upper := fun p hp _ ↦ by
    have h := (le_div_iff₀ scale_pos).mp (actual_log_scalar (p:=p) (by omega)).2
    simpa only [mul_comm] using h
private theorem lo_sum : (∑ j ∈ Icc 1 (1000:ℕ), logLo j / j) =
    237891790369956324 := by decide +kernel
private theorem hi_sum : (∑ j ∈ Icc 1 (1000:ℕ), ceilD (logHi j) j) =
    237891790370347264 := by decide +kernel
theorem ordinary_sum_1000 :
    23.78917903 ≤ (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) ∧
    (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) ≤ 23.78917904 := by
  have lower (j : ℕ) (hj : j ∈ Icc 1 1000) :
      ((logLo j/j:ℕ):ℝ) ≤ (scale:ℝ)*(Real.log j/(j:ℝ)) := by
    have hi := mem_Icc.mp hj
    have h := actual_log_enclosure.lower j hi.1 (by unfold limit; omega)
    have hh := (floor_le (logLo j) j hi.1).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg j))
    simpa only [mul_div_assoc] using hh
  have upper (j : ℕ) (hj : j ∈ Icc 1 1000) :
      (scale:ℝ)*(Real.log j/(j:ℝ)) ≤ (ceilD (logHi j) j:ℝ) := by
    have hi := mem_Icc.mp hj
    have h := actual_log_enclosure.upper j hi.1 (by unfold limit; omega)
    have hh := (div_le_div_of_nonneg_right h (Nat.cast_nonneg j)).trans
      (ceil_ge (logHi j) j hi.1)
    simpa only [mul_div_assoc] using hh
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [← Nat.cast_sum,lo_sum,← mul_sum] at lo
  rw [← Nat.cast_sum,hi_sum,← mul_sum] at hi
  have h₁ : (237891790369956324:ℝ)/scale ≤ ∑ j ∈ Icc 1 (1000:ℕ), Real.log j/(j:ℝ) :=
    (div_le_iff₀ scale_pos).mpr (by simpa only [Nat.cast_ofNat,mul_comm] using lo)
  have h₂ : (∑ j ∈ Icc 1 (1000:ℕ), Real.log j/(j:ℝ)) ≤ (237891790370347264:ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr (by simpa only [Nat.cast_ofNat,mul_comm] using hi)
  exact ⟨(by norm_num [scale,Erdos708.Slim.S] : (23.78917903:ℝ) ≤
    (237891790369956324:ℝ)/scale).trans h₁,h₂.trans (by norm_num [scale,Erdos708.Slim.S])⟩
theorem log1000_digits : 6.9077552789 ≤ Real.log (1000:ℝ) ∧
    Real.log (1000:ℝ) ≤ 6.9077552790 := by
  have h := actual_log_scalar (p:=1000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : logLo 1000 = 69077552789821298 := by decide +kernel
  have hu : logHi 1000 = 69077552789921298 := by decide +kernel
  rw [hl,hu] at h
  constructor
  · exact (by norm_num [scale,Erdos708.Slim.S] : (6.9077552789:ℝ) ≤
      (69077552789821298:ℝ)/scale).trans h.1
  · exact h.2.trans (by norm_num [scale,Erdos708.Slim.S])
theorem logY_digits : 12.4292161968 ≤ Real.log (250000:ℝ) ∧
    Real.log (250000:ℝ) ≤ 12.429216197 := by
  have h := actual_log_scalar (p:=250000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : logLo 250000 = 124292161968443704 := by decide +kernel
  have hu : logHi 250000 = 124292161968623704 := by decide +kernel
  rw [hl,hu] at h
  constructor
  · exact (by norm_num [scale,Erdos708.Slim.S] : (12.4292161968:ℝ) ≤
      (124292161968443704:ℝ)/scale).trans h.1
  · exact h.2.trans (by norm_num [scale,Erdos708.Slim.S])
end
end Erdos708.ElementaryRamp
end
