import Conjectures.Goldbach.ZwsSharp.ResidueLimits
import Mathlib.Data.Nat.ModEq

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: ShiftInterval, CrossedModuli, UnitProgression. Grouped and scoped for this proof. -/
/- ShiftInterval.lean -/
section
noncomputable section
namespace SpectralChen.Matrix
open scoped Classical

def quotientInterval (N l : ℕ) := Finset.Ioc ((N-1)/(4*l)) (3*N/(4*l))

lemma count_Ioc {l u : ℕ} (h : l ≤ u) (q : ℕ) :
    count (Finset.Ioc l u) q = ((u/q : ℕ) : ℝ) - ((l/q : ℕ) : ℝ) := by
  have hs : Finset.Ioc l u = Finset.Ioc 0 u \ Finset.Ioc 0 l := by
    ext n
    simp only [Finset.mem_Ioc,Finset.mem_sdiff]
    omega
  have ht : (Finset.Ioc 0 l).filter (q ∣ ·) ⊆ (Finset.Ioc 0 u).filter (q ∣ ·) := by
    intro n hn
    simp only [Finset.mem_Ioc,Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1.1,hn.1.2.trans h⟩,hn.2⟩
  have hx : ((Finset.Ioc 0 u \ Finset.Ioc 0 l).filter (q ∣ ·)) =
      (Finset.Ioc 0 u).filter (q ∣ ·) \ (Finset.Ioc 0 l).filter (q ∣ ·) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  rw [count,hs,hx,Finset.card_sdiff_of_subset ht,Nat.cast_sub (Finset.card_le_card ht),
    Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]

theorem quotient_count (N l d : ℕ) :
    count (quotientInterval N l) d = count (interval N) (l*d) := by
  have h : (N-1)/(4*l) ≤ (3*N)/(4*l) := Nat.div_le_div_right (by omega)
  rw [quotientInterval,count_Ioc h,raw_count,Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul,mul_assoc]

lemma translate_count (N v k : ℕ) :
    (∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) =
      count (Finset.Ioc ((N-1)/4 + v) (3*N/4 + v)) k := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,count]
  congr 1
  refine Finset.card_bij' (fun m _ => m+v) (fun n _ => n-v) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, interval,Finset.mem_Ioc] at hm ⊢
    exact ⟨⟨by omega,by omega⟩,hm.2⟩
  · intro n hn
    simp only [Finset.mem_filter,interval,Finset.mem_Ioc] at hn ⊢
    rw [Nat.sub_add_cancel (by omega : v ≤ n)]
    exact ⟨⟨by omega,by omega⟩,hn.2⟩
  · exact fun m _ => Nat.add_sub_cancel _ _
  · intro n hn
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    omega

lemma translate_error {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (v : ℕ) :
    |(∑ m ∈ interval N, if k ∣ m+v then (1:ℝ) else 0) -
       (N:ℝ)/(2*k)| ≤ 4 := by
  rw [translate_count,count_Ioc (by omega)]
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  obtain ⟨hu,hu'⟩ := floor_bounds (3*N/4+v) hk
  obtain ⟨hl,hl'⟩ := floor_bounds ((N-1)/4+v) hk
  obtain ⟨hu₀,hu₁⟩ := floor_bounds (3*N) (by decide : 0 < 4)
  obtain ⟨hl₀,hl₁⟩ := floor_bounds (N-1) (by decide : 0 < 4)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hN,Nat.cast_one]
    at hu hu' hl hl' hu₀ hu₁ hl₀ hl₁
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem chinese_pair {N l q : ℕ} (hl : 0 < l) (hq : 0 < q) (hc : l.Coprime q) :
    ∃ v : ℕ, ∀ m ∈ interval N, (l ∣ m ∧ q ∣ N-m ↔ l*q ∣ m+v) := by
  let a := Nat.chineseRemainder hc 0 N
  have ha : (a:ℕ) < l*q := Nat.chineseRemainder_lt_mul hc 0 N hl.ne' hq.ne'
  let v := l*q-(a:ℕ)
  have hz : (a:ℕ)+v ≡ 0 [MOD l*q] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [show (a:ℕ)+v = l*q by unfold v; omega])
  refine ⟨v,fun m hm => ?_⟩
  have ht : m ≤ N := by
    have := (Finset.mem_Ioc.mp hm).2
    omega
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_iff_dvd' ht, ← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact ((Nat.chineseRemainder_modEq_unique hc h.1 h.2).add_right v).trans hz
  · intro h
    have hma : m ≡ (a:ℕ) [MOD l*q] := Nat.ModEq.add_right_cancel' v (h.trans hz.symm)
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hma
    exact ⟨h₁.trans a.prop.1,h₂.trans a.prop.2⟩

def rawPair (N l q : ℕ) : ℝ :=
  ∑ m ∈ interval N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0

theorem rawPair_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hc : l.Coprime q) : |rawPair N l q - (N:ℝ)/(2*(l*q:ℕ))| ≤ 4 := by
  obtain ⟨v,hv⟩ := chinese_pair (N := N) hl hq hc
  have he : rawPair N l q = ∑ m ∈ interval N, if l*q ∣ m+v then (1:ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [hv m hm]
  rw [he]
  exact translate_error hN (Nat.mul_pos hl hq) v

end SpectralChen.Matrix
end
end


/- CrossedModuli.lean -/
section
noncomputable section
namespace SpectralChen.Matrix
open Wave Filter
open scoped Topology

def expected (N l q : ℕ) : ℝ :=
  if l.Coprime q then (N.totient : ℝ) / (2 * l * q) else 0

theorem both_zero {N l q : ℕ} (h : ¬l.Coprime q) :
    intersections N l q = 0 ∧ expected N l q = 0 :=
  ⟨Nat.eq_zero_of_not_pos fun hp => h (inter_coprime hp), by simp [expected,h]⟩

def longDiscrepancy (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * ((intersections N l q : ℝ) - expected N l q)

def longPrincipal (a : Band) (N q : ℕ) : ℝ :=
  ∑ l ∈ a.mods N, a.cf N l * expected N l q

def doubleKernel (a b : Band) (N : ℕ) := response b (longPrincipal a) N

theorem two_split (a b : Band) (N : ℕ) :
    bracket a.weight b.weight N =
      doubleKernel a b N + response b (longDiscrepancy a) N := by
  rw [by_pair,doubleKernel,response,response,← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_add,longPrincipal,longDiscrepancy,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem double_kernel_eq (a b : Band) (N : ℕ) :
    doubleKernel a b N =
      ((N.totient : ℝ)/2 *
        ∑ q ∈ b.mods N, ∑ l ∈ a.mods N,
          if l.Coprime q then a.cf N l * b.cf N q / (l * (q:ℝ)) else 0) / H N := by
  rw [doubleKernel,response,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [longPrincipal, Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold expected
  split <;> ring

def Dispersion (a : Band) :=
  Tendsto (normError (longDiscrepancy a)) evenInfinity (𝓝 0)

theorem Dispersion.pair {a b : Band} {z : ℝ} (he : Dispersion a)
    (hb : b.size ≤ 1/2 - gap) (hk : Tendsto (doubleKernel a b) evenInfinity (𝓝 z)) :
    Tendsto (bracket a.weight b.weight) evenInfinity (𝓝 z) := by
  have h := hk.add (response_zero hb he)
  rw [add_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun N => (two_split a b N).symm

end SpectralChen.Matrix
end
end


/- UnitProgression.lean -/
section
noncomputable section
namespace SpectralChen.Matrix
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma unit_weight {N : ℕ} (hN : 0 < N) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ s.filter (fun x => x.Coprime N), f m) =
      ∑ d ∈ N.divisors, (μ d : ℝ) * ∑ m ∈ s, if d ∣ m then f m else 0 := by
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro m _
  trans (∑ d ∈ N.divisors, if d ∣ m then (μ d : ℝ) else 0) * f m
  · rw [moebius_coprime hN.ne', ite_mul, one_mul, zero_mul]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro d _
    split <;> simp

lemma weighted_error {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (k : ℝ)
    (h : ∀ d ∈ N.divisors, |f d - ((N:ℝ)/d)*k| ≤ 4) :
    |(∑ d ∈ N.divisors, (μ d:ℝ)*f d) - (N.totient:ℝ)*k| ≤
      4 * (N.divisors.card:ℝ) := by
  rw [← totient_sum hN,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _d ∈ N.divisors, (4:ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [mul_assoc,← mul_sub,abs_mul]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h d hd)
    _ = _ := by simp [mul_comm]

lemma inter_expand {N l : ℕ} (q : ℕ) (hN : 0 < N) (hlN : l.Coprime N) :
    (intersections N l q : ℝ) = ∑ d ∈ N.divisors, (μ d:ℝ) * rawPair N (d*l) q := by
  have he : (intersections N l q : ℝ) =
      ∑ m ∈ center N, if l ∣ m ∧ q ∣ N-m then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]
    rfl
  rw [he,interval_center hN,unit_weight hN]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdl := hlN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  have hi : d*l ∣ m ↔ d ∣ m ∧ l ∣ m :=
    ⟨fun h => ⟨(dvd_mul_right d l).trans h,(dvd_mul_left l d).trans h⟩,
       fun h => hdl.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hi, and_assoc]
  split_ifs <;> tauto

theorem inter_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hlN : l.Coprime N) (hqN : q.Coprime N) :
    |(intersections N l q : ℝ) - expected N l q| ≤ 4 * (N.divisors.card : ℝ) := by
  by_cases hc : l.Coprime q
  · rw [inter_expand q hN hlN,expected,ite_eq_left hc,div_eq_mul_one_div]
    apply weighted_error hN
    intro d hd
    have hdq := hqN.symm.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hdlq := Nat.coprime_mul_iff_left.mpr ⟨hdq,hc⟩
    have h := rawPair_error hN (Nat.mul_pos (Nat.pos_of_mem_divisors hd) hl) hq hdlq
    have he : (N:ℝ)/d * (1/(2*l*q)) = N/(2*(d*l*q:ℕ):ℝ) := by
      push_cast
      ring
    rw [he]
    exact h
  · rw [(both_zero (N := N) hc).1,(both_zero (N := N) hc).2]
    simp only [Nat.cast_zero,sub_zero,abs_zero]
    positivity

lemma quotient_units {N l M : ℕ} (hM : 0 < M) :
    (((quotientInterval N l).filter (fun u => u.Coprime M)).card : ℝ) =
      ∑ d ∈ M.divisors, (μ d:ℝ) * count (interval N) (l*d) := by
  have h := unit_weight hM (quotientInterval N l) (fun _ => (1:ℝ))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h
  rw [h]
  simp_rw [← quotient_count, count_sum]

theorem principal_error {N l q : ℕ} (hN : 0 < N) (hl : 0 < l) (hq : 0 < q)
    (hqN : q.Coprime N) (hlq : l.Coprime q) :
    |(((quotientInterval N l).filter (fun u => u.Coprime (N*q))).card : ℝ) /
        (q.totient:ℝ) - expected N l q| ≤
      4 * ((N*q).divisors.card : ℝ) / (q.totient:ℝ) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hM := Nat.mul_pos hN hq
  have hm : expected N l q = ((N*q).totient:ℝ) * (1/(2*l*q)) / q.totient := by
    rw [expected,ite_eq_left hlq,Nat.totient_mul hqN.symm,Nat.cast_mul]
    field_simp
  rw [quotient_units hM,hm,← sub_div,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply weighted_error hM
  intro d hd
  have he : ((N*q:ℕ):ℝ)/d * (1/(2*l*q)) = N/(2*(l*d:ℕ):ℝ) := by
    push_cast
    field_simp
  rw [he]
  exact (interval_error hN (Nat.mul_pos hl (Nat.pos_of_mem_divisors hd))).trans (by norm_num)

end SpectralChen.Matrix
end
end
