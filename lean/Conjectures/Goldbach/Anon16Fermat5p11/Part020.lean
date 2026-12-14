import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

section
namespace F511LocalVal
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

theorem approx_quadratic (e : K) (he : v e < 1) (n : ℕ) :
    ∃ t : K, v t = 1 ∧ v (e + t + t^2) ≤ (v e)^(n+1) := by
  induction n with
  | zero => exact ⟨-1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, hi⟩ := ih
    have htt : t ≠ 0 := by
      intro hz
      simp [hz] at ht
    let a : K := -1 - e/t
    have had : v (e/t) < 1 := by simpa [map_div₀, ht] using he
    have ha : v a = 1 := by
      rw [show a = -1 - e/t by rfl, v.map_sub_eq_of_lt_left]
      · simp
      · simpa using had
    have eq : e + a+a^2 = e*(e+t+t^2)/t^2 := by
      dsimp [a]
      field_simp
      ring
    refine ⟨a, ha, ?_⟩
    rw [eq, map_div₀, map_mul, map_pow, ht, one_pow, div_one]
    calc
      _ ≤ v e * v e ^ (n + 1) := by gcongr
      _ = _ := (pow_succ' (v e) (n+1)).symm
end F511LocalVal

namespace F511LocalVal
open WithZero Polynomial
abbrev Value := WithZero (Multiplicative ℤ)
variable {K : Type*} [Field K] (v : Valuation K Value)

theorem small_pow {p M : Value} (hp : p < 1) (hM : 0 < M) :
    ∃ n : ℕ, p^(n+1) < M := by
  by_cases hz : p = 0
  · exact ⟨0, by simpa [hz]⟩
  have hj : p.log < (0 : ℤ) := by
    apply WithZero.exp_lt_exp.mp
    simpa [WithZero.exp_log hz] using hp
  let n := (1-M.log).toNat
  refine ⟨n, ?_⟩
  rw [← WithZero.exp_log hz, ← WithZero.exp_nsmul, ← WithZero.exp_log hM.ne']
  apply WithZero.exp_lt_exp.mpr
  change ((n:ℤ)+1)*p.log < M.log
  have h₁ : (n : ℤ) + 1 > - M.log := by
    dsimp [n]
    omega
  have h₂ : ((n:ℤ)+1)*p.log ≤ -((n:ℤ)+1) := by
    have hneg : p.log ≤ -1 := by omega
    nlinarith only [mul_le_mul_of_nonneg_left hneg (show 0 ≤ (n:ℤ)+1 by positivity)]
  omega

theorem bound_eval (C : K[X]) (a : K) :
    ∃ M : Value, 0 < M ∧ ∀ x : K, v x = v a → v (C.eval x) ≤ M := by
  let s := Finset.range (C.natDegree+1)
  let f := fun i : ℕ => v (C.coeff i) * v a ^ i
  let M := max 1 (s.sup f)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  rw [Polynomial.eval_eq_sum_range]
  apply v.map_sum_le
  intro i hi
  rw [map_mul, map_pow, hx]
  exact le_trans (Finset.le_sup (f := f) hi) (le_max_right _ _)

theorem dominant_linear_even {a b : K} (ha : 1 < v a) (hb : v b ≤ v a)
    (F B C : K[X])
    (hId : ∀ x, F.eval x = (B.eval x)^2 + (x^2 + a*x + b)*C.eval x)
    (hF : ∀ x, v x = v a → v (F.eval x) = (v a)^5) :
    Even (v a).log := by
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact (not_lt_of_ge zero_le_one) ha
  have hva : 0 < v a := zero_lt_one.trans ha
  have hea : v (b/a^2) < 1 := by
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos hva _)]
    exact hb.trans_lt (by
      rw [pow_two]
      have hh := mul_lt_mul_of_pos_left ha hva
      simpa using hh)
  obtain ⟨M,hM,hbound⟩ := bound_eval v C a
  let D := (v a)^2*M
  have hD : 0 < D := mul_pos (pow_pos hva _) hM
  obtain ⟨n,hn⟩ := small_pow (p := v (b/a^2)) (M := (v a)^5/D) hea (div_pos (pow_pos hva _) hD)
  obtain ⟨t,ht,hh⟩ := approx_quadratic v (b/a^2) hea n
  let x := a*t
  have hx : v x = v a := by simp [x,ht]
  have hX : x^2+a*x+b = a^2*(b/a^2+t+t^2) := by
    dsimp [x]
    field_simp
    ring
  have hless : v ((x^2+a*x+b)*C.eval x) < (v a)^5 := by
    rw [hX, map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (show _ ≤ (v (b/a^2))^(n+1)*D from ?_) ((lt_div_iff₀ hD).mp hn)
    dsimp [D]
    calc
      _ ≤ ((v a)^2*(v (b/a^2))^(n+1))*M := by gcongr; exact hbound x hx
      _ = _ := by ac_rfl
  have hhV : v (B.eval x)^2 = (v a)^5 := by
    rw [← map_pow]
    calc
      _ = v (F.eval x - (x^2+a*x+b)*C.eval x) := by
        rw [hId]
        ring_nf
      _ = v (F.eval x) := v.map_sub_eq_of_lt_left (by rwa [hF x hx])
      _ = _ := hF x hx
  have hbb : v (B.eval x) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hhV
    exact (pow_ne_zero _ hva.ne') hhV.symm
  have hlog : 2*(v (B.eval x)).log = 5*(v a).log := by
    rw [← exp_log hbb, ← exp_log hva.ne', ← exp_nsmul, ← exp_nsmul] at hhV
    exact exp_inj.mp hhV
  exact ⟨(v a).log / 2, by omega⟩

theorem monic_quintic_large (F : K[X]) (hF : F.Monic) (hD : F.natDegree = 5)
    (hI : ∀ i, i < 5 → v (F.coeff i) ≤ 1) {x : K} (hx : 1 < v x) :
    v (F.eval x) = v x ^ 5 := by
  rw [Polynomial.eval_eq_sum_range, hD, Finset.sum_range_succ,
    ← hD, Polynomial.coeff_natDegree, hF.leadingCoeff, hD, one_mul]
  have hlow : v (∑ i ∈ Finset.range 5, F.coeff i * x^i) ≤ (v x)^4 := by
    apply v.map_sum_le
    intro i hi
    have hi5 := Finset.mem_range.mp hi
    rw [map_mul, map_pow]
    calc
      _ ≤ 1 * v x ^ i := by gcongr; exact hI i hi5
      _ ≤ _ := by simpa using pow_le_pow_right₀ hx.le (show i ≤ 4 by omega)
  exact (v.map_add_eq_of_lt_right (hlow.trans_lt (by
    calc
      _ = (v x)^4 * 1 := by simp
      _ < (v x)^4 * v x := mul_lt_mul_of_pos_left hx (pow_pos (zero_lt_one.trans hx) _)
      _ = v (x^5) := by rw [map_pow]; exact (pow_succ (v x) 4).symm))).trans (map_pow v x 5)


end F511LocalVal

end

section
namespace F511LocalVal
open WithZero
variable {K : Type*} [Field K] (v : Valuation K Value)

theorem prod_lt_one {u w : Value} (hu : u < 1) (hw : w ≤ 1) : u*w < 1 := by
  exact lt_of_le_of_lt (show u*w ≤ u*1 by gcongr) (by simpa using hu)

theorem log_even_of_square_value {a b : K} (ha : a ≠ 0)
    (h : v a = (v b)^2) : Even (v a).log := by
  have hva : v a ≠ 0 := (v.ne_zero_iff).2 ha
  have hvb : v b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at h
    exact hva h
  rw [← exp_log hva, ← exp_log hvb, ← exp_nsmul] at h
  have hlog := exp_inj.mp h
  change (v a).log = 2 * (v b).log at hlog
  exact ⟨(v b).log, by omega⟩

/-- At a good prime the derivative of the quintic forbids simultaneous positive
valuations of its two factors modulo a square. -/
theorem eval_even_good {a b c da db dc df : K}
    (ha : a ≠ 0) (hav : v a ≤ 1) (hcv : v c ≤ 1)
    (hda : v da ≤ 1) (hdb : v db ≤ 1) (hdc : v dc ≤ 1)
    (hf : b^2 + a*c = 0) (hf' : df = 2*b*db + da*c + a*dc)
    (hd : v df = 1) : Even (v a).log := by
  rcases hav.lt_or_eq with hs | hs
  · have hb2 : v b ^ 2 = v a * v c := by
      rw [← map_pow, ← map_mul, show b^2 = -(a*c) by linear_combination hf, v.map_neg]
    have hbs : v b < 1 := by
      have hp := prod_lt_one hs hcv
      rw [← hb2] at hp
      by_contra! hh
      exact (not_le_of_gt hp) (by simpa using pow_le_pow_left₀ zero_le_one hh 2)
    have heq : v c = 1 := by
      by_contra hneq
      have hc : v c < 1 := lt_of_le_of_ne hcv hneq
      have ht : v (2:K) ≤ 1 := by
        rw [show (2:K) = 1+1 by ring]
        exact v.map_add_le (by simp : v (1:K) ≤ 1) (by simp : v (1:K) ≤ 1)
      have hp : v (2*b*db) < 1 := by
        rw [map_mul, map_mul, mul_comm (v (2:K)) (v b)]
        exact prod_lt_one (prod_lt_one hbs ht) hdb
      have hq : v (da*c) < 1 := by
        rw [map_mul, mul_comm]
        exact prod_lt_one hc hda
      have hr : v (a*dc) < 1 := by
        rw [map_mul]
        exact prod_lt_one hs hdc
      have h := v.map_add_lt (v.map_add_lt hp hq) hr
      rw [← hf', hd] at h
      exact (lt_irrefl _) h
    apply log_even_of_square_value v ha
    simpa [heq] using hb2.symm
  · rw [hs, ← exp_zero (M := ℤ), log_exp]
    exact ⟨0, by simp⟩

theorem all_even_of_one_exception {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (i : ι) (h : ∀ j, j ≠ i → Even (f j)) (hf : Even (∑ j, f j)) :
    ∀ j, Even (f j) := by
  classical
  intro j
  by_cases hj : j = i
  · subst j
    have he : ∀ s : Finset ι, (∀ j ∈ s, j ≠ i) → Even (∑ j ∈ s, f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        intro hmem
        rw [Finset.sum_insert hk]
        exact (h k (hmem k (by simp))).add (ih fun j hj => hmem j (by simp [hj]))
    have hs := he (Finset.univ.erase i) (fun j hj => (Finset.mem_erase.mp hj).1)
    have hsum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
    rw [← hsum] at hf
    simpa using hf.sub hs
  · exact h _ hj

end F511LocalVal

end
