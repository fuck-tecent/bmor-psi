import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Distribution
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieve

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit
open scoped Classical

def usable (q m : ℕ) := (range m).filter (fun a => a.Coprime q)
def localFactor (q m : ℕ) : ℝ :=
  ((usable q m).card:ℝ) * q / ((m:ℝ) * q.totient)

def density (q m k : ℕ) : ℝ := localFactor q m * ((m:ℝ)/q)^k

def discrepancy (q m k n : ℕ) : ℝ :=
  indSet (digits q m k) n - density q m k * oneWeight n

lemma localFactor_pos {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) : 0 < localFactor q m := by
  have hcnt : 0 < (usable q m).card := card_pos.mpr
    ⟨1,mem_filter.mpr ⟨mem_range.mpr hm,Nat.coprime_one_left _⟩⟩
  have hp := Nat.totient_pos.mpr (by omega : 0 < q)
  unfold localFactor
  positivity

lemma coprime_digits {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q) (k : ℕ) :
    ((digits q m (k+1)).filter (fun a => a.Coprime q)).card =
      (usable q m).card * m^k := by
  have hq0 : 0 < q := by omega
  have hm0 : 0 < m := by omega
  have he : ∀ S : Finset ℕ, S.card = ∑ _a ∈ S, (1:ℕ) := fun S => by simp
  rw [he, digits, filter_filter, sum_filter,pow_succ',block_sum _ hq0]
  rw [← digit_count hq0 hm0 hmq k,he (usable q m), sum_mul, usable,
    show range m = (range q).filter (fun j => j < m) by
      ext j; simp only [mem_range, mem_filter]; omega,
    filter_filter,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hs := digit_step hq0 hm0 (mem_range.mp hj)
  rw [he (digits q m k),digits,sum_filter]
  simp only [hs,Nat.coprime_add_mul_left_left,one_mul]
  by_cases h1 : j < m
  · by_cases h2 : j.Coprime q
    · rw [ite_eq_left (And.intro h1 h2)]
      apply sum_congr rfl
      intro a _
      split <;> split <;> tauto
    · simp only [h2, and_false, ite_false, sum_const_zero]
  · simp only [h1, false_and, ite_false, sum_const_zero]

lemma density_identity {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q) (k : ℕ) :
    density q m (k+1) * (q : ℝ)^(k+1) * q.totient / q =
      (((digits q m (k+1)).filter (fun n => n.Coprime q)).card : ℝ) := by
  have ht := Nat.totient_pos.mpr (by omega : 0 < q)
  rw [coprime_digits hq hm hmq]
  unfold density localFactor
  push_cast
  rw [div_pow,pow_succ (m:ℝ)]
  field_simp

lemma main_scale {q m : ℕ} (hq : 1 < q) (k : ℕ) :
    density q m k * (↑(q^k:ℕ):ℝ) / Real.log (↑(q^k:ℕ):ℝ) =
      (localFactor q m / Real.log q) * (m:ℝ)^k / k := by
  have hx : (q:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_pow,Real.log_pow,density,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hx)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma scale_large {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) :
    Tendsto (fun k : ℕ =>
      density q m k * (↑(q^k:ℕ):ℝ) / Real.log (↑(q^k:ℕ):ℝ)) atTop atTop := by
  have hmp : (1:ℝ) < m := by exact_mod_cast hm
  have hl := Real.log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  have hp := div_pos (localFactor_pos hq hm) hl
  have hlim : Tendsto (fun k : ℕ => (m:ℝ)^k/k) atTop atTop := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 2 hmp
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [h1.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop (1:ℕ),
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop b)] with k hh hk hbk
    have he := (div_lt_one (by positivity : 0 < (m:ℝ)^k)).mp hh
    exact hbk.trans ((le_div_iff₀ (by positivity)).mpr (by rw [← sq]; exact he.le))
  simp_rw [main_scale hq, mul_div_assoc]
  exact hlim.const_mul_atTop hp

def targetScale (q m k : ℕ) :=
  density q m k * (↑(q^k:ℕ):ℝ) / Real.log (↑(q^k:ℕ):ℝ)

structure SieveData (q : ℕ) (C : ℕ → HarmanCutoffs) : Prop where
  size : ∀ᶠ k in atTop, (C k).X = q^k
  cut2 : ∀ᶠ k in atTop, (C k).z₂^5 ≤ (C k).X^2
  cut6 : ∀ᶠ k in atTop, ((C k).z₆:ℝ) ≤ ((C k).X:ℝ)^((2:ℝ)/3)
  drop : ∀ᶠ k in atTop, harmanDroppedModelSum (C k) ≤
    (999/1000:ℝ)*(↑(q^k:ℕ):ℝ)/Real.log (↑(q^k:ℕ):ℝ)

def residual (q m : ℕ) (C : ℕ → HarmanCutoffs)
    (T : HarmanCutoffs → (ℕ → ℝ) → ℝ) : Prop :=
  ∀ᶠ k in atTop, |T (C k) (discrepancy q m k)| ≤ (1/4000:ℝ)*targetScale q m k

theorem lower_transfer {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) {C : ℕ → HarmanCutoffs}
    (hs : SieveData q C) (hi : residual q m C harmanTypeISum)
    (hii : residual q m C harmanTypeIISum) :
    GridLower q m := by
  have hpos := localFactor_pos hq hm
  have hl := Real.log_pos (by exact_mod_cast hq : (1:ℝ) < q)
  have H (T : HarmanCutoffs → (ℕ → ℝ) → ℝ) (h : residual q m C T) :
      ∀ᶠ k in atTop, |T (C k) (fun n => indSet (digits q m k) n - density q m k * oneWeight n)| ≤
        (1/4000:ℝ)*density q m k * (↑(q^k:ℕ):ℝ) / Real.log (↑(q^k:ℕ):ℝ) := by
    filter_upwards [h] with k hk
    unfold targetScale at hk
    rw [mul_assoc (1/4000:ℝ), mul_div_assoc (1/4000:ℝ)]
    exact hk
  have hd : ∀ᶠ k in atTop, 0 < density q m k :=
    Eventually.of_forall fun k => by unfold density; positivity
  have h := harman_sieve_lower_bound_no_bdry (A:=digits q m)
    (tendsto_pow_atTop_atTop_of_one_lt hq) hs.size hs.cut2 hs.cut6 hd (scale_large hq hm) hs.drop
    (H _ hi) (H _ hii) (by norm_num)
  refine ⟨(1/8000:ℝ)*(localFactor q m/Real.log q), by positivity, ?_⟩
  filter_upwards [h] with k hk
  apply le_trans _ (hk.trans (Nat.cast_le.mpr (card_le_card (show
    (digits q m k).filter (fun p => p.Prime ∧ p < q^k) ⊆ (digits q m k).filter Nat.Prime from
      fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩))))
  have hc : (1 - ((999:ℝ)/1000+1/4000+1/4000))/4 = 1/8000 := by norm_num
  rw [hc,mul_assoc (1/8000:ℝ) (density q m k),mul_div_assoc (1/8000:ℝ) (density q m k * _),main_scale hq]
  exact le_of_eq (by ring)

theorem from_residuals {q₀ : ℕ} (h16 : 16 ≤ q₀)
    (h : ∀ q m : ℕ, q₀ ≤ q →
      ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
      ∃ C : ℕ → HarmanCutoffs,
        SieveData q C ∧ residual q m C harmanTypeISum ∧ residual q m C harmanTypeIISum) :
    PrimeStatement := by
  refine grid_iff.mpr ⟨q₀,h16,?_⟩
  intro q m hq hm hmq
  obtain ⟨C,hC,h1,h2⟩ := h q m hq hm hmq
  have hq1 : 1 < q := by omega
  exact lower_transfer hq1 (lower_cutoff hq1 hm) hC h1 h2

end
end LargeBaseDigits
