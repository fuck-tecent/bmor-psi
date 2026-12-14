import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Restricted

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def phase (f g : Fn) (d : G) := B3.unitDual (extension f d * extension g d)
def alignment (f g : Fn) : Amplitude := fun d q => phase f g (q*d)
lemma phase_le (f g : Fn) (d : G) : ‖phase f g d‖ ≤ 1 := B3.unitDual_le _
lemma align_bound (f g : Fn) : PhaseBound (alignment f g) :=
  fun _ _ => phase_le f g _

lemma phase_one (f g : Fn) : phase f g 1 = 1 := by
  simp [phase,extension,Zsqrtd.primeFactors,gPrimeFactors_one,B3.unitDual]

lemma unit_mul (x y : ℂ) : B3.unitDual (x*y) = B3.unitDual x * B3.unitDual y := by
  simp only [B3.unitDual,norm_mul,map_mul,Complex.ofReal_mul,div_mul_div_comm]

lemma phase_factor {r z : G} (hr : r ≠ 0) (hz : z ≠ 0) (hc : IsCoprime r z) (f g : Fn) :
    phase f g (r*z) * (extension f r * extension g r) =
      (rprod (ratio f g) r:ℂ) * phase f g z := by
  have h (w : Fn) : extension w (r*z) = extension w r * extension w z := by
    rw [extension,primeFactors_mul hr hz,prod_union ((disjoint_primeFactors hr hz).mpr hc)]
    rfl
  unfold phase
  rw [h,h,mul_mul_mul_comm (extension f r),unit_mul,← ext_ratio,
    mul_comm (B3.unitDual _ * _),← mul_assoc,B3.unitDual_mul]

def dilated (Y : ℝ) (f g : Fn) (r z k m β : G) :=
  (∑ v ∈ coset Y m (β*z), f (r*v) * g (r*(v+k*z))) / (Y:ℂ)

def launch (T : ℝ) (f g : Fn) (r z k m β : G) :=
  ∑ n ∈ disk T, if r ∣ n ∧ m ∣ n - β*(r*z) then f n * g (n + k*(r*z)) else 0

lemma after_scale {r m : G} (hr : r ≠ 0) (hc : IsCoprime r m) (T : ℝ)
    (z k β v : G) :
    r*v ∈ (disk T).filter (fun n => r ∣ n ∧ m ∣ n - β*(r*z)) ↔
      v ∈ coset (T/N r) m (β*z) := by
  rw [mem_filter,mem_disk,mem_coset,N_mul,le_div_iff₀' (N_pos hr),and_iff_right (dvd_mul_right r v)]
  rw [show r*v - β*(r*z) = r*(v-β*z) by ring]
  exact and_congr_right' ⟨hc.symm.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩

lemma launch_change {r m : G} (hr : r ≠ 0) (hc : IsCoprime r m) (T : ℝ)
    (f g : Fn) (z k β : G) :
    launch T f g r z k m β =
      ∑ v ∈ coset (T/N r) m (β*z), f (r*v) * g (r*(v+k*z)) := by
  rw [launch,← sum_filter]
  symm
  refine sum_bij (fun v _ => r*v) (fun v h => (after_scale hr hc T z k β v).mpr h)
    (fun _ _ _ _ he => mul_left_cancel₀ hr he) ?_ ?_
  · intro n hn
    obtain ⟨v,hv⟩ := (mem_filter.mp hn).2.1
    exact ⟨v,(after_scale hr hc T z k β v).mp (hv ▸ hn),hv.symm⟩
  · intro v _
    rw [show r*(v+k*z)=r*v+k*(r*z) by ring]

def charge (q d : G) := actualPaddingCoefficient q / (N q * N d)
lemma charge_nn (q d : G) : 0 ≤ charge q d :=
  div_nonneg (actualPaddingCoefficient_nonneg q) (mul_nonneg (N_nn _) (N_nn _))

def signed (I : ℕ) (q z : G) := (-1:ℝ)^I * actualPaddingCoefficient q / N z
def startTerm (I : ℕ) (T : ℝ) (f g : Fn) (r z q k m β : G) :=
  (signed I q z:ℂ) * phase f g (r*z) * launch T f g r z k m β / T
def rawTerm (I : ℕ) (Y : ℝ) (f g : Fn) (r z q k m β : G) :=
  ((-1:ℂ)^I * ↑(actualPaddingCoefficient q / (N r * N z))) *
    (phase f g (r*z) * dilated Y f g r z k m β)

lemma start_change {r m : G} (hr : r ≠ 0) (hc : IsCoprime r m)
    (I : ℕ) (T : ℝ) (f g : Fn) (z q k β : G) :
    startTerm I T f g r z q k m β =
      rawTerm I (T/N r) f g r z q k m β := by
  rw [startTerm,rawTerm,launch_change hr hc,dilated,signed]
  push_cast
  have h0 := Complex.ofReal_ne_zero.mpr (N_pos hr).ne'
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

namespace Columns
variable {L : ℝ} (c : Columns L)

lemma combine {I : c.Choices} {d : c.Label} {q : G} (hq : q ∈ c.Q) (n : G) :
    q*c.rest I d ∣ n ↔ q ∣ n ∧ c.rest I d ∣ n :=
  ⟨fun h => ⟨(dvd_mul_right q _).trans h, (dvd_mul_left _ q).trans h⟩,
    fun h => (c.portion_pad Iᶜ d hq).mul_dvd h.1 h.2⟩

lemma link (I : c.Choices) (d : c.Label) (q : G) :
    q*c.rest I d*c.portion I d = q*c.tuple d := by rw [mul_assoc,c.portions]

lemma masked_expand (k m β : G) (f g : Fn) (d : c.Label) {q : G} (hq : q ∈ c.Q) (n : G) :
    masked k m β (alignment f g) f g (c.tuple d) q n =
    ∑ I : c.Choices,
      (signed I.card q (c.portion I d) : ℂ) *
        phase f g (q*c.rest I d*c.portion I d) *
          (if q*c.rest I d ∣ n ∧ m ∣ n - β*(q*c.rest I d*c.portion I d)
            then f n * g (n + k*(q*c.rest I d*c.portion I d)) else 0) := by
  simp only [masked,summand,alignment,c.link,c.combine hq,← mul_assoc β q,← mul_assoc k q]
  by_cases hm : m ∣ n - β*q*c.tuple d
  · by_cases hn : q ∣ n
    · simp only [hm,hn,ite_true,true_and,and_true,c.tuple_center,mul_sum,Complex.ofReal_sum,
        sum_mul]
      apply sum_congr rfl
      intro I _
      split_ifs <;> simp [signed] <;> ring
    simp [hn]
  simp [hm]

lemma basic_expand (k m β : G) (f g : Fn) (T : ℝ) (d : c.Label)
    {q : G} (hq : q ∈ c.Q) :
    basic k m β (alignment f g) f g T (c.tuple d) q =
      ∑ I : c.Choices, startTerm I.card T f g (q*c.rest I d) (c.portion I d) q k m β := by
  rw [basic]
  simp_rw [c.masked_expand k m β f g d hq]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro I _
  rw [startTerm,launch,mul_sum]

def rescale (T : ℝ) (r : G) := T / N r

def rawAt (X : ℝ) (f g : Fn) (k m β : G) (I : c.Choices) (j : ℤ) (d : c.Label) (q : G) :=
  rawTerm I.card (rescale (c.scale X j) (q*c.rest I d))
    f g (q*c.rest I d) (c.portion I d) q k m β

lemma scaled_expand (hc : c.Regular) (X : ℝ) (f g : Fn) (k m β : G) (hm : SmallShift L m)
    (j : ℤ) (d : c.Label) {q : G} (hq : q ∈ c.Q) :
    basic k m β (alignment f g) f g (c.scale X j) (c.tuple d) q =
      ∑ I : c.Choices, c.rawAt X f g k m β I j d q := by
  rw [c.basic_expand k m β f g _ d hq]
  apply sum_congr rfl
  intro I _
  have hr := c.merged I d hq
  exact start_change hr.ne_zero (c.avoid_prod hc hm hr (c.merged_sub I d hq)) _ _ _ _ _ _ _ _

lemma gather_sum {α : Type} [Fintype α] (F : α → ℤ → c.Label → G → ℂ) :
    c.gather (fun j d q => ∑ i, F i j d q) = ∑ i, c.gather (F i) := by
  unfold gather
  simp_rw [sum_gate]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i (d : c.Label) =>
    ∑ q ∈ c.Q, if c.binOf (c.tuple d) q = j then F i j d q else 0)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma expanded (hc : c.Regular) (X : ℝ) (f g : Fn) (k m β : G) (hm : SmallShift L m) :
    c.restricted k m β (alignment f g) X f g =
      ∑ I : c.Choices, c.gather (c.rawAt X f g k m β I) := by
  rw [restricted,← c.gather_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro q hq
  simp only [c.scaled_expand hc X f g k m β hm j d hq]
