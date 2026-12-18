import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-
An elementary Riesz mean argument for the divisor function.

For a logarithmic tent w, use discrete summation by parts twice on
w(n)/sqrt(n). We bound the variation of its first differences by
decomposing it into three shifted positive parts. Beyond each threshold
the derivative of the corresponding smooth function is nonnegative and
decreasing throughout the range of summation.

For the required first Riesz estimate, split the hyperbola at the integer
square root. The oscillatory term is a weighted second Bernoulli
polynomial. Expand it by the cosine series and use the estimate
  |sum_{1 <= d <= m} d exp(2 pi i A/d)| <= 400 sqrt(A) sqrt(m),  A >= m^2.
This estimate follows by dyadic induction. On each block split the
successive phase increments into unit bands. Near integral increments
count terms using their separation; between them use a telescoping
cotangent estimate. The frequency majorant is a convergent p-series
of exponent 3/2. A short logarithmic expansion and a telescoping
estimate for the harmonic numbers give the main term and its error.
-/

noncomputable section
namespace DivTent
open Real Finset
open scoped ComplexConjugate

def wave (t : ℝ) := Complex.exp (↑(2*π*t) * Complex.I)
lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (a b : ℝ) : wave (a-b) = wave a * conj (wave b) := by
  unfold wave
  rw [mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,Complex.exp_add]
  simp [← Complex.exp_conj,map_ofNat]

lemma wave_nat (n : ℕ) : wave n = 1 := by
  unfold wave
  rw [show ↑(2*π*(n:ℝ)) * Complex.I = (n:ℂ) * (2*π*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

lemma wave_zero : wave 0 = 1 := by simpa using wave_nat 0

lemma wave_norm (a : ℝ) : ‖wave a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_cts : Continuous wave := by unfold wave; fun_prop

def cotan (x : ℝ) := cos (π*x) / sin (π*x)
def scale (x : ℝ) : ℂ := 1/2 + (cotan x:ℂ) * Complex.I / 2

lemma sin_low {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    2/R ≤ sin (π*x) := by
  have aux (z : ℝ) (hz : 1/R ≤ z) (hl : z ≤ 1/2) : 2/R ≤ sin (π*z) := by
    have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
    have ht := Real.mul_le_sin (show 0 ≤ π*z by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_left hl pi_pos.le])
    rw [show (2:ℝ) / π * (π*z) = 2*z by field_simp] at ht
    rw [show (2:ℝ)/R = 2*(1/R) by ring]
    linarith
  rcases le_total x (1/2) with h|h
  · exact aux x hx h
  · have h' := aux (1-x) (by linarith) (by linarith)
    rwa [mul_sub,mul_one,Real.sin_pi_sub] at h'

lemma cotan_bound {R x : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    |cotan x| ≤ R := by
  have hs := sin_low hR hx hy
  have hp : 0 < sin (π*x) := lt_of_lt_of_le (by positivity) hs
  rw [cotan,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [div_le_iff₀ hR] at hs
  linarith [abs_cos_le_one (π*x)]

lemma cotan_down {R x y : ℝ} (hR : 0 < R) (hx : 1/R ≤ x) (h : x ≤ y) (hy : y ≤ 1-1/R) :
    cotan y ≤ cotan x := by
  have h0 : 0 < 2/R := by positivity
  rw [cotan,cotan,div_le_div_iff₀ (h0.trans_le (sin_low hR (hx.trans h) hy))
    (h0.trans_le (sin_low hR hx (h.trans hy)))]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hy1 : y ≤ 1 := by linarith [show 0 < 1/R by positivity]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ π*y-π*x from sub_nonneg.mpr (mul_le_mul_of_nonneg_left h pi_pos.le))
    (by nlinarith only [mul_le_mul_of_nonneg_left hy1 pi_pos.le,mul_nonneg pi_pos.le hx0.le])
  rw [Real.sin_sub] at hs
  linarith

lemma scale_id {x : ℝ} (hx : sin (π*x) ≠ 0) : scale x * (1-wave x) = 1 := by
  have hc : (sin (π*x) : ℂ)^2 + (cos (π*x) : ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*x)
  have hs : (sin (π*x) : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [scale,cotan,Complex.ofReal_div,wave,Complex.exp_mul_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,show 2*π*x = 2*(π*x) by ring,Real.sin_two_mul,Real.cos_two_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
  field_simp
  linear_combination (2*(cos (π*x):ℂ)*Complex.I) * (-hc) -
    2 * (cos (π*x):ℂ)^2 * (sin (π*x):ℂ) * Complex.I_sq

lemma scale_bound {R x : ℝ} (hR : 1 ≤ R) (hx : 1/R ≤ x) (hy : x ≤ 1-1/R) :
    ‖scale x‖ ≤ R := by
  have hb := cotan_bound (by linarith : 0 < R) hx hy
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_one,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  linarith

lemma scale_change {x y : ℝ} (h : cotan y ≤ cotan x) :
    ‖scale y - scale x‖ = (cotan x - cotan y)/2 := by
  rw [show scale y - scale x = -((↑(cotan x - cotan y):ℂ)*Complex.I/2) by
    unfold scale; push_cast; ring, norm_neg,norm_div,norm_mul,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  norm_num

lemma step_sum (a b : ℕ) (h : a < b) (u v : ℕ → ℂ) :
    ∑ i ∈ Ico a b, u i * (v i - v (i+1)) =
      u a*v a - u (b-1)*v b + ∑ i ∈ Ico a (b-1), (u (i+1)-u i)*v (i+1) := by
  have hab : a ≤ b-1 := by omega
  have hm := sum_Ico_sub (fun i => u i * v i) hab
  have he (i : ℕ) : u i * (v i - v (i+1)) =
      (u (i+1)-u i)*v (i+1) - (u (i+1)*v (i+1) - u i*v i) := by ring
  have hp := sum_Ico_succ_top hab (fun i => u i*(v i - v (i+1)))
  rw [show b-1+1=b by omega] at hp
  rw [hp,sum_congr rfl (fun i _ => he i),sum_sub_distrib,hm]
  ring

lemma arc_sum {a b : ℕ} (hab : a ≤ b) {R : ℝ} (hR : 1 ≤ R) (y : ℕ → ℂ) (v : ℕ → ℝ)
    (hn : ∀ d, ‖y d‖ = 1)
    (hv : ∀ i ∈ Ico a b, 1/R ≤ v i ∧ v i ≤ 1-1/R ∧ y (i+1) = y i * wave (v i))
    (hm : ∀ i ∈ Ico a (b-1), v i ≤ v (i+1)) : ‖∑ i ∈ Ico a b, y i‖ ≤ 3*R := by
  rcases hab.eq_or_lt with hab|hab
  · rw [hab,Ico_self,sum_empty,norm_zero]; linarith
  have ha := hv a (mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hb := hv (b-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hr : 0 < R := by linarith
  have he : (∑ i ∈ Ico a b, y i) =
      ∑ i ∈ Ico a b, scale (v i)*(y i - y (i+1)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hv i hi
    have hs := scale_id (x := v i) (ne_of_gt (lt_of_lt_of_le (by positivity) (sin_low hr h1 h2)))
    rw [h3,← mul_one_sub,mul_left_comm,hs,mul_one]
  rw [he,step_sum a b hab (fun i => scale (v i)) y]
  apply (norm_add_le _ _).trans
  have hA := scale_bound hR ha.1 ha.2.1
  have hB := scale_bound hR hb.1 hb.2.1
  have hE := norm_sub_le (scale (v a)*y a) (scale (v (b-1))*y b)
  rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one] at hE
  have hF : ‖∑ i ∈ Ico a (b-1), (scale (v (i+1))-scale (v i))*y (i+1)‖ ≤ R := by
    apply (norm_sum_le _ _).trans
    have hchange : ∀ i ∈ Ico a (b-1), ‖(scale (v (i+1))-scale (v i))*y (i+1)‖ =
        (cotan (v i) - cotan (v (i+1)))/2 := by
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [norm_mul, hn, mul_one, scale_change (cotan_down hr
        (hv i (mem_Ico.mpr ⟨hl,by omega⟩)).1 (hm i hi)
        (hv (i+1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2.1)]
    rw [sum_congr rfl hchange, ← sum_div,
      show (∑ i ∈ Ico a (b-1), (cotan (v i)-cotan (v (i+1)))) =
        cotan (v a)-cotan (v (b-1)) by
        have hh := sum_Ico_sub (fun i => cotan (v i)) (show a ≤ b-1 by omega)
        rw [sum_sub_distrib] at hh ⊢; linarith]
    linarith [(abs_le.mp (cotan_bound hr ha.1 ha.2.1)).2,
      (abs_le.mp (cotan_bound hr hb.1 hb.2.1)).1]
  linarith only [hE,hA,hB,hF]

end DivTent
end

noncomputable section
namespace DivTent
open Finset Real

lemma cut_at {a b : ℕ} (h : a ≤ b) (P : ℕ → Prop) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ (c < b → P c) ∧ ∀ i ∈ Ico a c, ¬ P i := by
  classical
  have hx : ∃ i, a ≤ i ∧ (b ≤ i ∨ P i) := ⟨b,h,Or.inl le_rfl⟩
  obtain ⟨hl,hu⟩ := Nat.find_spec hx
  refine ⟨Nat.find hx,hl,Nat.find_min' hx ⟨h,Or.inl le_rfl⟩,?_,?_⟩
  · exact fun hh => hu.resolve_left (not_le.mpr hh)
  · exact fun i hi hp => Nat.find_min hx (mem_Ico.mp hi).2 ⟨(mem_Ico.mp hi).1,Or.inr hp⟩

variable {a b c m : ℕ} {T : ℝ} {y : ℕ → ℂ} {v : ℕ → ℝ}

lemma count_short (hab : a ≤ b) (ht : 1 ≤ T) (hy : ∀ i, ‖y i‖ = 1)
    (hs : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j →
      (j:ℝ)-i ≤ 4*T^2*(v j-v i))
    (hv : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, v j-v i ≤ 1/T) :
    ‖∑ i ∈ Ico a b, y i‖ ≤ 5*T := by
  rcases hab.eq_or_lt with h|h
  · rw [h,Ico_self,sum_empty,norm_zero]; linarith
  have ha : a ∈ Ico a b := mem_Ico.mpr ⟨le_rfl,h⟩
  have hb : b-1 ∈ Ico a b := mem_Ico.mpr ⟨by omega,by omega⟩
  have hp := one_pos.trans_le ht
  have hh := (hs a ha (b-1) hb (by omega)).trans
    (mul_le_mul_of_nonneg_left (hv a ha (b-1) hb) (by positivity))
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,
    show 4*T^2*(1/T)=4*T by field_simp] at hh
  apply (norm_sum_le _ _).trans
  simp only [hy,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hab]
  linarith

lemma one_band (hab : a ≤ b) (ht : 1 ≤ T) (hy : ∀ i, ‖y i‖ = 1)
    (hs : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j →
      (j:ℝ)-i ≤ 4*T^2*(v j-v i))
    (hm : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j → v i ≤ v j)
    (hv : ∀ i ∈ Ico a b, 0 ≤ v i ∧ v i ≤ 1 ∧ y (i+1)=y i*wave (v i)) :
    ‖∑ i ∈ Ico a b, y i‖ ≤ 13*T := by
  obtain ⟨l,hal,hlb,hl,hl'⟩ := cut_at hab (fun i => 1/T ≤ v i)
  obtain ⟨r,hlr,hrb,hr,hr'⟩ := cut_at hlb (fun i => 1-1/T < v i)
  have hL : Ico a l ⊆ Ico a b := Ico_subset_Ico le_rfl hlb
  have hM : Ico l r ⊆ Ico a b := Ico_subset_Ico hal hrb
  have hR : Ico r b ⊆ Ico a b := Ico_subset_Ico (hal.trans hlr) le_rfl
  have h1 := count_short (v := v) hal ht hy
    (fun _ hi _ hj hij => hs _ (hL hi) _ (hL hj) hij)
    (fun i hi j hj => by linarith only [(hv i (hL hi)).1,hl' j hj])
  have h3 := count_short (v := v) hrb ht hy
    (fun _ hi _ hj hij => hs _ (hR hi) _ (hR hj) hij)
    (fun i hi j hj => by
      obtain ⟨hx,hy⟩ := mem_Ico.mp hi
      have hri := hm _ (mem_Ico.mpr ⟨hal.trans hlr,hx.trans_lt hy⟩) _ (hR hi) hx
      linarith only [hri,hr (hx.trans_lt hy),(hv j (hR hj)).2.1])
  have h2 : ‖∑ i ∈ Ico l r, y i‖ ≤ 3*T := by
    apply arc_sum hlr ht y v hy
    · intro i hi
      obtain ⟨hx,hy⟩ := mem_Ico.mp hi
      have hw := hx.trans_lt (hy.trans_le hrb)
      exact ⟨(hl hw).trans (hm _ (mem_Ico.mpr ⟨hal,hw⟩) i (hM hi) hx),
        le_of_not_gt (hr' i hi),(hv i (hM hi)).2.2⟩
    · intro i hi
      obtain ⟨hx,hy⟩ := mem_Ico.mp hi
      exact hm i (hM (mem_Ico.mpr ⟨hx,by omega⟩)) (i+1)
        (hM (mem_Ico.mpr ⟨by omega,by omega⟩)) (by omega)
  rw [← sum_Ico_consecutive y (hal.trans hlr) hrb,← sum_Ico_consecutive y hal hlr]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans (le_of_eq (by ring)))

lemma bands (hab : a ≤ b) (ht : 1 ≤ T) (hy : ∀ i, ‖y i‖ = 1)
    (hs : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j →
      (j:ℝ)-i ≤ 4*T^2*(v i-v j))
    (hm : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i ≤ j → v j ≤ v i)
    (hv : ∀ i ∈ Ico a b, 0 < v i ∧ v i ≤ m ∧ y (i+1)=y i*wave (-v i)) :
    ‖∑ i ∈ Ico a b, y i‖ ≤ m*(13*T) := by
  induction m generalizing a with
  | zero =>
    have he : a = b := by
      by_contra h
      obtain ⟨h1,h2,_⟩ := hv a (mem_Ico.mpr ⟨le_rfl,by omega⟩)
      simpa using h1.not_ge (by simpa using h2)
    simp [he]
  | succ m ih =>
    obtain ⟨c,hac,hcb,hc,hc'⟩ := cut_at hab (fun i => v i ≤ m)
    have h1 : Ico a c ⊆ Ico a b := Ico_subset_Ico le_rfl hcb
    have h2 : Ico c b ⊆ Ico a b := Ico_subset_Ico hac le_rfl
    have hu := ih hcb (fun _ hi _ hj => hs _ (h2 hi) _ (h2 hj))
      (fun _ hi _ hj => hm _ (h2 hi) _ (h2 hj))
      (fun i hi => by
        obtain ⟨hl,hr⟩ := mem_Ico.mp hi
        have hh := hl.trans_lt hr
        exact ⟨(hv _ (h2 hi)).1,(hm _ (mem_Ico.mpr ⟨hac,hh⟩) i (h2 hi) hl).trans
          (hc hh),(hv _ (h2 hi)).2.2⟩)
    have hl : ‖∑ i ∈ Ico a c, y i‖ ≤ 13*T := by
      apply one_band (v := fun i => ((m+1:ℕ):ℝ)-v i) hac ht hy
      · intro i hi j hj hij
        rw [sub_sub_sub_cancel_left]
        exact hs i (h1 hi) j (h1 hj) hij
      · intro i hi j hj hij
        exact sub_le_sub le_rfl (hm _ (h1 hi) _ (h1 hj) hij)
      · intro i hi
        obtain ⟨_,hii,he⟩ := hv i (h1 hi)
        refine ⟨sub_nonneg.mpr hii,?_,?_⟩
        · rw [Nat.cast_add,Nat.cast_one]
          linarith only [hc' i hi]
        · rw [sub_eq_add_neg,wave_add,wave_nat,one_mul,he]
    rw [← sum_Ico_consecutive y hac hcb,Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add hl hu).trans (le_of_eq (by ring)))

end DivTent
end

noncomputable section
namespace DivTent
open Finset Real

lemma delta_lower {n i j A : ℝ} (hn1 : 1 ≤ n) (ha : 0 < A)
    (hi : n ≤ 2*i) (hj : j ≤ n) (h : i ≤ j) :
    j-i ≤ 4*(n*√n/√A)^2*(A/(i*(i+1))-A/(j*(j+1))) := by
  have hi0 : 0 < i := by linarith
  have hj0 : 0 < j := by linarith
  have hn : 0 < n := by linarith
  rw [div_pow,mul_pow,sq_sqrt ha.le,sq_sqrt hn.le,
    show A/(i*(i+1))-A/(j*(j+1)) = A*(j-i)*(i+j+1)/(i*(i+1)*j*(j+1))
      by field_simp; ring]
  have hd : i*(i+1)*j*(j+1) ≤ 4*n^2*n*(i+j+1) := by
    calc
      _ ≤ n*(i+j+1)*n*(i+j+1) := by gcongr <;> linarith
      _ ≤ 4*n^2*n*(i+j+1) := by
        rw [show n*(i+j+1)*n*(i+j+1) = n^2*(i+j+1)*(i+j+1) by ring,
            show 4*n^2*n*(i+j+1) = n^2*(4*n)*(i+j+1) by ring]
        gcongr
        linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h)]

lemma block_sum {a n : ℕ} {A : ℝ} (hn : 0 < n) (ha : (n:ℝ)^2 ≤ A)
    (hl : n/2+1 ≤ a) (hu : a ≤ n+1) :
    ‖∑ i ∈ Ico a (n+1), wave (A/i)‖ ≤ 65*√A/√n := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have ha0 : 0 < A := lt_of_lt_of_le (by positivity) ha
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases ht : 1 ≤ (n:ℝ)*√n/√A
  · let v (i : ℕ) := A/((i:ℝ)*(i+1))
    have hp (i : ℕ) (hi : i ∈ Ico a (n+1)) :
        0 < (i:ℝ) ∧ (n:ℝ) ≤ 2*i ∧ (i:ℝ) ≤ n := by
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      exact_mod_cast (show 0 < i ∧ n ≤ 2*i ∧ i ≤ n by omega)
    have hs : ∀ i ∈ Ico a (n+1), ∀ j ∈ Ico a (n+1), i ≤ j →
        (j:ℝ)-i ≤ 4*((n:ℝ)*√n/√A)^2*(v i-v j) :=
      fun i hi j hj hij => delta_lower hn1 ha0 (hp i hi).2.1 (hp j hj).2.2
        (by exact_mod_cast hij)
    have hm : ∀ i ∈ Ico a (n+1), ∀ j ∈ Ico a (n+1), i ≤ j → v j ≤ v i := by
      intro i hi j hj hij
      have hi0 := (hp i hi).1
      dsimp [v]
      gcongr
    have hv : ∀ i ∈ Ico a (n+1), 0 < v i ∧ v i ≤ (⌈4*A/(n:ℝ)^2⌉₊:ℝ) ∧
        wave (A/↑(i+1:ℕ)) = wave (A/i) * wave (-v i) := by
      intro i hi
      obtain ⟨hi0,hi1,_⟩ := hp i hi
      dsimp [v]
      refine ⟨by positivity,le_trans ?_ (Nat.le_ceil _),?_⟩
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hh := pow_le_pow_left₀ hn0.le hi1 2
        nlinarith only [mul_le_mul_of_nonneg_left hh ha0.le,mul_pos ha0 hi0]
      · rw [← wave_add,Nat.cast_add,Nat.cast_one]
        congr 1
        field_simp
        ring
    refine (bands hu ht (fun i => wave_norm (A/i)) hs hm hv).trans ?_
    have hm' : (⌈4*A/(n:ℝ)^2⌉₊:ℝ) ≤ 5*A/(n:ℝ)^2 := by
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
      field_simp
      linarith
    apply (mul_le_mul_of_nonneg_right hm' (by positivity)).trans
    apply le_of_eq
    field_simp
    nlinarith only [congrArg (fun x : ℝ => 65*A*x) (sq_sqrt hn0.le),
      congrArg (fun x : ℝ => 65*(n:ℝ)*x) (sq_sqrt ha0.le)]
  · rw [not_le,div_lt_iff₀ (by positivity),one_mul] at ht
    apply (norm_sum_le _ _).trans
    simp only [wave_norm,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico]
    have hc : ((n+1-a:ℕ):ℝ) ≤ n := by exact_mod_cast (show n+1-a ≤ n by omega)
    apply hc.trans
    rw [le_div_iff₀ (by positivity)]
    linarith [sqrt_nonneg A]

lemma weight_identity {a n : ℕ} (y : ℕ → ℂ) :
    ∑ i ∈ Ico a (n+1), (i:ℂ)*y i =
      ∑ r ∈ range n, ∑ i ∈ Ico (max a (r+1)) (n+1), y i := by
  have h1 (r : ℕ) :
      Ico (max a (r+1)) (n+1) = (Ico a (n+1)).filter (fun i => r < i) := by
    ext i
    simp only [mem_Ico,mem_filter,max_le_iff]
    omega
  simp_rw [h1,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have h2 : (range n).filter (fun r => r < i) = range i := by
    obtain ⟨_,h⟩ := mem_Ico.mp hi
    ext r
    simp only [mem_range,mem_filter]
    omega
  rw [← sum_filter,h2,sum_const,card_range,nsmul_eq_mul]

lemma weighted_block {n : ℕ} {A : ℝ} (hn : 0 < n) (ha : (n:ℝ)^2 ≤ A) :
    ‖∑ i ∈ Ico (n/2+1) (n+1), (i:ℂ)*wave (A/i)‖ ≤ 65*√A*√n := by
  rw [weight_identity (fun i => wave (A/i))]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (65*√A/√n) ?_).trans ?_
  · intro r hr
    have := mem_range.mp hr
    exact block_sum hn ha (le_max_left _ _) (by omega)
  · rw [card_range,nsmul_eq_mul]
    have hn0 : 0 < (n:ℝ) := by positivity
    apply le_of_eq
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun x : ℝ => 65*√A*x) (sq_sqrt hn0.le)]

lemma reciprocal_sum (n : ℕ) {A : ℝ} (ha : (n:ℝ)^2 ≤ A) :
    ‖∑ i ∈ Ico 1 (n+1), (i:ℂ)*wave (A/i)‖ ≤ 400*√A*√n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with hz|hn
    · simp [hz]
    have hh : ((n/2:ℕ):ℝ)^2 ≤ A := le_trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.div_le_self n 2) 2) ha
    have hs : √((n/2:ℕ):ℝ) ≤ 3/4*√n := by
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,sq_sqrt (by positivity)]
      have hd : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [← sum_Ico_consecutive (fun i : ℕ => (i:ℂ)*wave (A/i))
      (by omega : 1 ≤ n/2+1) (by omega : n/2+1 ≤ n+1)]
    apply (norm_add_le _ _).trans
    refine (add_le_add (ih (n/2) (by omega) hh) (weighted_block hn ha)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ √A by positivity),
      mul_nonneg (sqrt_nonneg A) (sqrt_nonneg n)]

end DivTent
end

noncomputable section
namespace DivTent
open Finset Real

def B (x : ℝ) := Int.fract x ^ 2 - Int.fract x + 6⁻¹

def osc (N : ℕ) := ∑ d ∈ Ico 1 (N.sqrt+1), (d:ℝ)*B (N/d)

lemma B_fourier (x : ℝ) :
    HasSum (fun k : ℕ => 1/(k:ℝ)^2 * (wave (k*x)).re) (π^2*B x) := by
  have hf := hasSum_one_div_nat_pow_mul_cos (k:=1) (by decide)
    (show Int.fract x ∈ Set.Icc (0:ℝ) 1 from
      ⟨Int.fract_nonneg x,(Int.fract_lt_one x).le⟩)
  change HasSum (fun k : ℕ => 1/(k:ℝ)^2 * cos (2*π*k*Int.fract x))
    ((-1:ℝ)^2*(2*π)^2/2/↑(Nat.factorial 2)*bernoulliFun 2 (Int.fract x)) at hf
  rw [bernoulliFun_two,show Nat.factorial 2 = 2 by rfl,Nat.cast_ofNat,
    show (-1:ℝ)^2*(2*π)^2/2/2 = π^2 by ring] at hf
  apply hf.congr_fun
  intro k
  rw [wave,Complex.exp_ofReal_mul_I_re,
    show 2*π*(k*x) = 2*π*k*Int.fract x + ↑((k:ℤ)*⌊x⌋)*(2*π)
      by push_cast; rw [Int.fract]; ring,
    Real.cos_add_int_mul_two_pi]

lemma osc_fourier (N : ℕ) :
    HasSum (fun k : ℕ => 1/(k:ℝ)^2 *
      (∑ d ∈ Ico 1 (N.sqrt+1), (d:ℂ) * wave ((k:ℝ)*N/d)).re) (π^2 * osc N) := by
  rw [osc,mul_sum]
  have hf (d : ℕ) := ((B_fourier ((N:ℝ)/d)).mul_left (d:ℝ))
  have hg := hasSum_sum (s:=Ico 1 (N.sqrt+1))
    (f:= fun d k : ℕ => d*(1/(k:ℝ)^2 * (wave (k*((N:ℝ)/d))).re))
    (a:= fun d : ℕ => d*(π^2*B ((N:ℝ)/d))) (fun d _ => hf d)
  have hh (d : ℕ) : (d:ℝ)*(π^2*B ((N:ℝ)/d)) = π^2*(d*B ((N:ℝ)/d)) := by ring
  simp_rw [hh] at hg
  apply hg.congr_fun
  intro k
  rw [Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [show (k:ℝ)*N/d = k*((N:ℝ)/d) by ring,Complex.mul_re]
  simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  ring

def pTotal : ℝ := ∑' k : ℕ, 1 / (k:ℝ)^(3/2:ℝ)

lemma pTotal_nn : 0 ≤ pTotal := tsum_nonneg (fun _ => by positivity)

lemma B_estimate (N : ℕ) :
    |π^2 * osc N| ≤ pTotal * (400*√N*√N.sqrt) := by
  have hs : HasSum (fun k : ℕ => 1/(k:ℝ)^(3/2:ℝ)) pTotal :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).hasSum
  rw [← Real.norm_eq_abs]
  apply (osc_fourier N).norm_le_of_bounded (hs.mul_right _)
  intro k
  rcases k.eq_zero_or_pos with h|h
  · simp [h,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  have hk : 0 < (k:ℝ) := by positivity
  have hm : (N.sqrt:ℝ)^2 ≤ k*(N:ℝ) := by
    have h1 : (N.sqrt:ℝ)^2 ≤ N := by simpa only [sq] using
      (show (N.sqrt:ℝ)*N.sqrt ≤ N by exact_mod_cast Nat.sqrt_le N)
    exact h1.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast h))
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity),Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (reciprocal_sum _ hm)) (by positivity)).trans
  rw [Real.sqrt_mul hk.le,show (3/2:ℝ) = ↑(2:ℕ) - 1/2 by norm_num,
    Real.rpow_sub hk,Real.rpow_natCast,← Real.sqrt_eq_rpow]
  apply le_of_eq
  field_simp

def scaleN (x : ℝ) := √x*√(√x)

lemma scaleN_nn (x : ℝ) : 0 ≤ scaleN x := by unfold scaleN; positivity

lemma scaleN_mono : Monotone scaleN := by
  intro x y h
  unfold scaleN
  gcongr

lemma scaleN_eq {x : ℝ} (h : 0 < x) : scaleN x = x^(3/4:ℝ) := by
  rw [scaleN,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul h.le,
    ← Real.rpow_add h]
  norm_num

lemma osc_bound (N : ℕ) :
    |osc N| ≤ (pTotal*400/π^2)*scaleN N := by
  have hh := B_estimate N
  rw [abs_mul,abs_of_pos (sq_pos_of_pos pi_pos)] at hh
  have h1 : (N.sqrt:ℝ) ≤ √N := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    simpa only [sq] using (show (N.sqrt:ℝ)*N.sqrt ≤ N by exact_mod_cast Nat.sqrt_le N)
  have hp := pTotal_nn
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,scaleN]
  refine hh.trans ?_
  rw [show pTotal*400*(√N*√(√N)) = pTotal*(400*√N*√(√N)) by ring]
  gcongr

end DivTent
end

noncomputable section
namespace DivTent
open Finset Real

def R (n : ℕ) := Ico 1 (n+1)

lemma memR {n i : ℕ} : i ∈ R n ↔ 0 < i ∧ i ≤ n := by
  simp only [R,mem_Ico]
  omega

lemma Rcard (n : ℕ) : (R n).card = n := by simp [R]

lemma Rcut {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) :
    ∑ d ∈ R n, (if d ≤ m then f d else 0) = ∑ d ∈ R m, f d := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,memR]
  omega

lemma divisors_sum (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ R n, (i.divisors.card:ℝ)*f i =
      ∑ d ∈ R n, ∑ j ∈ R n, if d*j ≤ n then f (d*j) else 0 := by
  have ht (i : ℕ) : (i.divisors.card:ℝ)*f i = ∑ _d ∈ i.divisors, f i := by
    rw [sum_const,nsmul_eq_mul]
  simp_rw [ht,← sum_filter]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun p _ => ⟨p.1*p.2,p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,d⟩ h
    simp only [mem_sigma,memR,Nat.mem_divisors,mem_filter] at h ⊢
    obtain ⟨⟨hi,hin⟩,hd,_⟩ := h
    have hd0 := Nat.pos_of_dvd_of_pos hd hi
    have hej := Nat.mul_div_cancel' hd
    exact ⟨⟨hd0,(Nat.le_of_dvd hi hd).trans hin⟩,⟨Nat.div_pos (Nat.le_of_dvd hi hd) hd0,
      (Nat.div_le_self i d).trans hin⟩,hej.symm ▸ hin⟩
  · rintro ⟨d,j⟩ h
    simp only [mem_sigma,memR,Nat.mem_divisors,mem_filter] at h ⊢
    obtain ⟨⟨hd,_⟩,⟨hj,_⟩,h⟩ := h
    exact ⟨⟨by positivity,h⟩,dvd_mul_right _ _,by positivity⟩
  · rintro ⟨i,d⟩ h
    have hd := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    dsimp at hd ⊢
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨d,j⟩ h
    have hd := (memR.mp (mem_sigma.mp h).1).1
    dsimp at hd ⊢
    rw [Nat.mul_div_cancel_left _ hd]
  · rintro ⟨i,d⟩ h
    have hd := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    dsimp at hd ⊢
    rw [Nat.mul_div_cancel' hd]

lemma Rdiv (n d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ j ∈ R n, (if d*j ≤ n then f (d*j) else 0) =
      ∑ j ∈ R (n/d), f (d*j) := by
  simp_rw [Nat.mul_comm d,← Nat.le_div_iff_mul_le hd]
  exact Rcut (Nat.div_le_self n d) _

lemma hyperbola (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ R n, (i.divisors.card:ℝ)*f i =
      2*(∑ d ∈ R n.sqrt, ∑ j ∈ R (n/d), f (d*j)) -
      ∑ d ∈ R n.sqrt, ∑ j ∈ R n.sqrt, f (d*j) := by
  let g (d j : ℕ) := if d*j ≤ n then f (d*j) else 0
  let h (d j : ℕ) := if d ≤ n.sqrt then g d j else 0
  let q (d j : ℕ) := if d ≤ n.sqrt then (if j ≤ n.sqrt then f (d*j) else 0) else 0
  have hh (d j : ℕ) : g d j = h d j + h j d - q d j := by
    dsimp [h,g,q]
    rw [Nat.mul_comm j d]
    by_cases hd : d ≤ n.sqrt <;> by_cases hj : j ≤ n.sqrt
    · have h1 := (Nat.mul_le_mul hd hj).trans (Nat.sqrt_le n)
      simp [hd,hj,h1]
    · simp [hd,hj]
    · simp [hd,hj]
    · have h1 : n < d*j := (Nat.lt_succ_sqrt n).trans_le
        (Nat.mul_le_mul (by omega) (by omega))
      simp [hd,hj,h1.not_ge]
  have hs : ∑ d ∈ R n, ∑ j ∈ R n, h d j =
      ∑ d ∈ R n.sqrt, ∑ j ∈ R (n/d), f (d*j) := by
    simp only [h,sum_ite_irrel,sum_const_zero]
    rw [Rcut (Nat.sqrt_le_self n)]
    exact sum_congr rfl (fun d hd => Rdiv n d (memR.mp hd).1 f)
  have hq : ∑ d ∈ R n, ∑ j ∈ R n, q d j =
      ∑ d ∈ R n.sqrt, ∑ j ∈ R n.sqrt, f (d*j) := by
    simp only [q,sum_ite_irrel,sum_const_zero]
    rw [Rcut (Nat.sqrt_le_self n)]
    exact sum_congr rfl (fun _ _ => Rcut (Nat.sqrt_le_self n) _)
  rw [divisors_sum]
  change (∑ d ∈ R n, ∑ j ∈ R n, g d j) = _
  simp_rw [hh,sum_sub_distrib,sum_add_distrib]
  rw [hq,hs,sum_comm (f:=fun d j => h j d),hs,two_mul]

lemma Rsum (n : ℕ) : ∑ d ∈ R n, (d:ℝ) = n*((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [R,sum_Ico_succ_top (by omega)]
    rw [R] at ih
    rw [ih,Nat.cast_succ]
    ring

lemma Rinv (n : ℕ) : ∑ d ∈ R n, (d:ℝ)⁻¹ = harmonic n := by
  rw [R,sum_Ico_eq_sum_range,harmonic,Rat.cast_sum]
  simp [add_comm]

def A (n : ℕ) := ∑ i ∈ R n, (i.divisors.card:ℝ)*((n:ℝ)-i)

lemma progression (n d k : ℕ) :
    ∑ j ∈ R k, ((n:ℝ)-↑(d*j)) = k*(n:ℝ)-d*((k:ℝ)*(k+1)/2) := by
  simp only [Nat.cast_mul,sum_sub_distrib,sum_const,Rcard,nsmul_eq_mul,← mul_sum,Rsum]

lemma inner_eval (n d : ℕ) (hd : 0 < d) :
    2*∑ j ∈ R (n/d), ((n:ℝ)-↑(d*j)) =
    (n:ℝ)^2*(d:ℝ)⁻¹-n+d/6-d*B ((n:ℝ)/d) := by
  have h : ⌊(n:ℝ)/d⌋ = (↑(n/d:ℕ):ℤ) := by
    rw [← Int.natCast_floor_eq_floor (by positivity),Nat.floor_div_eq_div]
  rw [progression,B,Int.fract,h,Int.cast_natCast]
  have h1 : 0 < (d:ℝ) := by positivity
  field_simp
  ring

lemma evalA (n : ℕ) :
    A n + osc n = (n:ℝ)^2*harmonic n.sqrt-(n:ℝ)*n.sqrt +
      n.sqrt*((n.sqrt:ℝ)+1)/12 - (n:ℝ)*(n.sqrt:ℝ)^2 +
      (n.sqrt:ℝ)^2*((n.sqrt:ℝ)+1)^2/4 := by
  rw [A,hyperbola,mul_sum,sum_congr rfl (fun d hd => inner_eval n d (memR.mp hd).1)]
  simp only [Nat.cast_mul,sum_sub_distrib,sum_add_distrib,sum_const,Rcard,nsmul_eq_mul,
    ← mul_sum,← sum_div,Rsum,Rinv,← sum_mul]
  change _ + (∑ d ∈ R n.sqrt, (d:ℝ)*B ((n:ℝ)/d)) = _
  ring

end DivTent
end

noncomputable section
namespace DivTent
open Real Filter Finset
open scoped Topology

def P3 (x : ℝ) := x-x^2/2+x^3/3

lemma log3 {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1+x) - P3 x| ≤ 2*x^4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg]; linarith) 3
  norm_num [sum_range_succ,abs_neg] at h
  rw [show log (1+x) - P3 x =
    (-x + x^2/2 + -(x^3)/3) + log (1+x) by unfold P3; ring]
  refine le_trans ?_ (show |x|^4/(1-|x|) ≤ 2*x^4 from ?_)
  · convert h using 2; ring
  · rw [show |x|^4 = x^4 by simpa using (Even.pow_abs (by decide : Even 4) x),
      div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ x^4 by positivity)]

lemma log2 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1/2) :
    |log (1+x) - (x-x^2/2)| ≤ 2*x^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x)
    (by rw [abs_neg,abs_of_nonneg hx0]; linarith) 2
  norm_num [sum_range_succ,abs_neg,abs_of_nonneg hx0] at h
  refine le_trans ?_ (show x^3/(1-x) ≤ 2*x^3 from ?_)
  · convert h using 2; ring
  · rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ x^3 by positivity)]

def F (m : ℕ) := (harmonic m:ℝ) - log m - 1/(2*(m:ℝ)) + 1/(12*(m:ℝ)^2)

lemma F_step {m : ℕ} (h : 2 ≤ m) :
    |F (m+1) - F m| ≤ 24/(m:ℝ)^3 - 24/((m:ℝ)+1)^3 := by
  have hm : (2:ℝ) ≤ m := by exact_mod_cast h
  have hm0 : (0:ℝ) < m := by linarith
  have he : log ((m:ℝ)+1) = log m + log (1+1/(m:ℝ)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hf : F (m+1)-F m =
      -(log (1+1/(m:ℝ))-P3 (1/(m:ℝ))) -
      (3*m+4:ℝ)/(12*(m:ℝ)^3*((m:ℝ)+1)^2) := by
    rw [F,F,harmonic_succ]
    push_cast
    rw [he,P3]
    field_simp
    ring
  have hg := log3 (x:=1/(m:ℝ)) (by
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
    linarith)
  have hq : |(3*m+4:ℝ)/(12*(m:ℝ)^3*((m:ℝ)+1)^2)| ≤ 1/(m:ℝ)^4 := by
    rw [abs_of_pos (by positivity)]
    field_simp
    nlinarith
  rw [hf]
  apply (abs_sub _ _).trans
  rw [abs_neg]
  refine (add_le_add hg hq).trans ?_
  field_simp
  nlinarith [show 0 ≤ (m:ℝ)^3 by positivity]

lemma F_tail {m k : ℕ} (h : 2 ≤ m) (hk : m ≤ k) :
    |F m-F k| ≤ 24/(m:ℝ)^3 - 24/(k:ℝ)^3 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    apply (abs_sub_le _ (F k) _).trans
    rw [abs_sub_comm (F k),Nat.cast_succ]
    exact (add_le_add ih (F_step (h.trans hk))).trans (le_of_eq (by ring))

lemma F_estimate {m : ℕ} (h : 2 ≤ m) :
    |F m-eulerMascheroniConstant| ≤ 24/(m:ℝ)^3 := by
  have h1 : Tendsto (fun n : ℕ => 1/(2*(n:ℝ))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => 1/(12*(n:ℝ)^2)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hf : Tendsto F atTop (𝓝 eulerMascheroniConstant) := by
    unfold F
    simpa only [sub_zero,add_zero] using ((tendsto_harmonic_sub_log.sub h1).add h2)
  apply le_of_tendsto ((tendsto_const_nhds.sub hf).abs)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (F_tail h hk).trans (sub_le_self _ (by positivity))

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

def D (x : ℝ) := x^2/2*log x + (eulerMascheroniConstant-3/4)*x^2 + x/4

def E (n : ℕ) := A n - D n

lemma Ezero : E 0 = 0 := by simp [E,A,R,D]

def remPoly (m t : ℝ) := m*t^2/2-5*m*t/12+m/12 + t^4/4-t^2/12

lemma remPoly_le {m t : ℝ} (hm : 6 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 3) :
    |remPoly m t| ≤ 40*m := by
  have hm0 : 0 ≤ m := by linarith
  have ht2 := pow_le_pow_left₀ ht ht' 2
  have ht4 := pow_le_pow_left₀ ht ht' 4
  rw [remPoly,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht2 hm0,
    mul_le_mul_of_nonneg_left ht' hm0,mul_nonneg hm0 (sq_nonneg t),
    mul_nonneg hm0 ht,show 0 ≤ t^4 by positivity]

set_option maxHeartbeats 500000 in
lemma algebra_main {m t x : ℝ} (hm : 0 < m) (ht : 0 ≤ t) (he : x=m^2+t*m)
    (H : ℝ) :
    x^2*H-x*m+m*(m+1)/12-x*m^2+m^2*(m+1)^2/4-D x =
      x^2*(H-log m-1/(2*m)+1/(12*m^2)-eulerMascheroniConstant)
      - x^2/2*(log (1+t/m)-(t/m-(t/m)^2/2)) + remPoly m t := by
  have hl : log x = 2*log m+log (1+t/m) := by
    rw [show x=m^2*(1+t/m) by rw [he]; field_simp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  rw [D,hl,he,remPoly]
  field_simp
  ring

lemma algebra_bound {m t x H : ℝ} (hm : 6 ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 3) (he : x=m^2+t*m)
    (hh : |H-log m-1/(2*m)+1/(12*m^2)-eulerMascheroniConstant| ≤ 24/m^3) :
    |x^2*H-x*m+m*(m+1)/12-x*m^2+m^2*(m+1)^2/4-D x| ≤ 1000*m := by
  have hm0 : 0 < m := by linarith
  have hx : 0 ≤ x := by rw [he]; positivity
  have hx' : x ≤ 4*m^2 := by nlinarith
  have hl := log2 (x:=t/m) (by positivity) (by rw [div_le_iff₀ hm0]; linarith)
  rw [algebra_main hm0 ht he]
  apply (abs_add_le _ _).trans
  refine (add_le_add (abs_sub _ _) (remPoly_le hm ht ht')).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg x),abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^2/2)]
  have h1 : x^2*(24/m^3) ≤ 384*m := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' 2) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have h2 : x^2/2*(2*(t/m)^3) ≤ 432*m := by
    calc
      _ ≤ (4*m^2)^2/2*(2*(3/m)^3) := by gcongr
      _ = 432*m := by field_simp; ring
  linarith only [h1,h2,hm0,mul_le_mul_of_nonneg_left hh (sq_nonneg x),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ x^2/2 by positivity)]

lemma sqrt_le_scaleN {n : ℕ} (hn : 0 < n) : √n ≤ scaleN n := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact le_mul_of_one_le_right (sqrt_nonneg _) (by
    simpa using sqrt_le_sqrt (sqrt_le_sqrt hn1))

lemma large_riesz (n : ℕ) (hn : 36 ≤ n) :
    |E n| ≤ (1000+pTotal*400/π^2)*scaleN n := by
  let m := n.sqrt
  let t := ((n:ℝ)-(m:ℝ)^2)/m
  have h6 : 6 ≤ m := Nat.le_sqrt.mpr hn
  have hm : (6:ℝ) ≤ m := by exact_mod_cast h6
  have hm0 : 0 < (m:ℝ) := by positivity
  have hx : (m:ℝ)^2 ≤ n := by rw [sq]; exact_mod_cast Nat.sqrt_le n
  have hx' : (n:ℝ) < ((m:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hm0.le
  have ht' : t ≤ 3 := by unfold t; rw [div_le_iff₀ hm0]; nlinarith
  have he : (n:ℝ) = (m:ℝ)^2 + t*m := by
    rw [show t*m = (n:ℝ)-(m:ℝ)^2 from div_mul_cancel₀ _ hm0.ne']
    ring
  have hb : |A n + osc n - D n| ≤ 1000*m := by
    rw [evalA]
    exact algebra_bound hm ht ht' he (F_estimate (m:=m) (by omega))
  have hs : (m:ℝ) ≤ scaleN n :=
    ((Real.le_sqrt (by positivity) (by positivity)).mpr hx).trans (sqrt_le_scaleN (by omega))
  rw [E,show A n-D n = A n+osc n-D n-osc n by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hb.trans (by gcongr)) (osc_bound n))

def C0 := (1000+pTotal*400/π^2)+(∑ i ∈ range 36, |E i|)

lemma C0_pos : 0 < C0 := by
  have := pTotal_nn
  unfold C0
  positivity

lemma riesz (n : ℕ) : |E n| ≤ C0*scaleN n := by
  have h0 := pTotal_nn
  have hs := scaleN_nn n
  rcases le_or_gt 36 n with h|h
  · refine (large_riesz n h).trans ?_
    unfold C0
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs
  rcases n.eq_zero_or_pos with hn|hn
  · rw [hn,Ezero,abs_zero]
    exact mul_nonneg C0_pos.le (scaleN_nn 0)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ scaleN n := (by simpa using sqrt_le_sqrt hn' : 1 ≤ √n).trans
    (sqrt_le_scaleN hn)
  have he : |E n| ≤ ∑ i ∈ range 36, |E i| :=
    single_le_sum (fun i _ => abs_nonneg (E i)) (mem_range.mpr h)
  apply he.trans
  apply le_trans (b:=C0)
  · exact le_add_of_nonneg_left (by positivity)
  · exact le_mul_of_one_le_right C0_pos.le h1

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

def secD (u : ℕ → ℝ) (n : ℕ) := u (n+1)-2*u n+u (n-1)

lemma abel_second (u f : ℕ → ℝ) (n : ℕ) (hu : u 0 = 0)
    (h0 : f 0 = 0) (h1 : f n = 0) (h2 : f (n+1) = 0) :
    ∑ i ∈ R n, secD u i*f i = ∑ i ∈ R n, u i*secD f i := by
  let v (i : ℕ) := u (i+1)*f i-u i*f (i+1)
  rw [← sub_eq_zero,← sum_sub_distrib,R,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  have he (i : ℕ) :
      secD u (1+i)*f (1+i)-u (1+i)*secD f (1+i) = v (i+1)-v i := by
    rw [Nat.add_comm 1 i,secD,secD,Nat.add_sub_cancel]
    dsimp [v]
    ring
  simp_rw [he]
  rw [sum_range_sub]
  simp [v,hu,h0,h1,h2]

lemma A_step (n : ℕ) :
    A (n+1) = A n + ∑ i ∈ R n, (i.divisors.card:ℝ) := by
  rw [A,A,R,R,sum_Ico_succ_top (by omega)]
  simp only [sub_self,mul_zero,add_zero,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_succ]
  ring

lemma secA {n : ℕ} (hn : 0 < n) : secD A n = n.divisors.card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [secD,A_step (k+1),A_step k,Nat.succ_sub_one]
  simp only [R]
  rw [sum_Ico_succ_top (by omega : 1 ≤ k+1)]
  ring

def mainErr (x : ℝ) :=
  D (x+1)-2*D x+D (x-1)-log x-2*eulerMascheroniConstant

lemma main_identity {x : ℝ} (hx : 2 ≤ x) :
    mainErr x = (x+1)^2/2*(log (1+1/x)-P3 (1/x)) +
      (x-1)^2/2*(log (1+ -(1/x))-P3 (-(1/x))) + 1/(6*x^2) := by
  have h0 : 0 < x := by linarith
  have h1 : 1/x ≤ 1/2 := by rw [div_le_iff₀ h0]; linarith
  have hp : log (x+1) = log x+log (1+1/x) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hm : log (x-1) = log x+log (1+ -(1/x)) := by
    rw [← log_mul (by positivity) (by linarith)]
    congr 1
    field_simp
    ring
  rw [mainErr,D,D,D,hp,hm,P3,P3]
  field_simp
  ring

lemma main_estimate {x : ℝ} (hx : 2 ≤ x) : |mainErr x| ≤ 10/x^2 := by
  have h0 : 0 < x := by linarith
  have h1 : |1/x| ≤ 1/2 := by rw [abs_of_pos (by positivity),div_le_iff₀ h0]; linarith
  have hp := log3 h1
  have hm := log3 (x:= -(1/x)) (by rw [abs_neg]; exact h1)
  rw [show (-(1/x))^4=(1/x)^4 by ring] at hm
  rw [main_identity hx]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (x+1)^2/2),
    abs_of_nonneg (by positivity : 0 ≤ (x-1)^2/2),abs_of_pos (by positivity : 0 < 1/(6*x^2))]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left hm (by positivity))) le_rfl).trans
  field_simp
  nlinarith

lemma div_error {n : ℕ} (hn : 0 < n) :
    (n.divisors.card:ℝ)-log n-2*eulerMascheroniConstant = secD E n + mainErr n := by
  rw [show secD E n = secD A n -
      (D ((n:ℝ)+1)-2*D n+D ((n:ℝ)-1)) by
        simp only [secD,E,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn]
        ring,secA hn,mainErr]
  ring

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

def ramp (b x : ℝ) := log (x/b)/√x

def rate (b x : ℝ) := (1-log (x/b)/2)/(x*√x)

def hinge (b : ℝ) (n : ℕ) := max 0 (log ((n:ℝ)/b))/√n

def inc (u : ℕ → ℝ) (n : ℕ) := u (n+1)-u n

variable {b x y : ℝ} {n N : ℕ}

lemma ramp_deriv (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (ramp b) (rate b x) x := by
  have hf := (((hasDerivAt_id' x).div_const b).log
    (show x/b ≠ 0 by positivity)).div (Real.hasDerivAt_sqrt hx.ne') (by dsimp; positivity)
  convert hf using 1
  · rfl
  unfold rate
  field_simp
  rw [sq_sqrt hx.le]
  ring

lemma rate_nn (hb : 0 < b) (hx : b ≤ x) (hy : x ≤ 5*b) :
    0 ≤ rate b x := by
  have hx0 := hb.trans_le hx
  have he : (5:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have h1 : log (x/b) ≤ 2 := (Real.log_le_iff_le_exp (by positivity)).mpr
    ((div_le_iff₀ hb).mpr hy |>.trans he)
  exact div_nonneg (by linarith) (by positivity)

lemma rate_anti (hb : 0 < b) (hx : b ≤ x) (h : x ≤ y) (hy : y ≤ 5*b) :
    rate b y ≤ rate b x := by
  have hx0 := hb.trans_le hx
  have hy0 := hx0.trans_le h
  have hl : log (x/b) ≤ log (y/b) := Real.log_le_log (by positivity) (by gcongr)
  have hp : 0 ≤ 1-log (y/b)/2 := by
    have hh := rate_nn hb (hx.trans h) hy
    rw [rate,le_div_iff₀ (by positivity),zero_mul] at hh
    exact hh
  unfold rate
  gcongr
  linarith

lemma ramp_mvt (hb : 0 < b) (hx : b ≤ x) (h : x < y) :
    ∃ t ∈ Set.Ioo x y, ramp b y-ramp b x = rate b t*(y-x) := by
  have hd : ∀ t ∈ Set.Icc x y, HasDerivAt (ramp b) (rate b t) t :=
    fun _ ht => ramp_deriv hb ((hb.trans_le hx).trans_le ht.1)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  exact ⟨t,ht,((eq_div_iff (by linarith)).mp he).symm⟩

lemma hinge_below (hb : 0 < b) (hn : (n:ℝ) ≤ b) : hinge b n = 0 := by
  have h1 := log_nonpos (show 0 ≤ (n:ℝ)/b by positivity) ((div_le_one hb).mpr hn)
  rw [hinge,max_eq_left h1,zero_div]

lemma hinge_above (hb : 0 < b) (hn : b ≤ (n:ℝ)) : hinge b n = ramp b n := by
  rw [hinge,ramp,max_eq_right (log_nonneg ((one_le_div hb).mpr hn))]

lemma hinge_max (hb : 0 < b) (n : ℕ) :
    hinge b n = ramp b (max b (n:ℝ)) := by
  rcases le_total b (n:ℝ) with h|h
  · rw [max_eq_right h,hinge_above hb h]
  · rw [max_eq_left h,hinge_below hb h,ramp,div_self hb.ne',log_one,zero_div]

lemma inc_bounds (hb : 0 < b) (hy : (n:ℝ)+1 ≤ 5*b) :
    0 ≤ inc (hinge b) n ∧ inc (hinge b) n ≤ 1/(b*√b) := by
  rw [inc,hinge_max hb,hinge_max hb,Nat.cast_succ]
  have hle : max b (n:ℝ) ≤ max b ((n:ℝ)+1) := by gcongr; linarith
  rcases hle.eq_or_lt with h|h
  · rw [h,sub_self]; exact ⟨le_rfl,by positivity⟩
  obtain ⟨t,ht,he⟩ := ramp_mvt hb (le_max_left _ _) h
  have ht1 := (le_max_left _ _).trans ht.1.le
  have ht2 := ht.2.le.trans (max_le (by linarith : b ≤ 5*b) hy)
  have hp := rate_nn hb ht1 ht2
  have hq : rate b t ≤ 1/(b*√b) := by
    have hh := rate_anti hb le_rfl ht1 ht2
    simpa [rate,div_self hb.ne'] using hh
  have h3 : max b ((n:ℝ)+1) - max b (n:ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add']
    exact max_le (by linarith [le_max_left b (n:ℝ)]) (by linarith [le_max_right b (n:ℝ)])
  rw [he]
  exact ⟨mul_nonneg hp (sub_nonneg.mpr h.le),(mul_le_of_le_one_right hp h3).trans hq⟩

lemma inc_mvt (hb : 0 < b) (hn : b ≤ (n:ℝ)) :
    ∃ t ∈ Set.Ioo (n:ℝ) (n+1), inc (hinge b) n = rate b t := by
  obtain ⟨t,ht,he⟩ := ramp_mvt hb hn (lt_add_one (n:ℝ))
  refine ⟨t,ht,?_⟩
  rw [inc,hinge_above hb (n:=n+1) (by push_cast; linarith),hinge_above hb hn,Nat.cast_succ,
    he,add_sub_cancel_left,mul_one]

lemma hinge_concave (hb : 0 < b) (hn : b ≤ (n:ℝ)) (hy : (n:ℝ)+2 ≤ 5*b) :
    inc (hinge b) (n+1) ≤ inc (hinge b) n := by
  obtain ⟨x,hx,h1⟩ := inc_mvt hb hn
  obtain ⟨y,hy',h2⟩ := inc_mvt (n:=n+1) hb (by push_cast; linarith)
  rw [h1,h2]
  rw [Nat.cast_succ] at hy'
  exact rate_anti hb (hn.trans hx.1.le) (hx.2.trans hy'.1).le (by linarith [hy'.2])

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

lemma second_inc (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    secD u n = inc u n-inc u (n-1) := by
  rw [secD,inc,inc,Nat.sub_add_cancel hn]
  ring

lemma second_sum (u : ℕ → ℝ) (N : ℕ) : ∑ i ∈ R N, secD u i = inc u N-inc u 0 := by
  rw [R,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  have h (i : ℕ) : secD u (1+i) = inc u (i+1)-inc u i := by
    rw [Nat.add_comm,second_inc _ (by omega),Nat.add_sub_cancel]
  simp_rw [h]
  rw [sum_range_sub]

variable {b X : ℝ} {n N : ℕ}

lemma sec_hinge_le (hb : 0 < b) (hn : 0 < n) (hy : (n:ℝ)+1 ≤ 5*b) :
    |secD (hinge b) n| ≤ -secD (hinge b) n +
      (if n = ⌊b⌋₊ then 2*(1/(b*√b)) else 0) +
      (if n = ⌊b⌋₊+1 then 2*(1/(b*√b)) else 0) := by
  rw [second_inc _ hn]
  have hd : 0 ≤ inc (hinge b) (n-1) :=
    (inc_bounds hb (by rw [Nat.cast_sub hn,Nat.cast_one]; linarith)).1
  have hu := (inc_bounds hb hy).2
  rcases lt_trichotomy n ⌊b⌋₊ with h|h|h
  · have h1 : ((n+1:ℕ):ℝ) ≤ b := (Nat.cast_le.mpr h).trans (Nat.floor_le hb.le)
    have h2 : (n:ℝ) ≤ b := (Nat.cast_le.mpr h.le).trans (Nat.floor_le hb.le)
    have hx : inc (hinge b) n = 0 := by
      rw [inc,hinge_below hb h1,hinge_below hb h2,sub_self]
    rw [ite_eq_right h.ne,ite_eq_right (by omega),hx,abs_of_nonpos (by linarith)]
    linarith
  · rw [ite_eq_left h,ite_eq_right (by omega),abs_le]
    constructor <;> linarith [show 0 ≤ 1/(b*√b) by positivity]
  · rw [ite_eq_right h.ne']
    rcases eq_or_ne n (⌊b⌋₊+1) with h1|h1
    · rw [ite_eq_left h1,abs_le]
      constructor <;> linarith [show 0 ≤ 1/(b*√b) by positivity]
    · have hx : b ≤ (↑(n-1:ℕ):ℝ) := by
        apply (Nat.lt_floor_add_one b).le.trans
        exact_mod_cast (show ⌊b⌋₊+1 ≤ n-1 by omega)
      have hc := hinge_concave hb hx (by rw [Nat.cast_sub hn,Nat.cast_one]; linarith)
      rw [Nat.sub_add_cancel hn] at hc
      rw [ite_eq_right h1,abs_of_nonpos (sub_nonpos.mpr hc),add_zero,add_zero]

lemma hinge_var (hb : 1 ≤ b) (hy : (N:ℝ)+1 ≤ 5*b) :
    ∑ n ∈ R N, |secD (hinge b) n| ≤ 4*(1/(b*√b)) := by
  have hb0 : 0 < b := by linarith
  have h0 : inc (hinge b) 0 = 0 := by
    rw [inc,hinge_below hb0 (by simpa using hb),hinge_below hb0 (by simpa using hb0.le),sub_self]
  have hv := (inc_bounds hb0 hy).1
  have hs (k : ℕ) : ∑ i ∈ R N, (if i=k then 2*(1/(b*√b)) else 0) ≤ 2*(1/(b*√b)) := by
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  refine le_trans (sum_le_sum (s:=R N) (f:=fun n => |secD (hinge b) n|)
    (fun n hn => sec_hinge_le hb0 (memR.mp hn).1
      (by linarith [Nat.cast_le (α:=ℝ) |>.mpr (memR.mp hn).2]))) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,second_sum,h0]
  linarith only [hv,hs ⌊b⌋₊,hs (⌊b⌋₊+1)]

def topN (X : ℝ) := ⌈2*X⌉₊

lemma topN_lt (hX : 4 ≤ X) : (topN X:ℝ) < 2*X+1 := by
  exact Nat.ceil_lt_add_one (by linarith)

lemma topN_ge (X : ℝ) : 2*X ≤ (topN X:ℝ) := Nat.le_ceil _

lemma hinge_var_X (hX : 4 ≤ X) (hb : X/2 ≤ b) :
    ∑ n ∈ R (topN X), |secD (hinge b) n| ≤ 16/(X*√X) := by
  have hp : 0 < X := by linarith
  have hb0 : 0 < b := by linarith
  apply (hinge_var (b:=b) (by linarith) (by linarith [topN_lt hX])).trans
  have hs : √X ≤ 2*√b := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hb0.le]
    linarith
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul (show X ≤ 2*b by linarith) hs (sqrt_nonneg X)
    (show 0 ≤ 2*b by positivity)]

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

variable {X T : ℝ} {n : ℕ}

def tent (X T : ℝ) (n : ℕ) := max 0 (1-|T*log ((n:ℝ)/X)|)/√n

lemma tent_scalar {z : ℝ} (ht : 0 < T) :
    max 0 (1-|T*z|) = T*(max 0 (z+1/T)-2*max 0 z+max 0 (z-1/T)) := by
  have h2 : T*(1/T) = 1 := by field_simp
  have h3 : 0 < 1/T := by positivity
  rcases le_total z 0 with h|h
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le h),
      max_eq_left h,max_eq_left (by linarith : z-1/T ≤ 0)]
    rcases le_total (z+1/T) 0 with hh|hh
    · rw [max_eq_left hh,max_eq_left (by nlinarith : 1- -(T*z) ≤ 0)]
      ring
    · rw [max_eq_right hh,max_eq_right (by nlinarith : 0 ≤ 1- -(T*z))]
      nlinarith
  · rw [abs_of_nonneg (mul_nonneg ht.le h),max_eq_right h,
      max_eq_right (by linarith : 0 ≤ z+1/T)]
    rcases le_total (z-1/T) 0 with hh|hh
    · rw [max_eq_left hh,max_eq_right (by nlinarith : 0 ≤ 1-T*z)]
      nlinarith
    · rw [max_eq_right hh,max_eq_left (by nlinarith : 1-T*z ≤ 0)]
      nlinarith

lemma tent_hinge (hx : 0 < X) (ht : 0 < T) (n : ℕ) :
    tent X T n = T*(hinge (X*exp (-(1/T))) n-2*hinge X n+hinge (X*exp (1/T)) n) := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h,tent,hinge]
  have hh (z : ℝ) : log ((n:ℝ)/(X*exp z)) = log ((n:ℝ)/X)-z := by
    rw [show (n:ℝ)/(X*exp z) = ((n:ℝ)/X)/exp z by ring,Real.log_div (by positivity) (by positivity),Real.log_exp]
  simp only [tent,hinge,hh,sub_neg_eq_add]
  rw [tent_scalar ht]
  ring

lemma tent_ends (hX : 4 ≤ X) (hT : 2 ≤ T) :
    X/2 ≤ X*exp (-(1/T)) ∧ X/2 ≤ X*exp (1/T) := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have h1 : 1/T ≤ 1/2 := by rw [div_le_iff₀ ht]; linarith
  have he : 1/2 ≤ exp (-(1/T)) := by
    rw [← Real.log_le_iff_le_exp (by norm_num),Real.log_div (by norm_num) (by norm_num),log_one]
    linarith [Real.log_two_gt_d9]
  have hl : X/2 ≤ X*exp (-(1/T)) := by
    linarith only [mul_le_mul_of_nonneg_left he hx.le]
  exact ⟨hl,hl.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [show 0 < 1/T by positivity])) hx.le)⟩

lemma tent_sec (hx : 0 < X) (ht : 0 < T) (n : ℕ) :
    |secD (tent X T) n| ≤ T*(|secD (hinge (X*exp (-(1/T)))) n| +
      2*|secD (hinge X) n| + |secD (hinge (X*exp (1/T))) n|) := by
  have he : secD (tent X T) n = T*(secD (hinge (X*exp (-(1/T)))) n -
      2*secD (hinge X) n + secD (hinge (X*exp (1/T))) n) := by
    simp only [secD,tent_hinge hx ht]
    ring
  rw [he,abs_mul,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma tent_var (hX : 4 ≤ X) (hT : 2 ≤ T) :
    ∑ n ∈ R (topN X), |secD (tent X T) n| ≤ 64*T/(X*√X) := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  obtain ⟨hl,hr⟩ := tent_ends hX hT
  refine (sum_le_sum (s:=R (topN X)) (fun n _ => tent_sec hx ht n)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum]
  have hh := add_le_add (add_le_add (hinge_var_X hX hl)
    (mul_le_mul_of_nonneg_left (hinge_var_X hX (by linarith : X/2 ≤ X))
      (show (0:ℝ) ≤ 2 by norm_num))) (hinge_var_X hX hr)
  exact (mul_le_mul_of_nonneg_left hh ht.le).trans (le_of_eq (by ring))

lemma tent_left (hX : 4 ≤ X) (hT : 2 ≤ T) (hn : (n:ℝ) ≤ X/2) : tent X T n = 0 := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  obtain ⟨hl,hr⟩ := tent_ends hX hT
  rw [tent_hinge hx ht,hinge_below (by positivity) (hn.trans hl),
    hinge_below hx (by linarith),hinge_below (by positivity) (hn.trans hr)]
  ring

lemma tent_right (hX : 4 ≤ X) (hT : 2 ≤ T) (hn : 2*X ≤ (n:ℝ)) : tent X T n = 0 := by
  have hx : 0 < X := by linarith
  have hl : 1/2 ≤ log ((n:ℝ)/X) :=
    (show 1/2 ≤ log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hx).mpr hn))
  have ha : 1 ≤ |T*log ((n:ℝ)/X)| := by
    apply le_trans _ (le_abs_self _)
    nlinarith
  rw [tent,max_eq_left (sub_nonpos.mpr ha),zero_div]

lemma tent_bound (X T : ℝ) (n : ℕ) : |tent X T n| ≤ 1/√n := by
  rw [tent,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (max_le (by norm_num) (sub_le_self _ (abs_nonneg _))) (sqrt_nonneg _)

end DivTent
end

noncomputable section
namespace DivTent
open Real Finset

variable {X T : ℝ} {n : ℕ}

lemma scaleN_sq {x : ℝ} (hx : 0 ≤ x) : scaleN x ^ 2 = x*√x := by
  rw [scaleN,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)]

lemma scaleN_pos {x : ℝ} (hx : 0 < x) : 0 < scaleN x := by
  unfold scaleN
  positivity

lemma scaleN_four (hX : 4 ≤ X) (hn : n ∈ R (topN X)) : scaleN n ≤ 4*scaleN X := by
  have hx : 0 < X := by linarith
  have hn1 : (n:ℝ) ≤ topN X := Nat.cast_le.mpr (memR.mp hn).2
  have hs : √n ≤ 2*√X := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hx.le]
    linarith [topN_lt hX]
  have ht : √(√n) ≤ 2*√(√X) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith [sqrt_nonneg X]
  rw [scaleN,scaleN,show 4*(√X*√(√X)) = (2*√X)*(2*√(√X)) by ring]
  gcongr

lemma sec_total (hX : 4 ≤ X) (hT : 2 ≤ T) :
    |∑ n ∈ R (topN X), secD E n*tent X T n| ≤ 256*C0*T/scaleN X := by
  have hx : 0 < X := by linarith
  have hs := scaleN_pos hx
  have hc := C0_pos
  rw [abel_second E _ _ Ezero (by simp [tent])
    (tent_right hX hT (topN_ge X)) (tent_right hX hT (by push_cast; linarith [topN_ge X]))]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ R (topN X), C0*(4*scaleN X)*|secD (tent X T) n| := by
      apply sum_le_sum
      intro n hn
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((riesz n).trans (mul_le_mul_of_nonneg_left (scaleN_four hX hn) hc.le)) (abs_nonneg _)
    _ ≤ C0*(4*scaleN X)*(64*T/(X*√X)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tent_var hX hT) (by positivity)
    _ = _ := by
      rw [← scaleN_sq hx.le]
      field_simp
      ring

lemma err_single (hX : 4 ≤ X) (hT : 2 ≤ T) (n : ℕ) :
    |mainErr n*tent X T n| ≤ 80/(X^2*√X) := by
  have hx : 0 < X := by linarith
  rcases le_or_gt (n:ℝ) (X/2) with h|h
  · rw [tent_left hX hT h,mul_zero,abs_zero]
    positivity
  have hn : 2 ≤ (n:ℝ) := by linarith
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 : 10/(n:ℝ)^2 ≤ 40/X^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hx.le (show X ≤ 2*n by linarith) 2]
  have h2 : 1/√n ≤ 2/√X := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt hn0.le]
    linarith
  rw [abs_mul]
  exact (mul_le_mul ((main_estimate hn).trans h1) ((tent_bound X T n).trans h2)
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma err_total (hX : 4 ≤ X) (hT : 2 ≤ T) :
    |∑ n ∈ R (topN X), mainErr n*tent X T n| ≤ 240*T/scaleN X := by
  have hx : 0 < X := by linarith
  have hs := scaleN_pos hx
  have ht : 0 < T := by linarith
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun n _ => err_single hX hT n)).trans
  rw [Rcard,nsmul_eq_mul]
  calc
    _ ≤ 3*X*(80/(X^2*√X)) := by gcongr; linarith [topN_lt hX]
    _ = 240/(scaleN X)^2 := by rw [scaleN_sq hx.le]; field_simp; ring
    _ ≤ 240*T/scaleN X := by
      have h1 : 1 ≤ scaleN X := by
        have h := scaleN_mono (show 1 ≤ X by linarith)
        simpa [scaleN] using h
      field_simp
      nlinarith

def constant : ℝ := 256*C0+240

lemma total (hX : 4 ≤ X) (hT : 2 ≤ T) :
    |T*∑ n ∈ R (topN X),
      ((n.divisors.card:ℝ)-log n-2*eulerMascheroniConstant) * tent X T n| ≤
      constant*T^2/X^(3/4:ℝ) := by
  have hx : 0 < X := by linarith
  have ht : 0 < T := by linarith
  have hh (n : ℕ) (hn : n ∈ R (topN X)) :
      ((n.divisors.card:ℝ)-log n-2*eulerMascheroniConstant) * tent X T n =
      secD E n*tent X T n+mainErr n*tent X T n := by
    rw [div_error (memR.mp hn).1,add_mul]
  rw [sum_congr rfl hh,sum_add_distrib,abs_mul,abs_of_pos ht,← scaleN_eq hx,constant]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (sec_total hX hT) (err_total hX hT))) ht.le).trans (le_of_eq (by ring))

end DivTent

theorem Conjectures.TriangleLogSaving.Am129 : (
open MeasureTheory in
open scoped Classical in
∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 4 ≤ X → 2 ≤ T → T ≤ Real.sqrt X →
 let w := fun n : ℕ => max 0 (1-|T*Real.log ((n:ℝ)/X)|)
 let Q := T * ∑ n ∈ Finset.Icc 1 ⌈2*X⌉₊,
   ((n.divisors.card:ℝ) - Real.log n - 2*Real.eulerMascheroniConstant)*w n/Real.sqrt n
 |Q| ≤ C*T^2/X^(3/4:ℝ)
) := by
  refine ⟨DivTent.constant,by unfold DivTent.constant; have := DivTent.C0_pos; positivity,?_⟩
  intro X T hX hT _
  have hr : Finset.Icc 1 ⌈2*X⌉₊ = DivTent.R (DivTent.topN X) := by
    ext n
    rw [Finset.mem_Icc,DivTent.memR,DivTent.topN]
    omega
  dsimp only
  rw [hr]
  simpa only [DivTent.tent,mul_div_assoc] using DivTent.total hX hT

