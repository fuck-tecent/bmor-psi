import Conjectures.Goldbach.FfsumOdd.UnitWindows

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFExpBudget

/-!
Elementary bookkeeping for the ternary row square bound.
All sizes are powers of the field order and the only losses
from polynomial factors are recorded by the integer U.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical

variable {U m k r d z s R : ℕ} {C : ℝ}

theorem add_power (a : ℕ) (h : 0 < U) : (𝓺:ℝ)^a + (𝓺:ℝ)^a ≤ (𝓺:ℝ)^(a+U) := by
  refine le_trans ?_ (pow_le_pow_right₀ order_gt_one_real.le
    (show a+1 ≤ a+U by omega))
  rw [pow_succ]
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [order_ge_real]) (by positivity)

theorem order_le_power (hU : 0 < U) : (𝓺:ℝ) ≤ (𝓺:ℝ)^U := by
  simpa using pow_le_pow_right₀ order_gt_one_real.le (show 1 ≤ U from hU)

theorem directions_power (hU : 0 < U) : (directionsCount:ℝ) ≤ (𝓺:ℝ)^U :=
  (Nat.cast_le.mpr directions_le).trans (order_le_power hU)

theorem first_term (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (he : 2*m+2*k+5+3*U ≤ R) :
    (k:ℝ) * (𝓺:ℝ)^(2*m+2*k+5) * C^2 ≤ (𝓺:ℝ)^R := by
  calc
    _ ≤ (𝓺:ℝ)^U * (𝓺:ℝ)^(2*m+2*k+5) * ((𝓺:ℝ)^U)^2 := by gcongr
    _ = (𝓺:ℝ)^(U+(2*m+2*k+5)+U*2) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem middle_term (hU : 0 < U) (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hd : (divisorLoss d (2*k):ℝ) ≤ (𝓺:ℝ)^U)
    (he : 6*k+3+8*U ≤ R+r) :
    (2*k:ℝ) * (𝓺:ℝ)^(6*k+3) / (𝓺:ℝ)^r * ((directionsCount:ℝ)*(1+(divisorLoss d (2*k):ℝ)^2)*C^2) ≤ (𝓺:ℝ)^R := by
  have ht : (2:ℝ) ≤ (𝓺:ℝ)^U := (by linarith [order_ge_real] : (2:ℝ) ≤ 𝓺).trans (order_le_power hU)
  have hh := directions_power hU
  have ht' : 1+(divisorLoss d (2*k):ℝ)^2 ≤ (𝓺:ℝ)^(3*U) := by
    calc
      _ ≤ (𝓺:ℝ)^(U*2) + ((𝓺:ℝ)^U)^2 := by gcongr; exact one_le_pow₀ order_gt_one_real.le
      _ = (𝓺:ℝ)^(U*2) + (𝓺:ℝ)^(U*2) := by rw [pow_mul]
      _ ≤ _ := by simpa [show U*2+U = 3*U by omega] using add_power (U*2) hU
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← pow_add]
  calc
    _ ≤ (𝓺:ℝ)^U * (𝓺:ℝ)^U * (𝓺:ℝ)^(6*k+3) * ((𝓺:ℝ)^U * (𝓺:ℝ)^(3*U) * ((𝓺:ℝ)^U)^2) := by gcongr
    _ = (𝓺:ℝ)^(U+U+(6*k+3)+(U+3*U+U*2)) := by
      simp only [← pow_mul,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem last_term (hU : 0 < U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hs : s ≤ z) (he : 2*z+2*r+2*U ≤ R+s) :
    (↑(𝓺^z):ℝ) * ((directionsCount:ℝ)*(𝓺:ℝ)^(2*r) * (𝓺:ℝ)^(z-s) * C) ≤ (𝓺:ℝ)^R := by
  have ht := directions_power hU
  push_cast
  calc
    _ ≤ (𝓺:ℝ)^z * ((𝓺:ℝ)^U * (𝓺:ℝ)^(2*r) * (𝓺:ℝ)^(z-s) * (𝓺:ℝ)^U) := by gcongr
    _ = (𝓺:ℝ)^(z+(U+2*r+(z-s)+U)) := by simp only [← pow_add]
    _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem squared_three (hU : 0 < U) (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hd : (divisorLoss d (2*k):ℝ) ≤ (𝓺:ℝ)^U) (hs : s ≤ z)
    (h₁ : 2*m+2*k+5+3*U ≤ R) (h₂ : 6*k+3+8*U ≤ R+r)
    (h₃ : 2*z+2*r+2*U ≤ R+s) :
    errorBoundThree m k r d (𝓺^z) C ((𝓺:ℝ)^(z-s)) ≤ (𝓺:ℝ)^(R+1) := by
  refine (add_le_add (first_term hk hc hc' h₁) (add_le_add
    (middle_term hU hk hc hc' hd h₂) (last_term hU hc hc' hs h₃))).trans ?_
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left order_ge_real (show 0 ≤ (𝓺:ℝ)^R by positivity)]

theorem wide_low (_hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U) (hs : s ≤ z)
    (h : 𝓹*m + 4*r+4 + 2*z + U ≤ R+s+2*(m+k)) :
    Wide.factor m k * ((𝓺:ℝ)^(4*r+4) * (↑(𝓺^z) * (𝓺:ℝ)^(z-s) * C)) ≤ (𝓺:ℝ)^R := by
  have := order_pos_real
  push_cast
  rw [Wide.factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc' (by positivity)) (by positivity)) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem wide_mid (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (h : 𝓹*m+2*𝓹*k+4+3*U ≤ R+2*(m+k)+r) :
    Wide.factor m k * ((k:ℝ) * (𝓺:ℝ)^(2*𝓹*k+4) / (𝓺:ℝ)^r * C^2) ≤ (𝓺:ℝ)^R := by
  have := order_pos_real
  rw [Wide.factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity),div_mul_eq_mul_div,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (𝓺:ℝ)^(𝓹*m)*((𝓺:ℝ)^U*(𝓺:ℝ)^(2*𝓹*k+4)*((𝓺:ℝ)^U)^2) := by gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem wide_indep (hU : 0 < U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (h : 𝓹*m+(𝓹+4)*k+4*U ≤ R+2*(m+k)) :
    Wide.factor m k * ((𝓹:ℝ)^2 * (𝓺:ℝ)^((𝓹+4)*k) * C^2) ≤ (𝓺:ℝ)^R := by
  have := order_pos_real
  have hp : (𝓹:ℝ) ≤ (𝓺:ℝ)^U := (Nat.cast_le.mpr char_le_order).trans (order_le_power hU)
  rw [Wide.factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (𝓺:ℝ)^(𝓹*m)*(((𝓺:ℝ)^U)^2*(𝓺:ℝ)^((𝓹+4)*k)*((𝓺:ℝ)^U)^2) := by gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem wide_line (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (h : (𝓹-1)*(m+k)+𝓹+3*U ≤ R) :
    (k:ℝ) * (𝓺:ℝ)^((𝓹-1)*(m+k)+𝓹)*C^2 ≤ (𝓺:ℝ)^R := by
  calc
    _ ≤ (𝓺:ℝ)^U * (𝓺:ℝ)^((𝓹-1)*(m+k)+𝓹)*((𝓺:ℝ)^U)^2 := by gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ order_gt_one_real.le (by omega)

theorem squared_wide (hU : 0 < U) (hk : (k:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hs : s ≤ z)
    (h₁ : 𝓹*m + 4*r+4 + 2*z + U ≤ R+s+2*(m+k))
    (h₂ : 𝓹*m+2*𝓹*k+4+3*U ≤ R+2*(m+k)+r)
    (h₃ : 𝓹*m+(𝓹+4)*k+4*U ≤ R+2*(m+k))
    (h₄ : (𝓹-1)*(m+k)+𝓹+3*U ≤ R) :
    Wide.estimate m k r (𝓺^z) C ((𝓺:ℝ)^(z-s)) ≤ (𝓺:ℝ)^(R+2) := by
  refine (add_le_add (wide_low hc hc' hs h₁) (add_le_add (wide_mid hk hc hc' h₂)
    (add_le_add (wide_indep hU hc hc' h₃) (wide_line hk hc hc' h₄)))).trans ?_
  rw [pow_add]
  have hq : (4:ℝ) ≤ (𝓺:ℝ)^2 := by nlinarith [order_ge_real]
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ (𝓺:ℝ)^R by positivity)]

end Cost

end
end OddGoldbach

end FFExpBudget

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFBalance

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical

/-- The right degree exceeds the characteristic quotient by a controlled
amount. In particular the slack is large compared with the two basis losses.
-/
structure Split (w z j i U : ℕ) : Prop where
  pos : 2 ≤ U
  large : 𝓹 ≤ U
  deep : 9500*U ≤ z
  room : 9500*(𝓹*U) ≤ z
  head : j+𝓹*i ≤ U
  low : (w+z)/𝓹+200*U ≤ z
  high : 2*z ≤ w+910*U

def slip (U : ℕ) := 24*U
def size (z U : ℕ) := (z+slip U)/𝓹 + 1
def cut (U : ℕ) := 500*U
def save (U : ℕ) := 2200*U
def top (U : ℕ) := 1100*(𝓹*U)
def freeLen (w z j i : ℕ) := (z-j-𝓹*i)-(w+(z-j-𝓹*i))/𝓹

variable {w z j i U b d : ℕ} {M : Poly} {C : ℝ}

theorem scaled (U : ℕ) : 3*U ≤ 𝓹*U := Nat.mul_le_mul_right _ char_ge

theorem cut_degree (U i : ℕ) : 𝓹*(cut U+i) = 500*(𝓹*U)+𝓹*i := by
  unfold cut
  ring

theorem size_cost (z U : ℕ) (hp : 𝓹 ≤ U) :
    z+24*U < 𝓹*size z U ∧ 𝓹*size z U ≤ z+25*U := by
  unfold size slip
  rw [mul_add,mul_one]
  have := char_div (z+24*U)
  omega

theorem Split.order (h : Split w z j i U) :
    j+𝓹*i+slip U ≤ z ∧ z ≤ w ∧ save U ≤ z ∧
    z+slip U < 𝓹*size z U ∧ size z U ≤ (w-slip U)/𝓹+1 ∧
    top U+𝓹*(cut U+i)+slip U ≤ z ∧ j ≤ top U ∧
    Transfer b w (slip U) (b+z-top U) (size z U) (cut U) := by
  obtain ⟨hu,hp,hd,hr,hh,hl,hz⟩ := h
  have hq := scaled U
  have hs := size_cost z U hp
  have hk : size z U ≤ (w-slip U)/𝓹+1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (by unfold slip; omega)) _
  rw [cut_degree]
  unfold slip save top Transfer
  refine ⟨by omega,by omega,by omega,hs.1,hk,by omega,by omega,?_⟩
  split
  next h3 =>
    unfold size slip
    rw [h3] at hl ⊢
    omega
  next =>
    have he : 𝓹*cut U = 500*(𝓹*U) := by unfold cut; ring
    have hl' : cut U ≤ size z U :=
      Nat.le_of_mul_le_mul_left (show 𝓹*cut U ≤ 𝓹*size z U by omega) char_pos
    rw [Nat.mul_sub,he]
    exact ⟨by omega,hl',by unfold cut; omega⟩

theorem Split.shorter (h : Split w z j i U) :
    (w+(z-j-𝓹*i))/𝓹 + 200*U ≤ z := by
  apply le_trans _ h.low
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _

theorem Split.main (h : Split w z j i U) :
    (w+(z-j-𝓹*i))/𝓹 ≤ z-j-𝓹*i ∧
    w+freeLen w z j i = w+z-j-𝓹*i-(w+z-j-𝓹*i)/𝓹 := by
  have hh := h.head
  have hl := h.shorter
  have h₀ : j + 𝓹*i ≤ z := hh.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 9500)).trans h.deep)
  have h₁ : (w+(z-j-𝓹*i))/𝓹 ≤ z-j-𝓹*i := by omega
  refine ⟨h₁,?_⟩
  have he : w+z-j-𝓹*i = w+(z-j-𝓹*i) := by
    rw [Nat.sub_sub,Nat.sub_sub z,Nat.add_sub_assoc h₀]
  unfold freeLen
  rw [he,Nat.add_sub_assoc h₁]

theorem Split.fiber (h : Split w z j M.natDegree U) :
    fiberLoss w z j (slip U) M ≤ 𝓺^(w-8*U) := by
  have hl := h.shorter
  have hh := h.head
  have hp := h.large
  have hu := h.pos
  unfold fiberLoss slip
  exact Nat.pow_le_pow_right order_pos (by omega)

def allowance (w z j i U : ℕ) :=
  w+2*freeLen w z j i-(j+𝓹*i)-26*U

theorem Split.finish (h : Split w z j i U) :
    w+(j+𝓹*i)+(U+(allowance w z j i U+2)) ≤ (w+freeLen w z j i-10*U)*2 := by
  have hh := h.head
  have hz := h.deep
  have hw := h.high
  have hu := h.pos
  unfold allowance
  omega

theorem Split.exp_three (h : Split w z j i U) (h3 : 𝓹 = 3) :
    let R := allowance w z j i U
    2*((w+slip U)/𝓹)+2*size z U+5+3*U ≤ R ∧
    6*size z U+3+8*U ≤ R+cut U ∧
    2*z+2*cut U+2*U ≤ R+save U := by
  obtain ⟨_,_,_,_,hh,hl,hz⟩ := h
  dsimp only [allowance,freeLen,slip,size,cut,save]
  rw [h3] at hh hl ⊢
  omega

theorem Split.exp_wide (h : Split w z j i U) (hp5 : 5 ≤ 𝓹) :
    let R := allowance w z j i U
    let m := size w U
    let k := size z U
    𝓹*m+4*cut U+4+2*z+U ≤ R+save U+2*(m+k) ∧
    𝓹*m+2*𝓹*k+4+3*U ≤ R+2*(m+k)+cut U ∧
    𝓹*m+(𝓹+4)*k+4*U ≤ R+2*(m+k) ∧
    (𝓹-1)*(m+k)+𝓹+3*U ≤ R := by
  have h₁ := size_cost w U h.large
  have h₂ := size_cost z U h.large
  have h₃ := Nat.mul_le_mul_right (size z U) hp5
  have h₄ : (w+(z-j-𝓹*i))/𝓹 < size w U + size z U := by
    apply char_ceil
    rw [mul_add]
    omega
  have hl := h.shorter
  have hp := h.large
  have hu := h.pos
  have hd := h.deep
  have hh := h.head
  dsimp only [allowance,freeLen,save,cut]
  rw [mul_assoc 2 𝓹,add_mul,Nat.sub_mul,one_mul,mul_add 𝓹]
  omega

theorem Split.squared (h : Split w z j i U)
    (hk : (size z U:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hd : (divisorLoss d (2*size z U):ℝ) ≤ (𝓺:ℝ)^U) :
    errorBound ((w+slip U)/𝓹) (size z U) (cut U) d (𝓺^z) C ((𝓺:ℝ)^(z-save U)) ≤
      (𝓺:ℝ)^(allowance w z j i U+2) := by
  have hu : 0 < U := lt_of_lt_of_le (by decide) h.pos
  have hs : save U ≤ z := (h.order (b := 0)).2.2.1
  unfold errorBound
  split
  next h3 =>
    obtain ⟨h₁,h₂,h₃⟩ := h.exp_three h3
    exact (squared_three hu hk hc hc' hd hs h₁ h₂ h₃).trans
      (pow_le_pow_right₀ order_gt_one_real.le (by omega))
  next h3 =>
    have hp : 5 ≤ 𝓹 := by
      obtain ⟨a,ha⟩ := char_odd
      have := char_ge
      omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.exp_wide hp
    exact squared_wide hu hk hc hc' hs h₁ h₂ h₃ h₄

theorem Split.row (h : Split w z j M.natDegree U)
    (hk : (size z U:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hd : (divisorLoss d (2*size z U):ℝ) ≤ (𝓺:ℝ)^U)
    (hw : (((w+slip U)/𝓹+1:ℕ):ℝ) ≤ (𝓺:ℝ)^U) :
    rowLoss w z j (slip U) (size z U) (cut U) d M C ((𝓺:ℝ)^(z-save U)) ≤
      (𝓺:ℝ)^(w+freeLen w z j M.natDegree-10*U) := by
  have he := h.squared hk hc hc' hd
  unfold rowLoss classBound
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← pow_mul]
  refine le_trans ?_ (pow_le_pow_right₀ order_gt_one_real.le h.finish)
  rw [pow_add _ (w+(j+𝓹*M.natDegree)),pow_add _ w,pow_add _ U,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right hw (by positivity))) (by positivity)) (by positivity)

end Cost

end
end OddGoldbach

end FFBalance

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFMargin

/-!
Power saving for a parameter-uniform sample. The separation
between the sieve cutoff and the factor size is explicit.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows
open Critical

structure Margin (m t b z j r U s y : ℕ) : Prop where
  room : Room m t b z j r U (s+1)
  cost : price m^m * b ≤ 𝓺^U
  cutoff : 2*(s+1)+U ≤ y
  residue : 3*r ≤ y

variable {B D v : Poly} {j m t z r U s e y : ℕ}

theorem clean_spread (hb : B.Monic) (hs : Squarefree B)
    (hr : rough y B) (hh : Fit m t (B.natDegree+z))
    (hu : Margin m t B.natDegree z j r U s y) (hd : D ∈ smallMonics r) :
    Spread B (D^𝓹) j (B.natDegree+z) (rightUnit B m t (B.natDegree+z))
      ((𝓺:ℝ)^(B.natDegree+z-2*s)) := by
  obtain ⟨hm,hlt⟩ := mem_smallMonics.mp hd
  obtain ⟨⟨ht,he,hp⟩,hb',hy,hh'⟩ := hu
  have h₀ : (D^𝓹).natDegree ≤ 𝓹*r := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ hlt.le
  let H := B.natDegree+z-2*(s+1)-U
  let P := (2*B.natDegree+𝓹*r+j+2)^m
  have hm' := hm.pow 𝓹
  have hc (G : Fin m → ℕ) (hg : G ∈ profiles m t) :
      (𝓺:ℝ)^(rest (B.natDegree+z) G) * tableCost B (D^𝓹) j G ≤ (P:ℝ)*(𝓺:ℝ)^H := by
    obtain ⟨_,hl,ha⟩ := remainder hh hg
    have h₁ : 3*(m+1)*t ≤ cap m t := Nat.mul_le_mul_right _ (by omega)
    exact table_cost_bound hb hm' G (by unfold H; omega) (Nat.pow_le_pow_left (by omega) _)
  have hf := good_spread hb hs hm' (h₀.trans ht) (rough_small hr hm (by omega)).pow_right hr hh (by omega : B.natDegree+j+
    (D^𝓹).natDegree ≤ B.natDegree+z) hc
  intro T
  refine (hf T).trans ?_
  have h₁ : ((price m:ℝ)^m * (t:ℝ)^m * (P:ℝ)) ≤ (𝓺:ℝ)^U := by exact_mod_cast hp
  have h₂ : ((price m:ℝ)^m * B.natDegree) ≤ (𝓺:ℝ)^U := by exact_mod_cast hb'
  rw [mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
  have ht' : (𝓺:ℝ)^(B.natDegree+z-y) ≤ (𝓺:ℝ)^H :=
    pow_le_pow_right₀ order_gt_one_real.le (by unfold H; omega)
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (𝓺:ℝ)^H))
    (mul_le_mul h₂ ht' (by positivity) (by positivity))).trans ?_
  rw [← pow_add]
  have hx : U+H+1 ≤ B.natDegree+z-2*s := by unfold H; omega
  refine le_trans ?_ (pow_le_pow_right₀ order_gt_one_real.le hx)
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left order_ge_real (show 0 ≤ (𝓺:ℝ)^(U+H) by positivity), show 0 ≤ (𝓺:ℝ)^(U+H) by positivity]

def cleanOmitted (B v : Poly) (m t z j r e s : ℕ) :=
  (rejected B v z e (B.natDegree+z-j) r
    (fun Y => rightUnit B m t (B.natDegree+z) Y - 1) ((𝓺:ℝ)^(z-s))).card

theorem clean_omitted_bound (hb : B.Monic) (hs : Squarefree B) (hd : dual B 0 v)
    (hr : rough y B) (hh : Fit m t (B.natDegree+z))
    (hu : Margin m t B.natDegree z j r U s y)
    (hl : j+𝓹*r+e ≤ z) (hle : r ≤ s) :
    cleanOmitted B v m t z j r e s * 𝓺^(s-r) ≤ 𝓺^B.natDegree := by
  have h₀ := hu.residue
  have h₁ := hu.room.space
  have hc (D : Poly) (hm : D.Monic) (hD : D.natDegree < r) : IsCoprime B D :=
    rough_small hr hm (by omega)
  have ht := sum_rejected (W := rightUnit B m t (B.natDegree+z)) hb hs hd hl
    (fun _ _ hy => (right_unit_mem hy).2) hc
    (fun _ h => clean_spread hb hs hr hh hu h) (by positivity) ((𝓺:ℝ)^(z-s))
  have he : cleanOmitted B v m t z j r e s * 𝓺^(z-s) ≤ 𝓺^r * 𝓺^(B.natDegree+z-2*s) :=
    by unfold cleanOmitted; exact_mod_cast ht
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 𝓺^(z-2*s+r))
  rw [mul_assoc,← pow_add,← pow_add,show s-r+(z-2*s+r)=z-s by omega]
  rw [← pow_add,show r+(B.natDegree+z-2*s)=B.natDegree+(z-2*s+r) by omega] at he
  exact he

end Windows

end
end OddGoldbach

end FFMargin

section FFAllLosses

/-!
Combine the excluded-parameter bound with the square estimate
and the exceptional fibres. All errors have a common exponent.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows
variable {w z j U J d : ℕ} {B M : Poly} {C : ℝ}

theorem excluded_bound (hU : 2 ≤ U) (hw : 10*U ≤ w)
    (hb : B.natDegree ≤ 𝓺^U) (hd : (monicDivs B).card ≤ 𝓺^U)
    (hj : J * 𝓺^(5*U) ≤ 𝓺^B.natDegree) :
    excluded B (slip U) w J ≤ 𝓺^(B.natDegree+w-4*U) := by
  have h₁ : (B.natDegree-slip U) *
      (2*(monicDivs B).card * 𝓺^(B.natDegree+w+1-min (slip U) w)) ≤
      𝓺^(B.natDegree+w-4*U-1) := by
    have h₂ : 2 ≤ 𝓺^U := (by rw [pow_one]; have := order_ge; omega : 2 ≤ 𝓺^1).trans
      (Nat.pow_le_pow_right order_pos (by omega))
    refine (Nat.mul_le_mul ((Nat.sub_le _ _).trans hb)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₂ hd))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right order_pos (by unfold slip; omega)
  have h₂ : J * 𝓺^w ≤ 𝓺^(B.natDegree+w-4*U-1) := by
    calc
      _ = J * 𝓺^(5*U) * 𝓺^(w-5*U) := by rw [mul_assoc,← pow_add]; congr; omega
      _ ≤ 𝓺^B.natDegree * 𝓺^(w-5*U) := Nat.mul_le_mul_right _ hj
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right order_pos (by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  let k := B.natDegree+w-4*U-1
  have he : B.natDegree+w-4*U = k+1 := by unfold k; omega
  change 𝓺^k+𝓺^k ≤ _
  rw [he,pow_succ]
  have := Nat.mul_le_mul_left (𝓺^k) order_ge
  omega

theorem triple {x y z : ℝ} {k l : ℕ} (hk : k < l)
    (hx : x ≤ (𝓺:ℝ)^k) (hy : y ≤ (𝓺:ℝ)^k) (hz : z ≤ (𝓺:ℝ)^k) :
    x + (y + z) ≤ (𝓺:ℝ)^l := by
  refine le_trans ?_ (pow_le_pow_right₀ order_gt_one_real.le (Nat.succ_le_of_lt hk))
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left order_ge_real (show 0 ≤ (𝓺:ℝ)^k by positivity)]

theorem Split.combined (h : Split w z j M.natDegree U)
    (hb : B.natDegree ≤ 𝓺^U) (ht : (monicDivs B).card ≤ 𝓺^U)
    (hj : J * 𝓺^(5*U) ≤ 𝓺^B.natDegree)
    (hk : (size z U:ℝ) ≤ (𝓺:ℝ)^U) (hc : 0 ≤ C) (hc' : C ≤ (𝓺:ℝ)^U)
    (hd : (divisorLoss d (2*size z U):ℝ) ≤ (𝓺:ℝ)^U)
    (hw : (((w+slip U)/𝓹+1:ℕ):ℝ) ≤ (𝓺:ℝ)^U) (N : ℕ) :
    (N:ℝ)*(𝓺:ℝ)^(freeLen w z j M.natDegree) -
      (𝓺:ℝ)^(B.natDegree+w+freeLen w z j M.natDegree-3*U) ≤
      massFloor B M w z j (slip U) (size z U) (cut U) d N J C ((𝓺:ℝ)^(z-save U)) := by
  let f := freeLen w z j M.natDegree
  have hu := h.pos
  have hz := h.deep
  have hh := h.high
  have hl : 10*U ≤ w := by omega
  have ha : (excluded B (slip U) w J:ℝ) ≤ (𝓺:ℝ)^(B.natDegree+w-4*U) :=
    by exact_mod_cast excluded_bound hu hl hb ht hj
  have hf : (fiberLoss w z j (slip U) M:ℝ) ≤ (𝓺:ℝ)^(w-8*U) := by exact_mod_cast h.fiber
  have hr := h.row hk hc hc' hd hw
  have he : (fiberMain w z j M:ℝ) = (𝓺:ℝ)^f := by unfold fiberMain f freeLen; push_cast; rfl
  rw [massFloor,he,sub_mul,mul_add,sub_sub]
  apply sub_le_sub_left
  refine triple (k := B.natDegree+w+f-4*U) (by unfold f; omega) ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^f)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf
      (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^f)) (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^B.natDegree)).trans ?_
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  · refine (mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ (𝓺:ℝ)^B.natDegree)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ order_gt_one_real.le (by unfold f; omega)

end Cost

end
end OddGoldbach

end FFAllLosses

section FFLeftPool

/-!
Discarding the nonunit left factors costs at most a third
of the unnormalised main term. The right side of the estimate
still allows a further exponentially small subtraction.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Windows
open Critical

def leftPool (B : Poly) (m t l : ℕ) := (sample m t l primes).filter (IsCoprime B)

def leftPrice (m t : ℕ) := price m^(m+1) * t

variable {B M : Poly} {m t l y w U A f : ℕ}

theorem left_factors (hh : Fit m t (B.natDegree+w)) (hm : M.Monic)
    (ht : M.natDegree < t) :
    LeftFactors B M w (leftPool B m t (B.natDegree+w)) := by
  intro X hx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact ⟨(sample_property hh residual_primes hx).1,sample_squarefree hh hx,hc,
    (rough_small (sample_rough hh hx ht) hm le_rfl).symm⟩

theorem left_floor (hb : B.Monic) (hr : rough y B) (hh : Fit m t l) :
    𝓺^l ≤ leftPrice m t * ((leftPool B m t l).card + B.natDegree * 𝓺^(l-y)) := by
  have he := card_filter_add_card_filter_not (s := sample m t l primes) (IsCoprime B)
  have hn := nonunit_bound hb hr (sample_sub hh residual_primes)
  refine (left_density hh).trans (Nat.mul_le_mul_left _ ?_)
  exact he.ge.trans (Nat.add_le_add_left hn _)

theorem absorb_errors {N b : ℕ} (hU : 2 ≤ U) (hl : 3*U ≤ l) (hy : 3*U ≤ y)
    (hb : b ≤ 𝓺^U) (ha : A ≤ 𝓺^U) (hn : 𝓺^l ≤ A*(N + b*𝓺^(l-y))) :
    (𝓺:ℝ)^(l+f) ≤ 3*A*(N*(𝓺:ℝ)^f - (𝓺:ℝ)^(l+f-3*U):ℝ) := by
  have hp : (A:ℝ) ≤ (𝓺:ℝ)^U := by exact_mod_cast ha
  have hq : (b:ℝ) ≤ (𝓺:ℝ)^U := by exact_mod_cast hb
  have he : (𝓺:ℝ)^l ≤ A * (N + b*(𝓺:ℝ)^(l-y):ℝ) := by exact_mod_cast hn
  have he' := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (𝓺:ℝ)^f)
  have he₁ : 3*((A:ℝ)*b*(𝓺:ℝ)^(l-y)*(𝓺:ℝ)^f) ≤ (𝓺:ℝ)^(l+f) := by
    calc
      _ ≤ (𝓺:ℝ)*(((𝓺:ℝ)^U)*(𝓺:ℝ)^U*(𝓺:ℝ)^(l-y)*(𝓺:ℝ)^f) := by gcongr; exact order_ge_real
      _ = (𝓺:ℝ)^(1+(U+U+(l-y)+f)) := by rw [pow_add _ 1,pow_one]; simp only [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have he₂ : 3*((A:ℝ)*(𝓺:ℝ)^(l+f-3*U)) ≤ (𝓺:ℝ)^(l+f) := by
    calc
      _ ≤ (𝓺:ℝ)*((𝓺:ℝ)^U*(𝓺:ℝ)^(l+f-3*U)) := by gcongr; exact order_ge_real
      _ = (𝓺:ℝ)^(1+(U+(l+f-3*U))) := by rw [pow_add _ 1,pow_one,pow_add]
      _ ≤ _ := pow_le_pow_right₀ order_gt_one_real.le (by omega)
  rw [← pow_add] at he'
  linarith only [he',he₁,he₂]

end Windows

end
end OddGoldbach

end FFLeftPool

section FFGrowing

/-!
Uniform polynomial losses against a linear exponent.
A divisor cutoff is chosen explicitly in terms of the
allowed ratio of the degree to U.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Filter Topology Critical Windows

theorem div_to_top (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => n/a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop (b*a)).mono fun n hn => (Nat.le_div_iff_mul_le ha).mpr hn

theorem exp_eventually (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n^k ≤ 𝓺^n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    order_gt_one_real).const_mul (C:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change (C:ℝ) * (n^k/(𝓺:ℝ)^n) < 1 at hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact_mod_cast hn.le

theorem exp_uniform (A C k : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ n ≤ A*U, C*n^k ≤ 𝓺^U := by
  filter_upwards [exp_eventually (C*A^k) k] with U h n hn
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn k)) ?_
  rwa [mul_pow,← mul_assoc]

theorem div_uniform (A : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ n ≤ A*U, divisorLoss (4*A) n ≤ 𝓺^U := by
  have hh : Tendsto (fun U : ℕ => U/2) atTop atTop := div_to_top 2 (by decide)
  filter_upwards [eventually_ge_atTop 2,hh.eventually
    (exp_uniform (3*A+1) 1 (𝓺^(4*A+1)))] with U hu hp n hn
  have ha : n+1 ≤ (3*A+1)*(U/2) := by
    rw [add_mul,one_mul,mul_comm 3 A,mul_assoc]
    have hm := Nat.mul_le_mul_left A (show U ≤ 3*(U/2) by omega)
    omega
  have hb : n/(4*A+1) ≤ U/2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 4*A+1)).mpr
    rw [mul_add,mul_one,← mul_assoc,mul_comm _ A]
    have hm := Nat.mul_le_mul_left A (show U ≤ (U/2).succ*4 by omega)
    omega
  have he := hp (n+1) ha
  rw [one_mul] at he
  unfold divisorLoss
  refine (Nat.mul_le_mul he ((Nat.pow_le_pow_left (show 2 ≤ 𝓺 by have := order_ge; omega) _).trans
    (Nat.pow_le_pow_right order_pos hb))).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

namespace Cost

structure Bill (m n d U : ℕ) : Prop where
  small : n ≤ 𝓺^U
  divs : ∀ k ≤ n, divisorLoss d k ≤ 𝓺^U
  weight : price m^m ≤ 𝓺^U
  left : leftPrice m n ≤ 𝓺^U
  right : price m^m * n^m * (6*n)^m ≤ 𝓺^U

theorem bill_uniform (m A : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ n ≤ A*U, Bill m n (4*A) U := by
  filter_upwards [exp_uniform A 1 1,div_uniform A,exp_uniform A (price m^m) 0,
    exp_uniform A (price m^(m+1)) 1,exp_uniform A (price m^m*6^m) (m+m)] with
      U h₁ h₂ h₃ h₄ h₅ n hn
  refine ⟨by simpa using h₁ n hn,fun k hk => h₂ k (hk.trans hn),
    by simpa using h₃ n hn,by simpa [leftPrice] using h₄ n hn,?_⟩
  refine le_trans (le_of_eq ?_) (h₅ n hn)
  rw [pow_add,mul_pow]
  ring

end Cost

end
end OddGoldbach

end FFGrowing

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFLevelMarks in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFOneLevel

/-!
All constraints for one split are explicit. The unbounded
parameters U and y can be made small fixed multiples of
the ambient degree, after the number of slots is fixed.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows

structure Level (B M : Poly) (w z j m t t' U y d : ℕ) : Prop where
  base : B.Monic
  sqfree : Squarefree B
  modulus : M.Monic
  rough : OddGoldbach.rough y B
  split : Split w z j M.natDegree U
  left : Fit m t (B.natDegree+w)
  right : Fit m t' (B.natDegree+z)
  room : Margin m t' B.natDegree z (top U) (cut U+M.natDegree) U (save U) y
  lower : M.natDegree < t
  small : B.natDegree ≤ 𝓺^U
  divs : (monicDivs B).card ≤ 𝓺^U
  weight : price m^m ≤ 𝓺^U
  leftCost : leftPrice m t ≤ 𝓺^U
  digits : size z U ≤ 𝓺^U
  divisor : divisorLoss d (2*size z U) ≤ 𝓺^U
  digits' : (w+slip U)/𝓹+1 ≤ 𝓺^U

variable {B M K v : Poly} {w z j m t t' U y d : ℕ}

theorem Level.plan (p : Level B M w z j m t t' U y d)
    (hk : monicAt (B.natDegree+w+(B.natDegree+z)) K) (hc : cartier (polar B*K) = 0) :
    Plan B M K w z j (slip U) (B.natDegree+z-top U) (cut U) (size z U)
      (fun Y => rightUnit B m t' (B.natDegree+z) Y - 1) ((price m:ℝ)^m) ((𝓺:ℝ)^(z-save U)) := by
  obtain ⟨h₁,h₂,_,h₃,h₄,h₅,h₆,h₇⟩ := p.split.order (b := B.natDegree)
  have hy := p.room.residue
  refine ⟨p.base,p.sqfree,p.modulus,rough_small p.rough p.modulus (by omega),hk,hc,
    by omega,h₁,by omega,?_,h₇,by omega,h₃,h₄,by positivity,?_⟩
  · exact fun D hm hd => (rough_small p.rough hm (by omega)).symm
  · intro Y _
    have hp : 1 ≤ (price m:ℝ)^m := one_le_pow₀ (by unfold price; push_cast; linarith)
    obtain ⟨ha,hb⟩ := right_unit_bounds (B := B) p.right Y
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Level.floor (p : Level B M w z j m t t' U y d)
    (hk : monicAt (B.natDegree+w+(B.natDegree+z)) K) (hc : cartier (polar B*K) = 0)
    (hv : v ∈ vectors B.natDegree) (hd : dual B 0 v) :
    (𝓺:ℝ)^(B.natDegree+w+freeLen w z j M.natDegree) ≤
      3*leftPrice m t * totalWeight B v M K z j (slip U) (B.natDegree+z-top U)
        (cut U) (fun Y => rightUnit B m t' (B.natDegree+z) Y - 1) ((𝓺:ℝ)^(z-save U))
        (leftPool B m t (B.natDegree+w)) := by
  have h₀ := p.split.pos
  have h₁ := p.split.head
  have h₂ := p.split.high
  have h₃ := p.split.deep
  have h₄ := p.room.cutoff
  have hz : top U+𝓹*(cut U+M.natDegree)+slip U ≤ z :=
    (p.split.order (b := 0)).2.2.2.2.2.1
  have ho := clean_omitted_bound p.base p.sqfree hd p.rough p.right p.room hz
    (by have := Nat.le_mul_of_pos_left M.natDegree char_pos; unfold cut save; omega)
  let J := cleanOmitted B v m t' z (top U) (cut U+M.natDegree) (slip U) (save U)
  have hm₀ := Nat.le_mul_of_pos_left M.natDegree char_pos
  have hj : J * 𝓺^(5*U) ≤ 𝓺^B.natDegree :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right order_pos
      (show 5*U ≤ save U-(cut U+M.natDegree) by unfold save cut; omega))).trans ho
  refine (absorb_errors h₀ (by omega : 3*U ≤ B.natDegree+w)
    (by unfold save at h₄; omega : 3*U ≤ y) p.small p.leftCost
    (left_floor p.base p.rough p.left)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he := (p.plan hk hc).total hv hd (left_factors p.left p.modulus p.lower)
    (le_rfl : J ≤ J) d
  exact (p.split.combined p.small p.divs hj (by exact_mod_cast p.digits)
    (by positivity) (by exact_mod_cast p.weight)
    (by exact_mod_cast p.divisor) (by exact_mod_cast p.digits') _).trans he

end Cost

end
end OddGoldbach

end FFOneLevel

section FFMarks

/-!
A product may be counted at several different splits.
Every split marks a rough monic divisor. Counting submultisets
of the large factors bounds the total multiplicity.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical UniqueFactorizationMonoid

def marked (a l : ℕ) (G : Poly) :=
  (monicDivs G).filter fun X => X.natDegree = l ∧ rough a X

def markCount (a l : ℕ) (T : Finset Poly) : ℕ :=
  ∑ G ∈ T, (marked a l G).card

variable {a l n : ℕ} {T S : Finset Poly} {G : Poly}

theorem mem_marked (hg : G ≠ 0) {X : Poly} :
    X ∈ marked a l G ↔ X.Monic ∧ X ∣ G ∧ X.natDegree = l ∧ rough a X := by
  rw [marked,mem_filter,mem_monicDivs hg,and_assoc]

theorem rough_divisors (hg : G ≠ 0) (hs : ∀ X ∈ S, X.Monic ∧ X ∣ G ∧ rough a X) :
    S.card ≤ 2^(G.natDegree/(a+1)) := by
  have hi : Set.InjOn (fun X : Poly => normalizedFactors X) ↑S := by
    intro X hx Y hy he
    exact (monic_factorization (hs X hx).1).symm.trans
      ((congrArg Multiset.prod he).trans (monic_factorization (hs Y hy).1))
  have hm : Set.MapsTo (fun X : Poly => normalizedFactors X) ↑S ↑(largePart a G).powerset.toFinset := by
    intro X hx
    obtain ⟨hm,hd,hr⟩ := hs X hx
    have h : normalizedFactors X ≤ normalizedFactors G :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hg).mp hd
    have e : largePart a X = normalizedFactors X := by
      apply Multiset.filter_eq_self.mpr
      intro P hp
      obtain ⟨hpm,hpi,hpd⟩ := (mem_factors hm.ne_zero).mp (Multiset.mem_toFinset.mpr hp)
      exact lt_of_not_ge fun hl => hr P (mem_primeSet.mpr ⟨hpm,hpi,hl⟩) hpd
    exact Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
      (e.ge.trans (show largePart a X ≤ largePart a G from Multiset.filter_le_filter _ h)))
  refine (card_le_card_of_injOn _ hm hi).trans ((Multiset.toFinset_card_le _).trans ?_)
  rw [Multiset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) (large_size a hg)

theorem mark_budget (a : ℕ) (ht : T ⊆ monics n) {L : Finset ℕ} (f : ℕ → ℕ)
    (hf : Set.InjOn f ↑L) :
    ∑ j ∈ L, markCount a (f j) T ≤ T.card * 2^(n/(a+1)) := by
  unfold markCount
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => 2^(n/(a+1))) ?_).trans_eq (by rw [sum_const,smul_eq_mul])
  intro G hg
  obtain ⟨hm,he⟩ := mem_monics.mp (ht hg)
  have hd : (L : Set ℕ).PairwiseDisjoint (fun j => marked a (f j) G) := by
    intro i hi j hj hn
    rw [Function.onFun,disjoint_left]
    intro X hx hy
    exact hn (hf hi hj ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1))
  rw [← card_biUnion hd,← he]
  refine rough_divisors hm.ne_zero (a := a) ?_
  intro X hx
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨h₁,h₂,_,h₃⟩ := (mem_marked hm.ne_zero).mp hx
  exact ⟨h₁,h₂,h₃⟩

theorem mark_transpose (a l : ℕ) (ht : T ⊆ monics n)
    (hs : ∀ X ∈ S, monicAt l X ∧ rough a X) :
    (∑ X ∈ S, (T.filter (X ∣ ·)).card) ≤ markCount a l T := by
  have e : ∑ X ∈ S, (T.filter (X ∣ ·)).card =
      ∑ G ∈ T, (S.filter (· ∣ G)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
  rw [e,markCount]
  refine sum_le_sum fun G hG => card_le_card fun X hx => ?_
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨⟨hm,he⟩,hr⟩ := hs X hx
  exact (mem_marked (mem_monics.mp (ht hG)).1.ne_zero).mpr ⟨hm,hd,he,hr⟩

end
end OddGoldbach

end FFMarks

section FFMarkUpper

/-!
Convert a weighted lower bound to a count of marked products.
No product multiplicity is dropped here. It is controlled by
the rough divisor bound only after summing the splits.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

def smoothClass (B M K : Poly) (n j a : ℕ) :=
  (criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).filter
    fun G => IsCoprime B G ∧ smoothAt a G

variable {B M K v X Y : Poly} {a l n j w z t : ℕ}
  {W : Poly → ℝ} {C : ℝ} {T S : Finset Poly}

theorem smooth_sub (B M K : Poly) (n j a : ℕ) :
    smoothClass B M K n j a ⊆ monics n :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem product_member (hn : B.natDegree+w+(B.natDegree+z)=n)
    (hz : j+𝓹*M.natDegree ≤ z) (hx : monicAt (B.natDegree+w) X)
    (hb : IsCoprime B X) (hs : smoothAt a X) (hy : Y ∈ rightChoices B v M K z j X)
    (hc : IsCoprime B Y) (ht : smoothAt a Y) :
    X*Y ∈ smoothClass B M K n j a := by
  obtain ⟨hy,_,hd,he⟩ := mem_filter.mp hy
  obtain ⟨hm,hl⟩ := mem_monics.mp hy
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_monics.mpr ⟨hx.1.mul hm,?_⟩,?_,he⟩,
    hb.mul_right hc,hs.mul ht⟩
  · rw [natDegree_mul hx.1.ne_zero hm.ne_zero,hx.2,hl,hn]
  · have hd' : X.natDegree + (B.natDegree+(z-j-𝓹*M.natDegree)) = n-j-𝓹*M.natDegree := by
      rw [hx.2]
      omega
    rw [hd'] at hd
    exact hd

theorem row_bound (hx : X.Monic) (hc : 0 ≤ C) (hw : ∀ Y, W Y ≤ C)
    (ht : ∀ Y ∈ S, W Y ≠ 0 → X*Y ∈ T) :
    ∑ Y ∈ S, (1+(W Y - 1)) ≤ ((T.filter (X ∣ ·)).card:ℝ) * C := by
  have hi : Set.InjOn (fun Y => X*Y) ↑(S.filter fun Y => W Y ≠ 0) :=
    fun _ _ _ _ he => mul_left_cancel₀ hx.ne_zero he
  have hm : Set.MapsTo (fun Y => X*Y) ↑(S.filter fun Y => W Y ≠ 0) ↑(T.filter (X ∣ ·)) := by
    intro Y hy
    obtain ⟨hY,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨ht Y hY h,dvd_mul_right _ _⟩
  have he : ∑ Y ∈ S, (1+(W Y - 1)) = ∑ Y ∈ S.filter (fun Y => W Y ≠ 0), W Y := by
    rw [sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    by_cases h : W Y = 0 <;> simp [h]
  rw [he]
  refine (sum_le_sum (g := fun _ => C) (fun Y _ => hw Y)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card_of_injOn _ hm hi) hc

theorem rows_bound (B : Poly) {U : Finset Poly}
    (hu : U ⊆ vectors B.natDegree) (ht : T ⊆ monics n)
    (hs : ∀ X ∈ S, monicAt l X ∧ rough a X ∧ IsCoprime B X)
    (hc : 0 ≤ C) (hw : ∀ Y, W Y ≤ C)
    (R : Poly → Poly → Finset Poly)
    (hf : ∀ u ∈ U, ∀ X ∈ leftSlice B u S, ∀ Y ∈ R u X, W Y ≠ 0 → X*Y ∈ T) :
    (∑ u ∈ U, ∑ X ∈ leftSlice B u S, ∑ Y ∈ R u X, (1+(W Y - 1))) ≤
      (markCount a l T:ℝ)*C := by
  have hd : (U : Set Poly).PairwiseDisjoint fun u => leftSlice B u S := by
    intro i hi k hk hn
    rw [Function.onFun,disjoint_left]
    intro Y hy hy'
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact hn (parameter_unique (hs Y hy).2.2 (hu hi) (hu hk) h (mem_filter.mp hy').2)
  have sub : (U.biUnion fun u => leftSlice B u S) ⊆ S :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  have hmark := mark_transpose a l ht (S := U.biUnion fun u => leftSlice B u S)
    fun X hx => ⟨(hs X (sub hx)).1,(hs X (sub hx)).2.1⟩
  refine (sum_le_sum fun u hu' => sum_le_sum fun X hx => row_bound
    (hs X (mem_filter.mp hx).1).1.1 hc hw (hf u hu' X hx)).trans ?_
  change (∑ u ∈ U, ∑ X ∈ leftSlice B u S, ((T.filter (X ∣ ·)).card:ℝ)*C) ≤ _
  rw [← sum_biUnion hd,← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmark) hc

end
end OddGoldbach

end FFMarkUpper

section FFLevelMarks

/-!
A single level makes a contribution comparable to the full
critical class divided by its left degree. All constants are
independent of the least prime degree in B.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section


theorem smoothAt.mono {a b : ℕ} {G : Poly} (hs : smoothAt a G) (hl : a ≤ b) :
    smoothAt b G := fun P hp hi hd => (hs P hp hi hd).trans hl

namespace Cost
open Critical Windows

variable {B M K : Poly} {w z j m t t' U y d a l n : ℕ}

def markedPrice (m : ℕ) := 3*price m^(m+1)*price m^m

theorem Level.mark (p : Level B M w z j m t t' U y d)
    (hn : B.natDegree+w+(B.natDegree+z)=n)
    (hk : monicAt n K) (hc : cartier (polar B*K) = 0)
    (hx : cap m t ≤ a) (hy : cap m t' ≤ a) (hl : l < t) :
    𝓺^(B.natDegree+w+freeLen w z j M.natDegree) ≤
      markedPrice m * t * markCount l (B.natDegree+w) (smoothClass B M K n j a) := by
  obtain ⟨v,hv,hd⟩ := dual_center p.base p.sqfree
  have h := p.floor (hn.symm ▸ hk) hc hv hd
  let S := leftPool B m t (B.natDegree+w)
  let V := rightUnit B m t' (B.natDegree+z)
  let A := retained B v z (slip U) (B.natDegree+z-top U) (cut U+M.natDegree)
    (fun Y => V Y - 1) ((𝓺:ℝ)^(z-save U))
  let T := smoothClass B M K n j a
  have hS (X) (hX : X ∈ S) :
      monicAt (B.natDegree+w) X ∧ OddGoldbach.rough l X ∧ IsCoprime B X := by
    obtain ⟨hs,hb⟩ := mem_filter.mp hX
    exact ⟨(sample_property p.left residual_primes hs).1,sample_rough p.left hs hl,hb⟩
  have ht : T ⊆ monics n := smooth_sub _ _ _ _ _ _
  have ha (Y) : V Y ≤ (price m:ℝ)^m := (right_unit_bounds p.right Y).2
  have hmem (u) (_ : u ∈ A) (X) (hx' : X ∈ leftSlice B u S) (Y)
      (hy' : Y ∈ rightChoices B (v-u) M K z j X) (hyn : V Y ≠ 0) : X*Y ∈ T := by
    obtain ⟨hx'',_⟩ := mem_filter.mp hx'
    obtain ⟨hs,hb⟩ := mem_filter.mp hx''
    obtain ⟨hm,hp⟩ := sample_property p.left residual_primes hs
    obtain ⟨hY,hc'⟩ := right_unit_mem hyn
    have hq := (sample_property p.right residual_monics hY).2
    have hh := (p.split.order (b := 0)).1
    exact product_member hn (by omega) hm hb (hp.mono hx) hy' hc' (hq.mono hy)
  have hu := rows_bound B (U := A) (filter_subset _ _) ht hS
    (by positivity : (0:ℝ) ≤ (price m:ℝ)^m) ha
    (fun u X => rightChoices B (v-u) M K z j X) hmem
  have hle := h.trans (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 3*leftPrice m t))
  suffices (𝓺:ℝ)^(B.natDegree+w+freeLen w z j M.natDegree) ≤
      markedPrice m * (t:ℝ) * markCount l (B.natDegree+w) T by exact_mod_cast this
  refine hle.trans_eq ?_
  unfold leftPrice markedPrice
  push_cast
  ring

end Cost

end
end OddGoldbach

end FFLevelMarks

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFMarginalCount

/-!
Summing an integer interval of admissible degrees.
The multiplicity price depends on the minimum size of a
left factor, independently of the sieve on the denominator.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows

def rightExcess (d U i : ℕ) := d/𝓹+200*U+i
def leftExcess (d U i : ℕ) := d-rightExcess d U i

variable {B M K : Poly} {n d j m t t' U y a l i k : ℕ}

theorem split_of_index (hU : 𝓹 ≤ U) (hd : 30000*(𝓹*(𝓹*U)) ≤ d)
    (hj : j+𝓹*M.natDegree ≤ U) (hi : i < U) :
    Split (leftExcess d U i) (rightExcess d U i) j M.natDegree U ∧
      leftExcess d U i + rightExcess d U i = d ∧
      d/𝓹 ≤ leftExcess d U i ∧ d/𝓹 ≤ rightExcess d U i := by
  have hbig : 30000*(𝓹*U) ≤ d/𝓹 := by
    apply char_floor
    rw [mul_left_comm]
    exact hd
  have hp := char_ge
  have hu := scaled U
  have hlo := (scaled (d/𝓹)).trans (char_div d).1
  have he : leftExcess d U i + rightExcess d U i = d := by
    unfold leftExcess
    exact Nat.sub_add_cancel (by unfold rightExcess; omega)
  refine ⟨⟨by omega,hU,?_,?_,hj,?_,?_⟩,he,?_⟩
  · unfold rightExcess; omega
  · unfold rightExcess; omega
  · rw [he]
    unfold rightExcess
    omega
  · unfold rightExcess at he ⊢
    omega
  · unfold rightExcess at he ⊢
    omega

theorem full_class_count (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hn : 2*B.natDegree+d=n) (hj : j+𝓹*M.natDegree ≤ d)
    (hk : monicAt n K) (hc : cartier (polar B*K) = 0) :
    (criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card =
      𝓺^(B.natDegree+(d-j-𝓹*M.natDegree)-(d-j-𝓹*M.natDegree)/𝓹) := by
  rw [show n-j-𝓹*M.natDegree=2*B.natDegree+(d-j-𝓹*M.natDegree) by omega]
  exact critical_class_size hb hs hk hc hm.ne_zero (by rw [natDegree_pow]; omega)

theorem marginal_count (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hn : 2*B.natDegree+d=n) (hj : j+𝓹*M.natDegree ≤ U)
    (hk : monicAt n K) (hc : cartier (polar B*K) = 0)
    (hU : 𝓹 ≤ U) (hd : 30000*(𝓹*(𝓹*U)) ≤ d)
    (hlevel : ∀ i < U, ∃ t t',
      Level B M (leftExcess d U i) (rightExcess d U i) j m t t' U y k ∧
        cap m t ≤ a ∧ cap m t' ≤ a ∧ l < t ∧ t ≤ n) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      markedPrice m*n*((smoothClass B M K n j a).card*2^(n/(l+1))) := by
  let T := smoothClass B M K n j a
  let f (i : ℕ) := B.natDegree+leftExcess d U i
  have hf : Set.InjOn f ↑(range U) := by
    intro i hi i' hi' he
    have hi₁ := mem_range.mp hi
    have hi₂ := mem_range.mp hi'
    have hx := (split_of_index hU hd hj hi₁).2.1
    have hx' := (split_of_index hU hd hj hi₂).2.1
    unfold f at he
    unfold rightExcess at hx hx'
    omega
  have hp (i) (hi : i ∈ range U) :
      (criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
        markedPrice m*n*markCount l (f i) T := by
    obtain ⟨t,t',p,ha,ha',hl,ht⟩ := hlevel i (mem_range.mp hi)
    obtain ⟨h,he,_,_⟩ := split_of_index hU hd hj (mem_range.mp hi)
    have hp := p.mark (by omega : B.natDegree+leftExcess d U i+
      (B.natDegree+rightExcess d U i)=n) hk hc ha ha' hl
    refine le_trans ?_ (Nat.mul_le_mul_right (markCount l (f i) T) (Nat.mul_le_mul_left _ ht))
    have hu := scaled U
    have hp₀ := scaled (𝓹*U)
    rw [full_class_count hb hs hm hn (by omega) hk hc]
    have hh := h.main.2
    refine le_trans (le_of_eq ?_) hp
    exact congrArg (fun e : ℕ => 𝓺^e) (by rw [he] at hh; have := Nat.div_le_self (d-j-𝓹*M.natDegree) 𝓹; omega)
  have h := sum_le_sum hp
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (mark_budget l (smooth_sub _ _ _ _ _ _) f hf))

end Cost

end
end OddGoldbach

end FFMarginalCount

section FFBuildLevel

/-!
Check the level hypotheses inside each box. The ambient degree
n controls the polynomial losses independently of the split.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows

variable {B M : Poly} {w z m t t' j y U d n : ℕ}

theorem build_level (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic)
    (hr : rough y B) (hy : 5000*U ≤ y)
    (hn : 2*B.natDegree+w+z=n)
    (hp : Split w z j M.natDegree U)
    (hl : Fit m t (B.natDegree+w)) (ht : Fit m t' (B.natDegree+z))
    (h₁ : U < t) (h₂ : 1600*(𝓹*U) ≤ t')
    (h₃ : t ≤ n) (h₄ : t' ≤ n) (h₅ : cap m t' ≤ z/20)
    (hq : Bill m n d U) :
    Level B M w z j m t t' U y d := by
  have hU := hp.pos
  have hz := hp.deep
  have ho := hp.high
  have hi := hp.head
  have hn' : B.natDegree ≤ n := by omega
  have hr₀ := hp.room
  have hpu := scaled U
  have hpi := Nat.le_mul_of_pos_left M.natDegree char_pos
  have hsz := (scaled (size z U)).trans (size_cost z U hp.large).2
  have hsw := (scaled (size w U)).trans (size_cost w U hp.large).2
  have hs₁ : size z U ≤ n := by omega
  have hs₂ : 2*size z U ≤ n := by omega
  have hs₃ : size w U ≤ n := by omega
  have hd : (monicDivs B).card ≤ 𝓺^U :=
    (divisor_count d n B hb.ne_zero hn' _ (fun _ hg => (mem_monicDivs hb.ne_zero).mp hg)).trans
      (hq.divs n le_rfl)
  refine ⟨hb,hs,hm,hr,hp,hl,ht,?_,by omega,hn'.trans hq.small,hd,hq.weight,?_,
    hs₁.trans hq.small,hq.divs _ hs₂,hs₃.trans hq.small⟩
  · refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · rw [cut_degree]; omega
    · rw [cut_degree]
      unfold top save
      omega
    · unfold tablePrice
      have hle : 2*B.natDegree+𝓹*(cut U+M.natDegree)+top U+2 ≤ 6*n :=
        by rw [cut_degree]; unfold top; omega
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ _))
        (Nat.pow_le_pow_left hle _)).trans hq.right
    · refine le_trans ?_ hq.left
      rw [leftPrice,pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ (hn'.trans (Nat.le_mul_of_pos_left _ (by unfold price; omega)))
    · unfold save; omega
    · unfold cut; omega
  · exact (Nat.mul_le_mul_left _ h₃).trans hq.left

theorem cap_mul (m t : ℕ) :
    m * cap m t ≤ 2*(blockSize m*t) := by
  have hlo : m*(4*(m+1)) ≤ ∑ i : Fin m, step i := by
    have h := sum_le_sum (s := univ) (f := fun _ : Fin m => 4*(m+1)) (g := step)
      (fun i _ => Nat.le_add_right _ _)
    simpa [sum_const] using h
  have he : m * (6*(m+1)) ≤ 2*blockSize m := by
    unfold blockSize
    nlinarith
  rw [cap,← mul_assoc m _ t,← mul_assoc 2]
  exact Nat.mul_le_mul_right _ he

theorem fit_cap {h : ℕ} (hh : Fit m t h) (hp : 0 < m) (hl : 2*h ≤ m*n) : cap m t ≤ n :=
  Nat.le_of_mul_le_mul_left ((cap_mul m t).trans
    ((Nat.mul_le_mul_left _ hh.floor).trans hl)) hp

end Cost

end
end OddGoldbach

end FFBuildLevel

section FFScale

/-!
Uniform selection of all degree profiles. C is an upper
bound on each of the two ratios n / d and n / a, where a
is the smooth cutoff. In particular C need not involve y.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows

def arity (C : ℕ) := 120*𝓹*C

def markSize (m d : ℕ) := (d/𝓹)/blockSize m

def marginalPrice (C : ℕ) :=
  markedPrice (arity C) * 2^(2*𝓹*C*blockSize (arity C))

variable {C d h n y U k j a i m : ℕ} {B M : Poly}

theorem block_pos (m : ℕ) : 0 < blockSize m := by unfold blockSize; omega

theorem degree_cap (hc : 0 < C) (ha : n ≤ C*a)
    (hd : d/𝓹 ≤ h) (hh : h ≤ n)
    (hn' : 1600*(𝓹*U) ≤ markSize (arity C) d)
    (hs : blockSize (arity C)^2 ≤ d/𝓹) :
    ∃ t, Fit (arity C) t h ∧ cap (arity C) t ≤ a ∧
      markSize (arity C) d ≤ t ∧ t ≤ n ∧ 1600*(𝓹*U) ≤ t := by
  have hf := fit (arity C) h (hs.trans hd)
  have ht : markSize (arity C) d ≤ h/blockSize (arity C) := Nat.div_le_div_right hd
  have hl : 2*h ≤ arity C*a := by
    have := Nat.mul_le_mul_right (C*a) char_ge
    rw [arity,mul_assoc,mul_assoc]
    omega
  exact ⟨_,hf,fit_cap hf (by unfold arity; have := char_pos; positivity) hl,ht,(Nat.div_le_self _ _).trans hh,
    hn'.trans ht⟩

theorem mult_budget (hn : n ≤ C*d) (hl : 0 < markSize m d) :
    n/(markSize m d-1+1) ≤ 2*𝓹*C*blockSize m := by
  have hp := block_pos m
  have he : d/𝓹 < (markSize m d+1)*blockSize m :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have ht : d ≤ 2*𝓹*blockSize m * markSize m d := by
    rw [add_mul,one_mul] at he
    have h₁ : blockSize m ≤ markSize m d * blockSize m := Nat.le_mul_of_pos_left _ hl
    have he' : d/𝓹+1 ≤ 2*(markSize m d * blockSize m) := by omega
    have h₂ := Nat.mul_le_mul_left 𝓹 he'
    have h₃ := (char_div d).2
    rw [mul_add,mul_one] at h₂
    exact (h₃.le.trans h₂).trans_eq (by ring)
  rw [Nat.sub_add_cancel hl]
  exact Nat.div_le_of_le_mul (hn.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring)))

theorem find_level (hc : 0 < C) (hn : n ≤ C*d) (ha : n ≤ C*a)
    (hd : 30000*(𝓹*(𝓹*U)) ≤ d) (hu : 𝓹 ≤ U) (hy : 5000*U ≤ y) (hj : j+𝓹*M.natDegree ≤ U)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hn' : 2*B.natDegree+d=n) (hmin : 1600*(𝓹*U) ≤ markSize (arity C) d)
    (hbox : blockSize (arity C)^2 ≤ d/𝓹) (hq : Bill (arity C) n k U)
    (hi : i < U) :
    ∃ t t', Level B M (leftExcess d U i) (rightExcess d U i) j (arity C) t t' U y k ∧
      cap (arity C) t ≤ a ∧ cap (arity C) t' ≤ a ∧ markSize (arity C) d-1 < t ∧ t ≤ n := by
  obtain ⟨hp,he,hx,hz⟩ := split_of_index hu hd hj hi
  obtain ⟨t,hl,hl',hl₀,hl₁,hl₂⟩ := degree_cap hc ha
    (by omega : d/𝓹 ≤ B.natDegree+leftExcess d U i) (by omega) hmin hbox
  obtain ⟨t',ht,ht',_,ht₁,ht₂⟩ := degree_cap hc ha
    (by omega : d/𝓹 ≤ B.natDegree+rightExcess d U i) (by omega) hmin hbox
  have hp' := scaled U
  refine ⟨t,t',build_level hb hs hm hr hy (by omega) hp hl ht (by omega) ht₂ hl₁ ht₁ ?_ hq,
    hl',ht',by omega,hl₁⟩
  have hd' : d ≤ 20*𝓹 * (rightExcess d U i/20) := by
    have h₁ : d/𝓹+1 ≤ 20 * (rightExcess d U i/20) := by
      unfold rightExcess
      have := char_ge
      omega
    refine (char_div d).2.le.trans ?_
    exact (show 𝓹*(d/𝓹)+𝓹 = 𝓹*(d/𝓹+1) by ring).le.trans
      ((Nat.mul_le_mul_left _ h₁).trans_eq (by ring))
  have hx' := hn.trans (Nat.mul_le_mul_left C hd')
  apply fit_cap ht (by unfold arity; have := char_pos; positivity)
  have he' : arity C*(rightExcess d U i/20) = 6*(C*(20*𝓹*(rightExcess d U i/20))) := by
    unfold arity
    ring
  rw [he']
  omega

end Cost

end
end OddGoldbach

end FFScale

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalImage

/-!
# 朗斯基映射在有限窗口上的像

设分母 B 平方自由且首一，次数为 b。把长度 b+d+1 的窗口送到
长度 2b+d 的临界窗口。核只有 B 乘特征次幂，故每个非空纤维都具有
𝓺^(⌊d/𝓹⌋+1) 个原像。与临界窗口的精确计数比较即可证明满射，
无须在扩域上逐项作部分分式积分。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B g Z : Poly} {d n : ℕ}

/-- 朗斯基映射在第二个变量上保持减法。 -/
theorem wronskian_sub (B x y : Poly) :
    wronskian B (x-y) = wronskian B x - wronskian B y := by
  unfold wronskian Polynomial.wronskian
  rw [derivative_sub]
  ring

/-- 一次求导至少降低一个次数。 -/
theorem product_derivative_short {f : Poly} (hf : f ≠ 0)
    (hg : g ≠ 0) (hn : f.natDegree+g.natDegree ≤ n) :
    f*derivative g ∈ vectors n := by
  have h : derivative g ∈ vectors g.natDegree :=
    mem_vectors.mpr ((degree_derivative_lt hg).trans_le (degree_eq_natDegree hg).le)
  have h' := mem_vectors.mp ((vector_mul hf).mpr h)
  exact mem_vectors.mpr (h'.trans_le (by exact_mod_cast hn))

/-- 输入次数不超过 b+d，输出次数严格小于 2b+d。 -/
theorem wronskian_short (hm : B.Monic) (hg : g ∈ vectors (B.natDegree+d+1)) :
    wronskian B g ∈ vectors (2*B.natDegree+d) := by
  by_cases h0 : g = 0
  · rw [h0,wronskian,Polynomial.wronskian_zero_right,mem_vectors,degree_zero]
    exact WithBot.bot_lt_coe _
  have hlt := mem_vectors.mp hg
  rw [degree_eq_natDegree h0] at hlt
  norm_cast at hlt
  unfold wronskian Polynomial.wronskian
  rw [mul_comm (derivative B)]
  exact vector_sub (product_derivative_short hm.ne_zero h0 (by omega))
    (product_derivative_short h0 hm.ne_zero (by omega))

/-- 平方自由性保证核恰为 B 乘特征次幂。 -/
theorem wronskian_kernel (hm : B.Monic) (hs : Squarefree B) :
    wronskian B g = 0 ↔ ∃ t : Poly, g = B*t^𝓹 := by
  have hw (z : Poly) : wronskian B (B*z) = B^2 * derivative z := by
    simpa only [zero_add,wronskian,Polynomial.wronskian_zero_right] using
      wronskian_translate B 0 z
  refine ⟨fun h => ?_,fun ⟨t,he⟩ => by rw [he,hw,derivative_flat,mul_zero]⟩
  have hc : IsCoprime B (derivative B) := PerfectField.separable_iff_squarefree.mpr hs
  have hd : B ∣ g := by
    apply hc.dvd_of_dvd_mul_left
    unfold wronskian Polynomial.wronskian at h
    rw [← sub_eq_zero.mp h]
    exact dvd_mul_right _ _
  obtain ⟨z,rfl⟩ := hd
  rw [hw,mul_eq_zero,or_iff_right (pow_ne_zero _ hm.ne_zero)] at h
  exact ⟨flatRoot z,by rw [root_contract h]⟩

/-- 核参数的窗口边界。 -/
theorem cube_window (hb : B ≠ 0) (t : Poly) (d : ℕ) :
    B*t^𝓹 ∈ vectors (B.natDegree+d+1) ↔ t ∈ vectors (d/𝓹+1) := by
  rw [add_assoc,vector_mul hb,mem_vectors,mem_vectors]
  by_cases h0 : t = 0
  · simp [h0,char_pos.ne']
  rw [degree_eq_natDegree (pow_ne_zero _ h0),natDegree_pow,degree_eq_natDegree h0]
  norm_cast
  simpa only [Nat.lt_succ_iff,mul_comm 𝓹] using (Nat.le_div_iff_mul_le char_pos (x := t.natDegree) (y := d)).symm

/-- 零值纤维的精确大小。 -/
theorem wronskian_kernel_card (hm : B.Monic) (hs : Squarefree B) (d : ℕ) :
    ((vectors (B.natDegree+d+1)).filter fun g => wronskian B g = 0).card = 𝓺^(d/𝓹+1) := by
  rw [← card_vectors]
  symm
  apply card_bij (fun t _ => B*t^𝓹)
  · intro t ht
    exact mem_filter.mpr ⟨(cube_window hm.ne_zero _ _).mpr ht,
      (wronskian_kernel hm hs).mpr ⟨t,rfl⟩⟩
  · intro x _ y _ he
    exact frobenius_inj Poly 𝓹 (mul_left_cancel₀ hm.ne_zero he)
  · intro g hg
    obtain ⟨hg,hg'⟩ := mem_filter.mp hg
    obtain ⟨t,rfl⟩ := (wronskian_kernel hm hs).mp hg'
    exact ⟨t,(cube_window hm.ne_zero _ _).mp hg,rfl⟩

/-- 所有已出现的值都有同样多的原像。 -/
theorem wronskian_fiber_of_mem (hm : B.Monic) (hs : Squarefree B)
    (ht : Z ∈ (vectors (B.natDegree+d+1)).image (wronskian B)) :
    ((vectors (B.natDegree+d+1)).filter fun g => wronskian B g = Z).card = 𝓺^(d/𝓹+1) :=
  (fiber_eq (fun _ hx _ hy => vector_add hx hy) (fun _ hx _ hy => vector_sub hx hy)
    (wronskian_sub B) (mem_image.mp ht)).trans (wronskian_kernel_card hm hs d)

/-- 朗斯基映射的像是整个临界窗口。 -/
theorem wronskian_image (hm : B.Monic) (hs : Squarefree B) (d : ℕ) :
    (vectors (B.natDegree+d+1)).image (wronskian B) =
      (vectors (2*B.natDegree+d)).filter fun Z => cartier (polar B*Z) = 0 := by
  let S := vectors (B.natDegree+d+1)
  let T := S.image (wronskian B)
  refine eq_of_subset_of_card_le ?_ ?_
  · intro Z hz
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨wronskian_short hm hg,cartier_wronskian B g⟩
  · have he : S.card = T.card * 𝓺^(d/𝓹+1) :=
      (card_eq_sum_card_fiberwise (f := wronskian B) (s := S) (t := T)
        (fun g hg => mem_image_of_mem _ hg)).trans
        (sum_const_nat fun _ ht => wronskian_fiber_of_mem hm hs ht)
    rw [full_cartier_size hm hs d]
    apply le_of_eq
    apply Nat.mul_right_cancel (by positivity : 0 < 𝓺^(d/𝓹+1))
    change 𝓺^(B.natDegree+d-d/𝓹)*𝓺^(d/𝓹+1) = T.card * _
    rw [← he,← pow_add,show B.natDegree+d-d/𝓹+(d/𝓹+1) = B.natDegree+d+1 by have := Nat.div_le_self d 𝓹; omega]
    exact (card_vectors _).symm

/-- 临界条件是惟一障碍。每个相容值有 𝓺^(⌊d/𝓹⌋+1) 个原像。 -/
theorem wronskian_fiber (hm : B.Monic) (hs : Squarefree B)
    (hz : Z ∈ vectors (2*B.natDegree+d)) (hc : cartier (polar B*Z) = 0) :
    ((vectors (B.natDegree+d+1)).filter fun g => wronskian B g = Z).card = 𝓺^(d/𝓹+1) :=
  wronskian_fiber_of_mem hm hs (by rw [wronskian_image hm hs]; exact mem_filter.mpr ⟨hz,hc⟩)

end
end OddGoldbach.Critical

end CriticalImage

section CriticalAffine

/-!
# 固定多项式余数和高位时临界值的均匀分布

这里以任意中心 A 参数化输入，余数模数是 M³。无需假设 A 的首项
在求导后非零。只要给定的临界目标与中心相容，它的原像数就相同。
-/

open Polynomial hiding wronskian
open Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {B M A K : Poly} {h d : ℕ}

/-- 用低次窗口参数化固定余数和高位的输入。 -/
def affineCritical (B M A g : Poly) : Poly := wronskian B (A+M^𝓹*g)

/-- 特征次幂标量对第二变量的求导没有贡献。 -/
theorem affineCritical_expand (B M A g : Poly) :
    affineCritical B M A g = wronskian B A + M^𝓹*wronskian B g := by
  unfold affineCritical wronskian Polynomial.wronskian
  rw [derivative_add,derivative_mul,derivative_flat]
  ring

/-- 一个给定目标的原像数。 -/
theorem affine_fiber (hm : B.Monic) (hs : Squarefree B) (hM : M ≠ 0)
    (hD : Digits (M^𝓹) (2*B.natDegree+d) (K-wronskian B A))
    (hk : cartier (polar B*K) = 0) :
    ((vectors (B.natDegree+d+1)).filter fun g => affineCritical B M A g = K).card =
      𝓺^(d/𝓹+1) := by
  obtain ⟨t,ht,he⟩ := (digits_iff (pow_ne_zero _ hM)).mp hD
  have hkt : K = wronskian B A + M^𝓹*t := by rw [← he,add_sub_cancel]
  rw [hkt,cartier_shift,cartier_wronskian,zero_add,mul_eq_zero,or_iff_left hM] at hk
  refine Eq.trans (congrArg Finset.card ?_) (wronskian_fiber hm hs ht hk)
  ext g
  rw [mem_filter,mem_filter,hkt,affineCritical_expand,add_right_inj,
    mul_right_inj' (pow_ne_zero _ hM)]

/-- 任何固定目标集合的原像数都是同一倍数。 -/
theorem affine_count (hm : B.Monic) (hs : Squarefree B) (hM : M ≠ 0)
    (S : Finset Poly) (hS : ∀ K ∈ S,
      Digits (M^𝓹) (2*B.natDegree+d) (K-wronskian B A) ∧ cartier (polar B*K) = 0) :
    ((vectors (B.natDegree+d+1)).filter fun g => affineCritical B M A g ∈ S).card =
      S.card*𝓺^(d/𝓹+1) := by
  let T := (vectors (B.natDegree+d+1)).filter fun g => affineCritical B M A g ∈ S
  have hmap : Set.MapsTo (affineCritical B M A) ↑T ↑S := fun _ hg => (mem_filter.mp hg).2
  refine (card_eq_sum_card_fiberwise hmap).trans (sum_const_nat ?_)
  intro K hk
  have hh := hS K hk
  refine Eq.trans (congrArg Finset.card ?_) (affine_fiber hm hs hM hh.1 hh.2)
  ext g
  rw [mem_filter,mem_filter,mem_filter]
  exact ⟨fun ⟨⟨h,_⟩,he⟩ => ⟨h,he⟩,fun ⟨h,he⟩ => ⟨⟨h,he.symm ▸ hk⟩,he⟩⟩

/-- 中心本身首一且窗口足够短时，输出正好落在对应的临界类内。 -/
theorem affine_mem (hm : B.Monic) (hM : M ≠ 0)
    (ha : monicAt h (wronskian B A)) (hn : (M^𝓹).natDegree+(2*B.natDegree+d) ≤ h)
    {g : Poly} (hg : g ∈ vectors (B.natDegree+d+1)) :
    affineCritical B M A g ∈ criticalClass B (M^𝓹) (wronskian B A) h (2*B.natDegree+d) := by
  rw [mem_criticalClass ha hn]
  refine ⟨(digits_iff (pow_ne_zero _ hM)).mpr
    ⟨wronskian B g,wronskian_short hm hg,?_⟩,cartier_wronskian B _⟩
  rw [affineCritical_expand,add_sub_cancel_left]

/-- 固定首一中心，上述参数化把均匀输入送到均匀的临界类。
等式两边已清去概率分母。 -/
theorem affine_uniform (hm : B.Monic) (hs : Squarefree B) (hM : M ≠ 0)
    (ha : monicAt h (wronskian B A)) (hn : (M^𝓹).natDegree+(2*B.natDegree+d) ≤ h)
    (P : Poly → Prop) :
    ((vectors (B.natDegree+d+1)).filter fun g => P (affineCritical B M A g)).card =
      ((criticalClass B (M^𝓹) (wronskian B A) h (2*B.natDegree+d)).filter P).card * 𝓺^(d/𝓹+1) := by
  let S := (criticalClass B (M^𝓹) (wronskian B A) h (2*B.natDegree+d)).filter P
  have hS : ∀ K ∈ S,
      Digits (M^𝓹) (2*B.natDegree+d) (K-wronskian B A) ∧ cartier (polar B*K) = 0 :=
    fun _ hk => (mem_criticalClass ha hn).mp (mem_filter.mp hk).1
  refine Eq.trans (congrArg Finset.card ?_) (affine_count hm hs hM S hS)
  ext g
  rw [mem_filter,mem_filter,mem_filter]
  exact ⟨fun ⟨hg,hp⟩ => ⟨hg,affine_mem hm hM ha hn hg,hp⟩,fun ⟨hg,_,hp⟩ => ⟨hg,hp⟩⟩

end
end OddGoldbach.Critical

end CriticalAffine

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFBoxMeasure in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFMarginal

/-!
Ternary marginal with prescribed jets. The cost constant depends
only on the aspect ratios through C. The large-degree threshold
may also depend on the roughness ratio through A. The free
parameter U may be taken proportional to the roughness cutoff.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Cost
open Critical Windows Filter

def baseLength (C : ℕ) := 30000*𝓹*𝓹 * blockSize (arity C)

structure Scope (C A n d j i y a U : ℕ) : Prop where
  total : n ≤ A*U
  aspect : n ≤ C*d
  smooth : n ≤ C*a
  head : j+𝓹*i ≤ U
  room : baseLength C * U ≤ d
  cutoff : 5000*U ≤ y

variable {B K M : Poly} {U C A n d a j i y : ℕ}

theorem scale_budgets (hx : baseLength C * U ≤ d) (hbox : blockSize (arity C) ≤ U) :
    30000*(𝓹*(𝓹*U)) ≤ d ∧ 1600*(𝓹*U) ≤ markSize (arity C) d ∧
    blockSize (arity C)^2 ≤ d/𝓹 := by
  let m := arity C
  let b := blockSize m
  have hb : 0 < b := block_pos _
  have h₁ : 30000*(𝓹*(𝓹*U))*b ≤ d :=
    (show 30000*(𝓹*(𝓹*U))*b = baseLength C*U by unfold b m baseLength; ring).le.trans hx
  have h₂ : 30000*(𝓹*U)*b ≤ d/𝓹 :=
    char_floor ((show 𝓹*(30000*(𝓹*U)*b) = 30000*(𝓹*(𝓹*U))*b by ring).le.trans h₁)
  refine ⟨(Nat.le_mul_of_pos_right _ hb).trans h₁,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hb).mpr
    exact (Nat.mul_le_mul_right b (by omega)).trans h₂
  · rw [sq]
    have := scaled U
    exact (Nat.mul_le_mul_right b (hbox.trans (by omega))).trans h₂

theorem marginal_explicit (hc : 0 < C) (hU : 𝓹 ≤ U)
    (hbox : blockSize (arity C) ≤ U) (hq : Bill (arity C) n (4*A) U)
    (h : Scope C A n d j M.natDegree y a U) (hn : 2*B.natDegree+d=n)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hk : monicAt n K) (ht : cartier (polar B*K) = 0) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      marginalPrice C*n*(smoothClass B M K n j a).card := by
  obtain ⟨hd,hmin,hb'⟩ := scale_budgets h.room hbox
  have hf := marginal_count (y := y) (k := 4*A) (m := arity C)
    (l := markSize (arity C) d-1) hb hs hm hn h.head hk ht hU hd
    (fun _ hi => find_level hc h.aspect h.smooth hd hU h.cutoff h.head hb hs hm hr hn hmin hb' hq hi)
  have hpu := scaled U
  have hp := char_ge
  have hm' := mult_budget (C := C) (m := arity C) h.aspect (by omega)
  refine hf.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm'))).trans_eq ?_)
  unfold marginalPrice
  ring

def Large (C A U : ℕ) : Prop :=
  𝓹 ≤ U ∧ blockSize (arity C) ≤ U ∧ ∀ n ≤ A*U, Bill (arity C) n (4*A) U

theorem eventually_large (C A : ℕ) : ∀ᶠ U : ℕ in atTop, Large C A U := by
  exact (eventually_ge_atTop _).and ((eventually_ge_atTop _).and (bill_uniform _ _))

theorem marginal (hc : 0 < C) (hU : Large C A U)
    (h : Scope C A n d j M.natDegree y a U) (hn : 2*B.natDegree+d=n)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hk : monicAt n K) (ht : cartier (polar B*K) = 0) :
    U*(criticalClass B (M^𝓹) K n (n-j-𝓹*M.natDegree)).card ≤
      marginalPrice C*n*(smoothClass B M K n j a).card :=
  marginal_explicit hc hU.1 hU.2.1 (hU.2.2 _ h.total) h hn hb hs hm hr hk ht

end Cost

end
end OddGoldbach

end FFMarginal

section FFDifferential

/-!
Fixing the auxiliary prime degree in the appropriate residue
class makes the Wronskian itself monic. This avoids an extra
conditioning on the first nonvanishing coefficient.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {B A M : Poly} {d n j C U y a H : ℕ}

theorem monicAt_mul {i k : ℕ} (hb : monicAt i B) (ha : monicAt k A) :
    monicAt (i+k) (B*A) :=
  ⟨hb.1.mul ha.1,by rw [natDegree_mul hb.1.ne_zero ha.1.ne_zero,hb.2,ha.2]⟩

theorem monicAt_x (d : ℕ) : monicAt d (X^d) := ⟨monic_X_pow _,natDegree_X_pow _⟩

theorem diff_monic (hb : B.Monic) (ha : monicAt (B.natDegree+d+1) A)
    (hd : 𝓹 ∣ d) :
    monicAt (2*B.natDegree+d) (wronskian B A) := by
  have h₀ : monicAt (B.natDegree+d+1) (B*X^(d+1)) := by
    rw [add_assoc]
    exact monicAt_mul ⟨hb,rfl⟩ (monicAt_x _)
  have h₁ := wronskian_short hb (mem_vectors.mpr (diff_degree ha h₀))
  have h₂ : derivative ((X:Poly)^(d+1)) = X^d := by
    have he : (d : 𝓚) = 0 := (CharP.cast_eq_zero_iff 𝓚 𝓹 _).mpr hd
    rw [derivative_X_pow,Nat.cast_add,he,Nat.cast_one,zero_add]
    simp
  have he := wronskian_translate B (A-B*X^(d+1)) (X^(d+1))
  rw [sub_add_cancel,h₂,add_comm] at he
  rw [he]
  exact monicAt_add (monicAt_mul ⟨hb.pow _,natDegree_pow _ _⟩ (monicAt_x _)) (mem_vectors.mp h₁)

def regularSample (B : Poly) (a : ℕ) (F : Poly) : Prop :=
  IsCoprime B F ∧ smoothAt a F

theorem affine_marginal (hc : 0 < C) (hU : Cost.Large C H U)
    (h : Cost.Scope C H n d j M.natDegree y a U)
    (hn : 2*B.natDegree+d=n) (hd : 𝓹 ∣ d)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (ha : monicAt (B.natDegree+d+1) A) :
    U*(vectors (B.natDegree+(d-j-𝓹*M.natDegree)+1)).card ≤
      Cost.marginalPrice C*n*
        ((vectors (B.natDegree+(d-j-𝓹*M.natDegree)+1)).filter fun g =>
          regularSample B a (affineCritical B M A g)).card := by
  have hj : j+𝓹*M.natDegree ≤ d :=
    h.head.trans ((Nat.le_mul_of_pos_left _
      (show 0 < Cost.baseLength C by
        unfold Cost.baseLength
        exact Nat.mul_pos (by have := char_pos; positivity) (Cost.block_pos _))).trans h.room)
  have hk : monicAt n (wronskian B A) := hn ▸ diff_monic hb ha hd
  have hK := cartier_wronskian B A
  have H₀ := Cost.marginal hc hU h hn hb hs hm hr hk hK
  let d' := d-j-𝓹*M.natDegree
  have h₀ : (M^𝓹).natDegree+(2*B.natDegree+d') ≤ n := by
    rw [natDegree_pow]
    unfold d'
    omega
  have h₁ := affine_uniform hb hs hm.ne_zero hk h₀ (regularSample B a)
  have ht : 2*B.natDegree+d' = n-j-𝓹*M.natDegree := by unfold d'; omega
  rw [ht] at h₁
  have ht' : (vectors (B.natDegree+d'+1)).card =
      (criticalClass B (M^𝓹) (wronskian B A) n (n-j-𝓹*M.natDegree)).card * 𝓺^(d'/𝓹+1) := by
    rw [card_vectors,Cost.full_class_count hb hs hm hn hj hk hK,← pow_add]
    exact congrArg (fun k : ℕ => 𝓺^k) (by have := Nat.div_le_self d' 𝓹; unfold d' at *; omega)
  rw [h₁,ht',← mul_assoc,← mul_assoc]
  have he : ((criticalClass B (M^𝓹) (wronskian B A) n (n-j-𝓹*M.natDegree)).filter
      (regularSample B a)) = smoothClass B M (wronskian B A) n j a := by
    ext Y
    simp only [smoothClass,regularSample,mem_filter]
  rw [he]
  exact Nat.mul_le_mul_right _ H₀

end
end OddGoldbach

end FFDifferential

section FFRaySplit

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet OddGoldbach.Crt

variable {E I R f g : Poly} {j : ℕ}

abbrev DoubleRay (E I : Poly) (j : ℕ) :=
  (AdjoinRoot E)ˣ × ((AdjoinRoot I)ˣ × unitsAt (𝓚) j)

def factorUnit {S T : Poly} (h : T ∣ S) : (AdjoinRoot S)ˣ →* (AdjoinRoot T)ˣ :=
  Units.map ((Ideal.Quotient.factor
    (show Ideal.span {S} ≤ Ideal.span {T} from Ideal.span_singleton_le_span_singleton.mpr h)).toMonoidHom)

theorem factor_eval {S T : Poly} (h : T ∣ S) (x : (AdjoinRoot S)ˣ)
    (hx : AdjoinRoot.mk S f = x.val) :
    (factorUnit h x).val = AdjoinRoot.mk T f := by
  change (Ideal.Quotient.factor (show Ideal.span {S} ≤ Ideal.span {T} from
    Ideal.span_singleton_le_span_singleton.mpr h) : AdjoinRoot S →+* AdjoinRoot T) x.val = _
  rw [← hx]
  rfl

def splitRay (E I : Poly) (j : ℕ) : Hayes (E*I) j →* DoubleRay E I j :=
  let p := MonoidHom.fst (AdjoinRoot (E*I))ˣ (unitsAt (𝓚) j)
  ((factorUnit (dvd_mul_right E I)).comp p).prod
    (((factorUnit (dvd_mul_left I E)).comp p).prod (MonoidHom.snd _ _))

theorem glue_residues (hc : IsCoprime E I) (x : AdjoinRoot E) (y : AdjoinRoot I) :
    ∃ T : Poly, AdjoinRoot.mk E T = x ∧ AdjoinRoot.mk I T = y := by
  obtain ⟨a,b,h⟩ := hc
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective y
  refine ⟨b*I*f+a*E*g,AdjoinRoot.mk_eq_mk.mpr ⟨a*(g-f),?_⟩,
    AdjoinRoot.mk_eq_mk.mpr ⟨b*(f-g),?_⟩⟩
  · linear_combination f*h
  · linear_combination g*h

theorem split_onto (hc : IsCoprime E I) (j : ℕ) :
    Function.Surjective (splitRay E I j) := by
  rintro ⟨x,y,z⟩
  obtain ⟨f,hx,hy⟩ := glue_residues hc x.val y.val
  have he := (GoldbachDesk.Hayes.coprimeIffResidueUnit E f).mpr (hx.symm ▸ x.isUnit)
  have hi := (GoldbachDesk.Hayes.coprimeIffResidueUnit I f).mpr (hy.symm ▸ y.isUnit)
  let w := residueUnit (𝓚) f (E*I) (he.mul_left hi).symm
  have hw : AdjoinRoot.mk (E*I) f = w.val := (residueUnit_val _ _ _ _).symm
  refine ⟨(w,z),Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) rfl)⟩
  · exact (factor_eval (dvd_mul_right E I) w hw).trans hx
  · exact (factor_eval (dvd_mul_left I E) w hw).trans hy

theorem split_eval (h : R.Monic ∧ IsCoprime R (E*I)) (j : ℕ) :
    let z := splitRay E I j (mixedRayAt (𝓚) j (E*I) ⟨R,h⟩)
    z.1.val = AdjoinRoot.mk E R ∧ z.2.1.val = AdjoinRoot.mk I R ∧ z.2.2 = high j R := by
  let w := residueUnit (𝓚) R (E*I) h.2
  have hw : AdjoinRoot.mk (E*I) R = w.val := (residueUnit_val _ _ _ _).symm
  exact ⟨factor_eval (dvd_mul_right E I) w hw,factor_eval (dvd_mul_left I E) w hw,
    by rw [high,dite_eq_left h.1]; rfl⟩

end
end OddGoldbach

end FFRaySplit

section FFDigits

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open FqMonicThree.Jet OddGoldbach.Crt

variable {I A : Poly} {j h : ℕ}

abbrev BoxData (I : Poly) (j : ℕ) := AdjoinRoot I × unitsAt (𝓚) j

def digits (I : Poly) (j : ℕ) (A : Poly) : BoxData I j := (AdjoinRoot.mk I A,high j A)

def box (h : ℕ) (u : BoxData I j) : Finset Poly :=
  (monics h).filter fun A => digits I j A = u

theorem mem_box {u : BoxData I j} :
    A ∈ box h u ↔ monicAt h A ∧ digits I j A = u := by
  rw [box,mem_filter,mem_monics]
  rfl

theorem digits_eq {F : Poly} (hf : monicAt h F) (ha : monicAt h A) (hj : j ≤ h) :
    digits I j F = digits I j A ↔ I ∣ F-A ∧ (F-A).degree < ↑(h-j) := by
  rw [digits,digits,Prod.mk.injEq,AdjoinRoot.mk_eq_mk,high_eq hf ha hj,mem_vectors]

theorem box_translate (hi : I.Monic) (hh : j+I.natDegree ≤ h) {u : BoxData I j}
    (ha : A ∈ box h u) (P : Poly → Prop) :
    ((vectors (h-j-I.natDegree)).filter fun g => P (A+I*g)).card =
      ((box h u).filter P).card := by
  obtain ⟨hm,rfl⟩ := mem_box.mp ha
  apply card_bij (fun g _ => A+I*g)
  · intro g hg
    obtain ⟨hg,hp⟩ := mem_filter.mp hg
    have hd := (small_mul_iff hi.ne_zero (by omega : I.natDegree ≤ h-j)).mpr (mem_vectors.mp hg)
    have he := monicAt_add hm (hd.trans_le (by exact_mod_cast Nat.sub_le h j))
    rw [mem_filter,mem_box,digits_eq he hm (by omega),add_sub_cancel_left]
    exact ⟨⟨he,dvd_mul_right _ _,hd⟩,hp⟩
  · intro g _ g' _ he
    exact mul_left_cancel₀ hi.ne_zero (add_left_cancel he)
  · intro F hF
    obtain ⟨hF,hp⟩ := mem_filter.mp hF
    obtain ⟨hf,he⟩ := mem_box.mp hF
    obtain ⟨⟨g,hg⟩,hd⟩ := (digits_eq hf hm (by omega)).mp he
    rw [hg,small_mul_iff hi.ne_zero (by omega)] at hd
    have hfg : A+I*g = F := by rw [← hg,add_sub_cancel]
    exact ⟨g,mem_filter.mpr ⟨mem_vectors.mpr hd,hfg.symm ▸ hp⟩,hfg⟩

theorem digits_card (hi : I.Monic) (j : ℕ) :
    Nat.card (BoxData I j) = 𝓺^(j+I.natDegree) := by
  rw [Nat.card_prod,rc hi,cardinalAt,Nat.card_eq_fintype_card (α := 𝓚),order_card,
    ← pow_add,Nat.add_comm]

theorem box_card (hi : I.Monic) (hh : j+I.natDegree ≤ h) (u : BoxData I j) :
    (box h u).card = 𝓺^(h-j-I.natDegree) := by
  have hb (v : BoxData I j) (hv : (box h v).Nonempty) :
      (box h v).card = 𝓺^(h-j-I.natDegree) := by
    obtain ⟨A,ha⟩ := hv
    simpa only [filter_true,card_vectors] using (box_translate hi hh ha (fun _ => True)).symm
  by_cases hu : (box h u).Nonempty
  · exact hb u hu
  have ht : Finite (BoxData I j) := (Nat.card_pos_iff.mp (by rw [digits_card hi]; positivity)).2
  let _ := Fintype.ofFinite (BoxData I j)
  have hlt : (∑ v : BoxData I j, (box h v).card) < ∑ _ : BoxData I j, 𝓺^(h-j-I.natDegree) := by
    apply sum_lt_sum
    · intro v _
      by_cases hv : (box h v).Nonempty
      · exact (hb v hv).le
      · rw [not_nonempty_iff_eq_empty.mp hv,card_empty]
        exact Nat.zero_le _
    · exact ⟨u,mem_univ _,by rw [not_nonempty_iff_eq_empty.mp hu,card_empty]; positivity⟩
  unfold box at hlt
  rw [sum_card_fiberwise_eq_card_filter, sum_const,card_univ,← Nat.card_eq_fintype_card,
    digits_card hi,smul_eq_mul,← pow_add,show j+I.natDegree+(h-j-I.natDegree) = h by omega] at hlt
  simp [card_monics] at hlt

end
end OddGoldbach

end FFDigits

section FFBoxMeasure

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical

variable {E B I M A : Poly} {a j h y d C H U n : ℕ}

def sampleIn (B : Poly) (a h : ℕ) (u : BoxData I j) : Finset Poly :=
  (box h u).filter fun Y => regularSample B a (wronskian B Y)

theorem box_marginal (hc : 0 < C) (hU : Cost.Large C H U)
    (s : Cost.Scope C H n d j M.natDegree y a U)
    (hn : 2*B.natDegree+d=n) (hd : 𝓹 ∣ d)
    (hb : B.Monic) (hs : Squarefree B) (hm : M.Monic) (hr : rough y B)
    (hh : h = B.natDegree+d+1) (u : BoxData (M^𝓹) j) :
    U*𝓺^(h-j-(M^𝓹).natDegree) ≤ Cost.marginalPrice C*n*(sampleIn B a h u).card := by
  have hj : j+(M^𝓹).natDegree ≤ d := by
    rw [natDegree_pow]
    exact s.head.trans ((Nat.le_mul_of_pos_left _
      (show 0 < Cost.baseLength C by
        unfold Cost.baseLength
        exact Nat.mul_pos (by have := char_pos; positivity) (Cost.block_pos _))).trans s.room)
  have hi : j+(M^𝓹).natDegree ≤ h := by omega
  obtain ⟨Y,hY⟩ := card_pos.mp (show 0 < (box h u).card by rw [box_card (hm.pow _) hi]; positivity)
  have hY' := (mem_box.mp hY).1
  rw [hh] at hY'
  have h0 := affine_marginal hc hU s hn hd hb hs hm hr hY'
  have ht : B.natDegree+(d-j-𝓹*M.natDegree)+1 = h-j-(M^𝓹).natDegree := by
    rw [natDegree_pow] at hj ⊢
    omega
  rw [ht,card_vectors] at h0
  unfold sampleIn
  rw [← box_translate (hm.pow _) hi hY]
  exact h0

def partBox (E : Poly) (u : BoxData I j) (z : AdjoinRoot E) (h : ℕ) : Finset Poly :=
  (box h u).filter fun Y => AdjoinRoot.mk E Y = z

theorem mem_partBox {u : BoxData I j} {z : AdjoinRoot E} :
    A ∈ partBox E u z h ↔ monicAt h A ∧ digits I j A = u ∧ AdjoinRoot.mk E A = z := by
  rw [partBox,mem_filter,mem_box,and_assoc]

theorem partBox_card (he : E.Monic) (hi : I.Monic) (hc : IsCoprime E I)
    (hh : j+I.natDegree+E.natDegree ≤ h) (u : BoxData I j) (z : AdjoinRoot E) :
    (partBox E u z h).card = 𝓺^(h-j-I.natDegree-E.natDegree) := by
  obtain ⟨T,ht,ht'⟩ := glue_residues hc z u.1
  let v : BoxData (E*I) j := (AdjoinRoot.mk (E*I) T,u.2)
  have H : partBox E u z h = box h v := by
    ext Y
    rw [mem_partBox,mem_box,Prod.ext_iff,Prod.ext_iff]
    simp only [digits,v,← ht,← ht',AdjoinRoot.mk_eq_mk]
    have he' : E*I ∣ Y-T ↔ E ∣ Y-T ∧ I ∣ Y-T :=
      ⟨fun hr => ⟨(dvd_mul_right _ _).trans hr,(dvd_mul_left _ _).trans hr⟩,
        fun hr => hc.mul_dvd hr.1 hr.2⟩
    rw [he']
    tauto
  have hd := natDegree_mul he.ne_zero hi.ne_zero
  rw [H,box_card (he.mul hi) (by omega),hd,show h-j-(E.natDegree+I.natDegree) =
    h-j-I.natDegree-E.natDegree by omega]

end
end OddGoldbach

end FFBoxMeasure

end
