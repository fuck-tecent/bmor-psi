import Mathlib.Analysis.Real.Pi.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle011
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle014
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle015
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle016
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle023
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle029
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle030
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle031

section
namespace SmoothPred.L5Box
open Filter Finset L5
open scoped BigOperators Classical
private theorem exp_I_lipschitz_two (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ 2 * |x-y| := by
  by_cases h : |x-y| ≤ 1
  · have he :
        Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
          Complex.exp ((y : ℂ) * Complex.I) *
            (Complex.exp (((x-y : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hn : ‖(((x-y : ℝ) : ℂ) * Complex.I)‖ = |x-y| := by
      rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [he, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← hn]
    exact Complex.norm_exp_sub_one_le (hn.symm ▸ h)
  · refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    linarith

noncomputable def shiftLog (a h : ℕ) := Real.log (1 + 1 / ((a:ℝ)*h))

noncomputable def shiftPhase (v : ℝ) (a h : ℕ) :=
  Complex.exp (((v * shiftLog a h:ℝ):ℂ)*Complex.I)

theorem shift_norm (v : ℝ) (a h : ℕ) : ‖shiftPhase v a h‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem shift_step (v : ℝ) {a h : ℕ} (ha : 0 < a) (hh : 0 < h) :
    ‖shiftPhase v a (h+1) - shiftPhase v a h‖ ≤
      2*|v| *((-shiftLog a (h+1))-(-shiftLog a h)) := by
  have hl : shiftLog a (h+1) ≤ shiftLog a h := by
    unfold shiftLog
    apply Real.log_le_log (by positivity)
    apply add_le_add le_rfl
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ h) (by positivity))
  refine (exp_I_lipschitz_two _ _).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr hl)]
  ring

theorem shift_cost (v : ℝ) (a L R x : ℕ) (hx : 0 < x) (hax : L < R → x ≤ a*(L+1)) :
    cost (shiftPhase v a) L R ≤ 1 + 2*|v|/x := by
  unfold cost
  rw [shift_norm]
  apply add_le_add le_rfl
  have hi : Ioc L (R-1) = Ico (L+1) R := by
    ext h
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [hi]
  by_cases hLR : L < R
  · have ha : 0 < a := Nat.pos_of_mul_pos_right (hx.trans_le (hax hLR))
    refine (sum_le_sum (s:=Ico (L+1) R) (fun h hh =>
      shift_step v ha (show 0 < h by have := (mem_Ico.mp hh).1; omega))).trans ?_
    rw [← mul_sum, sum_Ico_sub (fun h => -shiftLog a h) hLR]
    have hR : 0 ≤ shiftLog a R := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hp : shiftLog a (L+1) ≤ 1 / (x:ℝ) := by
      unfold shiftLog
      refine (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/((a:ℝ)*((L+1:ℕ):ℝ)))).trans ?_
      rw [add_sub_cancel_left]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hax hLR)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [Ico_eq_empty_of_le (by omega),sum_empty]
    positivity

noncomputable def atomRow (δ v : ℝ) (a h : ℕ) :=
  drift δ a h * (mellinPhase v a * shiftPhase v a h)

theorem atomRow_cost (δ v : ℝ) (a L R x Y : ℕ) (hx : 0 < x)
    (hax : L < R → x ≤ a*(L+1)) (hR : R*a ≤ Y) :
    cost (atomRow δ v a) L R ≤ 1 + 4 * Real.pi * |(Y:ℝ)*δ| + 2*|v|/x := by
  have hd (h : ℕ) : ‖drift δ a h‖ = 1 := norm_addPhase _
  have hu (h : ℕ) : ‖atomRow δ v a h‖ = 1 := by
    simp [atomRow,hd,mellinPhase_norm,shift_norm]
  have hstep (h : ℕ) : ‖atomRow δ v a (h+1) - atomRow δ v a h‖ ≤
      ‖drift δ a (h+1) - drift δ a h‖ + ‖shiftPhase v a (h+1) - shiftPhase v a h‖ := by
    rw [show atomRow δ v a (h+1) - atomRow δ v a h =
        (drift δ a (h+1) - drift δ a h)*(mellinPhase v a*shiftPhase v a (h+1)) +
        drift δ a h * mellinPhase v a * (shiftPhase v a (h+1) - shiftPhase v a h) by
          unfold atomRow; ring]
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul,hd,mellinPhase_norm,shift_norm,one_mul,mul_one]
  have h1 := drift_cost δ a L R Y hR
  have h2 := shift_cost v a L R x hx hax
  unfold cost at *
  rw [hu]
  rw [hd] at h1
  rw [shift_norm] at h2
  refine (add_le_add le_rfl (sum_le_sum (fun h _ => hstep h))).trans ?_
  rw [sum_add_distrib]
  linarith

theorem atomPhase_split {m a h : ℕ} (hm : 0 < m) (ha : 0 < a) (hh : 0 < h)
    (hd : m ∣ a*h+1) (v : ℝ) :
    mellinPhase v ((a*h+1)/m) =
      mellinPhase (-v) m * mellinPhase v a * mellinPhase v h * shiftPhase v a h := by
  have hlog : Real.log (((a*h+1)/m:ℕ):ℝ) =
      Real.log a + Real.log h + shiftLog a h - Real.log m := by
    rw [Nat.cast_div hd (by positivity),Real.log_div (by positivity) (by positivity)]
    have he : ((a*h+1:ℕ):ℝ) = ((a:ℝ)*h)*(1+1/((a:ℝ)*h)) := by
      push_cast
      field_simp
    rw [he,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    rfl
  unfold mellinPhase shiftPhase
  rw [hlog,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 DivisorEnvelope
open scoped BigOperators Classical

noncomputable def atomShort {ι : Type*} (m : ι → ℕ) (W : ι → ℂ) (χ : ℕ → ℂ)
    (v : ℝ) (i : ι) := W i * (χ (m i))⁻¹ * mellinPhase (-v) (m i)

noncomputable def atomPeriodic (χ : ℕ → ℂ) (b : ℤ) (r t n : ℕ) :=
  residuePhase b r t n * χ (t*n+1)

noncomputable def atomCell {ι : Type*} (s : Finset ι) (y m : ι → ℕ) (W : ι → ℂ)
    (χ w : ℕ → ℂ) (v α : ℝ) (a h : ℕ) :=
  addPhase (α*a*h) * w h *
    ∑ i ∈ s, if y i ∣ a*h+1 then
      W i * χ ((a*h+1)/m i) * mellinPhase v ((a*h+1)/m i) else 0

theorem atomShort_norm {ι : Type*} (m : ι → ℕ) (W : ι → ℂ) (χ : ℕ → ℂ)
    (v : ℝ) (i : ι) (hi : ‖χ (m i)‖ = 1) : ‖atomShort m W χ v i‖ = ‖W i‖ := by
  simp only [atomShort,norm_mul,norm_inv,hi,inv_one,mul_one,mellinPhase_norm]

theorem atomFold_bound {ι : Type*} (s : Finset ι) (y m : ι → ℕ) (W : ι → ℂ)
    (χ : ℕ → ℂ) (v : ℝ) {j : ℕ} {B : ℝ} (hχ : ∀ i ∈ s, ‖χ (m i)‖ = 1)
    (hW : ∀ d : ℕ, 1 ≤ d → (∑ i ∈ s.filter (fun i => y i = d), ‖W i‖) ≤
      B*(tau j d:ℝ)) (d : ℕ) (hd : 1 ≤ d) :
    ‖foldModulus s y (atomShort m W χ v) d‖ ≤ B*(tau j d:ℝ) := by
  unfold foldModulus
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq (sum_congr rfl ?_)) (hW d hd))
  intro i hi
  exact atomShort_norm m W χ v i (hχ i (mem_filter.mp hi).1)

theorem atom_character {a h m r t : ℕ} (hat : a % r=t)
    (χ : ℕ → ℂ) (hmul : ∀ l k, χ (l*k) = χ l * χ k)
    (hper : ∀ n, χ (n % r)=χ n) (hχ : ‖χ m‖=1) (hd : m ∣ a*h+1) :
    χ ((a*h+1)/m) = (χ m)⁻¹ * χ (t*(h % r)+1) := by
  have hn : χ m ≠ 0 := norm_ne_zero_iff.mp (by rw [hχ]; norm_num)
  have he : χ (t*(h % r)+1) = χ (a*h+1) := by
    rw [← hper (t*(h % r)+1),← hper (a*h+1)]
    congr 1
    rw [Nat.add_mod, Nat.add_mod (a*h), ← hat, Nat.mul_mod_mod, Nat.mod_mul_mod]
  rw [he]
  conv_rhs => arg 2; rw [← Nat.mul_div_cancel' hd,hmul]
  rw [inv_mul_cancel_left₀ hn]

set_option maxHeartbeats 600000 in
theorem atomCell_eq {ι : Type*} (s : Finset ι) (y m : ι → ℕ) (W : ι → ℂ)
    (χ : ℕ → ℂ) (v δ : ℝ) (b : ℤ) (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y Q : ℕ) (η : ℝ) {a h r t : ℕ} (ha : 0 < a) (hh : h ∈ Icc 1 Y)
    (hr : 0 < r) (hat : a % r=t) (hmul : ∀ l k, χ (l*k) = χ l * χ k)
    (hper : ∀ n, χ (n % r)=χ n) (hχ : ∀ i ∈ s, ‖χ (m i)‖=1)
    (hy : ∀ i ∈ s, 0 < y i ∧ y i ≤ Q) (hm : ∀ i ∈ s, m i ∣ y i) :
    atomCell s y m W χ (markedBandCoeff B I T Y η) v ((b:ℝ)/r+δ) a h =
      atomRow δ v a h * cell Q (foldModulus s y (atomShort m W χ v))
        (fun n => atomPeriodic χ b r t (n % r) * markedMellinWeight Y η v B I T n) a h := by
  rw [atomCell,addPhase_major_mul_eq_residue hr hat,mul_right_comm ((b:ℝ)/r) (t:ℝ) (h:ℝ),
    addPhase_rational_mul_eq_residue (m:=h) hr rfl,cell,foldModulus_eq s y _ Q _ hy,
    mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  by_cases hd : y i ∣ a*h+1
  · have hdm := dvd_trans (hm i hi) hd
    have hi0 := Nat.pos_of_dvd_of_pos (hm i hi) (hy i hi).1
    rw [ite_eq_left hd,ite_eq_left hd,atom_character hat χ hmul hper (hχ i hi) hdm,
      atomPhase_split hi0 ha (mem_Icc.mp hh).1 hdm,markedBandCoeff,ite_eq_left hh,
      Complex.ofReal_mul]
    unfold atomRow atomPeriodic atomShort drift markedMellinWeight residuePhase
    ring
  · simp [hd]

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 DivisorEnvelope ArithmeticFunction
open scoped BigOperators Classical

noncomputable def atomPairWeight (c : ℕ → ℂ) (i : ℕ × ℕ) :=
  c i.1 * ((moebius i.2 : ℤ) : ℂ)

theorem atomPair_fiber (M : Finset ℕ) (Z j : ℕ) (c : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ m ∈ M, ‖c m‖ ≤ B) (d : ℕ) (hd : 1 ≤ d) :
    (∑ i ∈ (M ×ˢ roughTruncModuli Z j).filter (fun i => i.1*i.2=d),
      ‖atomPairWeight c i‖) ≤ B*(tau 2 d:ℝ) := by
  let S := (M ×ˢ roughTruncModuli Z j).filter (fun i => i.1*i.2=d)
  have hdiv (i : ℕ × ℕ) (hi : i ∈ S) : i.1 ∈ d.divisors := by
    refine Nat.mem_divisors.mpr ⟨?_,(show 0<d from hd).ne'⟩
    rw [← (mem_filter.mp hi).2]
    exact dvd_mul_right _ _
  have hcard : S.card ≤ d.divisors.card := by
    apply card_le_card_of_injOn Prod.fst (fun i hi => hdiv i hi)
    intro i hi k hk he
    have hi0 := Nat.pos_of_mem_divisors (hdiv i hi)
    apply Prod.ext he
    have hh := (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
    rw [← show k.1 = i.1 from he.symm] at hh
    exact mul_left_cancel₀ (Nat.pos_of_mem_divisors (hdiv k hk)).ne' hh
  refine (sum_le_card_nsmul S _ B ?_).trans ?_
  · intro i hi
    have hmo : ‖((moebius i.2 : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := i.2)
    rw [atomPairWeight,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hmo).trans
      (hc i.1 (mem_product.mp (mem_filter.mp hi).1).1)
  · rw [nsmul_eq_mul,mul_comm,tau_two_card]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hB

theorem atomPair_expand (Z j : ℕ) (c χ : ℕ → ℂ) (v : ℝ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (∑ e ∈ roughTruncModuli Z j, if m*e ∣ n then
      atomPairWeight c (m,e) * χ (n/m) * mellinPhase v (n/m) else 0) =
      if m ∣ n then c m * χ (n/m) * mellinPhase v (n/m) * roughTrunc Z j (n/m) else 0 := by
  by_cases hd : m ∣ n
  · rw [ite_eq_left hd,roughTrunc_eq_sum_moduli,mul_sum]
    apply sum_congr rfl
    intro e _
    have he : m*e ∣ n ↔ e ∣ n/m := by
      conv_lhs => rhs; rw [← Nat.mul_div_cancel' hd]
      exact Nat.mul_dvd_mul_iff_left hm
    simp only [he,atomPairWeight]
    split <;> ring
  · rw [ite_eq_right hd]
    exact sum_eq_zero fun e _ => ite_eq_right (fun h => hd (dvd_trans (dvd_mul_right m e) h))

theorem atomCell_expand (Z j : ℕ) (M : Finset ℕ) (c χ w : ℕ → ℂ) (v α : ℝ) (a h : ℕ)
    (hm : ∀ m ∈ M, 0 < m) :
    atomCell (M ×ˢ roughTruncModuli Z j) (fun i => i.1*i.2) Prod.fst (atomPairWeight c)
      χ w v α a h =
    ∑ m ∈ M, if m ∣ a*h+1 then
      addPhase (α*a*h) * w h * (c m * χ ((a*h+1)/m) * mellinPhase v ((a*h+1)/m) *
        roughTrunc Z j ((a*h+1)/m)) else 0 := by
  rw [atomCell,sum_product,mul_sum]
  apply sum_congr rfl
  intro m hmem
  rw [atomPair_expand Z j c χ v (hm m hmem)]
  split <;> simp

private theorem quo {x X y k : ℕ} (hy : 0 < y) :
    k ∈ Ioc (x / y) (X / y) ↔ y * k ∈ Ioc x X := by
  simp only [mem_Ioc, Nat.div_lt_iff_lt_mul hy, Nat.le_div_iff_mul_le hy, Nat.mul_comm k y]

theorem atom_fixed_reindex {x X a m : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X)
    (ha : 0 < a) (hm : 0 < m) (f w : ℕ → ℂ) (α : ℝ) :
    (∑ n ∈ (Ioc (x/m) (X/m)).filter (fun n => a ∣ m*n - 1),
      f n * (addPhase (α * ((m*n:ℕ):ℝ)) * w ((m*n-1)/a))) =
    addPhase α * ∑ h ∈ Ioc ((x-1)/a) ((X-1)/a), if m ∣ a*h+1 then
      addPhase (α*a*h) * w h * f ((a*h+1)/m) else 0 := by
  rw [← sum_filter,mul_sum]
  have he (n : ℕ) (hn : n ∈ (Ioc (x/m) (X/m)).filter (fun n => a ∣ m*n - 1)) :
      a*((m*n-1)/a)+1 = m*n := by
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have := (mem_Ioc.mp ((quo hm).mp hn)).1
    rw [Nat.mul_div_cancel' hd]
    omega
  refine sum_bij' (fun n _ => (m*n-1)/a) (fun h _ => (a*h+1)/m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp ((quo hm).mp (mem_filter.mp hn).1)
    refine mem_filter.mpr ⟨(quo ha).mpr ?_,?_⟩
    · rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · rw [he n hn]; exact dvd_mul_right _ _
  · intro h hh
    obtain ⟨hh,hd⟩ := mem_filter.mp hh
    obtain ⟨h1,h2⟩ := mem_Ioc.mp ((quo ha).mp hh)
    refine mem_filter.mpr ⟨(quo hm).mpr ?_,?_⟩
    · rw [Nat.mul_div_cancel' hd]
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · rw [Nat.mul_div_cancel' hd,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  · intro n hn
    rw [he n hn,Nat.mul_div_cancel_left _ hm]
  · intro h hh
    rw [Nat.mul_div_cancel' (mem_filter.mp hh).2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ha]
  · intro n hn
    have hp : α * ((m*n:ℕ):ℝ) = α + α*a*((((m*n-1)/a:ℕ)):ℝ) := by
      have hreal : ((m*n:ℕ):ℝ) = (a:ℝ)*(((m*n-1)/a:ℕ):ℝ)+1 := by exact_mod_cast (he n hn).symm
      rw [hreal]; ring
    rw [he n hn,Nat.mul_div_cancel_left _ hm,hp,addPhase_add]
    ring

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 DivisorEnvelope ArithmeticFunction
open scoped BigOperators Classical

noncomputable def atomProductBlock (M : Finset ℕ) (L U : ℕ) (c χ G V : ℕ → ℂ) (v : ℝ) :=
  ∑ m ∈ M, ∑ n ∈ Ioc (L/m) (U/m), c m * χ n * mellinPhase v n * V n * G (m*n)

theorem atomProduct_reindex (M : Finset ℕ) (L U Z j Y : ℕ) (c χ : ℕ → ℂ)
    (v η α : ℝ) (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hUY : U ≤ Y) (hm : ∀ m ∈ M, 0 < m)
    (ha : ∀ a ∈ markingProducts B T, 0 < a) :
    atomProductBlock M L U c χ (markedBandPhase B I T Y η α) (roughTrunc Z j) v =
      addPhase α * ∑ a ∈ markingProducts B T,
        ∑ h ∈ Ioc ((L-1)/a) ((U-1)/a),
          atomCell (M ×ˢ roughTruncModuli Z j) (fun i => i.1*i.2) Prod.fst
            (atomPairWeight c) χ (markedBandCoeff B I T Y η) v α a h := by
  let S := markingProducts B T
  let w := markedBandCoeff B I T Y η
  let f (m n : ℕ) := c m * χ n * mellinPhase v n * roughTrunc Z j n
  simp_rw [atomCell_expand Z j M c χ _ v α _ _ hm]
  conv_rhs => enter [2,2,a]; rw [sum_comm]
  rw [sum_comm (s:=S) (t:=M),mul_sum]
  unfold atomProductBlock
  apply sum_congr rfl
  intro m hmem
  let J := Ioc (L/m) (U/m)
  have he (n : ℕ) (hn : n ∈ J) :
      f m n * markedBandPhase B I T Y η α (m*n) = ∑ a ∈ S,
        if a ∣ m*n-1 then f m n * (addPhase (α*((m*n:ℕ):ℝ)) * w ((m*n-1)/a)) else 0 := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    have hlo : L < m*n := by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (hm m hmem)).mp h1
    have hhi : m*n ≤ U := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hm m hmem)).mp h2
    rw [markedBandPhase_eq_markedConv B I T (by omega) (hhi.trans hUY),
      markedConv,mul_sum,mul_sum,sum_filter]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ham
  rw [← sum_filter]
  exact atom_fixed_reindex hL hLU (ha a ham) (hm m hmem) (f m) w α

theorem atomProduct_dyadic (M : Finset ℕ) (L U Z j Y : ℕ) (c χ : ℕ → ℂ)
    (v η α : ℝ) (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (hL : 1 ≤ L) (hLU : L ≤ U) (hUY : U ≤ Y) (hm : ∀ m ∈ M, 0 < m)
    {D : ℕ} (hD : 1 ≤ D) (ha : markingProducts B T ⊆ Icc 1 D)
    {R : ℝ} (hR : 0 ≤ R)
    (hbox : ∀ l : ℕ, 1 ≤ l → l ≤ D → (dyadicBandSlice (markingProducts B T) l).Nonempty →
      ‖∑ a ∈ dyadicBandSlice (markingProducts B T) l,
        ∑ h ∈ Ioc ((L-1)/a) ((U-1)/a),
          atomCell (M ×ˢ roughTruncModuli Z j) (fun i => i.1*i.2) Prod.fst
            (atomPairWeight c) χ (markedBandCoeff B I T Y η) v α a h‖ ≤ R) :
    ‖atomProductBlock M L U c χ (markedBandPhase B I T Y η α) (roughTrunc Z j) v‖ ≤
      R * (1 + Real.log D / Real.log 2) := by
  rw [atomProduct_reindex M L U Z j Y c χ v η α B I T hL hLU hUY hm
    (fun _ h => (mem_Icc.mp (ha h)).1),norm_mul,norm_addPhase,one_mul]
  refine norm_sum_le_dyadic _ hD ha ?_
  intro l hl hlD
  by_cases he : (dyadicBandSlice (markingProducts B T) l).Nonempty
  · exact hbox l hl hlD he
  · simp only [dyadicBandSlice,not_nonempty_iff_eq_empty] at he
    rw [he,sum_empty,norm_zero]
    exact hR

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators
open SmoothPred.D5

noncomputable section



def a4TrimExponent (J : ℕ) : ℝ := a4ActualOmega J / (16*((J:ℝ)+2))

def a4ProgressionSaving (J : ℕ) : ℝ :=
  min (a4TrimExponent J) ((a4ActualOmega J/8)/(2:ℝ)^J)

theorem a4TrimExponent_pos (J : ℕ) : 0 < a4TrimExponent J := by
  unfold a4TrimExponent a4ActualOmega
  positivity

theorem a4TrimExponent_le_one (J : ℕ) : a4TrimExponent J ≤ 1 := by
  obtain ⟨_,hw,_,_⟩ := a4ActualOmega_bounds J
  unfold a4TrimExponent
  refine (div_le_one (by positivity)).mpr (hw.trans ?_)
  nlinarith [Nat.cast_nonneg (α:=ℝ) J]

theorem a4ProgressionSaving_pos (J : ℕ) : 0 < a4ProgressionSaving J := by
  unfold a4ProgressionSaving
  exact lt_min (a4TrimExponent_pos J) (by unfold a4ActualOmega; positivity)

private theorem a4_inflateHi_for_div {X Q v : ℝ} (hX : 0<X) (hQ : 0<Q) (lags : List ℕ) :
    a4LogHi v (X/Q) lags = Q^((lags.length:ℝ)+2) * a4LogHi v X lags := by
  have hp : (X/Q)^(-((lags.length:ℝ)+2)) =
      Q^((lags.length:ℝ)+2) * X^(-((lags.length:ℝ)+2)) := by
    rw [div_rpow hX.le hQ.le, rpow_neg hQ.le, div_inv_eq_mul, mul_comm]
  unfold a4LogHi
  rw [hp]
  ring

private theorem a4_zero_depth_fixed_scales {X v : ℝ} {J : ℕ}
    (hX : 1≤X) (hV0 : X^(a4ActualOmega J/2) ≤ |v|) (hVhi : |v|≤X)
    (hfactorial : a4ActualUpperConstant J ≤ X^(a4ActualOmega J/2)) :
    let ω := a4ActualOmega J
    a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) [] ∧
    a4LogLo v (2*X) [] ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (2*X) [] ≤ 1 ∧
    a4LogHi v (X/2) [] / a4LogLo v (2*X) [] ≤ a4ActualRatioConstant 2 J := by
  let ω := a4ActualOmega J
  let W := |v| * X^(-2:ℝ)
  let K : ℝ := (J:ℝ)+2
  change a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) [] ∧
    a4LogLo v (2*X) [] ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (2*X) [] ≤ 1 ∧
    a4LogHi v (X/2) [] / a4LogLo v (2*X) [] ≤ a4ActualRatioConstant 2 J
  have hx := zero_lt_one.trans_le hX
  have hW : 0<W :=
    mul_pos ((rpow_pos_of_pos hx _).trans_le hV0) (rpow_pos_of_pos hx _)
  have hlo : a4LogLo v (2*X) [] = (2:ℝ)^(-2:ℝ)*W := by
    unfold a4LogLo W
    simp only [List.length_nil,Nat.cast_zero,zero_add,Nat.factorial_one,Nat.cast_one,
      one_mul,List.map_nil,List.prod_nil,mul_one]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le]
    ring
  have hhiX : a4LogHi v X []=W := by
    simp [a4LogHi,W]
  have hhi : a4LogHi v (X/2) [] = (2:ℝ)^(2:ℝ)*W := by
    rw [a4_inflateHi_for_div hx (by norm_num : (0:ℝ)<2), hhiX]
    simp
  have hK : 2≤K := by dsimp [K]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hA : 1≤a4ActualUpperConstant J := by
    unfold a4ActualUpperConstant
    exact_mod_cast Nat.factorial_pos (J+1)
  have hfirst : a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) [] := by
    rw [hlo]
    calc
      _ ≤ (2:ℝ)^(-2:ℝ) * X^(-2+ω/2) :=
        mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (neg_le_neg hK))
          (rpow_nonneg hx.le _)
      _ = (2:ℝ)^(-2:ℝ) * (X^(ω/2) * X^(-2:ℝ)) := by
        rw [← rpow_add hx, add_comm (ω/2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hV0 (rpow_nonneg hx.le _)) (by positivity)
  have hsecond : a4LogLo v (2*X) [] ≤ a4ActualUpperConstant J * X^(-ω/2) := by
    obtain ⟨_, hω₁, _, _⟩ := a4ActualOmega_bounds J
    rw [hlo]
    calc
      _ ≤ 1 * (X * X^(-2:ℝ)) := mul_le_mul
        (by norm_num : (2:ℝ)^(-2:ℝ) ≤ 1)
        (mul_le_mul_of_nonneg_right hVhi (rpow_nonneg hx.le _))
        hW.le (by norm_num)
      _ = X^(-1:ℝ) := by
        rw [one_mul]
        calc
          X * X^(-2:ℝ) = X^(1:ℝ) * X^(-2:ℝ) := by simp
          _ = _ := by rw [← rpow_add hx]; norm_num
      _ ≤ 1 * X^(-ω/2) := by
        rw [one_mul]
        refine rpow_le_rpow_of_exponent_le hX ?_
        change -1≤-a4ActualOmega J/2
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (rpow_nonneg hx.le _)
  refine ⟨hfirst,hsecond,?_,?_⟩
  · refine hsecond.trans ?_
    calc
      _ ≤ X^(ω/2) * X^(-ω/2) :=
        mul_le_mul_of_nonneg_right hfactorial (rpow_nonneg hx.le _)
      _ = 1 := by rw [← rpow_add hx, show ω/2+-ω/2=0 by ring, rpow_zero]
  · rw [hhi,hlo,a4ActualRatioConstant]
    have hf : (2:ℝ)^(2:ℝ)*W / ((2:ℝ)^(-2:ℝ)*W) = ((2:ℝ)^(2:ℝ))^2 := by
      rw [rpow_neg (by norm_num : (0:ℝ)≤2)]
      field_simp [hW.ne']
    rw [hf]
    exact pow_le_pow_left₀ (by positivity)
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hK) 2



theorem a4_wide_log_scales {X v : ℝ} {J j : ℕ} (hX : 1≤X) (hj : j≤J)
    (hV0 : X^(a4ActualOmega J/2) ≤ |v|) (hVlo : X^j < |v|) (hVhi : |v|≤X^(j+1))
    (hfactorial : a4ActualUpperConstant J ≤ X^(a4ActualOmega J/2))
    (lags : List ℕ) (hlen : lags.length=j)
    (hs : ∀ d∈lags, X^(a4ActualOmega J/2)≤(d:ℝ) ∧ (d:ℝ)≤X^(a4ActualOmega J)) :
    let ω := a4ActualOmega J
    a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) lags ∧
    a4LogLo v (2*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (2*X) lags ≤ 1 ∧
    a4LogHi v (X/(2*X^(a4TrimExponent J))) lags / a4LogLo v (2*X) lags ≤
      a4ActualRatioConstant 2 J * X^(ω/16) := by
  let ω := a4ActualOmega J
  let χ := a4TrimExponent J
  let K : ℝ := (J:ℝ)+2
  let Q := X^χ
  change a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) lags ∧
    a4LogLo v (2*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
    a4LogLo v (2*X) lags ≤ 1 ∧
    a4LogHi v (X/(2*Q)) lags / a4LogLo v (2*X) lags ≤
      a4ActualRatioConstant 2 J * X^(ω/16)
  have hx := zero_lt_one.trans_le hX
  have hh :
      a4ActualLowerConstant 2 J * X^(-2+ω/2) ≤ a4LogLo v (2*X) lags ∧
      a4LogLo v (2*X) lags ≤ a4ActualUpperConstant J * X^(-ω/2) ∧
      a4LogLo v (2*X) lags ≤ 1 ∧
      a4LogHi v (X/2) lags / a4LogLo v (2*X) lags ≤ a4ActualRatioConstant 2 J := by
    by_cases hj0 : j=0
    · have he := List.length_eq_zero_iff.mp (hlen.trans hj0)
      subst lags
      have hvX : |v|≤X := by simpa [hj0] using hVhi
      exact a4_zero_depth_fixed_scales hX hV0 hvX hfactorial
    · have h1 : X^((1:ℝ)/3)≤|v| := by
        have hcast : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
        refine (rpow_le_rpow_of_exponent_le hX (show (1:ℝ)/3 ≤ j by linarith)).trans ?_
        simpa only [rpow_natCast] using hVlo.le
      exact a4_actual_log_scales hX (by norm_num) hj h1 hVlo hVhi hfactorial lags hlen hs
  obtain ⟨hlo,hhi,hlo1,hra⟩ := hh
  refine ⟨hlo,hhi,hlo1,?_⟩
  have hQ : 1≤Q := one_le_rpow hX (a4TrimExponent_pos J).le
  have hq := zero_lt_one.trans_le hQ
  have hX2 : 0<X/2 := by positivity
  have hK : (j:ℝ)+2≤K := add_le_add (Nat.cast_le.mpr hj) le_rfl
  have hweight : Q^K = X^(ω/16) := by
    dsimp [Q,χ,K,ω,a4TrimExponent]
    rw [← Real.rpow_mul hx.le]
    congr 1
    field_simp
  have hnlo : 0<a4LogLo v (2*X) lags :=
    (mul_pos (by unfold a4ActualLowerConstant; positivity) (rpow_pos_of_pos hx _)).trans_le hlo
  have hnhi : 0≤a4LogHi v (X/2) lags := by
    unfold a4LogHi
    refine mul_nonneg (by positivity) (List.prod_nonneg ?_)
    intro d hd
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hd
    positivity
  rw [← div_div, a4_inflateHi_for_div hX2 hq, hlen, mul_div_assoc, ← hweight, mul_comm
    (a4ActualRatioConstant 2 J)]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hQ hK) hra
    (div_nonneg hnhi hnlo.le) (rpow_nonneg hq.le _)


theorem a4_wide_log_affine_box {N l r J : ℕ} {θ v : ℝ}
    (hN : 1<N) (hr : r≤N)
    (hleft : (N:ℝ)/(2*(N:ℝ)^(a4TrimExponent J))≤θ+(l:ℝ))
    (hright : θ+(r:ℝ)≤2*(N:ℝ))
    (hvlo : (N:ℝ)^(a4ActualOmega J/2)≤|v|) (hvhi : |v|≤(N:ℝ)^(J+1))
    (hshift : 4≤(N:ℝ)^(3*a4ActualOmega J/8))
    (hfactorial : a4ActualUpperConstant J≤(N:ℝ)^(a4ActualOmega J/2))
    (hconst : 5*a4ActualRatioConstant 2 J*√(a4ActualUpperConstant J)+
      10/√(a4ActualLowerConstant 2 J)≤(N:ℝ)^(a4ActualOmega J/16)) :
    ‖∑ n∈Ico l r, e (v*log (θ+(n:ℝ)))‖ ≤
      8*(N:ℝ)*(N:ℝ)^(-(a4ActualOmega J/8)/(2:ℝ)^J) := by
  obtain ⟨hw,hw1,_,_⟩ := a4ActualOmega_bounds J
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hV1 := (Real.one_lt_rpow hn (by positivity : 0<a4ActualOmega J/2)).trans_le hvlo
  have hV : v≠0 := by rintro rfl; norm_num at hV1
  obtain ⟨j,hj,hjl,hjh⟩ := a4_exists_level hV1 J hvhi
  let a := a4ActualLowerConstant 2 J
  let b := a4ActualUpperConstant J
  let c := a4ActualRatioConstant 2 J
  let W := (N:ℝ)^(a4ActualOmega J/16)
  have hWa : 0<a := by dsimp [a,a4ActualLowerConstant]; positivity
  have hWb : 0≤b := by dsimp [b,a4ActualUpperConstant]; positivity
  have hW1 : 1≤W := Real.one_le_rpow hn.le (by positivity)
  have hcost : 5*(c*W)*√b + 10/√a ≤ (N:ℝ)^(a4ActualOmega J/8) := by
    calc
      _ = (5*c*√b)*W + 10/√a := by ring
      _ ≤ (5*c*√b)*W + (10/√a)*W := add_le_add le_rfl
        (by simpa using mul_le_mul_of_nonneg_left hW1 (by positivity : 0≤10/√a))
      _ = (5*c*√b + 10/√a)*W := by ring
      _ ≤ W*W := mul_le_mul_of_nonneg_right hconst (by dsimp [W]; positivity)
      _ = _ := by
        dsimp [W]
        rw [← rpow_add hn0, show a4ActualOmega J/16+a4ActualOmega J/16 =
          a4ActualOmega J/8 by ring]
  refine a4_high_log_from_scales (by omega : 0<N) hr hj hw hw1 hshift
    (by positivity) hV hleft hright hWa hWb hcost ?_
  exact a4_wide_log_scales hn.le hj hvlo hjl hjh hfactorial

private theorem norm_a4_phase_Ico_trivial (l r : ℕ) (g : ℕ → ℝ) :
    ‖∑ n∈Ico l r, e (g n)‖ ≤ ((r-l : ℕ):ℝ) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [e_norm, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]

set_option maxHeartbeats 2000000 in




theorem eventually_a4_high_affine_progression (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ l r : ℕ, l ≤ r → r≤N → ∀ θ v : ℝ, 0≤θ → θ≤1 →
      (N:ℝ)^(a4ActualOmega J/2)≤|v| → |v|≤(N:ℝ)^(J+1) →
      ‖∑ n∈Ico l r, e (v*log (θ+(n:ℝ)))‖ ≤ 10*(N:ℝ)^(1-a4ProgressionSaving J) := by
  obtain ⟨hw, -, -, -⟩ := a4ActualOmega_bounds J
  have hg (a d : ℝ) (ha : 0<a) :
      ∀ᶠ N : ℕ in atTop, d≤(N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop d
  filter_upwards [eventually_gt_atTop (1:ℕ), hg (3*a4ActualOmega J/8) 4 (by positivity),
    hg (a4ActualOmega J/2) (a4ActualUpperConstant J) (by positivity),
    hg (a4ActualOmega J/16)
      (5*a4ActualRatioConstant 2 J*√(a4ActualUpperConstant J)+
        10/√(a4ActualLowerConstant 2 J)) (by positivity)]
    with N hN hshift hfactorial hconst l r hlr hr θ v hθ0 hθ1 hvlo hvhi
  let X : ℝ := N
  let χ := a4TrimExponent J
  let D := a4ProgressionSaving J
  let w := (a4ActualOmega J/8)/(2:ℝ)^J
  let b := ⌈X^(1-χ)⌉₊
  let g (n : ℕ) := v*log (θ+(n:ℝ))
  have hx1 : 1≤X := by change (1:ℝ)≤(N:ℝ); exact_mod_cast hN.le
  have hx := zero_lt_one.trans_le hx1
  have hχ : χ≤1 := a4TrimExponent_le_one J
  have hpow1 : 1 ≤ X^(1-χ) := Real.one_le_rpow hx1 (sub_nonneg.mpr hχ)
  have hbl : X^(1-χ)≤(b:ℝ) := Nat.le_ceil _
  have hbu : (b:ℝ)≤2*X^(1-χ) := by
    have hu := Nat.ceil_lt_add_one (show 0≤X^(1-χ) by positivity)
    change (b:ℝ)<X^(1-χ)+1 at hu
    linarith
  have hDχ : D≤χ := min_le_left _ _
  have hDw : D≤w := min_le_right _ _
  have htrim : X^(1-χ)≤X^(1-D) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hrest : X^(1-w)≤X^(1-D) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  by_cases hb : b ≤ r
  · let l' := max l b
    have hll : l≤l' := le_max_left _ _
    have hlr' : l' ≤ r := max_le hlr hb
    have hbl' : (b:ℝ)≤l' := Nat.cast_le.mpr (le_max_right _ _)
    have hnr : (r:ℝ)≤X := Nat.cast_le.mpr hr
    have hleft : X/(2*X^χ)≤θ+(l':ℝ) := by
      calc
        _ = X^(1-χ)/2 := by rw [Real.rpow_sub hx, Real.rpow_one]; ring
        _ ≤ X^(1-χ) := div_le_self (by positivity) (by norm_num)
        _ ≤ _ := by linarith only [hbl,hbl',hθ0]
    have hright : θ+(r:ℝ)≤2*X := by linarith only [hθ1,hnr,hx1]
    have hlow : ‖∑ n∈Ico l l', e (g n)‖ ≤ 2*X^(1-χ) :=
      (norm_a4_phase_Ico_trivial _ _ _).trans
        ((Nat.cast_le.mpr (show l'-l≤b by dsimp [l']; omega)).trans hbu)
    have hhigh : ‖∑ n∈Ico l' r, e (g n)‖ ≤ 8*X^(1-w) := by
      have h := a4_wide_log_affine_box (N:=N) (l:=l') (r:=r) (J:=J) (θ:=θ) (v:=v)
        hN hr hleft hright hvlo hvhi hshift hfactorial hconst
      refine h.trans_eq ?_
      rw [show -(a4ActualOmega J/8)/(2:ℝ)^J = -w by dsimp [w]; ring]
      change 8*X*X^(-w)=8*X^(1-w)
      rw [show (1-w) = 1+-w by ring, Real.rpow_add hx,Real.rpow_one]
      ring
    change ‖∑ n∈Ico l r, e (g n)‖≤10*X^(1-D)
    rw [← Ico_union_Ico_eq_Ico hll hlr', sum_union (Ico_disjoint_Ico_consecutive _ _ _)]
    calc
      _ ≤ ‖∑ n∈Ico l l', e (g n)‖ + ‖∑ n∈Ico l' r, e (g n)‖ := norm_add_le _ _
      _ ≤ 2*X^(1-χ)+8*X^(1-w) := add_le_add hlow hhigh
      _ ≤ _ := by linarith only [htrim,hrest]
  · change ‖∑ n∈Ico l r, e (g n)‖≤10*X^(1-D)
    have hlo : ‖∑ n∈Ico l r, e (g n)‖≤2*X^(1-χ) :=
      (norm_a4_phase_Ico_trivial _ _ _).trans
        ((Nat.cast_le.mpr (show r-l≤b by omega)).trans hbu)
    exact hlo.trans (by linarith only [htrim, Real.rpow_nonneg hx.le (1-D)])

end

end SmoothPred.L5

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators
open SmoothPred.D5


def a4IndexAfter (k b B : ℕ) : ℕ :=
  if B < b then 0 else (B-b)/k+1

theorem a4IndexAfter_le_iff {k b B i : ℕ} (hk : 0<k) :
    a4IndexAfter k b B ≤ i ↔ B<k*i+b := by
  by_cases hb : B<b
  · rw [a4IndexAfter, ite_eq_left hb]
    simp only [Nat.zero_le, true_iff]
    omega
  · have hdiv : (B-b)/k+1 ≤ i ↔ (B-b)/k < i := by omega
    rw [a4IndexAfter, ite_eq_right hb, hdiv, Nat.div_lt_iff_lt_mul hk, Nat.mul_comm i k]
    omega

theorem lt_a4IndexAfter_iff {k b B i : ℕ} (hk : 0<k) :
    i<a4IndexAfter k b B ↔ k*i+b≤B := by
  simpa only [not_lt,not_le] using
    not_congr (a4IndexAfter_le_iff (b:=b) (B:=B) (i:=i) hk)

theorem a4IndexAfter_mono {k b L R : ℕ} (hk : 0<k) (hLR : L≤R) :
    a4IndexAfter k b L ≤ a4IndexAfter k b R :=
  (a4IndexAfter_le_iff hk).mpr
    (hLR.trans_lt ((a4IndexAfter_le_iff hk).mp le_rfl))

theorem a4IndexAfter_le_div_succ (k b R : ℕ) :
    a4IndexAfter k b R ≤ R/k+1 := by
  unfold a4IndexAfter
  split_ifs
  · positivity
  · exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))

private theorem a4NatMod_affine {k j b : ℕ} (hb : b<k) :
    (k*j+b) % k=b := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]



theorem a4_sum_Ioc_class_eq_affine {M : Type*} [AddCommMonoid M]
    (k a L R : ℕ) (hk : 0<k) (F : ℕ → M) :
    let b := a % k
    (∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k]), F h) =
      ∑ i∈Ico (a4IndexAfter k b L) (a4IndexAfter k b R), F (k*i+b) := by
  dsimp only
  let b := a % k
  have hb : b<k := Nat.mod_lt a hk
  symm
  refine sum_bij (fun i _ => k*i+b) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(a4IndexAfter_le_iff hk).mp hl, (lt_a4IndexAfter_iff hk).mp hr⟩, ?_⟩
    exact a4NatMod_affine hb
  · intro i _ j _ he
    exact mul_left_cancel₀ hk.ne' (Nat.add_right_cancel he)
  · intro h hh
    obtain ⟨hI,hmod⟩ := mem_filter.mp hh
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hI
    let i := h/k
    have he : k*i+b=h := by
      dsimp [i,b]
      change h % k=a % k at hmod
      rw [← hmod]
      exact Nat.div_add_mod h k
    refine ⟨i, mem_Ico.mpr ⟨(a4IndexAfter_le_iff hk).mpr ?_,
      (lt_a4IndexAfter_iff hk).mpr ?_⟩, he⟩
    · rwa [he]
    · rwa [he]
  · intro i _
    rfl



theorem a4_mellinPhase_affine (u : ℝ) (k b i : ℕ) (hk : 0<k) :
    mellinPhase u (k*i+b) =
      e ((u/(2*π))*log ((k:ℝ)*((b:ℝ)/(k:ℝ)+(i:ℝ)))) := by
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hcast : ((k*i+b:ℕ):ℝ)=(k:ℝ)*((b:ℝ)/(k:ℝ)+(i:ℝ)) := by
    push_cast
    field_simp [hkR.ne']
    ring
  have heq : 2*π*((u/(2*π))*log ((k:ℝ)*((b:ℝ)/(k:ℝ)+(i:ℝ)))) =
      u*log ((k:ℝ)*((b:ℝ)/(k:ℝ)+(i:ℝ))) := by
    field_simp [Real.pi_ne_zero]
  unfold mellinPhase e
  rw [heq,hcast,mul_comm Complex.I]



theorem eventually_a4_high_mellin_class (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ L R k a : ℕ, L≤R → 0<k → R/k+1 ≤ N →
      ∀ u : ℝ, (N:ℝ)^(a4ActualOmega J/2)≤|u/(2*π)| →
      |u/(2*π)|≤(N:ℝ)^(J+1) →
      ‖∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k]), mellinPhase u h‖ ≤
        10*(N:ℝ)^(1-a4ProgressionSaving J) := by
  filter_upwards [eventually_a4_high_affine_progression J] with N hn L R k a hLR hk hN u hul huh
  let b := a % k
  let l := a4IndexAfter k b L
  let r := a4IndexAfter k b R
  let θ := (b:ℝ)/(k:ℝ)
  let v := u/(2*π)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hθ0 : 0≤θ := by dsimp [θ]; positivity
  have hθ1 : θ≤1 := (div_le_one hkR).mpr
    (Nat.cast_le.mpr (Nat.mod_lt a hk).le)
  have hlr : l ≤ r := a4IndexAfter_mono hk hLR
  have hrN : r≤N := (a4IndexAfter_le_div_succ k b R).trans hN
  have hpos : ∀ n ∈ Ico l r, 0<θ+(n:ℝ) := by
    intro n hn'
    have hh : L<k*n+b := (a4IndexAfter_le_iff hk).mp (mem_Ico.mp hn').1
    have hpositive : 0<k*n+b := by omega
    have hcast : ((k*n+b:ℕ):ℝ)=(k:ℝ)*(θ+(n:ℝ)) := by
      dsimp [θ]; push_cast; field_simp [hkR.ne']; ring
    have hprod : 0<(k:ℝ)*(θ+(n:ℝ)) := by
      rw [← hcast]; exact_mod_cast hpositive
    exact pos_of_mul_pos_right hprod hkR.le
  rw [a4_sum_Ioc_class_eq_affine k a L R hk]
  change ‖∑ n∈Ico l r, mellinPhase u (k*n+b)‖ ≤ _
  calc
    _ = ‖∑ n∈Ico l r, e (v * log ((k:ℝ)*(θ+(n:ℝ))))‖ := by
      congr 1
      exact sum_congr rfl (fun n _ => a4_mellinPhase_affine u k b n hk)
    _ = ‖∑ n∈Ico l r, e (v * log (θ+(n:ℝ)))‖ :=
      norm_affine_log_stride (k:ℝ) θ v hkR hpos
    _ ≤ _ := hn l r hlr hrN θ v hθ0 hθ1 hul huh

end SmoothPred.L5

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators




theorem exists_a4_progression_depth {γ δ D : ℝ} (hγ : 0<γ) (hδ : 0<δ) :
    ∃ J : ℕ, a4ActualOmega J/2 < γ ∧ D ≤ δ*((J+1:ℕ):ℝ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (D/δ) (1/(40*γ)))
  have hd := (le_max_left (D/δ) (1/(40*γ))).trans_lt hJ
  have hg := (le_max_right (D/δ) (1/(40*γ))).trans_lt hJ
  have hD := (div_lt_iff₀ hδ).mp hd
  have hG := (div_lt_iff₀ (by positivity : 0<40*γ)).mp hg
  refine ⟨J, ?_, ?_⟩
  · have he : a4ActualOmega J/2 = 1/(40*((J:ℝ)+1)) := by
      unfold a4ActualOmega
      have hne : (J:ℝ)+1≠0 := by positivity
      field_simp [hne] <;> ring
    rw [he, div_lt_iff₀ (by positivity : 0<40*((J:ℝ)+1))]
    nlinarith only [hG,hγ]
  · push_cast
    nlinarith only [hD,hδ]

set_option maxHeartbeats 2000000 in




theorem eventually_a4_high_mellin_class_ambient (J : ℕ) {D δ γ : ℝ}
    (hδ : 0<δ) (hγ : a4ActualOmega J/2 < γ)
    (hD : D ≤ δ*((J+1:ℕ):ℝ)) :
    ∀ᶠ Y : ℕ in atTop, ∀ L R H k a : ℕ, L≤R → R≤H → H≤Y → 0<k →
      (Y:ℝ)^δ≤(H:ℝ)/(k:ℝ) →
      ∀ u : ℝ, (Y:ℝ)^γ≤|u| → |u|≤(Y:ℝ)^D →
      ‖∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k]), mellinPhase u h‖ ≤
        20*((H:ℝ)/(k:ℝ))*(Y:ℝ)^(-(δ*a4ProgressionSaving J)) := by
  obtain ⟨N₀,hstart⟩ := eventually_atTop.mp (eventually_a4_high_mellin_class J)
  let ω := a4ActualOmega J
  let K := (2*π)*((2:ℝ)^(ω/2))
  have hω : 0<ω := (a4ActualOmega_bounds J).1
  have hgap : 0<γ-ω/2 := sub_pos.mpr hγ
  have hνstart : ∀ᶠ Y : ℕ in atTop, (N₀:ℝ)≤(Y:ℝ)^δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hconst : ∀ᶠ Y : ℕ in atTop, K≤(Y:ℝ)^(γ-ω/2) :=
    ((tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop (1:ℕ),hνstart,hconst]
    with Y hy hN₀ hK L R H k a hLR hRH hHY hk hscale u hu0 hu1
  let X : ℝ := Y
  let Z : ℝ := (H:ℝ)/(k:ℝ)
  let N := H/k+1
  let eps := a4ProgressionSaving J
  have hX1 : (1:ℝ)≤X := by change (1:ℝ)≤(Y:ℝ); exact_mod_cast hy.le
  have hx := zero_lt_one.trans_le hX1
  have hk0 : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have hZ1 : 1≤Z := (one_le_rpow hX1 hδ.le).trans hscale
  have hZN : Z<(N:ℝ) := by
    dsimp [Z]
    apply (div_lt_iff₀ hk0).mpr
    have hn : H<(H/k+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (H/k))
    exact_mod_cast hn
  have hNfloor : ((H/k:ℕ):ℝ)≤Z := by
    dsimp [Z]
    apply (le_div_iff₀ hk0).mpr
    exact_mod_cast Nat.div_mul_le_self H k
  have hNle : (N:ℝ)≤2*Z := by
    dsimp [N]
    push_cast
    linarith only [hNfloor,hZ1]
  have hZX : Z≤X :=
    (div_le_self (Nat.cast_nonneg _) hk1).trans (Nat.cast_le.mpr hHY)
  have hn₂ : (N:ℝ)≤2*X := hNle.trans (mul_le_mul_of_nonneg_left hZX (by norm_num))
  have hn₀ : N₀≤N := Nat.cast_le.mp (hN₀.trans (hscale.trans hZN.le))
  have hIndex : R/k+1≤N := Nat.succ_le_succ (Nat.div_le_div_right hRH)
  have hpos2π : 0<2*π := by positivity
  have habs : |u/(2*π)|=|u|/(2*π) := by rw [abs_div,abs_of_pos hpos2π]
  have huLo : (N:ℝ)^(ω/2)≤|u/(2*π)| := by
    rw [habs]
    apply (le_div_iff₀ hpos2π).mpr
    calc
      _ ≤ (2*X)^(ω/2)*(2*π) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) hn₂ (by positivity)) hpos2π.le
      _ = K* X^(ω/2) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hx.le]
        dsimp [K]; ring
      _ ≤ X^(γ-ω/2)*X^(ω/2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = X^γ := by rw [← rpow_add hx]; congr 1; ring
      _ ≤ _ := hu0
  have huHi : |u/(2*π)|≤(N:ℝ)^(J+1) := by
    apply a4_height_local_of_ambient (N:=(N:ℝ)) (δ:=δ) hX1
      (hscale.trans hZN.le) _ hD
    rw [habs]
    exact (div_le_self (abs_nonneg _) (by nlinarith [Real.pi_gt_three])).trans hu1
  have hB := hstart N hn₀ L R k a hLR hk hIndex u huLo huHi
  have hsav : 0<eps := a4ProgressionSaving_pos J
  have hpneg : (N:ℝ)^(-eps)≤X^(-(δ*eps)) := calc
    _ ≤ (X^δ)^(-eps) := Real.rpow_le_rpow_of_nonpos (rpow_pos_of_pos hx _)
      (hscale.trans hZN.le) (neg_nonpos.mpr hsav.le)
    _ = _ := by rw [← Real.rpow_mul hx.le]; congr 1; ring
  refine hB.trans ?_
  change 10*(N:ℝ)^(1-eps)≤20*Z*X^(-(δ*eps))
  calc
    _ = 10*((N:ℝ)*(N:ℝ)^(-eps)) := by
      rw [show 1-eps=1+-eps by ring, Real.rpow_add (by positivity : 0<(N:ℝ)), Real.rpow_one]
    _ ≤ 10*((2*Z)*X^(-(δ*eps))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hNle hpneg (by positivity) (by linarith)) (by norm_num)
    _ = _ := by ring

end SmoothPred.L5

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators Classical



theorem a4_high_centered_progression_bound (J : Finset ℕ) (L R k a : ℕ)
    (g : ℕ → ℂ) {B : ℝ} (hB : 0≤B)
    (hco : ∀ q ∈ J, 0<q ∧ k.Coprime q)
    (hmain : ‖∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k]), g h‖ ≤ B)
    (hjoint : ∀ q ∈ J, ∀ w : ℕ,
      ‖∑ h ∈ (Ioc L R).filter (fun h => h ≡ w [MOD k*q]), g h‖ ≤ B/(q:ℝ)) :
    ‖∑ h ∈ Ioc L R, g h * (centeredOnResidue J k a h : ℂ)‖ ≤
      2*B*(∑ q∈J, (1:ℝ)/q) := by
  let base := ∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k]), g h
  let joint (q : ℕ) := ∑ h ∈ (Ioc L R).filter (fun h => h ≡ a [MOD k] ∧ q ∣ h), g h
  have hsum : (∑ h ∈ Ioc L R, g h * (centeredOnResidue J k a h : ℂ)) =
      ∑ q ∈ J, (joint q - ((1:ℂ)/q)*base) := by
    calc
      _ = ∑ h ∈ Ioc L R, ∑ q ∈ J, ((if h ≡ a [MOD k] ∧ q ∣ h then g h else 0) -
          ((1:ℂ)/q)*(if h ≡ a [MOD k] then g h else 0)) := by
        apply sum_congr rfl
        intro h _
        by_cases ha : h ≡ a [MOD k]
        · rw [centeredOnResidue, if_pos ha, Complex.ofReal_sum, mul_sum]
          apply sum_congr rfl
          intro q _
          by_cases hd : q ∣ h <;> simp [ha,hd] <;> ring
        · simp [centeredOnResidue,ha]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q _
        dsimp [joint,base]
        rw [sum_sub_distrib, ← mul_sum, ← sum_filter, ← sum_filter]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ J, (2*B)*((1:ℝ)/q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqpos,hcop⟩ := hco q hq
      have hmod : joint q =
          ∑ h ∈ (Ioc L R).filter (fun h => h ≡ (Nat.chineseRemainder hcop a 0 : ℕ) [MOD k*q]),
              g h := by
        dsimp [joint]
        simp_rw [divisible_residue_crt hcop]
      have hjb : ‖joint q‖≤B/(q:ℝ) := by rw [hmod]; exact hjoint q hq _
      have hconst : ‖((1:ℂ)/q)‖=(1:ℝ)/q := by
        rw [norm_div,norm_one,Complex.norm_natCast]
      calc
        _ ≤ ‖joint q‖ + ‖((1:ℂ)/q)*base‖ := norm_sub_le _ _
        _ ≤ B/(q:ℝ) + ((1:ℝ)/q)*B := by
          rw [norm_mul,hconst]
          exact add_le_add hjb (mul_le_mul_of_nonneg_left hmain (by positivity))
        _ = _ := by ring
    _ = _ := by rw [mul_sum]

end SmoothPred.L5

end


section
namespace SmoothPred.L5
open Finset Filter Real
open scoped Topology BigOperators Classical

set_option maxHeartbeats 2000000 in




theorem eventually_single_divisor_high_crt {η D : ℝ}
    (hη : 0<η) (hη₁ : η<1/4) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ Y : ℕ in atTop,
      ∀ L R H m f a : ℕ, L≤R → R≤H → H≤Y → 0 < m → 0<f →
        (m:ℝ)≤(Y:ℝ)^(η/8) → (f:ℝ)≤(Y:ℝ)^(η/8) →
        (Y:ℝ)^(1-η/5)≤(H:ℝ) →
        ∀ v : ℝ, (Y:ℝ)^(η/5)≤|v| → |v|≤(Y:ℝ)^D →
        ‖∑ h∈Ioc L R, (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ)) *
            ((if f ∣ h then (1:ℝ) else 0):ℂ)‖ ≤
            (H:ℝ)*(Y:ℝ)^(-δ) := by
  have hγ : 0<η/5 := by positivity
  have hδ₀ : 0<η/2 := by positivity
  obtain ⟨J,hω,hD⟩ := exists_a4_progression_depth (D:=D) hγ hδ₀
  obtain ⟨B,hB,hcenter⟩ := center_factor_bounded η
  let σ := (η/2)*a4ProgressionSaving J
  have hσ : 0<σ := mul_pos hδ₀ (a4ProgressionSaving_pos J)
  refine ⟨σ/2,by positivity,?_⟩
  have hstart : ∀ᶠ Y : ℕ in atTop, 40*B≤(Y:ℝ)^(σ/2) :=
    ((tendsto_rpow_atTop (show 0<σ/2 by positivity)).comp tendsto_natCast_atTop_atTop)
      |>.eventually_ge_atTop _
  filter_upwards [eventually_a4_high_mellin_class_ambient J hδ₀ hω hD,
    hstart,eventually_ge_atTop (4:ℕ)]
    with Y hy hbig hY L R H m f a hLR hRH hHY hm hf hmY hfY hH v hvlo hvhi
  let X : ℝ := Y
  have hX : 1≤X := by change (1:ℝ)≤(Y:ℝ); exact_mod_cast (show 1≤Y by omega)
  have hx := zero_lt_one.trans_le hX
  by_cases hw : ∃ w, w ≡ a [MOD m] ∧ f ∣ w
  · obtain ⟨w,hwa,hwf⟩ := hw
    let k := Nat.lcm m f
    have hk : 0<k := Nat.lcm_pos hm hf
    have hkR : 0<(k:ℝ) := Nat.cast_pos.mpr hk
    have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
    have hkB : (k:ℝ)≤X^(η/4) := by
      calc
        _ ≤ (m:ℝ)*(f:ℝ) := by exact_mod_cast
          (Nat.le_of_dvd (Nat.mul_pos hm hf) (Nat.lcm_dvd_mul m f))
        _ ≤ X^(η/8)*X^(η/8) :=
          mul_le_mul hmY hfY (by positivity) (by positivity)
        _ = _ := by rw [← rpow_add hx]; congr 1; ring
    let I := interior Y η
    have hslot (q : ℕ) (hq : q∈I) :
        q.Prime ∧ (Y:ℝ)<(q:ℝ)^2 ∧ (q:ℝ)≤X^(1-η) := by
      have hh := (mem_filter.mp hq)
      exact ⟨(Nat.mem_primesLE.mp hh.1).2, by exact_mod_cast hh.2.1, hh.2.2⟩
    have hco (q : ℕ) (hq : q∈I) : 0<q ∧ k.Coprime q := by
      obtain ⟨hp,hqY,_⟩ := hslot q hq
      have hle : (k:ℝ)≤√X := hkB.trans (by
        rw [Real.sqrt_eq_rpow]
        exact rpow_le_rpow_of_exponent_le hX (by linarith))
      have hlt : √X<(q:ℝ) := (Real.sqrt_lt hx.le (Nat.cast_nonneg _)).mpr hqY
      have hlt' : k<q := Nat.cast_lt.mp (hle.trans_lt hlt)
      exact ⟨hp.pos, (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt')).symm⟩
    have hkq (q : ℕ) (hq : q∈I) : ((k*q:ℕ):ℝ)≤X^(1-3*η/4) := by
      rw [Nat.cast_mul]
      calc
        _ ≤ X^(η/4)*X^(1-η) :=
          mul_le_mul hkB (hslot q hq).2.2 (by positivity) (by positivity)
        _ = _ := by rw [← rpow_add hx]; congr 1; ring
    have hk' : (k:ℝ)≤X^(1-3*η/4) :=
      hkB.trans (rpow_le_rpow_of_exponent_le hX (by linarith))
    have hspan (d : ℕ) (hd : 0<d) (hd' : (d:ℝ)≤X^(1-3*η/4)) :
        X^(η/2)≤(H:ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
      calc
        _ ≤ X^(η/2)*X^(1-3*η/4) := mul_le_mul_of_nonneg_left hd' (by positivity)
        _ = X^(1-η/4) := by rw [← rpow_add hx]; congr 1; ring
        _ ≤ X^(1-η/5) := rpow_le_rpow_of_exponent_le hX (by linarith)
        _ ≤ _ := hH
    let A := 20*((H:ℝ)/(k:ℝ))*X^(-σ)
    have hA : 0≤A := by dsimp [A]; positivity
    have hmellin : ‖∑ h∈(Ioc L R).filter (fun h => h ≡ w [MOD k]), mellinPhase v h‖ ≤ A :=
      hy L R H k w hLR hRH hHY hk (hspan k hk hk') v hvlo hvhi
    have hjoint (q : ℕ) (hq : q∈I) (u : ℕ) :
        ‖∑ h∈(Ioc L R).filter (fun h => h ≡ u [MOD k*q]), mellinPhase v h‖ ≤ A/(q:ℝ) := by
      have hp := Nat.mul_pos hk (hco q hq).1
      refine (hy L R H (k*q) u hLR hRH hHY hp (hspan (k*q) hp (hkq q hq)) v hvlo hvhi).trans_eq ?_
      dsimp [A]
      rw [Nat.cast_mul,div_mul_eq_div_div]
      ring
    have hrew : (∑ h∈Ioc L R, (mellinPhase v h *
        (centeredOnResidue I m a h : ℂ)) *
          ((if f ∣ h then (1:ℝ) else 0):ℂ)) =
        ∑ h∈Ioc L R, mellinPhase v h * (centeredOnResidue I k w h : ℂ) := by
      apply sum_congr rfl
      intro h _
      unfold centeredOnResidue
      simp only [k,← periodic_sieve_progression_iff hwa hwf]
      by_cases ha : h ≡ a [MOD m] <;> by_cases hd : f ∣ h <;> simp [ha,hd]
    change ‖∑ h∈Ioc L R, (mellinPhase v h *
      (centeredOnResidue I m a h : ℂ)) * ((if f ∣ h then (1:ℝ) else 0):ℂ)‖≤_
    rw [hrew]
    have hmass : (∑ q∈I, (1:ℝ)/q)≤B := by
      change (∑ q∈interior Y η, (1:ℝ)/q)≤B
      have he : (∑ q∈interior Y η, (1:ℝ)/q)=CI Y η := by simp [CI,one_div]
      rw [he]
      nlinarith only [hcenter Y hY,le_abs_self (CI Y η)]
    calc
      _ ≤ 2*A*(∑ q∈I, (1:ℝ)/q) :=
        a4_high_centered_progression_bound I L R k w (mellinPhase v) hA hco hmellin hjoint
      _ ≤ 2*A*B := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = (40*B)*((H:ℝ)/(k:ℝ))*X^(-σ) := by dsimp [A]; ring
      _ ≤ (40*B)*(H:ℝ)*X^(-σ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_self (Nat.cast_nonneg _) hk1) (by positivity))
          (by positivity)
      _ ≤ X^(σ/2)*(H:ℝ)*X^(-σ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbig (by positivity)) (by positivity)
      _ = (H:ℝ)*X^(-(σ/2)) := by
        rw [mul_comm (X^(σ/2)) (H:ℝ),mul_assoc,← rpow_add hx,
          show σ/2+-σ=-(σ/2) by ring]
  · rw [sum_eq_zero]
    · rw [norm_zero]
      positivity
    intro h _
    by_cases hd : f ∣ h
    · have ha : ¬h ≡ a [MOD m] := fun hh => hw ⟨h,hh,hd⟩
      simp [centeredOnResidue,ha]
    · simp [hd]

end SmoothPred.L5

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

theorem trunc_high_crt (J S : Finset ℕ) {L R m : ℕ} (a k : ℕ) (U : ℝ)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (v : ℝ) (hc : ∀ T ⊆ S, T.card ≤ k →
     ‖∑ h ∈ Ioc L R, (mellinPhase v h * (centeredOnResidue J m a h : ℂ)) *
       ((if (∏ p ∈ T, p) ∣ h then (1:ℝ) else 0) : ℂ)‖ ≤ U)
    (u : ℕ → ℝ) (hu : ∀ p, 0 ≤ u p ∧ u p ≤ 1) :
    ‖∑ h ∈ Ioc L R, (mellinPhase v h * (centeredOnResidue J m a h : ℂ)) *
      (trunc S (divisibilityWeights u h) k : ℂ)‖ ≤
      sieveCount S k * U := by
  have hpair : (S : Set ℕ).Pairwise Nat.Coprime :=
    fun _ hi _ hj hne => (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr hne
  let c (h : ℕ) := mellinPhase v h * (centeredOnResidue J m a h : ℂ)
  have ht (T : Finset ℕ) (hs : T ⊆ S) (hh : T.card ≤ k) :
      ‖∑ h ∈ Ioc L R, c h * ((if (∏ p ∈ T, p) ∣ h then ∏ p ∈ T, u p else 0 : ℝ) : ℂ)‖
        ≤ U := by
    let f := ∏ p ∈ T, p
    have hb : ‖((∏ p ∈ T, u p : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun p _ => (hu p).1)]
      exact prod_le_one₀ (fun p _ => (hu p).1) (fun p _ => (hu p).2)
    have hb' := mul_le_mul_of_nonneg_right hb (norm_nonneg
      (∑ h ∈ Ioc L R, c h * ((if f ∣ h then (1:ℝ) else 0) : ℂ)))
    rw [one_mul, ← norm_mul, mul_sum] at hb'
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_)))
      (hb'.trans (hc T hs hh))
    intro h _
    by_cases hdiv : f ∣ h
    · simp only [show (∏ p ∈ T, p) = f from rfl, hdiv, ite_true, Complex.ofReal_one, mul_one]
      ring
    · simp [show (∏ p ∈ T, p) = f from rfl, hdiv]
  simp_rw [sieve_trunc_exact S u k _ hpair, Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  rw [sum_comm, sieveCount, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  simp_rw [Complex.ofReal_sum, mul_sum, ← mul_assoc]
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro T hT
  have hswap (a b z : ℂ) : a * b * z = b * (a*z) := by ring
  simp_rw [hswap _ (↑((-1:ℝ)^j) : ℂ), ← mul_sum]
  rw [norm_mul]
  simpa using (mul_le_mul_of_nonneg_left (ht T (mem_powersetCard.mp hT).1 ((mem_powersetCard.mp hT).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))))
    (norm_nonneg (↑((-1:ℝ)^j) : ℂ)))

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

theorem eventually_highMellin_marked_aux {κ η P D : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hP : 0 ≤ P) (N : ℕ)
    (hsupp : ∀ᶠ x : ℕ in atTop, ∀ I ⊆ range N, ∀ T ⊆ I.biUnion (localBands κ x),
      T.card ≤ bandTailOrder N x P → ((∏ p ∈ T, p : ℕ):ℝ) ≤ (x:ℝ)^(η/8)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R m a : ℕ), L < R → R ≤ Y → (Y:ℝ)^(1-η/5) ≤ R → 0 < m → (m:ℝ) ≤ (Y:ℝ)^(η/8) →
      ∀ v : ℝ, (Y:ℝ)^(η/5) ≤ |v| → |v| ≤ (Y:ℝ)^D →
      ‖∑ h ∈ Ioc L R, (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ)) *
          (markingWeight (localBands κ x) I T h : ℂ)‖ ≤
        C * ((R:ℝ) / Real.log (x:ℝ) ^ P) := by
  obtain ⟨B,hB,hbound⟩ := center_factor_bounded η
  obtain ⟨δ,hδ,hh⟩ := eventually_single_divisor_high_crt (D:=D) hη hη₁
  have he : 0 < δ/2 := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop P he).bound zero_lt_one
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 hh
  refine ⟨1+B, by positivity, ?_⟩
  filter_upwards [eventually_markingWeight_trunc hκ P,
    eventually_sieveCount_rpow hκ hκ₁ he N hP, eventually_ge_atTop Y₀,
    eventually_ge_atTop (4:ℕ), tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_localBands_bounds hκ hκ₁ N,hsupp]
    with x ha hs hx₀ hx4 hxlog hb hsupp' Y hxY I T hI hT L R m a hLR hRY hbig hm hmY v hv hD
  have hx : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hy : 0 < (Y:ℝ) := (zero_lt_one.trans hx).trans_le (by exact_mod_cast hxY)
  have hl := Real.log_pos hx
  have hxY' : (x:ℝ)^(δ/2) ≤ (Y:ℝ)^(δ/2) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxY) he.le
  change ‖Real.log (x:ℝ)^P‖ ≤ 1 * ‖(x:ℝ)^(δ/2)‖ at hxlog
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hxlog
  let S := (activeBands I T).biUnion (localBands κ x)
  have hsub := (activeBands_subset hT).trans hI
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := by
    obtain ⟨i,_,hp⟩ := mem_biUnion.mp h
    exact hb.1.prime i p hp
  rw [add_mul 1 B, one_mul]
  refine ha N I T hI hT L R _ B _ hB.le ?_ ?_
  · intro h hh
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hh
    rw [norm_mul,mellinPhase_norm,one_mul]
    exact (centeredOnResidue_interior_norm η m a (Nat.zero_lt_of_lt hl)
      (hr.trans hRY)).trans (hbound Y (hx4.trans hxY))
  intro u hu
  have hclass (Z : Finset ℕ) (hz : Z ⊆ S) (hk : Z.card ≤ bandTailOrder N x P) :=
    hY₀ Y (hx₀.trans hxY) L R R m (∏ p ∈ Z, p) a hLR.le le_rfl hRY hm
      (prod_pos (fun p h => (hp p (hz h)).pos)) hmY
      ((hsupp' _ hsub Z hz hk).trans (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hxY) (by positivity))) hbig v hv hD
  refine (trunc_high_crt (interior Y η) S a _ _ hp v hclass u hu).trans ?_
  have hS := (hs (activeBands I T) hsub).trans hxY'
  refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans ?_
  apply (le_div_iff₀ (by positivity : 0 < Real.log (x:ℝ)^P)).mpr
  refine (mul_le_mul_of_nonneg_left (hxlog.trans hxY') (by positivity)).trans_eq ?_
  calc
    _ = (R:ℝ)*((Y:ℝ)^(δ/2) * (Y:ℝ)^(-δ) * (Y:ℝ)^(δ/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hy, ← Real.rpow_add hy,
      show δ/2 + -δ + δ/2 = 0 by ring,Real.rpow_zero,mul_one]

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset
open scoped BigOperators Classical



theorem localBands_prime_and_le_exp (N x : ℕ) (κ : ℝ) {I : Finset ℕ} (hI : I ⊆ range N)
    (hw : 0 ≤ bandWidth κ x) {p : ℕ} (hp : p ∈ I.biUnion (localBands κ x)) :
    p.Prime ∧ (p : ℝ) ≤ Real.exp ((2 * (16 : ℝ)^N) * bandWidth κ x) := by
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  have hpi' := mem_canonicalBand.mp (show p ∈ canonicalBand (bandWidth κ x) i from hpi)
  refine ⟨hpi'.1, hpi'.2.2.trans (Real.exp_le_exp.mpr ?_)⟩
  unfold canonicalBandScale
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (mem_range.mp (hI hi)).le)
    (by norm_num : (0 : ℝ) ≤ 2)) hw




theorem eventually_bandSieve_prod_le_rpow {κ ε : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hε : 0 < ε) (N : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, x ≤ Y →
      ∀ (I U : Finset ℕ), I ⊆ range N → U ⊆ I.biUnion (localBands κ x) →
      U.card ≤ bandTailOrder N x P →
      0 < (∏ p ∈ U, p) ∧ ((∏ p ∈ U, p : ℕ) : ℝ) ≤ (Y : ℝ)^ε := by
  filter_upwards [eventually_bandTailOrder_exp hκ hκ₁ hε N hP, eventually_gt_atTop (0 : ℕ),
    (tendsto_bandWidth_atTop hκ).eventually_ge_atTop 0] with x hx hx0 hw Y hxy I U hI hU hdeg
  have hp (p : ℕ) (h : p ∈ U) := localBands_prime_and_le_exp N x κ hI hw (hU h)
  refine ⟨Finset.prod_pos fun p h => (hp p h).1.pos, ?_⟩
  rw [Nat.cast_prod]
  let c : ℝ := (2 * (16 : ℝ)^N) * bandWidth κ x
  have hc0 : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∏ _ ∈ U, Real.exp c := Finset.prod_le_prod₀ (by intros; positivity) fun p h => (hp p h).2
    _ = Real.exp (c * (U.card : ℝ)) := by rw [prod_const, ← Real.exp_nat_mul, mul_comm]
    _ ≤ Real.exp (Real.log (x : ℝ) * ε) := by
      apply Real.exp_le_exp.mpr
      have hd : (U.card : ℝ) ≤ bandTailOrder N x P := by exact_mod_cast hdeg
      calc
        _ = (U.card : ℝ) * c := mul_comm _ _
        _ ≤ (bandTailOrder N x P : ℝ) * c := mul_le_mul_of_nonneg_right hd hc0
        _ ≤ (bandTailOrder N x P : ℝ) * (1 + c) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ _ := hx
    _ = (x : ℝ)^ε := (Real.rpow_def_of_pos (by exact_mod_cast hx0 : 0 < (x : ℝ)) ε).symm
    _ ≤ (Y : ℝ)^ε :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hxy) hε.le

end SmoothPred

end


section
namespace SmoothPred
open Filter Finset Bonferroni L5
open scoped BigOperators Classical

theorem eventually_fullMellin_marked {κ η P D : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R m a : ℕ), L < R → R ≤ Y → (Y:ℝ)^(1-η/5) ≤ R → 0 < m → (m:ℝ) ≤ (Y:ℝ)^(η/8) →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^D →
      ‖∑ h ∈ Ioc L R, (mellinPhase v h *
          (centeredOnResidue (interior Y η) m a h : ℂ)) *
          (markingWeight (localBands κ x) I T h : ℂ)‖ ≤
        C * ((R:ℝ) / Real.log (x:ℝ) ^ P) := by
  obtain ⟨C,hC,hl⟩ := eventually_lowMellin_marked hκ hκ₁ hη hP N
  obtain ⟨B,hB,hh⟩ := eventually_highMellin_marked_aux (D:=D) hκ hκ₁ hη hη₁ hP N (by
    filter_upwards [eventually_bandSieve_prod_le_rpow hκ hκ₁
      (show 0 < η/8 by positivity) N hP] with x hx I hI T hT hk
    exact (hx x le_rfl I T hI hT hk).2)
  refine ⟨C+B, by positivity, ?_⟩
  filter_upwards [hl,hh,eventually_ge_atTop (2:ℕ)] with x hlo hhi hx Y hxY I T hI hT
    L R m a hLR hRY hbig hm hmY v hv
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hy : (1:ℝ) ≤ Y := hx1.le.trans (by exact_mod_cast hxY)
  have hlog := Real.log_pos hx1
  rcases le_total |v| ((Y:ℝ)^(η/5)) with hv'|hv'
  · have hsq : (m:ℝ)^2 ≤ (Y:ℝ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg m) hmY 2).trans ?_
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Y)]
      exact (Real.rpow_le_rpow_of_exponent_le hy
        (show η/8*(↑(2:ℕ):ℝ) ≤ 1 by push_cast; linarith)).trans_eq (Real.rpow_one _)
    exact (hlo Y hxY I T hI hT L R m a hLR hRY hbig hm
      (by exact_mod_cast hsq) v hv').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity))
  · exact (hhi Y hxY I T hI hT L R m a hLR hRY hbig hm hmY v hv' hv).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
end SmoothPred

end


section
namespace SmoothPred
open Filter Finset L5
open scoped BigOperators Classical

theorem eventually_fullMellin_periodic_abel {κ η Dmax P : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R H m : ℕ), L < R → R ≤ H → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ) ≤ (Y:ℝ)^(η/8) → ∀ v : ℝ, |v| ≤ (Y:ℝ)^Dmax →
      ∀ θ : ℕ → ℂ, (∀ a ∈ range m, ‖θ a‖ ≤ 1) → ∀ W : ℕ → ℂ,
      ‖∑ h ∈ Ioc L R, W h * (θ (h % m) * markedMellinWeight Y η v (localBands κ x) I T h)‖ ≤
        (m:ℝ) * (C * ((H:ℝ) / Real.log (x:ℝ) ^ P)) *
          (‖W R‖ + ∑ h ∈ Ioc L (R-1), ‖W (h+1) - W h‖) := by
  obtain ⟨C,hC,hc⟩ := eventually_fullMellin_marked (D:=Dmax) hκ hκ₁ hη hη₁ hP N
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY I T hI hT
    L R H m hLR hRH hHY hH hm hmY v hv θ hθ W
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  apply marked_complex_abel hLR
  intro t hLt htR
  simp_rw [marked_periodic_reindex Y η v (localBands κ x) I T _ m hm θ]
  rw [sum_comm]
  let D := C * ((H:ℝ)/Real.log (x:ℝ)^P)
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ _a ∈ range m, 2*D := by
      apply norm_sum_le_of_le
      intro a ha
      rw [← mul_sum, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hθ a ha)).trans ?_
      apply marked_reverse_prefix (H := H) _ hD _ L t hLt (htR.trans hRH)
      exact fun l hl => hx Y hxY I T hI hT l H m a hl hHY hH hm hmY v hv
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]; unfold D; ring

end SmoothPred

namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

theorem eventually_fullWeight_packets {κ η Dmax P : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hP : 0 ≤ P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (L R H m D : ℕ), L < R → R ≤ H → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ)*D ≤ (Y:ℝ)^(η/8) → ∀ v : ℝ, |v| ≤ (Y:ℝ)^Dmax →
      ∀ θ : ℕ → ℂ, (∀ a ∈ range m, ‖θ a‖ ≤ 1) → ∀ g : ℕ → ℂ,
      ∀ d : ℕ, 0 < d → d ≤ D → ∀ k : ℕ,
      ‖∑ h ∈ Ioc L R, longWeight Y η v (localBands κ x) I T m θ g h * phase d k h‖ ≤
        ((m:ℝ)*D) * (C * ((H:ℝ) / Real.log (x:ℝ) ^ P)) * cost g L R := by
  obtain ⟨C,hC,hc⟩ := eventually_fullMellin_periodic_abel (Dmax:=Dmax) hκ hκ₁ hη hη₁ hP N
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY I T hI hT
    L R H m D hLR hRH hHY hH hm hmY v hv θ hθ g d hd hdD k
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  let θ' (a : ℕ) := θ (a % m) * phase d k (a % d)
  have hθ' (a : ℕ) (_ : a ∈ range (m*d)) : ‖θ' a‖ ≤ 1 := by
    unfold θ'
    rw [norm_mul, phase_norm, mul_one]
    exact hθ _ (mem_range.mpr (Nat.mod_lt a hm))
  have hmd : ((m*d:ℕ):ℝ) ≤ (Y:ℝ)^(η/8) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdD) (Nat.cast_nonneg m)).trans hmY
  have hp := hx Y hxY I T hI hT L R H (m*d) hLR hRH hHY hH (Nat.mul_pos hm hd)
    hmd v hv θ' hθ' g
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (hp.trans ?_)
  · intro h _
    unfold longWeight θ'
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_left_mod, phase_periodic d k h hd]
    ring
  · unfold cost
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_left m hdD

end SmoothPred.L5Box

namespace SmoothPred.L5Box
open Filter Finset L5Indicator L5LargeDenominator DivisorEnvelope
open scoped BigOperators Classical

theorem eventually_packet_power {η : ℝ} (hη : 0 < η) (s : ℝ) (n : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ Y : ℕ, x ≤ Y →
      let B := Real.log (x:ℝ)^s
      B*(2*B^n) ≤ (Y:ℝ)^(η/8) := by
  have he : 0 < η/8 := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (s+s*(n:ℝ)) he).bound
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  change ‖Real.log (x:ℝ)^(s+s*(n:ℝ))‖ ≤ (1/2:ℝ)*‖(x:ℝ)^(η/8)‖ at hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.rpow_add hl,Real.rpow_mul_natCast hl.le] at hx
  refine le_trans ?_ (Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast hxY) he.le)
  linarith

theorem eventually_full_sharp_box {κ η Dmax s : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (N j P : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      let B := Real.log (x:ℝ)^s
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (H m A Q : ℕ), H ≤ 4*x → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < m → (m:ℝ) ≤ B → 2*B^cutoffPower j (P+2) ≤ A →
      0 < Q → Q ≤ x → (Q:ℝ)^2*(1+2*Real.log Q) ≤ H →
      ∀ v : ℝ, |v| ≤ (Y:ℝ)^Dmax →
      ∀ (S : Finset ℕ), S ⊆ Ico A (A+A) → ∀ (W θ : ℕ → ℂ),
      ∀ (L R : ℕ → ℕ), (∀ a ∈ S, R a ≤ H) →
      ∀ (g : ℕ → ℕ → ℂ),
      (∀ y ∈ Icc 1 Q, ‖W y‖ ≤ B*(tau j y:ℝ)) →
      (∀ a ∈ range m, ‖θ a‖ ≤ 1) → (∀ a ∈ S, cost (g a) (L a) (R a) ≤ B) →
      ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a), g a h *
        cell Q W (fun n => θ (n % m) * markedMellinWeight Y η v (localBands κ x) I T n) a h‖ ≤
        K * ((A:ℝ)*H/B^P) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨C,hC,hc⟩ := eventually_fullWeight_packets (Dmax:=Dmax) hκ hκ₁ hη hη₁
    (show 0 ≤ s*(packetPower j (P+2) : ℝ) by positivity) N
  refine ⟨8*C+2, by positivity, ?_⟩
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hc, eventually_box_scalars hs j (P+2) η, eventually_gt_atTop (1:ℕ),
    ht.eventually_ge_atTop 5,eventually_packet_power hη s (cutoffPower j (P+2))] with x hx hb hx1 hlog hscale Y hxY
  let B := Real.log (x:ℝ)^s
  obtain ⟨hB,hCI,_,hh⟩ := hb Y hxY
  have hl : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hb0 : 0 < B := zero_lt_one.trans_le hB
  intro B' I T hI hT H m A Q hHx hHY hH hm hmB hA hQ hQx hQH v hv S hS W θ L R hR g hW hθ hg
  refine sharp_both S Q A j P H m hQ hS W _ B C hB hC.le hW ?_
    hQH (hh Q hQx) hmB hA (log_height_cost hx1.le hlog hHx hs) L R hR g hg ?_
  · intro h hmem
    obtain ⟨hL,hR⟩ := mem_Ioc.mp hmem
    have hu := marked_weight_norm Y η v (localBands κ x) I T m θ (fun _ => 1) hm
      hL (hR.trans hHY) hθ (by simpa using hB) hCI
    simpa only [longWeight, one_mul] using hu
  intro D hD a ha hLR d hd hdD k
  have hmD : (m:ℝ)*D ≤ (Y:ℝ)^(η/8) := by
    have h1 : (m:ℝ)*D ≤ B*(2*B^cutoffPower j (P+2)) := mul_le_mul hmB hD (by positivity) hb0.le
    exact h1.trans (hscale Y hxY)
  have h := hx Y hxY I T hI hT (L a) (R a) H m D hLR (hR a ha) hHY hH hm hmD v hv θ hθ (g a) d hd hdD k
  rw [Real.rpow_mul_natCast hl.le] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hg a ha) (by positivity))

end SmoothPred.L5Box

end


section
namespace SmoothPred.L5Box
open Filter Finset L5 DivisorEnvelope
open scoped BigOperators Classical

set_option maxHeartbeats 750000 in
theorem eventually_frozen_atom {κ η s Dmax : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1)
    (hη : 0 < η) (hη₁ : η < 1/4) (hs : 2 ≤ s) (N j P : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℕ in atTop, ∀ (Y : ℕ), x ≤ Y →
      let B := Real.log (x:ℝ)^s
      ∀ (I T : Finset ℕ), I ⊆ range N → T ⊆ I →
      ∀ (H r A Q : ℕ), H ≤ 4*x → H ≤ Y → (Y:ℝ)^(1-η/5) ≤ H →
      0 < r → (r:ℝ) ≤ B → 2*B^cutoffPower j (P+1+2) ≤ A →
      0 < Q → Q ≤ x → (Q:ℝ)^2*(1+2*Real.log Q) ≤ H →
      ∀ (b : ℤ) (δ v : ℝ), |v| ≤ (Y:ℝ)^Dmax →
        1+4*Real.pi*|(Y:ℝ)*δ|+2*|v|/x ≤ B →
      ∀ (S : Finset ℕ), S ⊆ Ico A (A+A) → ∀ (L R : ℕ → ℕ),
      (∀ a ∈ S, R a ≤ H) → (∀ a ∈ S, R a*a ≤ Y) →
      (∀ a ∈ S, L a < R a → x ≤ a*(L a+1)) →
      ∀ {ι : Type} (u : Finset ι) (y m : ι → ℕ) (W : ι → ℂ) (χ : ℕ → ℂ),
      (∀ l k, χ (l*k) = χ l * χ k) → (∀ n, χ (n % r)=χ n) → (∀ n, ‖χ n‖ ≤ 1) →
      (∀ i ∈ u, ‖χ (m i)‖ = 1) → (∀ i ∈ u, 0 < y i ∧ y i ≤ Q) →
      (∀ i ∈ u, m i ∣ y i) →
      (∀ d : ℕ, 1 ≤ d → (∑ i ∈ u.filter (fun i => y i = d), ‖W i‖) ≤ B*(tau j d:ℝ)) →
      ‖∑ a ∈ S, ∑ h ∈ Ioc (L a) (R a),
        atomCell u y m W χ (markedBandCoeff (localBands κ x) I T Y η)
          v ((b:ℝ)/r+δ) a h‖ ≤ K * ((A:ℝ)*H/B^P) := by
  obtain ⟨K,hK,hc⟩ := eventually_full_sharp_box (Dmax:=Dmax) hκ hκ₁ hη hη₁ hs N j (P+1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hc,eventually_gt_atTop (1:ℕ)] with x hx hx1 Y hxY
  intro B I T hI hT H r A Q hHx hHY hH hr hrB hA hQ hQx hQH b δ v hv hδ
    S hS L R hR hRY hax ι u y m W χ hmul hper hχ hunit hy hm hW
  have hb : 0 < B := (show 0 < (r:ℝ) by positivity).trans_le hrB
  have hA0 : 0 < A := by exact_mod_cast (show (0:ℝ) < A from lt_of_lt_of_le (by positivity) hA)
  let F (a : ℕ) := ∑ h ∈ Ioc (L a) (R a),
    atomCell u y m W χ (markedBandCoeff (localBands κ x) I T Y η) v ((b:ℝ)/r+δ) a h
  have hres (t : ℕ) : ‖∑ a ∈ S.filter (fun a => a % r=t), F a‖ ≤ K*((A:ℝ)*H/B^(P+1)) := by
    let St := S.filter fun a => a % r=t
    have he (a : ℕ) (ha : a ∈ St) : F a =
        ∑ h ∈ Ioc (L a) (R a), atomRow δ v a h *
          cell Q (foldModulus u y (atomShort m W χ v)) (fun n => atomPeriodic χ b r t (n % r) *
            markedMellinWeight Y η v (localBands κ x) I T n) a h := by
      obtain ⟨ha,hat⟩ := mem_filter.mp ha
      refine sum_congr rfl fun h hh => atomCell_eq u y m W χ v δ b _ I T Y Q η
        (hA0.trans_le (mem_Ico.mp (hS ha)).1) ?_ hr hat hmul hper hunit hy hm
      exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hh).1,
        (mem_Ioc.mp hh).2.trans ((hR a ha).trans hHY)⟩
    rw [sum_congr rfl he]
    apply hx Y hxY I T hI hT H r A Q hHx hHY hH hr hrB hA hQ hQx hQH v hv
      St ((filter_subset _ _).trans hS) _ (atomPeriodic χ b r t) L R
      (fun a ha => hR a (mem_filter.mp ha).1) (atomRow δ v)
    · exact fun d hd => atomFold_bound u y m W χ v hunit hW d (mem_Icc.mp hd).1
    · intro n _
      rw [atomPeriodic,norm_mul,residuePhase,norm_addPhase,one_mul]
      apply hχ
    · intro a ha
      have h := (mem_filter.mp ha).1
      exact (atomRow_cost δ v a _ _ x Y (by omega) (hax a h) (hRY a h)).trans hδ
  change ‖∑ a ∈ S, F a‖ ≤ _
  have hmap : ∀ a ∈ S, a % r ∈ range r := fun a _ => mem_range.mpr (Nat.mod_lt a hr)
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (norm_sum_le_of_le _ (fun t _ => hres t)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  refine (mul_le_mul_of_nonneg_right hrB (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

end SmoothPred.L5Box

end


section
namespace SmoothPred

open Finset Filter ArithmeticFunction
open scoped BigOperators



theorem majorZone_exists_decomposition {A a : ℝ} {Y : ℕ} (h : MajorZone A Y 0 a) :
    ∃ (b : ℤ) (r : ℕ) (δ : ℝ),
      0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧
      (r : ℝ) ≤ (Real.log Y) ^ (A + 4) ∧
      δ = a - (b : ℝ) / (r : ℝ) ∧
      |Y * δ| ≤ (Real.log Y) ^ (A + 4) ∧
      a = (b : ℝ) / (r : ℝ) + δ := by
  rcases h with ⟨b, r, hr, hcop, hden, hphase⟩
  refine ⟨b, r, a - (b : ℝ) / (r : ℝ), hr, hcop, hden, rfl, ?_, by ring⟩
  exact hphase



theorem major_addPhase_factors {r : ℕ} (hr : 0 < r) (b : ℤ) (δ : ℝ) (n : ℕ) :
    addPhase (((b : ℝ) / (r : ℝ) + δ) * (n : ℝ)) =
      addPhase ((b : ℝ) / (r : ℝ) * ((n % r : ℕ) : ℝ)) *
        addPhase (δ * (n : ℝ)) :=
  by simpa using addPhase_major_mul_eq_residue (m := n) hr rfl b δ 1



theorem markedBandPhase_major_residue {B : ℕ → Finset ℕ} {I T : Finset ℕ}
    {r : ℕ} (hr : 0 < r) (b : ℤ) (δ : ℝ) {n Y : ℕ}
    (hn : 2 ≤ n) (hnY : n ≤ Y) (η : ℝ) :
    markedBandPhase B I T Y η
        ((b : ℝ) / (r : ℝ) + δ) n =
      addPhase ((b : ℝ) / (r : ℝ) * ((n % r : ℕ) : ℝ)) *
        (addPhase (δ * (n : ℝ)) *
          (∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
            markedBandCoeff B I T Y η ((n - 1) / d))) := by
  rw [markedBandPhase_eq_markedConv B I T hn hnY η _, markedConv,
    major_addPhase_factors hr b δ n, mul_assoc]


noncomputable def majorBandWeight (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (Y : ℕ) (η : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ (markingProducts B T).filter (fun d => d ∣ n - 1),
    markedBandCoeff B I T Y η ((n - 1) / d)


noncomputable def roughMajorFibre (x X : ℕ) (B : ℕ → Finset ℕ)
    (I T : Finset ℕ) (Y : ℕ) (η : ℝ) (d k : ℕ) : ℂ :=
  if k ∈ Ioc (x / d) (X / d) then majorBandWeight B I T Y η (d * k) else 0



theorem markedBandPhase_eq_phase_mul_weight {B : ℕ → Finset ℕ} {I T : Finset ℕ}
    {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) (η a : ℝ) :
    markedBandPhase B I T Y η a n =
      addPhase (a * (n : ℝ)) * majorBandWeight B I T Y η n := by
  exact markedBandPhase_eq_markedConv B I T hn hnY η a



theorem roughVaughanLog_eq_major_mul {U x X Z : ℕ} (Y : ℕ)
    (hx : 2 ≤ x) (hU : U ≤ x) (hXY : X ≤ Y)
    (B : ℕ → Finset ℕ) (I T : Finset ℕ) (η a : ℝ) :
    roughVaughanLog U x X Z (markedBandPhase B I T Y η a) =
      ∑ d ∈ Icc 1 U, ((moebius d : ℤ) : ℂ) * rough Z d *
        ∑ k ∈ Icc 1 X,
          (rough Z k * (Real.log (k : ℝ) : ℂ)) *
            roughMajorFibre x X B I T Y η d k *
              addPhase ((a : ℝ) * ((d * k : ℕ) : ℝ)) := by
  classical
  unfold roughVaughanLog
  refine sum_congr rfl ?_
  intro d hd
  refine congrArg (fun z => ((moebius d : ℤ) : ℂ) * rough Z d * z) ?_
  have hfilter :
      Ioc (x / d) (X / d) =
        (Icc 1 X).filter (fun k => k ∈ Ioc (x / d) (X / d)) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨hklo, hkhi⟩
      have hdpos : 0 < d := (mem_Icc.mp hd).1
      have hdx : d ≤ x := (mem_Icc.mp hd).2.trans hU
      have hxdiv : 0 < x / d := Nat.div_pos hdx hdpos
      exact ⟨⟨by omega, hkhi.trans (Nat.div_le_self X d)⟩, ⟨hklo, hkhi⟩⟩
    · exact fun h => h.2
  rw [hfilter, Finset.sum_filter]
  refine sum_congr rfl ?_
  intro k _
  by_cases hk : k ∈ Ioc (x / d) (X / d)
  · obtain ⟨hdlo, hdhi⟩ := mem_Ioc.mp hk
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    have hdklo : x < d * k := by
      simpa only [Nat.mul_comm k d] using (Nat.div_lt_iff_lt_mul hdpos).mp hdlo
    have hdkhi : d * k ≤ X := by
      simpa only [Nat.mul_comm k d] using (Nat.le_div_iff_mul_le hdpos).mp hdhi
    have hn2 : 2 ≤ d * k := hx.trans hdklo.le
    have hnY : d * k ≤ Y := hdkhi.trans hXY
    simp only [roughMajorFibre, ite_eq_left hk,
      markedBandPhase_eq_phase_mul_weight hn2 hnY η a]
    ring
  · simp [roughMajorFibre, hk]




theorem roughVaughanLog_major_eq_residue {U x X Z r : ℕ} (Y : ℕ) (hr : 0 < r)
    (hx : 2 ≤ x) (hU : U ≤ x) (hXY : X ≤ Y)
    (B : ℕ → Finset ℕ) (I T : Finset ℕ)
    (η : ℝ) (b : ℤ) (δ : ℝ) :
    roughVaughanLog U x X Z
        (markedBandPhase B I T Y η
          ((b : ℝ) / (r : ℝ) + δ)) =
      ∑ s ∈ range r,
        ∑ d ∈ (Icc 1 U).filter (fun d => d % r = s),
          ((moebius d : ℤ) : ℂ) * rough Z d *
            ∑ k ∈ Icc 1 X,
              majorResidueTwist b r s
                  (fun k => rough Z k * (Real.log (k : ℝ) : ℂ)) k *
                roughMajorFibre x X B I T Y η d k *
                  addPhase (δ * ((d * k : ℕ) : ℝ)) := by
  rw [roughVaughanLog_eq_major_mul Y hx hU hXY B I T η
    ((b : ℝ) / (r : ℝ) + δ)]
  simpa only [Nat.cast_mul, mul_assoc] using
    sum_major_mul_eq_sum_residue hr b δ (Icc 1 U) (Icc 1 X)
      (fun d => ((moebius d : ℤ) : ℂ) * rough Z d)
      (fun k => rough Z k * (Real.log (k : ℝ) : ℂ))
      (roughMajorFibre x X B I T Y η)



theorem typeIProgression_markedBandPhase_eq_reindexed {ι : Type*}
    (s : Finset ι) (y : ι → ℕ) (W : ι → ℂ)
    {B : ℕ → Finset ℕ} (hB : PrimeBands B) (I T : Finset ℕ)
    (η α : ℝ) {x X Y H : ℕ} (hx : 1 ≤ x) (hxX : x ≤ X) (hXY : X ≤ Y)
    (hy : ∀ i ∈ s, 0 < y i) (hH : ∀ a ∈ markingProducts B T, (X - 1) / a ≤ H) :
    (∑ i ∈ s, W i * typeIProgression x X (y i)
        (markedBandPhase B I T Y η α)) =
      addPhase α * ∑ h ∈ Icc 1 H, markedBandCoeff B I T Y η h *
        (∑ a ∈ markingProducts B T, ∑ i ∈ s,
          if h ∈ Ioc ((x - 1) / a) ((X - 1) / a) ∧ y i ∣ a * h + 1 then
            W i * addPhase (α * (a : ℝ) * (h : ℝ)) else 0) := by
  simpa only [typeIProgression] using
    typeI_markedBandPhase_reindex s y W hB I T η α hx hxX hXY hy hH




theorem markedSmall_of_cover {η κ : ℝ} {K : ℕ}
    {P Q R : ℕ → ℕ → ℝ → Prop}
    {V : ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℂ}
    (hcover : ∀ Y x a, R Y x a ↔ P Y x a ∨ Q Y x a)
    (hP : MarkedSmall η κ K P V) (hQ : MarkedSmall η κ K Q V) :
    MarkedSmall η κ K R V := by
  intro N hN T hT ε hε
  filter_upwards [hP N hN T hT ε hε, hQ N hN T hT ε hε] with Y hPY hQY
  intro x X hx a ha
  rcases (hcover Y x a).mp ha with haP | haQ
  · exact hPY x X hx a haP
  · exact hQY x X hx a haQ

end SmoothPred

end


section
namespace SmoothPred

open Finset Filter


def MajorArcWitness (Y M a : ℝ) (b : ℤ) (r : ℕ) (δ : ℝ) : Prop :=
  0 < r ∧ Int.gcd b (r : ℤ) = 1 ∧ (r : ℝ) ≤ M ∧
    δ = a - (b : ℝ) / (r : ℝ) ∧ |Y * δ| ≤ M ∧
    a = (b : ℝ) / (r : ℝ) + δ


def MajorZoneLarge (A : ℝ) (Y x : ℕ) (a : ℝ) : Prop :=
  ∃ (b : ℤ) (r : ℕ) (δ : ℝ),
    MajorArcWitness (Y : ℝ) ((Real.log (Y : ℝ)) ^ (A + 4)) a b r δ ∧
      (Real.log (x : ℝ)) ^ A ≤ r


def MajorZoneSmall (A : ℝ) (Y x : ℕ) (a : ℝ) : Prop :=
  ∃ (b : ℤ) (r : ℕ) (δ : ℝ),
    MajorArcWitness (Y : ℝ) ((Real.log (Y : ℝ)) ^ (A + 4)) a b r δ ∧
      (r : ℝ) < (Real.log (x : ℝ)) ^ A

theorem MajorArcWitness.toMajorArc {Y M a : ℝ} {b : ℤ} {r : ℕ} {δ : ℝ}
    (h : MajorArcWitness Y M a b r δ) : MajorArc Y M a := by
  rcases h with ⟨hr, hcop, hden, hδ, hphase, hdecomp⟩
  refine ⟨b, r, hr, hcop, hden, ?_⟩
  rw [← hδ]
  exact hphase

theorem majorZone_iff_large_or_small {A : ℝ} {Y x : ℕ} {a : ℝ} :
    MajorZone A Y x a ↔ MajorZoneLarge A Y x a ∨ MajorZoneSmall A Y x a := by
  constructor
  · intro h
    rcases h with ⟨b, r, hr, hcop, hden, hphase⟩
    let δ := a - (b : ℝ) / (r : ℝ)
    have hw : MajorArcWitness (Y : ℝ) ((Real.log (Y : ℝ)) ^ (A + 4)) a b r δ :=
      ⟨hr, hcop, hden, rfl, hphase, by dsimp [δ]; ring⟩
    rcases le_or_gt ((Real.log (x : ℝ)) ^ A) (r : ℝ) with hlarge | hsmall
    · exact Or.inl ⟨b, r, δ, hw, hlarge⟩
    · exact Or.inr ⟨b, r, δ, hw, hsmall⟩
  · rintro (⟨b, r, δ, hw, _⟩ | ⟨b, r, δ, hw, _⟩)
    · exact hw.toMajorArc
    · exact hw.toMajorArc



theorem drift_bound_of_majorArcWitness
    {B M Y a : ℝ} {b : ℤ} {r : ℕ} {δ : ℝ}
    (hY : 0 < Y)
    (h : MajorArcWitness Y M a b r δ)
    (hlarge : B ≤ r) (hscale : M ^ 3 ≤ Y) :
    |δ| ≤ 1 / (r : ℝ) ^ 2 := by
  rcases h with ⟨hr, _hcop, hden, hδ, hphase, _hdecomp⟩
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hM : 0 < M := hrR.trans_le hden
  have hdelta : |δ| ≤ M / Y := by
    apply (le_div_iff₀ hY).mpr
    simpa only [abs_mul, abs_of_nonneg hY.le, mul_comm] using hphase
  have hrSq : (r : ℝ) ^ 2 ≤ M ^ 2 := by
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hrR.le, abs_of_nonneg hM.le]
      exact hden)
  have hprod : M * (r : ℝ) ^ 2 ≤ Y := by
    calc
      M * (r : ℝ) ^ 2 ≤ M * M ^ 2 :=
        mul_le_mul_of_nonneg_left hrSq hM.le
      _ = M ^ 3 := by ring
      _ ≤ Y := hscale
  exact hdelta.trans ((div_le_div_iff₀ hY (sq_pos_of_pos hrR)).mpr
    (by simpa only [one_mul] using hprod))

theorem largeMajorZone_typeIApproximation
    {A : ℝ} {Y x : ℕ} {a : ℝ}
    (hB : 0 < (Real.log (x : ℝ)) ^ A) (hY : 0 < (Y : ℝ))
    (hden : (Real.log (Y : ℝ)) ^ (A + 4) ≤
      (x : ℝ) / (Real.log (x : ℝ)) ^ A)
    (hscale : ((Real.log (Y : ℝ)) ^ (A + 4)) ^ 3 ≤ (Y : ℝ))
    (h : MajorZoneLarge A Y x a) :
    TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a := by
  rcases h with ⟨b, r, δ, hw, hrlow⟩
  have habs := drift_bound_of_majorArcWitness hY hw hrlow hscale
  refine ⟨b, r, hw.1, hw.2.1, hrlow, ?_, ?_⟩
  · exact hw.2.2.1.trans hden
  · rw [← hw.2.2.2.1]
    exact habs



theorem eventually_majorLarge_typeI {A : ℝ} (hA : 1 ≤ A) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X : ℕ, BlockRange x X Y → ∀ a : ℝ,
      MajorZoneLarge A Y x a →
        TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((A + 4) * (↑(3:ℕ) : ℝ))
    (show (0:ℝ) < 1 by norm_num)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    tendsto_natCast_atTop_atTop.eventually hs] with Y hloc hpow
  intro x X hx a ha
  have hxY : (x : ℝ) ≤ Y := by exact_mod_cast hx.le.trans hx.end_le
  obtain ⟨hxpos, hlx, hlog, -, -⟩ := hloc x hx.lower hxY
  have hY : 0 < (Y : ℝ) := hxpos.trans_le hxY
  have hL : 1 ≤ Real.log (Y : ℝ) := hlx.trans hlog
  have hLpos : 0 < Real.log (Y : ℝ) := zero_lt_one.trans_le hL
  let M := Real.log (Y : ℝ) ^ (A + 4)
  let B := Real.log (x : ℝ) ^ A
  have hM : 0 < M := Real.rpow_pos_of_pos hLpos _
  have hB : 0 < B := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlx) _
  have hBM : B ≤ M :=
    (Real.rpow_le_rpow (zero_le_one.trans hlx) hlog (zero_le_one.trans hA)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
  have hLM : Real.log (Y : ℝ) ^ (2 : ℕ) ≤ M := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hcube : M ^ 3 ≤ (Y : ℝ) := by
    change ‖Real.log (Y : ℝ) ^ ((A + 4) * (↑(3:ℕ) : ℝ))‖ ≤
      1 * ‖(Y : ℝ) ^ (1 : ℝ)‖ at hpow
    rw [Real.rpow_mul_natCast hLpos.le, one_mul, Real.rpow_one,
      Real.norm_of_nonneg hY.le, Real.norm_of_nonneg (pow_nonneg hM.le 3)] at hpow
    exact hpow
  have hden : M ≤ (x : ℝ) / B := by
    apply (le_div_iff₀ hB).mpr
    refine le_trans ((le_div_iff₀ (pow_pos hLpos 2)).mpr ?_) hx.lower
    calc
      M * B * Real.log (Y : ℝ) ^ (2 : ℕ) ≤ M * M * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBM hM.le) hLM
          (sq_nonneg _) (mul_nonneg hM.le hM.le)
      _ = M ^ 3 := by ring
      _ ≤ (Y : ℝ) := hcube
  exact largeMajorZone_typeIApproximation hB hY hden hcube ha




theorem not_typeIApproximation_zero {x B : ℝ} (hB : 1 < B) :
    ¬ TypeIApproximation x B 0 := by
  rintro ⟨b, r, hr, hcop, hBr, -, herr⟩
  have hr1 : (1:ℝ) < r := hB.trans_le hBr
  have hrpos : (0:ℝ) < r := Nat.cast_pos.mpr hr
  by_cases hb : b = 0
  · subst b
    have hr' : r = 1 := by simpa using hcop
    simp [hr'] at hr1
  · have hnb : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast Int.one_le_abs hb
    rw [zero_sub, abs_neg, abs_div, abs_of_pos hrpos] at herr
    have hsmall : (1:ℝ) / r ≤ 1 / (r:ℝ)^2 :=
      (div_le_div_of_nonneg_right hnb hrpos.le).trans herr
    have hx' := (div_le_div_iff₀ hrpos (sq_pos_of_pos hrpos)).mp hsmall
    nlinarith




theorem markedTypeI_majorLarge_of_scales
    {A κ : ℝ} {K : ℕ} (hReady : MinorIReady A)
    (hκ : 0 < κ) (hκ₁ : κ < 1) (hK : 1 ≤ K) (η : ℝ)
    (hA : 1 ≤ A) :
    MarkedSmall η κ K (MajorZoneLarge A) roughVaughanLog ∧
      MarkedSmall η κ K (MajorZoneLarge A) roughVaughanShort := by
  let P : ℕ → ℕ → ℝ → Prop := fun _ x a =>
    TypeIApproximation (x : ℝ) ((Real.log (x : ℝ)) ^ A) a
  have ht := minorI_markedSmall hReady hκ hκ₁ hK η (P := P) (fun _ _ _ h => h)
  have restrict (V : ℕ → ℕ → ℕ → ℕ → (ℕ → ℂ) → ℂ)
      (hV : MarkedSmall η κ K P V) :
      MarkedSmall η κ K (MajorZoneLarge A) V := by
    intro N hN T hT ε hε
    filter_upwards [hV N hN T hT ε hε, eventually_majorLarge_typeI hA] with Y hy hs
    intro x X hx a ha
    exact hy x X hx a (hs x X hx a ha)
  exact ⟨restrict _ ht.1, restrict _ ht.2⟩

end SmoothPred

end


section
namespace SmoothPred.L5Box
open Filter Finset
open scoped BigOperators Classical

theorem cap_mul_lower {x X M : ℕ} (hm : 1 ≤ M) (hmx : M ≤ x) (hx : x ≤ X) :
    x ≤ M * dyadicCofactorCap X M := by
  unfold dyadicCofactorCap
  rcases le_total (2*X/M) X with h|h
  · rw [min_eq_left h]
    have he := Nat.div_add_mod (2*X) M
    have hr := Nat.mod_lt (2*X) hm
    omega
  · rw [min_eq_right h]
    exact hx.trans (Nat.le_mul_of_pos_left _ hm)

theorem dyadicA_range {M : ℕ} (_hm : 1 ≤ M) (S : Finset ℕ) :
    dyadicBandSlice S M ⊆ Ico (M/2+1) (M/2+1+(M/2+1)) := by
  intro a ha
  obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_inter.mp ha).2
  exact mem_Ico.mpr ⟨by omega, by omega⟩

theorem eventually_exp_lower {κ s : ℝ} (hκ : 0 < κ) (hs : 2 ≤ s) (d : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      4 * (Real.log (x:ℝ)^s)^d ≤ Real.exp (bandWidth κ x) := by
  let C := Real.log 4 + s*(d:ℝ)
  have h4 := Real.log_pos (show (1:ℝ)<4 by norm_num)
  have hs0 : 0 < s := by linarith
  have hc : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop hκ).bound (inv_pos.mpr hc)),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1, ht.eventually_gt_atTop 0]
    with x hx hll hl
  let L := Real.log (x:ℝ)
  have h1 : 1 ≤ Real.log L := hll
  have h0 : 0 < L := hl
  change ‖Real.log L‖ ≤ C⁻¹ * ‖L^κ‖ at hx
  rw [Real.norm_of_nonneg (zero_le_one.trans h1), Real.norm_of_nonneg
    (Real.rpow_nonneg h0.le _)] at hx
  have hu := (le_inv_mul_iff₀ hc).mp hx
  change 4 * (L^s)^d ≤ Real.exp (L^κ)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_mul (by norm_num)
    (by positivity),Real.log_pow,Real.log_rpow h0,Real.log_exp]
  unfold C at hu
  nlinarith only [hu,h1,h4]

theorem eventually_Farey_cap :
    ∀ᶠ x : ℕ in atTop, ∀ M Q H : ℕ, 0 < M → 0 < Q → Q ≤ x →
      x ≤ M*H → ((M * Q^2 : ℕ):ℝ) ≤ (x:ℝ)^(9/10:ℝ) →
      (Q:ℝ)^2*(1+2*Real.log Q) ≤ H := by
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).bound
    (show (0:ℝ)<1/3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, ht.eventually_ge_atTop 1]
    with x hs hl M Q H hm hq hqx hxH hmq
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hq.trans_le hqx
  have hq0 : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  change ‖Real.log (x:ℝ)‖ ≤ 1/3 * ‖(x:ℝ)^(1/10:ℝ)‖ at hs
  rw [Real.norm_of_nonneg (zero_le_one.trans hl),Real.norm_of_nonneg
    (Real.rpow_nonneg hx0.le _)] at hs
  have hlq := Real.log_le_log hq0 (by exact_mod_cast hqx : (Q:ℝ) ≤ x)
  have hh : 1+2*Real.log Q ≤ (x:ℝ)^(1/10:ℝ) := by linarith
  rw [Nat.cast_mul,Nat.cast_pow] at hmq
  apply (mul_le_mul_iff_of_pos_left hm0).mp
  rw [← mul_assoc]
  refine (mul_le_mul hmq hh (by have := Real.log_natCast_nonneg Q; positivity)
    (by positivity)).trans ?_
  rw [← Real.rpow_add hx0, show (9/10:ℝ)+1/10=1 by norm_num,Real.rpow_one]
  exact_mod_cast hxH

theorem eventually_cap_lower {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X : ℕ, BlockRange x X Y →
      ∀ M H : ℕ, (M:ℝ) ≤ 2 * (x:ℝ)^(η/10) → x ≤ M*H →
      (Y:ℝ)^(1-η/5) ≤ H := by
  have he : 0 < η/10 := by positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 he).bound (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, eventually_gt_atTop (1:ℕ)]
    with Y hs hy x X hx M H hm hxH
  have hy0 : 1 < (Y:ℝ) := by exact_mod_cast hy
  have hy' := zero_lt_one.trans hy0
  have hl := Real.log_pos hy0
  have hxY : (x:ℝ) ≤ Y := by exact_mod_cast hx.le.trans hx.end_le
  change ‖Real.log (Y:ℝ)^(2:ℝ)‖ ≤ 1/2 * ‖(Y:ℝ)^(η/10)‖ at hs
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy'.le _)] at hs
  have hh : (Y:ℝ) ≤ ((M:ℝ)*H) * Real.log (Y:ℝ)^2 :=
    ((div_le_iff₀ (sq_pos_of_pos hl)).mp hx.lower).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hxH) (sq_nonneg _))
  have hm' := hm.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Nat.cast_nonneg _) hxY he.le) zero_le_two)
  have hu := hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg H)) hs
    (sq_nonneg _) (by positivity))
  apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hy' (η/5))).mp
  rw [← Real.rpow_add hy',sub_add_cancel,Real.rpow_one]
  refine hu.trans_eq ?_
  rw [show η/5=η/10+η/10 by ring, Real.rpow_add hy']
  ring


theorem eventually_phase_budget {A : ℝ} (ha : 1 ≤ A) :
    ∀ᶠ Y : ℕ in atTop, ∀ x X : ℕ, BlockRange x X Y →
      ∀ α : ℝ, MajorZone A Y x α →
      ∃ b : ℤ, ∃ m : ℕ, ∃ δ : ℝ, α = (b:ℝ)/m + δ ∧ 0 < m ∧
        (m:ℝ) ≤ Real.log (x:ℝ)^(A+5) ∧ 1+4*Real.pi*|(Y:ℝ)*δ| ≤ Real.log (x:ℝ)^(A+5) := by
  let C := (2:ℝ)^(A+4)
  have hc : 0 < C := by unfold C; positivity
  have hp := Real.pi_pos
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_local_log_bounds,
    eventually_block_start (ht.eventually_ge_atTop (1+C+4*Real.pi*C))]
    with Y hy hl x X hx α hα
  obtain ⟨b,m,hm,_,hmY,hδ⟩ := hα
  have hxY : (x:ℝ) ≤ Y := by exact_mod_cast hx.le.trans hx.end_le
  obtain ⟨_,hx1,hxy,hyx,_⟩ := hy x hx.lower hxY
  have hlx := hl x X hx
  have h0 : 0 ≤ A+4 := by linarith
  have hupper : Real.log (Y:ℝ)^(A+4) ≤ C * Real.log (x:ℝ)^(A+4) := by
    unfold C
    rw [← Real.mul_rpow zero_le_two (zero_le_one.trans hx1)]
    exact Real.rpow_le_rpow (zero_le_one.trans (hx1.trans hxy)) hyx h0
  have hx4 := Real.one_le_rpow hx1 h0
  have h5 : Real.log (x:ℝ)^(A+5) = Real.log (x:ℝ)*Real.log (x:ℝ)^(A+4) := by
    rw [show A+5=1+(A+4) by ring,Real.rpow_add (zero_lt_one.trans_le hx1),Real.rpow_one]
  have hh : 1+C+4*Real.pi*C ≤ Real.log (x:ℝ) := hlx
  refine ⟨b,m,α - (b:ℝ)/m, by ring, hm, ?_, ?_⟩
  · rw [h5]
    exact (hmY.trans hupper).trans
      (mul_le_mul_of_nonneg_right (by have : 0 ≤ 4*Real.pi*C := (by positivity); linarith)
        (zero_le_one.trans hx4))
  · rw [h5]
    have h1 := mul_le_mul_of_nonneg_left (hδ.trans hupper) (by positivity : 0 ≤ 4*Real.pi)
    have h2 := mul_le_mul_of_nonneg_right hh (zero_le_one.trans hx4)
    have h3 : 0 ≤ C * Real.log (x:ℝ)^(A+4) := mul_nonneg hc.le (zero_le_one.trans hx4)
    linarith only [hx4,h1,h2,h3]

theorem eventually_dyadic_price {s K : ℝ} (hs : 2 ≤ s) (hK : 0 < K) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ, 1 ≤ M → M ≤ x →
      K * (4 * (x:ℝ) / (Real.log (x:ℝ)^s)^6) * (1+Real.log (M:ℝ)/Real.log 2) ≤
        (x:ℝ)/(Real.log (x:ℝ))^8 := by
  have hl2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have ht : Tendsto (fun x : ℕ => Real.log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4*K*(1+1/Real.log 2)), ht.eventually_ge_atTop 1]
    with x hc h1 M hm hmX
  let L := Real.log (x:ℝ)
  have hL : 1 ≤ L := h1
  have h0 := zero_lt_one.trans_le hL
  have hs' : L^12 ≤ (L^s)^6 := by
    rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast; linarith
  have hlog : Real.log (M:ℝ) ≤ L := Real.log_le_log
    (by exact_mod_cast hm : (0:ℝ)<M) (by exact_mod_cast hmX)
  have hu : 1+Real.log (M:ℝ)/Real.log 2 ≤ (1+1/Real.log 2)*L := by
    have h := div_le_div_of_nonneg_right hlog hl2.le
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add hL h
  have hBudget : 4*K*(1+1/Real.log 2) ≤ L := hc
  have h3 : L^2 ≤ L^4 := pow_le_pow_right₀ hL (by norm_num)
  calc
    _ ≤ K*(4*(x:ℝ)/L^12)*((1+1/Real.log 2)*L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hs') hK.le) hu
        (by have := Real.log_natCast_nonneg M; positivity) (by positivity)
    _ = (x:ℝ)*(4*K*(1+1/Real.log 2)*L)/L^12 := by ring
    _ ≤ (x:ℝ)*L^4/L^12 := by
      have hh := (mul_le_mul_of_nonneg_right hBudget h0.le).trans
        (by rw [← pow_two]; exact h3 : L * L ≤ L^4)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _ = (x:ℝ)/L^8 := by field_simp

end SmoothPred.L5Box

end
