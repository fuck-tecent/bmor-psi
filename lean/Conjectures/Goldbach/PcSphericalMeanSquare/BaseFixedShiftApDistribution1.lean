import Conjectures.Goldbach.PcSphericalMeanSquare.BaseErhPrimeMobiusFourier
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseSingleStepFourierMoments4

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem chooseL {Y X J T q : ℕ} (hJ : 1 ≤ J) (hJX : X ≤ J * T)
    (hq : 1 ≤ q) (hqJ : q ≤ J) (hYJ : 1000 * J ≤ Y) (hYX : Y ≤ X) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ Y / 100 ∧ 2 * L ≤ q * T ∧ q * Y ≤ 2000 * L * J := by
  let L := q * Y / (1000 * J)
  have hpos : 0 < 1000 * J := by omega
  have hL : 1 ≤ L := (Nat.le_div_iff_mul_le hpos).mpr (by
    rw [one_mul]
    exact hYJ.trans (Nat.le_mul_of_pos_left Y hq))
  have hlow : L * (1000 * J) ≤ q * Y := Nat.div_mul_le_self _ _
  have hup : q * Y < (L+1) * (1000 * J) :=
    (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self L)
  refine ⟨L,hL,?_,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow,Nat.mul_le_mul_right Y hqJ,Nat.zero_le (L * J)]
  · apply Nat.le_of_mul_le_mul_right _ hJ
    nlinarith only [hlow, Nat.mul_le_mul_left q (hYX.trans hJX), Nat.zero_le (L*J)]
  · nlinarith only [hup, Nat.mul_le_mul_right J hL]

set_option maxHeartbeats 600000 in
theorem segment (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J T q m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ J * T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * T) → 1000 * J ≤ Y → m ≤ Y → Y ≤ X → Y / 2 ≤ A → A ≤ Y →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨C,hC,hS⟩ := selberg_windows grh
  obtain ⟨D,hD,hP⟩ := err_sums grh
  refine ⟨100 * Real.sqrt C + 40*D,by positivity,?_⟩
  intro X J T q m _ χ β A Y hX hJX hq hqJ hβ hYJ hYT hYX hA hAY
  have hJ := hq.trans hqJ
  have hqY : m ≤ Y := by omega
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  obtain ⟨L,hL,hLY,hLq,hqL⟩ := chooseL hJ hJX hq hqJ hYJ hYX
  have hl : |β| ≤ 1 / (2 * (L:ℝ)) := by
    have hLp : (0 : ℝ) < L := by exact_mod_cast hL
    exact hβ.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hLq))
  have hs := smooth_block (f := err χ) (A := A) (B := Y)
    (H := D * Real.sqrt Y * logs X ^ 3) (by positivity) hAY hL hl
    (fun n hn hn' => hP X Y m χ n hX hYX hqY (by omega) (by omega))
  apply combine_windows hC.le hD.le hR hL hqJ hqL
  refine hs.trans (add_le_add (window_l1 hC.le hR ?_) le_rfl)
  refine (hS m χ A Y L (by omega) hqY hL hLY hA).trans ?_
  have h1 : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have h3 : Real.log (4 * (Y:ℝ) + 2) ≤ logs X := small_log hX (by positivity) (by nlinarith)
  have h4 : 0 ≤ Real.log (4 * (Y:ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  gcongr

theorem interval (grh : SingleN2sSelberg.GRHProp) :
    ∃ E : ℝ, 0 < E ∧ ∀ (X J T q m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
      (β : ℝ) (A Y : ℕ), 10 ≤ X → X ≤ J * T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q : ℝ) * T) → 1000 * J ≤ A → m ≤ A → Y ≤ X →
      Real.sqrt q * ‖block (err χ) β A Y‖ ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by
  obtain ⟨E,hE,h⟩ := segment grh
  refine ⟨4*E, by positivity, ?_⟩
  intro X J T q m _ χ β A Y hX hJX hq hqJ hβ hAJ hAT hYX
  have hR : 0 ≤ logs X := le_trans zero_le_one (one_le_logs hX)
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    by_cases hy : Y ≤ A
    · rw [block, Ioc_eq_empty (not_lt.mpr hy), sum_empty, norm_zero, mul_zero]
      positivity
    have hseg := h X J T q m χ β (max A (Y/2)) Y hX hJX hq hqJ hβ (by omega) (by omega) hYX
      (by omega) (by omega)
    by_cases ha : Y / 2 ≤ A
    · rw [max_eq_left ha] at hseg
      refine hseg.trans ?_
      have hnn : 0 ≤ E * Real.sqrt J * Real.sqrt Y * logs X ^ 3 := by positivity
      linarith only [hnn]
    rw [max_eq_right (by omega : A ≤ Y / 2)] at hseg
    have hprev := ih (Y / 2) (by omega) (by omega)
    rw [← join_blocks _ _ (by omega : A ≤ Y / 2) (by omega : Y / 2 ≤ Y)]
    have hsum := mul_le_mul_of_nonneg_left (norm_add_le (block (err χ) β A (Y/2))
        (block (err χ) β (Y/2) Y)) (Real.sqrt_nonneg q)
    have hh := mul_le_mul_of_nonneg_right (halve Y)
      (show 0 ≤ E * Real.sqrt J * logs X ^ 3 by positivity)
    linarith only [hsum,hseg,hprev,hh]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {Q : ℕ} [NeZero Q]

def classes (Q m v : ℕ) := (range Q).filter (fun t => t.Coprime Q ∧ Nat.ModEq m t v)

def gauss (S : Finset ℕ) (a : ℤ) (χ : DirichletCharacter ℂ Q) :=
  ∑ r ∈ S, ee ((a:ℝ) * r / Q) * χ ((r : ZMod Q)⁻¹)

theorem orthChar {r : ℕ} (hr : r < Q) (hc : r.Coprime Q) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, χ ((r : ZMod Q)⁻¹) * χ (n : ZMod Q) =
      if r = Nat.mod n Q then (Q.totient : ℂ) else 0 := by
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  simp only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hr]
  rfl

theorem expand {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    (a : ℤ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ Q, gauss S a χ * χ (n : ZMod Q) =
      if Nat.mod n Q ∈ S then ee ((a:ℝ) * n / Q) * Q.totient else 0 := by
  simp only [gauss,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ r ∈ S, ee ((a:ℝ) * r / Q) *
          (if r = Nat.mod n Q then (Q.totient : ℂ) else 0) := by
      refine sum_congr rfl fun r hr => ?_
      rw [← mul_sum,orthChar (hS r hr).1 (hS r hr).2]
    _ = _ := by
      simp only [mul_ite,mul_zero,sum_ite_eq']
      let k := n / Q
      have h : (a:ℝ) * n / Q = (a:ℝ) * ↑(Nat.mod n Q) / Q + ↑(a * (↑k : ℤ)) := by
        have hq : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
        have hj : (↑(Nat.mod n Q):ℝ) + Q * (k:ℝ) = n := by exact_mod_cast Nat.mod_add_div n Q
        push_cast
        field_simp
        linear_combination - (a:ℝ) * hj
      rw [h,ee_add_int]

omit [NeZero Q] in
theorem char_conj {r : ℕ} (hr : r.Coprime Q) (χ : DirichletCharacter ℂ Q) :
    conj (χ ((r : ZMod Q)⁻¹)) = χ (r : ZMod Q) := by
  have hu := (ZMod.isUnit_iff_coprime r Q).mpr hr
  have h : χ (r : ZMod Q) * χ ((r : ZMod Q)⁻¹) = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit _ hu,map_one]
  have hn : ‖χ (r : ZMod Q)‖ = 1 := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu, χ.unit_norm_eq_one]
  have he : χ ((r : ZMod Q)⁻¹) = conj (χ (r : ZMod Q)) := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖χ (r : ZMod Q)‖ ≠ 0 by rw [hn]; exact one_ne_zero))
    rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    simp
  rw [he,starRingEnd_self_apply]

theorem gauss_energy {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    (a : ℤ) :
    ∑ χ : DirichletCharacter ℂ Q, ‖gauss S a χ‖ ^ 2 = (S.card : ℝ) * Q.totient := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  let G := fun χ : DirichletCharacter ℂ Q => gauss S a χ
  calc
    _ = ∑ χ, ∑ r ∈ S, conj (ee ((a:ℝ)*r/Q)) * (G χ * χ (r : ZMod Q)) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      change G χ * conj (∑ r ∈ S, ee ((a:ℝ)*r/Q) * χ ((r : ZMod Q)⁻¹)) = _
      rw [map_sum,mul_sum]
      exact sum_congr rfl fun r hr => by rw [map_mul,char_conj (hS r hr).2]; ring
    _ = ∑ _r ∈ S, (Q.totient : ℂ) := by
      rw [sum_comm]
      refine sum_congr rfl fun r hr => ?_
      dsimp only [G]
      rw [← mul_sum,expand hS,show Nat.mod r Q = r from Nat.mod_eq_of_lt (hS r hr).1,
        ite_eq_left hr,← mul_assoc,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_ee]
      simp
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem gauss_bound {S : Finset ℕ} (hS : ∀ r ∈ S, r < Q ∧ r.Coprime Q)
    {q : ℕ} (_hq : 1 ≤ q) (hs : S.card ≤ q) (a : ℤ)
    (F : DirichletCharacter ℂ Q → ℂ)
    {T : ℝ} (hT : 0 ≤ T) (h : ∀ χ, Real.sqrt q * ‖F χ‖ ≤ T) :
    ‖(1 / (Q.totient : ℂ)) * ∑ χ, gauss S a χ * F χ‖ ≤ T := by
  have hp : 0 < (Q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hsq : (S.card:ℝ) * ∑ χ, ‖F χ‖ ^ 2 ≤ Q.totient * T ^ 2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ Q, T ^ 2 := by
        apply sum_le_sum
        intro χ _
        have hh := pow_le_pow_left₀ (by positivity) (h χ) 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hh
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (S.card:ℝ) ≤ q)
          (sq_nonneg _)).trans hh
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q]
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ (fun χ => ‖gauss S a χ‖) (fun χ => ‖F χ‖)).trans ?_
  rw [gauss_energy hS, mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hsq hp.le]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem ee_eq {x : ℝ} (he : ee x = 1) : ∃ k : ℤ, x = k := by
  rw [ee,Complex.exp_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  have hn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨k,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_intCast]
  apply mul_right_cancel₀ hn
  linear_combination hk

theorem ee_div_one {q : ℕ} (hq : 0 < q) {a : ℤ}
    (h : ee ((a:ℝ)/q) = 1) : (q:ℤ) ∣ a := by
  obtain ⟨k,hk⟩ := ee_eq h
  have ha := (div_eq_iff (by positivity : (q:ℝ) ≠ 0)).mp hk
  exact ⟨k,by rw [mul_comm]; exact_mod_cast ha⟩

theorem cyclic {q : ℕ} (f : ℕ → ℂ) (hf : ∀ i, f (i+q) = f i) (t : ℕ) :
    ∑ i ∈ range q, f (i+t) = ∑ i ∈ range q, f i := by
  have h₁ := sum_range_add f t q
  rw [add_comm t q,sum_range_add] at h₁
  simp only [add_comm q,add_comm t,hf] at h₁
  linear_combination -h₁

theorem geom_ortho {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ i ∈ range q, ee ((a:ℝ)/q*i) = if (q:ℤ) ∣ a then (q:ℂ) else 0 := by
  have hq' : (q:ℝ) ≠ 0 := by positivity
  by_cases hd : (q:ℤ) ∣ a
  · rw [ite_eq_left hd]
    obtain ⟨k,rfl⟩ := hd
    have he (i : ℕ) : ee (((↑q * k : ℤ):ℝ)/q*i) = 1 := by
      rw [show (((↑q * k : ℤ):ℝ)/q*i) = ((k * (i:ℤ) : ℤ):ℝ) by push_cast; field_simp, ee_int]
    simp only [he,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [ite_eq_right hd]
  let f := fun i : ℕ => ee ((a:ℝ)/q*i)
  have hp : ∀ i, f (i+q) = f i := by
    intro i
    dsimp [f]
    rw [Nat.cast_add,mul_add,div_mul_cancel₀ _ hq',ee_add_int]
  have hc := cyclic f hp 1
  have he (i : ℕ) : f (i+1) = f i * ee ((a:ℝ)/q) := by
    simp [f,mul_add,ee_add]
  simp only [he,← sum_mul] at hc
  exact (mul_eq_zero.mp (show (∑ i ∈ range q, f i) * (ee ((a:ℝ)/q) - 1) = 0 by
    rw [mul_sub,hc,mul_one,sub_self])).resolve_right
      (sub_ne_zero.mpr fun h => hd (ee_div_one hq h))

theorem cop_mu {q : ℕ} (hq : 0 < q) (x : ℕ) :
    (if x.Coprime q then (1:ℂ) else 0) =
    ∑ t ∈ q.divisors, if t ∣ x then ((moebius t : ℤ):ℂ) else 0 := by
  have he : q.divisors.filter (fun t => t ∣ x) = (x.gcd q).divisors := by
    ext t
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have h := (Nat.gcd_pos_of_pos_right x hq).ne'
    have h' := hq.ne'
    tauto
  rw [← sum_filter,he,← Int.cast_sum,← coe_zeta_mul_apply,coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  simp only [Nat.coprime_iff_gcd_eq_one]
  split <;> simp

def ph (m q v : ℕ) (a : ℤ) (i : ℕ) :=
  ee ((a:ℝ) * (↑(v + m*i : ℕ)) / (↑(m*q : ℕ)))

theorem ph_add {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (v : ℕ) (a : ℤ) (i t : ℕ) :
    ph m q v a (i+t) = ph m q v a i * ee (((a * (t:ℤ) : ℤ):ℝ)/q) := by
  unfold ph
  rw [← ee_add]
  congr 1
  push_cast
  field_simp
  ring

theorem sum_cancel {m q t : ℕ} (hm : 0 < m) (hq : 0 < q) {a : ℤ}
    (ha : a.natAbs.Coprime q) (v : ℕ) (ht : t ∣ q) (hne : t ≠ q) :
    ∑ i ∈ range q, (if t ∣ v+m*i then ph m q v a i else 0) = 0 := by
  let f := fun i : ℕ => if t ∣ v+m*i then ph m q v a i else 0
  have he (i l : ℕ) (hl : t ∣ l) : f (i+l) = f i * ee (((a * (l:ℤ) : ℤ):ℝ)/q) := by
    dsimp only [f]
    rw [ph_add hm hq,mul_add,← add_assoc,ite_mul,zero_mul]
    simp only [Nat.dvd_add_left (dvd_mul_of_dvd_right hl m)]
  have hp (i : ℕ) : f (i+q) = f i := by
    rw [he _ _ ht,show (((a * (q:ℤ) : ℤ):ℝ)/q) = (a:ℝ) by push_cast; field_simp,
      ee_int,mul_one]
  have h := cyclic f hp t
  simp only [he _ _ (dvd_refl t),← sum_mul] at h
  have hn : ee (((a * (t:ℤ) : ℤ):ℝ)/q) ≠ 1 := by
    intro h1
    have hc : IsCoprime (q:ℤ) a :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha.symm)
    exact hne (Nat.dvd_antisymm ht (Int.natCast_dvd_natCast.mp
      (hc.dvd_of_dvd_mul_left (ee_div_one hq h1))))
  exact (mul_eq_zero.mp (show (∑ i ∈ range q, f i) *
    (ee (((a * (t:ℤ) : ℤ):ℝ)/q) - 1) = 0 by
      rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hn)

theorem class_param {m v q : ℕ} (hv : v < m) (f : ℕ → ℂ) :
    ∑ r ∈ classes (m*q) m v, f r =
      ∑ i ∈ range q, if (v+m*i).Coprime (m*q) then f (v+m*i) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => v+m*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [mem_filter,mem_range] at hi
    have h := Nat.mul_le_mul_left m hi.1
    rw [Nat.mul_succ] at h
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hi.2,Nat.add_modulus_mul_modEq_iff.mpr .rfl⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel he)
  · intro r hr
    obtain ⟨hr,hc,he⟩ := mem_filter.mp hr
    have hl : v ≤ r := by
      have hh : Nat.mod r m = v := Eq.trans he (Nat.mod_eq_of_lt hv)
      exact hh ▸ Nat.mod_le _ _
    obtain ⟨i,rfl⟩ := (Nat.modEq_iff_exists_eq_add hl).mp he.symm
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,hc⟩,rfl⟩
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt (mem_range.mp hr))

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem classes_spec {Q m v : ℕ} {r : ℕ} (hr : r ∈ classes Q m v) :
    r < Q ∧ r.Coprime Q :=
  ⟨mem_range.mp (mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩

theorem classes_card {m q v : ℕ} (hv : v < m) :
    (classes (m*q) m v).card ≤ q := by
  let s := (range q).filter (fun i => (v+m*i).Coprime (m*q))
  have he := class_param (q := q) hv (fun _ => 1)
  rw [← sum_filter] at he
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  exact le_trans (le_of_eq (by exact_mod_cast he : (classes (m*q) m v).card = s.card))
    ((card_filter_le _ _).trans (card_range q).le)

def lead (m q v : ℕ) (a : ℤ) :=
  ∑ r ∈ classes (m*q) m v, ee ((a:ℝ)*r/↑(m*q : ℕ))

def amp (m q v : ℕ) (a : ℤ) := lead m q v a / (↑(m*q).totient : ℂ)

theorem gauss_one {m q : ℕ} [NeZero (m*q)] (v : ℕ) (a : ℤ) :
    gauss (classes (m*q) m v) a (1 : DirichletCharacter ℂ (m*q)) = lead m q v a := by
  refine sum_congr rfl fun r hr => ?_
  have h := (ZMod.isUnit_iff_coprime _ _).mpr (classes_spec hr).2
  rw [MulChar.one_apply (show IsUnit ((r : ZMod (m*q))⁻¹) from
    IsUnit.of_mul_eq_one_right _ (ZMod.mul_inv_of_unit _ h)),mul_one]

theorem lead_eval {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    lead m q v a = ((moebius q : ℤ):ℂ) *
      ∑ i ∈ (range q).filter (fun i => q ∣ v+m*i), ph m q v a i := by
  have hm : 0 < m := by omega
  rw [lead,class_param hv]
  calc
    _ = ∑ t ∈ q.divisors, ((moebius t : ℤ):ℂ) *
        ∑ i ∈ range q, if t ∣ v+m*i then ph m q v a i else 0 := by
      simp only [mul_sum]
      conv => rhs; rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.coprime_mul_iff_right,Nat.coprime_add_mul_left_left,ite_and]
      rw [ite_eq_left hc]
      change (if (v+m*i).Coprime q then ph m q v a i else 0) = _
      have h := congrArg (fun z : ℂ => z * ph m q v a i) (cop_mu hq (v+m*i))
      simpa only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_mul] using h
    _ = _ := by
      rw [sum_eq_single_of_mem q (Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne'⟩),sum_filter]
      intro t ht hne
      rw [sum_cancel hm hq ha v (Nat.mem_divisors.mp ht).1 hne,mul_zero]

theorem lead_one {m v : ℕ} (hv : v < m) (hc : v.Coprime m) : lead m 1 v 0 = 1 := by
  rw [lead_eval hv hc (by decide) (by simp)]
  simp [ph,ee_zero]

theorem lead_spec {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ‖lead m q v a‖ ≤ 1 ∧ (lead m q v a ≠ 0 → q.Coprime m) := by
  rw [lead_eval hv hc hq ha]
  let s := (range q).filter (fun i => q ∣ v+m*i)
  by_cases h : s.Nonempty
  · obtain ⟨i,hi⟩ := h
    have hqm : q.Coprime m := (Nat.coprime_add_mul_left_left v m i |>.mpr hc).coprime_dvd_left
      (mem_filter.mp hi).2
    have hs : s.card ≤ 1 := by
      rw [card_le_one_iff]
      intro j k hj hk
      obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
      obtain ⟨hk₁,hk₂⟩ := mem_filter.mp hk
      have he := hj₂.modEq_zero_nat.trans hk₂.zero_modEq_nat
      have hjk := Nat.ModEq.cancel_left_of_coprime hqm.gcd_eq_one
        (Nat.ModEq.add_left_cancel' v he)
      exact hjk.eq_of_lt_of_lt (mem_range.mp hj₁) (mem_range.mp hk₁)
    refine ⟨?_,fun _ => hqm⟩
    rw [norm_mul,Complex.norm_intCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_moebius_le_one (n := q))).trans ?_
    refine (norm_sum_le _ _).trans ?_
    simp only [ph,norm_ee,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  · unfold s at h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty,mul_zero]
    simp

theorem amp_bound {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ‖amp m q v a‖ ≤ 1 / ((m*q).totient : ℝ) := by
  rw [amp,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (lead_spec hv hc hq ha).1 (by positivity)

theorem amp_le_one {m q v : ℕ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) {a : ℤ} (ha : a.natAbs.Coprime q) : ‖amp m q v a‖ ≤ 1 := by
  apply (amp_bound hv hc hq ha).trans
  have hh := Nat.totient_pos.mpr (Nat.mul_pos (by omega : 0 < m) hq)
  have h : (1:ℝ) ≤ (m*q).totient := by exact_mod_cast hh
  exact div_le_one_of_le₀ h (by positivity)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def ap (m v : ℕ) (f : ℕ → ℂ) (n : ℕ) := if Nat.ModEq m n v then f n else 0

def four (X : ℕ) (f : ℕ → ℂ) (θ : ℝ) := ∑ n ∈ range X, ee (θ*n) * f n

def kernel (X : ℕ) (θ : ℝ) := ∑ n ∈ range X, ee (θ*n)

theorem class_mem {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (n v : ℕ) :
    Nat.mod n (m*q) ∈ classes (m*q) m v ↔ n.Coprime (m*q) ∧ Nat.ModEq m n v := by
  have he := Nat.mod_modEq n (m*q)
  have hm' := he.of_dvd (dvd_mul_right m q)
  rw [classes,mem_filter,mem_range,Nat.coprime_iff_gcd_eq_one,show (Nat.mod n (m*q)).gcd (m*q) = n.gcd (m*q) from he.gcd_eq,
    Nat.coprime_iff_gcd_eq_one,and_iff_right (show Nat.mod n (m*q) < m*q from Nat.mod_lt n (Nat.mul_pos hm hq))]
  exact and_congr_right fun _ => ⟨fun h => hm'.symm.trans h,fun h => hm'.trans h⟩

theorem ap_char {m q : ℕ} [NeZero (m*q)] (hm : 0 < m) (hq : 0 < q)
    (a : ℤ) (v : ℕ) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    ee (((a:ℝ)/↑(m*q : ℕ) + β)*n) * ap m v (good (m*q)) n -
        amp m q v a * ee (β*n) =
      (1 / ((m*q).totient : ℂ)) * ∑ χ : DirichletCharacter ℂ (m*q),
        gauss (classes (m*q) m v) a χ * (ee (β*n) * err χ n) := by
  let G := fun χ : DirichletCharacter ℂ (m*q) => gauss (classes (m*q) m v) a χ
  have he := expand (Q := m*q) (S := classes (m*q) m v)
    (fun _ hr => classes_spec hr) a n
  simp only [class_mem hm hq] at he
  have hp : ((m*q).totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.mul_pos hm hq)).ne'
  have hid : ∑ χ : DirichletCharacter ℂ (m*q), G χ * (ee (β*n) * err χ n) =
      (∑ χ, G χ * χ (n : ZMod (m*q))) * (ee (β*n) * vm n) -
        G 1 * ee (β*n) := by
    rw [sum_mul]
    have H : G 1 * ee (β*n) = ∑ χ, if χ = 1 then G χ * ee (β*n) else 0 := by simp
    rw [H,← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    rw [err,ite_eq_right hn.ne',vm]
    split <;> ring
  dsimp only [G] at hid
  rw [hid,he,gauss_one,show (((a:ℝ)/↑(m*q : ℕ) + β)*n) =
      (a:ℝ)*n/↑(m*q : ℕ) + β*n by ring,ee_add,amp,ap,good]
  simp only [ite_and]
  split_ifs <;> field_simp <;> ring

theorem ap_good {m q : ℕ} [NeZero (m*q)] (hm : 0 < m) (hq : 0 < q)
    (a : ℤ) (v : ℕ) (β : ℝ) (A B : ℕ) :
    block (ap m v (good (m*q))) ((a:ℝ)/↑(m*q : ℕ) + β) A B -
      amp m q v a * geom A B β =
      (1 / ((m*q).totient : ℂ)) * ∑ χ : DirichletCharacter ℂ (m*q),
        gauss (classes (m*q) m v) a χ * block (err χ) β A B := by
  unfold block geom
  rw [mul_sum,← sum_sub_distrib]
  have hp := fun n (hn : n ∈ Ioc A B) => ap_char hm hq a v β
    (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1)
  rw [sum_congr rfl hp,← mul_sum,sum_comm]
  simp only [mul_sum]

theorem ap_pp : ∃ D : ℝ, 0 < D ∧ ∀ (m q v X A B : ℕ) (θ : ℝ),
    0 < m → 0 < q → m*q ≤ A → B ≤ X →
    ‖block (ap m v pw) θ A B - block (ap m v (good (m*q))) θ A B‖ ≤ D * Real.sqrt X := by
  obtain ⟨D,hD,h⟩ := SingleN2sMain.exists_prime_power_sum_le
  refine ⟨D,hD,?_⟩
  intro m q v X A B θ hm hq hA hB
  unfold block
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (h X))
  calc
    _ ≤ ∑ n ∈ Ioc A B, if ¬ n.Prime then vonMangoldt n else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases hp : n.Prime
      · have hc := hp.coprime_iff_not_dvd.mpr (fun h' =>
          not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos hm hq) h') (hA.trans_lt (mem_Ioc.mp hn).1))
        unfold ap good
        rw [ite_eq_left hc]
        simp [pw,vm,hp,vonMangoldt_apply_prime hp]
      · have hnn := vonMangoldt_nonneg (n := n)
        unfold ap good
        split_ifs <;> simp [pw,vm,hp,hnn,norm_ee,abs_of_nonneg hnn]
    _ ≤ _ := by
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_filter,mem_Ioc] at hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hn.2⟩
      · exact fun _ _ _ => vonMangoldt_nonneg

theorem ap_large (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m q v X J T A B : ℕ) (a : ℤ) (β : ℝ),
      v < m → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → B ≤ X →
      ‖block (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) A B - amp m q v a * geom A B β‖ ≤
        C * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨D,hD,h₁⟩ := ap_pp
  obtain ⟨E,hE,h₂⟩ := interval grh
  refine ⟨D+E,by positivity,?_⟩
  intro m q v X J T A B a β hv hx hxt hq hqj hβ hj ha hb
  have hm : 0 < m := by omega
  have : NeZero (m*q) := ⟨(Nat.mul_pos hm hq).ne'⟩
  have hr := one_le_logs hx
  have hr' := zero_le_one.trans hr
  let θ := (a:ℝ)/↑(m*q : ℕ) + β
  refine (norm_sub_le_norm_sub_add_norm_sub _ (block (ap m v (good (m*q))) θ A B) _).trans ?_
  rw [add_mul,add_mul,add_mul]
  apply add_le_add
  · apply (h₁ m q v X A B θ hm hq ha hb).trans
    have hh : 1 ≤ Real.sqrt J := Real.one_le_sqrt.mpr (by exact_mod_cast hq.trans hqj)
    calc
      _ = D * 1 * Real.sqrt X * (1:ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  · unfold θ
    rw [ap_good hm hq]
    refine gauss_bound (fun _ hr => classes_spec hr) hq (classes_card hv) a _ (by positivity) ?_
    intro χ
    exact (h₂ X J T q (m*q) χ β A B hx hxt hq hqj hβ hj ha hb).trans (by gcongr)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem split_four {A X : ℕ} (ha : A < X) (f : ℕ → ℂ) (θ : ℝ) :
    four X f θ = four (A+1) f θ + block f θ A (X-1) := by
  have he : Ioc A (X-1) = Ico (A+1) X := by
    ext i
    rw [mem_Ioc,mem_Ico]
    omega
  rw [four,four,block,he,sum_range_add_sum_Ico _ ha]

theorem split_kernel {A X : ℕ} (ha : A < X) (θ : ℝ) :
    kernel X θ = kernel (A+1) θ + geom A (X-1) θ := by
  simpa [four,kernel,block,geom] using split_four ha (fun _ => 1) θ

theorem kernel_le (X : ℕ) (θ : ℝ) : ‖kernel X θ‖ ≤ X := by
  exact (norm_sum_le _ _).trans (by simp [norm_ee])

theorem pw_le {X n : ℕ} (hx : 10 ≤ X) (hn : n ≤ X) : ‖pw n‖ ≤ logs X := by
  have hh := one_le_logs hx
  by_cases hp : n.Prime
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp.one_le
    have h2 : (n:ℝ) ≤ X := by exact_mod_cast hn
    rw [pw,ite_eq_left hp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1)]
    exact small_log hx (by linarith) (by nlinarith)
  · simpa [pw,hp] using zero_le_one.trans hh

theorem ap_le {X A : ℕ} (hx : 10 ≤ X) (ha : A ≤ X) (m v : ℕ) (θ : ℝ) :
    ‖four A (ap m v pw) θ‖ ≤ A * logs X := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range A, logs X := by
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul,norm_ee,one_mul,ap]
      split
      · exact pw_le hx ((mem_range.mp hn).le.trans ha)
      · rw [norm_zero]
        exact zero_le_one.trans (one_le_logs hx)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem ap_estimate (grh : SingleN2sSelberg.GRHProp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m q v X J T A : ℕ) (a : ℤ) (β : ℝ),
      v < m → v.Coprime m → a.natAbs.Coprime q → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → A < X →
      ‖four X (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) - amp m q v a * kernel X β‖ ≤
        2 * ((A:ℝ)+1) * logs X + C * Real.sqrt J * Real.sqrt X * logs X ^ 3 := by
  obtain ⟨C,hC,h⟩ := ap_large grh
  refine ⟨C,hC,?_⟩
  intro m q v X J T A a β hv hc ha hx hxt hq hqj hβ hj hmq hl
  let θ := (a:ℝ)/↑(m*q : ℕ) + β
  rw [split_four hl,split_kernel hl,mul_add,add_sub_add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_
    (h m q v X J T A (X-1) a β hv hx hxt hq hqj hβ hj hmq (Nat.sub_le _ _)))
  refine (norm_sub_le _ _).trans ?_
  have h1 := ap_le hx (show A+1 ≤ X from hl) m v θ
  have h2 := mul_le_mul (amp_le_one hv hc hq ha) (kernel_le (A+1) β)
    (norm_nonneg _) zero_le_one
  rw [norm_mul]
  change ‖four _ _ θ‖ + _ ≤ _
  push_cast at h1 h2
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left (one_le_logs hx)
    (by positivity : (0:ℝ) ≤ A+1)]

structure Approx (m X J T : ℕ) (θ : ℝ) where
  q : ℕ
  a : ℤ
  β : ℝ
  qpos : 1 ≤ q
  qle : q ≤ J
  cop : a.natAbs.Coprime q
  eqn : θ = (a:ℝ)/↑(m*q : ℕ) + β
  small : |β| ≤ 1 / ((q:ℝ)*T)

open KcOmegaVeryShortAsymptotic.ShortParseval

theorem findApprox {m X J T : ℕ} (hm : 0 < m) (hj : 0 < J) (ht : 0 < T)
    (hmj : T ≤ m*J) (θ : ℝ) : Nonempty (Approx m X J T θ) := by
  obtain ⟨q,a,hq,hqj,ha,he⟩ := dirichlet_approx (m * θ) J hj
  have hp : (0:ℝ) < m := by positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let β := θ - (a:ℝ)/↑(m*q : ℕ)
  refine ⟨⟨q,a,β,hq,hqj,ha,by unfold β; ring,?_⟩⟩
  have hh : (m:ℝ)*|β| ≤ 1 / ((q:ℝ)*J) := by
    rw [← abs_of_pos hp,← abs_mul]
    have h : (m:ℝ) * β = m * θ - (a:ℝ)/q := by
      unfold β
      push_cast
      field_simp
    rwa [h]
  have hj' : (T:ℝ) ≤ m* (J:ℝ) := by exact_mod_cast hmj
  rw [le_div_iff₀ (by positivity)] at hh ⊢
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj' hq'.le)
    (abs_nonneg β)).trans (by linarith only [hh])

theorem atZero {m X J T : ℕ} (hj : 0 < J) (_ht : 0 < T) :
    ∃ p : Approx m X J T 0, p.q = 1 ∧ p.a = 0 ∧ p.β = 0 := by
  exact ⟨⟨1,0,0,le_rfl,hj,by simp,by simp,by simp⟩,rfl,rfl,rfl⟩

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem conj_ee (x : ℝ) : conj (ee x) = ee (-x) := by
  rw [← ee_spec,← ee_spec,← Complex.exp_conj]
  simp [map_ofNat]

theorem grid_ortho {X : ℕ} (hx : 0 < X) (m n : ℕ) :
    ∑ j ∈ range X, ee ((j:ℝ)/X*m) * conj (ee ((j:ℝ)/X*n)) =
      if Nat.ModEq X n m then (X:ℂ) else 0 := by
  simp only [Nat.modEq_iff_dvd]
  rw [← geom_ortho hx]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_ee,← ee_add]
  congr 1
  push_cast
  ring

theorem parse (f : ℕ → ℂ) {X : ℕ} (hx : 0 < X) :
    ∑ j ∈ range X, ‖four X f ((j:ℝ)/X)‖^2 = X * ∑ n ∈ range X, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,four,map_sum,map_mul,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range X, (if n = m then (X:ℂ) else 0) * (f m * conj (f n)) := by
      refine sum_congr rfl fun n hn => ?_
      have he : Nat.ModEq X n m ↔ n = m :=
        ⟨fun h => h.eq_of_lt_of_lt (mem_range.mp hn) (mem_range.mp hm),fun h => h ▸ .rfl⟩
      simp only [← he]
      rw [← grid_ortho hx,sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp [ite_mul,hm]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ComplexConjugate
namespace PCDist

open PCMom

def Allowed (b m : ℕ) : Prop :=
  (100 ≤ b ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
  (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)

def Valid (b : ℕ) (m : ℕ → ℕ) (H : ℕ) := ∀ i, i < H → Allowed b (m i)

def A (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :=
  ∏ i ∈ range H, G (m i) ((b:ℝ)^i*x)

def dropD (m : ℕ → ℕ) (k i : ℕ) := m (k+i)

variable {b H k n : ℕ} {m : ℕ → ℕ}

theorem dims (h : Allowed b n) : 100 ≤ b ∧ 2 ≤ n ∧ n ≤ b ∧ 24*b ≤ 25*n := by
  unfold Allowed at h
  omega

theorem valid_drop (h : Valid b m (k+H)) : Valid b (dropD m k) H :=
  fun _ hi => h _ (Nat.add_lt_add_left hi _)

theorem valid_one (h : Valid b m (H+1)) : Valid b (dropD m 1) H :=
  valid_drop (by rwa [add_comm])

theorem A_nn (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) : 0 ≤ A b m H x :=
  prod_nonneg fun _ _ => gn _ _

theorem A_le (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) : A b m H x ≤ 1 :=
  prod_le_one₀ (fun _ _ => gn _ _) (fun _ _ => gu _ _)

theorem A_add (b : ℕ) (m : ℕ → ℕ) (k H : ℕ) (x : ℝ) :
    A b m (k+H) x = A b m k x * A b (dropD m k) H ((b:ℝ)^k*x) := by
  unfold A
  rw [prod_range_add]
  refine congrArg (_ * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  rw [dropD,pow_add,mul_comm ((b:ℝ)^k),mul_assoc]

theorem A_succ (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :
    A b m (H+1) x = G (m 0) x * A b (dropD m 1) H (b*x) := by
  rw [add_comm,A_add,pow_one]
  simp [A]

theorem A_cut (b : ℕ) (m : ℕ → ℕ) (h : k ≤ H) (x : ℝ) :
    A b m H x ≤ A b m k x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [A_add]
  exact mul_le_of_le_one_right (A_nn _ _ _ _) (A_le _ _ _ _)

theorem A_per (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) (z : ℤ) :
    A b m H (x+z) = A b m H x := by
  refine prod_congr rfl fun i _ => ?_
  rw [mul_add,show (b:ℝ)^i*z = (↑((b:ℤ)^i*z):ℝ) by push_cast; rfl,G,Kper,G]

theorem A_neg (b : ℕ) (m : ℕ → ℕ) (H : ℕ) (x : ℝ) :
    A b m H (-x) = A b m H x :=
  prod_congr rfl fun _ _ => by rw [mul_neg,gneg]

theorem grid_split {Y b : ℕ} (hy : 0 < Y) (f : ℕ → ℝ) :
    ∑ j ∈ range (Y*b), f j = ∑ j ∈ range Y, ∑ i ∈ range b, f (j+Y*i) := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => p.1+Y*p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j,i⟩ hp
    simp only [mem_product,mem_range] at hp ⊢
    have h := Nat.mul_le_mul_left Y hp.2
    rw [Nat.mul_succ] at h
    omega
  · rintro ⟨j,i⟩ hp ⟨l,k⟩ hp' he
    simp only [mem_product,mem_range] at hp hp'
    change j+Y*i = l+Y*k at he
    have h : j = l := by
      apply Nat.ModEq.eq_of_lt_of_lt _ hp.1 hp'.1
      calc
        j ≡ j+Y*i [MOD Y] := Nat.modEq_add_modulus_mul_iff.mpr .rfl
        _ = l+Y*k := he
        _ ≡ l [MOD Y] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
    subst l
    rw [Nat.eq_of_mul_eq_mul_left hy (Nat.add_left_cancel he)]
  · intro j hj
    refine ⟨(Nat.mod j Y,j/Y),?_,Nat.mod_add_div _ _⟩
    rw [mem_product,mem_range,mem_range]
    exact ⟨Nat.mod_lt _ hy,(Nat.div_lt_iff_lt_mul hy).mpr (by rw [mul_comm]; exact mem_range.mp hj)⟩

theorem one_w (x : ℝ) : 1 ≤ w x := le_add_of_nonneg_right
  (mul_nonneg (by norm_num) (pn (sn _)))

theorem moment_step (hb : 0 < b) (h : Allowed b (m 0)) (j : ℕ) :
    let Y := b^H
    ∑ i ∈ range b, P (A b m (H+1) (↑(j+Y*i : ℕ)/↑(Y*b : ℕ))) *
      w (↑(j+Y*i : ℕ)/↑(Y*b : ℕ)) ≤
    (b:ℝ)^(8/625:ℝ) * (P (A b (dropD m 1) H ((j:ℝ)/Y)) * w ((j:ℝ)/Y)) := by
  intro Y
  have hy : 0 < Y := pow_pos hb _
  let x := (j:ℝ)/Y
  let z := A b (dropD m 1) H x
  have hz := pn (A_nn b (dropD m 1) H x)
  obtain ⟨h1,h2⟩ := scalarCases h
  have hs := scalarAll h1 h2 x
  calc
    _ = P z * samples b x (W (m 0)) := by
      rw [samples,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have he : ↑(j+Y*i : ℕ)/↑(Y*b : ℕ) = ((i:ℝ)+x)/b := by
        unfold x
        push_cast
        field_simp
        ring
      have he' : (b:ℝ) * (((i:ℝ)+x)/b) = x + (↑(i:ℤ):ℝ) := by
        rw [mul_div_cancel₀ _ (by positivity),add_comm,Int.cast_natCast]
      rw [he,A_succ,he',A_per,pmul (gn _ _) (A_nn _ _ _ _),W]
      unfold z
      ring
    _ ≤ P z * ((b:ℝ)^(8/625:ℝ) * w x) := mul_le_mul_of_nonneg_left hs hz
    _ = _ := by unfold z x; ring

theorem moment_weight (hb : 0 < b) (h : Valid b m H) :
    ∑ j ∈ range (b^H), P (A b m H ((j:ℝ)/↑(b^H : ℕ))) * w ((j:ℝ)/↑(b^H : ℕ)) ≤
      ((b:ℝ)^(8/625:ℝ))^H := by
  induction H generalizing m with
  | zero => simp [A,w,P,S,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
  | succ H ih =>
    rw [pow_succ b, grid_split (pow_pos hb H),pow_succ']
    refine (sum_le_sum fun j _ => moment_step hb (h 0 (by omega)) j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih (valid_one h)) (by positivity)


theorem short_weight {t n : ℕ} (hb : 100 ≤ b) (h : Valid b m n) :
    ∑ j ∈ range (b^(n+t)), P (A b m (n+t) ((j:ℝ)/↑(b^(n+t) : ℕ))) *
      w ((j:ℝ)/↑(b^(n+t) : ℕ)) ≤ ((b:ℝ)^(8/625:ℝ))^n * ((b:ℝ)^t)^2 := by
  have hb' : 0 < b := by omega
  induction n generalizing m with
  | zero =>
    rw [zero_add,pow_zero,one_mul]
    by_cases ht : t = 0
    · subst t; simp [A,w,P,S,Real.zero_rpow (by norm_num : (7/4:ℝ) ≠ 0)]
    have hw (x : ℝ) : w x ≤ (b:ℝ)^t := by
      have h1 : P (S x) ≤ 1 := Real.rpow_le_one (sn _) (su _) (by norm_num)
      have h2 : (100:ℝ) ≤ (b:ℝ)^t := by exact_mod_cast hb.trans (Nat.le_self_pow ht _)
      unfold w
      linarith
    rw [sq]
    refine (sum_le_sum (g := fun _ => (b:ℝ)^t) (fun j _ => ?_)).trans_eq ?_
    · exact (mul_le_of_le_one_left (zero_le_one.trans (one_w _))
        (show P (A b m t _) ≤ 1 from Real.rpow_le_one (A_nn _ _ _ _) (A_le _ _ _ _) (by norm_num))).trans (hw _)
    · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow]
  | succ n ih =>
    rw [Nat.succ_add,pow_succ b,grid_split (pow_pos hb' _),pow_succ']
    refine (sum_le_sum fun j _ => moment_step hb' (h 0 (by omega)) j).trans ?_
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (valid_one h)) (by positivity)

def lowValid (b : ℕ) (m : ℕ → ℕ) (H : ℕ) := Valid b m (H-H/100000)

theorem low_moment (hb : 100 ≤ b) (h : lowValid b m H) :
    ∑ j ∈ range (b^H), (A b m H ((j:ℝ)/↑(b^H : ℕ))) ^ (7/4:ℝ) ≤
      (↑(b^H : ℕ):ℝ)^(129/10000:ℝ) := by
  have he := short_weight (t := H/100000) hb h
  rw [Nat.sub_add_cancel (Nat.div_le_self _ _)] at he
  refine le_trans (le_trans ?_ he) ?_
  · exact sum_le_sum fun _ _ => le_mul_of_one_le_right (pn (A_nn _ _ _ _)) (one_w _)
  have hb1 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : 0 < (b:ℝ) := by linarith
  rw [← Real.rpow_mul_natCast hp.le,← pow_mul,← Real.rpow_natCast (b:ℝ) (H/100000*2),
    ← Real.rpow_add hp,Nat.cast_pow,← Real.rpow_natCast_mul hp.le]
  apply Real.rpow_le_rpow_of_exponent_le hb1
  have h1 : ((H-H/100000:ℕ):ℝ) ≤ H := Nat.cast_le.mpr (Nat.sub_le _ _)
  have h2 : ((H/100000:ℕ):ℝ)*100000 ≤ H := by exact_mod_cast Nat.div_mul_le_self H 100000
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) H]

theorem moment (hb : 0 < b) (h : Valid b m H) :
    ∑ j ∈ range (b^H), (A b m H ((j:ℝ)/↑(b^H : ℕ))) ^ (7/4:ℝ) ≤
      (↑(b^H : ℕ):ℝ)^(8/625:ℝ) := by
  have he : (↑(b^H : ℕ):ℝ)^(8/625:ℝ) = ((b:ℝ)^(8/625:ℝ))^H := by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  rw [he]
  refine le_trans (sum_le_sum ?_) (moment_weight hb h)
  exact fun _ _ => le_mul_of_one_le_right (pn (A_nn _ _ _ _)) (one_w _)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def harm (D : ℕ) := ∑ d ∈ Icc 1 D, (d:ℝ)⁻¹

theorem harm_le (D : ℕ) : harm D ≤ 1 + Real.log D := by
  simpa only [harm,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    using harmonic_le_one_add_log D

theorem harm_nonneg (D : ℕ) : 0 ≤ harm D :=
  sum_nonneg fun _ _ => by positivity

theorem harm_logs {X D : ℕ} (hx : 10 ≤ X) (hd : D ≤ X) : harm D ≤ 2 * logs X := by
  by_cases h : D = 0
  · simp [harm,h]
    linarith [one_le_logs hx]
  have H : Real.log D ≤ logs X := small_log hx (by positivity)
    (by nlinarith [show (10:ℝ) ≤ X by exact_mod_cast hx,show (D:ℝ) ≤ X by exact_mod_cast hd])
  linarith [harm_le D,one_le_logs hx]

theorem divrow {e : ℕ} (he : 0 < e) (D : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) ≤ harm D := by
  rw [← sum_filter]
  let t := s.filter (fun d => e ∣ d)
  have hi : Set.InjOn (fun d => d / e) (↑t) := by
    intro x hx y hy heq
    have h1 := Nat.div_mul_cancel (mem_filter.mp hx).2
    have h2 := Nat.div_mul_cancel (mem_filter.mp hy).2
    exact h1.symm.trans ((congrArg (· * e) heq).trans h2)
  have hsub : t.image (fun d => d / e) ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨hs',he'⟩ := mem_filter.mp hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp (hs hs')
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 he') he,(Nat.div_le_self _ _).trans hd2⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)
  rw [sum_image hi] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun d hd => ?_
  have hx : (↑(d/e : ℕ):ℝ)*e = d := by exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hd).2
  conv => lhs; rw [← hx]
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

theorem lcm_row {r : ℕ} (hr : 0 < r) (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤ r.divisors.card * (r:ℝ)⁻¹ * harm D := by
  have hrow : ∀ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤
      (r:ℝ)⁻¹ * ∑ e ∈ r.divisors, if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0 := by
    intro d hd
    have hd' : 0 < d := (mem_Icc.mp (hs hd)).1
    have hg := Nat.gcd_pos_of_pos_left d hr
    have hl := Nat.lcm_pos hr hd'
    have he : (↑(r.gcd d):ℝ) * (↑(r.lcm d):ℝ) = r*d := by exact_mod_cast Nat.gcd_mul_lcm r d
    have h : r.gcd d ∈ r.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hr.ne'⟩
    have hn (e : ℕ) (_ : e ∈ r.divisors) :
        0 ≤ (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) := by split <;> positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum hn h) (by positivity))
    rw [ite_eq_left (Nat.gcd_dvd_right _ _)]
    apply le_of_eq
    field_simp
    linarith
  refine (sum_le_sum hrow).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (r:ℝ)⁻¹ * ∑ _e ∈ r.divisors, harm D :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ he =>
        divrow (Nat.pos_of_mem_divisors he) D s hs) (by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem tau_sum (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ d ∈ s, (d.divisors.card:ℝ) * (d:ℝ)⁻¹ ≤ harm D * harm D := by
  have hrow (d : ℕ) (hd : d ∈ s) :
      (d.divisors.card:ℝ) * (d:ℝ)⁻¹ =
      ∑ e ∈ Icc 1 D, (e:ℝ)⁻¹ * (if e ∣ d then (e:ℝ) * (d:ℝ)⁻¹ else 0) := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hd)
    have he : (Icc 1 D).filter (fun e => e ∣ d) = d.divisors := by
      ext e
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans h2⟩,h.1⟩⟩
    simp only [mul_ite,mul_zero,← sum_filter,he]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro e he'
    have := Nat.pos_of_mem_divisors he'
    rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [sum_congr rfl hrow,sum_comm]
  unfold harm
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (divrow (mem_Icc.mp he).1 D s hs) (by positivity)

theorem lcm_all (D : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc 1 D) :
    ∑ r ∈ s, ∑ d ∈ s, (↑(r.lcm d):ℝ)⁻¹ ≤ harm D * harm D * harm D := by
  refine (sum_le_sum (fun r hr => lcm_row (mem_Icc.mp (hs hr)).1 D s hs)).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (tau_sum D s hs) (harm_nonneg D)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def edge (i : ℕ) : ℝ := if i = 0 then 1 else 25/48 * (i:ℝ)⁻¹
def cap (b i : ℕ) := edge i + edge (b-1-i)

theorem edge_nn (i : ℕ) : 0 ≤ edge i := by unfold edge; split <;> positivity
theorem cap_nn (b i : ℕ) : 0 ≤ cap b i := add_nonneg (edge_nn _) (edge_nn _)

theorem sine_lower {x : ℝ} (hx : |x| ≤ 1/2) : 2 * |x| ≤ S x := by
  have h : |Real.pi*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  refine le_trans (le_of_eq ?_) (Real.mul_abs_le_abs_sin h)
  rw [abs_mul,abs_of_pos Real.pi_pos]
  field_simp

theorem sine_lower' {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) : 2*x ≤ S x := by
  simpa only [abs_of_nonneg hx] using sine_lower (x := x) (by rwa [abs_of_nonneg hx])

theorem edge_le {b n i : ℕ} (hn : Allowed b n) {x : ℝ} (hi : 2*i ≤ (b:ℝ)*S x) :
    G n x ≤ edge i := by
  by_cases h : i = 0
  · rw [edge,ite_eq_left h]; exact gu _ _
  obtain ⟨hb,hn1,_,hs⟩ := dims hn
  have hb' : (0:ℝ) < b := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hi' : (0:ℝ) < i := by positivity
  have hs' : 24 * (b:ℝ) ≤ 25 * n := by exact_mod_cast hs
  have hh : (n:ℝ) * (G n x * S x) ≤ 1 := by
    rw [sineK,← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul]
    exact su _
  have hh' := mul_le_mul_of_nonneg_left hi (gn n x)
  rw [edge,ite_eq_right h,← div_eq_mul_inv,le_div_iff₀ hi']
  apply le_of_mul_le_mul_left _ hn'
  nlinarith only [hs',mul_le_mul_of_nonneg_left hh' hn'.le,mul_le_mul_of_nonneg_left hh hb'.le]

theorem cap_le {b n i : ℕ} (hn : Allowed b n) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hi : (i:ℝ) ≤ b*x) (hi' : (b:ℝ)*x < i+1) :
    G n x ≤ cap b i := by
  obtain ⟨hb,_,_⟩ := dims hn
  have hb' : (0:ℝ) < b := by positivity
  unfold cap
  rcases le_total x (1/2) with h|h
  · apply le_trans _ (le_add_of_nonneg_right (edge_nn _))
    exact edge_le hn (by nlinarith [sine_lower' hx h])
  · apply le_trans _ (le_add_of_nonneg_left (edge_nn _))
    have he : S (1-x) = S x := by
      simpa only [Int.cast_one,show -x+1 = 1-x by ring,sneg] using speriod (-x) 1
    have h1 := sine_lower' (x := 1-x) (by linarith) (by linarith)
    rw [he] at h1
    apply edge_le hn
    have h2 : i+1 ≤ b := by
      have : (i:ℝ) < b := by nlinarith
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    rw [Nat.cast_sub (by omega : i ≤ b-1),Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    nlinarith

theorem sum_edge {b : ℕ} (hb : 0 < b) :
    ∑ i ∈ range b, edge i ≤ 1 + 25/48 * (1+Real.log b) := by
  have he : (range b).erase 0 ⊆ Icc 1 b := by
    intro i hi
    rw [mem_erase,mem_range] at hi
    rw [mem_Icc]
    omega
  rw [← add_sum_erase _ _ (mem_range.mpr hb : 0 ∈ range b),show edge 0 = 1 by simp [edge]]
  apply add_le_add le_rfl
  calc
    _ = ∑ i ∈ (range b).erase 0, 25/48 * (i:ℝ)⁻¹ :=
      sum_congr rfl fun _ hi => ite_eq_right (mem_erase.mp hi).1
    _ ≤ ∑ i ∈ Icc 1 b, 25/48 * (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (harm_le b) (by norm_num)

theorem log_growth {x : ℝ} (hx : 100 ≤ x) :
    2 + 25/24 * (1+Real.log x) ≤ x^(12/25:ℝ) := by
  have hp : 0 < x := by linarith
  have hl : Real.log 100 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    rw [show (5:ℝ) = (5:ℕ) * (1:ℝ) by norm_num,Real.exp_nat_mul]
    exact (by norm_num : (100:ℝ) ≤ (2.7:ℝ)^5).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have h9 : (9:ℝ) ≤ (100:ℝ)^(12/25:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (25:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 100),
      show (12/25:ℝ)*(25:ℕ) = (12:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have h := Real.log_le_sub_one_of_pos (show 0 < (x/100)^(12/25:ℝ) by positivity)
  rw [Real.log_rpow (by positivity),Real.log_div hp.ne' (by norm_num)] at h
  have ht : 1 ≤ (x/100)^(12/25:ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have he : x^(12/25:ℝ) = (100:ℝ)^(12/25:ℝ) * (x/100)^(12/25:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity),show (100:ℝ)*(x/100) = x by ring]
  rw [he]
  linarith only [h,ht,hl,mul_le_mul_of_nonneg_right h9 (zero_le_one.trans ht)]

theorem sum_cap {b : ℕ} (hb : 100 ≤ b) :
    ∑ i ∈ range b, cap b i ≤ (b:ℝ)^(12/25:ℝ) := by
  unfold cap
  rw [sum_add_distrib,sum_range_reflect]
  linarith [sum_edge (show 0 < b by omega),log_growth (by exact_mod_cast hb : (100:ℝ) ≤ b)]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b H : ℕ} {m : ℕ → ℕ}

theorem separated (hb : 100 ≤ b) (hm : Valid b m H)
    (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (b:ℝ)^H * |x i - x j|) :
    ∑ j ∈ s, A b m H (x j) ≤ ((b:ℝ)^(12/25:ℝ))^H := by
  have hbp : (0:ℝ) < b := by positivity
  induction H generalizing m s x with
  | zero =>
    have hcard : s.card ≤ 1 := by
      rw [card_le_one_iff]
      intro i j hi hj
      by_contra hn
      have he := hsep i hi j hj hn
      rw [pow_zero,one_mul] at he
      exact not_lt_of_ge he (abs_lt.mpr ⟨by linarith [hx i hi,hx j hj],
        by linarith [hx i hi,hx j hj]⟩)
    simpa [A] using (show (s.card:ℝ) ≤ 1 by exact_mod_cast hcard)
  | succ H ih =>
    let bin := fun j => ⌊(b:ℝ)*x j⌋₊
    have hmem (j : ℕ) (hj : j ∈ s) : bin j ∈ range b := by
      obtain ⟨h1,h2⟩ := hx j hj
      exact mem_range.mpr ((Nat.floor_lt (by positivity)).mpr (by nlinarith))
    have hbi (i : ℕ) (j : ℕ) (hj : j ∈ s) (he : bin j = i) :
        (i:ℝ) ≤ b*x j ∧ (b:ℝ)*x j < i+1 := by
      rw [← he]
      exact ⟨Nat.floor_le (mul_nonneg hbp.le (hx j hj).1),Nat.lt_floor_add_one _⟩
    have hrow (i : ℕ) (_hi : i ∈ range b) :
        ∑ j ∈ s.filter (fun j => bin j = i), A b m (H+1) (x j) ≤
          cap b i * ((b:ℝ)^(12/25:ℝ))^H := by
      let t := s.filter (fun j => bin j = i)
      let y := fun j => (b:ℝ)*x j-i
      have hy (j : ℕ) (hj : j ∈ t) : 0 ≤ y j ∧ y j < 1 := by
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
        dsimp [y]
        obtain ⟨hh,hk⟩ := hbi i j h₁ h₂
        constructor <;> linarith
      have hs (j : ℕ) (hj : j ∈ t) (l : ℕ) (hl : l ∈ t) (hjl : j ≠ l) :
          1 ≤ (b:ℝ)^H * |y j-y l| := by
        have h := hsep j (mem_filter.mp hj).1 l (mem_filter.mp hl).1 hjl
        dsimp [y]
        rwa [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hbp,
          ← mul_assoc,← pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (valid_one hm) t y hy hs) (cap_nn b i))
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      obtain ⟨hl,hu⟩ := hbi i j h₁ h₂
      have he : (b:ℝ)*x j = y j + (↑(i:ℤ):ℝ) := by simp [y]
      rw [A_succ,he,A_per]
      exact mul_le_mul_of_nonneg_right
        (cap_le (hm 0 (by omega)) (hx j h₁).1 (hx j h₁).2 hl hu) (A_nn _ _ _ _)
    rw [← sum_fiberwise_of_maps_to hmem]
    refine (sum_le_sum hrow).trans ?_
    rw [← sum_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right (sum_cap hb) (by positivity)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def rho (b : ℕ) := 1 - ((b:ℝ)^3)⁻¹

theorem rho_spec {b : ℕ} (hb : 100 ≤ b) : 0 < rho b ∧ rho b < 1 := by
  have h : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h1 : (1:ℝ) < (b:ℝ)^3 := one_lt_pow₀ h (by decide)
  unfold rho
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h1),sub_lt_self _ (by positivity)⟩

theorem shifted_sine (x : ℝ) : 2 * |shift x| ≤ S x := by
  have h := sine_lower (abs_sub_round x)
  have he := speriod (x - round x) (round x)
  rw [sub_add_cancel] at he
  exact h.trans_eq he.symm

theorem pair_loss (x : ℝ) : ‖1 + e x‖ ≤ 2 - (S x)^2 := by
  have h := parallelogram_law_with_norm ℂ (e x) 1
  rw [eh,enorm,norm_one,add_comm (e x)] at h
  have h1 := su x
  have h2 := sn x
  apply le_of_sq_le_sq _ (by nlinarith)
  nlinarith [sq_nonneg ((S x)^2)]

theorem step_loss {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    (m:ℝ) * G m x ≤ m - (S x)^2 := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  rw [Geq,← mul_assoc,mul_inv_cancel₀ hp,one_mul]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [sum_range_add,show (∑ j ∈ range 2, e (j*x)) = 1 + e x by
    rw [sum_range_succ,sum_range_one]; simp [ez]]
  refine (norm_add_le _ _).trans ((add_le_add (pair_loss x) (norm_sum_le _ _)).trans ?_)
  simp only [enorm,sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  linarith

theorem shrink_step {b m : ℕ} (hm : Allowed b m) {x : ℝ}
    (hx : 1 ≤ 2*b*|shift x|) : G m x ≤ rho b := by
  obtain ⟨hb,h1,h2,_⟩ := dims hm
  have hp : (0:ℝ) < m := by positivity
  have hb' : (0:ℝ) < b := by positivity
  have h3 : (1:ℝ) ≤ (b:ℝ)*S x := by nlinarith [shifted_sine x]
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h3 2
  have h5 : (m:ℝ) * ((b:ℝ)^3)⁻¹ ≤ S x ^ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h4 hb'.le,
      show (m:ℝ) ≤ b by exact_mod_cast h2]
  unfold rho
  apply le_of_mul_le_mul_left _ hp
  nlinarith [step_loss h1 x]

theorem block_shrink {b k : ℕ} (_hb : 100 ≤ b) (m : ℕ → ℕ) (x : ℝ) (i : ℕ)
    (hi : i < k) (hm : Allowed b (m i))
    (hx : 1 ≤ 2*b*|shift ((b:ℝ)^i*x)|) :
    A b m k x ≤ rho b := by
  let f := fun j => G (m j) ((b:ℝ)^j*x)
  have h : A b m k x = f i * ∏ j ∈ (range k).erase i, f j :=
    (mul_prod_erase _ _ (mem_range.mpr hi)).symm
  rw [h]
  exact (mul_le_of_le_one_right (gn _ _) (prod_le_one₀ (fun _ _ => gn _ _)
    (fun _ _ => gu _ _))).trans (shrink_step hm hx)

theorem shift_next {b : ℕ} {x : ℝ} (hx : 2*b*|shift x| < 1) :
    shift ((b:ℝ)*x) = b * shift x := by
  have he : |(b:ℝ)*x - ↑((b:ℤ)*round x)| < 1/2 := by
    push_cast
    rw [← mul_sub,abs_mul,Nat.abs_cast]
    unfold shift at hx
    linarith
  have h1 := abs_sub_round ((b:ℝ)*x)
  have h2 := abs_sub_le (↑(round ((b:ℝ)*x)):ℝ) ((b:ℝ)*x) (↑((b:ℤ)*round x):ℝ)
  rw [abs_sub_comm (↑(round ((b:ℝ)*x)):ℝ) ((b:ℝ)*x)] at h2
  have h3 : round ((b:ℝ)*x) - (b:ℤ)*round x = 0 := by
    by_contra hn
    have h4 := int_gap hn
    rw [Int.cast_sub] at h4
    linarith
  unfold shift
  rw [sub_eq_zero.mp h3,Int.cast_mul,Int.cast_natCast,mul_sub]

theorem hit_block {b k : ℕ} (_hb : 100 ≤ b) {x : ℝ} (hx : 1 < 2*(b:ℝ)^k * |shift x|) :
    ∃ i < k, 1 ≤ 2*b*|shift ((b:ℝ)^i*x)| := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exfalso
    have he := abs_sub_round x
    unfold shift at hx
    linarith
  | succ k ih =>
    by_cases h : 1 ≤ 2*b*|shift x|
    · exact ⟨0,by omega,by simpa using h⟩
    have h1 : 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)*x)| := by
      rw [shift_next (not_le.mp h),abs_mul,Nat.abs_cast]
      rw [pow_succ] at hx
      linarith
    obtain ⟨i,hi,hi'⟩ := ih h1
    exact ⟨i+1,by omega,by rwa [pow_succ,mul_assoc ((b:ℝ)^i)]⟩

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Scale (b X D : ℕ) (U : ℝ) : Prop where
  base : 100 ≤ b
  big : (b:ℝ) ≤ U
  size : (X:ℝ) = U^250
  level : (D:ℝ) ≤ U^66

def height (U : ℝ) := ⌈U^158⌉₊
def order (U : ℝ) (d : ℕ) := height U / d + 1
def start (b : ℕ) (U : ℝ) := 2000 * b * height U

namespace Scale
variable {b X D : ℕ} {U : ℝ} (s : Scale b X D U)
include s

theorem bu : 100 ≤ U := (by exact_mod_cast s.base : (100:ℝ) ≤ b).trans s.big
theorem one : 1 ≤ U := le_trans (by norm_num) s.bu
theorem pos : 0 < U := zero_lt_one.trans_le s.one
theorem bp : 0 < b := lt_of_lt_of_le (by decide) s.base

theorem ten : 10 ≤ X := by
  have h := pow_le_pow_right₀ s.one (by decide : 1 ≤ 250)
  rw [pow_one,← s.size] at h
  exact_mod_cast (show (10:ℝ) ≤ X by linarith [s.bu])

set_option maxRecDepth 4000 in
theorem tpos : 0 < height U := Nat.ceil_pos.mpr (pow_pos s.pos 158)

theorem ht : U^158 ≤ height U := by
  have := s.one
  exact Nat.le_ceil _
set_option maxRecDepth 4000 in
theorem ht' : (height U:ℝ) ≤ 2 * U^158 := by
  have hu := s.pos
  have h : (height U:ℝ) < U^158+1 := Nat.ceil_lt_add_one (by positivity)
  linarith [one_le_pow₀ (n := 158) s.one]

theorem level_le : D ≤ height U := by
  have h := s.level.trans ((pow_le_pow_right₀ s.one (by decide : 66 ≤ 158)).trans s.ht)
  exact_mod_cast h

theorem dX : D ≤ X := by
  exact_mod_cast (s.level.trans ((pow_le_pow_right₀ s.one (by decide : 66 ≤ 250)).trans_eq s.size.symm))

theorem dll : D*D ≤ X := by
  have h := mul_le_mul s.level s.level (Nat.cast_nonneg _) (pow_nonneg s.pos.le _)
  rw [← pow_add] at h
  exact_mod_cast (h.trans ((pow_le_pow_right₀ s.one (by decide : 66+66 ≤ 250)).trans_eq s.size.symm))

theorem start_le : (start b U:ℝ) + 1 ≤ U^165 := by
  have h := mul_le_mul s.big s.ht' (Nat.cast_nonneg _) s.pos.le
  have h0 : (2001:ℝ) * 2 ≤ U^6 := by
    exact le_trans (by norm_num : (2001:ℝ) * 2 ≤ 100^6) (pow_le_pow_left₀ (by norm_num) s.bu 6)
  have h1 := one_le_pow₀ (n := 159) s.one
  unfold start
  push_cast
  rw [show 165 = 6+159 by decide,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right h0 (zero_le_one.trans h1),h,h1]

theorem start_lt : start b U < X := by
  have h := s.start_le.trans ((pow_le_pow_right₀ s.one (by decide : 165 ≤ 250)).trans_eq s.size.symm)
  exact_mod_cast (show (start b U:ℝ) + 1 ≤ X from h)

theorem order_mul {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    height U ≤ d * order U d ∧ d * order U d ≤ 2 * height U := by
  have h := Nat.div_mul_le_self (height U) d
  have h' := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (height U/d))
  unfold order
  rw [mul_comm,add_mul,one_mul]
  rw [Nat.succ_mul] at h'
  have hh := hd'.trans s.level_le
  omega

theorem xjt {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    X ≤ order U d * height U := by
  have h1 : (d:ℝ) * X ≤ (height U:ℝ) * height U := by
    calc
      _ ≤ U^66 * U^250 := by
        rw [s.size]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr hd').trans s.level) (pow_nonneg s.pos.le _)
      _ = U^158 * U^158 := by rw [← pow_add,← pow_add]
      _ ≤ _ := mul_le_mul s.ht s.ht (pow_nonneg s.pos.le _) (by positivity)
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact le_trans (by exact_mod_cast h1) (Nat.mul_le_mul_right _ (s.order_mul hd hd').1)

theorem start_bounds {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ D) :
    1000 * order U d ≤ start b U ∧ b*d*order U d ≤ start b U := by
  have h := (s.order_mul hd hd').2
  have hj := (Nat.le_mul_of_pos_left _ hd).trans h
  have hb := Nat.le_mul_of_pos_left (height U) s.bp
  have hh := Nat.mul_le_mul_left b h
  unfold start
  rw [mul_assoc 2000,mul_assoc b d]
  constructor
  · omega
  · nlinarith only [hh,Nat.zero_le (b*height U)]

theorem sum_orders (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, (order U d:ℝ) ≤ 8 * U^158 * logs X := by
  have hu := s.pos
  have hl := zero_le_one.trans (one_le_logs s.ten)
  calc
    _ ≤ ∑ d ∈ Icc 1 D, 4 * U^158 * (d:ℝ)⁻¹ := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => Nat.cast_nonneg _)) ?_
      apply sum_le_sum
      intro d hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      have h := (s.order_mul h1 h2).2
      have h' : (d:ℝ) * order U d ≤ 2 * height U := by exact_mod_cast h
      rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast h1 : (0:ℝ) < d)]
      linarith [s.ht']
    _ = 4 * U^158 * harm D := (mul_sum _ _ _).symm
    _ ≤ 4 * U^158 * (2 * logs X) :=
      mul_le_mul_of_nonneg_left (harm_logs s.ten s.dX) (by positivity)
    _ = _ := by ring

theorem sum_roots (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, Real.sqrt (order U d) ≤ 3 * U^112 * logs X := by
  have hp := s.pos
  have h1 := one_le_logs s.ten
  have hl := zero_le_one.trans h1
  have h := sum_mul_sq_le_sq_mul_sq w (fun _ => (1:ℝ)) (fun d => Real.sqrt (order U d))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hc : (w.card:ℝ) ≤ U^66 := by
    refine le_trans ?_ s.level
    exact_mod_cast (by simpa using card_le_card hw : w.card ≤ D)
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ((mul_le_mul hc (s.sum_orders w hw) (by positivity) (by positivity)).trans ?_)
  rw [mul_pow,mul_pow,← pow_mul]
  have hh : 8 * logs X ≤ 3^2 * (logs X)^2 := by nlinarith
  calc
    _ = U^(112*2) * (8 * logs X) := by ring
    _ ≤ U^(112*2) * (3^2 * (logs X)^2) := by gcongr
    _ = _ := by ring

end Scale
end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Center (U y : ℝ) where
  r : ℕ
  t : ℤ
  pos : 0 < r
  bound : (r:ℝ) ≤ U^87
  cop : t.natAbs.Coprime r
  near : |y - (t:ℝ)/r| ≤ 1 / ((r:ℝ)*U^86)

variable {b X D Y j d : ℕ} {U : ℝ}

set_option maxRecDepth 4000 in
theorem center_exists (s : Scale b X D U) (y : ℝ) : Nonempty (Center U y) := by
  have hp := s.pos
  let R := ⌈U^86⌉₊
  have hr : 0 < R := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨r,t,h1,h2,hc,he⟩ := KcOmegaVeryShortAsymptotic.ShortParseval.dirichlet_approx y R hr
  have h3 : U^86 ≤ R := Nat.le_ceil _
  have h4 : (R:ℝ) < U^86+1 := Nat.ceil_lt_add_one (by positivity)
  have h5 : 1 ≤ U^86 := one_le_pow₀ s.one
  exact ⟨⟨r,t,h1,by
    have h : (r:ℝ) ≤ R := by exact_mod_cast h2
    rw [pow_succ]
    nlinarith [s.bu],hc,he.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩⟩

theorem close_rat {r z : ℕ} (hr : 0 < r) (hz : 0 < z) (t a : ℤ)
    (h : (r:ℝ)*z*|(t:ℝ)/r-(a:ℝ)/z| < 1) :
    (t:ℝ)/r = (a:ℝ)/z ∧ t*z = a*r := by
  have he : ((t*z-a*r : ℤ):ℝ) = (r:ℝ)*z*((t:ℝ)/r-(a:ℝ)/z) := by
    push_cast
    field_simp
  have hz' : t*z-a*r = 0 := by
    by_contra hn
    have h1 := int_gap hn
    rw [he,abs_mul,abs_of_pos (by positivity : (0:ℝ)<r*z)] at h1
    exact not_lt_of_ge h1 h
  refine ⟨?_,sub_eq_zero.mp hz'⟩
  rw [hz',Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by positivity))

theorem times_small (s : Scale b X D U) {x y : ℝ} {k l : ℕ}
    (hx : x ≤ U^k) (hy : U^l ≤ y) (hkl : k < l) : x / y < 1/2 := by
  have hp := s.pos
  have h1 := pow_pos hp k
  have h2 := pow_le_pow_right₀ s.one (show k+1 ≤ l from hkl)
  rw [pow_succ] at h2
  rw [div_lt_iff₀ (lt_of_lt_of_le (pow_pos hp _) hy)]
  nlinarith [s.bu]

theorem grid_eq (hb : 0 < b) (hX : X = b*Y) (j : ℕ) :
    (j:ℝ)/Y = b*((j:ℝ)/X) := by
  rw [hX,Nat.cast_mul,div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem matching (s : Scale b X D U) (hX : X = b*Y) (hd : 1 ≤ d) (hd' : d ≤ D)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hq : (p.q:ℝ) ≤ U^14) :
    c.r ∣ d*p.q ∧ (j:ℝ)/Y - (c.t:ℝ)/c.r = b*p.β := by
  have hr := c.pos
  have hq' := p.qpos
  have hp := s.pos
  have hb := s.bp
  have ht := s.tpos
  have hdR : (d:ℝ) ≤ U^66 := (Nat.cast_le.mpr hd').trans s.level
  have hy : (j:ℝ)/Y = (p.a:ℝ)/↑(d*p.q : ℕ) + b*p.β := by
    refine (grid_eq hb hX j).trans ((congrArg (fun z : ℝ => b*z) p.eqn).trans ?_)
    rw [mul_add]
    push_cast
    field_simp
  have h1 : (↑(d*p.q : ℕ):ℝ) / U^86 < 1/2 := by
    refine times_small (k := 66+14) (l := 86) s ?_ le_rfl (by decide)
    rw [Nat.cast_mul,pow_add]
    exact mul_le_mul hdR hq (by positivity) (by positivity)
  have h2 : ((b:ℝ)*d*c.r) / height U < 1/2 := by
    refine times_small (k := 1+66+87) (l := 158) s ?_ s.ht (by decide)
    rw [pow_add,pow_add,pow_one]
    exact mul_le_mul (mul_le_mul s.big hdR (by positivity) (by positivity)) c.bound
      (by positivity) (by positivity)
  have h3 : |(c.t:ℝ)/c.r - (p.a:ℝ)/↑(d*p.q : ℕ)| ≤
      1 / ((c.r:ℝ)*U^86) + (b:ℝ)*(1 / ((p.q:ℝ)*height U)) := by
    refine (abs_sub_le _ ((j:ℝ)/Y) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      exact c.near
    · rw [hy,add_sub_cancel_left,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left p.small (by positivity)
  have h4 : (c.r:ℝ) * ↑(d*p.q : ℕ) * |(c.t:ℝ)/c.r - (p.a:ℝ)/↑(d*p.q : ℕ)| < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h3 (by positivity)) ?_
    calc
      _ = (↑(d*p.q : ℕ):ℝ) / U^86 + ((b:ℝ)*d*c.r) / height U := by
        push_cast
        field_simp
      _ < _ := by linarith only [h1,h2]
  obtain ⟨he,he'⟩ := close_rat hr (Nat.mul_pos hd hq') c.t p.a h4
  have hc : IsCoprime (c.r:ℤ) c.t :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.cop.symm)
  refine ⟨Int.natCast_dvd_natCast.mp (hc.dvd_of_dvd_mul_left ⟨p.a,he'.trans (mul_comm _ _)⟩),?_⟩
  rw [he]
  exact sub_eq_iff_eq_add'.mpr hy

theorem kernel_decay {β : ℝ} (hβ : |β| ≤ 1/2) (X : ℕ) :
    ‖kernel X β‖ * (1 + |(X:ℝ)*β|) ≤ 2 * X := by
  have h := kernel_le X β
  rw [abs_mul,Nat.abs_cast,mul_add,mul_one]
  by_cases hz : β = 0
  · subst β
    rw [abs_zero,mul_zero,mul_zero]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have he : geom 0 X β = ee β * kernel X β := by
    unfold geom kernel
    rw [mul_sum]
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_range] at hi
      rw [mem_Ioc]
      omega
    · intro i _ j _ he
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rw [← ee_add]
      congr 1
      push_cast
      ring
  have hu := abs_pos.mpr hz
  have h1 : ‖geom 0 X β‖ ≤ 1 / (2*|β|) :=
    KcOmegaVeryShortAsymptotic.ShortParseval.norm_sum_Ioc_ee_le _ _ hu hβ
  rw [he,norm_mul,norm_ee,one_mul,le_div_iff₀ (by positivity)] at h1
  linarith only [h,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) X),
    Nat.cast_nonneg (α := ℝ) X]

theorem kernel_zero (hx : 0 < X) (hj : 0 < j) (hj' : j < Y) (hb : 0 < b)
    (hX : X = b*Y) {t : ℤ} {β : ℝ}
    (he : (j:ℝ)/Y - t = b*β) :
    kernel X β = 0 := by
  have hy : 0 < Y := by omega
  let k := (j:ℤ)-t*Y
  have hk : β = (k:ℝ)/X := by
    rw [hX,Nat.cast_mul]
    dsimp [k]
    push_cast
    field_simp at he ⊢
    linarith
  rw [kernel,hk,geom_ortho hx,ite_eq_right]
  rintro ⟨z,hz⟩
  have h1 : (Y:ℤ) ∣ j := by
    refine ⟨t + b*z,?_⟩
    dsimp only [k] at hz
    rw [hX,Nat.cast_mul] at hz
    linarith
  exact not_le.mpr hj' (Nat.le_of_dvd hj (Int.natCast_dvd_natCast.mp h1))

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k i L : ℕ} {U x : ℝ} {m : ℕ → ℕ}

theorem contraction {b : ℕ} (hb : 100 ≤ b) :
    ∃ L : ℕ, 1 ≤ L ∧ rho b ^ L ≤ ((b:ℝ)^4)⁻¹ := by
  have h := rho_spec hb
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < ((b:ℝ)^4)⁻¹ by positivity) h.2
  exact ⟨l+1,by omega,(pow_le_pow_of_le_one h.1.le h.2.le (Nat.le_succ l)).trans hl.le⟩

theorem low_power (s : Scale b X D U) (he : X = b*b^H) (hi : 5*i ≤ H) :
    (b:ℝ)^i ≤ U^50 := by
  have hu := s.pos
  have hb : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from s.bp)
  have hx : (b:ℝ)^H ≤ X := by
    exact_mod_cast (show b^H ≤ X by rw [he]; exact Nat.le_mul_of_pos_left _ s.bp)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,← pow_mul,mul_comm i]
  exact (pow_le_pow_right₀ hb hi).trans (hx.trans_eq s.size)

set_option maxRecDepth 4000 in
theorem near_lower (s : Scale b X D U) (he : X = b*b^H) (hi : 5*i ≤ H)
    (c : Center U x) (hr : 1 < c.r) (hcb : c.r.Coprime b) :
    1 < 2 * (c.r:ℝ) * |shift ((b:ℝ)^i*x)| := by
  have hr' := c.pos
  have hu := s.pos
  let a := round ((b:ℝ)^i*x)
  have hh : (b:ℤ)^i*c.t - a*c.r ≠ 0 := by
    intro h
    have hc : IsCoprime (c.r:ℤ) c.t :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using c.cop.symm)
    have hd : (c.r:ℤ) ∣ (b:ℤ)^i :=
      hc.dvd_of_dvd_mul_right ⟨a,(sub_eq_zero.mp h).trans (mul_comm _ _)⟩
    have hd' : c.r ∣ b^i := by exact_mod_cast hd
    exact (not_le.mpr hr) (by
      have hl := Nat.dvd_gcd (dvd_refl c.r) hd'
      rw [(hcb.pow_right i).gcd_eq_one] at hl
      exact Nat.le_of_dvd one_pos hl)
  have hg := int_gap hh
  have ha : (( (b:ℤ)^i*c.t - a*c.r : ℤ):ℝ) =
      (c.r:ℝ)*(shift ((b:ℝ)^i*x) - (b:ℝ)^i*(x-(c.t:ℝ)/c.r)) := by
    unfold shift a
    push_cast
    field_simp
    ring
  rw [ha,abs_mul,Nat.abs_cast] at hg
  have hd := hg.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _))
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) b) i)] at hd
  have hL : (c.r:ℝ)*((b:ℝ)^i*|x-(c.t:ℝ)/c.r|) < 1/2 := by
    calc
      _ ≤ (c.r:ℝ)*((b:ℝ)^i*(1/((c.r:ℝ)*U^86))) := by
        have := c.near
        gcongr
      _ = (b:ℝ)^i/U^86 := by field_simp
      _ < _ := times_small (l := 86) s (low_power s he hi) le_rfl (by decide)
  linarith only [hd,hL]

theorem shrink_many {t : ℕ} (hb : 100 ≤ b) (hm : Valid b m (t*k))
    (h : ∀ i, i < t*k → 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)^i*x)|)
    (hk : 0 < k) : A b m (t*k) x ≤ rho b ^ t := by
  induction t with
  | zero => simp [A]
  | succ t ih =>
    rw [Nat.succ_mul] at hm h ⊢
    have h1 : A b m (t*k) x ≤ rho b ^ t :=
      ih (fun i hi => hm i (by omega)) (fun i hi => h i (by omega))
    obtain ⟨i,hi,he⟩ := hit_block hb (h (t*k) (by omega))
    have h2 := block_shrink hb (dropD m (t*k)) ((b:ℝ)^(t*k)*x) i hi
      (valid_drop hm i hi) he
    rw [A_add,pow_succ]
    exact mul_le_mul h1 h2 (A_nn _ _ _ _) (pow_nonneg (rho_spec hb).1.le _)

set_option maxRecDepth 4000 in
theorem small_r (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (c : Center U x) (hr : 1 < c.r) (hcb : c.r.Coprime b) (hle : c.r ≤ b^k)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H) :
    A b m H x ≤ (((b:ℝ)^k)^4)⁻¹ := by
  have ht : L*k*k ≤ H := by omega
  have hx (i : ℕ) (hi : i < L*k*k) : 1 < 2*(b:ℝ)^k * |shift ((b:ℝ)^i*x)| := by
    refine (near_lower s he (show 5*i ≤ H by omega) c hr hcb).trans_le ?_
    have h : (c.r:ℝ) ≤ (b:ℝ)^k := by exact_mod_cast hle
    gcongr
  refine (A_cut b m ht x).trans ((shrink_many s.base (fun i hi => hm i (by omega))
    hx hk).trans ?_)
  rw [pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (rho_spec s.base).1.le _) hL k).trans_eq ?_
  rw [inv_pow,← pow_mul,← pow_mul,mul_comm]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D Y j d m v q : ℕ} {U : ℝ}

theorem amp_logs {a : ℤ} (hv : v < m) (hc : v.Coprime m)
    (hq : 0 < q) (ha : a.natAbs.Coprime q) (hx : 10 ≤ X) (hm : m*q ≤ X) :
    ‖amp m q v a‖ ≤ 30 * logs X ^ 2 * (↑(m*q : ℕ):ℝ)⁻¹ := by
  have h1 := Nat.mul_pos (by omega : 0 < m) hq
  have h2 : (10:ℝ) ≤ X := by exact_mod_cast hx
  have h3 : (↑(m*q : ℕ):ℝ) ≤ X := by exact_mod_cast hm
  have h4 := KcOmegaVeryShortAsymptotic.MinorArcs.div_totient_le h1
  have h5 : Real.log (↑(m*q : ℕ)+2 : ℝ) ≤ logs X := small_log hx (by positivity) (by nlinarith)
  have h6 : 0 ≤ Real.log (↑(m*q : ℕ)+2 : ℝ) := Real.log_nonneg
    (by linarith [Nat.cast_nonneg (α := ℝ) (m*q)])
  refine (amp_bound hv hc hq ha).trans ?_
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact h4.trans (by gcongr)

def offset (Y j r : ℕ) (t : ℤ) := (j:ℝ) - (Y:ℝ)*((t:ℝ)/r)

def arcWt (b Y j r : ℕ) (t : ℤ) :=
  if 1 < r ∧ r.Coprime b then (1 + |offset Y j r t|)⁻¹ else 0

theorem arcWt_nn (b Y j r : ℕ) (t : ℤ) : 0 ≤ arcWt b Y j r t := by
  unfold arcWt
  split <;> positivity


theorem small_beta (s : Scale b X D U) {θ : ℝ}
    (p : Approx m X (order U d) (height U) θ) : |p.β| ≤ 1/2 := by
  have ht : 2 ≤ (height U:ℝ) := by
    apply le_trans _ s.ht
    have h := pow_le_pow_right₀ s.one (by decide : 1 ≤ 158)
    rw [pow_one] at h
    linarith [s.bu]
  have hq : 1 ≤ (p.q:ℝ) := by exact_mod_cast p.qpos
  exact p.small.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))

theorem arc_kernel (s : Scale b X D U) (hX : X = b*Y) (hj : 0 < j) (hj' : j < Y)
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hq : (p.q:ℝ) ≤ U^14) (hne : lead (b*d) p.q v p.a ≠ 0)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖kernel X p.β‖ ≤ 2 * X * arcWt b Y j c.r c.t := by
  obtain ⟨hrq,he⟩ := matching s hX hd hd' c p hq
  have hqb := (lead_spec hv hc p.qpos p.cop).2 hne
  have hcb := (hdb.mul_left (hqb.coprime_dvd_right (dvd_mul_right b d))).coprime_dvd_left hrq
  have hβ := small_beta s p
  have hx : 0 < X := lt_of_lt_of_le (by decide) s.ten
  have hy : 0 < Y := by omega
  have hr := c.pos
  by_cases h : 1 < c.r
  · rw [arcWt,ite_eq_left ⟨h,hcb⟩,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have he' : offset Y j c.r c.t = X * p.β := by
      unfold offset
      have hbx : (X:ℝ) = b* (Y:ℝ) := by exact_mod_cast hX
      refine Eq.trans ?_ (congrArg (fun z : ℝ => z*p.β) hbx.symm)
      have h' := congrArg ((Y:ℝ) * ·) he
      rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at h'
      linarith
    rw [he']
    exact kernel_decay hβ X
  · rw [show c.r = 1 by omega,Nat.cast_one,div_one] at he
    rw [kernel_zero hx hj hj' s.bp hX he,norm_zero]
    exact mul_nonneg (by positivity) (arcWt_nn _ _ _ _ _)

theorem main_arc (s : Scale b X D U) (hX : X = b*Y) (hj : 0 < j) (hj' : j < Y)
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (c : Center U ((j:ℝ)/Y)) (p : Approx (b*d) X (order U d) (height U) ((j:ℝ)/X))
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖amp (b*d) p.q v p.a * kernel X p.β‖ ≤
      30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹ +
      60 * logs X ^ 2 * X * arcWt b Y j c.r c.t * (↑(c.r.lcm d):ℝ)⁻¹ := by
  have hu := s.pos
  have hb := s.bp
  have hq := p.qpos
  have hm := (Nat.mul_le_mul_left (b*d) p.qle).trans
    ((s.start_bounds hd hd').2.trans s.start_lt.le)
  have ha := amp_logs hv hc hq p.cop s.ten hm
  have hn := arcWt_nn b Y j c.r c.t
  rw [norm_mul]
  by_cases h : (p.q:ℝ) ≤ U^14
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    by_cases hz : lead (b*d) p.q v p.a = 0
    · rw [amp,hz,zero_div,norm_zero,zero_mul]
      positivity
    have hk := arc_kernel s hX hj hj' hd hd' hdb c p h hz hv hc
    have hr := (matching s hX hd hd' c p h).1
    have hl := Nat.le_of_dvd (Nat.mul_pos hd hq) (Nat.lcm_dvd hr (dvd_mul_right d p.q))
    have hl' : c.r.lcm d ≤ b*d*p.q := by
      rw [mul_assoc]
      exact hl.trans (Nat.le_mul_of_pos_left _ hb)
    have hpos := Nat.lcm_pos c.pos hd
    have hi : (↑(b*d*p.q : ℕ):ℝ)⁻¹ ≤ (↑(c.r.lcm d):ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hl')
    refine (mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
      hk (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul ha (kernel_le _ _) (norm_nonneg _) (by positivity)).trans ?_
    have ht : (d:ℝ)*U^14 ≤ ↑(b*d*p.q : ℕ) := by
      rw [Nat.cast_mul,Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast Nat.le_mul_of_pos_left d hb)
        (not_le.mp h).le (by positivity) (by positivity)
    have hi := inv_anti₀ (by positivity) ht
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 30 * logs X ^ 2 by positivity)) (Nat.cast_nonneg (α := ℝ) X)).trans_eq ?_
    rw [s.size,show U^250 = U^14 * U^236 by rw [← pow_add]]
    field_simp

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H Y i j n : ℕ} {U : ℝ}

def grid (Y j : ℕ) := (j:ℝ)/Y
def diff (Y j : ℕ) (c : Center U (grid Y j)) := offset Y j c.r c.t

theorem grid_unit (h : j < Y) : 0 ≤ grid Y j ∧ grid Y j < 1 := by
  have hy : 0 < Y := by omega
  exact ⟨by unfold grid; positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast h)⟩

theorem diff_eq (hy : 0 < Y) (j : ℕ) (c : Center U (grid Y j)) :
    diff Y j c = Y * (grid Y j - (c.t:ℝ)/c.r) := by
  unfold diff offset grid
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]

set_option maxRecDepth 4000 in
theorem diff_bound (s : Scale b X D U) (hy : 0 < Y) (j : ℕ) (c : Center U (grid Y j)) :
    |diff Y j c| < Y := by
  have h : 1 < (c.r:ℝ) * U^86 := by
    have h1 : (1:ℝ) ≤ c.r := by exact_mod_cast (show 1 ≤ c.r from c.pos)
    have h2 := one_lt_pow₀ (by linarith [s.bu] : 1 < U) (by decide : (86:ℕ) ≠ 0)
    nlinarith
  rw [diff_eq hy,abs_mul,Nat.abs_cast]
  have ht : 1 / ((c.r:ℝ) * U^86) < 1 := by
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ h
  simpa only [mul_one] using mul_lt_mul_of_pos_left (c.near.trans_lt ht)
    (by positivity : (0:ℝ) < Y)

theorem grid_gap (hy : 0 < Y) (hi : i ≠ j) (c : Center U (grid Y i)) (e : Center U (grid Y j))
    (hd : |diff Y i c - diff Y j e| < 1) :
    1 ≤ 2*(c.r:ℝ)*e.r*|grid Y i - grid Y j| := by
  have hp : (0:ℝ) < Y := by positivity
  have hc := c.pos
  have he := e.pos
  have h1 : 1 ≤ |(i:ℝ)-j| := by
    have h := int_gap (show (i:ℤ)-j ≠ 0 by omega)
    simpa using h
  have h2 : (i:ℝ)-j = Y * (grid Y i - grid Y j) := by
    unfold grid
    rw [mul_sub,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']
  have h3 : (Y:ℝ)*((c.t:ℝ)/c.r-(e.t:ℝ)/e.r) =
      (i:ℝ)-j-(diff Y i c-diff Y j e) := by unfold diff offset; ring
  have h4 : |(c.t:ℝ)/c.r-(e.t:ℝ)/e.r| ≤ 2*|grid Y i-grid Y j| := by
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,h3,abs_of_pos hp,mul_left_comm,
      ← abs_of_pos hp,← abs_mul,← h2]
    exact (abs_sub _ _).trans (by linarith only [hd,h1])
  have h5 : 1 ≤ (c.r:ℝ)*e.r*|(c.t:ℝ)/c.r-(e.t:ℝ)/e.r| := by
    by_contra! hn
    have h := (close_rat hc he c.t e.t hn).1
    rw [h,sub_self,mul_zero] at h3
    exact not_lt_of_ge h1 ((sub_eq_zero.mp h3.symm) ▸ hd)
  linarith only [h5,mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ c.r*e.r)]

theorem band_depth (s : Scale b X D U) (he : X = b*b^H)
    (c : Center U (grid Y j)) (hn : Nat.log b c.r = n) : 2*n+3 ≤ H-H/100000 := by
  have h1 := s.bp
  have h2 : 1 < b := by have := s.base; omega
  have hu := s.pos
  have hp : (b:ℝ)^n ≤ U^87 := by
    have h := Nat.pow_log_le_self b c.pos.ne'
    rw [hn] at h
    exact (by exact_mod_cast h : (b:ℝ)^n ≤ c.r).trans c.bound
  have hh : (b:ℝ)^(5*(2*n+3)) ≤ ((b:ℝ)^(H+1))^4 := by
    calc
      _ = (((b:ℝ)^n)^2 * (b:ℝ)^3)^5 := by rw [mul_comm 5,pow_mul,pow_add,mul_comm 2 n,pow_mul]
      _ ≤ ((U^87)^2 * U^3)^5 := by have := s.big; gcongr
      _ ≤ ((X:ℝ))^4 := by
        rw [← pow_mul,← pow_add,← pow_mul,s.size,← pow_mul]
        exact pow_le_pow_right₀ s.one (by decide)
      _ = _ := by rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ' (b:ℝ) H]
  rw [← pow_mul] at hh
  have h4 := (pow_le_pow_iff_right₀ (by exact_mod_cast h2 : (1:ℝ) < b)).mp hh
  have h5 : 250 ≤ H+1 := by
    have h6 : (b:ℝ)^250 ≤ (b:ℝ)^(H+1) := calc
      _ ≤ U^250 := pow_le_pow_left₀ (by positivity) s.big _
      _ = _ := by rw [← s.size,he,Nat.cast_mul,Nat.cast_pow,pow_succ']
    exact (pow_le_pow_iff_right₀ (by exact_mod_cast h2 : (1:ℝ) < b)).mp h6
  omega

theorem band_gap (hb : 100 ≤ b) (hy : 0 < Y) (hi : i ≠ j)
    (c : Center U (grid Y i)) (e : Center U (grid Y j))
    (hc : Nat.log b c.r = n) (he : Nat.log b e.r = n)
    (hd : |diff Y i c - diff Y j e| < 1) :
    1 ≤ (b:ℝ)^(2*n+3)*|grid Y i - grid Y j| := by
  have ub (r : ℕ) (h : Nat.log b r = n) : (r:ℝ) ≤ (b:ℝ)^(n+1) := by
    have ht := Nat.lt_pow_succ_log_self (by omega : 1 < b) r
    rw [h] at ht
    exact_mod_cast ht.le
  refine (grid_gap hy hi c e hd).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [show 2*n+3 = 1+(n+1)+(n+1) by omega,pow_add,pow_add,pow_one]
  have h2 : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hc' := ub _ hc
  have he' := ub _ he
  gcongr

theorem card_by_spacing (b k : ℕ) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ (b:ℝ)^k * |x i - x j|)
    (hb : 0 < b) : (s.card:ℝ) ≤ (b:ℝ)^k := by
  let f := fun j => ⌊(b:ℝ)^k * x j⌋₊
  have hf : Set.MapsTo f (↑s) (↑(range (b^k))) := by
    intro j hj
    obtain ⟨h1,h2⟩ := hx j hj
    apply mem_range.mpr
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Nat.cast_pow]
    simpa only [mul_one] using mul_lt_mul_of_pos_left h2 (by positivity : 0 < (b:ℝ)^k)
  have he (i : ℕ) (hi : i ∈ s) :
      (f i:ℝ) ≤ (b:ℝ)^k*x i ∧ (b:ℝ)^k*x i < f i+1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) (hx i hi).1),Nat.lt_floor_add_one _⟩
  have hinj : Set.InjOn f (↑s) := by
    intro i hi j hj hh
    by_contra hne
    have hi' := he i hi
    have hj' := he j hj
    rw [hh] at hi'
    have h := hsep i hi j hj hne
    rw [← abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),← abs_mul,mul_sub] at h
    exact not_lt_of_ge h (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have h := card_le_card_of_injOn _ hf hinj
  rw [card_range] at h
  exact_mod_cast h

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

open Filter


theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem tau_pow : ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, 0 < r →
    (r.divisors.card:ℝ) ≤ C * (r:ℝ)^(1/100 : ℝ) := by
  obtain ⟨C,hC,h⟩ := divisorPower 100 (by decide)
  refine ⟨C,hC,?_⟩
  intro r hr
  have hc := zero_le_one.trans hC
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ r)]
  norm_num
  exact (h r hr).trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ hC (by decide)) (by positivity))

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def saving (b k : ℕ) := (b:ℝ)^(-(k:ℝ)/50)

variable {b X D H Y n k L r : ℕ} {U C : ℝ} {m : ℕ → ℕ}

theorem large_rate (hb : 100 ≤ b) (h : k ≤ n) :
    ((b:ℝ)^n)^(-(99/100):ℝ) * ((b:ℝ)^(12/25:ℝ))^(2*n+3) ≤
      (b:ℝ)^2 * saving b k := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : (0:ℝ) < b := by positivity
  rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,saving,← Real.rpow_natCast (b:ℝ) 2,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hb'
  push_cast
  linarith [show (k:ℝ) ≤ n by exact_mod_cast h,Nat.cast_nonneg (α := ℝ) n]

theorem small_rate (hb : 100 ≤ b) (h : n < k) :
    (b:ℝ)^(2*n+3) * (((b:ℝ)^k)^4)⁻¹ ≤ (b:ℝ)^2 * saving b k := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hp : (0:ℝ) < b := by positivity
  rw [← pow_mul,← Real.rpow_natCast (b:ℝ) (k*4),← Real.rpow_neg hp.le,
    ← Real.rpow_natCast (b:ℝ) (2*n+3),← Real.rpow_add hp,saving,
    ← Real.rpow_natCast (b:ℝ) 2,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hb'
  push_cast
  linarith [show (n:ℝ)+1 ≤ k by exact_mod_cast h,Nat.cast_nonneg (α := ℝ) n]

def tauWeight (r : ℕ) := (r.divisors.card:ℝ) * (r:ℝ)⁻¹

theorem tau_nn (r : ℕ) : 0 ≤ tauWeight r := by unfold tauWeight; positivity

def TauBound (C : ℝ) := ∀ r : ℕ, 0 < r → (r.divisors.card:ℝ) ≤ C * (r:ℝ)^(1/100 : ℝ)

theorem tau_rate (hc : 1 ≤ C) (hC : TauBound C) (hb : 100 ≤ b)
    (hr : 0 < r) (he : Nat.log b r = n) :
    tauWeight r ≤ C * ((b:ℝ)^n)^(-(99/100):ℝ) := by
  have hp : (0:ℝ) < r := by positivity
  have hl := Nat.pow_log_le_self b hr.ne'
  rw [he] at hl
  refine (mul_le_mul_of_nonneg_right (hC r hr) (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans ?_
  rw [mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hp,
    show (1/100:ℝ)+ -1 = -(99/100) by norm_num]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hl) (by norm_num))
    (zero_le_one.trans hc)

theorem tau_simple (hr : 0 < r) : tauWeight r ≤ 1 := by
  have hs : r.divisors ⊆ Icc 1 r := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1⟩
  have h := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  unfold tauWeight
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)

def Centers (U : ℝ) (Y : ℕ) := ∀ j : ℕ, Center U (grid Y j)

theorem band (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hn : ∀ j ∈ w, Nat.log b (c j).r = n)
    (hd : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| < 1) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * tauWeight (c j).r ≤
      C * ((b:ℝ)^2 * saving b k) := by
  have hb := s.base
  have hb' := s.bp
  have hy := pow_pos hb' H
  have hs : 0 ≤ (b:ℝ)^2 * saving b k := by unfold saving; positivity
  have hu : ∀ j ∈ w, 0 ≤ grid (b^H) j ∧ grid (b^H) j < 1 :=
    fun j hj => grid_unit (hw j hj)
  have hg := fun i (hi : i ∈ w) j (hj : j ∈ w) (hij : i ≠ j) =>
    band_gap hb hy hij (c i) (c j) (hn i hi) (hn j hj) (hd i hi j hj)
  rcases lt_or_ge n k with hnk|hnk
  · refine le_trans ?_ (le_mul_of_one_le_left hs hc)
    calc
      _ ≤ ∑ _j ∈ w, (((b:ℝ)^k)^4)⁻¹ := by
        refine sum_le_sum fun j hj => ?_
        have hr := Nat.lt_pow_succ_log_self (by omega : 1 < b) (c j).r
        rw [hn j hj] at hr
        have hle := hr.le.trans (Nat.pow_le_pow_right hb' hnk)
        refine (mul_le_of_le_one_right (A_nn _ _ _ _) (tau_simple (c j).pos)).trans ?_
        exact small_r s he hm (c j) (ha j hj).1 (ha j hj).2 hle hL hk hH
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (card_by_spacing b (2*n+3) w _ hu hg hb')
          (by positivity)).trans (small_rate hb hnk)
  · rcases w.eq_empty_or_nonempty with h|⟨j,hj⟩
    · rw [h,sum_empty]
      exact mul_nonneg (zero_le_one.trans hc) hs
    have hdepth := band_depth s he (c j) (hn j hj)
    have hv : Valid b m (2*n+3) := fun i hi => hm i (by omega)
    have hsep := separated hb hv w _ hu hg
    have hc' := zero_le_one.trans hc
    calc
      _ ≤ ∑ j ∈ w, (C * ((b:ℝ)^n)^(-(99/100):ℝ)) * A b m (2*n+3) (grid (b^H) j) := by
        refine sum_le_sum fun l hl => ?_
        rw [mul_comm]
        exact mul_le_mul (tau_rate hc hC hb (c l).pos (hn l hl)) (A_cut b m (hdepth.trans (Nat.sub_le _ _)) _)
          (A_nn _ _ _ _) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hsep (by positivity)).trans (large_rate hb hnk)) hc'

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H Y k L : ℕ} {U C : ℝ} {m : ℕ → ℕ}

def major (b Y H : ℕ) (m : ℕ → ℕ) (c : Centers U Y) (j : ℕ) :=
  A b m H (grid Y j) * tauWeight (c j).r * arcWt b Y j (c j).r (c j).t

def cost (b H k : ℕ) (C : ℝ) := ((H:ℝ)+1) * (C * ((b:ℝ)^2 * saving b k))

theorem band_sum (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hd : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| < 1) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * tauWeight (c j).r ≤ cost b H k C := by
  let f := fun j => Nat.log b (c j).r
  have hf (j : ℕ) (_hj : j ∈ w) : f j ∈ range (H+1) := by
    have h := band_depth s he (c j) rfl
    rw [mem_range]
    unfold f
    omega
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ _n ∈ range (H+1), C * ((b:ℝ)^2 * saving b k) := by
      refine sum_le_sum fun n _ => band s he hm hL hk hH hc hC c _
        (fun j hj => hw j (mem_filter.mp hj).1) (fun j hj => ha j (mem_filter.mp hj).1)
        (fun _ hj => (mem_filter.mp hj).2) ?_
      exact fun i hi j hj => hd i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    _ = _ := by simp [cost]

theorem sign_sum (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ)
    (hw : ∀ j ∈ w, j < b^H)
    (ha : ∀ j ∈ w, 1 < (c j).r ∧ (c j).r.Coprime b)
    (hs : ∀ i ∈ w, ∀ j ∈ w, |diff (b^H) i (c i) - diff (b^H) j (c j)| =
        abs (|diff (b^H) i (c i)| - |diff (b^H) j (c j)|)) :
    ∑ j ∈ w, major b (b^H) H m c j ≤ cost b H k C * harm (b^H) := by
  let f := fun j => diff (b^H) j (c j)
  let g := fun j => ⌊|f j|⌋₊ + 1
  have hu (j : ℕ) : (g j:ℝ) ≤ 1 + |f j| ∧ |f j| < g j := by
    dsimp [g]
    push_cast
    exact ⟨by linarith [Nat.floor_le (abs_nonneg (f j))],Nat.lt_floor_add_one _⟩
  have hf (j : ℕ) (_hj : j ∈ w) : g j ∈ Icc 1 (b^H) := by
    have hj : |f j| < ↑(b^H : ℕ) := diff_bound s (pow_pos s.bp H) j (c j)
    exact mem_Icc.mpr ⟨Nat.succ_pos _,(Nat.floor_lt (abs_nonneg _)).mpr hj⟩
  rw [← sum_fiberwise_of_maps_to hf,harm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  let t := w.filter (fun j => g j = i)
  have hw' (j : ℕ) (hj : j ∈ t) := hw j (mem_filter.mp hj).1
  have ha' (j : ℕ) (hj : j ∈ t) := ha j (mem_filter.mp hj).1
  have hu' (j : ℕ) (hj : j ∈ t) : (i:ℝ) ≤ 1 + |f j| ∧ |f j| < i := by
    rw [← (mem_filter.mp hj).2]
    exact hu j
  have hd (j : ℕ) (hj : j ∈ t) (l : ℕ) (hl : l ∈ t) :
      |diff (b^H) j (c j) - diff (b^H) l (c l)| < 1 := by
    rw [hs j (mem_filter.mp hj).1 l (mem_filter.mp hl).1]
    change abs (|f j| - |f l|) < 1
    rw [abs_lt]
    constructor <;> linarith [hu' j hj,hu' l hl]
  have h := band_sum s he hm hL hk hH hc hC c t hw' ha' hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [major,arcWt,ite_eq_left (ha' j hj)]
  have hpos : 0 < i := (mem_Icc.mp hi).1
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (hu' j hj).1)
    (mul_nonneg (A_nn _ _ _ _) (tau_nn _))

theorem major_sum (s : Scale b X D U) (he : X = b*b^H) (hm : lowValid b m H)
    (hL : rho b ^ L ≤ ((b:ℝ)^4)⁻¹) (hk : 0 < k) (hH : 5 * (L*k*k) ≤ H)
    (hc : 1 ≤ C) (hC : TauBound C)
    (c : Centers U (b^H)) (w : Finset ℕ) (hw : ∀ j ∈ w, j < b^H) :
    ∑ j ∈ w, major b (b^H) H m c j ≤ 2 * (cost b H k C * harm (b^H)) := by
  let a := fun j => 1 < (c j).r ∧ (c j).r.Coprime b
  let p := fun j => 0 ≤ diff (b^H) j (c j)
  have heq : ∑ j ∈ w, major b (b^H) H m c j =
      ∑ j ∈ w.filter a, major b (b^H) H m c j := by
    symm
    refine sum_subset (filter_subset _ _) fun j hj h => ?_
    have hn : ¬ a j := fun h1 => h (mem_filter.mpr ⟨hj,h1⟩)
    rw [major,arcWt,ite_eq_right hn,mul_zero]
  rw [heq,← sum_filter_add_sum_filter_not _ p,two_mul]
  apply add_le_add
  · refine sign_sum s he hm hL hk hH hc hC c ((w.filter a).filter p)
      (fun j hj => hw j (mem_filter.mp (mem_filter.mp hj).1).1)
      (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2) ?_
    intro i hi j hj
    rw [abs_of_nonneg (show 0 ≤ diff _ i (c i) from (mem_filter.mp hi).2),
      abs_of_nonneg (show 0 ≤ diff _ j (c j) from (mem_filter.mp hj).2)]
  · refine sign_sum s he hm hL hk hH hc hC c ((w.filter a).filter (fun j => ¬ p j))
      (fun j hj => hw j (mem_filter.mp (mem_filter.mp hj).1).1)
      (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).2) ?_
    intro i hi j hj
    rw [abs_of_neg (show diff _ i (c i) < 0 from not_le.mp (mem_filter.mp hi).2),
      abs_of_neg (show diff _ j (c j) < 0 from not_le.mp (mem_filter.mp hj).2),
      neg_sub_neg,abs_sub_comm]

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D Y j d v : ℕ} {U C : ℝ}

def errRow (b X : ℕ) (U C : ℝ) (d : ℕ) :=
  2 * ((start b U:ℝ)+1) * logs X +
    C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 +
    30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹

def errAll (X : ℕ) (U C : ℝ) := (62+3*C) * U^237 * logs X ^ 4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem err_sum_le (s : Scale b X D U) (hc : 0 < C) (w : Finset ℕ) (hw : w ⊆ Icc 1 D) :
    ∑ d ∈ w, errRow b X U C d ≤ errAll X U C := by
  have hl := one_le_logs s.ten
  have hl' := zero_le_one.trans hl
  have hu := s.pos
  have hc' : (w.card:ℝ) ≤ U^66 := by
    refine le_trans ?_ s.level
    exact_mod_cast (by simpa using card_le_card hw : w.card ≤ D)
  have h1 : ∑ _d ∈ w, 2 * ((start b U:ℝ)+1) * logs X ≤ 2 * U^237 * logs X ^ 4 := by
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ U^66 * (2 * U^165 * logs X) := by
        have := s.start_le
        gcongr
      _ = 2 * U^231 * logs X ^ 1 := by ring
      _ ≤ _ := by have := s.one; gcongr <;> norm_num
  have h2 : ∑ d ∈ w, C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 ≤
      3*C * U^237 * logs X ^ 4 := by
    have hx : Real.sqrt X = U^125 := by
      rw [s.size,show U^250 = (U^125)^2 by rw [← pow_mul],Real.sqrt_sq (by positivity)]
    rw [← sum_mul,← sum_mul,← mul_sum,hx]
    calc
      _ ≤ C * (3 * U^112 * logs X) * U^125 * logs X ^ 3 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (s.sum_roots w hw) hc.le) (by positivity)) (by positivity)
      _ = _ := by ring
  have h3 : ∑ d ∈ w, 30 * logs X ^ 2 * U^236 * (d:ℝ)⁻¹ ≤ 60 * U^237 * logs X ^ 4 := by
    rw [← mul_sum]
    have hh : ∑ d ∈ w, (d:ℝ)⁻¹ ≤ 2*logs X :=
      (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => by positivity)).trans (harm_logs s.ten s.dX)
    calc
      _ ≤ 30 * logs X ^ 2 * U^236 * (2*logs X) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 60 * U^236 * logs X ^ 3 := by ring
      _ ≤ _ := by have := s.one; gcongr <;> norm_num
  unfold errRow errAll
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)

def Usable (C : ℝ) : Prop := ∀ (m q v X J T A : ℕ) (a : ℤ) (β : ℝ),
      v < m → v.Coprime m → a.natAbs.Coprime q → 10 ≤ X → X ≤ J*T → 1 ≤ q → q ≤ J →
      |β| ≤ 1 / ((q:ℝ)*T) → 1000*J ≤ A → m*q ≤ A → A < X →
      ‖four X (ap m v pw) ((a:ℝ)/↑(m*q : ℕ) + β) - amp m q v a * kernel X β‖ ≤
        2 * ((A:ℝ)+1) * logs X + C * Real.sqrt J * Real.sqrt X * logs X ^ 3

theorem estimate_at (s : Scale b X D U) (h : Usable C) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hv : v < b*d) (hc : v.Coprime (b*d)) {θ : ℝ}
    (p : Approx (b*d) X (order U d) (height U) θ) :
    ‖four X (ap (b*d) v pw) θ - amp (b*d) p.q v p.a * kernel X p.β‖ ≤
      2 * ((start b U:ℝ)+1) * logs X +
        C * Real.sqrt (order U d) * Real.sqrt X * logs X ^ 3 := by
  have ha := s.start_bounds hd hd'
  have he := h (b*d) p.q v X (order U d) (height U) (start b U) p.a p.β
    hv hc p.cop s.ten (s.xjt hd hd') p.qpos p.qle p.small ha.1
    ((Nat.mul_le_mul_left _ p.qle).trans ha.2) s.start_lt
  rw [← p.eqn] at he
  exact he

theorem row_zero (s : Scale b X D U) (h : Usable C) (hd : 1 ≤ d) (hd' : d ≤ D)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖four X (ap (b*d) v pw) 0 - (X:ℂ) / (↑(b*d).totient:ℂ)‖ ≤ errRow b X U C d := by
  obtain ⟨p,hq,ha,hβ⟩ := atZero (m := b*d) (X := X) (J := order U d)
    (Nat.succ_pos _) s.tpos
  have he := estimate_at s h hd hd' hv hc p
  have h0 : kernel X 0 = X := by simp [kernel,ee_zero]
  rw [hq,ha,hβ,h0,amp,lead_one hv hc,mul_one,one_div,inv_mul_eq_div] at he
  exact he.trans (le_add_of_nonneg_right (by have := s.pos; positivity))

theorem row_nonzero (s : Scale b X D U) (h : Usable C) (hX : X = b*Y)
    (hj : 0 < j) (hj' : j < Y) (c : Center U ((j:ℝ)/Y))
    (hd : 1 ≤ d) (hd' : d ≤ D) (hdb : d.Coprime b)
    (hv : v < b*d) (hc : v.Coprime (b*d)) :
    ‖four X (ap (b*d) v pw) ((j:ℝ)/X)‖ ≤ errRow b X U C d +
      60 * logs X ^ 2 * X * arcWt b Y j c.r c.t * (↑(c.r.lcm d):ℝ)⁻¹ := by
  have hh : height U ≤ b*d*order U d := by
    rw [mul_assoc]
    exact (s.order_mul hd hd').1.trans (Nat.le_mul_of_pos_left _ s.bp)
  obtain ⟨p⟩ := findApprox (X := X) (Nat.mul_pos s.bp hd)
    (show 0 < order U d from Nat.succ_pos _) s.tpos hh ((j:ℝ)/X)
  have h1 := estimate_at s h hd hd' hv hc p
  have h2 := main_arc s hX hj hj' hd hd' hdb c p hv hc
  unfold errRow
  rw [add_assoc (_ + _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Packet (b D u : ℕ) (a : ℤ) where
  w : Finset ℕ
  v : ℕ → ℕ
  l : ℕ → ℂ
  sub : w ⊆ Icc 1 D
  cop : ∀ d ∈ w, d.Coprime b
  lt : ∀ d ∈ w, v d < b*d
  unit : ∀ d ∈ w, (v d).Coprime (b*d)
  spec : ∀ d ∈ w, ∀ n, Nat.ModEq (b*d) n (v d) ↔
    Nat.ModEq b n u ∧ (d:ℤ) ∣ (n:ℤ)-a
  small : ∀ d ∈ w, ‖l d‖ ≤ 1

def arc (b X Y j r : ℕ) (t : ℤ) :=
  120 * logs X ^ 3 * X * arcWt b Y j r t * (r.divisors.card:ℝ) * (r:ℝ)⁻¹

namespace Packet
variable {b X D Y j u : ℕ} {U C : ℝ} {a : ℤ} (P : Packet b D u a)

def f (n : ℕ) := ∑ d ∈ P.w, P.l d * ap (b*d) (P.v d) pw n
def mean := ∑ d ∈ P.w, P.l d / (↑(b*d).totient : ℂ)

theorem four_eq (X : ℕ) (θ : ℝ) :
    four X P.f θ = ∑ d ∈ P.w, P.l d * four X (ap (b*d) (P.v d) pw) θ := by
  unfold four f
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem zero (s : Scale b X D U) (hc : 0 < C) (h : Usable C) :
    ‖four X P.f 0 - X * P.mean‖ ≤ errAll X U C := by
  rw [P.four_eq,mean,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (err_sum_le s hc P.w P.sub))
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
  rw [← mul_div_assoc,mul_comm (X:ℂ),mul_div_assoc,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
    (row_zero s h hd1 hd2 (P.lt d hd) (P.unit d hd))

theorem nonzero (s : Scale b X D U) (hc : 0 < C) (h : Usable C) (hX : X = b*Y)
    (hj : 0 < j) (hj' : j < Y) (c : Center U ((j:ℝ)/Y)) :
    ‖four X P.f ((j:ℝ)/X)‖ ≤ errAll X U C + arc b X Y j c.r c.t := by
  let F := 60 * logs X ^ 2 * X * arcWt b Y j c.r c.t
  have hf : 0 ≤ F := mul_nonneg (by positivity) (arcWt_nn _ _ _ _ _)
  rw [P.four_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ P.w, (errRow b X U C d + F * (↑(c.r.lcm d):ℝ)⁻¹) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
        (row_nonzero s h hX hj hj' c hd1 hd2 (P.cop d hd) (P.lt d hd) (P.unit d hd))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      apply add_le_add (err_sum_le s hc P.w P.sub)
      refine (mul_le_mul_of_nonneg_left (lcm_row c.pos D P.w P.sub) hf).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harm_logs s.ten s.dX)
        (by positivity)) hf).trans_eq ?_
      unfold arc F
      ring

end Packet
end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem progression_count {X m : ℕ} (hm : 0 < m) (hmx : m ≤ X) (w : Finset ℕ)
    (hw : w ⊆ range X) (hc : ∀ x ∈ w, ∀ y ∈ w, Nat.ModEq m x y) :
    (w.card:ℝ) ≤ 2 * X * (m:ℝ)⁻¹ := by
  have h : w.card ≤ (range (X/m+1)).card := by
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hw hx)).le))
    · intro x hx y hy he
      exact (Nat.modEq_iff_eq_of_div_eq he).mp (hc x hx y hy)
  rw [card_range] at h
  have h2 : w.card * m ≤ 2*X :=
    (Nat.mul_le_mul_right m h).trans (by rw [add_mul,one_mul]; linarith [Nat.div_mul_le_self X m])
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast h2

namespace Packet
variable {b X D u : ℕ} {U : ℝ} {a : ℤ} (P : Packet b D u a)

def hit (n d : ℕ) : ℝ := if Nat.ModEq (b*d) n (P.v d) then 1 else 0

theorem hit_nn (n d : ℕ) : 0 ≤ P.hit n d := by unfold hit; split <;> norm_num

theorem pair (s : Scale b X D U) {d r : ℕ} (hd : d ∈ P.w) (hr : r ∈ P.w) :
    ∑ n ∈ range X, P.hit n d * P.hit n r ≤ 2 * X * (↑(d.lcm r):ℝ)⁻¹ := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp (P.sub hr)
  have hm : d.lcm r ≤ X :=
    (Nat.le_of_dvd (Nat.mul_pos hd1 hr1)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans ((Nat.mul_le_mul hd2 hr2).trans s.dll)
  let good := fun n => Nat.ModEq (b*d) n (P.v d) ∧ Nat.ModEq (b*r) n (P.v r)
  let w := (range X).filter good
  have h : (∑ n ∈ range X, P.hit n d * P.hit n r) = (w.card:ℝ) := by
    calc
      _ = ∑ n ∈ range X, if good n then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        unfold good hit
        split_ifs <;> simp_all only [one_mul,mul_zero,zero_mul] <;> tauto
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [h]
  apply progression_count (Nat.lcm_pos hd1 hr1) hm _ (filter_subset _ _)
  intro x hx y hy
  obtain ⟨hxd,hxr⟩ := (mem_filter.mp hx).2
  obtain ⟨hyd,hyr⟩ := (mem_filter.mp hy).2
  exact Nat.mod_lcm ((hxd.trans hyd.symm).of_mul_left b) ((hxr.trans hyr.symm).of_mul_left b)


theorem f_norm (s : Scale b X D U) {n : ℕ} (hn : n ∈ range X) :
    ‖P.f n‖ ≤ logs X * ∑ d ∈ P.w, P.hit n d := by
  rw [f,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro d hd
  unfold hit ap
  rw [norm_mul]
  split
  · rw [mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
      (pw_le s.ten (mem_range.mp hn).le)
  · simp

theorem energy_raw (s : Scale b X D U) :
    ∑ n ∈ range X, ‖P.f n‖^2 ≤ 16 * X * logs X ^ 5 := by
  have hL := zero_le_one.trans (one_le_logs s.ten)
  have he := lcm_all D P.w P.sub
  calc
    _ ≤ ∑ n ∈ range X, (logs X * ∑ d ∈ P.w, P.hit n d)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (P.f_norm s hn) _
    _ = logs X ^ 2 * ∑ d ∈ P.w, ∑ r ∈ P.w, ∑ n ∈ range X, P.hit n d * P.hit n r := by
      simp only [mul_pow]
      rw [← mul_sum]
      congr 1
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
    _ ≤ logs X ^ 2 * (2 * X * (harm D * harm D * harm D)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2 * X))
      simp only [mul_sum]
      exact sum_le_sum fun _ hd => sum_le_sum fun _ hr => P.pair s hd hr
    _ ≤ logs X ^ 2 * (2 * X * ((2 * logs X) * (2 * logs X) * (2 * logs X))) := by
      have := harm_nonneg D
      have := harm_logs s.ten s.dX
      gcongr
    _ = _ := by ring

theorem energy (s : Scale b X D U) :
    ∑ j ∈ range X, ‖four X P.f ((j:ℝ)/X)‖^2 ≤ 16 * (X:ℝ)^2 * logs X ^ 5 := by
  rw [parse _ (lt_of_lt_of_le (by decide) s.ten)]
  exact (mul_le_mul_of_nonneg_left (P.energy_raw s) (Nat.cast_nonneg (α := ℝ) X)).trans_eq (by ring)

end Packet
end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem holder_seven (w : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ j ∈ w, 0 ≤ f j)
    (hg : ∀ j ∈ w, 0 ≤ g j) {M : ℝ} (hm : 0 ≤ M) (h : ∀ j ∈ w, g j ≤ M) :
    (∑ j ∈ w, f j * g j)^7 ≤
    (∑ j ∈ w, (f j)^(7/4:ℝ))^4 * ((∑ j ∈ w, (g j)^2)^3 * M) := by
  have hpq : Real.HolderConjugate (7/4) (7/3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg w hpq hf hg
  have hf' : 0 ≤ ∑ j ∈ w, f j ^ (7/4:ℝ) :=
    sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hg' : 0 ≤ ∑ j ∈ w, g j ^ (7/3:ℝ) :=
    sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _
  have h2 : ∑ j ∈ w, g j ^ (7/3:ℝ) ≤ (∑ j ∈ w, g j ^ 2) * M^(1/3:ℝ) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [show (7/3:ℝ) = 2+1/3 by norm_num,
      Real.rpow_add_of_nonneg (hg i hi) (by norm_num) (by norm_num),Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hg i hi) (h i hi) (by norm_num))
      (sq_nonneg _)
  refine (pow_le_pow_left₀ (sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)) h1 7).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hf',← Real.rpow_mul_natCast hg',
    show (1/(7/4:ℝ)) * (7:ℕ) = (4:ℕ) by norm_num,
    show (1/(7/3:ℝ)) * (7:ℕ) = (3:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hg' h2 3).trans_eq ?_) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast hm,show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]

variable {b X D H k u : ℕ} {U C : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem save_pos (s : Scale b X D U) (k : ℕ) : 0 < saving b k := by
  unfold saving
  have := s.bp
  positivity

theorem save_one (s : Scale b X D U) (k : ℕ) : saving b k ≤ 1 := by
  have h : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from s.bp)
  exact Real.rpow_le_one_of_one_le_of_nonpos h (by
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))

theorem scale_margin (s : Scale b X D U) (he : X = b*b^H) (hk : 350*k ≤ H+1) :
    ((X:ℝ)^(129/10000:ℝ))^4 * U^237 ≤ X * saving b k ^ 7 := by
  have hu := s.pos
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from s.bp)
  have hx : (0:ℝ) < X := by rw [s.size]; positivity
  have h1 : U^237 = (X:ℝ)^(237/250:ℝ) := by
    rw [s.size,← Real.rpow_natCast_mul hu.le,
      show (↑(250:ℕ):ℝ) * (237/250:ℝ) = (237:ℕ) by norm_num,Real.rpow_natCast]
  have h2 : (X:ℝ) = (b:ℝ)^(H+1) := by
    rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  rw [h1,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx,h2,
    ← Real.rpow_natCast_mul (by positivity),saving,← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast (b:ℝ) (H+1),← Real.rpow_add (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hb
  push_cast
  linarith only [show 350*(k:ℝ) ≤ H+1 by exact_mod_cast hk]

theorem save_margin (s : Scale b X D U) (he : X = b*b^H) (hk : 350*k ≤ H+1) :
    U^237 ≤ X * saving b k := by
  have h1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by have := s.ten; omega)
  have h2 := le_mul_of_one_le_left (pow_nonneg s.pos.le 237)
    (one_le_pow₀ (n := 4) (Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 129/10000)))
  refine h2.trans ((scale_margin s he hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact pow_le_of_le_one (save_pos s k).le (save_one s k) (by decide)

theorem err_pos (s : Scale b X D U) (hc : 0 < C) : 0 < errAll X U C := by
  have hu := s.pos
  have hl := zero_lt_one.trans_le (one_le_logs s.ten)
  unfold errAll
  positivity

theorem err_rate (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H) (hk : 350*k ≤ H+1) :
    errAll X U C ≤ (62+3*C) * X * logs X ^ 5 * saving b k := by
  have hh := one_le_logs s.ten
  have hl := zero_le_one.trans hh
  have hu := s.pos
  calc
    _ ≤ (62+3*C) * ((X:ℝ) * saving b k) * logs X ^ 5 := by
      unfold errAll
      exact mul_le_mul (mul_le_mul_of_nonneg_left (save_margin s he hk) (by positivity))
        (pow_le_pow_right₀ hh (by decide : 4 ≤ 5)) (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (save_pos s k).le))
    _ = _ := by ring

end PCDist
end
end SphMS

namespace SphMS
noncomputable section
open Finset ArithmeticFunction
open PCMom PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

variable {b X D H k u : ℕ} {U C : ℝ} {m : ℕ → ℕ} {a : ℤ}

theorem seven_bound (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H) (hk : 350*k ≤ H+1) :
    ((X:ℝ)^(129/10000:ℝ))^4 * ((16 * (X:ℝ)^2 * logs X ^ 5)^3 * errAll X U C) ≤
      ((62+3*C) * X * logs X ^ 5 * saving b k)^7 := by
  have h1 := one_le_logs s.ten
  have hl := zero_le_one.trans h1
  have hg : (16:ℝ)^3 * (62+3*C) ≤ (62+3*C)^7 := by
    have hc' : 16 ≤ 62+3*C := by linarith
    have hc1 : 1 ≤ 62+3*C := by linarith
    calc
      _ ≤ (62+3*C)^3 * (62+3*C) := by gcongr
      _ = (62+3*C)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hc1 (by decide)
  have hL := pow_le_pow_right₀ h1 (by decide : 19 ≤ 35)
  have hs := save_pos s k
  have hu := s.pos
  calc
    _ = ((16:ℝ)^3 * (62+3*C)) * logs X ^ 19 * (X:ℝ)^6 *
        (((X:ℝ)^(129/10000:ℝ))^4 * U^237) := by
      unfold errAll
      ring
    _ ≤ (62+3*C)^7 * logs X ^ 35 * (X:ℝ)^6 * (X * saving b k ^ 7) := by
      have hh := scale_margin s he hk
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hg hL (by positivity) (by positivity)) (by positivity)) hh
          (by positivity) (by positivity)
    _ = _ := by ring

theorem grid_le (s : Scale b X D U) (he : X = b*b^H) : b^H ≤ X := by
  rw [he]
  exact Nat.le_mul_of_pos_left _ s.bp

theorem length_le (s : Scale b X D U) (he : X = b*b^H) : (H:ℝ)+1 ≤ logs X := by
  have hb := s.bp
  have hh : 1 ≤ Real.log b := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (100:ℝ) ≤ b by exact_mod_cast s.base]
  have h : (X:ℝ) = (b:ℝ)^(H+1) := by rw [he,Nat.cast_mul,Nat.cast_pow,pow_succ']
  unfold logs
  rw [h,Real.log_pow]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) H]

namespace Packet
variable (P : Packet b D u a)

def clip (X : ℕ) (U C : ℝ) (j : ℕ) :=
  min ‖four X P.f ((j:ℝ)/X)‖ (errAll X U C)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem minor (s : Scale b X D U) (hc : 0 < C) (he : X = b*b^H)
    (hk : 350*k ≤ H+1) (hm : lowValid b m H)
    (w : Finset ℕ) (hw : w ⊆ range (b^H)) :
    ∑ j ∈ w, A b m H (grid (b^H) j) * P.clip X U C j ≤
      (62+3*C) * X * logs X ^ 5 * saving b k := by
  let F := fun j => A b m H (grid (b^H) j)
  let G := P.clip X U C
  have hf (j : ℕ) (_ : j ∈ w) : 0 ≤ F j := A_nn _ _ _ _
  have hg (j : ℕ) (_ : j ∈ w) : 0 ≤ G j := le_min (norm_nonneg _) (err_pos s hc).le
  have hh := holder_seven w F G hf hg (err_pos s hc).le (fun _ _ => min_le_right _ _)
  have h1 : ∑ j ∈ w, F j^(7/4:ℝ) ≤ (X:ℝ)^(129/10000:ℝ) := by
    have h' : ∑ j ∈ w, F j^(7/4:ℝ) ≤ ∑ j ∈ range (b^H), F j^(7/4:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hw (fun j _ _ => Real.rpow_nonneg (A_nn _ _ _ _) _)
    exact (h'.trans (low_moment s.base hm)).trans (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast grid_le s he) (by norm_num))
  have h2 : ∑ j ∈ w, G j ^ 2 ≤ 16 * (X:ℝ)^2 * logs X ^ 5 := by
    have hsub := hw.trans (range_mono (grid_le s he))
    refine le_trans ?_ (P.energy s)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun j hj => pow_le_pow_left₀ (hg j hj) (min_le_left _ _) _
  have hl := zero_le_one.trans (one_le_logs s.ten)
  have hs := save_pos s k
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity)
  refine hh.trans (le_trans ?_ (seven_bound s hc he hk))
  have hnn : 0 ≤ ∑ j ∈ w, F j^(7/4:ℝ) :=
    sum_nonneg fun j hj => Real.rpow_nonneg (hf j hj) _
  have hnn' := err_pos s hc
  exact mul_le_mul (pow_le_pow_left₀ hnn h1 _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) hnn'.le)
    (by positivity) (by positivity)

end Packet
end PCDist
end
end SphMS
