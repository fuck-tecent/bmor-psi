import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorPrimeInterval
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.MultiplierFamily

open Finset Filter

namespace KcShiftTuple

noncomputable def multiplierHeight (k : ℕ) (B Q : ℝ) : ℝ :=
  4^k*(Real.log Q)^(((7:ℝ)^k-1)*B/6)

noncomputable def cofactorScale (k : ℕ) (B Q : ℝ) : ℝ := 4*multiplierHeight k B Q*Q

theorem multiplier_height_bounds (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ Q : ℝ in atTop,
      1 ≤ multiplierHeight k B Q ∧ 4*multiplierHeight k B Q ≤ Q^(1/10:ℝ) := by
  let b := ((7:ℝ)^k-1)*B/6
  have hb : 0 ≤ b := by
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := k)
    dsimp [b]; positivity
  let c := (4:ℝ)*4^k
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [(isLittleO_log_rpow_rpow_atTop b (by norm_num : (0:ℝ)<1/10)).bound
    (inv_pos.mpr hc), Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (1:ℝ)] with Q h hL hQ
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) b),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hQ) (1/10:ℝ))] at h
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_rpow hL hb),?_⟩
  change 4*(4^k*(Real.log Q)^b) ≤ _
  calc _ = c*((Real.log Q)^b) := by dsimp [c]; ring
       _ ≤ c*(c⁻¹*Q^(1/10:ℝ)) := mul_le_mul_of_nonneg_left h hc.le
       _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

theorem multiplier_height_mem {k : ℕ} {B Q : ℝ} {a : ℕ} (ha : a ∈ multiplierSet k B Q)
    (hL : 0 < Real.log Q) : 0 < a ∧ (a:ℝ) ≤ multiplierHeight k B Q := by
  classical
  obtain ⟨f,hp,hf,rfl⟩ := (mem_filter.mp ha).2
  refine ⟨prod_pos (fun i _ => (hp i).pos),?_⟩
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg (α := ℝ) (f i)) (fun i _ => (hf i).2)).trans_eq ?_
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,multiplierHeight]
  rw [←Real.rpow_sum_of_pos hL]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun j => (7:ℝ)^j*B) k,←sum_mul,geom_sum_eq (by norm_num)]
  ring

set_option maxHeartbeats 800000 in
theorem cofactor_geometry (k : ℕ) {B ζ : ℝ} (hB : 0 ≤ B) (hζ : ζ < 1) (N : ℤ) :
    ∀ᶠ Q : ℝ in atTop,
      let x := cofactorScale k B Q
      Q ≤ x ∧ x ≤ Q^(11/10:ℝ) ∧ x^(9/10:ℝ) ≤ Q ∧
      ((multiplierSet k B Q).card : ℝ) ≤ x^(1/6:ℝ) ∧
      ∀ a ∈ multiplierSet k B Q, ∀ q : ℕ, Q < (q:ℝ) → (q:ℝ) ≤ 2*Q →
        4*x^(3/4:ℝ) ≤ (a:ℝ)*q+N ∧ (a:ℝ)*q+N ≤ x ∧
        Real.exp ((Real.log x)^ζ) < ((((a:ℤ)*q+N).toNat:ℕ):ℝ) := by
  classical
  have hg : ∀ᶠ Q : ℝ in atTop, 8 ≤ Q^(7/40:ℝ) := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/40)).eventually (eventually_ge_atTop 8)
  have hz := ((tendsto_rpow_atTop (sub_pos.mpr hζ)).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (2:ℝ))
  filter_upwards [multiplier_height_bounds k hB,hg,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hz,
    eventually_ge_atTop (max 4 (2*(N.natAbs:ℝ)))] with Q ht hg hL hz hQ
  intro x
  have hQ4 : 4 ≤ Q := (le_max_left _ _).trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hNQ := (le_max_right _ _).trans hQ
  have hN1 : (N:ℝ) ≤ N.natAbs := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]; exact le_abs_self _
  have hN2 : -(N.natAbs:ℝ) ≤ N := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]; exact neg_abs_le _
  have hx : Q ≤ x := by dsimp [x,cofactorScale]; nlinarith [mul_le_mul_of_nonneg_right ht.1 hQ0.le]
  have hx' : x ≤ Q^(11/10:ℝ) := calc
    _ ≤ Q^(1/10:ℝ)*Q := mul_le_mul_of_nonneg_right ht.2 hQ0.le
    _ = _ := by rw [show (11/10:ℝ) = 1/10+1 by norm_num,Real.rpow_add hQ0,Real.rpow_one]
  have hpow {s : ℝ} (hs : 0 ≤ s) : x^s ≤ Q^((11/10:ℝ)*s) := by
    rw [Real.rpow_mul hQ0.le]; exact Real.rpow_le_rpow (hQ0.trans_le hx).le hx' hs
  have hsmall : x^(9/10:ℝ) ≤ Q := (hpow (s:=9/10) (by norm_num)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (11/10:ℝ)*(9/10) ≤ 1))
  have hthree : 8*x^(3/4:ℝ) ≤ Q := calc
    _ ≤ Q^(7/40:ℝ)*Q^((11/10:ℝ)*(3/4)) := mul_le_mul hg (hpow (by norm_num)) (Real.rpow_nonneg (hQ0.trans_le hx).le _) (Real.rpow_nonneg hQ0.le _)
    _ = Q := by rw [←Real.rpow_add hQ0]; norm_num
  have hc : ((multiplierSet k B Q).card:ℝ) ≤ multiplierHeight k B Q+2 := by
    have h := card_le_card (filter_subset _ _ : multiplierSet k B Q ⊆ _)
    rw [card_range] at h
    change (multiplierSet k B Q).card ≤ ⌈multiplierHeight k B Q⌉₊+1 at h
    exact (show ((multiplierSet k B Q).card:ℝ) ≤ (⌈multiplierHeight k B Q⌉₊:ℝ)+1 by exact_mod_cast h).trans
      (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans ht.1)])
  refine ⟨hx,hx',hsmall,hc.trans ((show multiplierHeight k B Q + 2 ≤ Q^(1/10:ℝ) by linarith [ht.1,ht.2]).trans
    ((Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num : (1/10:ℝ) ≤ 1/6)).trans
      (Real.rpow_le_rpow hQ0.le hx (by norm_num)))),?_⟩
  intro a ha q hq hq'
  obtain ⟨hap, hau⟩ := multiplier_height_mem ha (zero_lt_one.trans_le hL)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast hap
  have hq0 : (0:ℝ) ≤ q := by positivity
  have hlo := mul_le_mul_of_nonneg_right ha1 hq0
  have hup := mul_le_mul hau hq' hq0 (zero_le_one.trans ht.1)
  have lower : 4*x^(3/4:ℝ) ≤ (a:ℝ)*q+N := by linarith
  refine ⟨lower,?_,?_⟩
  · dsimp [x,cofactorScale]
    nlinarith [mul_le_mul_of_nonneg_right ht.1 hQ0.le]
  · have hx0 := hQ0.trans_le hx
    have hxL : 0 < Real.log x := Real.log_pos (by linarith)
    have hζQ : (Real.log x)^ζ ≤ (3/4:ℝ)*Real.log x := by
      change 2 ≤ (Real.log Q)^(1-ζ) at hz
      have hr := hz.trans (Real.rpow_le_rpow (zero_le_one.trans hL) (Real.log_le_log hQ0 hx) (sub_nonneg.mpr hζ.le))
      have he : (Real.log x)^ζ*(Real.log x)^(1-ζ) = Real.log x := by
        rw [←Real.rpow_add hxL,show ζ+(1-ζ) = 1 by ring,Real.rpow_one]
      linarith [mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hxL.le ζ)]
    have he := Real.exp_le_exp.mpr hζQ
    rw [mul_comm,←Real.rpow_def_of_pos hx0] at he
    have hp : (0:ℤ) < (a:ℤ)*q+N := by exact_mod_cast (show (0:ℝ) < (a:ℝ)*q+N by
      linarith [Real.rpow_pos_of_pos hx0 (3/4:ℝ)])
    have hh : ((((a:ℤ)*q+N).toNat:ℕ):ℝ) = (a:ℝ)*q+N := by exact_mod_cast Int.toNat_of_nonneg hp.le
    rw [hh]; linarith [Real.rpow_pos_of_pos hx0 (3/4:ℝ)]


/-- Simultaneous cutoff and interval comparisons at the cofactor scale.
The exponent b may be chosen after the multiplier height bound. -/
theorem dyadic_cutoffs (k : ℕ) {B κ ζ b : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ)
    (hζ : 0 < ζ) (hζ' : ζ < 1) (_hb : 0 ≤ b) (N : ℤ) :
    ∀ᶠ Q : ℝ in atTop,
    let x := cofactorScale k B Q
    let L := Real.log Q
    let X := Real.log x
    let z := Real.exp (X^ζ)
    let w := L^κ
    let U := x^(1/10:ℝ)
    let S := (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter Nat.Prime
    2 ≤ Q ∧ Q ≤ x ∧ x^(9/10:ℝ) ≤ 2*Q ∧ 1 ≤ L ∧ L ≤ X ∧ X ≤ 2*L ∧
      2 ≤ w ∧ w ≤ z ∧ (N.natAbs:ℝ) ≤ w ∧ 2*L^b ≤ z ∧ z ≤ Q ∧
      0 < S.card ∧ 2*Q ≤ 8*(S.card:ℝ)*X ∧
      ∀ q ∈ Ioc ⌊Q⌋₊ ⌊2*Q⌋₊, ∀ a ∈ multiplierSet k B Q,
        0 < (a:ℤ)*q+N ∧ U ≤ ((((a:ℤ)*q+N).toNat:ℕ):ℝ) ∧ ((((a:ℤ)*q+N).toNat:ℕ):ℝ) ≤ x := by
  let J := max κ (b+1)
  have hJ : 0 < J := hκ.trans_le (le_max_left _ _)
  have hsmall := (isLittleO_log_rpow_atTop hζ).bound (inv_pos.mpr hJ)
  filter_upwards [cofactor_geometry k hB hζ' N, prime_interval_lower, eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually hsmall,
    ((tendsto_rpow_atTop hκ).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop (max 2 (N.natAbs:ℝ))),
    ((tendsto_rpow_atTop (sub_pos.mpr hζ')).comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 2)]
    with Q hg hprime hQ hL hs hw hzz
  intro x L X z w U S
  obtain ⟨hQx,hxQ,hgeom,_,hv⟩ := hg
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hXL : L ≤ X := Real.log_le_log hQ0 hQx
  have hX0 : 0 < X := hL0.trans_le hXL
  have hX2 : X ≤ 2*L := by
    have h := Real.log_le_log (hQ0.trans_le hQx) hxQ
    rw [Real.log_rpow hQ0] at h; change X ≤ _*L at h; linarith
  have hzbig : L^J ≤ z := by
    rw [Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    change ‖Real.log L‖ ≤ J⁻¹*‖L^ζ‖ at hs
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL1),Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hs
    have h := mul_le_mul_of_nonneg_left hs hJ.le
    rw [←mul_assoc,mul_inv_cancel₀ hJ.ne',one_mul,mul_comm] at h
    exact h.trans (Real.rpow_le_rpow hL0.le hXL hζ.le)
  have hwb : w ≤ z := (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)).trans hzbig
  have hheight : 2*L^b ≤ z := by
    calc _ ≤ L^b*L := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg hL0.le _)
         _ = L^(b+1) := (Real.rpow_add_one hL0.ne' _).symm
         _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)).trans hzbig
  have hzQ : z ≤ Q := by
    rw [← Real.exp_log hQ0]
    apply Real.exp_le_exp.mpr
    have hsub := hzz.trans (Real.rpow_le_rpow hL0.le hXL (sub_nonneg.mpr hζ'.le))
    have he : X^ζ*X^(1-ζ)=X := by rw [←Real.rpow_add hX0,show ζ+(1-ζ)=1 by ring,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hX0.le ζ)]
  have hSc : 0 < S.card := by
    by_contra! hh
    have h : S.card = 0 := by omega
    change Q ≤ 4*(S.card:ℝ)*L at hprime
    rw [h] at hprime; simp at hprime; linarith
  have hden : 2*Q ≤ 8*(S.card:ℝ)*X := by
    change Q ≤ 4*(S.card:ℝ)*L at hprime
    nlinarith [mul_le_mul_of_nonneg_left hXL (Nat.cast_nonneg (α:=ℝ) S.card)]
  refine ⟨hQ,hQx,hgeom.trans (by linarith),hL1,hXL,hX2,(le_max_left _ _).trans hw,hwb,
    (le_max_right _ _).trans hw,hheight,hzQ,hSc,hden,?_⟩
  intro q hq a ha
  obtain ⟨hl,hu,_⟩ := hv a ha q ((Nat.floor_lt hQ0.le).mp (mem_Ioc.mp hq).1)
    ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hq).2)
  have hx1 : 1 ≤ x := by linarith
  have hU : U ≤ x^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hpos := Real.rpow_pos_of_pos (hQ0.trans_le hQx) (3/4:ℝ)
  have hi : 0 < (a:ℤ)*q+N := by exact_mod_cast (show 0 < (a:ℝ)*q+N by linarith)
  have hh : ((((a:ℤ)*q+N).toNat:ℕ):ℝ)=(a:ℝ)*q+N := by exact_mod_cast (Int.toNat_of_nonneg hi.le)
  rw [hh]; exact ⟨hi,by linarith,hu⟩

end KcShiftTuple
