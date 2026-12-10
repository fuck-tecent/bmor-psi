import Mathlib
import Conjectures.Goldbach.KcShiftThm115RTupleAverage

open Finset Filter KcShiftTuple

namespace KcShiftCor116

/-- Integrating the reciprocal logarithm across the dyadic interval costs at most one extra logarithm. -/
private theorem dyadicLi {Q : ℝ} (hQ : 2 ≤ Q) :
    |(ChenCore.li2 (2*Q) - ChenCore.li2 Q) - Q / Real.log Q| ≤ Q / (Real.log Q)^2 := by
  let L := Real.log Q
  have hQ0 : 0 < Q := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hQ2 : Q ≤ 2*Q := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hi : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) MeasureTheory.volume Q (2*Q) := (PrimeBV.continuousOn_inv_log (by linarith : 1 < Q)).intervalIntegrable_of_Icc hQ2
  have hi₀ : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) MeasureTheory.volume 2 Q := (PrimeBV.continuousOn_inv_log (by norm_num : (1:ℝ) < 2)).intervalIntegrable_of_Icc hQ
  rw [PrimeBV.li2_eq_integral (hQ.trans hQ2), PrimeBV.li2_eq_integral hQ,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ hi, add_sub_cancel_left]
  have upper := intervalIntegral.integral_mono_on hQ2 hi
    (intervalIntegrable_const (c := L⁻¹)) (fun x hx => inv_anti₀ hL (Real.log_le_log hQ0 hx.1))
  have lower := intervalIntegral.integral_mono_on hQ2
    (intervalIntegrable_const (c := (Real.log (2*Q))⁻¹)) hi (fun x hx =>
      inv_anti₀ (Real.log_pos (by linarith [hx.1])) (Real.log_le_log (by linarith [hx.1]) hx.2))
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2*Q-Q = Q by ring] at upper lower
  rw [Real.log_mul (by norm_num) hQ0.ne'] at lower
  change |_ - Q/L| ≤ Q/L^2
  apply abs_le.mpr
  constructor
  · have hprod : Q/L - Q/L^2 ≤ Q*(Real.log 2+L)⁻¹ := by
      field_simp [hL.ne', (add_pos h2 hL).ne', hL, add_pos h2 hL]
      nlinarith only [h2, mul_nonneg hL.le (sub_nonneg.mpr h2le)]
    change Q*(Real.log 2+L)⁻¹ ≤ _ at lower
    linarith
  · rw [← div_eq_mul_inv] at upper
    linarith [div_nonneg hQ0.le (sq_nonneg L)]

private theorem dyadicPrimes : ∃ A : ℝ, 0 < A ∧ ∀ᶠ Q : ℝ in atTop,
    |primeDelta Q - Q / Real.log Q| ≤ A*Q/(Real.log Q)^2 := by
  obtain ⟨C,hC,hp⟩ := PrimeBV.pnt_li2_error 2 (by norm_num)
  have repr (x : ℝ) : primeTotal x = ((Icc 1 ⌊x⌋₊).filter Nat.Prime).card := by
    unfold primeTotal
    congr 1
    ext p
    simp only [mem_filter, mem_range, mem_Icc, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  refine ⟨3*C+1,by positivity,?_⟩
  filter_upwards [hp, (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hp,
    eventually_ge_atTop (2:ℝ)] with Q h₁ h₂ hQ
  have hQ0 : 0 < Q := by linarith
  have hL := Real.log_pos (show 1 < Q by linarith)
  have hm := Real.log_le_log hQ0 (show Q ≤ 2*Q by linarith)
  have he (x : ℝ) (hx : 0 < Real.log x) :
      (Real.log x)^(-(2:ℝ)) = ((Real.log x)^2)⁻¹ := by rw [Real.rpow_neg hx.le, Real.rpow_two]
  change |_ - ChenCore.li2 (2*Q)| ≤ _ * (2*Q) * (Real.log (2*Q))^(-(2:ℝ)) at h₂
  rw [← repr, he Q hL] at h₁
  rw [← repr, he (2*Q) (hL.trans_le hm)] at h₂
  have hb := h₂.trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (sq_pos_of_pos hL) (pow_le_pow_left₀ hL.le hm 2)) (by positivity))
  have hd := dyadicLi hQ
  simp only [id_eq] at hb
  rw [abs_le] at h₁ hb hd ⊢
  unfold primeDelta
  simp only [div_eq_mul_inv] at hd ⊢
  constructor <;> linarith only [h₁.1,h₁.2,hb.1,hb.2,hd.1,hd.2]

/-- The Euler product grows slowly enough, uniformly over the multiplier pairs, for the change of main term. -/
private theorem seriesBound {B : ℝ} (hB : 2 ≤ B) {N : ℤ} (hN : N ≠ 0) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ Q : ℝ in atTop, ∀ t ∈ tupleSet 2 9 B Q,
      |∏' p, tupleFactor N t p| ≤ H*(Real.log Q)^(1/2:ℝ) := by
  obtain ⟨b,hb,hm⟩ := multiplier_members (k := 9) hB N hN
  obtain ⟨C,hC,htr⟩ := uniform_euler_truncation 2 hN 1 b 1 (by norm_num) hb (by norm_num)
  obtain ⟨D,hD,hn⟩ := small_normalizer_bound
  refine ⟨2*D^2,by positivity,?_⟩
  filter_upwards [hm, Real.tendsto_log_atTop.eventually htr,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 2 C)),
    Real.tendsto_log_atTop.eventually
      ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one)]
    with Q hmem htr hL hslow
  let L := Real.log Q
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLC : C ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  intro t ht
  simp only [tupleSet,mem_filter] at ht
  obtain ⟨hf,hinj⟩ := ht
  have hsmall := htr t hinj (fun i => by
    obtain ⟨ha,hsize,_⟩ := hmem _ (Fintype.mem_piFinset.mp hf i)
    refine ⟨ha,?_⟩
    rw [one_mul]
    exact_mod_cast hsize.trans (Nat.le_ceil _))
  let P := ∏ p ∈ range (⌊L⌋₊+1), tupleFactor N t p
  change |(∏' p, tupleFactor N t p) - _| ≤ _ at hsmall
  simp only [Real.rpow_one] at hsmall
  change |(∏' p, tupleFactor N t p) - P| ≤ C/L*|P| at hsmall
  have hdiff := hsmall.trans (mul_le_of_le_one_left (abs_nonneg P) ((div_le_one hL0).mpr hLC))
  have hnL := hn L hL2
  have hpre : |P| ≤ (D*Real.log L)^2 :=
    (prefix_bound 2 N t hL2).trans (pow_le_pow_left₀ hnL.1.le hnL.2 2)
  change ‖(Real.log L)^(2:ℝ)‖ ≤ 1*‖L^(1/2:ℝ)‖ at hslow
  simp only [one_mul, Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log L)),
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hslow
  have hz := abs_add_le ((∏' p, tupleFactor N t p) - P) P
  rw [sub_add_cancel] at hz
  change _ ≤ 2*D^2*L^(1/2:ℝ)
  nlinarith only [hz,hdiff,hpre,mul_le_mul_of_nonneg_left hslow (sq_nonneg D)]

private theorem transfer {x S d Q L C A H γ : ℝ} (hQ : 0 < Q) (hL : 1 ≤ L)
    (hC : 0 < C) (hA : 0 < A) (hH : 0 < H) (hγ : γ ≤ 1)
    (hd : |d-Q/L| ≤ A*Q/L^2) (hS : |S| ≤ H*L^(1/2:ℝ))
    (hx : |x-S*d/L^2| ≤ C*L^(-(γ/2))*d/L^2) :
    |x-S*Q/L^3| ≤ (C*(1+A)+H*A)*L^(-(γ/2))*Q/L^3 := by
  let u := L^(-(γ/2))
  have hL0 := zero_lt_one.trans_le hL
  have hu : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hscale : L^(1/2:ℝ) ≤ u*L := by
    dsimp [u]
    calc _ ≤ L^(-(γ/2)+1) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
         _ = _ := by rw [Real.rpow_add hL0,Real.rpow_one]
  have hd' : d ≤ (1+A)*Q/L := by
    have he : A*Q/L^2 ≤ A*Q/L := by
      apply div_le_div_of_nonneg_left (by positivity) hL0
      nlinarith only [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
    linarith only [(abs_le.mp hd).2,he,show (1+A)*Q/L = Q/L + A*Q/L by ring]
  have h₁ := mul_le_mul_of_nonneg_left hd' (mul_nonneg hC.le hu)
  have h₂ := mul_le_mul hS hd (abs_nonneg _) (mul_nonneg hH.le (Real.rpow_nonneg hL0.le _))
  have h₃ := mul_le_mul_of_nonneg_right hscale (show 0 ≤ H*(A*Q/L^2) by positivity)
  have hid : S*d/L^2-S*Q/L^3 = S*(d-Q/L)/L^2 := by field_simp
  have hh := abs_sub_le x (S*d/L^2) (S*Q/L^3)
  rw [hid,abs_div,abs_mul,abs_of_nonneg (sq_nonneg L)] at hh
  change |x-S*d/L^2| ≤ C*u*d/L^2 at hx
  change _ ≤ (C*(1+A)+H*A)*u*Q/L^3
  calc
    _ ≤ (C*u*d + |S| * |d-Q/L|) /L^2 := hh.trans (by rw [add_div]; linarith only [hx])
    _ ≤ (C*u*((1+A)*Q/L) + H*L^(1/2:ℝ)*(A*Q/L^2))/L^2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg L)
    _ ≤ (C*u*((1+A)*Q/L) + u*L*(H*(A*Q/L^2)))/L^2 :=
      div_le_div_of_nonneg_right (by linarith only [h₃]) (sq_nonneg L)
    _ = _ := by field_simp

end KcShiftCor116

open KcShiftCor116

theorem Conjectures.Goldbach.KcShiftCor116TripleCofactor :
let dq := fun (k : ℕ) (B : ℝ) (Q : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, 2 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ 4 * (Real.log Q) ^ ((7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let dset := fun (k : ℕ) (B : ℝ) (Q : ℝ) => @Finset.filter ℕ (dq k B Q) (Classical.decPred (dq k B Q)) (Finset.range (Nat.ceil (4 ^ k * (Real.log Q) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 6)) + 1)); let nu := fun (N : ℤ) (a b : ℕ) (p : ℕ) => ((@Finset.filter ℕ (fun u : ℕ => Nat.Coprime u p ∧ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) % (p : ℤ) = 0) (Classical.decPred _) (Finset.range p)).card : ℝ); let Sab := fun (N : ℤ) (a b : ℕ) => ∏' p : ℕ, if Nat.Prime p then (1 - nu N a b p / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) ^ (-(2 : ℝ)) else 1; let cnt3 := fun (Q : ℝ) (N : ℤ) (a b : ℕ) => @Finset.filter ℕ (fun q : ℕ => Nat.Prime q ∧ Q < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q ∧ Nat.Prime (((a : ℤ) * (q : ℤ) + N).toNat) ∧ Nat.Prime (((b : ℤ) * (q : ℤ) + N).toNat)) (Classical.decPred _) (Finset.Icc (Nat.floor Q + 1) (Nat.floor (2 * Q))); ∀ N : ℤ, N ≠ 0 → Even N → ∀ γ : ℝ, 0 < γ → γ < 1 / 4 →
  ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 3 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      ∃ E : Finset (ℕ × ℕ), (∀ ab ∈ E, ab.1 ∈ dset 9 B Q ∧ ab.2 ∈ dset 9 B Q ∧ ab.1 ≠ ab.2) ∧
        ((E.card : ℝ) ≤ C * ((dset 9 B Q).card : ℝ) ^ 2 * (Real.log Q) ^ (-(γ / 2))) ∧
        ∀ a ∈ dset 9 B Q, ∀ b ∈ dset 9 B Q, a ≠ b → (a, b) ∉ E →
          |(((cnt3 Q N a b).card : ℝ)) - Sab N a b * Q / (Real.log Q) ^ 3| ≤ C * (Real.log Q) ^ (-(γ / 2)) * Q / (Real.log Q) ^ 3 := by
  classical
  intro dq dset nu Sab cnt3 N hN hEven γ hγ hquarter
  have hγ₁ : γ ≤ 1 := by linarith
  obtain ⟨B₁,hB₁,hthm⟩ := Conjectures.Goldbach.KcShiftThm115RTupleAverage
    2 (by decide) 9 (by decide) γ hγ (by norm_num; linarith)
  refine ⟨B₁,hB₁,?_⟩
  intro B hB
  obtain ⟨C,hC,Q₁,hQ₁,hcounts⟩ := hthm B hB N hN hEven
  obtain ⟨A,hA,hpr⟩ := dyadicPrimes
  obtain ⟨H,hH,hser⟩ := seriesBound (hB₁.trans hB) hN
  let K := C*(1+A)+H*A
  have hCK : C ≤ K := by dsimp [K]; nlinarith only [mul_pos hC hA, mul_pos hH hA]
  refine ⟨K,hC.trans_le hCK,?_⟩
  suffices hev : ∀ᶠ Q : ℝ in atTop, 3 ≤ Q ∧ _ from by
    obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp hev
    exact ⟨Q₀,(hQ₀ _ le_rfl).1,fun Q hQ => (hQ₀ Q hQ).2⟩
  filter_upwards [eventually_ge_atTop Q₁,hpr,hser,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with Q hQ hd hs hL
  have hQ3 := hQ₁.trans hQ
  have hQ0 : 0 < Q := by linarith
  have hL0 := zero_lt_one.trans_le hL
  obtain ⟨T,hT,hcard,hgood⟩ := (hcounts Q hQ).2 hγ₁
  change T ⊆ tupleSet 2 9 B Q at hT
  let pair : (Fin 2 → ℕ) ↪ ℕ × ℕ :=
    ⟨fun t => (t 0,t 1), by
      intro t s h
      funext i
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h⟩
  refine ⟨hQ3,T.map pair,?_,?_,?_⟩
  · intro ab hab
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hab
    have htt := hT ht
    simp only [tupleSet,mem_filter] at htt
    have hm := Fintype.mem_piFinset.mp htt.1
    have hi := htt.2
    exact ⟨hm 0,hm 1,fun h => (by decide : (0:Fin 2) ≠ 1) (hi h)⟩
  · rw [card_map]
    exact hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK
      (sq_nonneg _)) (Real.rpow_nonneg hL0.le _))
  · intro a ha b hb hab hout
    let t : Fin 2 → ℕ := ![a,b]
    have ht : t ∈ tupleSet 2 9 B Q := by
      simp only [tupleSet,mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
      · intro i
        fin_cases i
        · exact ha
        · exact hb
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hab hij).elim
        · exact (hab hij.symm).elim
        · rfl
    have hnot : t ∉ T := fun h => hout (mem_map.mpr ⟨t,h,rfl⟩)
    have hc := hgood t ht hnot
    let S := ∏' p, tupleFactor N t p
    change |((shiftedCount N t Q).card:ℝ) - S*primeDelta Q/(Real.log Q)^2| ≤
      C*(Real.log Q)^(-(γ/2))*primeDelta Q/(Real.log Q)^2 at hc
    have hcnt : shiftedCount N t Q = cnt3 Q N a b := by
      ext q
      simp [shiftedCount,cnt3,Fin.forall_fin_two,t]
    have hS : S = Sab N a b := by
      unfold S Sab
      apply tprod_congr
      intro p
      simp [tupleFactor,roots,nu,Fin.prod_univ_two,t]
    have bound := transfer hQ0 hL hC hA hH hγ₁ hd (hs t ht) hc
    change |((shiftedCount N t Q).card:ℝ)-S*Q/(Real.log Q)^3| ≤
      K*(Real.log Q)^(-(γ/2))*Q/(Real.log Q)^3 at bound
    simpa only [hcnt,hS] using bound
