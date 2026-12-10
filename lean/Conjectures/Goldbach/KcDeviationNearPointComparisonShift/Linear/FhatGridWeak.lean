import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.PrimeGridWeak
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PrefixToIntervals

/- Prime and coprime-model components on the same finite grid.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset Erdos12Proof KcNpc

noncomputable section

private theorem fweak_unitExp_eq_eK (x : ℝ) : Erdos12Proof.unitExp x = eK x := by
  unfold Erdos12Proof.unitExp eK
  congr 1
  push_cast
  ring

private theorem weak_add_lift {x A a : ℝ} {m n : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hm : m ≤ 2 * n) (h : x * (n : ℝ) ^ a ≤ A) :
    x * (m : ℝ) ^ a ≤ A * (2 : ℝ) ^ a := by
  have hmn : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ x * (2 * (n : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmn ha) hx
    _ = x * (n : ℝ) ^ a * (2 : ℝ) ^ a := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem gridWeak_add_le {ι : Type*} {S : Finset ι} {f g u : ι → ℝ} {A B a : ℝ}
    (hf : GridWeak S f A a) (hg : GridWeak S g B a)
    (fnn : ∀ i ∈ S, 0 ≤ f i) (gnn : ∀ i ∈ S, 0 ≤ g i) (ha : 0 ≤ a)
    (hu : ∀ i ∈ S, u i ≤ f i + g i) :
    GridWeak S u ((A + B) * (2 : ℝ) ^ a) a := by
  classical
  intro E hES hE
  let U := E.filter (fun i => f i * (E.card : ℝ) ^ a ≤ A * (2 : ℝ) ^ a)
  have hUE : U ⊆ E := filter_subset _ _
  have hpos := card_pos.mpr hE
  have hhalf : E.card ≤ 2 * U.card := by
    by_contra hsmall
    have hc : (E \ U).card = E.card - U.card := card_sdiff_of_subset hUE
    have hne : (E \ U).Nonempty := card_pos.mp (by omega)
    obtain ⟨i, hi, hi'⟩ := hf (E \ U) (fun _ h => hES (mem_sdiff.mp h).1) hne
    obtain ⟨hiE, hiU⟩ := mem_sdiff.mp hi
    exact hiU (mem_filter.mpr ⟨hiE,
      weak_add_lift (fnn i (hES hiE)) ha (by omega) hi'⟩)
  have hUne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, hi'⟩ := hg U (fun _ h => hES (hUE h)) hUne
  have hiE := hUE hi
  have hg' := weak_add_lift (gnn i (hES hiE)) ha hhalf hi'
  have hf' := (mem_filter.mp hi).2
  refine ⟨i, hiE, ?_⟩
  calc
    _ ≤ (f i + g i) * (E.card : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (hu i (hES hiE)) (by positivity)
    _ = f i * (E.card : ℝ) ^ a + g i * (E.card : ℝ) ^ a := by ring
    _ ≤ A * (2 : ℝ) ^ a + B * (2 : ℝ) ^ a := add_le_add hf' hg'
    _ = _ := by ring

noncomputable def primeInitial (b : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 b).filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * eK ((n : ℝ) * α)

noncomputable def primeInitialWeakConstant (δ : ℝ) : ℝ :=
  quadraticLogWeakConstant (33 * linearPrimeRestrictionConstant * (16 * (1 : ℝ)) ^ 2) δ +
    Real.sqrt 32

theorem prime_initial_gridWeak_eventually (δ : ℝ) (hδ : 0 < δ) :
    ∃ h0 : ℝ, 1 ≤ h0 ∧ ∀ (h : ℝ) (b J : ℕ), h0 ≤ h → b ≤ Nat.floor h →
      0 < J → (J : ℝ) ≤ 32 * h →
      GridWeak (range J) (fun j => ‖primeInitial b (-(j : ℝ) / J)‖)
        (primeInitialWeakConstant δ * h) (1 / 2 - 2 * δ) := by
  classical
  obtain ⟨h0, hh0, hweak⟩ := prime_grid_weak_bound_eventually 1 δ (by norm_num) hδ
  refine ⟨h0, hh0, ?_⟩
  intro h b J hh hb hJ hJh
  have hh1 : 1 ≤ h := hh0.trans hh
  have hhp : 0 < h := zero_lt_one.trans_le hh1
  let P := (Icc 1 b).filter Nat.Prime
  let T : Finset ℤ := naturalIntegerSet P
  let c : ℤ → ℂ := fun n => (Real.log (n : ℝ) : ℂ)
  have hbound : ∀ p ∈ P, (p : ℝ) ≤ h := by
    intro p hp
    exact (Nat.cast_le.mpr ((mem_Icc.mp (mem_filter.mp hp).1).2.trans hb)).trans
      (Nat.floor_le hhp.le)
  have hinterval : ∀ n ∈ T, (0 : ℝ) ≤ n ∧ (n : ℝ) ≤ 0 + h := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    simpa only [Function.Embedding.coeFn_mk, Int.cast_natCast, zero_add] using
      And.intro (Nat.cast_nonneg p) (hbound p hp)
  have hpositive : ∀ n ∈ T, (0 : ℤ) ≤ n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    exact Int.natCast_nonneg p
  have hprime : ∀ n ∈ T, n.toNat.Prime := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    simpa only [Function.Embedding.coeFn_mk, Int.toNat_natCast] using (mem_filter.mp hp).2
  have hcoeff : ∀ n ∈ T, ‖c n‖ ≤ 1 * Real.log h := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have hpprime := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hpprime.pos
    change ‖(Real.log (p : ℝ) : ℂ)‖ ≤ 1 * Real.log h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp1), one_mul]
    exact Real.log_le_log (zero_lt_one.trans_le hp1) (hbound p hp)
  have hrepr (j : ℕ) : primeGridFourier T c J j = primeInitial b (-(j : ℝ) / J) := by
    unfold primeGridFourier finiteFourierSum primeInitial
    dsimp only [T, naturalIntegerSet, c]
    rw [sum_map]
    simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, fweak_unitExp_eq_eK]
    apply sum_congr rfl
    intro p hp
    exact congrArg (fun x : ℝ => (Real.log (p : ℝ) : ℂ) * eK x)
      (mul_comm (-(j : ℝ) / (J : ℝ)) (p : ℝ))
  have hw := hweak h hh J hJ hJh T c 0 hinterval hpositive hprime hcoeff
  simpa only [hrepr, primeInitialWeakConstant, one_mul] using hw

private theorem model_grid_conj (V b : ℕ) (α : ℝ) :
    model V 1 b (-α) = (starRingEnd ℂ) (model V 1 b α) := by
  have he (x : ℝ) : eK (-x) = (starRingEnd ℂ) (eK x) := by
    unfold eK
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold model
  rw [map_sum]
  apply sum_congr rfl
  intro t ht
  rw [show (t : ℝ) * (-α) = -((t : ℝ) * α) by ring, he]

theorem model_grid_energy (V b J : ℕ) (hJ : 0 < J) (hbJ : b < J)
    (h : ℝ) (hh : 0 ≤ h) (hb : (b : ℝ) ≤ h) (hJh : (J : ℝ) ≤ 32 * h) :
    ∑ j ∈ range J, ‖model V 1 b (-(j : ℝ) / J)‖ ^ 2 ≤ 32 * h ^ 2 := by
  classical
  let U := (Icc 1 b).filter (fun t => Nat.Coprime t V)
  let u : ℕ → ℝ := fun t => if t ∈ U then 1 else 0
  have hsub : U ⊆ range J := by
    intro t ht
    exact mem_range.mpr (((mem_Icc.mp (mem_filter.mp ht).1).2).trans_lt hbJ)
  have hcard : (U.card : ℝ) ≤ h := by
    have hc : U.card ≤ b := by
      calc
        _ ≤ (Icc 1 b).card := card_le_card (filter_subset _ _)
        _ = b := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr hc).trans hb
  have hdft (j : ℕ) : dft J u j = model V 1 b ((j : ℝ) / J) := by
    calc
      _ = ∑ t ∈ U, (u t : ℂ) * eK ((t : ℝ) * j / J) := by
        unfold dft
        symm
        apply sum_subset hsub
        intro t ht hnot
        simp only [u, if_neg hnot, Complex.ofReal_zero, zero_mul]
      _ = _ := by
        unfold model
        apply sum_congr rfl
        intro t ht
        simp only [u, if_pos ht, Complex.ofReal_one, one_mul, mul_div_assoc]
  have henergy : ∑ t ∈ range J, u t ^ 2 = (U.card : ℝ) := by
    calc
      _ = ∑ t ∈ U, u t ^ 2 := by
        symm
        apply sum_subset hsub
        intro t ht hnot
        simp only [u, if_neg hnot, zero_pow (by decide : 2 ≠ 0)]
      _ = ∑ _t ∈ U, (1 : ℝ) := by
        apply sum_congr rfl
        intro t ht
        simp only [u, if_pos ht, one_pow]
      _ = _ := by simp only [sum_const, nsmul_eq_mul, mul_one]
  have hJR : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hp := parseval_l2 J u (Nat.succ_le_of_lt hJ)
  have hsum : ∑ j ∈ range J, ‖dft J u j‖ ^ 2 ≤ (J : ℝ) * h := by
    calc
      _ = (J : ℝ) * ((1 / (J : ℝ)) * ∑ j ∈ range J, ‖dft J u j‖ ^ 2) := by
        field_simp [hJR.ne']
      _ = (J : ℝ) * ∑ t ∈ range J, u t ^ 2 := by rw [hp]
      _ = (J : ℝ) * U.card := by rw [henergy]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard hJR.le
  have hnorm (j : ℕ) : ‖model V 1 b (-(j : ℝ) / J)‖ = ‖dft J u j‖ := by
    rw [neg_div, model_grid_conj, Complex.norm_conj, hdft]
  simp_rw [hnorm]
  exact hsum.trans (by nlinarith only [mul_le_mul_of_nonneg_right hJh hh])

theorem weighted_model_gridWeak (z h δ : ℝ) (b J : ℕ) (hJ : 0 < J)
    (hbJ : b < J) (hh : 0 ≤ h) (hb : (b : ℝ) ≤ h)
    (hJh : (J : ℝ) ≤ 32 * h) (hδ : 0 < δ) :
    GridWeak (range J) (fun j => ‖(kap z : ℂ) * model (Vz z) 1 b (-(j : ℝ) / J)‖)
      (Real.sqrt 32 * kap z * h) (1 / 2 - 2 * δ) := by
  have hk : 0 ≤ kap z := by unfold kap; positivity
  have he := model_grid_energy (Vz z) b J hJ hbJ h hh hb hJh
  have hn (j : ℕ) : ‖(kap z : ℂ) * model (Vz z) 1 b (-(j : ℝ) / J)‖ =
      kap z * ‖model (Vz z) 1 b (-(j : ℝ) / J)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
  have he' : ∑ j ∈ range J, ‖(kap z : ℂ) * model (Vz z) 1 b (-(j : ℝ) / J)‖ ^ 2 ≤
      32 * kap z ^ 2 * h ^ 2 := by
    simp_rw [hn, mul_pow]
    rw [← mul_sum]
    have hm := mul_le_mul_of_nonneg_left he (sq_nonneg (kap z))
    nlinarith only [hm]
  apply gridWeak_of_level (fun _ _ => norm_nonneg _) (by positivity)
  intro E hES hE v hv hvalues
  have hm : 1 ≤ (E.card : ℝ) := by exact_mod_cast card_pos.mpr hE
  have hlevel : v ^ 2 * E.card ≤ 32 * kap z ^ 2 * h ^ 2 := by
    calc
      _ = ∑ _j ∈ E, v ^ 2 := by simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ E, ‖(kap z : ℂ) * model (Vz z) 1 b (-(j : ℝ) / J)‖ ^ 2 :=
        sum_le_sum (fun j hj => pow_le_pow_left₀ hv.le (hvalues j hj) 2)
      _ ≤ ∑ j ∈ range J, ‖(kap z : ℂ) * model (Vz z) 1 b (-(j : ℝ) / J)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hES (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := he'
  have hcardpow : ((E.card : ℝ) ^ (1 / 2 - 2 * δ)) ^ 2 ≤ (E.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg E.card)]
    apply Real.rpow_le_self_of_one_le hm
    norm_num
    <;> linarith
  have hsquare : (v * (E.card : ℝ) ^ (1 / 2 - 2 * δ)) ^ 2 ≤
      (Real.sqrt 32 * kap z * h) ^ 2 := by
    calc
      _ = v ^ 2 * ((E.card : ℝ) ^ (1 / 2 - 2 * δ)) ^ 2 := mul_pow _ _ _
      _ ≤ v ^ 2 * E.card := mul_le_mul_of_nonneg_left hcardpow (sq_nonneg _)
      _ ≤ 32 * kap z ^ 2 * h ^ 2 := hlevel
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  exact le_of_sq_le_sq hsquare (by positivity)

theorem fhat_prime_model_split (z : ℝ) (b : ℕ) (α : ℝ) :
    fhat z 1 b α = primeInitial b α - (kap z : ℂ) * model (Vz z) 1 b α := by
  classical
  have hp : (∑ t ∈ Icc 1 b, (pw t : ℂ) * eK ((t : ℝ) * α)) = primeInitial b α := by
    unfold primeInitial
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    by_cases h : t.Prime <;> simp [pw, h]
  have hq : (kap z : ℂ) * model (Vz z) 1 b α =
      ∑ t ∈ Icc 1 b, (if Nat.Coprime t (Vz z) then (kap z : ℂ) else 0) * eK ((t : ℝ) * α) := by
    unfold model
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro t ht
    split_ifs <;> simp
  rw [← hp, hq, ← sum_sub_distrib]
  unfold fhat
  apply sum_congr rfl
  intro t ht
  unfold Fw
  split_ifs <;> push_cast <;> ring

theorem fhat_gridWeak (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) :
    ∃ C h0 : ℝ, 1 ≤ C ∧ 1 ≤ h0 ∧ ∀ (h z : ℝ) (b J : ℕ),
      h0 ≤ h → 2 ≤ z → b ≤ Nat.floor h → Nat.floor h < J → (J : ℝ) ≤ 32 * h →
      GridWeak (range J) (fun j => ‖fhat z 1 b (-(j : ℝ) / J)‖)
        (C * h * z ^ δ) (1 / 2 - 2 * δ) := by
  obtain ⟨D, hD, hkap⟩ := shift_kap_pow hδ
  obtain ⟨h0, hh0, hp⟩ := prime_initial_gridWeak_eventually δ hδ
  let a := 1 / 2 - 2 * δ
  let C0 := (primeInitialWeakConstant δ + Real.sqrt 32 * D) * (2 : ℝ) ^ a
  refine ⟨max 1 C0, h0, le_max_left _ _, hh0, ?_⟩
  intro h z b J hh hz hb hJb hJh
  have hh1 : 1 ≤ h := hh0.trans hh
  have hhp : 0 < h := zero_lt_one.trans_le hh1
  have hJ : 0 < J := (Nat.zero_le (Nat.floor h)).trans_lt hJb
  have hbJ : b < J := hb.trans_lt hJb
  have hbR : (b : ℝ) ≤ h := (Nat.cast_le.mpr hb).trans (Nat.floor_le hhp.le)
  have ha : 0 ≤ a := by unfold a; linarith
  have hprime := hp h b J hh hb hJ hJh
  have hmodel := weighted_model_gridWeak z h δ b J hJ hbJ hhp.le hbR hJh hδ
  have hsum := gridWeak_add_le (u := fun j : ℕ => ‖fhat z 1 b (-(j : ℝ) / J)‖)
    hprime hmodel (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_nonneg _) ha (fun j _ => by
      rw [fhat_prime_model_split]
      exact norm_sub_le _ _)
  have hz1 : 1 ≤ z ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hP : 0 ≤ primeInitialWeakConstant δ := by
    unfold primeInitialWeakConstant quadraticLogWeakConstant
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpc : primeInitialWeakConstant δ ≤ primeInitialWeakConstant δ * z ^ δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 hP
  have hkc := mul_le_mul_of_nonneg_left (hkap z hz) (Real.sqrt_nonneg 32)
  have hc : primeInitialWeakConstant δ + Real.sqrt 32 * kap z ≤
      (primeInitialWeakConstant δ + Real.sqrt 32 * D) * z ^ δ := by
    calc
      _ ≤ primeInitialWeakConstant δ * z ^ δ + Real.sqrt 32 * (D * z ^ δ) := add_le_add hpc hkc
      _ = _ := by ring
  have hamp : (primeInitialWeakConstant δ * h + Real.sqrt 32 * kap z * h) * (2 : ℝ) ^ a ≤
      max 1 C0 * h * z ^ δ := by
    calc
      _ = (primeInitialWeakConstant δ + Real.sqrt 32 * kap z) * (2 : ℝ) ^ a * h := by ring
      _ ≤ ((primeInitialWeakConstant δ + Real.sqrt 32 * D) * z ^ δ) * (2 : ℝ) ^ a * h := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity)) hhp.le
      _ = C0 * h * z ^ δ := by unfold C0; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 C0) hhp.le) (by positivity)
  intro E hES hE
  obtain ⟨i, hi, hi'⟩ := hsum E hES hE
  exact ⟨i, hi, hi'.trans hamp⟩

theorem fhat_gridWeak_on_mesh (δ : ℝ) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) :
    ∃ C h0 : ℝ, 1 ≤ C ∧ 1 ≤ h0 ∧ ∀ (h z : ℝ) (b : ℕ),
      h0 ≤ h → 2 ≤ z → b ≤ Nat.floor h →
      GridWeak (range (16 * (Nat.floor h + 1)))
        (fun j => ‖fhat z 1 b (-(j : ℝ) / (16 * (Nat.floor h + 1) : ℕ))‖)
        (C * h * z ^ δ) (1 / 2 - 2 * δ) := by
  obtain ⟨C, h0, hC, hh0, hf⟩ := fhat_gridWeak δ hδ hδsmall
  refine ⟨C, h0, hC, hh0, ?_⟩
  intro h z b hh hz hb
  have hh1 : 1 ≤ h := hh0.trans hh
  apply hf h z b (16 * (Nat.floor h + 1)) hh hz hb (by omega)
  have hfloor : (Nat.floor h : ℝ) ≤ h := Nat.floor_le (zero_le_one.trans hh1)
  push_cast
  linarith

end
end KcNpcShift
