import Mathlib
open Finset Filter
namespace SesameLinnik
private def rad (m : ℕ) := m.primeFactors.prod id

private theorem radle {m : ℕ} (hm : 0 < m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd _)

private theorem radmul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : rad (m*n) ≤ rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hm.ne' hn.ne',← prod_union_inter]
  apply Nat.le_mul_of_pos_right
  apply prod_pos
  intro p hp
  exact (Nat.mem_primeFactors.mp (mem_inter.mp hp).1).1.pos

private theorem rad2 {u J k : ℕ} (hu : 2^J < u) (hk : k ≤ J) :
    let m := u-2^k
    let P := m.primeFactors.filter fun p =>
      Odd (m.factorization p) ∧ ∀ i ∈ Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)
    rad m ^ 2 ≤ m * P.prod id * (Icc 1 (2^J)).prod id := by
  intro m P
  have hki (i : ℕ) (h : i ≤ J) : 2^i ≤ 2^J := Nat.pow_le_pow_right (by decide) h
  have hm : 0 < m := Nat.sub_pos_of_lt ((hki k hk).trans_lt hu)
  let A := m.primeFactors.filter fun p => p ≤ 2^J
  have ha : A.prod id ≤ (Icc 1 (2^J)).prod id := by
    apply prod_le_prod_of_subset_of_one_le' _ (fun i hi _ => (mem_Icc.mp hi).1)
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.one_le,(mem_filter.mp hp).2⟩
  apply le_trans _ (Nat.mul_le_mul_left (m*P.prod id) ha)
  have hd (p : ℕ) (hp : p ∈ m.primeFactors) (hbig : 2^J < p) :
      ∀ i ∈ Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i) := by
    intro i hi ne hi'
    have ik := hki i (mem_Icc.mp hi).2
    have kk := hki k hk
    have h₁ := (Nat.modEq_iff_dvd' (show 2^i ≤ u by omega)).mpr hi'
    have h₂ := (Nat.modEq_iff_dvd' (show 2^k ≤ u by omega)).mpr (Nat.mem_primeFactors.mp hp).2.1
    have h : 2^i % p = 2^k % p := h₁.trans h₂.symm
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    exact ne (Nat.pow_right_injective (by decide : 2 ≤ 2) h)
  unfold rad P A
  rw [prod_filter, prod_filter, ← prod_pow]
  conv => rhs; lhs; lhs; rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have h1 := hpr.one_le
  have hi : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  change p^2 ≤ p^m.factorization p * (if _ then p else 1) * (if _ then p else 1)
  by_cases he : m.factorization p = 1
  · by_cases hl : p ≤ 2^J
    · rw [he, pow_one, ite_eq_left hl]
      split <;> nlinarith [Nat.mul_le_mul_right p (show p ≤ p*p by nlinarith)]
    · rw [ite_eq_left (And.intro (show Odd (m.factorization p) by rw [he]; decide) (hd p hp (by omega))),
        he,pow_one,ite_eq_right hl,mul_one,pow_two]
  · have hl := Nat.pow_le_pow_right h1 (show 2 ≤ m.factorization p by omega)
    exact (hl.trans (Nat.le_mul_of_pos_right _ (by split <;> omega))).trans
      (Nat.le_mul_of_pos_right _ (by split <;> omega))

private theorem calcOdd (u δ R P C D F : ℝ) (hu : 0 < u) (hd : 0 < δ) (hr : 0 ≤ R)
    (hp : 0 ≤ P) (hc : 0 < C) (hd' : 0 < D) (hf : 0 ≤ F)
    (h1 : u ≤ C*(D*R)^(1+δ/4)) (h2 : R ≤ u)
    (h3 : R^2 ≤ u*P*F) (h4 : (C*D^(1+δ/4))^2 * F ≤ u^(δ/2)) :
    u^(1-δ) ≤ P := by
  let K := C*D^(1+δ/4)
  have ha : u ≤ K*(R*u^(δ/4)) := by
    rw [Real.mul_rpow hd'.le hr, ← mul_assoc,Real.rpow_add' hr (by linarith : 1+δ/4 ≠ 0),
        Real.rpow_one] at h1
    apply h1.trans
    unfold K; gcongr
  have he : (u^(δ/4))^2 = u^(δ/2) := by
    rw [← Real.rpow_mul_natCast hu.le]; norm_num; ring_nf
  have h : u^2 ≤ (u*P)*u^δ := by
    calc
      _ ≤ (K*(R*u^(δ/4)))^2 := pow_le_pow_left₀ hu.le ha _
      _ = K^2*R^2*u^(δ/2) := by rw [mul_pow,mul_pow R,he]; ring
      _ ≤ K^2*(u*P*F)*u^(δ/2) := by gcongr
      _ = u*P*(K^2*F)*u^(δ/2) := by ring
      _ ≤ u*P*u^(δ/2)*u^(δ/2) := by gcongr
      _ = _ := by rw [mul_assoc (u*P), ← Real.rpow_add hu]; ring_nf
  apply le_of_mul_le_mul_right _ (show 0 < u^δ by positivity)
  rw [← Real.rpow_add hu,sub_add_cancel,Real.rpow_one]
  apply le_of_mul_le_mul_left _ hu
  linarith
end SesameLinnik
open SesameLinnik

theorem Conjectures.Goldbach.LinnikPrivateOddPrimeSupport : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ (J : ℕ) (δ : ℝ), 1 ≤ J → 0 < δ → ∃ j₀ : ℕ, ∀ j ≥ j₀,
      let u : ℕ := (2^(Nat.factorial J)-1)*3^j
      2^J < u ∧ ∀ k ∈ Finset.Icc 1 J,
        let m : ℕ := u-2^k
        let P := m.primeFactors.filter fun (p : ℕ) =>
          Odd (m.factorization p) ∧ ∀ i ∈ Finset.Icc 1 J, i ≠ k → ¬ p ∣ (u-2^i)
        (u : ℝ)^(1-δ) ≤ ((P.prod id : ℕ) : ℝ)) := by
  intro rad₀ abc J δ hJ hδ
  let a : ℕ := 2^(Nat.factorial J)-1
  have he : Even (2^(Nat.factorial J)) := even_two.pow_of_ne_zero (Nat.factorial_pos J).ne'
  have ho : Odd a := by
    have h : 1 ≤ 2^(Nat.factorial J) := by exact Nat.succ_le_of_lt (by positivity)
    exact Nat.odd_iff.mpr (by unfold a; rw [Nat.even_iff] at he; omega)
  have ha := ho.pos
  obtain ⟨C,hC,habc⟩ := abc (δ/4) (by positivity)
  let D := 2*(a*3)
  let F := (Icc 1 (2^J)).prod id
  have hd : 0 < D := by unfold D; positivity
  have ti : Tendsto (fun j : ℕ => (3:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have tj : Tendsto (fun j : ℕ => ((3^j:ℕ):ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp (tendsto_natCast_atTop_atTop.comp ti)
  apply eventually_atTop.1
  filter_upwards [ti.eventually (eventually_gt_atTop (2^J)),
    tj.eventually (eventually_ge_atTop ((C*(D:ℝ)^(1+δ/4))^2 * (F:ℝ))),eventually_gt_atTop 0]
    with j h₁ h₂ hj
  let u := a*3^j
  have low : (3:ℕ)^j ≤ u := Nat.le_mul_of_pos_left _ ha
  have hu : 2^J < u := h₁.trans_le low
  have hu' : 0 < u := by unfold u; positivity
  refine ⟨hu,?_⟩
  intro k hk m P
  have hkk := mem_Icc.mp hk
  have hku : 2^k < u := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hkk.2) hu
  have hm : 0 < m := Nat.sub_pos_of_lt hku
  have hsum : 2^k + m = u := Nat.add_sub_of_le hku.le
  have hc : Nat.Coprime (2^k) m :=
    (Nat.coprime_sub_self_right hku.le).mpr
      ((Nat.coprime_two_left.mpr (ho.mul ((show Odd (3:ℕ) by decide).pow))).pow_left k)
  have H := habc _ _ (by positivity : 0 < (2:ℕ)^k) hm hc
  rw [hsum] at H
  have Hrad : rad (2^k*m*u) ≤ D * rad m := by
    have hr := radmul (by positivity : 0 < (2:ℕ)^k) hm
    have ht : rad (2^k) = 2 := by
      simp [rad,Nat.primeFactors_pow _ (by omega : k ≠ 0), Nat.prime_two.primeFactors]
    have h3 : rad (3^j) = 3 := by
      simp [rad,Nat.primeFactors_pow _ hj.ne', Nat.prime_three.primeFactors]
    have hr' : rad u ≤ a*3 := by
      apply (radmul ha (by positivity : 0 < (3:ℕ)^j)).trans
      rw [h3]; exact Nat.mul_le_mul_right _ (radle ha)
    rw [ht] at hr
    apply (radmul (by positivity : 0 < 2^k*m) hu').trans
    exact (Nat.mul_le_mul hr hr').trans (by unfold D; apply le_of_eq; ring)
  apply calcOdd (u:ℝ) δ (rad m) ((P.prod id : ℕ) : ℝ) C D F (by positivity) hδ
    (by positivity) (by positivity) hC (by positivity) (by positivity)
  · apply H.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    change ((rad (2^k*m*u):ℕ):ℝ) ≤ _
    exact_mod_cast Hrad
  · exact_mod_cast ((radle hm).trans (show m ≤ u from Nat.sub_le u _))
  · have h : rad m ^ 2 ≤ u * P.prod id * F :=
      (rad2 hu hkk.2).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show m ≤ u from Nat.sub_le u _)))
    exact_mod_cast h
  · exact h₂.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) (by positivity))
