import Mathlib

namespace Albert191

private theorem firstPart : (∀ μ : Quaternion ℝ, μ.re = 0 → μ ≠ 0 →
    ∃ x : Quaternion ℝ, x.re = 0 ∧ x ≠ 0 ∧ μ⁻¹ * star x * μ = x ∧ (x*x).re < 0) := by
  intro μ hm hn
  have e : ∃ x : Quaternion ℝ, x.re = 0 ∧ x ≠ 0 ∧ -x * μ = μ * x := by
    by_cases h : μ.imI = 0 ∧ μ.imJ = 0
    · refine ⟨⟨0,1,0,0⟩, rfl, ?_, ?_⟩
      · intro he
        simpa using congrArg (fun z : Quaternion ℝ => z.imI) he
      · ext <;> simp [hm, h.1, h.2]
    · refine ⟨⟨0, -μ.imJ, μ.imI, 0⟩, rfl, ?_, ?_⟩
      · intro he
        exact h ⟨by simpa using congrArg (fun z : Quaternion ℝ => z.imJ) he,
          by simpa using congrArg (fun z : Quaternion ℝ => z.imI) he⟩
      · ext <;> simp [hm] <;> ring
  obtain ⟨x,hx,hne,hc⟩ := e
  refine ⟨x,hx,hne,?_,?_⟩
  · rw [mul_assoc, Quaternion.star_eq_neg.mpr hx, hc, inv_mul_cancel_left₀ hn]
  · have hp : 0 < Quaternion.normSq x :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hne))
    rw [Quaternion.normSq_def, Quaternion.star_eq_neg.mpr hx, mul_neg, Quaternion.re_neg] at hp
    exact neg_pos.mp hp

private theorem traceFour (a v : Quaternion ℝ) (ha : a.re = 0) :
    let I : Quaternion ℝ := ⟨0,1,0,0⟩
    let J : Quaternion ℝ := ⟨0,0,1,0⟩
    let K : Quaternion ℝ := ⟨0,0,0,1⟩
    (a*v).re + (a*I*v*star I).re + (a*J*v*star J).re + (a*K*v*star K).re = 0 := by
  simp [ha]
  ring

private theorem secondPart : (∀ a u : Quaternion ℝ, a.re = 0 → u.re = 0 →
  let Q := fun x : Quaternion ℝ => (a*x*star (x*u)).re
  Q 1 + Q ⟨0,1,0,0⟩ + Q ⟨0,0,1,0⟩ + Q ⟨0,0,0,1⟩ = 0 ∧
  (¬ ∀ x, x ≠ 0 → 0 < Q x) ∧
  (a ≠ 0 → u ≠ 0 → (∃ x, Q x < 0) ∧ ∃ y, 0 < Q y)) := by
  intro a u ha hu Q
  let I : Quaternion ℝ := ⟨0,1,0,0⟩
  let J : Quaternion ℝ := ⟨0,0,1,0⟩
  let K : Quaternion ℝ := ⟨0,0,0,1⟩
  have ht (x : Quaternion ℝ) : Q x + Q (I*x) + Q (J*x) + Q (K*x) = 0 := by
    simpa only [Q, I, J, K, star_mul, mul_assoc] using traceFour a (x * star (x*u)) ha
  have hs : Q 1 + Q I + Q J + Q K = 0 := by simpa only [mul_one] using ht 1
  refine ⟨hs,?_,?_⟩
  · intro h
    have hi : I ≠ 0 := by
      intro he
      simpa [I] using congrArg (fun z : Quaternion ℝ => z.imI) he
    have hj : J ≠ 0 := by
      intro he
      simpa [J] using congrArg (fun z : Quaternion ℝ => z.imJ) he
    have hk : K ≠ 0 := by
      intro he
      simpa [K] using congrArg (fun z : Quaternion ℝ => z.imK) he
    linarith only [hs,h 1 one_ne_zero,h I hi,h J hj,h K hk]
  intro hna hnu
  have nz : ¬ ∀ x, Q x = 0 := by
    intro h
    let y := a * star u
    have hy : y ≠ 0 := mul_ne_zero hna (star_ne_zero.mpr hnu)
    have hcross : (a*y*star u).re = (a*star u*star y).re := by
      generalize y = z
      simp [ha, hu]
      ring
    have he : Q (1+y) = Q 1 + Q y + 2 * Quaternion.normSq y := by
      have hv : (a*y*star u).re = Quaternion.normSq y := hcross
      have hw : (a*star u*star y).re = Quaternion.normSq y := rfl
      simp only [Q, star_mul, star_add, star_one, mul_add, add_mul, mul_one, ← mul_assoc,
        Quaternion.re_add, hv, hw]
      ring
    apply (Quaternion.normSq_ne_zero.mpr hy)
    linarith only [he, h 1, h y, h (1+y)]
  constructor
  · by_contra! h
    apply nz
    intro x
    linarith only [ht x, h x, h (I*x), h (J*x), h (K*x)]
  · by_contra! h
    apply nz
    intro x
    linarith only [ht x, h x, h (I*x), h (J*x), h (K*x)]


private theorem thirdPart :
(∀ u j : Quaternion ℝ, u.re = 0 → u ≠ 0 → j*j = -1 → j.re = 0 →
  let E := fun x y : Quaternion ℝ => (x*u*star y).re
  let J := fun x => x*j
  let R := fun x => x*u
  (∀ x y, E (J x) (J y) = E x y) →
  j*u = u*j ∧ (∀ x, R (J x) = J (R x)) ∧
  (∀ d x, R (d*x) = d*R x) ∧ ¬ ∃ d, ∀ x, R x = d*x) := by
  intro u j hu hne hj hjr E J R h
  have he (y : Quaternion ℝ) : ((j*u*star j)*star y).re = (u*star y).re := by
    have ht := h 1 y
    dsimp only [E, J] at ht
    simpa only [one_mul, star_mul, mul_assoc] using ht
  have hd : j * u * star j = u := by
    apply sub_eq_zero.mp
    apply Quaternion.normSq_eq_zero.mp
    rw [Quaternion.normSq_def, sub_mul, Quaternion.re_sub, he, sub_self]
  have hc : j*u = u*j := by
    have hm : star j * j = 1 := by
      rw [Quaternion.star_eq_neg.mpr hjr, neg_mul, hj, neg_neg]
    calc
      j*u = j*u * (star j * j) := by rw [hm, mul_one]
      _ = u*j := by rw [← mul_assoc, hd]
  refine ⟨hc, ?_, fun d x => mul_assoc d x u, ?_⟩
  · intro x
    change x * j * u = x * u * j
    rw [mul_assoc, hc, mul_assoc]
  · rintro ⟨d, hd'⟩
    have hed : u = d := by simpa only [R, one_mul, mul_one] using hd' 1
    subst d
    have hi := hd' ⟨0,1,0,0⟩
    have hj' := hd' ⟨0,0,1,0⟩
    have h₁ := congrArg (fun x : Quaternion ℝ => x.imK) hj'
    have h₂ := congrArg (fun x : Quaternion ℝ => x.imK) hi
    have h₃ := congrArg (fun x : Quaternion ℝ => x.imJ) hi
    simp only [R, Quaternion.imK_mul, Quaternion.imJ_mul, zero_mul, one_mul, mul_zero,
      mul_one, add_zero, zero_add, sub_zero, zero_sub] at h₁ h₂ h₃
    apply hne
    apply Quaternion.ext u 0
    · exact hu
    · change u.imI = 0
      linarith only [h₁]
    · change u.imJ = 0
      linarith only [h₂]
    · change u.imK = 0
      linarith only [h₃]

private theorem fourthPart :
(∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
  let J := fun v : ℂ × ℂ => (Complex.I*v.1, -Complex.I*v.2)
  let T := fun v : ℂ × ℂ => (-(b : ℂ)*star v.2, (a : ℂ)*star v.1)
  Function.Bijective T ∧ (∀ x y, T (x+y) = T x + T y) ∧
  (∀ (r : ℝ) x, T (r • x) = r • T x) ∧ (∀ x, T (J x) = J (T x)) ∧
  (∀ (z : ℂ) x, T (z • x) = star z • T x) ∧ (¬ ∀ (z : ℂ) x, T (z • x) = z • T x)) := by
  intro a b ha hb J T
  have ha' := Complex.ofReal_ne_zero.mpr ha
  have hb' := Complex.ofReal_ne_zero.mpr hb
  let S := fun y : ℂ × ℂ => (star y.2 / (a : ℂ), -star y.1 / (b : ℂ))
  have hanti (z : ℂ) (x : ℂ × ℂ) : T (z • x) = star z • T x := by
    apply Prod.ext <;> simp [T] <;> ring
  refine ⟨?_, ?_, ?_, ?_, hanti, ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨S, ?_, ?_⟩
    · intro x
      apply Prod.ext <;> simp [T, S, ha', hb']
    · intro x
      apply Prod.ext <;> simp [T, S] <;> field_simp
  · intro x y
    apply Prod.ext <;> simp [T, mul_add]
  · intro r x
    apply Prod.ext <;> simp [T, Complex.real_smul] <;> ring
  · intro x
    apply Prod.ext <;> simp [T, J] <;> ring
  · intro hlin
    have ht := (hanti Complex.I (1, 0)).symm.trans (hlin Complex.I (1, 0))
    have hp := congrArg Prod.snd ht
    have hi : -Complex.I * (a : ℂ) = Complex.I * (a : ℂ) := by
      simpa [T, Complex.star_def] using hp
    have hn := mul_right_cancel₀ ha' hi
    have hf := congrArg Complex.im hn
    norm_num at hf

private theorem fifthPart : (∀ a : ℕ,
  let I := Ideal.span ({(⟨2,1⟩ : GaussianInt)^a} : Set GaussianInt)
  Nonempty ((GaussianInt ⧸ I) ≃+ ZMod (5^a)) ∧
  Nat.card (GaussianInt ⧸ I) = 5^a ∧ IsAddCyclic (GaussianInt ⧸ I)) := by
  intro a I
  let g : GaussianInt := ⟨2, 1⟩
  have hcop : IsCoprime g (star g) := by
    refine ⟨-1, ⟨1, 1⟩, ?_⟩
    unfold g
    decide
  have hc : IsCoprime (g ^ a) (star g ^ a) := hcop.pow
  have h5 : g * star g = ((5 : ℕ) : GaussianInt) := by unfold g; decide
  have hprod : g ^ a * star g ^ a = ((5^a : ℕ) : GaussianInt) := by
    rw [← mul_pow, h5, Nat.cast_pow]
  have hm (z : GaussianInt) : Ideal.Quotient.mk I z = 0 ↔ g ^ a ∣ z := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  let _ : CharP (GaussianInt ⧸ I) (5^a) := by
    constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk I), hm]
    constructor
    · intro hd
      have hd' : star g ^ a ∣ (n : GaussianInt) := by
        obtain ⟨b, hb⟩ := hd
        refine ⟨star b, ?_⟩
        have he := congrArg star hb
        rw [star_natCast, star_mul, star_pow, mul_comm] at he
        exact he
      obtain ⟨b,hb⟩ := hc.mul_dvd hd hd'
      rw [hprod] at hb
      have he := congrArg (fun z : GaussianInt => z.re) hb
      simp only [Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul, add_zero] at he
      exact_mod_cast (show ((5^a : ℕ) : ℤ) ∣ (n : ℤ) from ⟨b.re, he⟩)
    · rintro ⟨b, rfl⟩
      rw [Nat.cast_mul, ← hprod, mul_assoc]
      exact dvd_mul_right _ _
  let φ := ZMod.castHom (dvd_refl (5^a)) (GaussianInt ⧸ I)
  have hs : Function.Surjective φ := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,v,huv⟩ := hc
    have hg : Ideal.Quotient.mk I (g ^ a) = 0 := (hm _).mpr dvd_rfl
    have hv : Ideal.Quotient.mk I (v * star g ^ a) = 1 := by
      have he := congrArg (Ideal.Quotient.mk I) huv
      rw [map_add, map_mul _ u, hg, mul_zero, zero_add, map_one] at he
      exact he
    let y := z * (v * star g ^ a)
    have hy : Ideal.Quotient.mk I (star y) = 0 := by
      unfold y
      rw [star_mul, star_mul, star_pow, star_star, map_mul, map_mul, hg, zero_mul, zero_mul]
    have ht : ((y.re + y.re : ℤ) : GaussianInt) = y + star y := by
      apply Zsqrtd.ext <;> simp
    refine ⟨((y.re + y.re : ℤ) : ZMod (5^a)), ?_⟩
    rw [map_intCast, ← map_intCast (Ideal.Quotient.mk I), ht, map_add, hy, add_zero]
    unfold y
    rw [map_mul, hv, mul_one]
  let e := RingEquiv.ofBijective φ ⟨ZMod.castHom_injective _, hs⟩
  refine ⟨⟨e.symm.toAddEquiv⟩, ?_, isAddCyclic_of_surjective φ.toAddMonoidHom hs⟩
  rw [Nat.card_congr e.symm.toEquiv, Nat.card_zmod]


end Albert191

open Albert191 in
theorem Conjectures.Erdos.Merel2dAlbertType3Type4Exclusion : (
(∀ μ : Quaternion ℝ, μ.re = 0 → μ ≠ 0 →
  ∃ x : Quaternion ℝ, x.re = 0 ∧ x ≠ 0 ∧ μ⁻¹ * star x * μ = x ∧ (x*x).re < 0) ∧
(∀ a u : Quaternion ℝ, a.re = 0 → u.re = 0 →
  let Q := fun x : Quaternion ℝ => (a*x*star (x*u)).re
  Q 1 + Q ⟨0,1,0,0⟩ + Q ⟨0,0,1,0⟩ + Q ⟨0,0,0,1⟩ = 0 ∧
  (¬ ∀ x, x ≠ 0 → 0 < Q x) ∧
  (a ≠ 0 → u ≠ 0 → (∃ x, Q x < 0) ∧ ∃ y, 0 < Q y)) ∧
(∀ u j : Quaternion ℝ, u.re = 0 → u ≠ 0 → j*j = -1 → j.re = 0 →
  let E := fun x y : Quaternion ℝ => (x*u*star y).re
  let J := fun x => x*j
  let R := fun x => x*u
  (∀ x y, E (J x) (J y) = E x y) →
  j*u = u*j ∧ (∀ x, R (J x) = J (R x)) ∧
  (∀ d x, R (d*x) = d*R x) ∧ ¬ ∃ d, ∀ x, R x = d*x) ∧
(∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
  let J := fun v : ℂ × ℂ => (Complex.I*v.1, -Complex.I*v.2)
  let T := fun v : ℂ × ℂ => (-(b : ℂ)*star v.2, (a : ℂ)*star v.1)
  Function.Bijective T ∧ (∀ x y, T (x+y) = T x + T y) ∧
  (∀ (r : ℝ) x, T (r • x) = r • T x) ∧ (∀ x, T (J x) = J (T x)) ∧
  (∀ (z : ℂ) x, T (z • x) = star z • T x) ∧ (¬ ∀ (z : ℂ) x, T (z • x) = z • T x)) ∧
(∀ a : ℕ,
  let I := Ideal.span ({(⟨2,1⟩ : GaussianInt)^a} : Set GaussianInt)
  Nonempty ((GaussianInt ⧸ I) ≃+ ZMod (5^a)) ∧
  Nat.card (GaussianInt ⧸ I) = 5^a ∧ IsAddCyclic (GaussianInt ⧸ I))) := by
  exact ⟨firstPart, secondPart, thirdPart, fourthPart, fifthPart⟩
