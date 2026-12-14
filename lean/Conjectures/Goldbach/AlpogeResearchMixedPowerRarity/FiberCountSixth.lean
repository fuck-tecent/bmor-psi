import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- FiberCountCast -/
section

/-! Passing from the rational chart to the complex chart commutes with
differentiation and evaluation, and preserves its normal directions. -/

namespace MixPow.FiberCount
open MvPolynomial
noncomputable section

variable {ι : Type}

def extend (f : Eqns ι ℚ) : Eqns ι ℂ := fun j => MvPolynomial.map (Rat.castHom ℂ) (f j)

theorem extend_support {f : Eqns ι ℚ} {U : Finset (Option ι →₀ ℕ)}
    (hf : ∀ j, (f j).support ⊆ U) (j : Col) : (extend f j).support ⊆ U :=
  (support_map_subset _ _).trans (hf j)

private theorem eval_cast (t : ι → ℚ) (z : ℚ) (p : MvPolynomial (Option ι) ℚ) :
    eval (ins (z:ℂ) (fun k => (t k:ℂ))) (MvPolynomial.map (Rat.castHom ℂ) p) =
      (eval (ins z t) p : ℂ) := by
  have h := MvPolynomial.map_eval (Rat.castHom ℂ) (ins z t) p
  have he : Rat.castHom ℂ ∘ ins z t = ins (z:ℂ) (fun k => (t k:ℂ)) := by
    funext k
    cases k <;> rfl
  rw [he] at h
  exact h.symm

theorem regular_cast {f : Eqns ι ℚ} {t : ι → ℚ} {z : Col → ℚ} (hr : Regular f t z) :
    Regular (extend f) (fun k => (t k : ℂ)) (fun j => (z j : ℂ)) := by
  constructor
  · intro j
    rw [extend, eval_cast, hr.zero, Rat.cast_zero]
  · intro j
    rw [extend, pderiv_map, eval_cast]
    exact_mod_cast hr.nz j

theorem tangent_cast (f : Eqns ι ℚ) (t : ι → ℚ) (z : Col → ℚ) (k : ι) (j : Col) :
    tangent (extend f) (fun i => (t i : ℂ)) (fun l => (z l : ℂ)) k j =
      ((tangent f t z k j : ℚ) : ℂ) := by
  simp only [tangent, Matrix.of_apply, extend, pderiv_map, eval_cast,
    Rat.cast_div, Rat.cast_neg]

theorem normal_cast {f : Eqns ι ℚ} {t : ι → ℚ} {z : Col → ℚ} {a b u : Slot → ℚ}
    (hn : Normal a b u (tangent f t z)) :
    Normal (fun i => (a i:ℂ)) (fun i => (b i:ℂ)) (fun i => (u i:ℂ))
      (tangent (extend f) (fun k => (t k:ℂ)) (fun j => (z j:ℂ))) := by
  intro k
  simp only [tangent_cast]
  exact_mod_cast hn k

theorem pack_cast {n : ℕ} {a b : Slot → ℕ} {u : Slot → ℤ} {s : Finset Index} {f : Eqns ↥s ℚ}
    (hr : Regular f (proj s (pack n a b)) (cols (pack n a b)))
    (hn : Normal (fun i => pack n a b (some (.inl i))) (fun i => pack n a b (some (.inr i)))
      (fun i => (u i:ℚ)) (chart s f (pack n a b))) :
    let r := fun k : ↥s => ((proj s (pack n a b) k : ℚ) : ℂ)
    let z := Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ))
    Regular (extend f) r z ∧ Normal (fun i => (a i:ℂ)) (fun i => (b i:ℂ))
      (fun i => (u i:ℂ)) (tangent (extend f) r z) := by
  have hz : (fun j => ((cols (pack n a b) j : ℚ) : ℂ)) =
      Sum.elim (fun i => (a i:ℂ)) (fun i => (b i:ℂ)) := by
    funext j
    cases j <;> exact Rat.cast_natCast _
  have ha (i : Slot) : (pack n a b (some (.inl i)):ℂ) = (a i:ℂ) := Rat.cast_natCast _
  have hb (i : Slot) : (pack n a b (some (.inr i)):ℂ) = (b i:ℂ) := Rat.cast_natCast _
  constructor
  · simpa only [hz] using regular_cast hr
  · simpa only [hz, ha, hb, Rat.cast_intCast] using normal_cast hn

end
end MixPow.FiberCount

end

/- FiberCountSixth -/
section

/-! A rational sixth-power class has a least positive integer. Every other
positive integer in it is this least representative times an integral sixth power. -/

namespace MixPow.FiberCount
open Finset
noncomputable section

private theorem den_dvd {m n : ℕ} (hm : 0 < m) {q : ℚ} (hq : q^6*m = n) :
    q.den^6 ∣ m := by
  have he : q^6 = (n:ℚ)/m := (eq_div_iff (by positivity : (m:ℚ) ≠ 0)).mpr hq
  rw [← Rat.den_pow, he]
  have hd := Rat.den_dvd n m
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at hd
  exact hd

private theorem minimal_den {m n₀ n : ℕ} (hm : 0 < m) {r : ℚ} (hr : r^6*m = n₀)
    (hmin : ∀ d : ℕ, 0 < d → (∃ z : ℚ, z^6*d = n₀) → m ≤ d)
    {q : ℚ} (hq : q^6*m = n) : q.den = 1 := by
  have hden := den_dvd hm hq
  have hp := q.den_pos
  by_contra hn
  have hd := Nat.one_lt_pow (by decide : 6 ≠ 0) (show 1 < q.den by omega)
  have hl := Nat.div_lt_self hm hd
  apply (not_le.mpr hl)
  refine hmin _ (Nat.div_pos (Nat.le_of_dvd hm hden) (by positivity)) ⟨r*q.den,?_⟩
  have he : (q.den:ℚ)^6 * ((m / q.den^6 : ℕ):ℚ) = m := by
    exact_mod_cast Nat.mul_div_cancel' hden
  rw [mul_pow, mul_assoc, he, hr]

theorem sixth_base (n₀ : ℕ) (hn₀ : 0 < n₀) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (∃ q : ℚ, q^6*n₀ = n) → ∃ d : ℕ, m*d^6 = n := by
  classical
  have hs : ∃ m : ℕ, 0 < m ∧ ∃ r : ℚ, r^6*m = n₀ := ⟨n₀,hn₀,1,by simp⟩
  let m := Nat.find hs
  obtain ⟨hm,r,hr⟩ := Nat.find_spec hs
  refine ⟨m,hm,?_⟩
  rintro n ⟨s,hsn⟩
  have hq : (s*r)^6*(m:ℚ) = n := by rw [mul_pow, mul_assoc, hr, hsn]
  have hd := minimal_den hm hr (fun _ h₁ h₂ => Nat.find_min' hs ⟨h₁,h₂⟩) hq
  have hi : (m:ℤ)*(s*r).num^6 = n := by
    rw [mul_comm]
    rw [← Rat.intCast_num_of_den_eq_one hd] at hq
    exact_mod_cast hq
  refine ⟨(s*r).num.natAbs,?_⟩
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hi

theorem sixth_le {d X : ℕ} (h : d^6 ≤ X) : d ≤ ⌊(X:ℝ)^(1/6:ℝ)⌋₊ := by
  have ha : (d:ℝ)^6 ≤ X := by exact_mod_cast h
  have hh := Real.rpow_le_rpow (by positivity) ha (by norm_num : (0:ℝ) ≤ 1/6)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg d), Nat.cast_ofNat,
    show (6:ℝ)*(1/6) = 1 by norm_num, Real.rpow_one] at hh
  exact Nat.le_floor hh

theorem floor_le_rad (X : ℕ) : ⌊(X:ℝ)^(1/6:ℝ)⌋₊ ≤ rad X := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^(1/6:ℝ))).trans ?_
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans (Nat.le_ceil _)

theorem sixth_cover (X n₀ : ℕ) (hn₀ : 0 < n₀) :
    ∃ S : Finset ℕ, S.card ≤ ⌊(X:ℝ)^(1/6:ℝ)⌋₊ ∧
      ∀ n : ℕ, 0 < n → n ≤ X → (∃ q : ℚ, q^6*n₀ = n) → n ∈ S := by
  obtain ⟨m,hm,hbase⟩ := sixth_base n₀ hn₀
  refine ⟨(Icc 1 ⌊(X:ℝ)^(1/6:ℝ)⌋₊).image (fun d => m*d^6),?_,?_⟩
  · exact card_image_le.trans_eq (by rw [Nat.card_Icc]; omega)
  · intro n hn hX hq
    obtain ⟨d,hd⟩ := hbase n hq
    apply mem_image.mpr
    have hpos : 0 < d := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hd; omega)
    have hpow : d^6 ≤ n := hd ▸ le_mul_of_one_le_left (Nat.zero_le _) hm
    exact ⟨d,mem_Icc.mpr ⟨hpos, sixth_le (hpow.trans hX)⟩,hd⟩

end
end MixPow.FiberCount

end
