import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part010

section
open Finset
open scoped Classical

variable {I : Type*} [Fintype I] {P : ℕ}

noncomputable def SqTrIntSq (n : I → ℤ) : ℝ := ∑ i, (n i : ℝ)^2
noncomputable def SqTrLen (n : I → ℕ) : ℝ := ∑ i, (n i : ℝ)^2
noncomputable def SqTrPay (a : I → ℝ) (n : I → ℕ) : ℝ := ∑ i, (n i:ℝ) * |a i|

lemma SqTrIntSq_unit (i : I) : SqTrIntSq (SqTrUnit i) = 1 := by
  simp [SqTrIntSq, SqTrUnit, Pi.single_apply]

lemma SqTrIntSq_coord {n : I → ℤ} (h : SqTrIntSq n ≤ (P:ℝ)^2) (i : I) :
    |n i| ≤ (P:ℤ) := by
  have he := (single_le_sum (s := univ) (f := fun j => (n j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  have hl := sq_le_sq.mp he
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) P)] at hl
  exact_mod_cast hl

lemma SqTrLen_coord {n : I → ℕ} (h : SqTrLen n ≤ (P:ℝ)^2) (i : I) :
    n i ≤ P := by
  have he := (single_le_sum (s := univ) (f := fun j => (n j:ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  exact_mod_cast le_of_sq_le_sq he (Nat.cast_nonneg _)

lemma SqTrLen_succ (n : I → ℕ) (i : I) :
    SqTrLen (n + Pi.single i 1) = SqTrLen n + (2*(n i:ℝ)+1) := by
  have he (j : I) :
      ((↑((n + Pi.single i 1 : I → ℕ) j):ℝ))^2 = (n j:ℝ)^2 + if j = i then 2*(n i:ℝ)+1 else 0 := by
    by_cases h : j = i
    · simp [h]; ring
    · simp [h]
  simp only [SqTrLen, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

lemma SqTrPay_succ (a : I → ℝ) (n : I → ℕ) (i : I) :
    SqTrPay a (n + Pi.single i 1) = SqTrPay a n + |a i| := by
  have he (j : I) :
      (↑((n + Pi.single i 1 : I → ℕ) j):ℝ) * |a j| =
        (n j:ℝ) * |a j| + if j = i then |a i| else 0 := by
    by_cases h : j = i
    · simp [h, add_mul]
    · simp [h]
  simp only [SqTrPay, he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]


lemma SqTrPay_test {a : I → ℝ} {χ : I → UnitAddCircle}
    (he : ∀ i, (a i : UnitAddCircle) = χ i)
    (ht : ∀ z : I → ℤ, SqTrIntSq z ≤ (P:ℝ)^2 → ‖∑ i, z i • χ i‖ ≤ 1 / 50)
    (n : I → ℕ) (hn : SqTrLen n ≤ (P:ℝ)^2) : ‖(SqTrPay a n : UnitAddCircle)‖ ≤ 1 / 50 := by
  let z (i : I) : ℤ := if 0 ≤ a i then (n i:ℤ) else -(n i:ℤ)
  have hz : SqTrIntSq z = SqTrLen n := by
    refine sum_congr rfl fun i _ => ?_
    dsimp [z]
    split <;> simp
  have hx : (SqTrPay a n : UnitAddCircle) = ∑ i, z i • χ i := by
    rw [SqTrPay, SqTr_mod_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← he, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    unfold z
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  rw [hx]
  exact ht z (hz.le.trans hn)

lemma SqTrLen_step_bound (hP : 2 ≤ P) {n : I → ℕ} (h : SqTrLen n ≤ (P:ℝ)^2 / 4) (i : I) :
    SqTrLen (n + Pi.single i 1) ≤ (P:ℝ)^2 := by
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  have h1 : (n i:ℝ)^2 ≤ ((P:ℝ)/2)^2 :=
    (single_le_sum (s := univ) (f := fun j => (n j:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.trans_eq (by ring))
  have h2 := le_of_sq_le_sq h1 (by positivity)
  rw [SqTrLen_succ]
  nlinarith only [h, h2, hp]



lemma SqTrPay_step_bound (a : I → ℝ) {n : I → ℕ} {i : I}
    (h : SqTrPay a n ≤ 1/50) (hi : |a i| ≤ 1/50)
    (he : ‖(SqTrPay a (n + Pi.single i 1) : UnitAddCircle)‖ ≤ 1/50) :
    SqTrPay a (n + Pi.single i 1) ≤ 1/50 := by
  have hh : |SqTrPay a (n + Pi.single i 1)| ≤ 1/2 := by
    rw [abs_of_nonneg (by unfold SqTrPay; positivity), SqTrPay_succ]
    linarith only [h,hi]
  rw [SqTr_mod_eq hh] at he
  exact (le_abs_self _).trans he

lemma SqTr_maximal_defect (hP : 2 ≤ P) (a : I → ℝ)
    (ha : ∀ i, |a i| ≤ 1 / 50)
    (ht : ∀ n : I → ℕ, SqTrLen n ≤ (P:ℝ)^2 → ‖(SqTrPay a n : UnitAddCircle)‖ ≤ 1 / 50) :
    ∃ n : I → ℕ, SqTrLen n ≤ (P:ℝ)^2 / 4 ∧
      ∀ i, (P:ℝ)^2 * |a i| ≤ 2*(n i:ℝ)+1 := by
  let S := (Fintype.piFinset fun _ : I => range (P+1)).filter fun n =>
    SqTrPay a n ≤ 1/50 ∧ SqTrLen n ≤ (P:ℝ)^2 * SqTrPay a n
  have hz : (0 : I → ℕ) ∈ S := by
    simp [S, Fintype.mem_piFinset, SqTrPay, SqTrLen]
  obtain ⟨n, hn, hmax⟩ := exists_max_image S SqTrLen ⟨0,hz⟩
  obtain ⟨hpay, hcost⟩ := (mem_filter.mp hn).2
  have hlen : SqTrLen n ≤ (P:ℝ)^2 / 4 :=
    hcost.trans ((mul_le_mul_of_nonneg_left hpay (sq_nonneg _)).trans
      (by linarith [sq_nonneg (P:ℝ)]))
  refine ⟨n, hlen, fun i => ?_⟩
  by_contra! hh
  have hstep := SqTrLen_step_bound hP hlen i
  have ht' := SqTrPay_step_bound a hpay (ha i) (ht _ hstep)
  have hs : n + Pi.single i 1 ∈ S := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
      mem_range.mpr (Nat.lt_succ_of_le (SqTrLen_coord hstep j)), ht', ?_⟩
    rw [SqTrPay_succ, SqTrLen_succ, mul_add]
    exact add_le_add hcost hh.le
  have hbad := hmax _ hs
  rw [SqTrLen_succ] at hbad
  linarith [Nat.cast_nonneg (α:=ℝ) (n i)]


theorem SqTr_defect (hP : 2 ≤ P) (χ : I → UnitAddCircle)
    (ht : ∀ z : I → ℤ, SqTrIntSq z ≤ (P:ℝ)^2 → ‖∑ i, z i • χ i‖ ≤ 1 / 50) :
    ∃ a : I → ℝ, (∀ i, (a i : UnitAddCircle) = χ i) ∧
      (P:ℝ)^4 * (∑ i, (a i)^2) ≤ 2*(P:ℝ)^2 + 2*Fintype.card I := by
  choose a he ha using fun i => SqTr_center (χ i)
  have ht' := SqTrPay_test he ht
  have ha' (i : I) : |a i| ≤ 1/50 := by
    rw [ha]
    have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
    have hh := ht (SqTrUnit i) (by rw [SqTrIntSq_unit]; nlinarith)
    simpa [SqTrUnit, Pi.single_apply, ite_smul] using hh
  obtain ⟨n, hn, hmax⟩ := SqTr_maximal_defect hP a ha' ht'
  refine ⟨a, he, ?_⟩
  have hh (i : I) : (P:ℝ)^4 * (a i)^2 ≤ 8*(n i:ℝ)^2 + 2 := by
    have hu := pow_le_pow_left₀ (by positivity) (hmax i) 2
    rw [mul_pow, sq_abs] at hu
    linarith only [hu, sq_nonneg (2*(n i:ℝ)-1)]
  have he' := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at he'
  unfold SqTrLen at hn
  linarith only [hn,he']

end



section
open Finset
variable {Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ}

def SqTgUnit (Γ : Type*) [AddCommGroup Γ] (j : Fin r) : SqTgGroup Γ r :=
  (0, Pi.single j 1)

lemma SqTgUnit_sum (a : Fin r → ℤ) :
    (∑ j, a j • SqTgUnit Γ j) = (0, a) := by
  ext i
  · simp [SqTgUnit, Prod.fst_sum]
  · simp [SqTgUnit, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

noncomputable def SqTgCoord (χ : SqTgGroup Γ r →+ UnitAddCircle) (j : Fin r) : ℝ :=
  (AddCircle.equivIco (1:ℝ) 0 (χ (SqTgUnit Γ j))).val

lemma SqTgCoord_spec (χ : SqTgGroup Γ r →+ UnitAddCircle) (j : Fin r) :
    0 ≤ SqTgCoord χ j ∧ SqTgCoord χ j < 1 ∧
      (SqTgCoord χ j : UnitAddCircle) = χ (SqTgUnit Γ j) := by
  have hh := (AddCircle.equivIco (1:ℝ) 0 (χ (SqTgUnit Γ j))).property
  exact ⟨hh.1, by simpa [SqTgCoord] using hh.2, AddCircle.coe_equivIco⟩

noncomputable def SqTgCorrection (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (z : Fin r → ℝ) :
    SqTgGroup Γ r →+ ℝ := SqTgAdj A v (SqTgPair 0 z)

lemma SqTgCorrection_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (z : Fin r → ℝ)
    (g : SqTgGroup Γ r) :
    SqTgCorrection A v z g = ∑ j, z j * ((g.2 j:ℝ) - A (v j) g.1) := by
  rw [SqTgCorrection, SqTgAdj_apply]
  simp [SqTgPair]

lemma SqTgCorrection_unit (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (z : Fin r → ℝ)
    (j : Fin r) : SqTgCorrection A v z (SqTgUnit Γ j) = z j := by
  rw [SqTgCorrection_apply]
  simp [SqTgUnit, Pi.single_apply]

noncomputable def SqTgBaseChar (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (χ : SqTgGroup Γ r →+ UnitAddCircle) : Γ →+ UnitAddCircle :=
  (χ - SqTgMod (SqTgCorrection A v (SqTgCoord χ))).comp
    (AddMonoidHom.inl Γ (Fin r → ℤ))

theorem SqTgChar_decomp (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (χ : SqTgGroup Γ r →+ UnitAddCircle) (g : SqTgGroup Γ r) :
    χ g = SqTgBaseChar A v χ g.1 + (SqTgCorrection A v (SqTgCoord χ) g : UnitAddCircle) := by
  let ψ := χ - SqTgMod (SqTgCorrection A v (SqTgCoord χ))
  have hunit (j : Fin r) : ψ (SqTgUnit Γ j) = 0 := by
    change χ _ - (SqTgCorrection A v (SqTgCoord χ) (SqTgUnit Γ j) : UnitAddCircle) = 0
    rw [SqTgCorrection_unit, (SqTgCoord_spec χ j).2.2, sub_self]
  have hzero : ψ (0, g.2) = 0 := by
    rw [← SqTgUnit_sum, map_sum]
    simp [map_zsmul, hunit]
  apply sub_eq_iff_eq_add.mp
  change ψ g = ψ (g.1, 0)
  calc
    _ = ψ ((g.1, 0) + (0, g.2)) := by simp
    _ = _ := by rw [map_add, hzero, add_zero]

lemma SqTgChar_diff (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (χ ψ : SqTgGroup Γ r →+ UnitAddCircle) (g : SqTgGroup Γ r) :
    χ g - ψ g = (SqTgBaseChar A v χ g.1 - SqTgBaseChar A v ψ g.1) +
      (SqTgCorrection A v (SqTgCoord χ - SqTgCoord ψ) g : UnitAddCircle) := by
  rw [SqTgChar_decomp A v χ, SqTgChar_decomp A v ψ, add_sub_add_comm,
    ← AddCircle.coe_sub]
  simp [SqTgCorrection_apply, sub_mul, sum_sub_distrib]

lemma SqTgChar_lift (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (χ ψ : SqTgGroup Γ r →+ UnitAddCircle) (x : E)
    (hx : ∀ g, SqTgBaseChar A v χ g - SqTgBaseChar A v ψ g = (A x g : UnitAddCircle))
    (g : SqTgGroup Γ r) :
    χ g - ψ g = (SqTgAdj A v (SqTgPair x (SqTgCoord χ - SqTgCoord ψ)) g : UnitAddCircle) := by
  rw [SqTgChar_diff A v, hx, ← AddCircle.coe_add, SqTgAdj_apply, SqTgCorrection_apply]
  rfl

end



section
open Finset Module
open scoped RealInnerProductSpace

noncomputable def SqTgPenalty (c τ x : ℝ) : ℝ :=
  Real.log (c + τ) - Real.log (min c x + τ)

noncomputable def SqTgSlope (c τ x : ℝ) : ℝ :=
  if x < c then 1/(x+τ) else 0

variable {c τ x y : ℝ}

lemma SqTgSlope_nonneg (c : ℝ) (ht : 0 < τ) (hx : 0 ≤ x) : 0 ≤ SqTgSlope c τ x := by
  unfold SqTgSlope
  split <;> positivity

lemma SqTgPenalty_nonneg (hc : 0 ≤ c) (ht : 0 < τ) (hx : 0 ≤ x) :
    0 ≤ SqTgPenalty c τ x :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (add_le_add_left (min_le_left _ _) _))

lemma SqTgPenalty_le (hc : 0 ≤ c) (ht : 0 < τ) (hx : 0 ≤ x) :
    SqTgPenalty c τ x ≤ SqTgPenalty c τ 0 := by
  unfold SqTgPenalty
  rw [min_eq_right hc, zero_add]
  exact sub_le_sub_left (Real.log_le_log ht (le_add_of_nonneg_left (le_min hc hx))) _

lemma SqTgPenalty_tangent (hc : 0 ≤ c) (ht : 0 < τ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    SqTgPenalty c τ x + SqTgSlope c τ x * (x-y) ≤ SqTgPenalty c τ y := by
  rw [SqTgSlope]
  split
  next h =>
    have hp : 0 < x+τ := by positivity
    have hq : 0 < y+τ := by positivity
    have hlg := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hlg
    have he : (y+τ)/(x+τ) - 1 = -(1/(x+τ)*(x-y)) := by field_simp; ring
    rw [he] at hlg
    have hm : Real.log (min c y + τ) ≤ Real.log (y+τ) :=
      Real.log_le_log (by positivity) (add_le_add_left (min_le_right _ _) _)
    unfold SqTgPenalty
    rw [min_eq_right h.le]
    linarith
  next h =>
    have he : SqTgPenalty c τ x = 0 := by
      simp [SqTgPenalty, min_eq_left (not_lt.mp h)]
    simpa [he] using SqTgPenalty_nonneg hc ht hy

lemma SqTgPenalty_average {J : Type*} [Fintype J] (hc : 0 ≤ c)
    (ht : 0 < τ) (hx : 0 ≤ x) {d p : J → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    SqTgPenalty c τ x + SqTgSlope c τ x * (x - ∑ i, d i*p i) ≤
      ∑ i, SqTgPenalty c τ (d i)*p i := by
  have ha := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (SqTgPenalty_tangent hc ht hx (hd i)) (hp i))
  simp only [add_mul, mul_assoc, sub_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hs, mul_one] at ha
  exact ha

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] (ι → ℝ)} {S T : Finset ι}

noncomputable def SqTgPotential (c τ : ℝ) (s : SqTgSpec B S) : ℝ :=
  ∑ j, SqTgPenalty c τ (s.d j)

noncomputable def SqTgScore (c τ : ℝ) (s : SqTgSpec B S) (i : ι) : ℝ :=
  ∑ j, SqTgSlope c τ (s.d j) * (B (s.b j) i)^2

lemma SqTgPotential_nonneg (hc : 0 ≤ c) (ht : 0 < τ) (s : SqTgSpec B S) :
    0 ≤ SqTgPotential c τ s :=
  sum_nonneg fun j _ => SqTgPenalty_nonneg hc ht (SqTgDiag_nonneg s j)

lemma SqTgPotential_upper {k : ℕ} (hc : 0 ≤ c) (ht : 0 < τ)
    (s : SqTgSpec B S) (hr : SqTgCoercive B S c k) :
    SqTgPotential c τ s ≤ (k : ℝ) * SqTgPenalty c τ 0 := by
  have hcard : ((SqTgLow s c).card : ℝ) ≤ k := by exact_mod_cast SqTgCoercive_low s hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard
    (SqTgPenalty_nonneg hc ht le_rfl))
  rw [← nsmul_eq_mul, ← sum_const, SqTgLow, sum_filter]
  apply sum_le_sum
  intro j _
  split
  next => exact SqTgPenalty_le hc ht (SqTgDiag_nonneg s j)
  next h => simp [SqTgPenalty, min_eq_left (not_lt.mp h)]



theorem SqTgPotential_compare (hc : 0 ≤ c) (ht : 0 < τ)
    (s : SqTgSpec B S) (t : SqTgSpec B T) :
    SqTgPotential c τ s + (∑ j, SqTgSlope c τ (s.d j) *
      (s.d j - SqTgEnergy T (B (s.b j)))) ≤ SqTgPotential c τ t := by
  have hrow (j : Fin (finrank ℝ E)) :
      SqTgPenalty c τ (s.d j) + SqTgSlope c τ (s.d j) *
        (s.d j - SqTgEnergy T (B (s.b j))) ≤
        ∑ l, SqTgPenalty c τ (t.d l) * ⟪t.b l, s.b j⟫^2 := by
    rw [t.quad]
    apply SqTgPenalty_average hc ht (SqTgDiag_nonneg s j) (SqTgDiag_nonneg t)
      (fun _ => sq_nonneg _)
    rw [t.b.sum_sq_inner_right, s.b.orthonormal.norm_eq_one, one_pow]
  have h := sum_le_sum (s := univ) (fun j _ => hrow j)
  rw [sum_add_distrib, sum_comm] at h
  simp only [← mul_sum, s.b.sum_sq_inner_left, t.b.orthonormal.norm_eq_one,
    one_pow, mul_one] at h
  exact h

lemma SqTgPotential_mono (hc : 0 ≤ c) (ht : 0 < τ)
    (s : SqTgSpec B S) (t : SqTgSpec B T) (h : T ⊆ S) :
    SqTgPotential c τ s ≤ SqTgPotential c τ t := by
  refine le_trans ?_ (SqTgPotential_compare hc ht s t)
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j _
  exact mul_nonneg (SqTgSlope_nonneg _ ht (SqTgDiag_nonneg s j))
    (sub_nonneg.mpr ((SqTgEnergy_mono h _).trans_eq (SqTgDiag s j)))

theorem SqTgPotential_step [DecidableEq ι] (hc : 0 ≤ c) (ht : 0 < τ)
    (s : SqTgSpec B S) {i : ι} (hi : i ∈ S) (t : SqTgSpec B (S.erase i)) :
    SqTgPotential c τ s + SqTgScore c τ s i ≤ SqTgPotential c τ t := by
  refine le_trans ?_ (SqTgPotential_compare hc ht s t)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro j _
  rw [← SqTgDiag s j]
  have he : SqTgEnergy S (B (s.b j)) =
      (B (s.b j) i)^2 + SqTgEnergy (S.erase i) (B (s.b j)) :=
    (add_sum_erase S (fun l => (B (s.b j) l)^2) hi).symm
  rw [he, add_sub_cancel_right]

end



section
open Finset

variable {ι : Type*} {S : Finset ι} {f : ℕ} {E L a Λ : ℝ}
  {x y : ι → ℝ} {e : ι → ℤ} {H : ℝ → ℝ}

def SqTgDeloc (S : Finset ι) (f : ℕ) (ξ : ℝ) (y : ι → ℝ) : Prop :=
  ∀ F ⊆ S, F.card ≤ f → SqTgEnergy F y ≤ ξ * SqTgEnergy S y

lemma SqTgEnergy_weak (hE : ∑ i ∈ S, H (x i) ≤ E) (hw : ∀ t, t^2/4 ≤ H t) :
    SqTgEnergy S x ≤ 4*E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  exact sum_le_sum fun i _ => by linarith [hw (x i)]

theorem SqTgCell_basic (hE : ∑ i ∈ S, H (x i) ≤ E)
    (hw : ∀ t, t^2/4 ≤ H t)
    (he : ∀ i ∈ S, x i = y i - (e i : ℝ))
    (hf : (S.filter fun i => e i ≠ 0).card ≤ f)
    (hy : SqTgDeloc S f (1/100) y) :
    SqTgEnergy S y ≤ 5*E ∧ SqTgEnergy S (fun i => (e i : ℝ)) ≤ 20*E := by
  classical
  let F := S.filter fun i => e i ≠ 0
  have hF : F ⊆ S := filter_subset _ _
  have hx := SqTgEnergy_weak hE hw
  have hE0 : 0 ≤ E := by linarith [SqTgEnergy_nonneg S x]
  have hrest : SqTgEnergy (S \ F) y ≤ 4*E := by
    refine le_trans ?_ ((SqTgEnergy_mono (T := S \ F) sdiff_subset x).trans hx)
    apply le_of_eq
    apply SqTgEnergy_congr
    intro i hi
    obtain ⟨his, hin⟩ := mem_sdiff.mp hi
    have hei : e i = 0 := by
      by_contra hn
      exact hin (mem_filter.mpr ⟨his, hn⟩)
    simp [he i his, hei]
  have hcy : SqTgEnergy S y ≤ 5*E := by
    linarith [hy F hF hf, SqTgEnergy_cut hF y]
  refine ⟨hcy, ?_⟩
  have hsub := SqTgEnergy_sub S y x
  have heq : SqTgEnergy S (fun i => (e i : ℝ)) = SqTgEnergy S (fun i => y i - x i) :=
    SqTgEnergy_congr fun i hi => by rw [he i hi]; ring
  linarith

theorem SqTgCell_strong (hE : ∑ i ∈ S, H (x i) ≤ E)
    (hw : ∀ t, t^2/4 ≤ H t) (hs : ∀ t, |t| ≤ a → Λ*t^2/2 ≤ H t)
    (hΛ : 0 < Λ) (ha : 0 < a) (hcut : 5*E ≤ (f : ℝ)*a^2)
    (he : ∀ i ∈ S, x i = y i - (e i : ℝ))
    (hf : (S.filter fun i => e i ≠ 0).card ≤ f)
    (hy : SqTgDeloc S f (1/100) y) :
    Λ * SqTgEnergy S y ≤ 5/2*E := by
  classical
  let F := S.filter fun i => e i ≠ 0
  let J := S.filter fun i => a ≤ |y i|
  have hF : F ⊆ S := filter_subset _ _
  have hJ : J ⊆ S := filter_subset _ _
  have hbasic := (SqTgCell_basic hE hw he hf hy).1
  have hj := SqTgEnergy_markov ha (hbasic.trans hcut)
  have hlo : Λ * SqTgEnergy S y ≤
      2 * (∑ i ∈ S, H (x i)) + Λ * SqTgEnergy F y + Λ * SqTgEnergy J y := by
    unfold SqTgEnergy
    simp only [F, J, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hw' : 0 ≤ H (x i) := le_trans (by positivity) (hw _)
    have hpos := mul_nonneg hΛ.le (sq_nonneg (y i))
    split_ifs with h1 h2 h3
    · linarith
    · linarith
    · linarith
    · have h0 := not_not.mp h1
      have hxy : x i = y i := by simp [he i hi, h0]
      rw [hxy]
      linarith [hs (y i) (not_le.mp h3).le]
  have hE0 : 0 ≤ E := by linarith [SqTgEnergy_nonneg S y]
  linarith only [hE, hE0, hlo, mul_le_mul_of_nonneg_left (hy F hF hf) hΛ.le,
    mul_le_mul_of_nonneg_left (hy J hJ hj) hΛ.le]

lemma SqTgCell_perturb (hΛ : 0 < Λ) {z d : ι → ℝ}
    (hz : Λ * SqTgEnergy S z ≤ 5/2*E)
    (hd : Λ * SqTgEnergy S d ≤ E/10) :
    Λ * SqTgEnergy S (fun i => z i + d i) ≤ 4*E := by
  have hE : 0 ≤ E := by
    linarith [mul_nonneg hΛ.le (SqTgEnergy_nonneg S z)]
  have hw := SqTgEnergy_weighted S z d (a := 1/4) (by norm_num)
  norm_num at hw
  linarith [mul_le_mul_of_nonneg_left hw hΛ.le]

lemma SqTgCell_spike {i : ι} {z : ι → ℝ}
    (he : x i = y i - (e i : ℝ)) (hne : e i ≠ 0)
    (hx : |x i| ≤ 1/2) (hz : |y i - z i| ≤ 1/6) :
    1/3 ≤ |z i| := by
  have he' : (1 : ℝ) ≤ |(e i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  obtain ⟨h₃, h₄⟩ := abs_le.mp hz
  rcases le_abs.mp he' with hp|hn
  · exact (show 1/3 ≤ z i by linarith).trans (le_abs_self _)
  · exact (show 1/3 ≤ -z i by linarith).trans (neg_le_abs _)

theorem SqTgCell_count {z : ι → ℝ} {A : ℝ}
    (he : ∀ i ∈ S, x i = y i - (e i : ℝ))
    (hx : ∀ i ∈ S, |x i| ≤ 1/2) (hz : ∀ i ∈ S, |y i - z i| ≤ 1/6)
    (hP : ((S.filter fun i => 1/20 ≤ |z i|).card : ℝ) ≤ A*E) :
    ((S.filter fun i => e i ≠ 0).card : ℝ) ≤ A*E := by
  refine le_trans ?_ hP
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi, hne⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, (show (1:ℝ)/20 ≤ 1/3 by norm_num).trans
    (SqTgCell_spike (he i hi) hne (hx i hi) (hz i hi))⟩

end



section
open Finset Module
open scoped RealInnerProductSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E →ₗ[ℝ] (ι → ℝ)} {S : Finset ι} {c τ θ L : ℝ} {f : ℕ}

def SqTgSeparated (τ : ℝ) (s : SqTgSpec B S) : Prop :=
  ∀ j, s.d j = 0 ∨ τ ≤ s.d j

lemma SqTgScore_low (c τ : ℝ) (s : SqTgSpec B S) (i : ι) :
    SqTgScore c τ s i =
      ∑ j ∈ SqTgLow s c, (1/(s.d j + τ)) * (B (s.b j) i)^2 := by
  simp only [SqTgScore, SqTgSlope, SqTgLow, sum_filter, ite_mul, zero_mul]

lemma SqTgLeverage_weight (ht : 0 < τ) {d a : ℝ} (hd : d = 0 ∨ τ ≤ d) :
    (a / Real.sqrt d)^2 ≤ 2 * (1/(d+τ)*a^2) := by
  rcases hd with rfl|hd
  · simp only [Real.sqrt_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    positivity
  have hp := ht.trans_le hd
  rw [div_pow, Real.sq_sqrt hp.le]
  field_simp
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hd)]

theorem SqTgLeverage_low (ht : 0 < τ) (s : SqTgSpec B S)
    (hsep : SqTgSeparated τ s) {i : ι} (hi : i ∈ S) (x : E) (c : ℝ) :
    (B (SqTgPart s (SqTgLow s c) x) i)^2 ≤
      2 * SqTgScore c τ s i * SqTgEnergy S (B (SqTgPart s (SqTgLow s c) x)) := by
  let L' := SqTgLow s c
  let a (j : Fin (finrank ℝ E)) := B (s.b j) i / Real.sqrt (s.d j)
  let b (j : Fin (finrank ℝ E)) := Real.sqrt (s.d j) * ⟪s.b j, x⟫
  have hrow : B (SqTgPart s L' x) i = ∑ j ∈ L', a j*b j := by
    simp only [SqTgPart, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply sum_congr rfl
    intro j _
    unfold a b
    rcases hsep j with hj|hj
    · have h0 := SqTgEnergy_sq hi (B (s.b j))
      rw [SqTgDiag s, hj] at h0
      have hh : B (s.b j) i = 0 := by nlinarith
      simp [hh]
    have hn := (Real.sqrt_pos.mpr (ht.trans_le hj)).ne'
    field_simp
  have ha : ∑ j ∈ L', (a j)^2 ≤ 2 * SqTgScore c τ s i := by
    rw [SqTgScore_low, mul_sum]
    exact sum_le_sum fun j _ => SqTgLeverage_weight ht (hsep j)
  have hb : ∑ j ∈ L', (b j)^2 = SqTgEnergy S (B (SqTgPart s L' x)) := by
    rw [SqTgPart_quad]
    apply sum_congr rfl
    intro j _
    unfold b
    rw [mul_pow, Real.sq_sqrt (SqTgDiag_nonneg s j)]
  rw [hrow, ← hb]
  exact (sum_mul_sq_le_sq_mul_sq L' a b).trans
    (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _))


theorem SqTgLeverage_split (ht : 0 < τ) (hθ : 0 ≤ θ)
    (s : SqTgSpec B S) (hsep : SqTgSeparated τ s)
    (hscore : ∀ i ∈ S, 2 * SqTgScore c τ s i ≤ θ) (x : E) :
    ∃ p : E, SqTgEnergy S (B p) ≤ SqTgEnergy S (B x) ∧
      c * ‖p‖^2 ≤ SqTgEnergy S (B x) ∧
      ∀ i ∈ S, (B x i - B p i)^2 ≤ θ * SqTgEnergy S (B x) := by
  let J := SqTgLow s c
  let p := SqTgPart s Jᶜ x
  let v := SqTgPart s J x
  have he : SqTgEnergy S (B v) + SqTgEnergy S (B p) = SqTgEnergy S (B x) :=
    SqTgPart_energy s J x
  have hp : SqTgEnergy S (B p) ≤ SqTgEnergy S (B x) :=
    (le_add_of_nonneg_left (SqTgEnergy_nonneg S (B v))).trans_eq he
  refine ⟨p, hp, (SqTgPart_high s c x).trans hp, ?_⟩
  intro i hi
  have heq : B x i - B p i = B v i := sub_eq_iff_eq_add.mpr (by
    have hh : v + p = x := SqTgPart_decomp s J x
    rw [← Pi.add_apply, ← map_add, hh])
  rw [heq]
  exact (SqTgLeverage_low ht s hsep hi x c).trans (mul_le_mul (hscore i hi)
    ((le_add_of_nonneg_right (SqTgEnergy_nonneg S (B p))).trans_eq he)
    (SqTgEnergy_nonneg _ _) hθ)


def SqTgLocal (B : E →ₗ[ℝ] (ι → ℝ)) (S : Finset ι) (f : ℕ) (L : ℝ) : Prop :=
  ∀ F ⊆ S, F.card ≤ f → ∀ x : E, SqTgEnergy F (B x) ≤ L*‖x‖^2

theorem SqTgLeverage_parts (ht : 0 < τ) (hθ : 0 ≤ θ) (s : SqTgSpec B S)
    (hsep : SqTgSeparated τ s) (hscore : ∀ i ∈ S, 2*SqTgScore c τ s i ≤ θ)
    (hlocal : SqTgLocal B S f L) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : (f:ℝ)*θ ≤ ξ) (hhigh : L ≤ ξ*c) (x : E)
    {F : Finset ι} (hF : F ⊆ S) (hf : F.card ≤ f) :
    SqTgEnergy F (B (SqTgPart s (SqTgLow s c) x)) +
      SqTgEnergy F (B (SqTgPart s (SqTgLow s c)ᶜ x)) ≤ ξ*SqTgEnergy S (B x) := by
  let v := SqTgPart s (SqTgLow s c) x
  let p := SqTgPart s (SqTgLow s c)ᶜ x
  have hlo : SqTgEnergy F (B v) ≤ ξ * SqTgEnergy S (B v) := by
    calc
      _ ≤ ∑ _ ∈ F, θ * SqTgEnergy S (B v) := sum_le_sum fun i hi =>
        (SqTgLeverage_low ht s hsep (hF hi) x c).trans
          (mul_le_mul_of_nonneg_right (hscore _ (hF hi)) (SqTgEnergy_nonneg _ _))
      _ = ((F.card:ℝ)*θ) * SqTgEnergy S (B v) := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) hθ).trans hsmall)
        (SqTgEnergy_nonneg _ _)
  have hhi : SqTgEnergy F (B p) ≤ ξ * SqTgEnergy S (B p) := by
    refine (hlocal F hF hf p).trans ((mul_le_mul_of_nonneg_right hhigh (sq_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (SqTgPart_high s c x) hξ
  refine (add_le_add hlo hhi).trans ?_
  rw [← mul_add, show SqTgEnergy S (B v) + SqTgEnergy S (B p) = _ from
    SqTgPart_energy s (SqTgLow s c) x]

theorem SqTgLeverage_deloc (ht : 0 < τ) (hθ : 0 ≤ θ) (s : SqTgSpec B S)
    (hsep : SqTgSeparated τ s) (hscore : ∀ i ∈ S, 2*SqTgScore c τ s i ≤ θ)
    (hlocal : SqTgLocal B S f L) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : (f:ℝ)*θ ≤ ξ) (hhigh : L ≤ ξ*c) (x : E) :
    SqTgDeloc S f (2*ξ) (B x) := by
  intro F hF hf
  let v := SqTgPart s (SqTgLow s c) x
  let p := SqTgPart s (SqTgLow s c)ᶜ x
  have hp : v+p = x := SqTgPart_decomp s _ _
  have hle : SqTgEnergy F (B v) + SqTgEnergy F (B p) ≤ ξ*SqTgEnergy S (B x) :=
    SqTgLeverage_parts ht hθ s hsep hscore hlocal hξ hsmall hhigh x hF hf
  have hq := SqTgEnergy_add F (B v) (B p)
  change SqTgEnergy F (B v + B p) ≤ _ at hq
  rw [← map_add, hp] at hq
  linarith

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r f k : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S T : Finset ι} {L D D' ε : ℝ}

def SqTgResidual (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (D : ℝ) : Prop :=
  ∀ j, SqTgEnergy S (SqTgResid A u n v j) ≤ D

lemma SqTgResidual_mono (h : SqTgResidual A u S n v D) (hs : T ⊆ S) (hd : D ≤ D') :
    SqTgResidual A u T n v D' :=
  fun j => (SqTgEnergy_mono hs _).trans ((h j).trans hd)

noncomputable def SqTgExtra (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (p : SqTgDual E r) (i : ι) : ℝ :=
  ∑ j, p.snd j * SqTgResid A u n v j i

lemma SqTgExtra_energy (h : SqTgResidual A u S n v D) (p : SqTgDual E r) :
    SqTgEnergy S (SqTgExtra A u n v p) ≤ (r:ℝ)*D * ‖p.snd‖^2 := by
  refine (SqTgEnergy_linear S univ (fun j => p.snd j) (SqTgResid A u n v)).trans ?_
  rw [mul_comm ((r:ℝ)*D), EuclideanSpace.real_norm_sq_eq]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
  simpa using sum_le_sum (s := univ) (fun j _ => h j)

lemma SqTgExtra_bound (h : SqTgResidual A u S n v D) (hd : 0 ≤ D) (p : SqTgDual E r) :
    SqTgEnergy S (SqTgExtra A u n v p) ≤ (r:ℝ)*D * ‖p‖^2 :=
  (SqTgExtra_energy h p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le _ p) _) (by positivity))

lemma SqTgLocal_mono {B : E →ₗ[ℝ] (ι → ℝ)}
    (h : SqTgLocal B S f L) (hs : T ⊆ S) (hk : k ≤ f) :
    SqTgLocal B T k L :=
  fun F hF hf => h F (hF.trans hs) (hf.trans hk)

theorem SqTgLocal_tags (h : SqTgLocal (SqTgEval A u) S f L)
    (hr : SqTgResidual A u S n v D) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    SqTgLocal (SqTgEval (SqTgAdj A v) (SqTgRows u n)) S f (2*(L + (r:ℝ)*D)) := by
  intro F hF hf p
  have hb : SqTgEnergy F (SqTgEval A u p.fst) ≤ L*‖p‖^2 :=
    (h F hF hf _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ p) _) hl)
  have he := (SqTgEnergy_mono hF _).trans (SqTgExtra_bound hr hd p)
  refine (SqTgEnergy_add F (SqTgEval A u p.fst) (SqTgExtra A u n v p)).trans ?_
  linarith only [hb, he]

lemma SqTgShort_local (h : SqTgLocal (SqTgEval A u) S f L) (hf : 1 ≤ f)
    (hl : 0 ≤ L) (hε : L*ε^2 < 1/16) : SqTgShort A u S ε := by
  intro x hx i hi
  have hb := h {i} (singleton_subset_iff.mpr hi) (by simpa using hf) x
  have hs : (A x (u i))^2 ≤ L*‖x‖^2 := by
    simpa [SqTgEnergy, SqTgEval_apply] using hb
  have hs' := hs.trans_lt ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx 2) hl).trans_lt hε)
  rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/4), sq_abs]
  linarith

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r M : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S : Finset ι}
  {χ ψ : SqTgGroup Γ r →+ UnitAddCircle} {D U ε η : ℝ}

noncomputable def SqTgMesh (hM : 0 < M) (χ : SqTgGroup Γ r →+ UnitAddCircle)
    (j : Fin r) : Fin M := by
  have hl := (SqTgCoord_spec χ j).1
  have hu := (SqTgCoord_spec χ j).2.1
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  exact ⟨⌊SqTgCoord χ j * M⌋₊,
    (Nat.floor_lt (by positivity)).mpr (by simpa using mul_lt_mul_of_pos_right hu hp)⟩

lemma SqTgMesh_le {hM : 0 < M} (h : SqTgMesh hM χ = SqTgMesh hM ψ) (j : Fin r) :
    SqTgCoord χ j - SqTgCoord ψ j ≤ (1:ℝ)/M := by
  have hχ := Nat.lt_floor_add_one (SqTgCoord χ j * M)
  have he : ⌊SqTgCoord χ j * M⌋₊ = ⌊SqTgCoord ψ j * M⌋₊ := congrArg Fin.val (congrFun h j)
  rw [he] at hχ
  have hψ := Nat.floor_le (mul_nonneg (SqTgCoord_spec ψ j).1 (Nat.cast_nonneg M))
  exact (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr (by linarith)

lemma SqTgMesh_bound {hM : 0 < M} (h : SqTgMesh hM χ = SqTgMesh hM ψ) (j : Fin r) :
    |(SqTgCoord χ - SqTgCoord ψ) j| ≤ (1:ℝ)/M := by
  rw [Pi.sub_apply, abs_le]
  exact ⟨by linarith [SqTgMesh_le h.symm j], SqTgMesh_le h j⟩

omit [InnerProductSpace ℝ E] in
lemma SqTgMesh_norm {hM : 0 < M} (h : SqTgMesh hM χ = SqTgMesh hM ψ)
    {x : E} (hx : ‖x‖ ≤ ε) (hη : 0 ≤ η) (hb : ε^2 + (r:ℝ)*(1/(M:ℝ))^2 ≤ η^2) :
    ‖SqTgPair x (SqTgCoord χ - SqTgCoord ψ)‖ ≤ η := by
  rw [← sq_le_sq₀ (norm_nonneg _) hη, SqTgPair_norm]
  refine le_trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2) ?_) hb
  have he (j : Fin r) : ((SqTgCoord χ - SqTgCoord ψ) j)^2 ≤ (1/(M:ℝ))^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (SqTgMesh_bound h j) 2
  simpa using sum_le_sum (s := univ) (fun j _ => he j)

lemma SqTgChar_triangle (a b : UnitAddCircle) (x : ℝ) :
    ‖a - b - (x : UnitAddCircle)‖^2 ≤ 4*‖a‖^2 + 4*‖b‖^2 + 2*x^2 := by
  have h := (norm_sub_le (a-b) (x:UnitAddCircle)).trans
    (add_le_add (norm_sub_le _ _) (SqTr_mod_le x))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖a‖+‖b‖-|x|), sq_nonneg (‖a‖-‖b‖), sq_abs x]

lemma SqTgBaseChar_level (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (u : ι → Γ) (n : Fin r → ι → ℤ) (S : Finset ι)
    (χ ψ : SqTgGroup Γ r →+ UnitAddCircle) :
    SqTgLevel u S (SqTgBaseChar A v χ - SqTgBaseChar A v ψ) ≤
      4*SqTgLevel (SqTgRows u n) S χ + 4*SqTgLevel (SqTgRows u n) S ψ +
        2*SqTgEnergy S (fun i => ∑ j, (SqTgCoord χ - SqTgCoord ψ) j *
          SqTgResid A u n v j i) := by
  unfold SqTgLevel SqTgEnergy
  simp only [mul_sum, ← sum_add_distrib, AddMonoidHom.sub_apply]
  apply sum_le_sum
  intro i _
  let g := SqTgRows u n i
  have h := SqTgChar_triangle (χ g) (ψ g) (SqTgCorrection A v (SqTgCoord χ - SqTgCoord ψ) g)
  rw [SqTgChar_diff A v, add_sub_cancel_right, SqTgCorrection_apply] at h
  exact h

theorem SqTgMesh_level {hM : 0 < M} (h : SqTgMesh hM χ = SqTgMesh hM ψ)
    (hr : SqTgResidual A u S n v D)
    (hχ : SqTgLevel (SqTgRows u n) S χ ≤ U)
    (hψ : SqTgLevel (SqTgRows u n) S ψ ≤ U) :
    SqTgLevel u S (SqTgBaseChar A v χ - SqTgBaseChar A v ψ) ≤
      8*U + 2*((r:ℝ)^2 * (1/(M:ℝ))^2 * D) := by
  refine (SqTgBaseChar_level A v u n S χ ψ).trans ?_
  have hb := SqTgEnergy_box S univ
    (c := SqTgCoord χ - SqTgCoord ψ) (d := SqTgResid A u n v)
    (fun j _ => SqTgMesh_bound h j) (fun j _ => hr j)
  rw [card_univ, Fintype.card_fin] at hb
  linarith only [hχ,hψ,hb]

end



section
open Finset Module
open scoped RealInnerProductSpace
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S : Finset ι}
  {N : ℕ} {U ε τ : ℝ}

lemma SqTgFin_diff {i j : Fin (N+1)} (hne : i ≠ j) :
    1 ≤ |(i.val : ℝ) - (j.val : ℝ)| ∧ |(i.val : ℝ) - (j.val : ℝ)| ≤ N := by
  constructor
  · rcases lt_or_gt_of_ne hne with h|h
    · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
      exact le_abs.mpr (Or.inr (by linarith))
    · have h' : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      exact le_abs.mpr (Or.inl (by linarith))
  · have hi : (i.val:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hj : (j.val:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]

lemma SqTgSmall_multiple (x : E) (h : SqTgEnergy S (SqTgEval A u x) ≤ τ)
    (hN : (N:ℝ)^2*τ ≤ U) {d : ℝ} (hd : |d| ≤ N) :
    SqTgEnergy S (SqTgEval A u (d • x)) ≤ U := by
  rw [map_smul]
  change SqTgEnergy S (fun i => d * SqTgEval A u x i) ≤ U
  rw [SqTgEnergy_scale]
  have hsq : d^2 ≤ (N:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  exact (mul_le_mul hsq h (SqTgEnergy_nonneg _ _) (sq_nonneg _)).trans hN

theorem SqTgTiny_almost_kernel (ht : SqTgTiny A u S N U ε)
    (hr : SqTgShort A u S ε) (hU : U ≤ 1/16) (hN : (N:ℝ)^2*τ ≤ U)
    (x : E) (hx : SqTgEnergy S (SqTgEval A u x) ≤ τ) :
    ∃ (d : ℝ) (v : E), 1 ≤ |d| ∧ ‖v‖ ≤ ε ∧
      ∀ i ∈ S, SqTgEval A u (d • x - v) i = 0 := by
  obtain ⟨col, hc⟩ := ht
  let χ (j : Fin (N+1)) := SqTgMod (A ((j.val : ℝ) • x))
  have hl (j : Fin (N+1)) : SqTgLevel u S (χ j) ≤ U := by
    refine (SqTgLevel_eval A u _ S).trans (SqTgSmall_multiple x hx hN ?_)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  obtain ⟨j, l, hjl, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j => col (χ j)) (by simp)
  obtain ⟨v, hv, hχ⟩ := hc _ _ (hl j) (hl l) hcol
  let d := (j.val : ℝ) - (l.val : ℝ)
  obtain ⟨hd, hd'⟩ := SqTgFin_diff hjl
  have he : SqTgEnergy S (SqTgEval A u (d • x)) ≤ (1/4:ℝ)^2 :=
    (SqTgSmall_multiple x hx hN hd').trans (by linarith)
  refine ⟨d, v, hd, hv, fun i hi => ?_⟩
  have hdi := SqTgEnergy_bound hi (by norm_num) he
  rw [SqTgEval_apply] at hdi
  rw [SqTgEval_apply, map_sub, AddMonoidHom.sub_apply]
  apply SqTgMod_zero
  · rw [AddCircle.coe_sub, sub_eq_zero, ← hχ]
    unfold d χ
    rw [sub_smul, map_sub, AddMonoidHom.sub_apply, AddCircle.coe_sub]
    rfl
  · exact (abs_sub _ _).trans (by linarith [hr v hv i hi])

theorem SqTgTiny_singular (ht : SqTgTiny A u S N U ε)
    (hr : SqTgShort A u S ε) (hU : U ≤ 1/16) (hN : (N:ℝ)^2*τ ≤ U) (hε : ε < 1)
    (s : SqTgSpec (SqTgEval A u) S) : SqTgSeparated τ s := by
  intro j
  rcases (SqTgDiag_nonneg s j).eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  by_contra! hsmall
  obtain ⟨d, v, hd, hv, hz⟩ := SqTgTiny_almost_kernel ht hr hU hN (s.b j)
    ((SqTgDiag s j).le.trans hsmall.le)
  have he : SqTgEnergy S (SqTgEval A u (d • s.b j - v)) = 0 :=
    sum_eq_zero fun i hi => by rw [hz i hi]; norm_num
  have hi := SqTgCoord_bound s (d • s.b j - v) j
  rw [he, inner_sub_right, real_inner_smul_right, s.b.inner_eq_one, mul_one] at hi
  have hzero : d = ⟪s.b j,v⟫ := by
    by_contra hn
    exact (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).not_ge hi
  have hlim := abs_real_inner_le_norm (s.b j) v
  rw [s.b.orthonormal.norm_eq_one, one_mul, ← hzero] at hlim
  exact (hε.not_ge (hd.trans (hlim.trans hv)))


theorem SqTgSeparated_preimage {B : E →ₗ[ℝ] (ι → ℝ)}
    (s : SqTgSpec B S) (ht : SqTgSeparated τ s) (x : E) :
    ∃ y : E, τ * ‖y‖^2 ≤ SqTgEnergy S (B x) ∧ ∀ i ∈ S, B y i = B x i := by
  let J := SqTgLow s τ
  let p := SqTgPart s Jᶜ x
  let v := SqTgPart s J x
  have h0 : SqTgEnergy S (B v) = 0 := by
    rw [show v = SqTgPart s J x from rfl, SqTgPart_quad]
    apply sum_eq_zero
    intro j hj
    have hz := (ht j).resolve_right ((SqTgLow_mem s).mp hj).not_ge
    rw [hz, zero_mul]
  have hp : SqTgEnergy S (B p) = SqTgEnergy S (B x) := by
    simpa only [h0, zero_add] using
      (show SqTgEnergy S (B v) + SqTgEnergy S (B p) = _ from SqTgPart_energy s J x)
  refine ⟨p, (SqTgPart_high s τ x).trans_eq hp, fun i hi => ?_⟩
  have hz : B v i = 0 := by nlinarith [SqTgEnergy_sq hi (B v)]
  have he : B v i + B p i = B x i := by
    rw [← Pi.add_apply, ← map_add, show v+p = x from SqTgPart_decomp s J x]
  simpa [hz] using he

end



section
open Finset
variable {ι Γ : Type*} [AddCommGroup Γ] {u : ι → Γ}
  {R S T : Finset ι} {K k f M D : ℕ} {θ : ℝ} {w : Finset ι → ℝ}


def SqTgPaid (u : ι → Γ) (R S : Finset ι) (D f : ℕ)
    (θ : ℝ) (w : Finset ι → ℝ) : Prop :=
  SqTgThin R S D ∧ ∃ k : ℕ, SqTgPack u R S k ∧
    θ*R.card ≤ θ*((S.card : ℝ) + (k*f:ℕ)) + w S

lemma SqTgPaid_bound (hθ : 0 < θ) (h : SqTgPaid u R S D f θ w)
    (hk : ∀ k, SqTgPack u R S k → k ≤ K) (hw : w S ≤ θ*M) :
    SqTgThin R S (K*f + M) := by
  obtain ⟨hs,k,hp,he⟩ := h
  have hc : ((k*f:ℕ):ℝ) ≤ ((K*f:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right f (hk _ hp))
  have hcard : (R.card:ℝ) ≤ S.card + (((K*f:ℕ):ℝ) + M) := by
    apply le_of_mul_le_mul_left _ hθ
    linarith only [he, hw, mul_le_mul_of_nonneg_left hc hθ.le]
  exact ⟨hs.1, by exact_mod_cast hcard⟩

lemma SqTgPaid_span (hθ : 0 < θ) (h : SqTgPaid u R S D f θ w)
    (ht : SqTgThin R T D) (hs : SqTgThin S T f) (hw : w S ≤ w T)
    (hne : SqTgSpan u T ≠ SqTgSpan u S) : SqTgPaid u R T D f θ w := by
  obtain ⟨hr,k,hp,he⟩ := h
  refine ⟨ht,k+1,SqTgPack_step hp hr.1 hs.1 hne, ?_⟩
  have hl : (S.card:ℝ) ≤ T.card + (f:ℝ) := by exact_mod_cast hs.2
  rw [Nat.succ_mul, Nat.cast_add]
  linarith only [he, hw, mul_le_mul_of_nonneg_left hl hθ.le]

lemma SqTgPaid_single (hθ : 0 < θ) (h : SqTgPaid u R S D f θ w)
    (ht : SqTgThin R T D) (hs : SqTgThin S T 1) (hw : w S + θ ≤ w T) :
    SqTgPaid u R T D f θ w := by
  obtain ⟨_, k, hp, he⟩ := h
  refine ⟨ht, k, SqTgPack_subset hp hs.1, ?_⟩
  have hl : (S.card:ℝ) ≤ T.card + 1 := by exact_mod_cast hs.2
  linarith only [he, hw, mul_le_mul_of_nonneg_left hl hθ.le]



theorem SqTgGreedy [DecidableEq ι] (u : ι → Γ) (R : Finset ι)
    (f K M : ℕ) (hD : K*f + M + f + 1 ≤ D) (hθ : 0 < θ)
    (w : Finset ι → ℝ) (h0 : 0 ≤ w R)
    (hpack : ∀ S, SqTgThin R S D → ∀ k, SqTgPack u R S k → k ≤ K)
    (hmax : ∀ S, SqTgThin R S D → w S ≤ θ*M)
    (hmono : ∀ S T, SqTgThin R S D → T ⊆ S → w S ≤ w T) :
    ∃ S, SqTgThin R S (K*f+M) ∧ SqTgStable u S f ∧
      ∀ i ∈ S, w (S.erase i) < w S + θ := by
  classical
  let L := R.powerset.filter fun S => SqTgPaid u R S D f θ w
  have hR : R ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, SqTgThin_refl R D, 0,
      SqTgPack_zero u R, ?_⟩
    simpa using h0
  obtain ⟨S, hS, hmin⟩ := exists_min_image L Finset.card ⟨R,hR⟩
  have hpaid : SqTgPaid u R S D f θ w := (mem_filter.mp hS).2
  have hs := SqTgPaid_bound hθ hpaid (hpack S hpaid.1) (hmax S hpaid.1)
  have heq (T : Finset ι) (ht : T ⊆ S) (hp : SqTgPaid u R T D f θ w) : T = S :=
    eq_of_subset_of_card_le ht (hmin T
      (mem_filter.mpr ⟨mem_powerset.mpr hp.1.1, hp⟩))
  refine ⟨S, hs, ?_, ?_⟩
  · intro T ht
    by_contra hn
    have ht' := SqTgThin_mono (SqTgThin_trans hs ht) (show K*f+M+f ≤ D by omega)
    have hts := heq T ht.1
      (SqTgPaid_span hθ hpaid ht' ht (hmono _ _ hpaid.1 ht.1) hn)
    exact hn (congrArg (SqTgSpan u) hts)
  · intro i hi
    by_contra! hle
    have he : SqTgThin S (S.erase i) 1 :=
      ⟨erase_subset i S, (card_erase_add_one hi).symm.le⟩
    have ht' := SqTgThin_mono (SqTgThin_trans hs he) (show K*f+M+1 ≤ D by omega)
    have hts := heq _ he.1 (SqTgPaid_single hθ hpaid ht' he hle)
    exact notMem_erase i S (hts.symm ▸ hi)

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S R : Finset ι}
  {N M K D f k : ℕ} {c U ε θ τ ξ L : ℝ}

def SqTgUsable (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (f : ℕ) (c θ τ : ℝ) : Prop :=
  SqTgStable u S f ∧ ∃ s : SqTgSpec (SqTgEval A u) S, SqTgSeparated τ s ∧
    ∀ i ∈ S, 2 * SqTgScore c τ s i ≤ θ



theorem SqTgPrune [FiniteDimensional ℝ E]
    (hD : K*f + M + f + 1 ≤ D)
    (hc : 0 ≤ c) (hθ : 0 < θ) (ht : 0 < τ)
    (hU : U ≤ 1/16) (hε : ε < 1)
    (hN : (N:ℝ)^2*τ ≤ U) (hK : N < 2^(K+1))
    (hM : 2 * ((k:ℝ) * SqTgPenalty c τ 0) ≤ θ*M)
    (hr : SqTgShort A u R ε)
    (hTiny : ∀ S, SqTgThin R S D → SqTgTiny A u S N U ε)
    (hE : ∀ S, SqTgThin R S D → SqTgCoercive (SqTgEval A u) S c k) :
    ∃ S, SqTgThin R S (K*f+M) ∧ SqTgUsable A u S f c θ τ := by
  classical
  let s := SqTgSpectrum (SqTgEval A u)
  let w (S : Finset ι) := 2 * SqTgPotential c τ (s S)
  have h0 : 0 ≤ w R := mul_nonneg (by norm_num) (SqTgPotential_nonneg hc ht _)
  have hmax (S : Finset ι) (h : SqTgThin R S D) : w S ≤ θ*M :=
    (mul_le_mul_of_nonneg_left (SqTgPotential_upper hc ht (s S) (hE S h))
      (by norm_num : (0:ℝ) ≤ 2)).trans hM
  have hpack (S : Finset ι) (h : SqTgThin R S D) (l : ℕ) (hp : SqTgPack u R S l) :
      l ≤ K := by
    have hu : 0 ≤ U := le_trans (by positivity) hN
    have hlt : 2^l < (2:ℕ)^(K+1) :=
      (SqTgTiny_bound (hTiny S h) hu hp hr).trans_lt hK
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hlt)
  have hm (S T : Finset ι) (_ : SqTgThin R S D) (h : T ⊆ S) : w S ≤ w T :=
    mul_le_mul_of_nonneg_left (SqTgPotential_mono hc ht (s S) (s T) h) (by norm_num)
  obtain ⟨S,hs,hstable,hscore⟩ := SqTgGreedy u R f K M hD hθ w h0 hpack hmax hm
  have hd : SqTgThin R S D := SqTgThin_mono hs (by omega)
  have hrs : SqTgShort A u S ε := fun v hv i hi => hr v hv i (hs.1 hi)
  refine ⟨S,hs,hstable,s S,SqTgTiny_singular (hTiny S hd) hrs hU hN hε _, ?_⟩
  intro i hi
  have hle := hscore i hi
  unfold w at hle
  linarith only [hle, SqTgPotential_step hc ht (s S) hi (s (S.erase i))]

theorem SqTgUsable_deloc (h : SqTgUsable A u S f c θ τ)
    (ht : 0 < τ) (hθ : 0 ≤ θ) (hlocal : SqTgLocal (SqTgEval A u) S f L)
    (hξ : 0 ≤ ξ) (hsmall : (f:ℝ)*θ ≤ ξ) (hhigh : L ≤ ξ*c) (x : E) :
    SqTgDeloc S f (2*ξ) (SqTgEval A u x) := by
  obtain ⟨_,s,hsep,hscore⟩ := h
  exact SqTgLeverage_deloc ht hθ s hsep hscore hlocal hξ hsmall hhigh x

theorem SqTgUsable_split (h : SqTgUsable A u S f c θ τ)
    (ht : 0 < τ) (hθ : 0 ≤ θ) (x : E) :
    ∃ p : E, SqTgEnergy S (SqTgEval A u p) ≤ SqTgEnergy S (SqTgEval A u x) ∧
      c * ‖p‖^2 ≤ SqTgEnergy S (SqTgEval A u x) ∧
      ∀ i ∈ S, (A x (u i) - A p (u i))^2 ≤ θ * SqTgEnergy S (SqTgEval A u x) := by
  obtain ⟨_,s,hsep,hscore⟩ := h
  exact SqTgLeverage_split ht hθ s hsep hscore x

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r M N N' : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}
  {D U U' ε η : ℝ}

lemma SqTgAnchor {α β : Type*} [Nonempty α] (f : α → β) (P : α → Prop) :
    ∃ a : β → α, ∀ x, P x → P (a (f x)) ∧ f (a (f x)) = f x := by
  classical
  have hex (b : β) : ∃ y : α, (∃ x, P x ∧ f x = b) → P y ∧ f y = b := by
    by_cases h : ∃ x, P x ∧ f x = b
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    exact ⟨Classical.arbitrary α, fun hh => (h hh).elim⟩
  choose a ha using hex
  exact ⟨a, fun x hx => ha _ ⟨x,hx,rfl⟩⟩



theorem SqTgTiny_tags (h : SqTgTiny A u S N U ε)
    (hr : SqTgResidual A u S n v D)
    (hM : 0 < M) (hN : M^r*N ≤ N')
    (hlevel : 8*U' + 2*((r:ℝ)^2 * (1/(M:ℝ))^2 * D) ≤ U)
    (hη : 0 ≤ η) (hnorm : ε^2 + (r:ℝ)*(1/(M:ℝ))^2 ≤ η^2) :
    SqTgTiny (SqTgAdj A v) (SqTgRows u n) S N' U' η := by
  classical
  obtain ⟨col,hc⟩ := h
  let box := SqTgMesh (Γ := Γ) (r := r) hM
  let low (χ : SqTgGroup Γ r →+ UnitAddCircle) :=
    SqTgLevel (SqTgRows u n) S χ ≤ U'
  obtain ⟨a,ha⟩ := SqTgAnchor box low
  let f (χ : SqTgGroup Γ r →+ UnitAddCircle) :=
    SqTgBaseChar A v χ - SqTgBaseChar A v (a (box χ))
  have hf (χ : SqTgGroup Γ r →+ UnitAddCircle) (hχ : low χ) :
      SqTgLevel u S (f χ) ≤ U := by
    obtain ⟨hl, he⟩ := ha χ hχ
    exact (SqTgMesh_level he.symm hr hχ hl).trans hlevel
  have hn : Fintype.card ((Fin r → Fin M) × Fin N) ≤ Fintype.card (Fin N') := by
    simpa [Fintype.card_fun] using hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨fun χ => e (box χ, col (f χ)), fun χ ψ hχ hψ he => ?_⟩
  obtain ⟨hb, hk⟩ := Prod.mk.inj (e.injective he)
  obtain ⟨x, hx, hg⟩ := hc _ _ (hf χ hχ) (hf ψ hψ) hk
  refine ⟨SqTgPair x (SqTgCoord χ - SqTgCoord ψ),
    SqTgMesh_norm hb hx hη hnorm, SqTgChar_lift A v χ ψ x ?_⟩
  intro g
  simpa [f, hb] using hg g

variable {B f K m k : ℕ} {L c τ θ : ℝ}



theorem SqTgPrune_tags [FiniteDimensional ℝ E]
    (hr : SqTgResidual A u R n v D)
    (hTiny : ∀ S, SqTgThin R S B → SqTgTiny A u S N U ε)
    (hE : ∀ S, SqTgThin R S B → SqTgCoercive (SqTgEval A u) S c k)
    (hL : SqTgLocal (SqTgEval A u) R f L)
    (hB : K*f + m + f + 1 ≤ B) (hf : 1 ≤ f)
    (hd : 0 ≤ D) (hl : 0 ≤ L)
    (hM : 0 < M) (hN : M^r*N ≤ N')
    (hlevel : 8*U' + 2*((r:ℝ)^2 * (1/(M:ℝ))^2 * D) ≤ U)
    (hη : 0 ≤ η) (hnorm : ε^2 + (r:ℝ)*(1/(M:ℝ))^2 ≤ η^2)
    (hshort : 2*(L + (r:ℝ)*D)*η^2 < 1/16)
    (hc : 0 ≤ c) (hθ : 0 < θ) (ht : 0 < τ)
    (hU : U' ≤ 1/16) (hε : η < 1)
    (hgap : (N':ℝ)^2*τ ≤ U') (hK : N' < 2^(K+1))
    (hm : 2 * ((((k+r:ℕ):ℝ)) * SqTgPenalty c τ 0) ≤ θ*m) :
    ∃ S, SqTgThin R S (K*f+m) ∧
      SqTgUsable (SqTgAdj A v) (SqTgRows u n) S f c θ τ := by
  have hlocal := SqTgLocal_tags hL hr hd hl
  have hs := SqTgShort_local hlocal hf (by positivity) hshort
  apply SqTgPrune hB hc hθ ht hU hε hgap hK hm hs
  · intro S h
    exact SqTgTiny_tags (hTiny S h) (SqTgResidual_mono hr h.1 le_rfl)
      hM hN hlevel hη hnorm
  · exact fun S h => SqTgCoercive_tags (hE S h) n v

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r f g : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S T : Finset ι}
  {a : ι → ℤ} {B : ℝ}

noncomputable def SqTgForm (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (x : E) (z : Fin r → ℝ) (i : ι) : ℝ :=
  A x (u i) + ∑ j, z j * (n j i : ℝ)

def SqTgIndependent (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (f : ℕ) : Prop :=
  ∀ T, SqTgThin S T f → ∀ (x : E) (z : Fin r → ℝ),
    (∀ i ∈ T, (∑ j, z j * (n j i : ℝ)) = A x (u i)) → ∀ j, z j = 0

def SqTgNear (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (a : ι → ℤ) (B : ℝ) : Prop :=
  ∃ (x : E) (z : Fin r → ℝ), SqTgEnergy S
    (fun i => SqTgForm A u n x z i - (a i : ℝ)) ≤ B

def SqTgRealSparse (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (a : ι → ℤ) (f : ℕ) : Prop :=
  ∃ T, SqTgThin S T f ∧ ∃ (x : E) (z : Fin r → ℝ),
    ∀ i ∈ T, (a i : ℝ) = SqTgForm A u n x z i

def SqTgClosed (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (f : ℕ) (B : ℝ) : Prop :=
  ∀ a : ι → ℤ, SqTgNear A u S n a B → ∃ (e : ι → ℤ) (x : E) (z : Fin r → ℝ),
    (S.filter fun i => e i ≠ 0).card ≤ f ∧
    ∀ i ∈ S, (a i : ℝ) - (e i : ℝ) = SqTgForm A u n x z i

lemma SqTgIndependent_mono (h : SqTgIndependent A u S n f)
    {d : ℕ} (ht : SqTgThin S T d) (hd : d + g ≤ f) : SqTgIndependent A u T n g :=
  fun U hu => h U (SqTgThin_mono (SqTgThin_trans ht hu) hd)



lemma SqTgIndependent_cons (h : SqTgIndependent A u S n f)
    (ha : ¬SqTgRealSparse A u S n a f) :
    SqTgIndependent A u S (Fin.cons a n) f := by
  intro T ht x z hz
  let w (j : Fin r) := z j.succ
  have he (i : ι) (hi : i ∈ T) :
      z 0 * (a i:ℝ) + (∑ j, w j * (n j i : ℝ)) = A x (u i) := by
    simpa [Fin.sum_univ_succ, w] using hz i hi
  have h0 : z 0 = 0 := by
    by_contra hn
    refine ha ⟨T,ht,(z 0)⁻¹ • x,fun j => -(z 0)⁻¹ * w j,fun i hi => ?_⟩
    rw [SqTgForm, map_smul, AddMonoidHom.smul_apply, smul_eq_mul, ← he i hi]
    simp only [mul_assoc, ← mul_sum]
    field_simp
    ring
  have htail : ∀ j, w j = 0 := h T ht x w fun i hi => by simpa [h0] using he i hi
  exact fun j => Fin.cases h0 (fun j => htail j) j

lemma SqTgRealSparse_shift (b : Fin r → ℤ)
    (h : SqTgRealSparse A u S n (fun i => a i - ∑ j, b j*n j i) f) :
    SqTgRealSparse A u S n a f := by
  obtain ⟨T,ht,x,z,h⟩ := h
  refine ⟨T,ht,x,fun j => z j + (b j:ℝ),fun i hi => ?_⟩
  have he := h i hi
  push_cast at he
  simp only [SqTgForm, add_mul, sum_add_distrib] at he ⊢
  linarith

lemma SqTgStable_integer (hs : SqTgStable (SqTgRows u n) S f)
    (ht : SqTgThin S T f) (x : E) (z : Fin r → ℝ)
    (h : ∀ i ∈ T, (a i : ℝ) = SqTgForm A u n x z i) :
    ∀ i ∈ S, ∃ l : ℤ, (l : ℝ) = SqTgForm A u n x z i := by
  let v : Fin r → E := fun _ => 0
  let φ := SqTgAdj A v (SqTgPair x z)
  have he (i : ι) : φ (SqTgRows u n i) = SqTgForm A u n x z i := by
    simp [φ, v, SqTgAdj_row, SqTgPair, SqTgResid, SqTgForm]
  have hz : ∀ i ∈ T, SqTgMod φ (SqTgRows u n i) = 0 := fun i hi => by
    rw [SqTgMod_apply, he, ← h i hi, SqTgInt_zero]
  intro i hi
  have h0 := SqTgStable_propagate hs ht _ hz i hi
  rw [SqTgMod_apply, he, AddCircle.coe_eq_zero_iff] at h0
  simpa only [zsmul_one] using h0

theorem SqTgStable_close (hs : SqTgStable (SqTgRows u n) S f)
    (h : ∀ a, SqTgNear A u S n a B → SqTgRealSparse A u S n a f) :
    SqTgClosed A u S n f B := by
  classical
  intro a ha
  obtain ⟨T,ht,x,z,hz⟩ := h a ha
  obtain hInt := SqTgStable_integer hs ht x z hz
  let e (i : ι) := a i - ⌊SqTgForm A u n x z i⌋
  refine ⟨e,x,z,?_,?_⟩
  · have hsub : (S.filter fun i => e i ≠ 0) ⊆ S \ T := by
      intro i hi
      obtain ⟨hi, hne⟩ := mem_filter.mp hi
      exact mem_sdiff.mpr ⟨hi, fun hT => hne (by simp [e, ← hz i hT])⟩
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset ht.1]
    exact Nat.sub_le_iff_le_add'.mpr ht.2
  · intro i hi
    obtain ⟨l,hl⟩ := hInt i hi
    simp [e, ← hl]

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r f : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S : Finset ι}
  {a : ι → ℤ} {B D D' : ℝ}

lemma SqTgInsert_identity (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (x : E) (z : Fin r → ℝ)
    (a : ι → ℤ) (b : Fin r → ℤ) (i : ι) :
    ((a i - ∑ j, b j*n j i : ℤ):ℝ) -
        A (x + ∑ j, (z j - (b j:ℝ)) • v j) (u i) =
      (∑ j, (z j - (b j:ℝ)) * SqTgResid A u n v j i)
        - (SqTgForm A u n x z i - (a i:ℝ)) := by
  rw [map_add, AddMonoidHom.add_apply, SqTgSum_eval]
  push_cast
  simp only [SqTgResid, SqTgForm, mul_sub, sub_mul, sum_sub_distrib]
  ring

lemma SqTgInsert_residual (hr : SqTgResidual A u S n v D)
    (x : E) (z : Fin r → ℝ)
    (h : SqTgEnergy S (fun i => SqTgForm A u n x z i - (a i:ℝ)) ≤ B)
    (b : Fin r → ℤ) (hb : ∀ j, |z j - (b j:ℝ)| ≤ 1) :
    SqTgEnergy S (fun i => ((a i - ∑ j, b j*n j i : ℤ):ℝ) -
      A (x + ∑ j, (z j - (b j:ℝ)) • v j) (u i)) ≤
      2*B + 2*(r:ℝ)^2*D := by
  simp_rw [SqTgInsert_identity A u n v x z a b]
  let d (i : ι) := ∑ j, (z j - (b j:ℝ)) * SqTgResid A u n v j i
  have hd : SqTgEnergy S d ≤ (r:ℝ)^2*D := by
    simpa [d] using SqTgEnergy_box S univ
      (c := fun j => z j - (b j:ℝ)) (d := SqTgResid A u n v)
      (fun j _ => hb j) (fun j _ => hr j)
  refine (SqTgEnergy_sub S d (fun i => SqTgForm A u n x z i - (a i:ℝ))).trans ?_
  linarith only [h,hd]



theorem SqTgInsert (hs : SqTgStable (SqTgRows u n) S f)
    (hi : SqTgIndependent A u S n f) (hr : SqTgResidual A u S n v D)
    (hD : D ≤ D') (hB : 2*B + 2*(r:ℝ)^2*D ≤ D') :
    SqTgClosed A u S n f B ∨
    ∃ (n' : Fin (r+1) → ι → ℤ) (v' : Fin (r+1) → E),
      SqTgIndependent A u S n' f ∧ SqTgResidual A u S n' v' D' := by
  classical
  by_cases h : ∀ a, SqTgNear A u S n a B → SqTgRealSparse A u S n a f
  · exact Or.inl (SqTgStable_close hs h)
  right
  push Not at h
  obtain ⟨a,⟨x,z,hx⟩,ha⟩ := h
  let b (j : Fin r) := ⌊z j⌋
  let a' (i : ι) := a i - ∑ j, b j*n j i
  let x' := x + ∑ j, (z j - (b j:ℝ)) • v j
  have hb (j : Fin r) : |z j - (b j:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
  have hnew := SqTgInsert_residual hr x z hx b hb
  have hne : ¬SqTgRealSparse A u S n a' f := fun h' => ha (SqTgRealSparse_shift b h')
  refine ⟨Fin.cons a' n, Fin.cons x' v, SqTgIndependent_cons hi hne, ?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    unfold SqTgResid
    simpa only [Fin.cons_zero, a', x'] using hnew.trans hB
  | succ j =>
    unfold SqTgResid
    simp only [Fin.cons_succ]
    exact (hr j).trans hD

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r f g b N M : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S : Finset ι}
  {D U : ℝ}

noncomputable def SqTgGridVec (v : Fin r → E) (p : Fin r → Fin (M+1)) : E :=
  ∑ j, ((p j).val : ℝ) • v j

def SqTgGridInt (n : Fin r → ι → ℤ) (p : Fin r → Fin (M+1)) (i : ι) : ℤ :=
  ∑ j, ((p j).val : ℤ) * n j i

noncomputable def SqTgGridErr (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (p : Fin r → Fin (M+1)) (i : ι) : ℝ :=
  (SqTgGridInt n p i : ℝ) - A (SqTgGridVec v p) (u i)

lemma SqTgGrid_energy (h : SqTgResidual A u S n v D) (p : Fin r → Fin (M+1)) :
    SqTgEnergy S (SqTgGridErr A u n v p) ≤ (r:ℝ)^2 * (M:ℝ)^2 * D := by
  have hc (j : Fin r) : |((p j).val:ℝ)| ≤ M := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Nat.lt_succ_iff.mp (p j).isLt
  have he : SqTgGridErr A u n v p =
      fun i => ∑ j, ((p j).val:ℝ)*SqTgResid A u n v j i := by
    ext i
    rw [SqTgGridErr, SqTgGridInt, SqTgGridVec, SqTgSum_eval]
    push_cast
    simp [SqTgResid, mul_sub, sum_sub_distrib]
  rw [he]
  simpa only [card_univ, Fintype.card_fin] using SqTgEnergy_box S univ
    (c := fun j => ((p j).val : ℝ)) (d := SqTgResid A u n v)
    (fun j _ => hc j) (fun j _ => h j)

lemma SqTgGrid_level (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (p : Fin r → Fin (M+1)) :
    SqTgLevel u S (SqTgMod (A (SqTgGridVec v p))) ≤
      SqTgEnergy S (SqTgGridErr A u n v p) := by
  apply sum_le_sum
  intro i _
  have he := SqTr_mod_le (SqTgGridErr A u n v p i)
  rw [SqTgGridErr, AddCircle.coe_sub, SqTgInt_zero, zero_sub, norm_neg] at he
  simpa [SqTgMod_apply, SqTgGridErr] using pow_le_pow_left₀ (norm_nonneg _) he 2


lemma SqTgGrid_unwrap {z w : ℤ} {x y t : ℝ}
    (h : (x:UnitAddCircle) - (y:UnitAddCircle) = (t:UnitAddCircle))
    (ht : |t| < 1/4) (he : |((z:ℝ)-x) - ((w:ℝ)-y)| < 1/4) :
    (z:ℝ) - (w:ℝ) = x-y-t := by
  refine sub_eq_zero.mp (SqTgMod_zero ?_ ?_)
  · rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub,
      AddCircle.coe_sub, SqTgInt_zero, SqTgInt_zero, h, sub_self, sub_self, sub_self]
  · obtain ⟨hl,hu⟩ := abs_lt.mp ht
    obtain ⟨hl',hu'⟩ := abs_lt.mp he
    rw [abs_le]
    constructor <;> linarith

lemma SqTgGrid_collision (h : SqTgIndependent A u S n f)
    (p q : Fin r → Fin (M+1))
    (x : E) (hx : ∀ i ∈ S, SqTgMod (A (SqTgGridVec v p)) (u i) -
      SqTgMod (A (SqTgGridVec v q)) (u i) = (A x (u i) : UnitAddCircle))
    (hb : (S.filter fun i => 1/4 ≤ |A x (u i)|).card ≤ b)
    (hg : (S.filter fun i => 1/4 ≤ |SqTgGridErr A u n v p i -
      SqTgGridErr A u n v q i|).card ≤ g)
    (hfg : b+g ≤ f) : p = q := by
  classical
  let F := S.filter fun i => 1/4 ≤ |A x (u i)|
  let G := S.filter fun i => 1/4 ≤ |SqTgGridErr A u n v p i - SqTgGridErr A u n v q i|
  have hcard : (F ∪ G).card ≤ f :=
    (card_union_le F G).trans ((Nat.add_le_add hb hg).trans hfg)
  have ht := SqTgThin_mono (SqTgThin_delete S (F ∪ G)) hcard
  let z (j : Fin r) : ℝ := ((p j).val:ℝ) - ((q j).val:ℝ)
  let y := SqTgGridVec v p - SqTgGridVec v q - x
  have he (i : ι) (hi : i ∈ S \ (F ∪ G)) :
      (∑ j, z j * (n j i : ℝ)) = A y (u i) := by
    obtain ⟨his, hin⟩ := mem_sdiff.mp hi
    have h1 : |A x (u i)| < 1/4 :=
      not_le.mp fun hn => hin (mem_union_left G (mem_filter.mpr ⟨his,hn⟩))
    have h2 : |SqTgGridErr A u n v p i - SqTgGridErr A u n v q i| < 1/4 :=
      not_le.mp fun hn => hin (mem_union_right F (mem_filter.mpr ⟨his,hn⟩))
    have hh := SqTgGrid_unwrap (z := SqTgGridInt n p i) (w := SqTgGridInt n q i)
      (x := A (SqTgGridVec v p) (u i)) (y := A (SqTgGridVec v q) (u i))
      (hx i his) h1 h2
    simpa [SqTgGridInt, z, y, sub_mul, sum_sub_distrib] using hh
  have hz := h _ ht y z he
  funext j
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (hz j)



theorem SqTgGrid_bound (h : SqTgIndependent A u S n f)
    (hr : SqTgResidual A u S n v D) (hc : SqTgLarge A u S N U b)
    (he : (r:ℝ)^2*(M:ℝ)^2*D ≤ U) (hg : 64*U ≤ (g:ℝ))
    (hfg : b+g ≤ f) : (M+1)^r ≤ N := by
  obtain ⟨col,hc⟩ := hc
  let χ (p : Fin r → Fin (M+1)) := SqTgMod (A (SqTgGridVec v p))
  have herr (p : Fin r → Fin (M+1)) : SqTgEnergy S (SqTgGridErr A u n v p) ≤ U :=
    (SqTgGrid_energy hr p).trans he
  have hl (p : Fin r → Fin (M+1)) : SqTgLevel u S (χ p) ≤ U :=
    (SqTgGrid_level A u S n v p).trans (herr p)
  have hinj : Function.Injective (fun p => col (χ p)) := by
    intro p q hpq
    obtain ⟨x,hx,hb⟩ := hc _ _ (hl p) (hl q) hpq
    refine SqTgGrid_collision h p q (v := v) x hx hb ?_ hfg
    apply SqTgEnergy_markov (by norm_num : (0 : ℝ) < 1/4)
    refine (SqTgEnergy_sub S _ _).trans ?_
    linarith only [hg, herr p, herr q]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hinj

end




section
open Finset


structure SqTgParams where
  budget : ℕ
  localBound : ℝ
  cutoff : ℝ
  loss : ℕ
  colors : ℕ
  tiny : ℝ
  small : ℝ
  large : ℝ
  exceptions : ℕ
  tolerance : ℝ



structure SqTgPlan where
  cap : ℕ
  grid : ℕ
  mesh : ℕ
  colors : ℕ
  tiny : ℝ
  small : ℝ
  gap : ℝ
  doublings : ℕ
  per : ℕ
  radius : ℕ → ℕ
  score : ℕ → ℝ
  removals : ℕ → ℕ
  residual : ℕ → ℝ

def SqTgCost (p : SqTgPlan) (r : ℕ) : ℕ := p.doublings * p.radius r + p.removals r

noncomputable def SqTgLocalBound (b : SqTgParams) (p : SqTgPlan) (r : ℕ) : ℝ :=
  2 * (b.localBound + (r:ℝ)*p.residual r)


structure SqTgValid (b : SqTgParams) (p : SqTgPlan) : Prop where
  cutoff : 0 ≤ b.cutoff
  base : 0 ≤ b.localBound
  total : p.cap*p.per ≤ b.budget
  per : ∀ r, r < p.cap → SqTgCost p r + p.radius r + 1 ≤ p.per
  next : ∀ r, r < p.cap → SqTgCost p (r+1) + p.radius (r+1) ≤ p.radius r
  positive : ∀ r, r < p.cap → 1 ≤ p.radius r
  residual : ∀ r, r ≤ p.cap → 0 ≤ p.residual r
  mono : ∀ r, r < p.cap → p.residual r ≤ p.residual (r+1)
  growth : ∀ r, r < p.cap →
    2*b.tolerance + 2*(r:ℝ)^2*p.residual r ≤ p.residual (r+1)
  mesh : 0 < p.mesh
  colors : ∀ r, r < p.cap → p.mesh^r*b.colors ≤ p.colors
  meshCost : ∀ r, r < p.cap →
    8*p.tiny + 2*((r:ℝ)^2 * (1/(p.mesh:ℝ))^2 * p.residual r) ≤ b.tiny
  liftCost : ∀ r, r < p.cap →
    b.small^2 + (r:ℝ)*(1/(p.mesh:ℝ))^2 ≤ p.small^2
  small : 0 ≤ p.small
  short : ∀ r, r < p.cap → SqTgLocalBound b p r*p.small^2 < 1/16
  gap : 0 < p.gap
  tiny : p.tiny ≤ 1/16
  lift : p.small < 1
  amplify : (p.colors:ℝ)^2*p.gap ≤ p.tiny
  doublings : p.colors < 2^(p.doublings+1)
  score : ∀ r, r < p.cap → 0 < p.score r
  removals : ∀ r, r < p.cap →
    2 * (((b.loss+r:ℕ):ℝ) * SqTgPenalty b.cutoff p.gap 0) ≤ p.score r * p.removals r
  grid : b.colors < (p.grid+1)^p.cap
  volume : (p.cap:ℝ)^2 * (p.grid:ℝ)^2 * p.residual p.cap ≤ b.large
  markov : 64*b.large ≤ (b.exceptions:ℝ)
  sparse : b.exceptions + b.exceptions ≤ p.radius p.cap

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S T R : Finset ι}
  {b : SqTgParams} {p : SqTgPlan}


structure SqTgInputs (b : SqTgParams) (A : E →ₗ[ℝ] (Γ →+ ℝ))
    (u : ι → Γ) (R : Finset ι) : Prop where
  gram : SqTgLocal (SqTgEval A u) R b.budget b.localBound
  spectral : ∀ S, SqTgThin R S b.budget →
    SqTgCoercive (SqTgEval A u) S b.cutoff b.loss
  tiny : ∀ S, SqTgThin R S b.budget → SqTgTiny A u S b.colors b.tiny b.small
  large : ∀ S, SqTgThin R S b.budget → SqTgLarge A u S b.colors b.large b.exceptions

lemma SqTgValid_reserve (h : SqTgValid b p) (hr : r < p.cap) :
    r*p.per+p.per ≤ b.budget := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right _ hr).trans h.total

lemma SqTgValid_radius (h : SqTgValid b p) (hr : r < p.cap) :
    p.radius r ≤ b.budget := by
  have := h.per r hr
  have := SqTgValid_reserve h hr
  omega

theorem SqTgPlan_prune [FiniteDimensional ℝ E] (h : SqTgValid b p)
    (hi : SqTgInputs b A u R) (hr : r < p.cap)
    (hs : SqTgThin R S (r*p.per)) (hd : SqTgResidual A u S n v (p.residual r)) :
    ∃ T, SqTgThin S T (SqTgCost p r) ∧
      SqTgUsable (SqTgAdj A v) (SqTgRows u n) T (p.radius r) b.cutoff (p.score r) p.gap := by
  have hsub (T : Finset ι) (ht : SqTgThin S T p.per) : SqTgThin R T b.budget :=
    SqTgThin_mono (SqTgThin_trans hs ht) (SqTgValid_reserve h hr)
  exact SqTgPrune_tags hd
    (fun T ht => hi.tiny T (hsub T ht)) (fun T ht => hi.spectral T (hsub T ht))
    (SqTgLocal_mono hi.gram hs.1 (SqTgValid_radius h hr))
    (h.per r hr) (h.positive r hr) (h.residual r hr.le) h.base h.mesh (h.colors r hr)
    (h.meshCost r hr) h.small (h.liftCost r hr) (h.short r hr) h.cutoff (h.score r hr)
    h.gap h.tiny h.lift h.amplify h.doublings (h.removals r hr)

theorem SqTgPlan_collision (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    {n : Fin p.cap → ι → ℤ} {v : Fin p.cap → E}
    (hs : SqTgThin R S (p.cap*p.per))
    (hd : SqTgResidual A u S n v (p.residual p.cap))
    (hind : SqTgIndependent A u S n (p.radius p.cap)) : False :=
  h.grid.not_ge (SqTgGrid_bound hind hd (hi.large S (SqTgThin_mono hs h.total))
    h.volume h.markov h.sparse)

end



section
open Finset
variable {a d j q : ℕ}

def SqTgExponent (d j : ℕ) : ℕ := 400*(d+1) + 10*(d-j)
def SqTgRad (a d j : ℕ) : ℕ := a^SqTgExponent d j
def SqTgPer (a d : ℕ) : ℕ := a^(600*(d+1))
def SqTgGridMax (a d : ℕ) : ℕ := a^(40*(d+1))
def SqTgColorExp (d C : ℕ) : ℕ := 120*d+C
def SqTgGapExp (d C : ℕ) : ℕ := 300+2*SqTgColorExp d C
noncomputable def SqTgGrowth (d : ℕ) : ℝ := 2+2*(d:ℝ)^2

noncomputable def SqTgSchedule (b : SqTgParams) (t a d C : ℕ) : SqTgPlan where
  cap := d
  grid := SqTgGridMax a d
  mesh := t^120
  colors := t^(SqTgColorExp d C)
  tiny := 1/(t:ℝ)^300
  small := 1/(t:ℝ)^10
  gap := 1/(t:ℝ)^(SqTgGapExp d C)
  doublings := a
  per := SqTgPer a d
  radius := SqTgRad a d
  score j := 1 / ((a:ℝ) * SqTgRad a d j)
  removals j := a^3 * SqTgRad a d j
  residual j := SqTgGrowth d ^ j * b.tolerance

lemma SqTgRad_pos (ha : 0 < a) (d j : ℕ) : 1 ≤ SqTgRad a d j :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ha.ne')

lemma SqTgRad_lo (ha : 0 < a) (d j : ℕ) : a^(400*(d+1)) ≤ SqTgRad a d j :=
  Nat.pow_le_pow_right ha (Nat.le_add_right _ _)

lemma SqTgRad_hi (ha : 0 < a) (d j : ℕ) : SqTgRad a d j ≤ a^(410*(d+1)) :=
  Nat.pow_le_pow_right ha (by unfold SqTgExponent; omega)

lemma SqTgCost_bound (ha : 4 ≤ a) {f : ℕ} (hf : 1 ≤ f) :
    a*f + a^3*f + f + 1 ≤ a^4*f := by
  have ha' : 0 < a := by omega
  have h1 := Nat.pow_le_pow_right ha' (by decide : 1 ≤ 3)
  rw [pow_one] at h1
  have h2 := Nat.mul_le_mul_right f h1
  have h3 := Nat.mul_le_mul_right f (show 1 ≤ a^3 from one_le_pow₀ (by omega))
  have h4 := Nat.mul_le_mul_right (a^3*f) ha
  rw [show a^4*f = a*(a^3*f) by ring]
  omega

lemma SqTgPer_ok (ha : 4 ≤ a) (d j : ℕ) :
    a * SqTgRad a d j + a^3 * SqTgRad a d j + SqTgRad a d j + 1 ≤ SqTgPer a d := by
  have ha' : 0 < a := by omega
  refine (SqTgCost_bound ha (SqTgRad_pos ha' d j)).trans ?_
  unfold SqTgRad SqTgPer
  rw [← pow_add]
  exact Nat.pow_le_pow_right ha' (by unfold SqTgExponent; omega)

lemma SqTgNext_ok (ha : 4 ≤ a) (hj : j < d) :
    a * SqTgRad a d (j+1) + a^3 * SqTgRad a d (j+1) + SqTgRad a d (j+1) ≤
      SqTgRad a d j := by
  have ha' : 0 < a := by omega
  refine (Nat.le_succ _).trans ((SqTgCost_bound ha (SqTgRad_pos ha' d (j+1))).trans ?_)
  unfold SqTgRad
  rw [← pow_add]
  exact Nat.pow_le_pow_right ha' (by unfold SqTgExponent; omega)

lemma SqTgTotal_ok (ha : 0 < a) (hd : d ≤ a) :
    d * SqTgPer a d ≤ a^(601*(d+1)) := by
  refine (Nat.mul_le_mul_right _ hd).trans ?_
  rw [SqTgPer, ← pow_succ']
  exact Nat.pow_le_pow_right ha (by omega)

lemma SqTgTotal_small (ha : 0 < a) (hd : d ≤ a) :
    a * (d * SqTgPer a d) ≤ a^(1000*(d+1)) := by
  refine (Nat.mul_le_mul_left _ (SqTgTotal_ok ha hd)).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right ha (by omega)

lemma SqTgRad_range (ha : 0 < a)
    (hq : a^(10000*(d+1)) ≤ q) (hq' : q ≤ a^(11000*(d+1))) (j : ℕ) :
    q ≤ SqTgRad a d j ^ 30 ∧ SqTgRad a d j ^ 13 ≤ q := by
  constructor
  · refine hq'.trans ?_
    unfold SqTgRad
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by unfold SqTgExponent; omega)
  · refine le_trans ?_ hq
    unfold SqTgRad
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha (by unfold SqTgExponent; omega)

lemma SqTgGrowth_ge (d : ℕ) : 1 ≤ SqTgGrowth d := by
  unfold SqTgGrowth
  linarith [sq_nonneg (d:ℝ)]

lemma SqTgGrowth_step {B : ℝ} (hB : 0 ≤ B) (hj : j < d) :
    2*B + 2*(j:ℝ)^2*(SqTgGrowth d ^ j * B) ≤ SqTgGrowth d ^ (j+1)*B := by
  have hg := one_le_pow₀ (SqTgGrowth_ge d) (n := j)
  have hb : B ≤ SqTgGrowth d ^ j * B := le_mul_of_one_le_left hB hg
  have hp := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_le.mpr hj.le) 2)
    (hB.trans hb)
  rw [pow_succ (SqTgGrowth d) j, show SqTgGrowth d ^ j * SqTgGrowth d * B =
    2 * (SqTgGrowth d ^ j * B) + 2*(d:ℝ)^2*(SqTgGrowth d ^ j * B) by
      unfold SqTgGrowth; ring]
  linarith only [hb,hp]

end



section
open Finset
variable {x r D c z : ℝ} {a d t C j : ℕ}

lemma SqTgPower_le (hx : 100 ≤ x) {n : ℕ} (hn : 1 ≤ n) : 100 ≤ x^n := by
  have hh : 1 ≤ x := by linarith
  exact hx.trans (by simpa using pow_le_pow_right₀ hh hn)

lemma SqTgTiny_cost (hx : 100 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ x) (hD : D ≤ x) :
    8*(1/x^300) + 2*(r^2*(1/x^120)^2 * D) ≤ 1/x^100 := by
  have hp : 0 < x := by linarith
  have h1 : 8*(1/x^300) ≤ 1/x^100/2 := by
    have hl := SqTgPower_le hx (n := 200) (by decide)
    field_simp
    linarith
  have h2 : 2*(x^2*(1/x^120)^2 * x) ≤ 1/x^100/2 := by
    have hl := SqTgPower_le hx (n := 137) (by decide)
    field_simp
    linarith
  have h3 : 2*(r^2*(1/x^120)^2 * D) ≤ 2*(x^2*(1/x^120)^2 * x) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hr hr' _) (sq_nonneg _)) hp.le)
  linarith only [h1,h2,h3]

lemma SqTgLift_cost (hx : 100 ≤ x) (hr : r ≤ x) (hz : 0 ≤ z) (hz' : z ≤ 1/x^20) :
    z^2 + r*(1/x^120)^2 ≤ (1/x^10)^2 := by
  have hp : 0 < x := by linarith
  have h1 : (1/x^20)^2 ≤ (1/x^10)^2/2 := by
    have hl := SqTgPower_le hx (n := 20) (by decide)
    field_simp
    linarith
  have h2 : x*(1/x^120)^2 ≤ (1/x^10)^2/2 := by
    have hl := SqTgPower_le hx (n := 219) (by decide)
    field_simp
    linarith
  linarith only [h1,h2,pow_le_pow_left₀ hz hz' 2,
    mul_le_mul_of_nonneg_right hr (sq_nonneg (1/x^120))]

lemma SqTgShort_cost (hx : 100 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ x)
    (hD : D ≤ x) (hc : c ≤ x) :
    2*(c + r*D)*(1/x^10)^2 < 1/16 := by
  have hp : 0 < x := by linarith
  have hrD : r*D ≤ x^2 :=
    (mul_le_mul_of_nonneg_left hD hr).trans (by rw [pow_two]; gcongr)
  have he : 2*(c+r*D) ≤ 4*x^2 := by nlinarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (sq_nonneg _)) ?_
  have hl := SqTgPower_le hx (n := 18) (by decide)
  field_simp
  linarith

lemma SqTgGap_cost (ht : 0 < t) (d C : ℕ) :
    ((t^(SqTgColorExp d C) : ℕ):ℝ)^2 * (1/(t:ℝ)^(SqTgGapExp d C)) = 1/(t:ℝ)^300 := by
  have hp : 0 < (t:ℝ) := by positivity
  rw [Nat.cast_pow, SqTgGapExp, pow_add, mul_comm 2, pow_mul]
  field_simp

lemma SqTgColors_cost {N : ℕ} (ht : 0 < t) (hc : N ≤ t^C) (hj : j ≤ d) :
    (t^120)^j*N ≤ t^(SqTgColorExp d C) := by
  rw [SqTgColorExp, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hj) hc

lemma SqTgDoubling_cost (ht : 0 < t) {P : ℕ}
    (h : 2*((P:ℝ)*Real.log t) ≤ a) : t^P < (2:ℕ)^(a+1) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hh : (P:ℝ)*Real.log t < ((a+1:ℕ):ℝ)*Real.log 2 := by
    push_cast
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)]
  have he : (t:ℝ)^P < (2:ℝ)^(a+1) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact hh
  exact_mod_cast he

lemma SqTgPenalty_cost (hx : 100 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ x) (P : ℕ) :
    SqTgPenalty c (1/x^P) 0 ≤ ((P:ℝ)+2) * Real.log x := by
  have hp : 0 < x := by linarith
  have hP : 1 ≤ x^P := one_le_pow₀ (by linarith)
  have h1 : c + 1/x^P ≤ x^2 := by
    have hle : 1 / x^P ≤ 1 := (div_le_one (by positivity)).mpr hP
    nlinarith
  have hh := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at hh
  rw [SqTgPenalty, min_eq_right hc, zero_add, one_div, Real.log_inv, Real.log_pow]
  rw [one_div] at hh
  push_cast at hh
  linarith only [hh]

lemma SqTgRemovals_cost (ha : 0 < a) (d j : ℕ) :
    (1 / ((a:ℝ)*SqTgRad a d j)) * ((a^3 * SqTgRad a d j : ℕ):ℝ) = (a:ℝ)^2 := by
  have hf : 0 < SqTgRad a d j := SqTgRad_pos ha d j
  push_cast
  field_simp

end



section
open Finset
variable {a d t C j : ℕ} {b : SqTgParams}

structure SqTgScaleInput (b : SqTgParams) (t a d C : ℕ) : Prop where
  scale : 10000 ≤ a
  order : a ≤ t
  cap : d ≤ a
  budget : a^(1000*(d+1)) ≤ b.budget
  gram : 0 ≤ b.localBound
  gramUpper : b.localBound ≤ t
  cutoff : 0 ≤ b.cutoff
  cutoffUpper : b.cutoff ≤ t
  colors : b.colors ≤ t^C
  tiny : 1/(t:ℝ)^100 ≤ b.tiny
  small : 0 ≤ b.small
  lift : b.small ≤ 1/(t:ℝ)^20
  cells : 0 ≤ b.tolerance
  residual : SqTgGrowth d ^ d * b.tolerance ≤ a
  poly : 2*((SqTgColorExp d C:ℝ)*Real.log t) ≤ a
  polylog : 2*((((b.loss + d:ℕ):ℝ))*(((SqTgGapExp d C:ℝ)+2)*Real.log t)) ≤ (a:ℝ)^2
  grid : b.colors < (SqTgGridMax a d+1)^d
  large : (a:ℝ)^(120*(d+1)) ≤ b.large
  largeUpper : b.large ≤ (a:ℝ)^(140*(d+1))
  exceptions : a^(150*(d+1)) ≤ b.exceptions
  exceptionsUpper : b.exceptions ≤ a^(200*(d+1))

lemma SqTgScale_residual (h : SqTgScaleInput b t a d C) (hj : j ≤ d) :
    SqTgGrowth d ^ j * b.tolerance ≤ a :=
  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (SqTgGrowth_ge d) hj) h.cells).trans
    h.residual

lemma SqTgScale_residual_nonneg (h : SqTgScaleInput b t a d C) (j : ℕ) :
    0 ≤ SqTgGrowth d ^ j * b.tolerance :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (SqTgGrowth_ge d)) _) h.cells

lemma SqTgScale_volume (h : SqTgScaleInput b t a d C) :
    (d:ℝ)^2 * (SqTgGridMax a d:ℝ)^2 * (SqTgGrowth d ^ d * b.tolerance) ≤ b.large := by
  have ha := h.scale
  have hp : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hd : (d:ℝ) ≤ a := Nat.cast_le.mpr h.cap
  refine le_trans ?_ h.large
  calc
    _ ≤ (a:ℝ)^2 * (SqTgGridMax a d:ℝ)^2 * a := by
      exact (mul_le_mul_of_nonneg_left h.residual (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hd _) (by positivity)) (by positivity))
    _ ≤ _ := by
      rw [SqTgGridMax, Nat.cast_pow, ← pow_mul, ← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ hp (by omega)

lemma SqTgScale_markov (h : SqTgScaleInput b t a d C) :
    64*b.large ≤ b.exceptions := by
  have ha := h.scale
  have hp : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  refine (mul_le_mul_of_nonneg_left h.largeUpper (by norm_num : (0:ℝ) ≤ 64)).trans ?_
  have h64 : (64:ℝ) ≤ a := by exact_mod_cast (show 64 ≤ a by omega)
  refine (mul_le_mul_of_nonneg_right h64 (by positivity)).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ hp (show 140*(d+1)+1 ≤ 150*(d+1) by omega)).trans
    (by exact_mod_cast h.exceptions)

lemma SqTgScale_sparse (h : SqTgScaleInput b t a d C) :
    b.exceptions + b.exceptions ≤ SqTgRad a d d := by
  have ha := h.scale
  have ha' : 0 < a := by omega
  rw [← two_mul]
  refine (Nat.mul_le_mul (show 2 ≤ a by omega) h.exceptionsUpper).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right ha' (show 200*(d+1)+1 ≤ 400*(d+1) by omega)).trans
    (SqTgRad_lo ha' d d)

lemma SqTgScale_removals (h : SqTgScaleInput b t a d C) (hj : j ≤ d) :
    2 * ((((b.loss+j:ℕ):ℝ)) * SqTgPenalty b.cutoff (1/(t:ℝ)^(SqTgGapExp d C)) 0) ≤
      (1 / ((a:ℝ)*SqTgRad a d j)) * ((a^3 * SqTgRad a d j : ℕ):ℝ) := by
  have ha := h.scale
  have hat := h.order
  have ht : (100:ℝ) ≤ t := by exact_mod_cast (show 100 ≤ t by omega)
  have hp : 0 < (t:ℝ) := by linarith
  rw [SqTgRemovals_cost (by omega)]
  refine le_trans ?_ h.polylog
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul (by exact_mod_cast Nat.add_le_add_left hj b.loss)
    (SqTgPenalty_cost ht h.cutoff h.cutoffUpper _)
    (SqTgPenalty_nonneg h.cutoff (by positivity) le_rfl) (by positivity)

theorem SqTgSchedule_valid (h : SqTgScaleInput b t a d C) :
    SqTgValid b (SqTgSchedule b t a d C) := by
  have h1 := h.scale
  have h2 := h.order
  have h3 := h.cap
  have ha : 0 < a := by omega
  have ht : 0 < t := by omega
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast (show 100 ≤ t by omega)
  have hjt (j : ℕ) (hj : j < d) : (j:ℝ) ≤ t := by exact_mod_cast (show j ≤ t by omega)
  have hd (j : ℕ) (hj : j < d) : SqTgGrowth d ^ j * b.tolerance ≤ t :=
    (SqTgScale_residual h hj.le).trans (Nat.cast_le.mpr h.order)
  refine ⟨h.cutoff,h.gram,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    h.grid,SqTgScale_volume h,SqTgScale_markov h,SqTgScale_sparse h⟩
  · exact (SqTgTotal_ok ha h.cap).trans
      ((Nat.pow_le_pow_right ha (by omega)).trans h.budget)
  · exact fun j _ => SqTgPer_ok (show 4 ≤ a by omega) d j
  · exact fun _ hj => SqTgNext_ok (show 4 ≤ a by omega) hj
  · exact fun j _ => SqTgRad_pos ha d j
  · exact fun j _ => SqTgScale_residual_nonneg h j
  · intro j _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (SqTgGrowth_ge d) (Nat.le_succ j))
      h.cells
  · exact fun _ hj => SqTgGrowth_step h.cells hj
  · exact pow_pos ht 120
  · exact fun j hj => SqTgColors_cost ht h.colors hj.le
  · intro j hj
    dsimp only [SqTgSchedule]
    rw [Nat.cast_pow]
    exact (SqTgTiny_cost ht' (Nat.cast_nonneg _) (hjt j hj) (hd j hj)).trans h.tiny
  · intro j hj
    dsimp only [SqTgSchedule]
    rw [Nat.cast_pow]
    exact SqTgLift_cost ht' (hjt j hj) h.small h.lift
  · dsimp [SqTgSchedule]
    positivity
  · exact fun j hj => SqTgShort_cost ht' (Nat.cast_nonneg _) (hjt j hj) (hd j hj) h.gramUpper
  · dsimp [SqTgSchedule]
    positivity
  · exact (div_le_div_of_nonneg_left one_pos.le (by norm_num)
      (by linarith [SqTgPower_le ht' (n := 300) (by decide)] : (16:ℝ) ≤ (t:ℝ)^300))
  · exact (div_lt_one (by positivity : 0 < (t:ℝ)^10)).mpr
      (by linarith [SqTgPower_le ht' (n := 10) (by decide)])
  · exact (SqTgGap_cost ht d C).le
  · exact SqTgDoubling_cost ht h.poly
  · intro j _
    have hf : 0 < SqTgRad a d j := SqTgRad_pos ha d j
    dsimp only [SqTgSchedule]
    positivity
  · exact fun j hj => SqTgScale_removals h hj.le

end



section
variable {α : ℝ} {a d t C j k q : ℕ}

noncomputable def SqTgExp (α : ℝ) (d : ℕ) : ℝ := α / ((10100*(d+1):ℕ):ℝ)
noncomputable def SqTgScale (α : ℝ) (d t : ℕ) : ℕ := ⌊(t:ℝ)^SqTgExp α d⌋₊
noncomputable def SqTgQ (α : ℝ) (t : ℕ) : ℕ := ⌊(t:ℝ)^α⌋₊

lemma SqTgExp_pos (hα : 0 < α) (d : ℕ) : 0 < SqTgExp α d := by
  unfold SqTgExp
  positivity

lemma SqTgScale_eq (α : ℝ) (d t : ℕ) :
    (t:ℝ)^α = ((t:ℝ)^SqTgExp α d)^(10100*(d+1):ℕ) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), SqTgExp, div_mul_cancel₀ _ (by positivity)]

lemma SqTgScale_double (ha : 10000 ≤ a) (d : ℕ) :
    (2*a)^(10100*(d+1)) ≤ a^(11000*(d+1)) := by
  have hh : 2^(10100*(d+1)) ≤ a^(900*(d+1)) := by
    refine le_trans ?_ (Nat.pow_le_pow_left (show 2^12 ≤ a by omega) (900*(d+1)))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_pow]
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [← pow_add, show 900*(d+1)+10100*(d+1) = 11000*(d+1) by omega]

lemma SqTgScale_bounds (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgScale α d t)^(10000*(d+1)) ≤ SqTgQ α t ∧
    (SqTgQ α t:ℝ) ≤ (t:ℝ)^α ∧
    (t:ℝ)^α ≤ (SqTgScale α d t:ℝ)^(11000*(d+1)) := by
  have hp : 0 < SqTgScale α d t := by omega
  have ht := Nat.floor_le (show 0 ≤ (t:ℝ)^SqTgExp α d by positivity)
  have ht' := Nat.lt_floor_add_one ((t:ℝ)^SqTgExp α d)
  change (SqTgScale α d t:ℝ) ≤ _ at ht
  change _ < (SqTgScale α d t:ℝ) + 1 at ht'
  refine ⟨?_, Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.pow_le_pow_right hp
      (show 10000*(d+1) ≤ 10100*(d+1) by omega)).trans (Nat.le_floor ?_)
    rw [Nat.cast_pow, SqTgScale_eq α d t]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ht _
  · rw [SqTgScale_eq α d t]
    have h1 : (1:ℝ) ≤ SqTgScale α d t := by exact_mod_cast hp
    have hu : (t:ℝ)^SqTgExp α d ≤ 2*SqTgScale α d t := by linarith
    refine (pow_le_pow_left₀ (by positivity) hu _).trans ?_
    exact_mod_cast SqTgScale_double ha d

lemma SqTgQ_le (hα : α ≤ 1) (ht : 1 ≤ t) : SqTgQ α t ≤ t := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h := Real.rpow_le_rpow_of_exponent_le ht' hα
  rw [Real.rpow_one] at h
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity : 0 ≤ (t:ℝ)^α)).trans h)

lemma SqTgScale_le (hα : α ≤ 1) (ht : 1 ≤ t) (ha : 10000 ≤ SqTgScale α d t) :
    SqTgScale α d t ≤ t := by
  obtain ⟨hq,_,_⟩ := SqTgScale_bounds ha
  have hp : 0 < SqTgScale α d t := by omega
  have hpow := Nat.pow_le_pow_right hp (show 1 ≤ 10000*(d+1) by omega)
  rw [pow_one] at hpow
  exact hpow.trans (hq.trans (SqTgQ_le hα ht))

lemma SqTgCap_exists (hα : 0 < α) (C : ℕ) :
    ∃ d : ℕ, (11000:ℝ)*C < 40*α*d := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((11000:ℝ)*C/(40*α))
  exact ⟨d,(div_lt_iff₀' (by positivity)).mp hd⟩

set_option maxRecDepth 16384 in
lemma SqTgGrid_size (ht : 1 < t) (hd : (11000:ℝ)*C < 40*α*d)
    (hu : (t:ℝ)^α ≤ (a:ℝ)^(11000*(d+1))) :
    t^C < (SqTgGridMax a d+1)^d := by
  have ht' : (1:ℝ) < t := by exact_mod_cast ht
  have h : (C:ℝ)*((11000*(d+1):ℕ):ℝ) < α*((40*(d+1)*d:ℕ):ℝ) := by
    push_cast
    linarith only [mul_lt_mul_of_pos_right hd (show 0 < (d:ℝ)+1 by positivity)]
  have aux (m j : ℕ) (hx : (C:ℝ)*m < α*((j*d:ℕ):ℝ)) (hy : (t:ℝ)^α ≤ (a:ℝ)^m) :
      (t^C)^m < ((a^j)^d)^m := by
    have he := Real.rpow_lt_rpow_of_exponent_lt ht' hx
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg t), Real.rpow_natCast,
      Real.rpow_mul_natCast (Nat.cast_nonneg t)] at he
    have hl := he.trans_le (pow_le_pow_left₀ (by positivity) hy _)
    rw [← pow_mul (a:ℝ), mul_comm m, pow_mul (a:ℝ) (j*d), pow_mul (a:ℝ) j d] at hl
    exact Nat.cast_lt (α := ℝ) |>.mp (by simp only [Nat.cast_pow]; exact hl)
  have hl' := aux (11000*(d+1)) (40*(d+1)) h hu
  by_contra! hle
  exact hl'.not_ge (Nat.pow_le_pow_left
    ((Nat.pow_le_pow_left (Nat.le_succ _) d).trans hle) _)

lemma SqTgRoot_lower (hk : k ≠ 0) (h : a^(j*k) ≤ q) :
    (a:ℝ)^j ≤ (q:ℝ)^((k:ℝ)⁻¹) := by
  by_contra! hh
  have hh' := pow_lt_pow_left₀ hh (by positivity) hk
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk, ← pow_mul] at hh'
  exact hh'.not_ge (by exact_mod_cast h)

lemma SqTgRoot_upper (hk : k ≠ 0) (h : q ≤ a^(j*k)) :
    (q:ℝ)^((k:ℝ)⁻¹) ≤ (a:ℝ)^j := by
  by_contra! hh
  have hh' := pow_lt_pow_left₀ hh (by positivity) hk
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hk, ← pow_mul] at hh'
  exact hh'.not_ge (by exact_mod_cast h)

lemma SqTgScale_roots (ha : 0 < a) (hl : a^(10000*(d+1)) ≤ q)
    (hu : q ≤ a^(11000*(d+1))) :
    a^(1000*(d+1)) ≤ ⌊(q:ℝ)^(1/10:ℝ)⌋₊ ∧
    (a:ℝ)^(120*(d+1)) ≤ (q:ℝ)^(1/80:ℝ) ∧
    (q:ℝ)^(1/80:ℝ) ≤ (a:ℝ)^(140*(d+1)) ∧
    a^(150*(d+1)) ≤ ⌊(q:ℝ)^(1/60:ℝ)⌋₊ ∧
    ⌊(q:ℝ)^(1/60:ℝ)⌋₊ ≤ a^(200*(d+1)) := by
  have h1 := SqTgRoot_lower (k := 10) (j := 1000*(d+1)) (by decide)
    ((Nat.pow_le_pow_right ha (by omega)).trans hl)
  have h2 := SqTgRoot_lower (k := 80) (j := 120*(d+1)) (by decide)
    ((Nat.pow_le_pow_right ha (by omega)).trans hl)
  have h3 := SqTgRoot_upper (k := 80) (j := 140*(d+1)) (by decide)
    (hu.trans (Nat.pow_le_pow_right ha (by omega)))
  have h4 := SqTgRoot_lower (k := 60) (j := 150*(d+1)) (by decide)
    ((Nat.pow_le_pow_right ha (by omega)).trans hl)
  have h5 := SqTgRoot_upper (k := 60) (j := 200*(d+1)) (by decide)
    (hu.trans (Nat.pow_le_pow_right ha (by omega)))
  norm_num only [Nat.cast_ofNat, one_div] at h1 h2 h3 h4 h5 ⊢
  refine ⟨Nat.le_floor ?_,h2,h3,Nat.le_floor ?_,(Nat.cast_le (α := ℝ)).mp ?_⟩
  · rw [Nat.cast_pow]
    exact h1
  · rw [Nat.cast_pow]
    exact h4
  · rw [Nat.cast_pow]
    exact (Nat.floor_le (by positivity)).trans h5

end




section
open Filter
variable {α K : ℝ} {a d t C z : ℕ} {b : SqTgParams}

lemma SqTgScale_tendsto (hα : 0 < α) (d : ℕ) :
    Tendsto (SqTgScale α d) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h := (tendsto_rpow_atTop (SqTgExp_pos hα d)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop n] with t ht
  exact Nat.le_floor ht

lemma SqTgScale_real (hα : 0 < α) (d : ℕ) :
    Tendsto (fun t => (SqTgScale α d t:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (SqTgScale_tendsto hα d)

lemma SqTgScale_polylog (hα : 0 < α) (d : ℕ) (K : ℝ) (z : ℕ) :
    ∀ᶠ t : ℕ in atTop, K*(Real.log (t:ℝ))^z ≤ (SqTgScale α d t:ℝ) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (z:ℝ) (SqTgExp_pos hα d)).const_mul_left K).def
    (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh,
    (SqTgScale_real hα d).eventually_ge_atTop 1] with t ht ha
  change ‖K * (Real.log (t:ℝ))^(z:ℝ)‖ ≤ 1/2 * ‖(t:ℝ)^SqTgExp α d‖ at ht
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at ht
  have hfloor := Nat.lt_floor_add_one ((t:ℝ)^SqTgExp α d)
  change _ < (SqTgScale α d t:ℝ)+1 at hfloor
  exact (le_abs_self _).trans (ht.trans (by linarith))



structure SqTgCampaign (b : SqTgParams) (α K : ℝ) (C z t : ℕ) : Prop where
  budget : ⌊(SqTgQ α t:ℝ)^(1/10:ℝ)⌋₊ ≤ b.budget
  gram : 0 ≤ b.localBound
  gramUpper : b.localBound ≤ t
  cutoff : 0 ≤ b.cutoff
  cutoffUpper : b.cutoff ≤ t
  loss : (b.loss:ℝ) ≤ K*Real.log t
  colors : b.colors ≤ t^C
  tiny : 1/(t:ℝ)^100 ≤ b.tiny
  small : 0 ≤ b.small
  lift : b.small ≤ 1/(t:ℝ)^20
  cells : 0 ≤ b.tolerance
  tolerance : b.tolerance ≤ K*(Real.log t)^z
  large : b.large = (SqTgQ α t:ℝ)^(1/80:ℝ)
  exceptions : b.exceptions = ⌊(SqTgQ α t:ℝ)^(1/60:ℝ)⌋₊

lemma SqTgScale_loss (h : SqTgCampaign b α K C z t) (ha : 1 ≤ a)
    (ht : 1 ≤ Real.log t)
    (hpoly : (2*(K+d)*((SqTgGapExp d C:ℝ)+2))*(Real.log t)^2 ≤ a) :
    2*((((b.loss + d:ℕ):ℝ))*(((SqTgGapExp d C:ℝ)+2)*Real.log t)) ≤ (a:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl : 0 ≤ Real.log t := by linarith
  have hk : (b.loss + d:ℕ) ≤ (K+d)*Real.log t := by
    push_cast
    linarith [h.loss, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk
    (show 0 ≤ ((SqTgGapExp d C:ℝ)+2)*Real.log t by positivity)) (by norm_num :
      (0:ℝ) ≤ 2)).trans ?_
  rw [show 2*((K+d)*Real.log t * (((SqTgGapExp d C:ℝ)+2)*Real.log t)) =
      (2*(K+d)*((SqTgGapExp d C:ℝ)+2))*(Real.log t)^2 by ring]
  exact hpoly.trans (by nlinarith)

set_option maxRecDepth 16384 in
theorem SqTgScale_eventually (hα : 0 < α) (hα' : α ≤ 1) (K : ℝ)
    (z : ℕ) (hd : (11000:ℝ)*C < 40*α*d) :
    ∀ᶠ t : ℕ in atTop, ∀ b : SqTgParams, SqTgCampaign b α K C z t →
      SqTgScaleInput b t (SqTgScale α d t) d C := by
  have htend := SqTgScale_tendsto hα d
  filter_upwards [eventually_gt_atTop (1:ℕ), htend.eventually_ge_atTop 10000,
    htend.eventually_ge_atTop d,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    SqTgScale_polylog hα d (SqTgGrowth d ^ d*K) z,
    SqTgScale_polylog hα d (2*SqTgColorExp d C) 1,
    SqTgScale_polylog hα d (2*(K+d)*((SqTgGapExp d C:ℝ)+2)) 2]
    with t ht ha hcap hlog htol hpoly hpolylog
  intro b h
  have hp : 0 < SqTgScale α d t := by omega
  obtain ⟨hl,hu,hu'⟩ := SqTgScale_bounds ha
  have hq : SqTgQ α t ≤ (SqTgScale α d t)^(11000*(d+1)) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact hu.trans hu')
  obtain ⟨hb,hL,hL',he,he'⟩ := SqTgScale_roots hp hl hq
  rw [← h.large] at hL hL'
  rw [← h.exceptions] at he he'
  refine ⟨ha,SqTgScale_le hα' ht.le ha,hcap,hb.trans h.budget,h.gram,h.gramUpper,
    h.cutoff,h.cutoffUpper,h.colors,h.tiny,h.small,h.lift,h.cells,?_,?_,
    SqTgScale_loss h hp hlog hpolylog,h.colors.trans_lt (SqTgGrid_size ht hd hu'),
    hL,hL',he,he'⟩
  · have hg := zero_le_one.trans (SqTgGrowth_ge d)
    refine (mul_le_mul_of_nonneg_left h.tolerance (pow_nonneg hg d)).trans ?_
    rw [← mul_assoc]
    exact htol
  · rw [← mul_assoc, ← pow_one (Real.log (t:ℝ))]
    exact hpoly

theorem SqTgSchedule_eventually (hα : 0 < α) (hα' : α ≤ 1)
    (K : ℝ) (C z : ℕ) :
    ∃ d : ℕ, ∀ᶠ t : ℕ in atTop, ∀ b : SqTgParams, SqTgCampaign b α K C z t →
      SqTgValid b (SqTgSchedule b t (SqTgScale α d t) d C) := by
  obtain ⟨d,hd⟩ := SqTgCap_exists hα C
  refine ⟨d,?_⟩
  filter_upwards [SqTgScale_eventually hα hα' K z hd] with t ht
  exact fun b h => SqTgSchedule_valid (ht b h)

end
