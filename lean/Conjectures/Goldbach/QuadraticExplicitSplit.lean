import Mathlib

private lemma my_isUnit_of_mul_eq_one {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  isUnit_iff_exists_inv.mpr ⟨b, h⟩

private lemma poly_isUnit_of_natDegree_zero {R : Type*} [CommRing R] {u v : Polynomial R}
    (h0 : u.natDegree = 0) (hlc : u.leadingCoeff * v.leadingCoeff = 1) : IsUnit u := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
  have huc : u.coeff 0 = u.leadingCoeff := by simp [Polynomial.leadingCoeff, h0]
  rw [huc]
  exact (my_isUnit_of_mul_eq_one u.leadingCoeff v.leadingCoeff hlc).map Polynomial.C

private lemma int_isSquare_of_mul_sq_eq_sq {d a b : ℤ} (hb : b ≠ 0) (h : d * b ^ 2 = a ^ 2) :
    IsSquare d := by
  set g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right a hb
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  rcases hga with ⟨a', ha'⟩
  rcases hgb with ⟨b', hb'⟩
  have hcop : Nat.Coprime a'.natAbs b'.natAbs := by
    have h1 : Int.gcd ((g : ℤ) * a') ((g : ℤ) * b') = g * Int.gcd a' b' := by
      simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]
    rw [← ha', ← hb'] at h1
    have h2 : g * 1 = g * Int.gcd a' b' := by simpa [g] using h1
    exact (Nat.mul_left_cancel hg_pos h2).symm
  have hred : d * b' ^ 2 = a' ^ 2 := by
    have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos))
    apply mul_left_cancel₀ hg2
    calc
      (g : ℤ) ^ 2 * (d * b' ^ 2) = d * ((g : ℤ) * b') ^ 2 := by ring
      _ = d * b ^ 2 := by rw [← hb']
      _ = a ^ 2 := h
      _ = ((g : ℤ) * a') ^ 2 := by rw [ha']
      _ = (g : ℤ) ^ 2 * a' ^ 2 := by ring
  have hb'_dvd : b'.natAbs ∣ a'.natAbs ^ 2 := by
    have hnat : d.natAbs * b'.natAbs ^ 2 = a'.natAbs ^ 2 := by
      have := congr_arg Int.natAbs hred
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact ⟨d.natAbs * b'.natAbs, by linarith⟩
  have hb'_dvd_one : b'.natAbs ∣ 1 := by
    have hcop2 : Nat.Coprime b'.natAbs (a'.natAbs ^ 2) := (hcop.symm).pow_right 2
    exact hcop2.dvd_of_dvd_mul_left (by simpa using hb'_dvd)
  have hb'_one : b'.natAbs = 1 := Nat.dvd_one.mp hb'_dvd_one
  have hb'_sq : b' ^ 2 = 1 := by
    have : (b'.natAbs : ℤ) ^ 2 = 1 := by rw [hb'_one]; norm_num
    simpa [Int.natAbs_sq] using this
  rw [hb'_sq, mul_one] at hred
  exact ⟨a', by linarith⟩

private lemma zsqrtd_noZeroDivisors_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) :
    NoZeroDivisors (Zsqrtd d) := by
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨hx, hy⟩
  have hnorm : x.norm * y.norm = 0 := by
    rw [← Zsqrtd.norm_mul, hxy, Zsqrtd.norm_zero]
  have hnorm_zero : ∀ z : Zsqrtd d, z.norm = 0 → z = 0 := by
    intro z hz
    have hdef : z.re * z.re - d * z.im * z.im = 0 := by
      simpa [Zsqrtd.norm_def] using hz
    by_cases him : z.im = 0
    · rw [him] at hdef
      have hre : z.re = 0 := by nlinarith
      ext <;> simp [hre, him]
    · exfalso
      apply hd
      exact int_isSquare_of_mul_sq_eq_sq (a := z.re) him (by nlinarith)
  rcases mul_eq_zero.mp hnorm with hxn | hyn
  · exact hx (hnorm_zero x hxn)
  · exact hy (hnorm_zero y hyn)

private lemma poly_quad_monic {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a : Polynomial R).Monic := by
  have h1 : (Polynomial.X ^ 2 : Polynomial R).Monic := Polynomial.monic_X_pow 2
  have h2 : (-Polynomial.X + Polynomial.C a : Polynomial R).degree <
      (Polynomial.X ^ 2 : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg, Polynomial.degree_X]; decide
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have heq : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a : Polynomial R) =
      Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C a) := by ring
  rw [heq]
  exact h1.add_of_left h2

private lemma poly_quad_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a : Polynomial R).natDegree = 2 := by
  have h2 : (-Polynomial.X + Polynomial.C a : Polynomial R).degree <
      (Polynomial.X ^ 2 : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rw [Polynomial.degree_neg, Polynomial.degree_X]; decide
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have heq : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C a : Polynomial R) =
      Polynomial.X ^ 2 + (-Polynomial.X + Polynomial.C a) := by ring
  rw [heq, Polynomial.natDegree_add_eq_left_of_degree_lt h2, Polynomial.natDegree_X_pow]

private lemma poly_linear_factor_domain {R : Type*} [CommRing R] [IsDomain R]
    {f u v : Polynomial R} (hf_monic : f.Monic) (hf_deg : f.natDegree = 1) (huv : f = u * v) :
    IsUnit u ∨ IsUnit v := by
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hf0 huv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hf0 huv
  have hdeg : u.natDegree + v.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hf_deg]
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hf_monic.leadingCoeff]
  have hcases : u.natDegree = 0 ∨ v.natDegree = 0 := by omega
  rcases hcases with hu | hv
  · exact Or.inl (poly_isUnit_of_natDegree_zero hu hlc)
  · exact Or.inr (poly_isUnit_of_natDegree_zero hv (by rw [mul_comm, hlc]))

private lemma poly_quad_domain_split {R : Type*} [CommRing R] [IsDomain R]
    {c : R} {u v : Polynomial R}
    (huv : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c + 1)) = u * v)
    (hu : ¬ IsUnit u) (hv : ¬ IsUnit v) :
    ∃ r s : R, r + s = -1 ∧ r * s = c + 1 := by
  set f : Polynomial R := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c + 1)
  have hf_monic : f.Monic := poly_quad_monic (c + 1)
  have hf_deg : f.natDegree = 2 := poly_quad_natDegree (c + 1)
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hu0 : u ≠ 0 := by intro h; rw [h, zero_mul] at huv; exact hf0 huv
  have hv0 : v ≠ 0 := by intro h; rw [h, mul_zero] at huv; exact hf0 huv
  have hdeg : u.natDegree + v.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hf_deg]
  have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← huv, hf_monic.leadingCoeff]
  have hu_pos : u.natDegree ≠ 0 := fun h0 => hu (poly_isUnit_of_natDegree_zero h0 hlc)
  have hv_pos : v.natDegree ≠ 0 := fun h0 => hv (poly_isUnit_of_natDegree_zero h0 (by rw [mul_comm, hlc]))
  have hu1 : u.natDegree = 1 := by omega
  have hv1 : v.natDegree = 1 := by omega
  have hu_eq : u = Polynomial.C (u.coeff 1) * Polynomial.X + Polynomial.C (u.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hv_eq : v = Polynomial.C (v.coeff 1) * Polynomial.X + Polynomial.C (v.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  set a := u.coeff 1
  set b := u.coeff 0
  set a' := v.coeff 1
  set b' := v.coeff 0
  have ha : a = u.leadingCoeff := by simp [a, Polynomial.leadingCoeff, hu1]
  have ha' : a' = v.leadingCoeff := by simp [a', Polynomial.leadingCoeff, hv1]
  have haa' : a * a' = 1 := by rw [ha, ha', hlc]
  have hprod : u * v =
      Polynomial.C (a * a') * Polynomial.X ^ 2 +
      Polynomial.C (a * b' + b * a') * Polynomial.X +
      Polynomial.C (b * b') := by
    rw [hu_eq, hv_eq]
    simp only [map_mul, map_add]
    ring
  have heq : f = Polynomial.C (a * a') * Polynomial.X ^ 2 +
      Polynomial.C (a * b' + b * a') * Polynomial.X + Polynomial.C (b * b') :=
    huv.trans hprod
  have hc1 := congr_arg (fun p => p.coeff 1) heq
  have hc0 := congr_arg (fun p => p.coeff 0) heq
  simp only [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X] at hc1 hc0
  norm_num at hc1 hc0
  refine ⟨a' * b, a * b', ?_, ?_⟩
  · linear_combination -hc1
  · calc
      (a' * b) * (a * b') = (a * a') * (b * b') := by ring
      _ = 1 * (c + 1) := by rw [haa', ← hc0]
      _ = c + 1 := one_mul _

private def zsqrtdZeroProj : Zsqrtd 0 →+* ℤ where
  toFun z := z.re
  map_one' := rfl
  map_mul' x y := by simp
  map_zero' := rfl
  map_add' x y := by simp

private def zsqrtdReHom (d : ℤ) : Zsqrtd d →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def zsqrtdImHom (d : ℤ) : Zsqrtd d →+ ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma zsqrtdZero_isUnit_of_map_isUnit {u : Polynomial (Zsqrtd 0)}
    (hu : IsUnit (u.map zsqrtdZeroProj)) : IsUnit u := by
  rcases Polynomial.isUnit_iff.mp hu with ⟨s, hs_unit, hmap_eq⟩
  have hs2 : s * s = 1 := by
    rcases Int.isUnit_iff.mp hs_unit with rfl | rfl <;> norm_num
  set p : Polynomial (Zsqrtd 0) := u - Polynomial.C ⟨s, 0⟩
  have hp_re : ∀ n, (p.coeff n).re = 0 := by
    intro n
    have hcoeff := congr_arg (fun q => q.coeff n) hmap_eq.symm
    rw [Polynomial.coeff_map] at hcoeff
    change (u.coeff n).re = (Polynomial.C s).coeff n at hcoeff
    by_cases hn : n = 0
    · subst hn
      simp [p, hcoeff]
    · simp only [Polynomial.coeff_C, hn, ↓reduceIte] at hcoeff
      simp [p, Polynomial.coeff_C, hn, hcoeff]
  have hre_apply : ∀ z : Zsqrtd 0, z.re = zsqrtdReHom 0 z := fun _ => rfl
  have him_apply : ∀ z : Zsqrtd 0, z.im = zsqrtdImHom 0 z := fun _ => rfl
  have hp2 : p * p = 0 := by
    ext n
    · rw [Polynomial.coeff_mul, hre_apply, map_sum]
      simp only [Polynomial.coeff_zero, Zsqrtd.re_zero]
      refine Finset.sum_eq_zero fun ij _ => ?_
      rw [← hre_apply]
      simp [hp_re ij.1, hp_re ij.2]
    · rw [Polynomial.coeff_mul, him_apply, map_sum]
      simp only [Polynomial.coeff_zero, Zsqrtd.im_zero]
      refine Finset.sum_eq_zero fun ij _ => ?_
      rw [← him_apply]
      simp [hp_re ij.1, hp_re ij.2]
  have hinv : u * (Polynomial.C ⟨s, 0⟩ - p) = 1 := by
    have hu_eq : u = Polynomial.C ⟨s, 0⟩ + p := by simp [p]
    rw [hu_eq]
    calc
      (Polynomial.C ⟨s, 0⟩ + p) * (Polynomial.C ⟨s, 0⟩ - p)
          = Polynomial.C ⟨s, 0⟩ * Polynomial.C ⟨s, 0⟩ - p * p := by ring
      _ = Polynomial.C (⟨s, 0⟩ * ⟨s, 0⟩) - 0 := by rw [← Polynomial.C_mul, hp2]
      _ = Polynomial.C (1 : Zsqrtd 0) := by
          rw [sub_zero]
          congr 1
          ext <;> simp [hs2]
      _ = 1 := map_one _
  exact my_isUnit_of_mul_eq_one _ _ hinv

private noncomputable def zsqrtdZeroImPoly (p : Polynomial (Zsqrtd 0)) : Polynomial ℤ :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).im

private lemma zsqrtdZeroImPoly_coeff (p : Polynomial (Zsqrtd 0)) (n : ℕ) :
    (zsqrtdZeroImPoly p).coeff n = (p.coeff n).im := by
  change (Polynomial.lcoeff ℤ n) (∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
      rw [hp0]; rfl
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [hbn]

private lemma zsqrtdZeroImPoly_mul (u v : Polynomial (Zsqrtd 0)) :
    zsqrtdZeroImPoly (u * v) =
      u.map zsqrtdZeroProj * zsqrtdZeroImPoly v + zsqrtdZeroImPoly u * v.map zsqrtdZeroProj := by
  ext n
  have him_apply : ∀ z : Zsqrtd 0, z.im = zsqrtdImHom 0 z := fun _ => rfl
  have hproj : ∀ z : Zsqrtd 0, zsqrtdZeroProj z = z.re := fun _ => rfl
  rw [zsqrtdZeroImPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, him_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [← him_apply]
  simp only [zsqrtdZeroImPoly_coeff, Polynomial.coeff_map, hproj, Zsqrtd.im_mul]

private lemma quad_int_factor_roots {p q : Polynomial ℤ} {a : ℤ}
    (hpq : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (a + 1) : Polynomial ℤ) = p * q)
    (hp1 : p.natDegree = 1) (hq1 : q.natDegree = 1) :
    let e := p.coeff 1
    let r := e * p.coeff 0
    let s := e * q.coeff 0
    e * e = 1 ∧
      p = Polynomial.C e * (Polynomial.X + Polynomial.C r) ∧
      q = Polynomial.C e * (Polynomial.X + Polynomial.C s) ∧
      r + s = -1 ∧ r * s = a + 1 ∧ (2 * r + 1) ^ 2 = -4 * a - 3 := by
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  have hlc : p.coeff 1 * q.coeff 1 = 1 := by
    have : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq, (poly_quad_monic (a + 1)).leadingCoeff]
    simpa [Polynomial.leadingCoeff, hp1, hq1] using this
  have he2 : p.coeff 1 * p.coeff 1 = 1 := by
    rcases Int.isUnit_iff.mp (my_isUnit_of_mul_eq_one _ _ hlc) with h | h <;> rw [h] <;> norm_num
  have hq_eq_e : q.coeff 1 = p.coeff 1 := by
    calc q.coeff 1 = 1 * q.coeff 1 := (one_mul _).symm
      _ = (p.coeff 1 * p.coeff 1) * q.coeff 1 := by rw [he2]
      _ = p.coeff 1 * (p.coeff 1 * q.coeff 1) := by ring
      _ = p.coeff 1 := by rw [hlc, mul_one]
  set e := p.coeff 1
  set r := e * p.coeff 0
  set s := e * q.coeff 0
  have hp_fac : p = Polynomial.C e * (Polynomial.X + Polynomial.C r) := by
    rw [hp_eq]
    simp only [e, r, mul_add, ← Polynomial.C_mul]
    congr 1
    congr 1
    calc p.coeff 0 = 1 * p.coeff 0 := (one_mul _).symm
      _ = (p.coeff 1 * p.coeff 1) * p.coeff 0 := by rw [he2]
      _ = p.coeff 1 * (p.coeff 1 * p.coeff 0) := by ring
  have hq_fac : q = Polynomial.C e * (Polynomial.X + Polynomial.C s) := by
    rw [hq_eq, hq_eq_e]
    simp only [e, s, mul_add, ← Polynomial.C_mul]
    congr 1
    congr 1
    calc q.coeff 0 = 1 * q.coeff 0 := (one_mul _).symm
      _ = (p.coeff 1 * p.coeff 1) * q.coeff 0 := by rw [he2]
      _ = p.coeff 1 * (p.coeff 1 * q.coeff 0) := by ring
  have hprod : p * q =
      Polynomial.X ^ 2 + Polynomial.C (r + s) * Polynomial.X + Polynomial.C (r * s) := by
    rw [hp_fac, hq_fac]
    have : Polynomial.C e * (Polynomial.X + Polynomial.C r) *
        (Polynomial.C e * (Polynomial.X + Polynomial.C s)) =
        Polynomial.C (e * e) * (Polynomial.X ^ 2 + Polynomial.C (r + s) * Polynomial.X +
          Polynomial.C (r * s)) := by
      simp only [map_mul, map_add]
      ring
    rw [this, he2, map_one, one_mul]
  have hc1 := congr_arg (fun f => f.coeff 1) (hpq.trans hprod)
  have hc0 := congr_arg (fun f => f.coeff 0) (hpq.trans hprod)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul_X] at hc1 hc0
  norm_num at hc1 hc0
  refine ⟨he2, hp_fac, hq_fac, hc1.symm, hc0.symm, ?_⟩
  change (2 * r + 1) ^ 2 = -4 * a - 3
  have hs_eq : s = -1 - r := by linarith
  rw [hs_eq] at hc0
  nlinarith [hc0]

private lemma solve_zero (c : Zsqrtd 0) (hnsq : ¬ IsSquare (-4 * c - 3)) :
    ∃ g h : Polynomial (Zsqrtd 0), g.Monic ∧ h.Monic ∧
      Irreducible g ∧ Irreducible h ∧
      Polynomial.X ^ 2 + Polynomial.C c = g + h := by
  let g : Polynomial (Zsqrtd 0) := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c + 1)
  let h : Polynomial (Zsqrtd 0) := Polynomial.X - 1
  have hg_monic : g.Monic := poly_quad_monic (c + 1)
  have hh_monic : h.Monic := by
    have : h = Polynomial.X - Polynomial.C 1 := by simp [h]
    rw [this]; exact Polynomial.monic_X_sub_C 1
  have hsum : Polynomial.X ^ 2 + Polynomial.C c = g + h := by
    simp only [g, h, map_add, map_one]
    ring
  have hg_map : g.map zsqrtdZeroProj =
      Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c.re + 1) := by
    simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
    rfl
  have hh_irr : Irreducible h := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hm := hu.map (Polynomial.mapRingHom zsqrtdZeroProj)
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hm
      have hmap : h.map zsqrtdZeroProj = Polynomial.X - Polynomial.C (1 : ℤ) := by simp [h]
      change (h.map zsqrtdZeroProj).natDegree = 0 at hdeg
      rw [hmap, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    · intro u v huv
      have hmap : (Polynomial.X - Polynomial.C (1 : ℤ)) =
          u.map zsqrtdZeroProj * v.map zsqrtdZeroProj := by
        have := congr_arg (Polynomial.map zsqrtdZeroProj) huv
        simpa [h] using this
      rcases poly_linear_factor_domain (Polynomial.monic_X_sub_C (1 : ℤ))
          (Polynomial.natDegree_X_sub_C (1 : ℤ)) hmap with hu | hv
      · exact Or.inl (zsqrtdZero_isUnit_of_map_isUnit hu)
      · exact Or.inr (zsqrtdZero_isUnit_of_map_isUnit hv)
  have hg_irr : Irreducible g := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hm := hu.map (Polynomial.mapRingHom zsqrtdZeroProj)
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hm
      change (g.map zsqrtdZeroProj).natDegree = 0 at hdeg
      rw [hg_map, poly_quad_natDegree] at hdeg
      omega
    · intro u v huv
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hu, hv⟩
      have hu' : ¬ IsUnit (u.map zsqrtdZeroProj) := fun h => hu (zsqrtdZero_isUnit_of_map_isUnit h)
      have hv' : ¬ IsUnit (v.map zsqrtdZeroProj) := fun h => hv (zsqrtdZero_isUnit_of_map_isUnit h)
      set u0 := u.map zsqrtdZeroProj
      set v0 := v.map zsqrtdZeroProj
      have hmap : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c.re + 1) : Polynomial ℤ) =
          u0 * v0 := by
        rw [← hg_map, huv, Polynomial.map_mul]
      have hu0_ne : u0 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hmap; exact (poly_quad_monic (c.re + 1)).ne_zero hmap
      have hv0_ne : v0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hmap; exact (poly_quad_monic (c.re + 1)).ne_zero hmap
      have hdeg_sum : u0.natDegree + v0.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hu0_ne hv0_ne, ← hmap, poly_quad_natDegree]
      have hlc : u0.leadingCoeff * v0.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hmap, (poly_quad_monic (c.re + 1)).leadingCoeff]
      have hu0_pos : u0.natDegree ≠ 0 := fun h0 => hu' (poly_isUnit_of_natDegree_zero h0 hlc)
      have hv0_pos : v0.natDegree ≠ 0 :=
        fun h0 => hv' (poly_isUnit_of_natDegree_zero h0 (by rw [mul_comm, hlc]))
      have hu0_1 : u0.natDegree = 1 := by omega
      have hv0_1 : v0.natDegree = 1 := by omega
      have hfac := quad_int_factor_roots hmap hu0_1 hv0_1
      rcases hfac with ⟨he2, hu0_fac, hv0_fac, hrs_sum, hrs_mul, _⟩
      set a := u0.coeff 1
      set r0 := a * u0.coeff 0
      set s0 := a * v0.coeff 0
      have him_eq : zsqrtdZeroImPoly g =
          u0 * zsqrtdZeroImPoly v + zsqrtdZeroImPoly u * v0 := by
        rw [huv, zsqrtdZeroImPoly_mul]
      have hg_im : zsqrtdZeroImPoly g = Polynomial.C c.im := by
        ext n
        rw [zsqrtdZeroImPoly_coeff]
        simp only [g, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        by_cases hn0 : n = 0
        · subst hn0; simp
        · by_cases hn1 : n = 1
          · subst hn1; simp
          · by_cases hn2 : n = 2
            · subst hn2; simp
            · simp [hn0, Ne.symm hn1, hn2]
      rw [hg_im, hu0_fac, hv0_fac] at him_eq
      have heval := congr_arg (Polynomial.eval (-r0)) him_eq
      simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        neg_add_cancel, mul_zero, zero_mul, zero_add] at heval
      set t : ℤ := 2 * a * (zsqrtdZeroImPoly u).eval (-r0)
      apply hnsq
      refine ⟨⟨r0 - s0, t⟩, ?_⟩
      ext
      · simp
        nlinarith [hrs_sum, hrs_mul]
      · simp [t]
        have hstep : (r0 - s0) * (2 * a * (zsqrtdZeroImPoly u).eval (-r0)) +
            2 * a * (zsqrtdZeroImPoly u).eval (-r0) * (r0 - s0) =
            -4 * ((zsqrtdZeroImPoly u).eval (-r0) * (a * (-r0 + s0))) := by ring
        rw [hstep, ← heval]
        ring
  exact ⟨g, h, hg_monic, hh_monic, hg_irr, hh_irr, hsum⟩

private def zsqrtdSqPlus (k : ℤ) : Zsqrtd (k ^ 2) →+* ℤ where
  toFun z := z.re + k * z.im
  map_one' := by simp
  map_mul' x y := by simp; ring
  map_zero' := by simp
  map_add' x y := by simp; ring

private def zsqrtdSqMinus (k : ℤ) : Zsqrtd (k ^ 2) →+* ℤ where
  toFun z := z.re - k * z.im
  map_one' := by simp
  map_mul' x y := by simp; ring
  map_zero' := by simp
  map_add' x y := by simp; ring

private lemma zsqrtdSq_inj {k : ℤ} (hk : k ≠ 0) {x y : Zsqrtd (k ^ 2)}
    (hp : zsqrtdSqPlus k x = zsqrtdSqPlus k y)
    (hm : zsqrtdSqMinus k x = zsqrtdSqMinus k y) : x = y := by
  simp only [zsqrtdSqPlus, zsqrtdSqMinus, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hp hm
  ext
  · omega
  · have : k * (x.im - y.im) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · omega

private lemma zsqrtdSq_poly_inj {k : ℤ} (hk : k ≠ 0) {p q : Polynomial (Zsqrtd (k ^ 2))}
    (hp : p.map (zsqrtdSqPlus k) = q.map (zsqrtdSqPlus k))
    (hm : p.map (zsqrtdSqMinus k) = q.map (zsqrtdSqMinus k)) : p = q := by
  ext n
  · have h1 := congr_arg (fun r => r.coeff n) hp
    have h2 := congr_arg (fun r => r.coeff n) hm
    simp only [Polynomial.coeff_map] at h1 h2
    exact congr_arg Zsqrtd.re (zsqrtdSq_inj hk h1 h2)
  · have h1 := congr_arg (fun r => r.coeff n) hp
    have h2 := congr_arg (fun r => r.coeff n) hm
    simp only [Polynomial.coeff_map] at h1 h2
    exact congr_arg Zsqrtd.im (zsqrtdSq_inj hk h1 h2)

private lemma zsqrtdSq_isUnit_of_maps {k : ℤ} (hk : k ≠ 0) {u : Polynomial (Zsqrtd (k ^ 2))}
    (hp : IsUnit (u.map (zsqrtdSqPlus k))) (hm : IsUnit (u.map (zsqrtdSqMinus k))) :
    IsUnit u := by
  have hsq : ∀ p : Polynomial ℤ, IsUnit p → p * p = 1 := by
    intro p hp
    rcases Polynomial.isUnit_iff.mp hp with ⟨r, hr, rfl⟩
    rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  have hu2 : u * u = 1 := by
    apply zsqrtdSq_poly_inj hk
    · rw [Polynomial.map_mul, Polynomial.map_one]
      exact hsq _ hp
    · rw [Polynomial.map_mul, Polynomial.map_one]
      exact hsq _ hm
  exact my_isUnit_of_mul_eq_one u u hu2

private lemma zsqrtdSq_coeff_diff_dvd (k : ℤ) (u : Polynomial (Zsqrtd (k ^ 2))) (n : ℕ) :
    (2 * k) ∣ (u.map (zsqrtdSqPlus k)).coeff n - (u.map (zsqrtdSqMinus k)).coeff n := by
  refine ⟨(u.coeff n).im, ?_⟩
  simp [zsqrtdSqPlus, zsqrtdSqMinus]
  ring

private lemma zsqrtdSq_deg_eq_of_monic_dvd {k : ℤ}
    {u : Polynomial (Zsqrtd (k ^ 2))} {f1 f2 : Polynomial ℤ}
    (hf1 : f1.Monic) (hf2 : f2.Monic)
    (hd1 : u.map (zsqrtdSqPlus k) ∣ f1) (hd2 : u.map (zsqrtdSqMinus k) ∣ f2) :
    (u.map (zsqrtdSqPlus k)).natDegree = (u.map (zsqrtdSqMinus k)).natDegree := by
  set p1 := u.map (zsqrtdSqPlus k)
  set p2 := u.map (zsqrtdSqMinus k)
  have hlc_unit : ∀ (p f : Polynomial ℤ), f.Monic → p ∣ f → IsUnit p.leadingCoeff := by
    intro p f hf ⟨q, hq⟩
    have hlc : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hq, hf.leadingCoeff]
    exact my_isUnit_of_mul_eq_one _ _ hlc
  have h1u : IsUnit p1.leadingCoeff := hlc_unit p1 f1 hf1 hd1
  have h2u : IsUnit p2.leadingCoeff := hlc_unit p2 f2 hf2 hd2
  have h2k_ne : ∀ m : ℤ, 2 * k * m ≠ 1 ∧ 2 * k * m ≠ -1 := by
    intro m
    constructor <;> (rw [mul_assoc]; omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd := zsqrtdSq_coeff_diff_dvd k u p2.natDegree
    have hc1 : p1.coeff p2.natDegree = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    change 2 * k ∣ p1.coeff p2.natDegree - p2.coeff p2.natDegree at hdvd
    rw [hc1, zero_sub] at hdvd
    have h2 : p2.coeff p2.natDegree = p2.leadingCoeff := rfl
    rw [h2] at hdvd
    rcases Int.isUnit_iff.mp h2u with h | h <;> rw [h] at hdvd <;> rcases hdvd with ⟨m, hm⟩
    · exact (h2k_ne m).2 hm.symm
    · exact (h2k_ne m).1 (by linarith)
  · have hdvd := zsqrtdSq_coeff_diff_dvd k u p1.natDegree
    have hc2 : p2.coeff p1.natDegree = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
    change 2 * k ∣ p1.coeff p1.natDegree - p2.coeff p1.natDegree at hdvd
    rw [hc2, sub_zero] at hdvd
    have h1 : p1.coeff p1.natDegree = p1.leadingCoeff := rfl
    rw [h1] at hdvd
    rcases Int.isUnit_iff.mp h1u with h | h <;> rw [h] at hdvd <;> rcases hdvd with ⟨m, hm⟩
    · exact (h2k_ne m).1 hm.symm
    · exact (h2k_ne m).2 hm.symm

private lemma solve_sq_nonzero (k : ℤ) (hk : k ≠ 0) (c : Zsqrtd (k ^ 2))
    (hnsq : ¬ IsSquare (-4 * c - 3)) :
    ∃ g h : Polynomial (Zsqrtd (k ^ 2)), g.Monic ∧ h.Monic ∧
      Irreducible g ∧ Irreducible h ∧
      Polynomial.X ^ 2 + Polynomial.C c = g + h := by
  let g : Polynomial (Zsqrtd (k ^ 2)) := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c + 1)
  let h : Polynomial (Zsqrtd (k ^ 2)) := Polynomial.X - 1
  have hg_monic : g.Monic := poly_quad_monic (c + 1)
  have hh_monic : h.Monic := by
    have : h = Polynomial.X - Polynomial.C 1 := by simp [h]
    rw [this]; exact Polynomial.monic_X_sub_C 1
  have hsum : Polynomial.X ^ 2 + Polynomial.C c = g + h := by
    simp only [g, h, map_add, map_one]
    ring
  have hh_irr : Irreducible h := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hm := hu.map (Polynomial.mapRingHom (zsqrtdSqPlus k))
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hm
      have hmap : h.map (zsqrtdSqPlus k) = Polynomial.X - Polynomial.C (1 : ℤ) := by simp [h]
      change (h.map (zsqrtdSqPlus k)).natDegree = 0 at hdeg
      rw [hmap, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    · intro u v huv
      have hp : (Polynomial.X - Polynomial.C (1 : ℤ)) =
          u.map (zsqrtdSqPlus k) * v.map (zsqrtdSqPlus k) := by
        have := congr_arg (Polynomial.map (zsqrtdSqPlus k)) huv
        simpa [h] using this
      have hm : (Polynomial.X - Polynomial.C (1 : ℤ)) =
          u.map (zsqrtdSqMinus k) * v.map (zsqrtdSqMinus k) := by
        have := congr_arg (Polynomial.map (zsqrtdSqMinus k)) huv
        simpa [h] using this
      have hdeq := zsqrtdSq_deg_eq_of_monic_dvd
        (Polynomial.monic_X_sub_C (1 : ℤ)) (Polynomial.monic_X_sub_C (1 : ℤ))
        ⟨v.map (zsqrtdSqPlus k), hp⟩ ⟨v.map (zsqrtdSqMinus k), hm⟩
      rcases poly_linear_factor_domain (Polynomial.monic_X_sub_C (1 : ℤ))
          (Polynomial.natDegree_X_sub_C (1 : ℤ)) hp with hup | hvp
      · left
        have h0 : (u.map (zsqrtdSqMinus k)).natDegree = 0 := by
          rw [← hdeq, Polynomial.natDegree_eq_zero_of_isUnit hup]
        have hlc : (u.map (zsqrtdSqMinus k)).leadingCoeff *
            (v.map (zsqrtdSqMinus k)).leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, ← hm,
            (Polynomial.monic_X_sub_C (1 : ℤ)).leadingCoeff]
        exact zsqrtdSq_isUnit_of_maps hk hup (poly_isUnit_of_natDegree_zero h0 hlc)
      · right
        have hdeqv := zsqrtdSq_deg_eq_of_monic_dvd
          (Polynomial.monic_X_sub_C (1 : ℤ)) (Polynomial.monic_X_sub_C (1 : ℤ))
          ⟨u.map (zsqrtdSqPlus k), by rw [mul_comm, hp]⟩
          ⟨u.map (zsqrtdSqMinus k), by rw [mul_comm, hm]⟩
        have h0 : (v.map (zsqrtdSqMinus k)).natDegree = 0 := by
          rw [← hdeqv, Polynomial.natDegree_eq_zero_of_isUnit hvp]
        have hlc : (v.map (zsqrtdSqMinus k)).leadingCoeff *
            (u.map (zsqrtdSqMinus k)).leadingCoeff = 1 := by
          rw [← Polynomial.leadingCoeff_mul, mul_comm, ← hm,
            (Polynomial.monic_X_sub_C (1 : ℤ)).leadingCoeff]
        exact zsqrtdSq_isUnit_of_maps hk hvp (poly_isUnit_of_natDegree_zero h0 hlc)
  have hg_irr : Irreducible g := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hm := hu.map (Polynomial.mapRingHom (zsqrtdSqPlus k))
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hm
      have hmap : g.map (zsqrtdSqPlus k) =
          Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (zsqrtdSqPlus k c + 1) := by
        simp [g]
      change (g.map (zsqrtdSqPlus k)).natDegree = 0 at hdeg
      rw [hmap, poly_quad_natDegree] at hdeg
      omega
    · intro u v huv
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hu, hv⟩
      set u1 := u.map (zsqrtdSqPlus k)
      set v1 := v.map (zsqrtdSqPlus k)
      set u2 := u.map (zsqrtdSqMinus k)
      set v2 := v.map (zsqrtdSqMinus k)
      have hp : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (zsqrtdSqPlus k c + 1) : Polynomial ℤ) =
          u1 * v1 := by
        have := congr_arg (Polynomial.map (zsqrtdSqPlus k)) huv
        simpa [g, u1, v1] using this
      have hm : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (zsqrtdSqMinus k c + 1) : Polynomial ℤ) =
          u2 * v2 := by
        have := congr_arg (Polynomial.map (zsqrtdSqMinus k)) huv
        simpa [g, u2, v2] using this
      have hdequ : u1.natDegree = u2.natDegree := zsqrtdSq_deg_eq_of_monic_dvd
        (poly_quad_monic (zsqrtdSqPlus k c + 1)) (poly_quad_monic (zsqrtdSqMinus k c + 1))
        ⟨v1, hp⟩ ⟨v2, hm⟩
      have hdeqv : v1.natDegree = v2.natDegree := zsqrtdSq_deg_eq_of_monic_dvd
        (poly_quad_monic (zsqrtdSqPlus k c + 1)) (poly_quad_monic (zsqrtdSqMinus k c + 1))
        ⟨u1, by rw [mul_comm, hp]⟩ ⟨u2, by rw [mul_comm, hm]⟩
      have hlc1 : u1.leadingCoeff * v1.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hp, (poly_quad_monic _).leadingCoeff]
      have hlc2 : u2.leadingCoeff * v2.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hm, (poly_quad_monic _).leadingCoeff]
      have hu1_ne : u1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hp; exact (poly_quad_monic _).ne_zero hp
      have hv1_ne : v1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp; exact (poly_quad_monic _).ne_zero hp
      have hsum1 : u1.natDegree + v1.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hu1_ne hv1_ne, ← hp, poly_quad_natDegree]
      have hu1_pos : u1.natDegree ≠ 0 := by
        intro h0
        apply hu
        exact zsqrtdSq_isUnit_of_maps hk
          (poly_isUnit_of_natDegree_zero h0 hlc1)
          (poly_isUnit_of_natDegree_zero (by omega : u2.natDegree = 0) hlc2)
      have hv1_pos : v1.natDegree ≠ 0 := by
        intro h0
        apply hv
        exact zsqrtdSq_isUnit_of_maps hk
          (poly_isUnit_of_natDegree_zero h0 (by rw [mul_comm, hlc1]))
          (poly_isUnit_of_natDegree_zero (by omega : v2.natDegree = 0) (by rw [mul_comm, hlc2]))
      have hu1_1 : u1.natDegree = 1 := by omega
      have hv1_1 : v1.natDegree = 1 := by omega
      have hu2_1 : u2.natDegree = 1 := by omega
      have hv2_1 : v2.natDegree = 1 := by omega
      have hr1 := quad_int_factor_roots hp hu1_1 hv1_1
      have hr2 := quad_int_factor_roots hm hu2_1 hv2_1
      set e1 := u1.coeff 1
      set e2 := u2.coeff 1
      set r1 := e1 * u1.coeff 0
      set r2 := e2 * u2.coeff 0
      have hdvd_e : 2 * k ∣ e1 - e2 := zsqrtdSq_coeff_diff_dvd k u 1
      have hdvd_0 : 2 * k ∣ u1.coeff 0 - u2.coeff 0 := zsqrtdSq_coeff_diff_dvd k u 0
      have hdvd_r : 2 * k ∣ (2 * r1 + 1) - (2 * r2 + 1) := by
        have he_cases : e1 = e2 ∨ e1 = -e2 := by
          rcases Int.isUnit_iff.mp (my_isUnit_of_mul_eq_one e1 e1 hr1.1) with h1 | h1 <;>
          rcases Int.isUnit_iff.mp (my_isUnit_of_mul_eq_one e2 e2 hr2.1) with h2 | h2 <;>
          omega
        rcases he_cases with h | h
        · rcases hdvd_0 with ⟨m, hm⟩
          refine ⟨2 * e1 * m, ?_⟩
          have : r1 - r2 = e1 * (u1.coeff 0 - u2.coeff 0) := by simp [r1, r2, h]; ring
          rw [hm] at this
          linear_combination 2 * this
        · rcases hdvd_e with ⟨m, hm⟩
          have h2e : 2 * e1 = 2 * k * m := by linarith
          have hk1 : k * m = e1 := by linarith
          refine ⟨e1 * m * (r1 - r2), ?_⟩
          have : 2 * k * (e1 * m * (r1 - r2)) = 2 * (e1 * (k * m)) * (r1 - r2) := by ring
          rw [this, hk1, hr1.1]
          ring
      rcases hdvd_r with ⟨b, hb⟩
      set a : ℤ := (2 * r2 + 1) + k * b
      have hz_p : zsqrtdSqPlus k ⟨a, b⟩ = 2 * r1 + 1 := by
        simp [zsqrtdSqPlus, a]; linarith
      have hz_m : zsqrtdSqMinus k ⟨a, b⟩ = 2 * r2 + 1 := by
        simp [zsqrtdSqMinus, a]
      apply hnsq
      refine ⟨⟨a, b⟩, ?_⟩
      apply zsqrtdSq_inj hk
      · rw [map_mul, hz_p]
        have hsq1 : (2 * r1 + 1) * (2 * r1 + 1) = -4 * zsqrtdSqPlus k c - 3 := by
          have := hr1.2.2.2.2.2; linarith
        rw [hsq1]
        simp [map_sub, map_mul, map_neg, map_ofNat]
      · rw [map_mul, hz_m]
        have hsq2 : (2 * r2 + 1) * (2 * r2 + 1) = -4 * zsqrtdSqMinus k c - 3 := by
          have := hr2.2.2.2.2.2; linarith
        rw [hsq2]
        simp [map_sub, map_mul, map_neg, map_ofNat]
  exact ⟨g, h, hg_monic, hh_monic, hg_irr, hh_irr, hsum⟩

theorem Conjectures.Goldbach.QuadraticExplicitSplit : (by
    classical
    exact ∀ (d : ℤ) (c : Zsqrtd d), ¬ IsSquare (-4 * c - 3) →
      ∃ g h : Polynomial (Zsqrtd d), g.Monic ∧ h.Monic ∧
        Irreducible g ∧ Irreducible h ∧
        Polynomial.X ^ 2 + Polynomial.C c = g + h) := by
  classical
  intro d c hnsq
  by_cases hd : IsSquare d
  · rcases hd with ⟨k, hk⟩
    have hdk : d = k ^ 2 := by rw [hk, sq]
    subst hdk
    by_cases hk0 : k = 0
    · subst hk0
      simpa using solve_zero c hnsq
    · exact solve_sq_nonzero k hk0 c hnsq
  · have : NoZeroDivisors (Zsqrtd d) := zsqrtd_noZeroDivisors_of_not_isSquare hd
    have : IsDomain (Zsqrtd d) := NoZeroDivisors.to_isDomain (Zsqrtd d)
    let g : Polynomial (Zsqrtd d) := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c + 1)
    let h : Polynomial (Zsqrtd d) := Polynomial.X - 1
    have hg_monic : g.Monic := poly_quad_monic (c + 1)
    have hh_eq : h = Polynomial.X - Polynomial.C 1 := by simp [h]
    have hh_monic : h.Monic := by rw [hh_eq]; exact Polynomial.monic_X_sub_C 1
    have hsum : Polynomial.X ^ 2 + Polynomial.C c = g + h := by
      simp only [g, h, map_add, map_one]
      ring
    have hh_irr : Irreducible h := by
      refine ⟨?_, fun u v huv => poly_linear_factor_domain hh_monic
        (by rw [hh_eq, Polynomial.natDegree_X_sub_C]) huv⟩
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hh_eq, Polynomial.natDegree_X_sub_C] at h0
      omega
    have hg_irr : Irreducible g := by
      refine ⟨?_, ?_⟩
      · intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg2 : g.natDegree = 2 := poly_quad_natDegree (c + 1)
        omega
      · intro u v huv
        by_contra hnot
        push Not at hnot
        rcases poly_quad_domain_split huv hnot.1 hnot.2 with ⟨r, s, hrs, hrm⟩
        apply hnsq
        refine ⟨r - s, ?_⟩
        calc
          -4 * c - 3 = (-1 : Zsqrtd d) ^ 2 - 4 * (c + 1) := by ring
          _ = (r + s) ^ 2 - 4 * (r * s) := by rw [hrs, hrm]
          _ = (r - s) * (r - s) := by ring
    exact ⟨g, h, hg_monic, hh_monic, hg_irr, hh_irr, hsum⟩
