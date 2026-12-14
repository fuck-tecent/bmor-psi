import Conjectures.PlanarJacobian.BlueWindowInverseBound.VerticalExclusion
import Conjectures.PlanarJacobian.DegreeWindowReduction

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section DiagonalCenterPQ

private theorem swapped_box_pq {P : Plane k} {u v : ℕ} (p : Box P u v) :
    Box (MvPolynomial.bind₁ flipXY P) v u := by
  constructor
  · rw [flipXY_support]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨l, r⟩ := switchVar_coords w
    rw [l, r]
    exact (p.bound _ hw).symm
  · obtain ⟨e, he, x, y⟩ := p.corner
    rw [flipXY_support]
    have h := switchVar_coords e
    exact ⟨_, Finset.mem_image_of_mem _ he, h.1.trans y, h.2.trans x⟩

private def centerX_pq (β : k) (P : Plane k) : Plane k :=
  MvPolynomial.bind₁ flipXY (MvPolynomial.bind₁ (translateY β) (MvPolynomial.bind₁ flipXY P))

private theorem centerX_pq_rotated (β : k) (P : Plane k) :
    rotated (centerX_pq β P) = shiftMap 0 β (rotated P) := by
  unfold rotated centerX_pq
  rw [← flipXY_bind, flipXY_mutual.restore, ← flipXY_bind]
  exact Shift.unique (translateY_shift β _) (shiftMap_spec β _)

private theorem centered_standardPQ {P Q : Plane k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) (β : k) :
    StandardPQ (centerX_pq β P) (centerX_pq β Q) p q a b := by
  have t := translateY_mutual β
  have hp := swapped_box_pq ((swapped_box_pq (show Box P (p * a) (p * b) from
    ⟨s.left, s.leftTop⟩)).translate β)
  have hq := swapped_box_pq ((swapped_box_pq (show Box Q (q * a) (q * b) from
    ⟨s.right, s.rightTop⟩)).translate β)
  refine ⟨s.p_ge, s.pq_lt, s.coprime, s.positive, s.order,
    unit_after_substitution flipXY_mutual.1
      (unit_after_substitution t.1 (unit_after_substitution flipXY_mutual.1 s.jacobian)),
    flipXY_mutual.bad (t.bad (flipXY_mutual.bad s.bad)),
    hp.bound, hq.bound, hp.corner, hq.corner, ?_⟩
  intro e he hx
  have mem : ((e 1 : ℤ), e 0) ∈ (rotated (centerX_pq β P)).coeff.support := by
    rw [rotated_support]
    exact Finset.mem_image_of_mem (fun u : Exp => ((u 1 : ℤ), u 0)) he
  rw [centerX_pq_rotated] at mem
  obtain ⟨j, le, hit⟩ := (shiftMap_spec β (rotated P)).source mem
  rw [zero_mul, add_zero, rotated_support] at hit
  obtain ⟨u, hu, h⟩ := Finset.mem_image.mp hit
  change ((u 1 : ℤ), u 0) = ((e 1 : ℤ), j) at h
  rw [Prod.mk.injEq, Nat.cast_inj] at h
  have ub := (s.left _ hu).1
  have := s.vertical _ hu (by omega)
  omega

private theorem shallow_unique_pq {F G : L k} {r t : ℤ} {d D : ℕ} {f : k[X]} {c : k}
    (hr : 0 < r) (ht : r + t = D) (pos : 0 < D)
    (hp : RowAt r t F d f) (bound : f.natDegree * D < d)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  classical
  rintro ⟨x, y, hx, hy, ne⟩
  obtain ⟨w, ode, _⟩ := exists_companion hr.ne' ht (by omega : 0 < d)
    hp.cap (hp.row.symm ▸ hp.nz) c hc hj
  rw [hp.row] at ode
  obtain ⟨u, _, big⟩ := companion_large_root hp.nz pos (Int.cast_ne_zero.mpr hr.ne') hx hy ne ode
  have ord : f.rootMultiplicity u ≤ f.natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' f)
  rw [Nat.mul_comm] at big
  exact bound.not_ge (le_trans big.le (Nat.mul_le_mul_right D ord))

private theorem cap_first_pq {F G : L k} {x b : ℕ} {c : k}
    (h : AtCorner F x b 0) (hb : 0 < b) (lt : b < x)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    capped 1 (-1) ((x : ℤ) - b) F := by
  rcases h.touch (R := 1) (T := -1) (by decide) (by decide) with
      done | ⟨r, t, hr, neg, ab, cap, deg, low⟩
  · simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using done
  let D := (r + t).toNat
  let d := (r * (x : ℤ) + t * (b : ℤ)).toNat
  have sum : r + t = (D : ℤ) := by unfold D; omega
  have pos : 0 < D := by omega
  have diff := mul_pos hr (show (0 : ℤ) < (x : ℤ) - b by omega)
  have big : (b : ℤ) * D < r * x + t * b := by
    rw [← sum]; linear_combination diff
  have hnonneg : 0 ≤ (b : ℤ) * D := by positivity
  have wt : r * x + t * b = d := by
    unfold d
    rw [Int.toNat_of_nonneg (le_trans hnonneg big.le)]
  rw [wt] at cap deg low big
  have hd_pos : 0 < d := by
    have : (0 : ℤ) < d := lt_of_le_of_lt hnonneg big
    omega
  have row : RowAt r t F d (topRow r t d F) :=
    ⟨cap, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have one := shallow_unique_pq hr sum pos row (by rw [deg]; exact_mod_cast big) hc hj
  have m : b - 1 ∈ (topRow r t d F).support :=
    mem_support_iff.mpr fun z => one (two_roots_of_gap deg low z)
  obtain ⟨i, hi⟩ := topRow_grid r t d F _ m
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hi
  have key : r * (i - x) = t := by linear_combination hi - wt
  have l : -1 < i - x := lt_of_mul_lt_mul_left (by rw [key]; omega : r * (-1) < r * (i - x)) hr.le
  have u : i - x < 0 := lt_of_mul_lt_mul_left (by rw [key]; omega : r * (i - x) < r * 0) hr.le
  omega

/-- General diagonal centering for `StandardPQ P Q p q a b`: translates `X` so that
`rotated P'` has `AtCorner (rotated P') (p*b) (p*a) 1`, and `rotated Q'` is capped at
slope `(1, -1)` with weight `q*(b - a)` and nonzero corner `(q*b, q*a)`. -/
theorem StandardPQ.diagonal_center {P Q : Plane k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) :
    ∃ P' Q' : Plane k, StandardPQ P' Q' p q a b ∧
      AtCorner (rotated P') ((p * b : ℕ) : ℤ) (p * a) 1 ∧
      capped 1 (-1) ((q * (b - a) : ℕ) : ℤ) (rotated Q') ∧
      (rotated Q').coeff ((q * b : ℕ), q * a) ≠ 0 ∧
      (∀ e ∈ (rotated Q').coeff.support, e.2 ≤ q * a) := by
  have hp_pos : 0 < p := by have := s.p_ge; omega
  have hq_pos : 0 < q := by have := s.p_ge; have := s.pq_lt; omega
  have hpbox := swapped_box_pq (show Box P (p * a) (p * b) from ⟨s.left, s.leftTop⟩)
  obtain ⟨f, row, deg⟩ := hpbox.column
  rw [flipXY_bind] at row
  obtain ⟨c, hc, hj⟩ := rotated_bracket s.jacobian
  have hpa_lt_pb : p * a < p * b := Nat.mul_lt_mul_of_pos_left s.order hp_pos
  have one := shallow_unique_pq (r := 1) (t := 0) (D := 1) (by decide) (by decide) (by decide)
    row (by rw [deg, mul_one]; exact hpa_lt_pb) hc hj
  obtain ⟨β, ord⟩ := single_order row.nz deg one
  have corner0 : AtCorner (rotated (centerX_pq β P)) ((p * b : ℕ) : ℤ) (p * a) 0 := by
    rw [centerX_pq_rotated]
    exact AtCorner.shift (x := ((p * b : ℕ) : ℤ)) (n := 0) row (by simp) ord
  have s' := centered_standardPQ s β
  let A := centerX_pq β P
  let B := centerX_pq β Q
  obtain ⟨c', hc', hj'⟩ := rotated_bracket (P := A) (Q := B) s'.jacobian
  have hpa_pos : 0 < p * a := Nat.mul_pos hp_pos s'.positive
  have cap1 := cap_first_pq corner0 hpa_pos hpa_lt_pb hc' hj'
  let d : ℕ := p * (b - a)
  have hd_pos : 0 < d := Nat.mul_pos hp_pos (by have := s'.order; omega)
  have hd_eq : ((p * b : ℕ) : ℤ) - ((p * a : ℕ) : ℤ) = d := by
    dsimp only [d]; rw [Nat.mul_sub, Nat.cast_sub hpa_lt_pb.le]
  rw [hd_eq] at cap1
  have hwt1 : 1 * ((p * b : ℕ) : ℤ) + -1 * ((p * a : ℕ) : ℤ) = d := by omega
  have prior : capped 1 0 (1 * ((p * b : ℕ) : ℤ) + 0 * ((p * a : ℕ) : ℤ)) (rotated A) := by
    simpa using corner0.cap
  have deg1 := cut_degree (ρ := 1) (σ := -1) (by decide) (by decide)
    prior (Or.inl (by decide)) corner0.nz
  rw [hwt1] at deg1
  have ord1 : (topRow 1 (-1) d (rotated A)).rootMultiplicity 0 = p * a :=
    (diagonal_monomial (MvPolynomial.rename switchVar A) (MvPolynomial.rename switchVar B)
      hd_pos cap1 hc' hj').trans deg1
  have row1 : RowAt 1 (-1) (rotated A) d (topRow 1 (-1) d (rotated A)) :=
    ⟨cap1, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have low1 := (row1.low_endpoint (by decide) ord1 hwt1).2
  have corner1 : AtCorner (rotated A) ((p * b : ℕ) : ℤ) (p * a) 1 := by
    have he : ((p * b : ℕ) : ℤ) - 1 * ((p * a : ℕ) : ℤ) = d := by omega
    exact ⟨corner0.nz, by rw [he]; exact cap1, by rw [he]; exact low1⟩
  have hQ_supp : ∀ e ∈ (rotated B).coeff.support, e.2 ≤ q * a := by
    intro e he
    rw [rotated_support] at he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    exact (s'.right u hu).1
  have hQ_corner : (rotated B).coeff ((q * b : ℕ), q * a) ≠ 0 := by
    rw [rotated_coeff_nat]
    exact (box_iff_embed.mp (show Box B (q * a) (q * b) from ⟨s'.right, s'.rightTop⟩)).2
  have hQ_cap1 : capped 1 (-1) ((q * (b - a) : ℕ) : ℤ) (rotated B) := by
    have hqb_ge : ((q * (b - a) : ℕ) : ℤ) ≤ wt 1 (-1) ((q * b : ℕ), q * a) := by
      simp only [wt]
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left q s'.order.le)]
      omega
    obtain ⟨n, gQ, hn, hgQ⟩ := rowAt_of_vertex (ρ := 1) (σ := -1) (d := q * (b - a))
      (i := (q * b : ℕ)) (j := q * a) (by decide) hqb_ge hQ_corner
    have hpar := parallel_above (by omega) row1 hgQ hj'
    have hbal := homogeneous_degree row1.nz hgQ.nz hpar
    rw [deg1] at hbal
    have hgQ_deg_le : gQ.natDegree ≤ q * a := by
      have hmem := natDegree_mem_support_of_ne_zero hgQ.nz
      obtain ⟨i_top, hi_top⟩ := hgQ.grid
      have hsupp : (i_top, gQ.natDegree) ∈ (rotated B).coeff.support := by
        apply Finsupp.mem_support_iff.mpr
        have hwt_top : wt 1 (-1) (i_top, gQ.natDegree) = (n : ℤ) := hi_top
        rw [← topRow_coeff (show (1 : ℤ) ≠ 0 by decide) hwt_top, hgQ.row]
        exact mem_support_iff.mp hmem
      exact hQ_supp _ hsupp
    have hn_le : n ≤ q * (b - a) := by
      have h1 : p * (a * n) = p * ((b - a) * gQ.natDegree) := by
        dsimp only [d] at hbal; linear_combination hbal.symm
      have h2 : a * n = (b - a) * gQ.natDegree := Nat.eq_of_mul_eq_mul_left hp_pos h1
      have h3 : a * n ≤ (b - a) * (q * a) := h2.le.trans (Nat.mul_le_mul_left (b - a) hgQ_deg_le)
      have h4 : a * n ≤ a * (q * (b - a)) := by linarith
      exact Nat.le_of_mul_le_mul_left h4 s'.positive
    have hn_eq : n = q * (b - a) := by omega
    subst hn_eq
    exact hgQ.cap
  exact ⟨A, B, s', corner1, hQ_cap1, hQ_corner, hQ_supp⟩

end DiagonalCenterPQ

section RotateFaceAndOpposite

private theorem rotate_grid_pq {P : Plane k} {A B d : ℕ} {H : k[X]}
    (hB : 0 < B) (hcop : Nat.Coprime A B) (hBd : B ∣ d)
    (r : RowAt (B : ℤ) (-(A : ℤ)) (embed P) d H)
    {j : ℕ} (mem : j ∈ H.support) : B ∣ j := by
  rw [← r.row] at mem
  obtain ⟨i, hi⟩ := topRow_grid (B : ℤ) (-(A : ℤ)) d (embed P) j mem
  obtain ⟨m, rfl⟩ := hBd
  have hZ : (B : ℤ) ∣ (A : ℤ) * (j : ℤ) := by
    refine ⟨i - m, ?_⟩
    push_cast at hi
    linear_combination -hi
  have hN : B ∣ A * j := by exact_mod_cast hZ
  exact hcop.symm.dvd_of_dvd_mul_left hN

/-- General rotation of a `(B, -A)` face of `embed P` with weight `B * M` (`gcd(A, B) = 1`)
to the `(-A, B)` face of `rotated P`: if `H = R.comp (X^B)`, then the rotated top row is
`X^M * R.comp (X^A)`. -/
theorem rotate_face_general {P : Plane k} {A B M : ℕ} {H : k[X]}
    (hA : 0 < A) (hB : 0 < B) (hcop : Nat.Coprime A B)
    (r : RowAt (B : ℤ) (-(A : ℤ)) (embed P) (B * M) H) :
    ∃ R : k[X], H = R.comp (X ^ B) ∧
      RowAt (-(A : ℤ)) (B : ℤ) (rotated P) (B * M) (X ^ M * R.comp (X ^ A)) := by
  have hcap : capped (-(A : ℤ)) (B : ℤ) ((B * M : ℕ) : ℤ) (rotated P) := by
    rintro ⟨i, j⟩ he
    rw [rotated_support] at he
    obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp he
    have hu' : includeExp u ∈ (embed P).coeff.support := by
      rw [support_embed_eq]; exact Finset.mem_image_of_mem _ hu
    have hle := r.cap _ hu'
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl⟩
    change (B : ℤ) * (u 0 : ℤ) + -(A : ℤ) * (u 1 : ℤ) ≤ ((B * M : ℕ) : ℤ) at hle
    change -(A : ℤ) * (u 1 : ℤ) + (B : ℤ) * (u 0 : ℤ) ≤ ((B * M : ℕ) : ℤ)
    omega
  -- Construct R from H via expand⁻¹ (coeff at B*t)
  have hH_div : ∀ j ∈ H.support, B ∣ j := fun j hj =>
    rotate_grid_pq hB hcop (dvd_mul_right B M) r hj
  let R : k[X] := ∑ t ∈ Finset.range (H.natDegree / B + 1), C (H.coeff (B * t)) * X ^ t
  have hR_coeff : ∀ t : ℕ, R.coeff t = H.coeff (B * t) := by
    intro t
    have hsum_c : R.coeff t = ∑ s ∈ Finset.range (H.natDegree / B + 1),
        (C (H.coeff (B * s)) * X ^ s).coeff t := by
      simpa [R] using map_sum (Polynomial.lcoeff k t)
        (fun s => C (H.coeff (B * s)) * X ^ s) (Finset.range (H.natDegree / B + 1))
    rw [hsum_c]
    by_cases ht : t < H.natDegree / B + 1
    · rw [Finset.sum_eq_single t]
      · simp [coeff_C_mul_X_pow]
      · intro s _ hst
        simp [coeff_C_mul_X_pow, hst.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        apply coeff_eq_zero_of_natDegree_lt
        have : H.natDegree / B + 1 ≤ t := by omega
        have hlt : H.natDegree < B * (H.natDegree / B + 1) := by
          have := Nat.div_add_mod H.natDegree B
          have := Nat.mod_lt H.natDegree hB
          nlinarith
        nlinarith
      · intro s hs
        have hst : s ≠ t := by
          have := Finset.mem_range.mp hs; omega
        simp [coeff_C_mul_X_pow, hst.symm]
  have hH_eq : H = R.comp (X ^ B) := by
    rw [← expand_eq_comp_X_pow]
    ext j
    by_cases hj : B ∣ j
    · obtain ⟨t, rfl⟩ := hj
      rw [coeff_expand_mul' hB, hR_coeff]
    · rw [coeff_expand hB, ite_eq_right hj]
      by_contra hne
      exact hj (hH_div j (mem_support_iff.mpr hne))
  have htop : topRow (-(A : ℤ)) (B : ℤ) ((B * M : ℕ) : ℤ) (rotated P) =
      X ^ M * R.comp (X ^ A) := by
    rw [← expand_eq_comp_X_pow]
    ext j
    rw [coeff_X_pow_mul']
    by_cases hjM : j < M
    · simp only [not_le.mpr hjM, ite_false]
      by_contra hne
      obtain ⟨i, hi⟩ := topRow_grid (-(A : ℤ)) (B : ℤ) ((B * M : ℕ) : ℤ) (rotated P) j
        (mem_support_iff.mpr hne)
      have hmem : (i, j) ∈ (rotated P).coeff.support := by
        apply Finsupp.mem_support_iff.mpr
        rw [← topRow_coeff (show -(A : ℤ) ≠ 0 by omega) hi]
        exact hne
      rw [rotated_support] at hmem
      obtain ⟨u, _, eq⟩ := Finset.mem_image.mp hmem
      have hi_nn : 0 ≤ i := by
        have := congrArg Prod.fst eq; dsimp at this; omega
      have hAi_nn : 0 ≤ (A : ℤ) * i := mul_nonneg (by omega) hi_nn
      have hB_lt : (B : ℤ) * j < ((B * M : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; nlinarith
      linarith
    · simp only [not_lt.mp hjM, ite_true]
      obtain ⟨m, rfl⟩ : ∃ m, j = m + M := ⟨j - M, by omega⟩
      simp only [Nat.add_sub_cancel]
      by_cases hmA : A ∣ m
      · obtain ⟨t, rfl⟩ := hmA
        rw [coeff_expand_mul' hA, hR_coeff]
        have hw_rot : wt (-(A : ℤ)) (B : ℤ) (((B * t : ℕ) : ℤ), A * t + M) = ((B * M : ℕ) : ℤ) := by
          simp only [wt]; push_cast; ring
        have hw_emb : wt (B : ℤ) (-(A : ℤ)) (((A * t + M : ℕ) : ℤ), B * t) = ((B * M : ℕ) : ℤ) := by
          simp only [wt]; push_cast; ring
        rw [topRow_coeff (show -(A : ℤ) ≠ 0 by omega) hw_rot, rotated_coeff_nat,
          ← topRow_coeff (show (B : ℤ) ≠ 0 by omega) hw_emb, r.row]
      · rw [coeff_expand hA, ite_eq_right hmA]
        by_contra hne
        obtain ⟨i, hi⟩ := topRow_grid (-(A : ℤ)) (B : ℤ) ((B * M : ℕ) : ℤ) (rotated P) (m + M)
          (mem_support_iff.mpr hne)
        have hZ : (A : ℤ) ∣ (B : ℤ) * (m : ℤ) := by
          refine ⟨i, ?_⟩
          push_cast at hi
          linear_combination hi
        have hN : A ∣ B * m := by exact_mod_cast hZ
        exact hmA (hcop.dvd_of_dvd_mul_left hN)
  have hnz : X ^ M * R.comp (X ^ A) ≠ 0 := by
    intro hz
    apply r.nz
    have hR0 : R.comp (X ^ A) = 0 := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero M X_ne_zero)
    have hRzero : R = 0 := by
      ext t
      have := congrArg (fun p : k[X] => p.coeff (A * t)) hR0
      rw [← expand_eq_comp_X_pow, coeff_expand_mul' hA, Polynomial.coeff_zero] at this
      exact this
    rw [hH_eq, hRzero, zero_comp]
  exact ⟨R, hH_eq, ⟨hcap, htop, hnz⟩⟩

/-- Every `shiftMap N β` with `A * N < B` preserves `RowAt (-A) B F d g` identically. -/
theorem shiftMap_preserves_neg_face {F : L k} {A B d : ℕ} {N : ℤ} {β : k} {g : k[X]}
    (hA : 0 < A) (hlt : (A : ℤ) * N < B) (row : RowAt (-(A : ℤ)) (B : ℤ) F d g) :
    RowAt (-(A : ℤ)) (B : ℤ) (shiftMap N β F) d g := by
  have h1 : (-(A : ℤ)) * (-N) < (B : ℤ) := by linear_combination hlt
  have htr : Shift (-(-N)) β F (shiftMap N β F) := by
    rw [neg_neg]; exact shiftMap_spec β F
  exact row.translate_below (by omega) h1 htr

/-- General opposite-face divisibility: transfers `d ∣ (B - A) * b.rootMultiplicity z`
from `RowAt (-A) B F d g` to any lower-right face `RowAt r s F p_wt b` meeting the
same top corner `(v0, u0)`. -/
theorem opposite_face_divisor {F G : L k} {A B d p_wt u0 v0 : ℕ} {r s : ℤ}
    {g b : k[X]} {x0 y0 c : k}
    (hA : 0 < A) (hAB : A < B) (hd : 0 < d) (hp : 0 < p_wt) (hr : 0 < r) (hs : r + s ≤ 0)
    (hmain : RowAt (-(A : ℤ)) (B : ℤ) F d g) (hrow : RowAt r s F p_wt b)
    (hdg : g.natDegree = u0) (hdb : b.natDegree = u0)
    (hline1 : -(A : ℤ) * (v0 : ℤ) + (B : ℤ) * u0 = d)
    (hline2 : r * (v0 : ℤ) + s * u0 = p_wt)
    (hx0 : g.IsRoot x0) (hy0 : g.IsRoot y0) (hxy0 : x0 ≠ y0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) (z : k) :
    d ∣ (B - A) * b.rootMultiplicity z := by
  have adj : Opposite (-(A : ℤ)) (B : ℤ) r s F d p_wt (B - A) g b := by
    refine ⟨hmain, hrow, by omega, hr.ne', hd, hp, by rw [Nat.cast_sub hAB.le]; ring,
      hs, by omega, hdb.trans hdg.symm, v0, ?_, ?_⟩
    · rw [hdg]; exact hline1
    · rw [hdb]; exact hline2
  exact adj.root_divisor c hc hj hx0 hy0 hxy0 z

/-- Parallel-ratio face transfer: if `F` has `RowAt r s F (p*a*(K*r+s)) b` (`deg b = p*a`)
between `(1, -n)` and `(1, -K)` while `G` is capped at `(1, -n)` with weight `q*(K-n)*a` and
has corner `(q*K*a, q*a)`, then `G` is capped at `(r, s)` with exact weight `q*a*(K*r+s)`
and `p ∣ b.rootMultiplicity z` for all `z`. -/
theorem parallel_face_ratio {F G : L k} {p q a K n : ℕ} {r s : ℤ} {b : k[X]} {c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) (ha : 0 < a) (hn : 1 ≤ n) (hnK : n < K)
    (hr : 0 < r) (hlo : (n : ℤ) * r + s < 0) (hhi : 0 < (K : ℤ) * r + s)
    (hb_row : RowAt r s F (p * a * ((K : ℤ) * r + s).toNat) b) (hb_deg : b.natDegree = p * a)
    (hG_cap : capped 1 (-(n : ℤ)) ((q * ((K - n) * a) : ℕ) : ℤ) G)
    (hG_corner : G.coeff ((q * (K * a) : ℕ), q * a) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    capped r s ((q * a * ((K : ℤ) * r + s).toNat : ℕ) : ℤ) G ∧
      ∀ z : k, p ∣ b.rootMultiplicity z := by
  let t : ℕ := ((K : ℤ) * r + s).toNat
  have ht_eq : (t : ℤ) = (K : ℤ) * r + s := Int.toNat_of_nonneg hhi.le
  have ht_pos : 0 < t := by omega
  have hwtG_v : ((q * a * t : ℕ) : ℤ) ≤ wt r s ((q * (K * a) : ℕ), q * a) := by
    simp only [wt]
    push_cast
    rw [ht_eq]
    ring_nf
    exact le_refl _
  obtain ⟨M, gQ, hM_ge, hgQ⟩ := rowAt_of_vertex (ρ := r) (σ := s) (d := q * a * t)
    (i := (q * (K * a) : ℕ)) (j := q * a) hr.ne' hwtG_v hG_corner
  have hrs_neg : r + s < 0 := by
    have : 1 * r ≤ (n : ℤ) * r := mul_le_mul_of_nonneg_right (by omega) hr.le
    omega
  have hpar := parallel_above (by omega) hb_row hgQ hj
  have hbal := homogeneous_degree hb_row.nz hgQ.nz hpar
  rw [hb_deg] at hbal
  have hpa_pos : 0 < p * a := Nat.mul_pos (by omega) ha
  have hM_eq_deg : t * gQ.natDegree = M := by
    have hmul : (p * a) * (t * gQ.natDegree) = (p * a) * M := by linear_combination hbal
    exact Nat.eq_of_mul_eq_mul_left hpa_pos hmul
  have hgQ_top_mem : gQ.natDegree ∈ gQ.support := natDegree_mem_support_of_ne_zero hgQ.nz
  have hgQ_top_wt : wt r s (((K * gQ.natDegree : ℕ) : ℤ), gQ.natDegree) = M := by
    simp only [wt]
    have hMeqZ : (t : ℤ) * (gQ.natDegree : ℤ) = M := by exact_mod_cast hM_eq_deg
    push_cast
    rw [← hMeqZ, ht_eq]
    ring
  have hsupp_Q : (((K * gQ.natDegree : ℕ) : ℤ), gQ.natDegree) ∈ G.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [← topRow_coeff hr.ne' hgQ_top_wt, hgQ.row]
    exact mem_support_iff.mp hgQ_top_mem
  have hcap_top := hG_cap _ hsupp_Q
  simp only [wt] at hcap_top
  have hgQ_deg_le : gQ.natDegree ≤ q * a := by
    have hsub : ((K - n : ℕ) : ℤ) = (K : ℤ) - n := by omega
    have h1 : ((K - n : ℕ) : ℤ) * (gQ.natDegree : ℤ) ≤ ((K - n : ℕ) : ℤ) * ((q * a : ℕ) : ℤ) := by
      rw [hsub]
      push_cast at hcap_top ⊢
      rw [hsub] at hcap_top
      linarith
    have h2 : (K - n) * gQ.natDegree ≤ (K - n) * (q * a) := by exact_mod_cast h1
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hM_eq : M = q * a * t := by
    have h1 : M ≤ q * a * t := by
      rw [← hM_eq_deg, Nat.mul_comm t]
      exact Nat.mul_le_mul_right t hgQ_deg_le
    omega
  have hgQ_deg : gQ.natDegree = q * a := by
    rw [hM_eq] at hM_eq_deg
    exact Nat.eq_of_mul_eq_mul_left ht_pos (by linear_combination hM_eq_deg)
  refine ⟨hM_eq ▸ hgQ.cap, ?_⟩
  have hcomm : C (p : k) * b * gQ.derivative = C (q : k) * b.derivative * gQ := by
    have hpar' : C ((p * a * t : ℕ) : k) * b * gQ.derivative -
        C ((M : ℕ) : k) * b.derivative * gQ = 0 := hpar
    have hat_ne : ((a * t : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos ha ht_pos).ne'
    have hfac : C ((a * t : ℕ) : k) *
        (C (p : k) * b * gQ.derivative - C (q : k) * b.derivative * gQ) = 0 := by
      have hd1 : ((p * a * t : ℕ) : k) = ((a * t : ℕ) : k) * (p : k) := by push_cast; ring
      have hd2 : ((M : ℕ) : k) = ((a * t : ℕ) : k) * (q : k) := by rw [hM_eq]; push_cast; ring
      rw [hd1, hd2, map_mul, map_mul] at hpar'
      linear_combination hpar'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr hat_ne))
  obtain ⟨hroot, ca, _, _, hca, _, hb_pow, _⟩ :=
    face_root_pq (by omega) (by omega) hcop ha hb_deg hgQ_deg hcomm
  intro z
  have hh_ne : hroot ≠ 0 := by
    intro hz; apply hb_row.nz; rw [hb_pow, hz, zero_pow (by omega), mul_zero]
  rw [hb_pow, rootMultiplicity_C_mul hca]
  have hpow_rm : ∀ m : ℕ, (hroot ^ m).rootMultiplicity z = m * hroot.rootMultiplicity z := by
    intro m
    induction m with
    | zero => simp [rootMultiplicity_eq_zero, IsRoot]
    | succ m ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hh_ne) hh_ne), ih, Nat.succ_mul]
  rw [hpow_rm]
  exact dvd_mul_right p _

/-- One integral slope step `n → n + 1` along `(p*K*a, p*a)` when every intervening face
between `(1, -n)` and `(1, -(n+1))` has a single root. -/
theorem advance_slope_step {F G : L k} {p q a K n : ℕ} {c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) (ha : 0 < a) (hn : 1 ≤ n) (hnK : n < K)
    (hcorner : AtCorner F ((p * (K * a) : ℕ) : ℤ) (p * a) n)
    (hG_cap : capped 1 (-(n : ℤ)) ((q * ((K - n) * a) : ℕ) : ℤ) G)
    (hG_corner : G.coeff ((q * (K * a) : ℕ), q * a) ≠ 0)
    (hG_supp : ∀ e ∈ G.coeff.support, e.2 ≤ q * a)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c)
    (hunique : ∀ (r s : ℤ) (d : ℕ) (b : k[X]),
      0 < r → (n : ℤ) * r + s < 0 → 0 < d →
      r * ((p * (K * a) : ℕ) : ℤ) + s * ((p * a : ℕ) : ℤ) = d →
      RowAt r s F d b → b.natDegree = p * a → (∀ z : k, p ∣ b.rootMultiplicity z) →
      ¬ ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y) :
    capped 1 (-((n + 1 : ℕ) : ℤ)) ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) F ∧
    capped 1 (-((n + 1 : ℕ) : ℤ)) ((q * ((K - (n + 1)) * a) : ℕ) : ℤ) G := by
  have hcapF : capped 1 (-((n + 1 : ℕ) : ℤ)) ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) F := by
    rcases hcorner.touch (R := 1) (T := -((n + 1 : ℕ) : ℤ)) (by decide) (by omega) with
      done | ⟨r, s, hr, hlo, hhi, hcap, hdeg, hlow⟩
    · have heq : (1 : ℤ) * ((p * (K * a) : ℕ) : ℤ) + -((n + 1 : ℕ) : ℤ) * ((p * a : ℕ) : ℤ) =
          ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) := by
        have hsub : ((K - (n + 1) : ℕ) : ℤ) = (K : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
        push_cast; rw [hsub]; push_cast; ring
      rwa [heq] at done
    exfalso
    have hKr_pos : 0 < (K : ℤ) * r + s := by
      have : ((n + 1 : ℕ) : ℤ) * r ≤ (K : ℤ) * r := mul_le_mul_of_nonneg_right (by omega) hr.le
      linarith
    let t : ℕ := ((K : ℤ) * r + s).toNat
    have ht_eq : (t : ℤ) = (K : ℤ) * r + s := Int.toNat_of_nonneg hKr_pos.le
    have hwt : r * ((p * (K * a) : ℕ) : ℤ) + s * ((p * a : ℕ) : ℤ) = ((p * a * t : ℕ) : ℤ) := by
      push_cast; rw [ht_eq]; ring
    rw [hwt] at hcap hdeg hlow
    have hpa_pos : 0 < p * a := Nat.mul_pos (by omega) ha
    have hrow : RowAt r s F (p * a * t) (topRow r s ((p * a * t : ℕ) : ℤ) F) :=
      ⟨hcap, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
    have hp_div := (parallel_face_ratio hp hpq hcop ha hn hnK hr hlo hKr_pos
      hrow hdeg hG_cap hG_corner hc hj).2
    have hone := hunique r s (p * a * t) _ hr hlo (Nat.mul_pos hpa_pos (by omega)) hwt hrow hdeg hp_div
    obtain ⟨m, hm⟩ := single_angle hrow hwt hdeg hlow hone
    rw [hm] at hlo hhi
    have h1 : (n : ℤ) * r < m * r := by linarith
    have h2 : m * r < ((n + 1 : ℕ) : ℤ) * r := by linarith
    have hm1 : (n : ℤ) < m := lt_of_mul_lt_mul_right h1 hr.le
    have hm2 : m < (n + 1 : ℕ) := lt_of_mul_lt_mul_right h2 hr.le
    omega
  refine ⟨hcapF, ?_⟩
  by_cases hlast : n + 1 = K
  · subst hlast
    simp only [Nat.sub_self, zero_mul, mul_zero, Nat.cast_zero] at hcapF ⊢
    exact right_zero (i := (p * ((n + 1) * a) : ℕ)) (j := p * a) (by decide) (by omega)
      hcapF (by simp only [wt]; push_cast; ring) hcorner.nz (Nat.mul_pos (by omega) ha) hj
  · have hn1K : n + 1 < K := by omega
    have hF_deg : (topRow 1 (-((n + 1 : ℕ) : ℤ)) ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) F).natDegree = p * a := by
      have hwt : 1 * ((p * (K * a) : ℕ) : ℤ) + -((n + 1 : ℕ) : ℤ) * ((p * a : ℕ) : ℤ) =
          ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) := by
        have hsub : ((K - (n + 1) : ℕ) : ℤ) = (K : ℤ) - ((n + 1 : ℕ) : ℤ) := by omega
        push_cast; rw [hsub]; push_cast; ring
      have hprior : capped 1 (-(n : ℤ)) (1 * ((p * (K * a) : ℕ) : ℤ) + -(n : ℤ) * ((p * a : ℕ) : ℤ)) F := by
        simpa [sub_eq_add_neg] using hcorner.cap
      have hd := cut_degree (ρ := 1) (σ := -((n + 1 : ℕ) : ℤ)) (by decide) (by omega)
        hprior (Or.inl (by omega)) hcorner.nz
      rwa [hwt] at hd
    have hF_row : RowAt 1 (-((n + 1 : ℕ) : ℤ)) F (p * a * ((K : ℤ) * 1 + -((n + 1 : ℕ) : ℤ)).toNat)
        (topRow 1 (-((n + 1 : ℕ) : ℤ)) ((p * ((K - (n + 1)) * a) : ℕ) : ℤ) F) := by
      have hteq : p * a * ((K : ℤ) * 1 + -((n + 1 : ℕ) : ℤ)).toNat = p * ((K - (n + 1)) * a) := by
        have : ((K : ℤ) * 1 + -((n + 1 : ℕ) : ℤ)).toNat = K - (n + 1) := by omega
        rw [this]; ring
      rw [hteq]
      exact ⟨hcapF, rfl, ne_zero_of_natDegree_gt (n := 0) (by have := Nat.mul_pos (by omega : 0 < p) ha; omega)⟩
    have hG_cap' := (parallel_face_ratio hp hpq hcop ha hn hnK (by decide) (by omega) (by omega)
      hF_row hF_deg hG_cap hG_corner hc hj).1
    have hteqQ : q * a * ((K : ℤ) * 1 + -((n + 1 : ℕ) : ℤ)).toNat = q * ((K - (n + 1)) * a) := by
      have : ((K : ℤ) * 1 + -((n + 1 : ℕ) : ℤ)).toNat = K - (n + 1) := by omega
      rw [this]; ring
    rwa [hteqQ] at hG_cap'

/-- Shifting by `shiftMap m β` preserves `capped 1 (-m) d`, the top height bound `e.2 ≤ u`,
and nonzero corner `(v, u)`. -/
theorem shiftMap_preserves_capped_and_corner {G : L k} {m : ℤ} {d : ℤ} {v : ℤ} {u : ℕ} (β : k)
    (hcap : capped 1 (-m) d G) (hsupp : ∀ e ∈ G.coeff.support, e.2 ≤ u) (hcorner : G.coeff (v, u) ≠ 0) :
    capped 1 (-m) d (shiftMap m β G) ∧
    (∀ e ∈ (shiftMap m β G).coeff.support, e.2 ≤ u) ∧
    (shiftMap m β G).coeff (v, u) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ he
    obtain ⟨m', hm', hmem⟩ := (shiftMap_spec (N := m) β G).source he
    have hle := hcap _ hmem
    simp only [wt] at hle ⊢
    linear_combination hle
  · rintro ⟨i, j⟩ he
    obtain ⟨m', hm', hmem⟩ := (shiftMap_spec (N := m) β G).source he
    exact hm'.trans (hsupp _ hmem)
  · have hst := (shiftMap_spec (N := m) β G).stable_at (i := v) (j := u) (fun _ hmem => hsupp _ hmem)
    rwa [hst]

/-- Full advance from slope `1` to slope `3` (`K = 3`) using one `shiftMap 2 β`. -/
theorem advance_to_three {F G : L k} {p q a A B d0 : ℕ} {gF : k[X]} {x0 y0 c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) (ha : 0 < a)
    (hA : 0 < A) (hAB : 2 * A < B) (hd0 : 0 < d0)
    (hmain : RowAt (-(A : ℤ)) (B : ℤ) F d0 gF)
    (hdg : gF.natDegree = p * a)
    (hline0 : -(A : ℤ) * ((p * (3 * a) : ℕ) : ℤ) + (B : ℤ) * ((p * a : ℕ) : ℤ) = d0)
    (hx0 : gF.IsRoot x0) (hy0 : gF.IsRoot y0) (hxy0 : x0 ≠ y0)
    (hdiv_full : ∀ m : ℕ, d0 ∣ (B - A) * m → p ∣ m → p * a ∣ m)
    (hcorner : AtCorner F ((p * (3 * a) : ℕ) : ℤ) (p * a) 1)
    (hF_supp0 : ∀ e ∈ F.coeff.support, e.2 ≤ p * a)
    (hG_cap : capped 1 (-1) ((q * (2 * a) : ℕ) : ℤ) G)
    (hG_corner : G.coeff ((q * (3 * a) : ℕ), q * a) ≠ 0)
    (hG_supp : ∀ e ∈ G.coeff.support, e.2 ≤ q * a)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    ∃ β : k,
      capped 1 (-3) 0 (shiftMap 2 β F) ∧
      capped 1 (-3) 0 (shiftMap 2 β G) ∧
      RowAt (-(A : ℤ)) (B : ℤ) (shiftMap 2 β F) d0 gF ∧
      (∀ e ∈ (shiftMap 2 β F).coeff.support, e.2 ≤ p * a) ∧
      (∀ e ∈ (shiftMap 2 β G).coeff.support, e.2 ≤ q * a) ∧
      jac (shiftMap 2 β F) (shiftMap 2 β G) = single (0, 0) c := by
  have hpa_pos : 0 < p * a := Nat.mul_pos (by omega) ha
  have hunique : ∀ (F' G' : L k),
      RowAt (-(A : ℤ)) (B : ℤ) F' d0 gF → jac F' G' = single (0, 0) c →
      ∀ (r s : ℤ) (d : ℕ) (b : k[X]),
        0 < r → r + s ≤ 0 → 0 < d →
        r * ((p * (3 * a) : ℕ) : ℤ) + s * ((p * a : ℕ) : ℤ) = d →
        RowAt r s F' d b → b.natDegree = p * a → (∀ z : k, p ∣ b.rootMultiplicity z) →
        ¬ ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y := by
    intro F' G' hm' hj' r s d b hr hs hd hline hrow hdb hpdiv ⟨x, y, hx, hy, hxy⟩
    have hdiv_x := hdiv_full (b.rootMultiplicity x)
      (opposite_face_divisor hA (by omega) hd0 hd hr hs hm' hrow hdg hdb hline0 hline hx0 hy0 hxy0 hc hj' x)
      (hpdiv x)
    have hpos := (rootMultiplicity_pos hrow.nz).mpr hx
    have hlt := root_lt_of_two hrow.nz hx hy hxy x
    have hge := Nat.le_of_dvd hpos hdiv_x
    omega
  -- Step 1 -> 2
  have ⟨hcapF2, hcapG2⟩ := advance_slope_step (K := 3) (n := 1) hp hpq hcop ha (by decide) (by decide)
    hcorner hG_cap hG_corner hG_supp hc hj
    (fun r s d b hr hlo hd hline hrow hdb hpdiv =>
      hunique F G hmain hj r s d b hr (by omega) hd hline hrow hdb hpdiv)
  have hdeg2 : (topRow 1 (-2) ((p * (1 * a) : ℕ) : ℤ) F).natDegree = p * a := by
    have hprior : capped 1 (-1) (1 * ((p * (3 * a) : ℕ) : ℤ) + -1 * ((p * a : ℕ) : ℤ)) F := by
      simpa [sub_eq_add_neg] using hcorner.cap
    have hd := cut_degree (ρ := 1) (σ := -2) (by decide) (by decide) hprior (Or.inl (by decide)) hcorner.nz
    have hwt : 1 * ((p * (3 * a) : ℕ) : ℤ) + -2 * ((p * a : ℕ) : ℤ) = ((p * (1 * a) : ℕ) : ℤ) := by
      push_cast; ring
    rwa [hwt] at hd
  have hrow2 : RowAt 1 (-2) F (p * (1 * a)) (topRow 1 (-2) ((p * (1 * a) : ℕ) : ℤ) F) :=
    ⟨hcapF2, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hpdiv2 : ∀ z : k, p ∣ (topRow 1 (-2) ((p * (1 * a) : ℕ) : ℤ) F).rootMultiplicity z := by
    have hrow2' : RowAt 1 (-2) F (p * a * ((3 : ℤ) * 1 + -2).toNat)
        (topRow 1 (-2) ((p * (1 * a) : ℕ) : ℤ) F) := by
      have : p * a * ((3 : ℤ) * 1 + -2).toNat = p * (1 * a) := by
        rw [show ((3 : ℤ) * 1 + -2).toNat = 1 by decide]; ring
      rwa [this]
    exact (parallel_face_ratio (K := 3) (n := 1) hp hpq hcop ha (by decide) (by decide)
      (by decide) (by decide) (by decide) hrow2' hdeg2 hG_cap hG_corner hc hj).2
  have hone2 := hunique F G hmain hj 1 (-2) (p * (1 * a)) _ (by decide) (by decide)
    (by simpa [one_mul] using hpa_pos) (by push_cast; ring) hrow2 hdeg2 hpdiv2
  obtain ⟨β, hβ_ord⟩ := single_order hrow2.nz hdeg2 hone2
  have hcorner2 : AtCorner (shiftMap 2 β F) ((p * (3 * a) : ℕ) : ℤ) (p * a) 2 :=
    AtCorner.shift (x := ((p * (3 * a) : ℕ) : ℤ)) (n := 2) hrow2 (by push_cast; ring) hβ_ord
  have hmain2 : RowAt (-(A : ℤ)) (B : ℤ) (shiftMap 2 β F) d0 gF :=
    shiftMap_preserves_neg_face hA (by omega) hmain
  have hj2 : jac (shiftMap 2 β F) (shiftMap 2 β G) = single (0, 0) c := by
    rw [shiftMap_jac, hj, shiftMap_constant]
  obtain ⟨hG2_cap, hG2_supp, hG2_corner⟩ :=
    shiftMap_preserves_capped_and_corner (m := 2) β hcapG2 hG_supp hG_corner
  have hF_supp : ∀ e ∈ (shiftMap 2 β F).coeff.support, e.2 ≤ p * a :=
    (shiftMap_preserves_capped_and_corner (m := 2) β hcapF2 hF_supp0 hcorner.nz).2.1
  -- Step 2 -> 3
  have ⟨hcapF3, hcapG3⟩ := advance_slope_step (K := 3) (n := 2) hp hpq hcop ha (by decide) (by decide)
    hcorner2 hG2_cap hG2_corner hG2_supp hc hj2
    (fun r s d b hr hlo hd hline hrow hdb hpdiv =>
      hunique _ _ hmain2 hj2 r s d b hr (by omega) hd hline hrow hdb hpdiv)
  exact ⟨β, by simpa using hcapF3, by simpa using hcapG3, hmain2, hF_supp, hG2_supp, hj2⟩

/-- Full advance from slope `1` to slope `4` (`K = 4`) using `shiftMap 2 β` and `shiftMap 3 γ`. -/
theorem advance_to_four {F G : L k} {p q a A B d0 : ℕ} {gF : k[X]} {x0 y0 c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q) (ha : 0 < a)
    (hA : 0 < A) (hAB : 3 * A < B) (hd0 : 0 < d0)
    (hmain : RowAt (-(A : ℤ)) (B : ℤ) F d0 gF)
    (hdg : gF.natDegree = p * a)
    (hline0 : -(A : ℤ) * ((p * (4 * a) : ℕ) : ℤ) + (B : ℤ) * ((p * a : ℕ) : ℤ) = d0)
    (hx0 : gF.IsRoot x0) (hy0 : gF.IsRoot y0) (hxy0 : x0 ≠ y0)
    (hdiv_full : ∀ m : ℕ, d0 ∣ (B - A) * m → p ∣ m → p * a ∣ m)
    (hcorner : AtCorner F ((p * (4 * a) : ℕ) : ℤ) (p * a) 1)
    (hF_supp0 : ∀ e ∈ F.coeff.support, e.2 ≤ p * a)
    (hG_cap : capped 1 (-1) ((q * (3 * a) : ℕ) : ℤ) G)
    (hG_corner : G.coeff ((q * (4 * a) : ℕ), q * a) ≠ 0)
    (hG_supp : ∀ e ∈ G.coeff.support, e.2 ≤ q * a)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    ∃ β γ : k,
      let F2 := shiftMap 3 γ (shiftMap 2 β F)
      let G2 := shiftMap 3 γ (shiftMap 2 β G)
      capped 1 (-4) 0 F2 ∧
      capped 1 (-4) 0 G2 ∧
      RowAt (-(A : ℤ)) (B : ℤ) F2 d0 gF ∧
      (∀ e ∈ F2.coeff.support, e.2 ≤ p * a) ∧
      (∀ e ∈ G2.coeff.support, e.2 ≤ q * a) ∧
      jac F2 G2 = single (0, 0) c := by
  have hpa_pos : 0 < p * a := Nat.mul_pos (by omega) ha
  have hunique : ∀ (F' G' : L k),
      RowAt (-(A : ℤ)) (B : ℤ) F' d0 gF → jac F' G' = single (0, 0) c →
      ∀ (r s : ℤ) (d : ℕ) (b : k[X]),
        0 < r → r + s ≤ 0 → 0 < d →
        r * ((p * (4 * a) : ℕ) : ℤ) + s * ((p * a : ℕ) : ℤ) = d →
        RowAt r s F' d b → b.natDegree = p * a → (∀ z : k, p ∣ b.rootMultiplicity z) →
        ¬ ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y := by
    intro F' G' hm' hj' r s d b hr hs hd hline hrow hdb hpdiv ⟨x, y, hx, hy, hxy⟩
    have hdiv_x := hdiv_full (b.rootMultiplicity x)
      (opposite_face_divisor hA (by omega) hd0 hd hr hs hm' hrow hdg hdb hline0 hline hx0 hy0 hxy0 hc hj' x)
      (hpdiv x)
    have hpos := (rootMultiplicity_pos hrow.nz).mpr hx
    have hlt := root_lt_of_two hrow.nz hx hy hxy x
    have hge := Nat.le_of_dvd hpos hdiv_x
    omega
  -- Step 1 -> 2
  have ⟨hcapF2, hcapG2⟩ := advance_slope_step (K := 4) (n := 1) hp hpq hcop ha (by decide) (by decide)
    hcorner hG_cap hG_corner hG_supp hc hj
    (fun r s d b hr hlo hd hline hrow hdb hpdiv =>
      hunique F G hmain hj r s d b hr (by omega) hd hline hrow hdb hpdiv)
  have hdeg2 : (topRow 1 (-2) ((p * (2 * a) : ℕ) : ℤ) F).natDegree = p * a := by
    have hprior : capped 1 (-1) (1 * ((p * (4 * a) : ℕ) : ℤ) + -1 * ((p * a : ℕ) : ℤ)) F := by
      simpa [sub_eq_add_neg] using hcorner.cap
    have hd := cut_degree (ρ := 1) (σ := -2) (by decide) (by decide) hprior (Or.inl (by decide)) hcorner.nz
    have hwt : 1 * ((p * (4 * a) : ℕ) : ℤ) + -2 * ((p * a : ℕ) : ℤ) = ((p * (2 * a) : ℕ) : ℤ) := by
      push_cast; ring
    rwa [hwt] at hd
  have hrow2 : RowAt 1 (-2) F (p * (2 * a)) (topRow 1 (-2) ((p * (2 * a) : ℕ) : ℤ) F) :=
    ⟨hcapF2, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hpdiv2 : ∀ z : k, p ∣ (topRow 1 (-2) ((p * (2 * a) : ℕ) : ℤ) F).rootMultiplicity z := by
    have hrow2' : RowAt 1 (-2) F (p * a * ((4 : ℤ) * 1 + -2).toNat)
        (topRow 1 (-2) ((p * (2 * a) : ℕ) : ℤ) F) := by
      have : p * a * ((4 : ℤ) * 1 + -2).toNat = p * (2 * a) := by
        rw [show ((4 : ℤ) * 1 + -2).toNat = 2 by decide]; ring
      rwa [this]
    exact (parallel_face_ratio (K := 4) (n := 1) hp hpq hcop ha (by decide) (by decide)
      (by decide) (by decide) (by decide) hrow2' hdeg2 hG_cap hG_corner hc hj).2
  have hone2 := hunique F G hmain hj 1 (-2) (p * (2 * a)) _ (by decide) (by decide)
    (by have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < 2 * a); omega) (by push_cast; ring) hrow2 hdeg2 hpdiv2
  obtain ⟨β, hβ_ord⟩ := single_order hrow2.nz hdeg2 hone2
  have hcorner2 : AtCorner (shiftMap 2 β F) ((p * (4 * a) : ℕ) : ℤ) (p * a) 2 :=
    AtCorner.shift (x := ((p * (4 * a) : ℕ) : ℤ)) (n := 2) hrow2 (by push_cast; ring) hβ_ord
  have hmain2 : RowAt (-(A : ℤ)) (B : ℤ) (shiftMap 2 β F) d0 gF :=
    shiftMap_preserves_neg_face hA (by omega) hmain
  have hj2 : jac (shiftMap 2 β F) (shiftMap 2 β G) = single (0, 0) c := by
    rw [shiftMap_jac, hj, shiftMap_constant]
  obtain ⟨hG2_cap, hG2_supp, hG2_corner⟩ :=
    shiftMap_preserves_capped_and_corner (m := 2) β hcapG2 hG_supp hG_corner
  have hF2_supp : ∀ e ∈ (shiftMap 2 β F).coeff.support, e.2 ≤ p * a :=
    (shiftMap_preserves_capped_and_corner (m := 2) β hcapF2 hF_supp0 hcorner.nz).2.1
  -- Step 2 -> 3
  have ⟨hcapF3, hcapG3⟩ := advance_slope_step (K := 4) (n := 2) hp hpq hcop ha (by decide) (by decide)
    hcorner2 hG2_cap hG2_corner hG2_supp hc hj2
    (fun r s d b hr hlo hd hline hrow hdb hpdiv =>
      hunique _ _ hmain2 hj2 r s d b hr (by omega) hd hline hrow hdb hpdiv)
  have hdeg3 : (topRow 1 (-3) ((p * (1 * a) : ℕ) : ℤ) (shiftMap 2 β F)).natDegree = p * a := by
    have hprior : capped 1 (-2) (1 * ((p * (4 * a) : ℕ) : ℤ) + -2 * ((p * a : ℕ) : ℤ)) (shiftMap 2 β F) := by
      simpa [sub_eq_add_neg] using hcorner2.cap
    have hd := cut_degree (ρ := 1) (σ := -3) (by decide) (by decide) hprior (Or.inl (by decide)) hcorner2.nz
    have hwt : 1 * ((p * (4 * a) : ℕ) : ℤ) + -3 * ((p * a : ℕ) : ℤ) = ((p * (1 * a) : ℕ) : ℤ) := by
      push_cast; ring
    rwa [hwt] at hd
  have hrow3 : RowAt 1 (-3) (shiftMap 2 β F) (p * (1 * a))
      (topRow 1 (-3) ((p * (1 * a) : ℕ) : ℤ) (shiftMap 2 β F)) :=
    ⟨hcapF3, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hpdiv3 : ∀ z : k, p ∣ (topRow 1 (-3) ((p * (1 * a) : ℕ) : ℤ) (shiftMap 2 β F)).rootMultiplicity z := by
    have hrow3' : RowAt 1 (-3) (shiftMap 2 β F) (p * a * ((4 : ℤ) * 1 + -3).toNat)
        (topRow 1 (-3) ((p * (1 * a) : ℕ) : ℤ) (shiftMap 2 β F)) := by
      have : p * a * ((4 : ℤ) * 1 + -3).toNat = p * (1 * a) := by
        rw [show ((4 : ℤ) * 1 + -3).toNat = 1 by decide]; ring
      rwa [this]
    exact (parallel_face_ratio (K := 4) (n := 2) hp hpq hcop ha (by decide) (by decide)
      (by decide) (by decide) (by decide) hrow3' hdeg3 hG2_cap hG2_corner hc hj2).2
  have hone3 := hunique _ _ hmain2 hj2 1 (-3) (p * (1 * a)) _ (by decide) (by decide)
    (by simpa [one_mul] using hpa_pos) (by push_cast; ring) hrow3 hdeg3 hpdiv3
  obtain ⟨γ, hγ_ord⟩ := single_order hrow3.nz hdeg3 hone3
  have hcorner3 : AtCorner (shiftMap 3 γ (shiftMap 2 β F)) ((p * (4 * a) : ℕ) : ℤ) (p * a) 3 :=
    AtCorner.shift (x := ((p * (4 * a) : ℕ) : ℤ)) (n := 3) hrow3 (by push_cast; ring) hγ_ord
  have hmain3 : RowAt (-(A : ℤ)) (B : ℤ) (shiftMap 3 γ (shiftMap 2 β F)) d0 gF :=
    shiftMap_preserves_neg_face hA (by omega) hmain2
  have hj3 : jac (shiftMap 3 γ (shiftMap 2 β F)) (shiftMap 3 γ (shiftMap 2 β G)) = single (0, 0) c := by
    rw [shiftMap_jac, hj2, shiftMap_constant]
  obtain ⟨hG3_cap, hG3_supp, hG3_corner⟩ :=
    shiftMap_preserves_capped_and_corner (m := 3) γ hcapG3 hG2_supp hG2_corner
  have hF3_supp : ∀ e ∈ (shiftMap 3 γ (shiftMap 2 β F)).coeff.support, e.2 ≤ p * a :=
    (shiftMap_preserves_capped_and_corner (m := 3) γ hcapF3 hF2_supp hcorner2.nz).2.1
  -- Step 3 -> 4
  have ⟨hcapF4, hcapG4⟩ := advance_slope_step (K := 4) (n := 3) hp hpq hcop ha (by decide) (by decide)
    hcorner3 hG3_cap hG3_corner hG3_supp hc hj3
    (fun r s d b hr hlo hd hline hrow hdb hpdiv =>
      hunique _ _ hmain3 hj3 r s d b hr (by omega) hd hline hrow hdb hpdiv)
  exact ⟨β, γ, by simpa using hcapF4, by simpa using hcapG4, hmain3, hF3_supp, hG3_supp, hj3⟩

end RotateFaceAndOpposite

section TurnKRealize

/-- General grid turn `(x, j) ↦ (K*j - x, j)` turning a `capped 1 (-K) 0` Laurent polygon
into an honest polynomial in `k[Y][X]`. -/
def gridK (K : ℕ) : (ℤ × ℕ) →+ (ℤ × ℕ) where
  toFun p := ((K : ℤ) * (p.2 : ℤ) - p.1, p.2)
  map_zero' := by simp
  map_add' := by intro p q; simp; ring

def turnK (K : ℕ) : L k →+* L k := mapDomainRingHom k (gridK K)

theorem turnSingleK (K : ℕ) (x : ℤ) (i : ℕ) (a : k) :
    turnK K (single (x, i) a) = single ((K : ℤ) * (i : ℤ) - x, i) a := mapDomain_single

theorem turnJacK (K : ℕ) (hK : 2 ≤ K) (F G : L k) :
    jac (turnK K F) (turnK K G) = single (((K - 2 : ℕ) : ℤ), 0) (-1 : k) * turnK K (jac F G) := by
  have atom : ∀ (x y : ℤ) (i j : ℕ) (a b : k),
      jac (turnK K (single (x, i) a)) (turnK K (single (y, j) b)) =
        single (((K - 2 : ℕ) : ℤ), 0) (-1 : k) * turnK K (jac (single (x, i) a) (single (y, j) b)) := by
    intro x y i j a b
    rw [turnSingleK, turnSingleK, jac_two_terms, jac_two_terms, turnSingleK, single_mul_single]
    simp only [Prod.mk_add_mk, Nat.zero_add]
    by_cases h : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp
    · congr 1
      · congr 1
        rw [Nat.cast_sub (show 1 ≤ i + j by omega), Nat.cast_sub hK]
        push_cast; ring
      · push_cast; ring
  have left (A B D : L k) : jac (A + B) D = jac A D + jac B D := by
    simp only [jac, dx_add, dy_add, add_mul]; abel
  have right (A B D : L k) : jac A (B + D) = jac A B + jac A D := by
    simp only [jac, dx_add, dy_add, mul_add]; abel
  have dx0 : dx (0 : L k) = 0 := by simp [dx]
  have dy0 : dy (0 : L k) = 0 := by simp [dy]
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [jac, dx0, dy0]
  | add A B ihA ihB => rw [map_add, left, left, map_add, mul_add, ihA, ihB]
  | single e a =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp [jac, dx0, dy0]
    | add A B ihA ihB => rw [map_add, right, right, map_add, mul_add, ihA, ihB]
    | single f b => exact atom e.1 f.1 e.2 f.2 a b

def insertK : Polynomial (Polynomial k) →+* L k :=
  eval₂RingHom (eval₂RingHom singleZeroRingHom (single (0, 1) 1)) (single (1, 0) 1)

theorem insertMonoK (i j : ℕ) (a : k) :
    insertK (monomial i (monomial j a)) = single ((i : ℤ), j) a := by
  rw [insertK, coe_eval₂RingHom, eval₂_monomial, coe_eval₂RingHom, eval₂_monomial,
    single_pow, single_pow, show (singleZeroRingHom : k →+* L k) a = single 0 a from rfl,
    single_mul_single, single_mul_single]
  have e₁ : i • ((1, 0) : ℤ × ℕ) = ((i : ℤ), 0) := by
    change (i • (1 : ℤ), i • (0 : ℕ)) = _; simp [nsmul_eq_mul]
  have e₂ : j • ((0, 1) : ℤ × ℕ) = (0, j) := by
    change (j • (0 : ℤ), j • (1 : ℕ)) = _; simp [nsmul_eq_mul]
  simp [e₁, e₂]

private theorem planeIndK (R : Polynomial (Polynomial k) → Prop)
    (add : ∀ P Q, R P → R Q → R (P + Q))
    (mono : ∀ i j a, R (monomial i (monomial j a))) (P) : R P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => exact add P Q hp hq
  | monomial i c =>
    induction c using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add _ _ hp hq
    | monomial j a => exact mono i j a

theorem insertCoeffK (P : Polynomial (Polynomial k)) (m n : ℕ) :
    (insertK P).coeff ((m : ℤ), n) = (P.coeff m).coeff n := by
  induction P using planeIndK with
  | add P Q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | mono i j a =>
    rw [insertMonoK, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial_apply]
    by_cases e : i = m
    · simp [e, Finsupp.single_apply]
    · simp [e]

theorem insertK_injective : Function.Injective (insertK (k := k)) := by
  intro P Q h
  ext m n
  rw [← insertCoeffK, ← insertCoeffK, h]

theorem insertJacK (P Q : Polynomial (Polynomial k)) :
    insertK (jac9 P Q) = jac (insertK P) (insertK Q) := by
  have d (p : Polynomial (Polynomial k)) :
      insertK p.derivative = dx (insertK p) ∧ insertK (dy9 p) = dy (insertK p) := by
    induction p using planeIndK with
    | add p q hp hq =>
      have dadd : dy9 (p + q) = dy9 p + dy9 q := by
        ext n
        rw [dyCoeff9, Polynomial.coeff_add, Polynomial.coeff_add, dyCoeff9, dyCoeff9, map_add]
      simp only [dadd, map_add, dx_add, dy_add, hp, hq, and_self]
    | mono i j a =>
      have e : dy9 (monomial i (monomial j a)) = monomial i (derivative (monomial j a)) := by
        rw [dy9, sum_monomial_index]; simp
      rw [e, derivative_monomial, derivative_monomial, ← C_eq_natCast, monomial_mul_C,
        insertMonoK, insertMonoK, insertMonoK, dx_single, dy_single]
      by_cases h : i = 0
      · simp [h, mul_comm]
      · simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), mul_comm]
  rw [jac9, map_sub, map_mul, map_mul, (d P).1, (d Q).1, (d P).2, (d Q).2, jac]

theorem realizeK (K : ℕ) (F : L k) (hcap : capped 1 (-(K : ℤ)) 0 F) :
    ∃ P : Polynomial (Polynomial k), insertK P = turnK K F ∧
      ∀ i j : ℕ, (P.coeff i).coeff j = F.coeff ((K : ℤ) * (j : ℤ) - i, j) := by
  have hpos : ∀ e ∈ F.coeff.support, e.1 ≤ (K : ℤ) * (e.2 : ℤ) := by
    intro e he; have h := hcap e he; simp only [wt, one_mul, neg_mul] at h; omega
  let P : Polynomial (Polynomial k) :=
    F.coeff.sum (fun e c => monomial ((K : ℤ) * (e.2 : ℤ) - e.1).toNat (monomial e.2 c))
  have hep : insertK P = turnK K F := by
    dsimp only [P]
    conv_rhs => rw [← sum_coeff_single F]
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨x, i⟩ hi
    rw [insertMonoK, turnSingleK, Int.toNat_of_nonneg (sub_nonneg.mpr (hpos _ hi))]
  refine ⟨P, hep, fun i j => ?_⟩
  have inj : Function.Injective (gridK K) := by
    rintro ⟨x, m⟩ ⟨y, n⟩ h
    change ((K : ℤ) * (m : ℤ) - x, m) = ((K : ℤ) * (n : ℤ) - y, n) at h
    obtain ⟨ee, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (by dsimp; omega) rfl
  rw [← insertCoeffK, hep]
  have h : (turnK K F).coeff (gridK K ((K : ℤ) * (j : ℤ) - i, j)) = F.coeff ((K : ℤ) * (j : ℤ) - i, j) :=
    Finsupp.mapDomain_apply_of_injective inj F.coeff _
  have ee : gridK K ((K : ℤ) * (j : ℤ) - i, j) = ((i : ℤ), j) := by
    change ((K : ℤ) * (j : ℤ) - ((K : ℤ) * (j : ℤ) - i), j) = _
    rw [sub_sub_cancel]
  rwa [ee] at h

theorem realizeK_jac {K : ℕ} {F G : L k} {P Q : Polynomial (Polynomial k)} {c : k}
    (hK : 2 ≤ K) (hP : insertK P = turnK K F) (hQ : insertK Q = turnK K G)
    (hj : jac F G = single (0, 0) c) :
    jac9 P Q = monomial (K - 2) (C (-c)) := by
  apply insertK_injective
  rw [insertJacK, hP, hQ, turnJacK K hK, hj, turnSingleK]
  simp only [Nat.cast_zero, mul_zero, sub_zero, single_mul_single, Prod.mk_add_mk, add_zero,
    neg_one_mul]
  rw [← Polynomial.monomial_zero_left, insertMonoK]

end TurnKRealize

end BlueWindowClass

