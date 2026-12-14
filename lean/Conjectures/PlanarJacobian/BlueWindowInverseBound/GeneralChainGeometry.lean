import Conjectures.PlanarJacobian.BlueWindowInverseBound.GeneralStandard
import Conjectures.PlanarJacobian.BlueWindowInverseBound.GeneralChains
import Conjectures.PlanarJacobian.DegreeWindowReduction

noncomputable section
namespace BlueWindowClass.Chain

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k]

section RootFacePQ

variable {P Q f : k[X]} {ρ σ : ℤ} {h p q v : ℕ}

private theorem power_grid_aux [CharZero k] {u n : ℕ} {iu : ℤ}
    (hf : f.natDegree = v) (hn : n ∈ f.support)
    (hoff : ¬ ∃ i : ℤ, ρ * i + σ * n = h)
    (hmax : ∀ t ∈ f.support, n < t → ∃ i : ℤ, ρ * i + σ * t = h)
    (hu : ρ * iu + σ * v = h) :
    ∀ m : ℕ, 1 ≤ m →
      (∀ s ∈ (f ^ m).support, (m - 1) * v + n < s → ∃ i : ℤ, ρ * i + σ * s = m * (h : ℤ)) ∧
      (f ^ m).coeff ((m - 1) * v + n) = (m : k) * (f.coeff v) ^ (m - 1) * f.coeff n := by
  have hnv : n < v := by
    have hle : n ≤ v := hf ▸ le_natDegree_of_mem_supp n hn
    by_contra! hge
    have heq : n = v := by omega
    exact hoff ⟨iu, by rw [heq]; exact hu⟩
  have hfnz : f ≠ 0 := by
    intro hz; simp [hz] at hn
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.sub_self, zero_mul, zero_add, pow_one, Nat.cast_one, pow_zero, mul_one, one_mul]
      exact ⟨fun s hs hgt => by simpa using hmax s hs hgt, trivial⟩
    | succ m =>
      obtain ⟨ih_grid, ih_coeff⟩ := ih (by omega)
      have hdeg_pow : (f ^ (m + 1)).natDegree = (m + 1) * v := by
        rw [natDegree_pow, hf]
      have hlead_pow : (f ^ (m + 1)).coeff ((m + 1) * v) = (f.coeff v) ^ (m + 1) := by
        have h1 : (f ^ (m + 1)).leadingCoeff = f.leadingCoeff ^ (m + 1) := leadingCoeff_pow f (m + 1)
        rwa [Polynomial.leadingCoeff, hdeg_pow, Polynomial.leadingCoeff, hf] at h1
      have hpow_succ : f ^ (m + 2) = f ^ (m + 1) * f := pow_succ f (m + 1)
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub1]
      rw [hsub0] at ih_grid ih_coeff
      constructor
      · intro s hs hgt
        rw [hpow_succ, Polynomial.mem_support_iff, Polynomial.coeff_mul] at hs
        have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal s, (f ^ (m + 1)).coeff x.1 * f.coeff x.2 ≠ 0 := by
          by_contra! hall
          exact hs (Finset.sum_eq_zero hall)
        obtain ⟨⟨a, b⟩, hab, hne⟩ := hex
        have hsum : a + b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
        have ha_le : a ≤ (m + 1) * v := hdeg_pow ▸ le_natDegree_of_ne_zero ha
        have hb_le : b ≤ v := hf ▸ le_natDegree_of_ne_zero hb
        have hmv : (m + 1) * v = m * v + v := by ring
        have ha_gt : m * v + n < a := by omega
        have hb_gt : n < b := by omega
        obtain ⟨ia, hia⟩ := ih_grid a (mem_support_iff.mpr ha) ha_gt
        obtain ⟨ib, hib⟩ := hmax b (mem_support_iff.mpr hb) hb_gt
        refine ⟨ia + ib, ?_⟩
        have hsumZ : (s : ℤ) = (a : ℤ) + b := by exact_mod_cast hsum.symm
        rw [hsumZ]
        push_cast at hia ⊢
        linear_combination hia + hib
      · rw [hpow_succ, Polynomial.coeff_mul]
        let p1 : ℕ × ℕ := ((m + 1) * v, n)
        let p2 : ℕ × ℕ := (m * v + n, v)
        have hp12 : p1 ≠ p2 := by
          intro eq
          have h2 := congrArg Prod.snd eq
          dsimp only [p1, p2] at h2
          omega
        have hp1_mem : p1 ∈ Finset.HasAntidiagonal.antidiagonal ((m + 1) * v + n) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
        have hp2_mem : p2 ∈ Finset.HasAntidiagonal.antidiagonal ((m + 1) * v + n) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)
        have hsum_pair :
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((m + 1) * v + n), (f ^ (m + 1)).coeff x.1 * f.coeff x.2 =
              (f ^ (m + 1)).coeff p1.1 * f.coeff p1.2 + (f ^ (m + 1)).coeff p2.1 * f.coeff p2.2 := by
          rw [← Finset.sum_pair (f := fun x : ℕ × ℕ => (f ^ (m + 1)).coeff x.1 * f.coeff x.2) hp12]
          symm
          apply Finset.sum_subset
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro ⟨a, b⟩ hab hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hsum : a + b = (m + 1) * v + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
            have hmv : (m + 1) * v = m * v + v := by ring
            by_contra hne
            obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hne
            have ha_le : a ≤ (m + 1) * v := hdeg_pow ▸ le_natDegree_of_ne_zero ha
            have hb_le : b ≤ v := hf ▸ le_natDegree_of_ne_zero hb
            have ha_gt : m * v + n < a := by
              by_contra! hle
              have heq : b = v ∧ a = m * v + n := by omega
              exact hnot.2 (Prod.ext heq.2 heq.1)
            have hb_gt : n < b := by
              by_contra! hle
              have heq : a = (m + 1) * v ∧ b = n := by omega
              exact hnot.1 (Prod.ext heq.1 heq.2)
            obtain ⟨ia, hia⟩ := ih_grid a (mem_support_iff.mpr ha) ha_gt
            obtain ⟨ib, hib⟩ := hmax b (mem_support_iff.mpr hb) hb_gt
            apply hoff
            refine ⟨ia + ib - (m + 1 : ℤ) * iu, ?_⟩
            have hsumZ : (a : ℤ) + b = ((m + 1 : ℕ) : ℤ) * v + n := by exact_mod_cast hsum
            push_cast at hia hsumZ ⊢
            linear_combination hia + hib - ((m : ℤ) + 1) * hu - σ * hsumZ
        rw [hsum_pair]
        dsimp only [p1, p2]
        rw [hlead_pow, ih_coeff]
        push_cast
        ring

theorem power_grid_pq [CharZero k] {u : ℤ} {a : k} (hp : 0 < p) (ha : a ≠ 0)
    (df : f.natDegree = v) (hP : P = C a * f ^ p) (ht : ρ * u + σ * v = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = p * (h : ℤ)) :
    ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  classical
  intro j hj
  by_contra bad
  let gaps := f.support.filter (fun t : ℕ => ¬ ∃ i : ℤ, ρ * i + σ * t = h)
  have nonempty : gaps.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, bad⟩⟩
  let n := gaps.max' nonempty
  obtain ⟨hn, off⟩ := Finset.mem_filter.mp (show n ∈ gaps from Finset.max'_mem _ _)
  have hmax : ∀ t ∈ f.support, n < t → ∃ i : ℤ, ρ * i + σ * t = h := by
    intro t ht hlt
    by_contra hbad
    have hmem : t ∈ gaps := Finset.mem_filter.mpr ⟨ht, hbad⟩
    exact hlt.not_ge (Finset.le_max' gaps t hmem)
  have hcoeff := (power_grid_aux (u := 0) (iu := u) df hn off hmax ht p hp).2
  have hfnz : f ≠ 0 := by intro hz; simp [hz] at hn
  have hlead_ne : f.coeff v ≠ 0 := by rw [← df]; exact leadingCoeff_ne_zero.mpr hfnz
  have hpnz : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hmemP : (p - 1) * v + n ∈ P.support := by
    rw [mem_support_iff, hP, coeff_C_mul, hcoeff]
    exact mul_ne_zero ha (mul_ne_zero (mul_ne_zero hpnz (pow_ne_zero _ hlead_ne))
      (mem_support_iff.mp hn))
  obtain ⟨x, hx⟩ := gp _ hmemP
  apply off
  refine ⟨x - ((p - 1 : ℕ) : ℤ) * u, ?_⟩
  have h1 : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp
  have h1Z : (p : ℤ) - ((p - 1 : ℕ) : ℤ) = 1 := by omega
  push_cast at hx ⊢
  linear_combination hx - ((p - 1 : ℕ) : ℤ) * ht + (h : ℤ) * h1Z

private theorem rootMultiplicity_prod_linear [DecidableEq k] {S : Finset k} (e : k → ℕ) (x : k) :
    (∏ y ∈ S, (X - C y) ^ e y).rootMultiplicity x = if x ∈ S then e x else 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp [rootMultiplicity_eq_zero, IsRoot]
  | insert a s ha ih =>
    have hprod_ne : (∏ y ∈ s, (X - C y) ^ e y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun y _ => pow_ne_zero _ (X_sub_C_ne_zero y)
    have hfac_ne : ((X - C a) ^ e a : k[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
    rw [Finset.prod_insert ha, rootMultiplicity_mul (mul_ne_zero hfac_ne hprod_ne), ih]
    have hpow : ((X - C a) ^ e a : k[X]).rootMultiplicity x = if x = a then e a else 0 := by
      induction e a with
      | zero => simp [rootMultiplicity_eq_zero, IsRoot]
      | succ n ihn =>
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (X_sub_C_ne_zero a)), ihn,
          rootMultiplicity_X_sub_C]
        split_ifs <;> omega
    rw [hpow]
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [hxa]

private theorem rootMultiplicity_pow_eq (g : k[X]) (hg : g ≠ 0) (m : ℕ) (x : k) :
    (g ^ m).rootMultiplicity x = m * g.rootMultiplicity x := by
  induction m with
  | zero => simp [rootMultiplicity_eq_zero, IsRoot]
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hg) hg), ih, Nat.succ_mul]

theorem face_root_pq [CharZero k] [IsAlgClosed k]
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hv : 0 < v)
    (dP : P.natDegree = p * v) (dQ : Q.natDegree = q * v)
    (comm : C (p : k) * P * Q.derivative = C (q : k) * P.derivative * Q) :
    ∃ (f : k[X]) (a b : k), f.natDegree = v ∧ a ≠ 0 ∧ b ≠ 0 ∧
      P = C a * f ^ p ∧ Q = C b * f ^ q := by
  classical
  have np : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [dP]; exact Nat.mul_pos hp hv)
  have nq : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [dQ]; exact Nat.mul_pos hq hv)
  have par : parallelRow p P q Q := by
    unfold parallelRow
    linear_combination comm
  have hmult : ∀ x : k, p * Q.rootMultiplicity x = q * P.rootMultiplicity x :=
    fun x => par.multiplicity hp np nq x
  have hpdvd : ∀ x : k, p ∣ P.rootMultiplicity x := fun x =>
    hcop.dvd_of_dvd_mul_left ⟨Q.rootMultiplicity x, (hmult x).symm⟩
  let f : k[X] := ∏ x ∈ P.roots.toFinset, (X - C x) ^ (P.rootMultiplicity x / p)
  have hmonic : f.Monic :=
    monic_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow _)
  have hf_ne : f ≠ 0 := hmonic.ne_zero
  have hf_rm : ∀ x : k, f.rootMultiplicity x = P.rootMultiplicity x / p := by
    intro x
    dsimp only [f]
    rw [rootMultiplicity_prod_linear]
    split_ifs with hx
    · rfl
    · have h0 : P.rootMultiplicity x = 0 := by
        rw [Multiset.mem_toFinset, mem_roots np] at hx
        exact rootMultiplicity_eq_zero hx
      simp [h0]
  have hfp_roots : (f ^ p).roots = P.roots := by
    ext x
    rw [count_roots, count_roots, rootMultiplicity_pow_eq f hf_ne p x, hf_rm x,
      Nat.mul_div_cancel' (hpdvd x)]
  have hPeq : P = C P.leadingCoeff * f ^ p := by
    have h1 := (IsAlgClosed.splits P).eq_prod_roots
    have h2 := (IsAlgClosed.splits (f ^ p)).eq_prod_roots
    rw [hfp_roots, (hmonic.pow p).leadingCoeff, map_one, one_mul] at h2
    conv_lhs => rw [h1, ← h2]
  have hdf : f.natDegree = v := by
    have h1 := congrArg natDegree hPeq
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr np), natDegree_pow, dP] at h1
    exact Nat.eq_of_mul_eq_mul_left hp h1.symm
  have hQeq : Q = C Q.leadingCoeff * f ^ q := by
    have hroots_eq : Q.roots = (f ^ q).roots := by
      ext x
      rw [count_roots, count_roots, rootMultiplicity_pow_eq f hf_ne q x, hf_rm x]
      have hm := hmult x
      have hdvd := hpdvd x
      have h1 : p * (q * (P.rootMultiplicity x / p)) = q * P.rootMultiplicity x := by
        rw [Nat.mul_left_comm, Nat.mul_div_cancel' hdvd]
      exact Nat.eq_of_mul_eq_mul_left hp (hm.trans h1.symm)
    have h1 := (IsAlgClosed.splits Q).eq_prod_roots
    have h2 := (IsAlgClosed.splits (f ^ q)).eq_prod_roots
    rw [← hroots_eq, (hmonic.pow q).leadingCoeff, map_one, one_mul] at h2
    conv_lhs => rw [h1, ← h2]
  exact ⟨f, P.leadingCoeff, Q.leadingCoeff, hdf,
    leadingCoeff_ne_zero.mpr np, leadingCoeff_ne_zero.mpr nq, hPeq, hQeq⟩

theorem root_low_pq {a b : k} (hp : 0 < p) (hq : 0 < q) (ha : a ≠ 0) (hb : b ≠ 0) (nf : f ≠ 0)
    (hP : P = C a * f ^ p) (hQ : Q = C b * f ^ q)
    (other : (∃ j ∈ P.support, j < p * v) ∨ (∃ j ∈ Q.support, j < q * v)) :
    f.rootMultiplicity 0 < v := by
  have hpow_ord : ∀ (n : ℕ), (f ^ n).rootMultiplicity 0 = n * f.rootMultiplicity 0 := by
    intro n
    induction n with
    | zero => simp [rootMultiplicity_eq_zero, IsRoot]
    | succ n ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ nf) nf), ih, Nat.succ_mul]
  rcases other with ⟨j, hj, lt⟩ | ⟨j, hj, lt⟩
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree', hP, rootMultiplicity_C_mul ha, hpow_ord] at bound
    exact Nat.lt_of_mul_lt_mul_left (bound.trans_lt lt)
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree', hQ, rootMultiplicity_C_mul hb, hpow_ord] at bound
    exact Nat.lt_of_mul_lt_mul_left (bound.trans_lt lt)

theorem row_commute_pq [CharZero k] {P Q : L k} {c : k} {d : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (lt : ρ + σ < ((p + q : ℕ) : ℤ) * (d : ℤ))
    (cp : capped ρ σ ((p * d : ℕ) : ℤ) P) (cq : capped ρ σ ((q * d : ℕ) : ℤ) Q)
    (hj : jac P Q = single (0, 0) c) :
    C (p : k) * topRow ρ σ ((p * d : ℕ) : ℤ) P * (topRow ρ σ ((q * d : ℕ) : ℤ) Q).derivative =
      C (q : k) * (topRow ρ σ ((p * d : ℕ) : ℤ) P).derivative * topRow ρ σ ((q * d : ℕ) : ℤ) Q := by
  have hne : wt ρ σ (0, 0) ≠ ((p * d : ℕ) : ℤ) + ((q * d : ℕ) : ℤ) - (ρ + σ) := by
    simp only [wt, Nat.cast_zero, mul_zero, add_zero]
    have hsum : ((p * d : ℕ) : ℤ) + ((q * d : ℕ) : ℤ) = ((p + q : ℕ) : ℤ) * (d : ℤ) := by
      push_cast; ring
    omega
  have eq := topRow_jac cp cq
  rw [hj, topRow_single, ite_eq_right hne, mul_zero] at eq
  have hd_ne : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have eq' : C (d : k) * (C (p : k) * topRow ρ σ ((p * d : ℕ) : ℤ) P *
      (topRow ρ σ ((q * d : ℕ) : ℤ) Q).derivative -
      C (q : k) * (topRow ρ σ ((p * d : ℕ) : ℤ) P).derivative *
      topRow ρ σ ((q * d : ℕ) : ℤ) Q) = 0 := by
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, map_mul] at eq ⊢
    linear_combination -eq
  have hzero := (mul_eq_zero.mp eq').resolve_left (C_ne_zero.mpr hd_ne)
  exact sub_eq_zero.mp hzero

theorem common_face_grid_pq [CharZero k] [IsAlgClosed k] {u : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hv : 0 < v)
    (dP : P.natDegree = p * v) (dQ : Q.natDegree = q * v)
    (comm : C (p : k) * P * Q.derivative = C (q : k) * P.derivative * Q)
    (ht : ρ * u + σ * v = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = p * (h : ℤ))
    (gq : ∀ j ∈ Q.support, ∃ i : ℤ, ρ * i + σ * j = q * (h : ℤ))
    (other : (∃ j ∈ P.support, j < p * v) ∨ (∃ j ∈ Q.support, j < q * v)) :
    ∃ (f : k[X]) (a b : k), f.natDegree = v ∧ a ≠ 0 ∧ b ≠ 0 ∧
      P = C a * f ^ p ∧ Q = C b * f ^ q ∧ f.rootMultiplicity 0 < v ∧
      ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  obtain ⟨f, a, b, deg, ha, hb, hP, hQ⟩ := face_root_pq hp hq hcop hv dP dQ comm
  have nf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  exact ⟨f, a, b, deg, ha, hb, hP, hQ, root_low_pq hp hq ha hb nf hP hQ other,
    power_grid_pq hp ha deg hP ht gp⟩

end RootFacePQ

section ChainGeometryPQ

variable [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {s : State} {r t ρ σ : ℤ} {p q d D a b dx dy g : ℕ}
variable {scale c x y : k} {f R : k[X]}

theorem power_companion (hp_pos : 0 < p) (hr : ρ ≠ 0) (sum : ρ + σ = (D : ℤ)) (pd : 0 < d)
    (hrow : RowAt ρ σ P (p * d) (C scale * f ^ p))
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c) :
    f ≠ 0 ∧ ∃ w : k[X],
      C (d : k) * f * w.derivative - C (D : k) * f.derivative * w = C (ρ : k) * f ∧
      ∃ i : ℤ, ρ * i + σ * w.natDegree = (D : ℤ) := by
  have nz : topRow ρ σ ((p * d : ℕ) : ℤ) P ≠ 0 := by rw [hrow.row]; exact hrow.nz
  obtain ⟨W, eqn, i, hgrid⟩ := exists_companion hr sum (Nat.mul_pos hp_pos pd) hrow.cap nz c hc hj
  rw [hrow.row] at eqn
  have pair := mul_ne_zero_iff.mp hrow.nz
  have nf : f ≠ 0 := by intro hz; apply pair.2; rw [hz, zero_pow hp_pos.ne']
  have hp_ne : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  refine ⟨nf, C (p : k) * W, ?_, i, ?_⟩
  · have hcancel : C scale * f ^ (p - 1) ≠ 0 := mul_ne_zero pair.1 (pow_ne_zero _ nf)
    apply mul_left_cancel₀ hcancel
    have hpow : f ^ p = f ^ (p - 1) * f := by
      conv_lhs => rw [← Nat.sub_add_cancel hp_pos, pow_succ]
    have hder : (f ^ p).derivative = C (p : k) * f ^ (p - 1) * f.derivative := by
      rw [derivative_pow, C_eq_natCast]
    rw [derivative_C_mul, hder, hpow] at eqn
    simp only [Nat.cast_mul, map_mul] at eqn
    rw [derivative_C_mul]
    linear_combination eqn
  · rwa [natDegree_C_mul hp_ne]

theorem corner_denominator_pq {l : ℕ} (hp_pos : 0 < p)
    (hr : ρ ≠ 0) (hs : ρ + σ = (D : ℤ)) (hd : 0 < d) (hD : 0 < D)
    (ht : ρ * ((a : ℤ) + (1 - (l : ℤ)) * b) + σ * b = (d : ℤ))
    (hrow : RowAt ρ σ P (p * d) (C scale * f ^ p)) (deg : f.natDegree = b)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) :
    let m := d / Nat.gcd d D
    1 < m ∧ m ∣ a ∧ m ∣ b := by
  have hrk : (ρ : k) ≠ 0 := Int.cast_ne_zero.mpr hr
  obtain ⟨nf, w, small, i, grid⟩ := power_companion hp_pos hr hs hd hrow hc hj
  have hne := companion_nonintegral hd hD hrk nf hx hy hxy small
  have bal := companion_balance nf hD hrk hx hy hxy small
  rw [deg] at bal
  exact weight_ratio hd hr ht grid bal hne

private theorem stop_arithmetic_pq {v i : ℤ} {m : ℕ}
    (hp : 2 ≤ p) (hpq : p < q) (hb : 0 < s.b) (ha : s.a < s.b * s.ell) (hr : 0 < ρ)
    (hv : ρ * ((s.a : ℤ) + (1 - (s.ell : ℤ)) * s.b) + σ * s.b = v)
    (hs : ρ + σ = ((p + q : ℕ) : ℤ) * v)
    (hm : m = p ∨ m = q) (hi : ρ * i = (m : ℤ) * v) :
    s.b < s.b * s.ell - s.a ∧ CompletePQ p q s := by
  have line : (((p + q : ℕ) : ℤ) * (s.b : ℤ) - 1) * v = ρ * ((s.b : ℤ) * s.ell - s.a) := by
    linear_combination hv - (s.b : ℤ) * hs
  have h1le : 1 ≤ (p + q) * s.b := by
    have : 1 ≤ p + q := by omega
    exact Nat.mul_pos this hb
  have eq : ((((p + q) * s.b - 1 : ℕ) : ℤ)) * i = (m : ℤ) * ((s.b * s.ell - s.a : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1le, Nat.cast_sub ha.le]
    push_cast at line ⊢
    apply mul_left_cancel₀ hr.ne'
    linear_combination (((p : ℤ) + q) * (s.b : ℤ) - 1) * hi + (m : ℤ) * line
  have div : ((p + q) * s.b - 1) ∣ m * (s.b * s.ell - s.a) := by
    have h : ((((p + q) * s.b - 1 : ℕ) : ℤ)) ∣ (m : ℤ) * ((s.b * s.ell - s.a : ℕ) : ℤ) := ⟨i, eq.symm⟩
    exact_mod_cast h
  have hm_pos : 0 < m := by rcases hm with rfl | rfl <;> omega
  have pos : 0 < m * (s.b * s.ell - s.a) := Nat.mul_pos hm_pos (by omega)
  have lo := Nat.le_of_dvd pos div
  have hm_le_q : m ≤ q := by rcases hm with rfl | rfl <;> omega
  have bound : s.b < s.b * s.ell - s.a := by
    by_contra! hle
    have h1 : m * (s.b * s.ell - s.a) ≤ q * s.b := Nat.mul_le_mul hm_le_q hle
    have h2 : 2 ≤ p * s.b := Nat.mul_le_mul hp hb
    have h3 : (p + q) * s.b = p * s.b + q * s.b := Nat.add_mul p q s.b
    omega
  obtain ⟨n, hn⟩ := div
  exact ⟨bound, stop_of_equationPQ hm bound hn.symm⟩

private theorem row_zero_grid_pq {d : ℤ} {F : L k} (nz : (topRow ρ σ d F).eval 0 ≠ 0) :
    ∃ i : ℤ, ρ * i = d := by
  rw [← coeff_zero_eq_eval_zero] at nz
  obtain ⟨i, hi⟩ := topRow_grid ρ σ d F 0 (mem_support_iff.mpr nz)
  exact ⟨i, by simpa using hi⟩

theorem critical_stop_pq {v : ℤ} (hp : 2 ≤ p) (hpq : p < q)
    (hb : 0 < s.b) (ha : s.a < s.b * s.ell) (hr : 0 < ρ)
    (hv : ρ * ((s.a : ℤ) + (1 - (s.ell : ℤ)) * s.b) + σ * s.b = v)
    (hs : ρ + σ = ((p + q : ℕ) : ℤ) * v)
    (hP : capped ρ σ ((p : ℤ) * v) P) (hQ : capped ρ σ ((q : ℤ) * v) Q)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c) :
    s.b < s.b * s.ell - s.a ∧ CompletePQ p q s := by
  by_cases hp0 : (topRow ρ σ ((p : ℤ) * v) P).eval 0 ≠ 0
  · obtain ⟨i, hi⟩ := row_zero_grid_pq hp0
    exact stop_arithmetic_pq hp hpq hb ha hr hv hs (m := p) (Or.inl rfl) hi
  by_cases hq0 : (topRow ρ σ ((q : ℤ) * v) Q).eval 0 ≠ 0
  · obtain ⟨i, hi⟩ := row_zero_grid_pq hq0
    exact stop_arithmetic_pq hp hpq hb ha hr hv hs (m := q) (Or.inr rfl) hi
  have eq := topRow_jac hP hQ
  have hzero : (p : ℤ) * v + (q : ℤ) * v - (ρ + σ) = 0 := by
    rw [hs]; push_cast; ring
  rw [hzero, hj, topRow_single, ite_eq_left (show wt ρ σ (0, 0) = 0 by simp [wt]),
    monomial_zero_left] at eq
  have h := congrArg (Polynomial.eval 0) eq
  have nz : (ρ : k) ≠ 0 := Int.cast_ne_zero.mpr hr.ne'
  simp [not_ne_iff.mp hp0, not_ne_iff.mp hq0, nz, hc] at h

def CapPQ (p q : ℕ) (s : State) (r t : ℤ) (P Q : L k) : Prop :=
  capped r t ((p : ℤ) * (r * s.xcoord + t * s.b)) P ∧
  capped r t ((q : ℤ) * (r * s.xcoord + t * s.b)) Q

def differencesPQ (p q : ℕ) (s : State) (P Q : L k) : Finset (ℤ × ℤ) :=
  offsets P ((p : ℤ) * s.xcoord) (p * s.b) ∪ offsets Q ((q : ℤ) * s.xcoord) (q * s.b)

theorem cap_differencesPQ :
    CapPQ p q s r t P Q ↔ ∀ z ∈ differencesPQ p q s P Q, r * z.1 ≤ t * z.2 := by
  unfold CapPQ differencesPQ
  rw [show (p : ℤ) * (r * s.xcoord + t * s.b) = r * ((p : ℤ) * s.xcoord) + t * ((p * s.b : ℕ) : ℤ)
        by push_cast; ring,
      show (q : ℤ) * (r * s.xcoord + t * s.b) = r * ((q : ℤ) * s.xcoord) + t * ((q * s.b : ℕ) : ℤ)
        by push_cast; ring,
      cap_offsets, cap_offsets, Finset.forall_mem_union]

def ClearPQ (p q : ℕ) (s : State) (r t : ℤ) (P Q : L k) : Prop :=
  ∀ z ∈ differencesPQ p q s P Q, 0 < z.2 → r * z.1 < t * z.2

def HeightCapPQ (p q : ℕ) (s : State) (P Q : L k) : Prop :=
  (∀ e ∈ P.coeff.support, e.2 ≤ p * s.b) ∧ (∀ e ∈ Q.coeff.support, e.2 ≤ q * s.b)

def VertexPQ (p q : ℕ) (s : State) (P Q : L k) : Prop :=
  P.coeff ((p : ℤ) * s.xcoord, p * s.b) ≠ 0 ∧ Q.coeff ((q : ℤ) * s.xcoord, q * s.b) ≠ 0

theorem first_cut_pq (hp : 2 ≤ p) (hpq : p < q) (hb : 0 < s.b) (ha : s.a < s.b * s.ell)
    (hr : 0 < r) (prev : CapPQ p q s r t P Q)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c) :
    (s.b < s.b * s.ell - s.a ∧ CompletePQ p q s) ∨
      ∃ ρ σ : ℤ, 0 < ρ ∧ r * σ ≤ t * ρ ∧
        ρ + σ < ((p + q : ℕ) : ℤ) * (ρ * s.xcoord + σ * s.b) ∧
        CapPQ p q s ρ σ P Q ∧ (σ, ρ) ∈ differencesPQ p q s P Q := by
  have cap := prev.1.jac prev.2
  rw [hj] at cap
  have mem : (0, 0) ∈ (single (0, 0) c : L k).coeff.support := by simp [hc]
  have h := cap _ mem
  rw [show wt r t (0, 0) = 0 by simp [wt]] at h
  let R : ℤ := ((p + q : ℕ) : ℤ) * s.b - 1
  let T : ℤ := 1 - ((p + q : ℕ) : ℤ) * s.xcoord
  have rp : 0 < R := by
    dsimp only [R]
    have : 2 ≤ ((p + q : ℕ) : ℤ) * (s.b : ℤ) := by
      have h1 : 2 ≤ p + q := by omega
      have h2 : 1 ≤ s.b := hb
      have := Nat.mul_le_mul h1 h2
      omega
    omega
  have le : r * T ≤ t * R := by dsimp only [R, T]; push_cast at h ⊢; linear_combination h
  rcases supporting_cut hr rp le (cap_differencesPQ.mp prev) with done | ⟨ρ, σ, pos, ord, lt, u, v⟩
  · have d := cap_differencesPQ.mpr done
    exact Or.inl (critical_stop_pq hp hpq hb ha rp (v := R * s.xcoord + T * s.b) rfl
      (by dsimp only [R, T]; ring) d.1 d.2 hc hj)
  · refine Or.inr ⟨ρ, σ, pos, ord, ?_, cap_differencesPQ.mpr u, v⟩
    dsimp only [R, T] at lt
    linear_combination lt

structure FacePQ (p q : ℕ) (s : State) (P Q : L k) (ρ σ : ℤ) (d : ℕ) (a b : k) (f : k[X]) : Prop where
  positive : 0 < ρ
  weight : ρ * s.xcoord + σ * s.b = d
  pos : 0 < d
  total : 0 < ρ + σ
  scaleP : a ≠ 0
  scaleQ : b ≠ 0
  root : f ≠ 0
  degree : f.natDegree = s.b
  low : f.rootMultiplicity 0 < s.b
  grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = d
  left : RowAt ρ σ P (p * d) (C a * f ^ p)
  right : RowAt ρ σ Q (q * d) (C b * f ^ q)

private theorem cut_positive_pq (hp : 2 ≤ p) (hb : 0 < s.b) (ha : s.a < s.b * s.ell)
    (hr : 0 < ρ) (h : ρ + σ < ((p + q : ℕ) : ℤ) * (ρ * s.xcoord + σ * s.b)) :
    0 < ρ + σ ∧ 0 < ρ * s.xcoord + σ * s.b := by
  have lt : s.xcoord < s.b := by
    unfold State.xcoord
    have := (show (s.a : ℤ) < (s.b : ℤ) * s.ell by exact_mod_cast ha)
    rw [sub_mul, one_mul, mul_comm (s.ell : ℤ)]
    omega
  have pos : 0 < ρ + σ := by
    by_contra! ne
    have h1 : 0 ≤ ((p + q : ℕ) : ℤ) * (s.b : ℤ) - 1 := by
      have : 1 ≤ (p + q) * s.b := Nat.mul_pos (by omega) hb
      omega
    have w := mul_nonpos_of_nonneg_of_nonpos h1 ne
    have z := mul_pos hr (sub_pos.mpr lt)
    have h2 : 0 < ((p + q : ℕ) : ℤ) * (ρ * (s.b - s.xcoord)) :=
      mul_pos (by omega) z
    suffices (0 : ℤ) < 0 by omega
    linear_combination h + h2 + w
  have hpq_pos : (0 : ℤ) < ((p + q : ℕ) : ℤ) := by omega
  have hprod : 0 < ((p + q : ℕ) : ℤ) * (ρ * s.xcoord + σ * s.b) := lt_trans pos h
  exact ⟨pos, pos_of_mul_pos_right hprod hpq_pos.le⟩

theorem face_of_cut_pq (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hb : 0 < s.b) (ha : s.a < s.b * s.ell)
    (hr : 0 < r) (prior : CapPQ p q s r t P Q) (top : VertexPQ p q s P Q)
    (hj : jac P Q = single (0, 0) c) (hρ : 0 < ρ)
    (ord : r * σ < t * ρ ∨ HeightCapPQ p q s P Q)
    (lt : ρ + σ < ((p + q : ℕ) : ℤ) * (ρ * s.xcoord + σ * s.b))
    (cap : CapPQ p q s ρ σ P Q) (hit : (σ, ρ) ∈ differencesPQ p q s P Q) :
    ∃ d a b f, FacePQ p q s P Q ρ σ d a b f := by
  obtain ⟨tot, pos⟩ := cut_positive_pq hp hb ha hρ lt
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [hd] at lt pos
  have hPprior := prior.1
  have hQprior := prior.2
  rw [show (p : ℤ) * (r * s.xcoord + t * s.b) = r * ((p : ℤ) * s.xcoord) + t * ((p * s.b : ℕ) : ℤ)
        by push_cast; ring] at hPprior
  rw [show (q : ℤ) * (r * s.xcoord + t * s.b) = r * ((q : ℤ) * s.xcoord) + t * ((q * s.b : ℕ) : ℤ)
        by push_cast; ring] at hQprior
  have degP := cut_degree hr hρ hPprior (ord.imp_right And.left) top.1
  have degQ := cut_degree hr hρ hQprior (ord.imp_right And.right) top.2
  have u : ρ * ((p : ℤ) * s.xcoord) + σ * ((p * s.b : ℕ) : ℤ) = ((p * d : ℕ) : ℤ) := by
    push_cast; linear_combination (p : ℤ) * hd
  have v : ρ * ((q : ℤ) * s.xcoord) + σ * ((q * s.b : ℕ) : ℤ) = ((q * d : ℕ) : ℤ) := by
    push_cast; linear_combination (q : ℤ) * hd
  rw [u] at degP
  rw [v] at degQ
  have low : (∃ j ∈ (topRow ρ σ ((p * d : ℕ) : ℤ) P).support, j < p * s.b) ∨
      (∃ j ∈ (topRow ρ σ ((q * d : ℕ) : ℤ) Q).support, j < q * s.b) := by
    rw [← u, ← v]
    exact (Finset.mem_union.mp hit).imp (offsets_mem hρ) (offsets_mem hρ)
  obtain ⟨cp, cq⟩ := cap
  rw [hd] at cp cq
  have cp' : capped ρ σ ((p * d : ℕ) : ℤ) P := by simpa only [Nat.cast_mul] using cp
  have cq' : capped ρ σ ((q * d : ℕ) : ℤ) Q := by simpa only [Nat.cast_mul] using cq
  have dp : 0 < d := by omega
  have comm := row_commute_pq (by omega) (by omega) dp lt cp' cq' hj
  obtain ⟨f, a, b, deg, ha0, hb0, ff, gg, low', grid⟩ :=
    common_face_grid_pq (by omega) (by omega) hcop hb degP degQ comm hd
      (by intro j hj; simpa [Nat.cast_mul] using topRow_grid ρ σ ((p * d : ℕ) : ℤ) P j hj)
      (by intro j hj; simpa [Nat.cast_mul] using topRow_grid ρ σ ((q * d : ℕ) : ℤ) Q j hj)
      low
  have nf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  exact ⟨d, a, b, f, hρ, hd, dp, tot, ha0, hb0, nf, deg, low', grid,
    ⟨cp', ff, mul_ne_zero (C_ne_zero.mpr ha0) (pow_ne_zero _ nf)⟩,
    ⟨cq', gg, mul_ne_zero (C_ne_zero.mpr hb0) (pow_ne_zero _ nf)⟩⟩

theorem FacePQ.reweight {e : ℕ} {a b : k} (h : FacePQ p q s P Q ρ σ d a b f)
    (hn : 0 < r) (hs : ρ * t = r * σ) (hw : ρ * e = r * d) :
    FacePQ p q s P Q r t e a b f := by
  have hr := h.positive
  have positive : 0 < e := by
    have := mul_pos hn (show 0 < (d : ℤ) by exact_mod_cast h.pos)
    by_contra! he
    rw [show e = 0 by omega, Nat.cast_zero, mul_zero] at hw
    omega
  have trans (i j : ℤ) (eq : ρ * i + σ * j = d) : r * i + t * j = e := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination r * eq + j * hs - hw
  have tot : 0 < r + t := by
    apply pos_of_mul_pos_right _ hr.le
    rw [mul_add, hs, mul_comm ρ r, ← mul_add]
    exact mul_pos hn h.total
  refine ⟨hn, trans _ _ h.weight, positive, tot, h.scaleP, h.scaleQ, h.root, h.degree, h.low, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi⟩ := h.grid j hj
    exact ⟨i, trans _ _ hi⟩
  · exact DegreeWindow.Chain.reweight hr hn hs (by push_cast; linear_combination (p : ℤ) * hw) h.left
  · exact DegreeWindow.Chain.reweight hr hn hs (by push_cast; linear_combination (q : ℤ) * hw) h.right

structure LatticePQ (p q : ℕ) (s : State) (P Q : L k) (dx dy : ℕ) (a b : k) (f : k[X]) : Prop where
  height : 0 < dy
  bound : dy ≤ s.b
  bottom : f.rootMultiplicity 0 = s.b - dy
  face : FacePQ p q s P Q dy (((s.ell : ℤ) - 1) * dy - dx) (s.a * dy - s.b * dx) a b f

theorem LatticePQ.total {a b : k} (h : LatticePQ p q s P Q dx dy a b f) : dx < s.ell * dy := by
  have pos := h.face.total
  rw [sub_mul, one_mul] at pos
  exact_mod_cast (show (dx : ℤ) < (s.ell : ℤ) * dy by omega)

theorem FacePQ.lattice {a b : k} (h : FacePQ p q s P Q ρ σ d a b f)
    (angle : ρ + σ ≤ ρ * (s.ell : ℤ)) :
    ∃ dx dy, LatticePQ p q s P Q dx dy a b f ∧ ρ * ((s.ell : ℤ) * dy - dx) = (ρ + σ) * dy := by
  let dy := s.b - f.rootMultiplicity 0
  have lo := h.low
  have pos : 0 < dy := by unfold dy; omega
  have bot : f.rootMultiplicity 0 = s.b - dy := by unfold dy; omega
  obtain ⟨i, eq⟩ := h.grid _ (row_ord_mem h.root)
  have he : (f.rootMultiplicity 0 : ℤ) = (s.b : ℤ) - dy := by omega
  rw [he] at eq
  let xv := s.xcoord - i + ((s.ell : ℤ) - 1) * dy
  have v : ρ * xv = (ρ * s.ell - (ρ + σ)) * dy := by
    unfold xv
    linear_combination h.weight - eq
  have hr := h.positive
  have np : 0 ≤ xv := by
    apply nonneg_of_mul_nonneg_right _ hr
    rw [v]
    exact mul_nonneg (sub_nonneg.mpr angle) (by omega)
  obtain ⟨dx, hx⟩ := Int.eq_ofNat_of_zero_le np
  rw [hx] at v
  have scale : ρ * (((s.ell : ℤ) - 1) * dy - dx) = dy * σ := by linear_combination -v
  have w := h.weight
  unfold State.xcoord at w
  have bal : ρ * ((s.a : ℤ) * dy - s.b * dx) = (dy : ℤ) * d := by
    linear_combination (dy : ℤ) * w - (s.b : ℤ) * v
  have gt : s.b * dx < s.a * dy := by
    have ypos : 0 < (dy : ℤ) := by omega
    have hk := mul_pos ypos (show 0 < (d : ℤ) by exact_mod_cast h.pos)
    rw [← bal] at hk
    exact_mod_cast (sub_pos.mp (pos_of_mul_pos_right hk hr.le))
  refine ⟨dx, dy, ⟨pos, by unfold dy; omega, bot, h.reweight (by omega) scale ?_⟩, ?_⟩
  · rw [Nat.cast_sub gt.le, Nat.cast_mul, Nat.cast_mul]
    exact bal
  · linear_combination -v

def StepOrderPQ (p : ℕ) (b : k[X]) (n : ℕ) : Prop :=
  ∀ d D : ℕ, 0 < d → (∀ x : k, p * d ∣ D * b.rootMultiplicity x) → d / Nat.gcd d D ∣ n

private theorem unshift_divisor_pq {p d D : ℕ} {α c : k} {R b : k[X]}
    (hp : 0 < p) (hc : c ≠ 0) (hr : R ≠ 0)
    (hb : b = C c * (R.comp (X + C α)) ^ p)
    (hdiv : ∀ x, p * d ∣ D * b.rootMultiplicity x) (u : k) :
    d ∣ D * R.rootMultiplicity u := by
  have h := hdiv (u - α)
  have he : (R.comp (X + C α)).rootMultiplicity (u - α) = R.rootMultiplicity u := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C R 1 α (u - α) isUnit_one
  have nz : R.comp (X + C α) ≠ 0 := by
    rwa [Ne, comp_X_add_C_eq_zero_iff]
  rw [hb, rootMultiplicity_C_mul hc, rootMultiplicity_pow_eq _ nz p, he,
    Nat.mul_left_comm D p] at h
  exact Nat.dvd_of_mul_dvd_mul_left hp h

theorem StepOrderPQ.center {p gap j n : ℕ} {a : k} {f R : k[X]}
    (hp : 0 < p) (ha : a ≠ 0) (hg : 0 < gap) (h0 : R.eval 0 ≠ 0)
    (shape : f = X ^ j * R.comp (X ^ gap)) (len : R.natDegree = n) (α : k) :
    StepOrderPQ p (C a * (f.comp (X + C α)) ^ p) n := by
  have nz : R.comp (X ^ gap) ≠ 0 := by
    intro he
    have h := congrArg (Polynomial.eval 0) he
    simp [eval_comp, zero_pow hg.ne', h0] at h
  have nf : f ≠ 0 := by rw [shape]; exact mul_ne_zero (pow_ne_zero j X_ne_zero) nz
  intro d D hd hu
  rw [← len]
  apply gap_divisor (j := j) hd hg h0
  rw [← shape]
  exact unshift_divisor_pq hp ha nf rfl hu

theorem StepOrderPQ.direct {p gap j n : ℕ} {a : k} {f R : k[X]}
    (hp : 0 < p) (ha : a ≠ 0) (hg : 0 < gap) (h0 : R.eval 0 ≠ 0)
    (shape : f = X ^ j * R.comp (X ^ gap)) (len : R.natDegree = n) :
    StepOrderPQ p (C a * f ^ p) n := by
  simpa using StepOrderPQ.center hp ha hg h0 shape len 0

theorem Adjacent.steps_of_order_pq {P Q : L k}
    {r s : ℤ} {p d w D T n : ℕ} {f b : k[X]} {x y : k}
    (adj : Adjacent ρ σ r s P (p * d) w D T f b) (hc : c ≠ 0)
    (hj : jac P Q = single (0, 0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxy : x ≠ y) (ord : StepOrderPQ p b n) :
    d / Nat.gcd d D ∣ n :=
  ord d D (Nat.pos_of_mul_pos_left adj.left) (adj.root_divisor c hc hj hx hy hxy)

structure SitePQ (p q : ℕ) (s : State) (P Q : L k) : Prop where
  ell : 0 < s.ell
  height : 0 < s.b
  above : s.a < s.b * s.ell
  slope : 0 < s.y
  pair : ∃ c : k, c ≠ 0 ∧ jac P Q = single (0, 0) c
  prior : ∃ (r t : ℤ) (w T : ℕ) (B E : k[X]),
    0 < r ∧ 0 < w ∧ r + t = T ∧
    r * ((s.a : ℤ) + (1 - (s.ell : ℤ)) * s.b) + t * s.b = w ∧
    (r + t) * s.y = r * s.ell * ((s.y : ℤ) - s.x) ∧
    RowAt r t P (p * w) B ∧ RowAt r t Q (q * w) E ∧
    B.rootMultiplicity 0 = p * s.b ∧ E.rootMultiplicity 0 = q * s.b ∧ StepOrderPQ p B s.steps

theorem SitePQ.vertices (h : SitePQ p q s P Q) : VertexPQ p q s P Q := by
  obtain ⟨r, t, w, T, B, E, hr, _, _, hw, _, hP, hQ, op, oq, _⟩ := h.prior
  constructor
  · exact (hP.low_endpoint hr.ne' op (i := (p : ℤ) * s.xcoord)
      (by push_cast; unfold State.xcoord; linear_combination (p : ℤ) * hw)).1
  · exact (hQ.low_endpoint hr.ne' oq (i := (q : ℤ) * s.xcoord)
      (by push_cast; unfold State.xcoord; linear_combination (q : ℤ) * hw)).1

theorem SitePQ.translate (h : SitePQ p q s P Q) {n : ℤ}
    (below : (n + 1) * s.y < s.ell * ((s.y : ℤ) - s.x)) (α : k) :
    SitePQ p q s (shiftMap (-n) α P) (shiftMap (-n) α Q) := by
  obtain ⟨c, hc, hj⟩ := h.pair
  obtain ⟨r, t, w, T, B, E, hr, hw, tot, point, dir, pRow, qRow, ob, oe, os⟩ := h.prior
  have lt : r * n < t := by
    have z := mul_lt_mul_of_pos_left below hr
    rw [← mul_assoc r (s.ell : ℤ), ← dir, ← mul_assoc] at z
    have hlt := lt_of_mul_lt_mul_right z (show 0 ≤ (s.y : ℤ) by omega)
    rw [mul_add, mul_one] at hlt
    omega
  refine ⟨h.ell, h.height, h.above, h.slope, ⟨c, hc, ?_⟩,
    r, t, w, T, B, E, hr, hw, tot, point, dir,
    pRow.translate_below hr.ne' lt (shiftMap_spec α P),
    qRow.translate_below hr.ne' lt (shiftMap_spec α Q), ob, oe, os⟩
  rw [shiftMap_jac, hj, shiftMap_constant]

private theorem clear_of_low_pq (cap : CapPQ p q s r t P Q)
    (hp : ∀ e ∈ P.coeff.support, wt r t e = (p : ℤ) * (r * s.xcoord + t * s.b) → p * s.b ≤ e.2)
    (hq : ∀ e ∈ Q.coeff.support, wt r t e = (q : ℤ) * (r * s.xcoord + t * s.b) → q * s.b ≤ e.2) :
    ClearPQ p q s r t P Q := by
  have strict : ∀ {F : L k} {xv : ℤ} {bv : ℕ},
      capped r t (r * xv + t * bv) F →
      (∀ e ∈ F.coeff.support, wt r t e = r * xv + t * bv → bv ≤ e.2) →
      ∀ z ∈ offsets F xv bv, 0 < z.2 → r * z.1 < t * z.2 := by
    intro F xv bv hc hlow z hz hpos
    refine lt_of_le_of_ne (cap_offsets.mp hc _ hz) ?_
    obtain ⟨⟨i, j⟩, hm, rfl⟩ := Finset.mem_image.mp hz
    intro eq
    change r * (i - xv) = t * ((bv : ℤ) - j) at eq
    have hle : bv ≤ j := hlow (i, j) hm (by unfold wt; dsimp; linear_combination eq)
    change 0 < (bv : ℤ) - j at hpos
    omega
  obtain ⟨hP, hQ⟩ := cap
  rw [show (p : ℤ) * (r * s.xcoord + t * s.b) = r * ((p : ℤ) * s.xcoord) + t * ((p * s.b : ℕ) : ℤ)
        by push_cast; ring] at hP hp
  rw [show (q : ℤ) * (r * s.xcoord + t * s.b) = r * ((q : ℤ) * s.xcoord) + t * ((q * s.b : ℕ) : ℤ)
        by push_cast; ring] at hQ hq
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact strict hP hp z h
  · exact strict hQ hq z h

theorem SitePQ.initial_cut (site : SitePQ p q s P Q) :
    ∃ r t : ℤ, 0 < r ∧ (r + t) * s.y = r * s.ell * ((s.y : ℤ) - s.x) ∧
      CapPQ p q s r t P Q ∧ ClearPQ p q s r t P Q := by
  obtain ⟨r, t, w, T, B, E, hr, _, _, hw, dir, hP, hQ, op, oq, _⟩ := site.prior
  change r * s.xcoord + t * s.b = w at hw
  have ep : r * ((p : ℤ) * s.xcoord) + t * ((p * s.b : ℕ) : ℤ) = ((p * w : ℕ) : ℤ) := by
    push_cast; linear_combination (p : ℤ) * hw
  have eq : r * ((q : ℤ) * s.xcoord) + t * ((q * s.b : ℕ) : ℤ) = ((q * w : ℕ) : ℤ) := by
    push_cast; linear_combination (q : ℤ) * hw
  have cap : CapPQ p q s r t P Q := by
    unfold CapPQ
    rw [hw]
    exact ⟨by simpa only [Nat.cast_mul] using hP.cap, by simpa only [Nat.cast_mul] using hQ.cap⟩
  refine ⟨r, t, hr, dir, cap, clear_of_low_pq cap ?_ ?_⟩
  · rw [hw]
    simpa only [Nat.cast_mul] using (hP.low_endpoint hr.ne' op ep).2
  · rw [hw]
    simpa only [Nat.cast_mul] using (hQ.low_endpoint hr.ne' oq eq).2

private theorem prior_ratio_lt_pq {w T : ℕ} (hp_pos : 0 < p) (side : s.a < s.b * s.ell)
    (slope : 0 < s.y) (yx : dx < s.ell * dy) (det : 0 < s.a * dy - s.b * dx)
    (order : s.x * (s.ell * dy) < dx * s.y) (hr : 0 < r)
    (sum : r + t = T) (point : r * ((s.a : ℤ) + (1 - (s.ell : ℤ)) * s.b) + t * s.b = w)
    (dir : (r + t) * s.y = r * s.ell * ((s.y : ℤ) - s.x)) :
    (p * (s.a * dy - s.b * dx)) * T < (p * w) * (s.ell * dy - dx) := by
  let z := (s.b : ℤ) * s.ell - s.a
  have pos : 0 < z := sub_pos.mpr (by exact_mod_cast side)
  have h : (s.x : ℤ) * (s.ell * dy) < (dx : ℤ) * s.y := by exact_mod_cast order
  have cmp : r * ((s.ell : ℤ) * dy - dx) < (dy : ℤ) * T := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (s.y : ℤ) by omega)
    rw [← sum]
    linear_combination r * h - (dy : ℤ) * dir
  have ep : (w : ℤ) = (T : ℤ) * s.b - r * z := by
    rw [← point, ← sum]
    unfold z
    ring
  have v : ((s.a * dy - s.b * dx : ℕ) : ℤ) * (T : ℤ) < (w : ℤ) * ((s.ell * dy - dx : ℕ) : ℤ) := by
    rw [Nat.cast_sub (by omega : s.b * dx ≤ s.a * dy), Nat.cast_sub yx.le, ep]
    push_cast
    have key := mul_lt_mul_of_pos_right cmp pos
    unfold z at key ⊢
    linear_combination key
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by exact_mod_cast v) hp_pos

theorem SitePQ.steps_of_rows {a : k} (hp_pos : 0 < p) (h : SitePQ p q s P Q)
    (hy : 0 < dy) (yx : dx < s.ell * dy) (det : 0 < s.a * dy - s.b * dx)
    (order : s.x * (s.ell * dy) < dx * s.y) (ha : a ≠ 0)
    (hrow : RowAt (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) P (p * (s.a * dy - s.b * dx)) (C a * f ^ p))
    (deg : f.natDegree = s.b) (hx : f.IsRoot x) (hy' : f.IsRoot y) (hxy : x ≠ y) :
    (s.a * dy - s.b * dx) / Nat.gcd (s.a * dy - s.b * dx) (s.ell * dy - dx) ∣ s.steps := by
  obtain ⟨r, t, v, T, B, E, hr, hv, tot, point, dir, old, _, ord, _, step⟩ := h.prior
  obtain ⟨c, hc, hj⟩ := h.pair
  have adj : Adjacent (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) r t P
      (p * (s.a * dy - s.b * dx)) (p * v) (s.ell * dy - dx) T (C a * f ^ p) B := by
    refine ⟨hrow, old, by omega, hr, Nat.mul_pos hp_pos det, Nat.mul_pos hp_pos hv, ?_, tot, ?_,
      prior_ratio_lt_pq hp_pos h.above h.slope yx det order hr tot point dir⟩
    · rw [Nat.cast_sub yx.le, Nat.cast_mul]; ring
    · rw [ord, natDegree_C_mul ha, natDegree_pow, deg]
  exact Adjacent.steps_of_order_pq adj hc hj
    (by simp [IsRoot, show f.eval x = 0 from hx, zero_pow hp_pos.ne'])
    (by simp [IsRoot, show f.eval y = 0 from hy', zero_pow hp_pos.ne']) hxy step

theorem site_next_pq {a b : k}
    (hp_pos : 0 < p) (hl : 0 < s.ell) (hy : 0 < dy) (yx : dx < s.ell * dy) (det : 0 < s.a * dy - s.b * dx)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c)
    (ha : a ≠ 0) (hb0 : b ≠ 0) (nf : f ≠ 0)
    (hP : RowAt (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) P (p * (s.a * dy - s.b * dx)) (C a * f ^ p))
    (hQ : RowAt (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) Q (q * (s.a * dy - s.b * dx)) (C b * f ^ q))
    (h0 : R.eval 0 ≠ 0) (len : R.natDegree = Nat.gcd dx dy)
    (shape : f = X ^ (s.b - dy) * R.comp (X ^ (dy / Nat.gcd dx dy)))
    (hx : dx < s.a) (hb : dy ≤ s.b)
    (bot : f.rootMultiplicity 0 = s.b - dy) (up : above s dx dy = true) :
    SitePQ p q (next s dx dy) P Q := by
  have lt : s.a - dx < s.ell * (s.b - dy) := of_decide_eq_true up
  have pos : 0 < s.b - dy := by
    by_contra! bad
    rw [show s.b - dy = 0 by omega, Nat.mul_zero] at lt
    omega
  have hg : 0 < dy / Nat.gcd dx dy := by
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left dx hy
  have slope : (dy : ℤ) + (((s.ell : ℤ) - 1) * dy - dx) = ((s.ell * dy - dx : ℕ) : ℤ) := by
    rw [Nat.cast_sub yx.le, Nat.cast_mul]; ring
  have eq : (dy : ℤ) * (((s.a - dx : ℕ) : ℤ) + (1 - (s.ell : ℤ)) * ((s.b - dy : ℕ) : ℤ)) +
      (((s.ell : ℤ) - 1) * dy - dx) * ((s.b - dy : ℕ) : ℤ) = ((s.a * dy - s.b * dx : ℕ) : ℤ) := by
    rw [Nat.cast_sub hx.le, Nat.cast_sub hb, Nat.cast_sub (by omega : s.b * dx ≤ s.a * dy)]
    push_cast; ring
  refine ⟨hl, pos, lt.trans_eq (Nat.mul_comm _ _), Nat.mul_pos hl hy, ⟨c, hc, hj⟩, ?_⟩
  refine ⟨dy, ((s.ell : ℤ) - 1) * dy - dx, s.a * dy - s.b * dx, s.ell * dy - dx, _, _, by omega,
    det, slope, eq, ?_, hP, hQ, direct_order ha nf bot p, direct_order hb0 nf bot q,
    StepOrderPQ.direct hp_pos ha hg h0 shape len⟩
  dsimp only [next]; push_cast; ring

theorem site_shift_pq {a b α : k}
    (hp_pos : 0 < p) (hl : 0 < s.ell) (hy : 0 < dy) (yx : dx < s.ell * dy) (det : 0 < s.a * dy - s.b * dx)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c)
    (ha : a ≠ 0) (hb0 : b ≠ 0) (nf : f ≠ 0)
    (hP : RowAt (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) P (p * (s.a * dy - s.b * dx)) (C a * f ^ p))
    (hQ : RowAt (dy : ℤ) (((s.ell : ℤ) - 1) * dy - dx) Q (q * (s.a * dy - s.b * dx)) (C b * f ^ q))
    (h0 : R.eval 0 ≠ 0) (len : R.natDegree = Nat.gcd dx dy)
    (shape : f = X ^ (s.b - dy) * R.comp (X ^ (dy / Nat.gcd dx dy)))
    (hg : 0 < g) (hb : g ≤ s.b) (ord : f.rootMultiplicity α = g)
    (hv : (shift s dx dy g).a < (shift s dx dy g).ell * g) :
    ∃ F G : L k, SitePQ p q (shift s dx dy g) F G := by
  have hw := width_pos dx hy
  have hr : 0 < (dy : ℤ) := by omega
  let τ := centerSlope s dx dy
  have p' := hP.center_power hw hr (centerSlope_transform s dx dy) (centerWeight_mul s dx dy p) α
  have q' := hQ.center_power hw hr (centerSlope_transform s dx dy) (centerWeight_mul s dx dy q) α
  obtain ⟨eq, nz⟩ := centerRow_jac hw hc hj τ α
  refine ⟨centerRow (width dx dy) τ α P, centerRow (width dx dy) τ α Q,
    Nat.mul_pos hl hw, hg, hv.trans_eq (Nat.mul_comm _ _), Nat.mul_pos hl hy, ⟨_, nz, eq⟩, ?_⟩
  refine ⟨1, τ, centerWeight s dx dy, s.ell * width dx dy - offset dx dy, _, _,
    by decide, centerWeight_pos det, centerSlope_total yx, shift_weight det hb, shift_slope _ _ _ _,
    p', q', centered_order ha nf ord p, centered_order hb0 nf ord q,
    StepOrderPQ.center hp_pos ha hw h0 shape len α⟩

theorem edge_data_pq (hp_pos : 0 < p) (hr : ρ = (dy : ℤ)) (hs : σ = ((s.ell : ℤ) - 1) * dy - dx)
    (hd : d = s.a * dy - s.b * dx) (hD : D = s.ell * dy - dx)
    (hy : 0 < dy) (yb : dy ≤ s.b) (pd : 0 < d) (pD : 0 < D)
    (hP : RowAt ρ σ P (p * d) (C scale * f ^ p)) (deg : f.natDegree = s.b)
    (bot : f.rootMultiplicity 0 = s.b - dy)
    (grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = d)
    (hx : f.IsRoot x) (hy' : f.IsRoot y) (hxy : x ≠ y)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c) :
    let m := d / Nat.gcd d D
    1 < m ∧ m ∣ s.a ∧ m ∣ s.b ∧ D * (s.b - dy) ≠ d ∧
    ∃ R : k[X], R.eval 0 ≠ 0 ∧ R.natDegree = Nat.gcd dx dy ∧
      f = X ^ (s.b - dy) * R.comp (X ^ (dy / Nat.gcd dx dy)) ∧
      (D * (s.b - dy) ≤ d → ∃ u : k, u ≠ 0 ∧ d < D * f.rootMultiplicity u ∧
        f.rootMultiplicity u ≤ Nat.gcd dx dy ∧ f.rootMultiplicity u < s.b) := by
  obtain ⟨sum, wt⟩ := edge_weights hr hs hd hD pd pD
  have nr : ρ ≠ 0 := by omega
  have nrc : (ρ : k) ≠ 0 := Int.cast_ne_zero.mpr nr
  obtain ⟨large, diva, divb⟩ := corner_denominator_pq hp_pos nr sum pd pD wt hP deg hc hj hx hy' hxy
  obtain ⟨nf, w, eqn, _⟩ := power_companion hp_pos nr sum pd hP hc hj
  obtain ⟨R, h0, step, shape⟩ := gap_decomposition hr hs hy yb nf deg bot grid
  refine ⟨large, diva, divb, ?_, R, h0, step, shape, ?_⟩
  · rw [← bot]
    by_cases hz : f.rootMultiplicity 0 = 0
    · rw [hz, Nat.mul_zero]; exact pd.ne
    exact (companion_nonresonance nf pD nrc ((rootMultiplicity_pos nf).mp
      (Nat.pos_of_ne_zero hz)) eqn).symm
  · intro lo
    rw [← bot] at lo
    have gp : 0 < dy / Nat.gcd dx dy := by
      rw [Nat.gcd_comm]; exact Nat.div_gcd_pos_of_pos_left dx hy
    have root := translation_root nf pD nrc hx hy' hxy eqn lo gp shape
    rwa [step, deg] at root

private theorem direct_step_pq (hy : 0 < dy) (yb : dy ≤ s.b) (hx : dx < s.a)
    (can : canDescend s = true) (ok : edge s dx dy = true) (up : above s dx dy = true)
    (child : CompletePQ p q (next s dx dy)) : StepPQ p q s (s.a - dx) (s.b - dy) 0 := by
  cases dy with
  | zero => omega
  | succ j => exact StepPQ.descend can hx (by omega) ok up child

private theorem translated_step_pq (hy : 0 < dy) (yb : dy ≤ s.b) (hx : dx < s.a)
    (can : canDescend s = true) (ok : edge s dx dy = true) (up : above s dx dy = false)
    (hg : g ≤ Nat.gcd dx dy) (hlt : g < s.b) (hlo : s.b - dy < g)
    (hv : (shift s dx dy g).a < (shift s dx dy g).ell * g)
    (child : CompletePQ p q (shift s dx dy g)) : StepPQ p q s (s.a - dx) (s.b - dy) g := by
  cases dy with
  | zero => omega
  | succ j =>
    cases g with
    | zero => omega
    | succ n => exact StepPQ.translate can hx (by omega) ok up (by omega) hlt hlo hv child

def RecordPQ (p q : ℕ) (s : State) (P Q : L k) : Prop :=
  ∃ (dx dy g : ℕ) (a b : k) (f : k[X]), LatticePQ p q s P Q dx dy a b f ∧
    StepPQ p q s (s.a - dx) (s.b - dy) g ∧ (g = 0 ∨ ∃ u : k, u ≠ 0 ∧ f.rootMultiplicity u = g) ∧
    (g = 0 → SitePQ p q (next s dx dy) P Q)

theorem RecordPQ.complete (r : RecordPQ p q s P Q) : CompletePQ p q s := by
  obtain ⟨_, _, _, _, _, _, _, step, _⟩ := r
  exact step.complete

theorem LatticePQ.record {a b : k} (hp_pos : 0 < p)
    (h : LatticePQ p q s P Q dx dy a b f) (prev : s.steps = 0 ∨ SitePQ p q s P Q)
    (order : s.y = 0 ∨ s.x * (s.ell * dy) < dx * s.y)
    (vert : s.ell = 1 → dx = 0 → s.a < s.b - dy)
    (two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y)
    (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c)
    (ih : ∀ t : State, t.b < s.b → ∀ F G : L k, SitePQ p q t F G → CompletePQ p q t) :
    RecordPQ p q s P Q := by
  obtain ⟨x, y, hx, hy, hne⟩ := two
  have hd := h.total
  obtain ⟨large, da, db, off, R, h0, len, shape, root⟩ :=
    edge_data_pq hp_pos rfl rfl rfl rfl h.height h.bound h.face.pos (by omega)
      h.face.left h.face.degree h.bottom h.face.grid hx hy hne hc hj
  have hl : 0 < s.ell := Nat.pos_of_ne_zero fun hz => by rw [hz, Nat.zero_mul] at hd; omega
  have dn : (s.a * dy - s.b * dx) / Nat.gcd (s.a * dy - s.b * dx) (s.ell * dy - dx) ∣ s.steps := by
    rcases prev with init | site
    · rw [init]; exact dvd_zero _
    exact site.steps_of_rows hp_pos h.height hd h.face.pos (order.resolve_left site.slope.ne')
      h.face.scaleP h.face.left h.face.degree hx hy hne
  obtain ⟨lt, can, ok, down⟩ := edge_tests rfl rfl h.height h.bound h.face.pos (by omega)
    order vert large da db dn off
  cases up : above s dx dy with
  | true =>
    have site := site_next_pq hp_pos hl h.height hd h.face.pos hc hj h.face.scaleP h.face.scaleQ
      h.face.root h.face.left h.face.right h0 len shape lt h.bound h.bottom up
    have lower : (next s dx dy).b < s.b := by
      change s.b - dy < s.b; have := h.height; have := h.bound; omega
    exact ⟨dx, dy, 0, a, b, f, h, direct_step_pq h.height h.bound lt can ok up (ih _ lower P Q site),
      Or.inl rfl, fun _ => site⟩
  | false =>
    obtain ⟨u, nu, big, bound, low⟩ := root (down up).le
    have gt := Nat.lt_of_mul_lt_mul_left ((down up).trans big)
    have hv := shift_above h.face.pos low.le big
    obtain ⟨F, G, site⟩ := site_shift_pq hp_pos hl h.height hd h.face.pos hc hj h.face.scaleP h.face.scaleQ
      h.face.root h.face.left h.face.right h0 len shape (Nat.zero_lt_of_lt gt) low.le (α := u) rfl hv
    have ch := ih (shift s dx dy (f.rootMultiplicity u)) low F G site
    exact ⟨dx, dy, f.rootMultiplicity u, a, b, f, h,
      translated_step_pq h.height h.bound lt can ok up bound low gt hv ch,
      Or.inr ⟨u, nu, rfl⟩, fun z => False.elim ((Nat.zero_lt_of_lt gt).ne' z)⟩

private theorem LatticePQ.single_normal {a b : k} (h : LatticePQ p q s P Q dx dy a b f)
    (one : ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) :
    ∃ n : ℤ, 0 < n + 1 ∧ ((s.ell : ℤ) - 1) * dy - dx = dy * n := by
  obtain ⟨l, e⟩ := single_root_gap (s := s) rfl rfl h.height h.bound h.face.root
    h.face.degree h.bottom h.face.grid one
  let n := (s.ell : ℤ) - 1 - l
  have eq : ((s.ell : ℤ) - 1) * dy - dx = dy * n := by rw [e, Nat.cast_mul]; unfold n; ring
  have pos := h.face.total
  rw [eq, ← mul_one (dy : ℤ)] at pos
  refine ⟨n, ?_, eq⟩
  apply pos_of_mul_pos_right (a := (dy : ℤ)) _ (by have := h.height; omega)
  rw [mul_add, mul_one]
  simpa only [mul_one, add_comm] using pos

private theorem LatticePQ.single_clear {a b : k} {n : ℤ} (h : LatticePQ p q s P Q dx dy a b f)
    (eq : ((s.ell : ℤ) - 1) * dy - dx = dy * n)
    (one : ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y) :
    ∃ α : k, CapPQ p q s 1 n (shiftMap (-n) α P) (shiftMap (-n) α Q) ∧
      ClearPQ p q s 1 n (shiftMap (-n) α P) (shiftMap (-n) α Q) := by
  obtain ⟨α, ord⟩ := single_order h.face.root h.face.degree one
  have hp := single_shift (x := s.xcoord) (m := p) h.face.positive eq
    (by push_cast; linear_combination (p : ℤ) * h.face.weight)
    h.face.left h.face.scaleP h.face.root h.face.degree ord
  have hq := single_shift (x := s.xcoord) (m := q) h.face.positive eq
    (by push_cast; linear_combination (q : ℤ) * h.face.weight)
    h.face.right h.face.scaleQ h.face.root h.face.degree ord
  rw [show (p : ℤ) * s.xcoord + n * ((p : ℤ) * s.b) = (p : ℤ) * (1 * s.xcoord + n * s.b) by ring] at hp
  rw [show (q : ℤ) * s.xcoord + n * ((q : ℤ) * s.b) = (q : ℤ) * (1 * s.xcoord + n * s.b) by ring] at hq
  exact ⟨α, ⟨hp.1, hq.1⟩, clear_of_low_pq ⟨hp.1, hq.1⟩ hp.2 hq.2⟩

private theorem SitePQ.choice (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (site : SitePQ p q s P Q) (hr : 0 < r)
    (cap : CapPQ p q s r t P Q) (clear : ClearPQ p q s r t P Q) (angle : r + t ≤ r * s.ell) :
    (1 < s.ell ∧ CompletePQ p q s) ∨ ∃ dx dy a b f, LatticePQ p q s P Q dx dy a b f ∧
      r * ((s.ell : ℤ) * dy - dx) < (r + t) * dy := by
  obtain ⟨c, hc, hj⟩ := site.pair
  rcases first_cut_pq hp hpq site.height site.above hr cap hc hj with
    ⟨z, h⟩ | ⟨ρ, σ, hρ, _, lt, bnd, hit⟩
  · left
    refine ⟨?_, h⟩
    by_contra! he
    have h' := Nat.mul_le_mul_left s.b he
    omega
  have strict : r * σ < t * ρ := clear _ hit hρ
  obtain ⟨d, a, b, f, face⟩ := face_of_cut_pq hp hpq hcop site.height site.above hr cap site.vertices
    hj hρ (Or.inl strict) lt bnd hit
  have le : ρ + σ ≤ ρ * s.ell := by
    apply le_of_mul_le_mul_left _ hr
    linear_combination strict.le + ρ * angle
  obtain ⟨dx, dy, l, eq⟩ := face.lattice le
  refine Or.inr ⟨dx, dy, a, b, f, l, ?_⟩
  have yp : 0 < (dy : ℤ) := by exact_mod_cast l.height
  apply lt_of_mul_lt_mul_left _ hρ.le
  have h := mul_lt_mul_of_pos_left strict yp
  linear_combination h + r * eq

private structure GuidePQ (p q : ℕ) (s : State) (P Q : L k) (r t : ℤ) (B : ℕ) : Prop where
  site : SitePQ p q s P Q
  positive : 0 < r
  cap : CapPQ p q s r t P Q
  clear : ClearPQ p q s r t P Q
  direction : (r + t) * s.y ≤ r * s.ell * ((s.y : ℤ) - s.x)
  fuel : r + t ≤ r * (B : ℤ)

private theorem GuidePQ.angle {B : ℕ} (h : GuidePQ p q s P Q r t B) : r + t ≤ r * s.ell := by
  apply le_of_mul_le_mul_right _ (by exact_mod_cast h.site.slope : 0 < (s.y : ℤ))
  exact h.direction.trans (mul_le_mul_of_nonneg_left (by omega)
    (mul_nonneg h.positive.le (by omega)))

private theorem GuidePQ.decrease {B : ℕ} (h : GuidePQ p q s P Q r t B)
    (hy : 0 < dy) (lt : r * ((s.ell : ℤ) * dy - dx) < (r + t) * dy) :
    s.x * (s.ell * dy) < dx * s.y := by
  have ly := mul_lt_mul_of_pos_right lt (show 0 < (s.y : ℤ) by exact_mod_cast h.site.slope)
  have z := mul_le_mul_of_nonneg_right h.direction (show 0 ≤ (dy : ℤ) by omega)
  suffices (s.x : ℤ) * (s.ell * dy) < (dx : ℤ) * s.y by exact_mod_cast this
  apply lt_of_mul_lt_mul_left _ h.positive.le
  linear_combination ly + z

private theorem GuidePQ.single_decrease {B : ℕ} {n : ℤ} (h : GuidePQ p q s P Q r t B)
    (hy : 0 < dy) (lt : r * ((s.ell : ℤ) * dy - dx) < (r + t) * dy)
    (hn : ((s.ell : ℤ) - 1) * dy - dx = dy * n) :
    (n + 1) * s.y < s.ell * ((s.y : ℤ) - s.x) ∧ n + 1 < B := by
  have small : r * (n + 1) < r + t := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ (dy : ℤ))
    linear_combination lt - r * hn
  have low := mul_lt_mul_of_pos_right small (show 0 < (s.y : ℤ) by exact_mod_cast h.site.slope)
  constructor
  · apply lt_of_mul_lt_mul_left _ h.positive.le
    linear_combination low + h.direction
  · exact lt_of_mul_lt_mul_left (small.trans_le h.fuel) h.positive.le

def ResolvedPQ (p q : ℕ) (s : State) (P Q : L k) : Prop :=
  CompletePQ p q s ∧ (s.ell = 1 → RecordPQ p q s P Q)

private theorem guide_recursion_pq (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (ih : ∀ t : State, t.b < s.b → ∀ F G : L k, SitePQ p q t F G → CompletePQ p q t)
    (B : ℕ) (P Q : L k) (r t : ℤ) (g : GuidePQ p q s P Q r t B) : ResolvedPQ p q s P Q := by
  induction B using Nat.strong_induction_on generalizing P Q r t with
  | ind B rec =>
    rcases g.site.choice hp hpq hcop g.positive g.cap g.clear g.angle with
      done | ⟨dx, dy, a, b, f, l, lt⟩
    · exact ⟨done.2, fun e => False.elim ((ne_of_gt done.1) e)⟩
    have decrease := g.decrease l.height lt
    by_cases two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y
    · obtain ⟨c, hc, hj⟩ := g.site.pair
      have vert : s.ell = 1 → dx = 0 → s.a < s.b - dy := by
        intro _ eq; rw [eq, zero_mul] at decrease; omega
      have record := l.record (by omega) (Or.inr g.site) (Or.inr decrease) vert two hc hj ih
      exact ⟨record.complete, fun _ => record⟩
    obtain ⟨n, pos, hn⟩ := l.single_normal two
    obtain ⟨low, small⟩ := g.single_decrease l.height lt hn
    obtain ⟨α, cap, clear⟩ := l.single_clear hn two
    have site := g.site.translate low α
    have fuel : 1 + n ≤ 1 * (((n + 1).toNat : ℕ) : ℤ) := by omega
    have dir : (1 + n) * s.y ≤ 1 * s.ell * ((s.y : ℤ) - s.x) := by
      rw [add_comm, one_mul]; exact low.le
    have nextGuide : GuidePQ p q s (shiftMap (-n) α P) (shiftMap (-n) α Q) 1 n (n + 1).toNat :=
      ⟨site, by decide, cap, clear, dir, fuel⟩
    have h := rec _ (by omega : (n + 1).toNat < B) _ _ _ _ nextGuide
    refine ⟨h.1, ?_⟩
    intro e
    rw [e, Nat.cast_one, one_mul] at low
    have hint := mul_le_mul_of_nonneg_right (show 1 ≤ n + 1 by omega)
      (show 0 ≤ (s.y : ℤ) by omega)
    rw [one_mul] at hint
    omega

theorem SitePQ.resolve (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (site : SitePQ p q s P Q) : ResolvedPQ p q s P Q := by
  suffices ∀ b : ℕ, ∀ t : State, t.b = b → ∀ F G : L k, SitePQ p q t F G → ResolvedPQ p q t F G by
    exact this _ _ rfl _ _ site
  intro b
  induction b using Nat.strong_induction_on with
  | ind b rec =>
    intro t eq F G h
    obtain ⟨r, u, hr, dir, cap, clear⟩ := h.initial_cut
    have fw : r + u ≤ r * t.ell := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast h.slope : 0 < (t.y : ℤ))
      rw [dir]
      exact mul_le_mul_of_nonneg_left (by omega) (mul_nonneg hr.le (by omega))
    apply guide_recursion_pq hp hpq hcop _ t.ell F G r u ⟨h, hr, cap, clear, dir.le, fw⟩
    intro v hv X Y sv
    exact (rec v.b (by omega) v rfl X Y sv).1

end ChainGeometryPQ

end BlueWindowClass.Chain

namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

section StandardRecordPQ

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem StandardPQ.start_bounds {P Q : MvPolynomial (Fin 2) k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) :
    CapPQ p q (start a b) 1 0 (embed P) (embed Q) ∧
      HeightCapPQ p q (start a b) (embed P) (embed Q) ∧
      VertexPQ p q (start a b) (embed P) (embed Q) := by
  obtain ⟨hp, hpt⟩ := box_iff_embed.mp (show Box P (p * a) (p * b) from ⟨s.left, s.leftTop⟩)
  obtain ⟨hq, hqt⟩ := box_iff_embed.mp (show Box Q (q * a) (q * b) from ⟨s.right, s.rightTop⟩)
  have v : (start a b).xcoord = a := by simp [State.xcoord, start]
  refine ⟨⟨?_, ?_⟩, ⟨fun e he => (hp _ _ he).2, fun e he => (hq _ _ he).2⟩, ?_⟩
  · rintro ⟨i, j⟩ he
    simpa [wt, v, Nat.cast_mul] using (hp i j he).1
  · rintro ⟨i, j⟩ he
    simpa [wt, v, Nat.cast_mul] using (hq i j he).1
  · unfold VertexPQ
    rw [v]
    push_cast at hpt hqt
    exact ⟨hpt, hqt⟩

private theorem StandardPQ.vertical_step {P Q : MvPolynomial (Fin 2) k} {p q a b dx dy : ℕ}
    {u v : k} {f : k[X]}
    (s : StandardPQ P Q p q a b) (l : LatticePQ p q (start a b) (embed P) (embed Q) dx dy u v f)
    (hz : dx = 0) : a < b - dy := by
  subst dx
  have hp := l.face.left
  have ord : (C u * f ^ p).rootMultiplicity 0 = p * (b - dy) :=
    direct_order l.face.scaleP l.face.root l.bottom p
  have hw : (dy : ℤ) * ((p : ℤ) * a) + (((((start a b).ell : ℤ) - 1) * dy - (0 : ℕ)) : ℤ) *
      ((p * (b - dy) : ℕ) : ℤ) = ((p * ((start a b).a * dy - (start a b).b * 0) : ℕ) : ℤ) := by
    simp [start]; ring
  have hit := (hp.low_endpoint l.face.positive.ne' ord hw).1
  have mem := Finsupp.mem_support_iff.mpr hit
  rw [support_embed_eq] at mem
  obtain ⟨e, he, eq⟩ := Finset.mem_image.mp mem
  change ((e 0 : ℤ), e 1) = ((p : ℤ) * a, p * (b - dy)) at eq
  rw [Prod.mk.injEq] at eq
  have he0 : e 0 = p * a := by omega
  have hv := s.vertical e he he0
  have hp_pos : 0 < p := by have := s.p_ge; omega
  exact Nat.lt_of_mul_lt_mul_left (show p * a < p * (b - dy) by omega)

theorem StandardPQ.record {P Q : MvPolynomial (Fin 2) k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) : RecordPQ p q (start a b) (embed P) (embed Q) := by
  obtain ⟨cap, high, top⟩ := s.start_bounds
  obtain ⟨c, hc, hj⟩ := jac_embed_unit (P := P) (Q := Q) s.jacobian
  have hb : 0 < (start a b).b := s.positive.trans s.order
  have ha : (start a b).a < (start a b).b * (start a b).ell := by simpa [start] using s.order
  rcases first_cut_pq s.p_ge s.pq_lt hb ha (by decide) cap hc hj with
    ⟨bad, _⟩ | ⟨ρ, σ, pos, ord, lt, bnd, hit⟩
  · simp [start] at bad; omega
  obtain ⟨d, u, v, f, h⟩ :=
    face_of_cut_pq s.p_ge s.pq_lt s.coprime hb ha (by decide) cap top hj pos (Or.inr high) lt bnd hit
  obtain ⟨dx, dy, l, _⟩ := h.lattice (by simp [start] at ord ⊢; omega)
  have vert := s.vertical_step l
  have two : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
    by_contra one
    have div := single_root_gap (s := start a b) rfl rfl l.height l.bound l.face.root
      l.face.degree l.bottom l.face.grid one
    have le : dx < dy := by simpa [start] using l.total
    have eq : dx = 0 := by
      by_contra! ne
      exact le.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div)
    have pos0 : 0 < f.rootMultiplicity 0 := by
      rw [l.bottom]
      exact s.positive.trans (vert eq)
    obtain ⟨α, full⟩ := single_order l.face.root l.face.degree one
    have nz : α ≠ 0 := by intro z; rw [z] at full; exact l.face.low.ne full
    exact one ⟨α, 0, (rootMultiplicity_pos l.face.root).mp (by omega),
      (rootMultiplicity_pos l.face.root).mp pos0, nz⟩
  apply l.record (by have := s.p_ge; omega) (Or.inl rfl) (Or.inl rfl) (fun _ => vert) two hc hj
  intro t _ F G site
  exact (site.resolve s.p_ge s.pq_lt s.coprime).1

theorem StandardPQ.complete {P Q : MvPolynomial (Fin 2) k} {p q a b : ℕ}
    (s : StandardPQ P Q p q a b) : CompletePQ p q (start a b) :=
  s.record.complete

end StandardRecordPQ

end BlueWindowClass
