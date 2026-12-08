import Mathlib

theorem pvs_geom (ω : ℂ) (N : ℕ) (h : ω ^ N = 1) :
    ∑ t ∈ Finset.range N, ω ^ t = if ω = 1 then (N : ℂ) else 0 := by
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, h]; simp

theorem pvs_shift (ζ : ℂ) (U d N a M : ℕ) (hζ : IsPrimitiveRoot ζ U) (hdN : d * N = U)
    (hd : 0 < d) :
    ∑ t ∈ Finset.range N, ζ ^ ((a + d * t) * M) = ζ ^ (a * M) * (if N ∣ M then (N : ℂ) else 0) := by
  have e1 : ∀ t, ζ ^ ((a + d * t) * M) = ζ ^ (a * M) * (ζ ^ (d * M)) ^ t := by
    intro t; rw [← pow_mul, ← pow_add]; congr 1; ring
  simp_rw [e1, ← Finset.mul_sum]
  congr 1
  rw [pvs_geom]
  · have e2 : ζ ^ (d * M) = 1 ↔ N ∣ M := by
      rw [hζ.pow_eq_one_iff_dvd, ← hdN]; exact Nat.mul_dvd_mul_iff_left hd
    by_cases hNM : N ∣ M
    · rw [if_pos (e2.2 hNM), if_pos hNM]
    · rw [if_neg (mt e2.1 hNM), if_neg hNM]
  · rw [← pow_mul, show d * M * N = U * M by rw [← hdN]; ring, pow_mul, hζ.pow_eq_one, one_pow]

theorem pvs_img (d N a : ℕ) (hd : 0 < d) (ha1 : 1 ≤ a) (had : a ≤ d) :
    (Finset.Icc 1 (d * N)).filter (fun c => c % d = a % d) =
      (Finset.range N).image (fun t => a + d * t) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hac : a ≤ c := by
      rcases Nat.lt_or_ge a d with h | h
      · rw [Nat.mod_eq_of_lt h] at h3; rw [← h3]; exact Nat.mod_le c d
      · have had' : a = d := le_antisymm had h
        subst had'
        rw [Nat.mod_self] at h3
        exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
    have hdv : d ∣ c - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h3)
    obtain ⟨t, ht⟩ := hdv
    refine ⟨t, ?_, by omega⟩
    by_contra hcon
    push_neg at hcon
    have : d * N ≤ d * t := Nat.mul_le_mul_left d hcon
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : d * (t + 1) ≤ d * N := Nat.mul_le_mul_left d ht
      rw [Nat.mul_succ] at this
      omega
    · rw [Nat.add_mul_mod_self_left]

theorem pvs_prim (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) [NeZero (p ^ (2 * r))]
    (h : p ^ r ∣ p ^ (2 * r)) (χ : DirichletCharacter ℂ (p ^ (2 * r))) (hχ : χ.IsPrimitive)
    (η : DirichletCharacter ℂ (p ^ r)) :
    (χ * DirichletCharacter.changeLevel h η).IsPrimitive := by
  set ψ := χ * DirichletCharacter.changeLevel h η with hψ
  have hψd : ψ.conductor ∣ p ^ (2 * r) := DirichletCharacter.conductor_dvd_level ψ
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hp).1 hψd
  rw [DirichletCharacter.isPrimitive_def, hkeq]
  by_contra hne
  have hk' : k ≤ 2 * r - 1 := by
    have : k ≠ 2 * r := fun e => hne (by rw [e])
    omega
  have h1 : ψ.conductor ∣ p ^ (2 * r - 1) := hkeq ▸ pow_dvd_pow p hk'
  have h2 : (DirichletCharacter.changeLevel h η)⁻¹.conductor ∣ p ^ (2 * r - 1) := by
    rw [DirichletCharacter.conductor_inv, DirichletCharacter.conductor_changeLevel]
    exact (DirichletCharacter.conductor_dvd_level η).trans (pow_dvd_pow p (by omega))
  have h3 : χ.conductor ∣ p ^ (2 * r - 1) := by
    have e : χ = ψ * (DirichletCharacter.changeLevel h η)⁻¹ := by
      rw [hψ, mul_inv_cancel_right]
    rw [e]
    exact (DirichletCharacter.conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd h1 h2)
  rw [(DirichletCharacter.isPrimitive_def _).1 hχ] at h3
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h3
  omega

theorem pvs_part1 (p r s M : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 2 ≤ r) (hs1 : 1 ≤ s)
    (hsr : s ≤ r) (hM : M < p ^ r) :
    ((((Finset.Icc 1 (p ^ r)).filter (fun c => Nat.Coprime c p)).card : ℂ)⁻¹ *
      Finset.sum ((Finset.Icc 1 (p ^ r)).filter (fun c => Nat.Coprime c p)) (fun c =>
        ((((Nat.totient (p ^ s) : ℝ) * (if c % (p ^ s) = 1 % (p ^ s) then 1 else 0) -
          (Nat.totient (p ^ (s - 1)) : ℝ) * (if c % (p ^ (s - 1)) = 1 % (p ^ (s - 1)) then 1 else 0) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * M : ℕ) : ℂ) / ((p ^ r : ℕ) : ℂ))))) ≠ 0 ↔
      (M ≠ 0 ∧ padicValNat p M = r - s) := by
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  obtain ⟨U, hU⟩ : ∃ U, U = p ^ r := ⟨_, rfl⟩
  rw [← hU] at hM ⊢
  have hU0 : U ≠ 0 := by rw [hU]; positivity
  generalize hIr : (Finset.Icc 1 U).filter (fun c => Nat.Coprime c p) = Ir
  set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (U : ℂ)) with hζdef
  have hζ : IsPrimitiveRoot ζ U := Complex.isPrimitiveRoot_exp U hU0
  have hexp : ∀ c : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * M : ℕ) : ℂ) / (U : ℂ)))
      = ζ ^ (c * M) := by
    intro c
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hcard : ((Ir.card : ℂ))⁻¹ ≠ 0 := by
    have h1 : 1 ∈ Ir := by
      rw [← hIr, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, Nat.one_le_iff_ne_zero.2 hU0⟩, Nat.coprime_one_left p⟩
    exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem h1))
  set S : ℕ → ℂ := fun k => ∑ c ∈ Ir, if c % p ^ k = 1 % p ^ k then ζ ^ (c * M) else 0 with hSdef
  have key : Finset.sum Ir (fun c =>
        ((((Nat.totient (p ^ s) : ℝ) * (if c % (p ^ s) = 1 % (p ^ s) then 1 else 0) -
          (Nat.totient (p ^ (s - 1)) : ℝ) * (if c % (p ^ (s - 1)) = 1 % (p ^ (s - 1)) then 1 else 0) : ℝ) : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * M : ℕ) : ℂ) / (U : ℂ))))
      = (Nat.totient (p ^ s) : ℂ) * S s - (Nat.totient (p ^ (s - 1)) : ℂ) * S (s - 1) := by
    simp only [hSdef]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [hexp]
    split_ifs <;> push_cast <;> ring
  rw [key, mul_ne_zero_iff, and_iff_right hcard]
  have hSpos : ∀ k, 1 ≤ k → k ≤ r →
      S k = ζ ^ M * (if p ^ (r - k) ∣ M then ((p ^ (r - k) : ℕ) : ℂ) else 0) := by
    intro k hk1 hkr
    simp only [hSdef]
    rw [← Finset.sum_filter, ← hIr, Finset.filter_filter]
    have hPk : 1 < p ^ k := Nat.one_lt_pow (by omega) hp1
    have hdN : p ^ k * p ^ (r - k) = U := by rw [← pow_add, Nat.add_sub_cancel' hkr, hU]
    have e : (Finset.Icc 1 U).filter (fun c => Nat.Coprime c p ∧ c % p ^ k = 1 % p ^ k) =
        (Finset.range (p ^ (r - k))).image (fun t => 1 + p ^ k * t) := by
      rw [← pvs_img (p ^ k) (p ^ (r - k)) 1 (by positivity) le_rfl hPk.le, hdN]
      apply Finset.filter_congr
      intro c _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [Nat.mod_eq_of_lt hPk] at h
        have hc1 : c % p = 1 := by
          have := Nat.mod_mod_of_dvd c (dvd_pow_self p (by omega : k ≠ 0))
          rw [← this, h, Nat.mod_eq_of_lt hp1]
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hc1, Nat.gcd_one_left]
    rw [e, Finset.sum_image]
    · rw [pvs_shift ζ U (p ^ k) (p ^ (r - k)) 1 M hζ hdN (by positivity), one_mul]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel hxy)
  have hS0 : S 0 = ζ ^ M * (if U ∣ M then (U : ℂ) else 0) -
      ζ ^ (p * M) * (if p ^ (r - 1) ∣ M then ((p ^ (r - 1) : ℕ) : ℂ) else 0) := by
    simp only [hSdef, pow_zero, Nat.mod_one, if_true]
    have hsplit : ∑ c ∈ Ir, ζ ^ (c * M) +
        ∑ c ∈ (Finset.Icc 1 U).filter (fun c => ¬ Nat.Coprime c p), ζ ^ (c * M) =
        ∑ c ∈ Finset.Icc 1 U, ζ ^ (c * M) := by
      rw [← hIr]; exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hfull : ∑ c ∈ Finset.Icc 1 U, ζ ^ (c * M) = ζ ^ M * (if U ∣ M then (U : ℂ) else 0) := by
      have e : Finset.Icc 1 U = (Finset.range U).image (fun t => 1 + 1 * t) := by
        rw [← pvs_img 1 U 1 one_pos le_rfl le_rfl, one_mul]
        ext c; simp [Nat.mod_one]
      rw [e, Finset.sum_image]
      · rw [pvs_shift ζ U 1 U 1 M hζ (one_mul U) one_pos, one_mul]
      · intro x _ y _ hxy
        simpa using hxy
    have hdN : p * p ^ (r - 1) = U := by
      rw [← pow_succ', hU]; congr 1; omega
    have hnc : ∑ c ∈ (Finset.Icc 1 U).filter (fun c => ¬ Nat.Coprime c p), ζ ^ (c * M) =
        ζ ^ (p * M) * (if p ^ (r - 1) ∣ M then ((p ^ (r - 1) : ℕ) : ℂ) else 0) := by
      have e : (Finset.Icc 1 U).filter (fun c => ¬ Nat.Coprime c p) =
          (Finset.range (p ^ (r - 1))).image (fun t => p + p * t) := by
        rw [← pvs_img p (p ^ (r - 1)) p hp.pos (by omega) le_rfl, hdN]
        apply Finset.filter_congr
        intro c _
        rw [Nat.mod_self, Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
        exact Nat.dvd_iff_mod_eq_zero
      rw [e, Finset.sum_image]
      · rw [pvs_shift ζ U p (p ^ (r - 1)) p M hζ hdN hp.pos]
      · intro x _ y _ hxy
        exact Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hxy)
    rw [← hfull, ← hnc]
    exact eq_sub_of_add_eq hsplit
  rw [Nat.padicValNat_def]
  have hζM : ‖ζ‖ = 1 := hζ.norm'_eq_one hU0
  have hζne : ζ ≠ 0 := hζ.ne_zero hU0
  have hdN' : p * p ^ (r - 1) = U := by
    rw [← pow_succ', hU]; congr 1; omega
  rcases Nat.lt_or_ge s 2 with hs | hs2
  · obtain rfl : s = 1 := by omega
    rw [hSpos 1 le_rfl (by omega), show (1:ℕ) - 1 = 0 from rfl, hS0, pow_zero, Nat.totient_one,
      pow_one, Nat.totient_prime hp]
    have hpc : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp1.le]; simp
    have hU' : (U : ℂ) = (p : ℂ) * ((p ^ (r - 1) : ℕ) : ℂ) := by rw [← hdN']; push_cast; ring
    by_cases hM0 : M = 0
    · subst hM0
      constructor
      · intro h; exfalso; apply h
        simp only [dvd_zero, if_true, pow_zero, mul_zero]
        rw [hU', hpc]; push_cast; ring
      · rintro ⟨h, _⟩; exact absurd rfl h
    · have hUM : ¬ U ∣ M := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h) (by omega)
      rw [if_neg hUM]
      by_cases hd : p ^ (r - 1) ∣ M
      · have hpM : ζ ^ (p * M) = 1 := by
          rw [hζ.pow_eq_one_iff_dvd, ← hdN']; exact Nat.mul_dvd_mul_left p hd
        rw [if_pos hd, hpM]
        have hv : multiplicity p M = r - 1 := by
          have h1 := (multiplicity_dvd_iff_le hM0).1 hd
          have h2 : ¬ r ≤ multiplicity p M := fun h =>
            hUM (by rw [hU]; exact (multiplicity_dvd_iff_le hM0).2 h)
          omega
        refine ⟨fun _ => ⟨hM0, hv⟩, fun _ => ?_⟩
        intro h
        push_cast at h
        have h2 : (p : ℂ) ^ (r - 1) * (((p - 1 : ℕ) : ℂ) * ζ ^ M + 1) = 0 := by
          linear_combination h
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero) h3
        · have h4 : ((p - 1 : ℕ) : ℂ) * ζ ^ M = -1 := by linear_combination h3
          have h5 := congrArg norm h4
          rw [norm_mul, norm_pow, hζM, one_pow, mul_one, norm_neg, norm_one,
            Complex.norm_natCast] at h5
          have : p - 1 = 1 := by exact_mod_cast h5
          omega
      · rw [if_neg hd]
        constructor
        · intro h; exfalso; apply h; simp
        · rintro ⟨_, hv⟩; exact absurd ((multiplicity_dvd_iff_le hM0).2 hv.ge) hd
  · rw [hSpos s hs1 hsr, hSpos (s - 1) (by omega) (by omega), Nat.totient_prime_pow hp (by omega),
      Nat.totient_prime_pow hp (by omega)]
    have hX1 : p ^ (s - 1) * (p - 1) * p ^ (r - s) = p ^ (r - 1) * (p - 1) := by
      rw [show r - 1 = (s - 1) + (r - s) by omega, pow_add]; ring
    have hX2 : p ^ (s - 1 - 1) * (p - 1) * p ^ (r - (s - 1)) = p ^ (r - 1) * (p - 1) := by
      rw [show r - 1 = (s - 1 - 1) + (r - (s - 1)) by omega, pow_add]; ring
    have c1 : ((p ^ (s - 1) * (p - 1) : ℕ) : ℂ) * ((p ^ (r - s) : ℕ) : ℂ) =
        ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ) := by rw [← Nat.cast_mul, hX1]
    have c2 : ((p ^ (s - 1 - 1) * (p - 1) : ℕ) : ℂ) * ((p ^ (r - (s - 1)) : ℕ) : ℂ) =
        ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ) := by rw [← Nat.cast_mul, hX2]
    have hX0 : ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ) ≠ 0 := by
      have : 0 < p ^ (r - 1) * (p - 1) := Nat.mul_pos (by positivity) (by omega)
      exact_mod_cast this.ne'
    have hBA : p ^ (r - (s - 1)) ∣ M → p ^ (r - s) ∣ M := fun h =>
      (pow_dvd_pow p (by omega)).trans h
    by_cases hM0 : M = 0
    · subst hM0
      rw [if_pos (dvd_zero _), if_pos (dvd_zero _)]
      constructor
      · intro h; exfalso; apply h; linear_combination ζ ^ 0 * c1 - ζ ^ 0 * c2
      · rintro ⟨h, _⟩; exact absurd rfl h
    · have hA' := multiplicity_dvd_iff_le (p := p) (n := r - s) hM0
      have hB' := multiplicity_dvd_iff_le (p := p) (n := r - (s - 1)) hM0
      by_cases hA : p ^ (r - s) ∣ M
      · by_cases hB : p ^ (r - (s - 1)) ∣ M
        · rw [if_pos hA, if_pos hB]
          constructor
          · intro h; exfalso; apply h; linear_combination ζ ^ M * c1 - ζ ^ M * c2
          · rintro ⟨_, hv⟩
            have := hB'.1 hB
            omega
        · rw [if_pos hA, if_neg hB]
          have hv : multiplicity p M = r - s := by
            have h1 := hA'.1 hA
            have h2 : ¬ r - (s - 1) ≤ multiplicity p M := fun h => hB (hB'.2 h)
            omega
          refine ⟨fun _ => ⟨hM0, hv⟩, fun _ => ?_⟩
          intro h
          have h2 : ζ ^ M * ((p ^ (r - 1) * (p - 1) : ℕ) : ℂ) = 0 := by
            linear_combination h - ζ ^ M * c1
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact pow_ne_zero _ hζne h3
          · exact hX0 h3
      · have hB : ¬ p ^ (r - (s - 1)) ∣ M := fun h => hA (hBA h)
        rw [if_neg hA, if_neg hB]
        constructor
        · intro h; exfalso; apply h; simp
        · rintro ⟨_, hv⟩
          exact absurd (hA'.2 hv.ge) hA

theorem Conjectures.Goldbach.PostgrhPadicValuationShellsAndBiminor : (by
  classical
  exact (∀ (p r s M : ℕ), Nat.Prime p → 3 ≤ p → 2 ≤ r → 1 ≤ s → s ≤ r → M < p ^ r → let U : ℕ := p ^ r; let Ir : Finset ℕ := (Finset.Icc 1 U).filter (fun c => Nat.Coprime c p); let Ks : ℂ := ((Ir.card : ℂ)⁻¹) * Finset.sum Ir (fun c => ((((Nat.totient (p ^ s) : ℝ) * (if c % (p ^ s) = 1 % (p ^ s) then 1 else 0) - (Nat.totient (p ^ (s - 1)) : ℝ) * (if c % (p ^ (s - 1)) = 1 % (p ^ (s - 1)) then 1 else 0) : ℝ) : ℂ)) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((c * M : ℕ) : ℂ) / (U : ℂ)))); (Ks ≠ 0 ↔ (M ≠ 0 ∧ padicValNat p M = r - s))) ∧ (∀ (p r m q U : ℕ) [NeZero q] [NeZero U], Nat.Prime p → 2 ≤ r → 1 ≤ m → m ≤ r → (hq_eq : q = p ^ (2 * r)) → (hU_eq : U = p ^ r) → ∀ (f : DirichletCharacter ℂ q → ℂ) (C : ℝ), 0 < C → (∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ‖f χ‖ ≤ C ^ 4 * (q : ℝ)) → Finset.sum (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)) (fun χ => ‖f χ‖) ≤ C ^ 2 * (q : ℝ) ^ 2 → let lowSub : Finset (DirichletCharacter ℂ U) := Finset.univ.filter (fun η : DirichletCharacter ℂ U => η.conductor ∣ p ^ (r - m)); (lowSub.card = Nat.totient (p ^ (r - m))) ∧ Finset.sum lowSub (fun η => ((q : ℝ)⁻¹) * ‖Finset.sum (Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)) (fun χ => f χ * star (f (χ * DirichletCharacter.changeLevel (⟨p ^ r, by rw [hq_eq, hU_eq]; ring⟩ : U ∣ q) η)))‖) ≤ C ^ 6 * ((p : ℝ) ^ (-(m : ℤ))) * ((q : ℝ) ^ ((5 : ℝ) / 2)))) := by
  refine ⟨?_, ?_⟩
  · intro p r s M hp hp3 hr hs1 hsr hM
    exact pvs_part1 p r s M hp hp3 hr hs1 hsr hM
  · intro p r m q U _ _ hp hr hm1 hmr hq hU
    subst hq hU
    intro f C hC hf hsum lowSub
    have hp1 : 1 < p := hp.one_lt
    have hdd : p ^ (r - m) ∣ p ^ r := pow_dvd_pow p (Nat.sub_le r m)
    have : NeZero (p ^ (r - m)) := ⟨by positivity⟩
    have hcard : lowSub.card = Nat.totient (p ^ (r - m)) := by
      have e : lowSub = Finset.univ.image (DirichletCharacter.changeLevel (R := ℂ) hdd) := by
        ext η
        simp only [lowSub, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd η hdd,
          DirichletCharacter.mem_conductorSet_iff]
        constructor
        · rintro ⟨_, χ₀, h⟩; exact ⟨χ₀, h.symm⟩
        · rintro ⟨χ₀, h⟩; exact ⟨hdd, χ₀, h.symm⟩
      rw [e, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hdd),
        Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    refine ⟨hcard, ?_⟩
    have hq0 : (0:ℝ) < ((p ^ (2 * r) : ℕ) : ℝ) := by positivity
    calc _ ≤ ∑ η ∈ lowSub, C ^ 6 * ((p ^ (2 * r) : ℕ) : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro η _
          rw [inv_mul_le_iff₀ hq0]
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum (g := fun χ => ‖f χ‖ * (C ^ 4 * ((p ^ (2 * r) : ℕ) : ℝ))) ?_).trans ?_
          · classical
            intro χ hχ
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_left
              (hf _ (pvs_prim p r hp (by omega) _ _ (Finset.mem_filter.1 hχ).2 η)) (norm_nonneg _)
          · rw [← Finset.sum_mul]
            calc _ ≤ C ^ 2 * ((p ^ (2 * r) : ℕ) : ℝ) ^ 2 * (C ^ 4 * ((p ^ (2 * r) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsum (by positivity)
              _ = _ := by ring
      _ = lowSub.card * (C ^ 6 * ((p ^ (2 * r) : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((p ^ (r - m) : ℕ) : ℝ) * (C ^ 6 * ((p ^ (2 * r) : ℕ) : ℝ) ^ 2) := by
          gcongr
          rw [hcard]; exact_mod_cast Nat.totient_le _
      _ = C ^ 6 * (p : ℝ) ^ (-(m : ℤ)) * ((p ^ (2 * r) : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
          have h5 : ((p ^ (2 * r) : ℕ) : ℝ) ^ ((5 : ℝ) / 2) = (p : ℝ) ^ (5 * r) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            rw [show ((2 * r : ℕ) : ℝ) * (5 / 2) = ((5 * r : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          rw [h5, zpow_neg, zpow_natCast]
          have h6 : (p : ℝ) ^ (5 * r) =
              (p : ℝ) ^ m * ((p : ℝ) ^ (r - m) * ((p : ℝ) ^ (2 * r)) ^ 2) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
          have hpm : (p : ℝ) ^ m ≠ 0 := by positivity
          rw [h6]; push_cast
          field_simp
