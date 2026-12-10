import Mathlib

private noncomputable def wfExp (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private noncomputable def wfSum (M : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 M, wfExp ((j : ℝ) * t)

private theorem wfExp_norm (t : ℝ) : ‖wfExp t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem wfExp_add (s t : ℝ) : wfExp (s+t) = wfExp s * wfExp t := by
  unfold wfExp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wfExp_int (k : ℤ) : wfExp (k : ℝ) = 1 := by
  unfold wfExp
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem wfExp_chord (s : ℝ) (hs : |s| ≤ 1/2) :
    4*|s| ≤ ‖wfExp s - 1‖ := by
  unfold wfExp
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * s / 2 = Real.pi*s by ring, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hpi := Real.pi_pos
  have ha : |Real.pi*s| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith [mul_le_mul_of_nonneg_left hs hpi.le]
  have h := Real.mul_abs_le_abs_sin ha
  rw [abs_mul, abs_of_pos hpi] at h
  have h' : 2 / Real.pi * (Real.pi * |s|) = 2*|s| := by
    field_simp
  rw [h'] at h
  linarith

private theorem wfGeom (M : ℕ) (t : ℝ) (k : ℤ) (hk : |t - (k : ℝ)| ≤ 1/2) :
    ‖wfSum M t‖ * (4 * |t - (k : ℝ)|) ≤ 2 := by
  let z := wfExp t
  have hzn : ‖z‖ = 1 := wfExp_norm t
  have hpow (j : ℕ) : wfExp ((j : ℝ)*t) = z^j := by
    have he : ((2 * Real.pi * ((j : ℝ)*t) : ℝ) : ℂ) * Complex.I =
        (j : ℂ) * (((2 * Real.pi * t : ℝ) : ℂ)*Complex.I) := by push_cast; ring
    exact (congrArg Complex.exp he).trans (Complex.exp_nat_mul _ _)
  have hr : wfSum M t = (∑ j ∈ Finset.range M, z^j) * z := by
    unfold wfSum
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : 1 + (j : ℝ) = ((1+j : ℕ) : ℝ) := by simp
    rw [hj, hpow, Nat.add_comm 1 j, pow_succ]
  have htel : wfSum M t * (z - 1) = (z^M - 1) * z := by
    rw [hr, mul_right_comm, geom_sum_mul]
  have hprod : ‖wfSum M t‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, htel, norm_mul, hzn, mul_one]
    calc
      ‖z^M - 1‖ ≤ ‖z^M‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hzn, one_pow, norm_one]; norm_num
  have hshift : wfExp (t - (k : ℝ)) = z := by
    have ht : t = t - (k : ℝ) + (k : ℝ) := by ring
    change _ = wfExp t
    conv_rhs => rw [ht, wfExp_add, wfExp_int, mul_one]
  have hc := wfExp_chord (t-(k:ℝ)) hk
  rw [hshift] at hc
  exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans hprod

private theorem nr_small_multiple {q : ℕ} {z : ℤ} (hdiv : (q : ℤ) ∣ z)
    (hlt : |z| < (q : ℤ)) : z = 0 := by
  by_contra hne
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hne
  have hle := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdiv)
  rw [← Int.natCast_natAbs] at hlt
  omega

private theorem nr_bin_dist (q x y : ℕ) (hq : 0 < q) (hbin : x/q = y/q) :
    |(x : ℤ)-(y : ℤ)| < (q : ℤ) := by
  have h₁ := Nat.div_add_mod x q
  have h₂ := Nat.div_add_mod y q
  rw [hbin] at h₁
  have h₁' : (q : ℤ)*((y/q : ℕ) : ℤ)+((Nat.mod x q : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast h₁
  have h₂' : (q : ℤ)*((y/q : ℕ) : ℤ)+((Nat.mod y q : ℕ) : ℤ) = (y : ℤ) := by exact_mod_cast h₂
  have hdiff : (x : ℤ)-(y : ℤ) = ((Nat.mod x q : ℕ) : ℤ)-((Nat.mod y q : ℕ) : ℤ) := by
    linarith only [h₁',h₂']
  rw [hdiff, abs_lt]
  have hy : ((Nat.mod y q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast Nat.mod_lt y hq
  have hx : ((Nat.mod x q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast Nat.mod_lt x hq
  omega

private theorem nr_block_inj (q r : ℕ) (a : ℤ) (k : ℕ → ℤ) (hq : 0 < q)
    (u v : ℕ) (hu : u < r) (hv : v < r) :
    let w := fun b : ℕ => a*(r:ℤ)+(b:ℤ)*(q:ℤ)-k b*((q*r : ℕ):ℤ)
    w u ≠ 0 → w v ≠ 0 →
    ((w u).natAbs - 1)/q = ((w v).natAbs - 1)/q →
    decide (w u < 0) = decide (w v < 0) → u = v := by
  dsimp only
  let w := fun b : ℕ => a*(r:ℤ)+(b:ℤ)*(q:ℤ)-k b*((q*r : ℕ):ℤ)
  change w u ≠ 0 → w v ≠ 0 → ((w u).natAbs-1)/q = ((w v).natAbs-1)/q →
      decide (w u < 0) = decide (w v < 0) → u=v
  intro hnu hnv hbin hsign
  have hdist := nr_bin_dist q ((w u).natAbs-1) ((w v).natAbs-1) hq hbin
  have hau := Int.natAbs_pos.mpr hnu
  have hav := Int.natAbs_pos.mpr hnv
  have hh : (↑((w u).natAbs-1) : ℤ) - (↑((w v).natAbs-1) : ℤ) =
      ((w u).natAbs : ℤ) - ((w v).natAbs : ℤ) := by omega
  rw [hh, Int.natCast_natAbs, Int.natCast_natAbs] at hdist
  have hdist' : |w u-w v| < (q:ℤ) := by
    by_cases hs : w u < 0
    · have ht : w v < 0 := by simpa [hs, eq_comm] using hsign
      simpa only [abs_of_neg hs, abs_of_neg ht, neg_sub_neg, abs_sub_comm] using hdist
    · have ht : ¬ w v < 0 := by simpa [hs, eq_comm] using hsign
      simpa only [abs_of_nonneg (le_of_not_gt hs), abs_of_nonneg (le_of_not_gt ht)] using hdist
  have hdiv : (q : ℤ) ∣ w u-w v := by
    refine ⟨(u:ℤ)-(v:ℤ)-(k u-k v)*(r:ℤ), ?_⟩
    dsimp only [w]
    push_cast
    ring
  have heq := nr_small_multiple hdiv hdist'
  have hmul : ((u:ℤ)-(v:ℤ)) * (q:ℤ) =
      ((k u-k v) * (r:ℤ)) * (q:ℤ) := by
    dsimp only [w] at heq
    push_cast at heq
    linarith only [heq]
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hvd : (r:ℤ) ∣ (u:ℤ)-(v:ℤ) :=
    ⟨k u-k v, (mul_right_cancel₀ hq' hmul).trans (mul_comm _ _)⟩
  have hluv : |(u:ℤ)-(v:ℤ)| < (r:ℤ) := by rw [abs_lt]; omega
  have h := nr_small_multiple hvd hluv
  omega

private theorem nr_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹)) = (harmonic n : ℝ) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  unfold harmonic
  push_cast
  rw [show Order.succ n - 1 = n by change n+1-1=n; omega]
  simp only [add_comm (1:ℝ)]

set_option maxHeartbeats 380000 in
private theorem nr_est (q r N : ℕ) (a : ℤ) (β : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hβ : |β| ≤ 1/(2*(q:ℝ)*(r:ℝ))) :
    (∑ b ∈ (Finset.range r).filter
      (fun (b : ℕ) => ¬ ((q*r : ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*(q:ℤ)),
      ‖wfSum N ((a:ℝ)/(q:ℝ)+(b:ℝ)/(r:ℝ)+β)‖) ≤
      12*(r:ℝ)*((q:ℝ)+1+Real.log (r:ℝ)) := by
  classical
  let P : ℝ := (q:ℝ)*(r:ℝ)
  let t := fun b : ℕ => (a:ℝ)/(q:ℝ)+(b:ℝ)/(r:ℝ)+β
  let k := fun b : ℕ => round (t b)
  let w := fun b : ℕ => a*(r:ℤ)+(b:ℤ)*(q:ℤ)-k b*((q*r : ℕ):ℤ)
  let D := (Finset.range r).filter (fun (b : ℕ) => ¬ ((q*r : ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*(q:ℤ))
  let A := fun b : ℕ => ‖wfSum N (t b)‖
  let m := fun b : ℕ => ((w b).natAbs-1)/q
  let G := fun j : ℕ => if j=0 then P else (r:ℝ)*(j:ℝ)⁻¹
  let E := (Finset.range r).product (Finset.univ : Finset Bool)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hrr : 0 < (r:ℝ) := by exact_mod_cast hr
  have hP : 0 < P := mul_pos hqr hrr
  have hP1 : 1 ≤ P := by
    dsimp [P]
    exact (by norm_num : (1:ℝ) * 1 = 1) ▸
      (mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast hr) (by norm_num) hqr.le)
  have hsmall : |β| * P ≤ 1/2 := by
    have hb := (le_div_iff₀ (show 0 < 2*(q:ℝ)*(r:ℝ) by positivity)).1 hβ
    dsimp [P]
    nlinarith
  have hk (b : ℕ) : |t b-(k b:ℝ)| ≤ 1/2 := abs_sub_round (t b)
  have hw0 (b : ℕ) (hb : b ∈ D) : w b ≠ 0 := by
    intro hw
    exact (Finset.mem_filter.mp hb).2 ⟨k b, (sub_eq_zero.mp hw).trans (mul_comm _ _)⟩
  have he (b : ℕ) : (w b:ℝ) = (t b-(k b:ℝ)-β)*P := by
    dsimp only [w,t,P]
    push_cast
    field_simp
    ring
  have hwa (b : ℕ) : ((w b).natAbs : ℝ) ≤ (|t b-(k b:ℝ)|+|β|)*P := by
    have hc : ((w b).natAbs : ℝ) = |(w b : ℝ)| :=
      ((Int.cast_natCast _).symm).trans
        ((congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (w b))).trans Int.cast_abs)
    rw [hc, he, abs_mul, abs_of_pos hP, sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right (by simpa only [abs_neg] using
      (abs_add_le (t b-(k b:ℝ)) (-β))) hP.le
  have h_wP (b : ℕ) : (w b).natAbs ≤ q*r := by
    have ht := mul_le_mul_of_nonneg_right (hk b) hP.le
    have hh := hwa b
    have hrw : ((w b).natAbs : ℝ) ≤ (q:ℝ)*(r:ℝ) := by
      change ((w b).natAbs : ℝ) ≤ P
      nlinarith
    exact_mod_cast hrw
  have hAb (b : ℕ) (hb : b ∈ D) : A b * ((w b).natAbs : ℝ) ≤ P := by
    have hpos : 0 < (w b).natAbs := Int.natAbs_pos.mpr (hw0 b hb)
    have hposr : 1 ≤ ((w b).natAbs : ℝ) := by exact_mod_cast hpos
    have hmin : ((w b).natAbs : ℝ) ≤ 2*|t b-(k b:ℝ)| * P := by
      nlinarith [hwa b]
    have hgeo : A b*(4*|t b-(k b:ℝ)|) ≤ 2 := wfGeom _ _ _ (hk b)
    nlinarith [mul_le_mul_of_nonneg_left hmin (norm_nonneg (wfSum N (t b))),
      mul_le_mul_of_nonneg_right hgeo hP.le]
  have hbound (b : ℕ) (hb : b ∈ D) : A b ≤ G (m b) := by
    have hpos : 0 < (w b).natAbs := Int.natAbs_pos.mpr (hw0 b hb)
    have hposr : 1 ≤ ((w b).natAbs : ℝ) := by exact_mod_cast hpos
    have ha : 0 ≤ A b := norm_nonneg _
    by_cases hzero : m b=0
    · dsimp [G]
      rw [ite_eq_left hzero]
      nlinarith [hAb b hb, mul_le_mul_of_nonneg_left hposr ha]
    · dsimp [G]
      rw [ite_eq_right hzero, ← div_eq_mul_inv]
      have hmr : 0 < (m b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
      have hle : m b * q ≤ (w b).natAbs :=
        (Nat.div_mul_le_self ((w b).natAbs-1) q).trans (Nat.sub_le _ _)
      have hle' : (m b : ℝ)*(q:ℝ) ≤ ((w b).natAbs : ℝ) := by exact_mod_cast hle
      apply (le_div_iff₀ hmr).2
      apply le_of_mul_le_mul_right _ hqr
      dsimp [P] at *
      nlinarith [mul_le_mul_of_nonneg_left hle' ha, hAb b hb]
  have htotal : (∑ b ∈ D, A b) ≤ ∑ p ∈ E, G p.1 := by
    refine Finset.sum_le_sum_of_injOn (fun b => (m b,decide (w b<0))) ?_ ?_
      (fun b hb => hbound b hb) (fun p _ _ => ?_)
    · intro u hu v hv huv
      exact nr_block_inj q r a k hq u v
        (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
        (hw0 u hu) (hw0 v hv) (congrArg Prod.fst huv) (congrArg Prod.snd huv)
    · intro p hp
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
      have hlt : (w b).natAbs-1 < r*q := by
        have hh := h_wP b
        rw [mul_comm r q]
        have hh' : 0 < (w b).natAbs := Int.natAbs_pos.mpr (hw0 b hb)
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).2 hlt),
        Finset.mem_univ _⟩
    · dsimp only [G]
      split_ifs <;> positivity
  have hG : (∑ p ∈ E, G p.1) = 2*∑ j ∈ Finset.range r, G j := by
    refine (Finset.sum_product (Finset.range r) (Finset.univ : Finset Bool) (fun p => G p.1)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
  have hG' : (∑ j ∈ Finset.range r, G j) ≤ P+(r:ℝ)*(harmonic r : ℝ) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hr)]
    have hG0 : G 0 = P := by simp [G]
    rw [hG0, ← nr_harmonic, Finset.mul_sum, add_comm P]
    apply add_le_add_left
    refine Finset.sum_le_sum_of_injOn (fun i => i) (fun _ _ _ _ he => he) ?_ ?_
      (fun _ _ _ => by positivity)
    · intro p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, (Finset.mem_range.mp hj).le⟩
    · intro p hp
      dsimp [G]
      rw [ite_eq_right (Finset.mem_erase.mp hp).1]
  change (∑ b ∈ D, A b) ≤ _
  rw [hG] at htotal
  have hlog := harmonic_le_one_add_log r
  have hpos : 0 ≤ (q:ℝ)+1+Real.log (r:ℝ) := by
    have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have hl := Real.log_nonneg hr1
    linarith
  dsimp [P] at *
  nlinarith [mul_le_mul_of_nonneg_left hlog hrr.le, mul_le_mul_of_nonneg_left hG' (show (0:ℝ) ≤ 2 by norm_num),
    mul_nonneg hrr.le hpos]

theorem Conjectures.Goldbach.AlpogeWangRamanujanNonresonantGeometricShell : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (q r N : ℕ) (a : ℤ) (β : ℝ), 0 < q → 0 < r →
      |β| ≤ 1/(2*(q : ℝ)*(r : ℝ)) →
      let allowed := (Finset.range r).filter
        (fun b => ¬ ((q*r : ℕ) : ℤ) ∣ a*(r : ℤ)+(b : ℤ)*(q : ℤ))
      (∑ b ∈ allowed,
        ‖∑ n ∈ Finset.Icc 1 N,
          e ((n : ℝ)*((a : ℝ)/(q : ℝ)+(b : ℝ)/(r : ℝ)+β))‖) ≤
        12*(r : ℝ)*((q : ℝ)+1+Real.log (r : ℝ))) := by
  classical
  dsimp only
  intro q r N a β hq hr hβ
  let p : ℤ → Prop := fun b => ¬ ((q*r : ℕ) : ℤ) ∣ a*(r:ℤ)+b*(q:ℤ)
  let f : ℤ → ℝ := fun b => ‖wfSum N ((a:ℝ)/(q:ℝ)+(b:ℝ)/(r:ℝ)+β)‖
  let cast : ℕ → ℤ := fun b => (b:ℤ)
  change (∑ b ∈ ((Finset.range r >>= fun b : ℕ => (pure (cast b) : Finset ℤ)).filter p), f b) ≤ _
  have hcast : (Finset.range r >>= fun b : ℕ => (pure (cast b) : Finset ℤ)) =
      (Finset.range r).image cast := by
    simp only [Finset.bind_def, Finset.pure_def, Finset.sup_singleton_apply]
    ext i
    simp only [Finset.mem_image]
  rw [hcast]
  have hi : ((Finset.range r).image cast).filter p =
    ((Finset.range r).filter (fun b => p (cast b))).image cast := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hp⟩
      exact ⟨b, ⟨hb, hp⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hp⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hp⟩
  rw [hi, Finset.sum_image]
  · simpa only [f, p, cast, Int.cast_natCast] using nr_est q r N a β hq hr hβ
  · intro x _ y _ hxy
    change (x:ℤ) = (y:ℤ) at hxy
    exact_mod_cast hxy
