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

private theorem wfsTriv (d N : ℕ) (t X : ℝ) (hN : (N:ℝ) ≤ 2*X) :
    ‖wfSum (N/d) t‖ * (d:ℝ) ≤ 2*X := by
  have hle : ‖wfSum (N/d) t‖ ≤ (N/d : ℕ) := by
    unfold wfSum
    calc
      ‖∑ j ∈ Finset.Icc 1 (N/d), wfExp ((j : ℝ)*t)‖ ≤
          ∑ j ∈ Finset.Icc 1 (N/d), ‖wfExp ((j : ℝ)*t)‖ := norm_sum_le _ _
      _ = (N/d : ℕ) := by simp [wfExp_norm, Nat.card_Icc]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans
    ((by exact_mod_cast Nat.div_mul_le_self N d : (↑(N/d) : ℝ)* ↑d ≤ ↑N).trans hN)

private noncomputable def wfsK (q : ℕ) (a : ℤ) (β : ℝ) (d : ℕ) : ℤ :=
  round ((d : ℝ)*((a : ℝ)/(q : ℝ)+β))

private noncomputable def wfsNum (q : ℕ) (a : ℤ) (β : ℝ) (d : ℕ) : ℤ :=
  (d : ℤ)*a - wfsK q a β d * (q : ℤ)

private theorem wfsAbsNum (q : ℕ) (a : ℤ) (β : ℝ) (d : ℕ) (hq : 0 < q) :
    |(wfsNum q a β d : ℝ)| =
      |(d : ℝ)*((a : ℝ)/(q : ℝ)+β) - (wfsK q a β d : ℝ) - (d : ℝ)*β| * (q : ℝ) := by
  let q' : ℝ := (q : ℝ)
  have hq' : 0 < q' := by positivity
  dsimp only [wfsNum]
  have he : ((d : ℝ)*((a : ℝ)/(q : ℝ)+β) - (wfsK q a β d : ℝ) - (d : ℝ)*β) *
      (q : ℝ) = (((d : ℤ)*a - wfsK q a β d * (q : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [← he, abs_mul, abs_of_pos hq']

private theorem wfsZeroDvd (q d : ℕ) (a : ℤ) (β : ℝ) (hc : a.natAbs.Coprime q)
    (hz : wfsNum q a β d = 0) : q ∣ d := by
  have hqa : (q : ℤ) ∣ (d : ℤ)*a := by
    refine ⟨wfsK q a β d, ?_⟩
    exact (sub_eq_zero.mp hz).trans (mul_comm _ _)
  exact hc.symm.dvd_of_dvd_mul_right (by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hqa)

private theorem wfsInj (q : ℕ) (a : ℤ) (β : ℝ) (hq : 0 < q) (hc : a.natAbs.Coprime q)
    (d e : ℕ) (hquot : d/q=e/q) (hnum : wfsNum q a β d = wfsNum q a β e) :
    d = e := by
  have hqa : (q : ℤ) ∣ ((d : ℤ)-(e : ℤ))*a := by
    refine ⟨wfsK q a β d-wfsK q a β e, ?_⟩
    unfold wfsNum at hnum
    linarith only [hnum]
  have hqd : q ∣ ((d : ℤ)-(e : ℤ)).natAbs := hc.symm.dvd_of_dvd_mul_right (by
    simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp hqa)
  have hm₁ := Nat.div_add_mod d q
  have hm₂ := Nat.div_add_mod e q
  rw [hquot] at hm₁
  have hm₁' : (q : ℤ)*((e/q : ℕ) : ℤ)+((Nat.mod d q : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hm₁
  have hm₂' : (q : ℤ)*((e/q : ℕ) : ℤ)+((Nat.mod e q : ℕ) : ℤ) = (e : ℤ) := by exact_mod_cast hm₂
  have hdiff : (d : ℤ)-(e : ℤ) = ((Nat.mod d q : ℕ) : ℤ)-((Nat.mod e q : ℕ) : ℤ) := by
    linarith only [hm₁',hm₂']
  by_contra hne
  have hlt : |(d : ℤ)-(e : ℤ)| < (q : ℤ) := by
    rw [hdiff, abs_lt]
    have he : ((Nat.mod e q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast Nat.mod_lt e hq
    have hd : ((Nat.mod d q : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast Nat.mod_lt d hq
    omega
  rw [← Int.natCast_natAbs] at hlt
  have hpos : 0 < ((d : ℤ)-(e : ℤ)).natAbs := by omega
  have := Nat.le_of_dvd hpos hqd
  omega

private theorem wfsHarmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((k : ℝ)⁻¹)) = (harmonic n : ℝ) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  unfold harmonic
  push_cast
  rw [show Order.succ n - 1 = n by change n+1-1=n; omega]
  simp only [add_comm (1:ℝ)]

set_option maxHeartbeats 1400000 in
private theorem wfsEst (X : ℝ) (R q N : ℕ) (a : ℤ) (β : ℝ) (hX : 2 ≤ X)
    (hq : 0 < q) (hR : 4*(R : ℝ) ≤ Real.sqrt X) (hN : (N:ℝ) ≤ 2*X)
    (hqs : (q:ℝ) ≤ Real.sqrt X) (hc : a.natAbs.Coprime q)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) :
    (∑ d ∈ Finset.Icc 1 R, ‖wfSum (N/d) ((d:ℝ)*((a:ℝ)/(q:ℝ)+β))‖)
       ≤ 12*(1+Real.log (2*X))*X/((q:ℝ)*(1+X*|β|)) := by
  classical
  let s := Real.sqrt X
  let H := (q:ℝ)*(1+X*|β|)
  let L := 1+Real.log (2*X)
  let t := fun d : ℕ => (d:ℝ)*((a:ℝ)/(q:ℝ)+β)
  let w := wfsNum q a β
  let k := wfsK q a β
  let A := fun d : ℕ => ‖wfSum (N/d) (t d)‖
  let D := Finset.Icc 1 R
  let D₀ := D.filter (fun d => w d = 0)
  let D₁ := D.filter (fun d => w d ≠ 0)
  have hX0 : 0 ≤ X := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s*s = X := by simpa [pow_two] using Real.sq_sqrt hX0
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hH : 0 < H := by dsimp [H]; positivity
  have hL : 0 ≤ L := by
    have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*X)
    dsimp [L]
    linarith
  have hβ' : |β| * ((q:ℝ)*s) ≤ 2 := (le_div_iff₀ (mul_pos hqr hs)).1 hβ
  have hbX : (q:ℝ)*X*|β| ≤ 2*s := by
    calc
      (q:ℝ)*X*|β| = (|β| * ((q:ℝ)*s))*s := by rw [← hs2]; ring
      _ ≤ 2*s := mul_le_mul_of_nonneg_right hβ' hs.le
  have hHs : H ≤ 3*s := by dsimp [H]; change (q:ℝ) ≤ s at hqs; nlinarith
  have hsX : s ≤ X := by
    have hs1 : 1 ≤ s := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]
  have hqX : (q:ℝ) ≤ 2*X := by linarith
  have hdivX : ((R/q : ℕ):ℝ) ≤ 2*X := by
    have h := Nat.div_le_self R q
    have hr : ((R/q : ℕ):ℝ) ≤ (R:ℝ) := by exact_mod_cast h
    linarith
  have hrow (d : ℕ) (hd : d ∈ D) :
      (d:ℝ)*|β| * (q:ℝ) ≤ 1/2 := by
    have hdr : (d:ℝ) ≤ (R:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hds : 4*(d:ℝ) ≤ s := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hds (mul_nonneg hqr.le (abs_nonneg β))]
  have hk (d : ℕ) : |t d-(k d : ℝ)| ≤ 1/2 := abs_sub_round (t d)
  have hgeom (d : ℕ) : A d*(4*|t d-(k d:ℝ)|) ≤ 2 := wfGeom _ _ _ (hk d)
  have hA (d : ℕ) : 0 ≤ A d := norm_nonneg _
  have hD₀ (d : ℕ) (hd : d ∈ D₀) : q ∣ d := wfsZeroDvd q d a β hc (Finset.mem_filter.mp hd).2
  have hterm0 (d : ℕ) (hd : d ∈ D₀) :
      A d ≤ (3*X/H)*(((d/q : ℕ):ℝ)⁻¹) := by
    have hdd := (Finset.mem_filter.mp hd).1
    have hdvd := hD₀ d hd
    have hdr : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hdd).1
    have ht : t d-(k d:ℝ) = (d:ℝ)*β := by
      have hcast : (w d : ℝ) = 0 := by exact_mod_cast (Finset.mem_filter.mp hd).2
      have hw' := wfsAbsNum q a β d hq
      change |(w d : ℝ)| = |t d-(k d:ℝ)-(d:ℝ)*β| * (q:ℝ) at hw'
      rw [hcast, abs_zero] at hw'
      have he := (mul_eq_zero.mp hw'.symm).resolve_right hqr.ne'
      exact sub_eq_zero.mp (abs_eq_zero.mp he)
    have hgeo := hgeom d
    rw [ht, abs_mul, abs_of_pos hdr] at hgeo
    have hprod : A d*(d:ℝ)*(1+X*|β|) ≤ 3*X := by
      have hmin : A d*(d:ℝ)*|β| ≤ 1/2 := by nlinarith
      nlinarith [wfsTriv d N (t d) X hN, mul_le_mul_of_nonneg_right hmin hX0]
    have hqdiv : 0 < d/q := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hdd).1 hdvd) hq
    have hqdivr : 0 < (((d/q : ℕ):ℝ)) := by exact_mod_cast hqdiv
    have hm : (((d/q : ℕ):ℝ))*(q:ℝ) = (d:ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hqdivr).2
    apply (le_div_iff₀ hH).2
    calc
      A d * (↑(d/q) : ℝ) * H = A d * ((↑(d/q) : ℝ)*(q:ℝ))*(1+X*|β|) := by dsimp [H]; ring
      _ ≤ _ := by rwa [hm]
  have hterm1 (d : ℕ) (hd : d ∈ D₁) :
      1 ≤ (w d).natAbs ∧ (w d).natAbs ≤ q ∧
      A d ≤ (q:ℝ) * (((w d).natAbs : ℝ)⁻¹) := by
    obtain ⟨hdd,hw0⟩ := Finset.mem_filter.mp hd
    have hwcast : ((w d).natAbs : ℝ) = |(w d : ℝ)| := by
      calc
        _ = ((↑(w d).natAbs : ℤ) : ℝ) := by exact (Int.cast_natCast _).symm
        _ = _ := (congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs (w d))).trans Int.cast_abs
    have hwpos : 0 < (w d).natAbs := Int.natAbs_pos.mpr hw0
    have hwposr : 0 < ((w d).natAbs : ℝ) := by exact_mod_cast hwpos
    have hwa := wfsAbsNum q a β d hq
    change |(w d : ℝ)| = |t d-(k d:ℝ)-(d:ℝ)*β| * (q:ℝ) at hwa
    have hwle : ((w d).natAbs : ℝ) ≤ (|t d-(k d:ℝ)|+(d:ℝ)*|β|)*(q:ℝ) := by
      rw [hwcast, hwa]
      apply mul_le_mul_of_nonneg_right _ hqr.le
      rw [sub_eq_add_neg]
      calc
        _ ≤ |t d-(k d:ℝ)|+|-((d:ℝ)*β)| := abs_add_le _ _
        _ = _ := by rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ))]
    have hwq : ((w d).natAbs : ℝ) ≤ (q:ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (hk d) hqr.le
      nlinarith [hrow d hdd]
    have hw1 : (1 : ℝ) ≤ ((w d).natAbs : ℝ) := by exact_mod_cast hwpos
    have hwlow : ((w d).natAbs : ℝ) ≤ 2*|t d-(k d:ℝ)| * (q:ℝ) := by
      nlinarith [hrow d hdd]
    refine ⟨hwpos, by exact_mod_cast hwq, ?_⟩
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hwposr).2
    nlinarith [mul_le_mul_of_nonneg_left hwlow (hA d), mul_le_mul_of_nonneg_right (hgeom d) hqr.le]
  have hsum0 : (∑ d ∈ D₀, A d) ≤ (3*X/H)*(harmonic (R/q) : ℝ) := by
    rw [← wfsHarmonic, Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun d : ℕ => d/q) ?_ ?_ hterm0 (fun _ _ _ => by positivity)
    · intro d hd e he heq
      have h1 := Nat.div_mul_cancel (hD₀ d hd)
      have h2 := Nat.div_mul_cancel (hD₀ e he)
      change d/q=e/q at heq
      rw [heq] at h1
      exact h1.symm.trans h2
    · intro m hm
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hm
      have hdd := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hdd.1 (hD₀ d hd)) hq,
        Nat.div_le_div_right hdd.2⟩
  have hsum1 : (∑ d ∈ D₁, A d) ≤ (↑(R/q + 1) : ℝ)*(2*(q:ℝ)*(harmonic q : ℝ)) := by
    let E := (Finset.range (R/q+1)).product ((Finset.Icc 1 q).product (Finset.univ : Finset Bool))
    let F := fun d : ℕ => (d/q, (w d).natAbs, decide (w d < 0))
    let G := fun p : ℕ × ℕ × Bool => (q:ℝ)*(p.2.1 : ℝ)⁻¹
    have hle : (∑ d ∈ D₁, A d) ≤ ∑ p ∈ E, G p := by
      refine Finset.sum_le_sum_of_injOn F ?_ ?_ (fun d hd => (hterm1 d hd).2.2) (fun _ _ _ => by dsimp [G]; positivity)
      · intro d _ e _ hef
        have hquot : d/q=e/q := congrArg Prod.fst hef
        have hnat : (w d).natAbs=(w e).natAbs := congrArg (fun p : ℕ × ℕ × Bool => p.2.1) hef
        have hsign : decide (w d < 0)=decide (w e < 0) := congrArg (fun p : ℕ × ℕ × Bool => p.2.2) hef
        apply wfsInj q a β hq hc d e hquot
        change w d = w e
        rcases Int.natAbs_eq_natAbs_iff.mp hnat with heq | heq
        · exact heq
        · by_cases hneg : w d < 0
          · have hm : w e < 0 := by simpa [hneg, eq_comm] using hsign
            omega
          · have hm : ¬ w e < 0 := by simpa [hneg, eq_comm] using hsign
            have hdpos : 0 ≤ w d := le_of_not_gt hneg
            have hepos : 0 ≤ w e := le_of_not_gt hm
            omega
      · intro p hp
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
        have hdd := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        have hdiv : d/q ≤ R/q := Nat.div_le_div_right hdd
        have hnum := hterm1 d hd
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv),
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hnum.1,hnum.2.1⟩,
            Finset.mem_univ _⟩⟩
    refine hle.trans (le_of_eq ?_)
    change (∑ p ∈ (Finset.range (R/q+1)).product
      ((Finset.Icc 1 q).product (Finset.univ : Finset Bool)), G p) = _
    refine (Finset.sum_product (Finset.range (R/q+1))
      ((Finset.Icc 1 q).product (Finset.univ : Finset Bool)) G).trans ?_
    have hinner (m : ℕ) :
        (∑ y ∈ (Finset.Icc 1 q).product (Finset.univ : Finset Bool), G (m,y)) =
          2*(q:ℝ)*(harmonic q : ℝ) := by
      refine (Finset.sum_product (Finset.Icc 1 q) (Finset.univ : Finset Bool)
        (fun y : ℕ × Bool => G (m,y))).trans ?_
      simp only [G, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← wfsHarmonic, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    simp only [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hlogq : (harmonic q : ℝ) ≤ L :=
    (harmonic_le_one_add_log q).trans (add_le_add_right (Real.log_le_log hqr hqX) 1)
  have hlogR : (harmonic (R/q) : ℝ) ≤ L := by
    by_cases hz : R/q = 0
    · simpa [hz] using hL
    have hp : 0 < (((R/q : ℕ):ℝ)) := by exact_mod_cast Nat.pos_of_ne_zero hz
    exact (harmonic_le_one_add_log _).trans (add_le_add_right (Real.log_le_log hp hdivX) 1)
  have hblock : (↑(R/q+1) : ℝ)*(q:ℝ) ≤ (5/4)*s := by
    have hpart : (((R/q : ℕ):ℝ))*(q:ℝ) ≤ (R:ℝ) := by exact_mod_cast Nat.div_mul_le_self R q
    push_cast
    nlinarith
  have hblockH : (↑(R/q+1) : ℝ)*(q:ℝ)*H ≤ 4*X := by
    have hp := mul_le_mul hblock hHs hH.le (show 0 ≤ (5/4)*s by positivity)
    nlinarith
  change (∑ d ∈ D, A d) ≤ 12*L*X/H
  apply (le_div_iff₀ hH).2
  rw [← Finset.sum_filter_add_sum_filter_not D (fun d => w d = 0) A]
  change ((∑ d ∈ D₀, A d) + ∑ d ∈ D₁, A d) * H ≤ _
  have h0 : (∑ d ∈ D₀, A d)*H ≤ 3*X*L := by
    have hh := mul_le_mul_of_nonneg_right
      (hsum0.trans (mul_le_mul_of_nonneg_left hlogR (by positivity))) hH.le
    have he : (3*X/H*L)*H = 3*X*L := by field_simp
    simpa only [he] using hh
  have h1 : (∑ d ∈ D₁, A d)*H ≤ 8*X*L := by
    have hh := mul_le_mul_of_nonneg_right (hsum1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogq (by positivity)) (by positivity))) hH.le
    nlinarith [mul_le_mul_of_nonneg_right hblockH hL]
  nlinarith [mul_nonneg hX0 hL]

theorem Conjectures.Goldbach.AlpogeWangRamanujanWideFareyShortDivisorSum : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let height := fun (X : ℝ) (q : ℕ) (β : ℝ) => (q : ℝ)*(1+X*|β|)
    let row := fun (N d : ℕ) (α : ℝ) =>
      ∑ j ∈ Finset.Icc 1 (N/d), e ((d : ℝ)*(j : ℝ)*α)
    ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (R q N : ℕ) (a : ℤ) (β W : ℝ) (v : ℕ → ℂ),
        2 ≤ X → 0 < R → 0 < q → (4*(R : ℝ)) ≤ Real.sqrt X →
        (N : ℝ) ≤ 2*X → (q : ℝ) ≤ Real.sqrt X → a.natAbs.Coprime q →
        |β| ≤ 2/((q : ℝ)*Real.sqrt X) → 0 ≤ W →
        (∀ d ∈ Finset.Icc 1 R, ‖v d‖ ≤ W) →
        ‖∑ d ∈ Finset.Icc 1 R, v d*row N d ((a : ℝ)/(q : ℝ)+β)‖ ≤
          C*W*(1+Real.log (2*X))*X/height X q β) := by
  classical
  dsimp only
  refine ⟨12, by norm_num, ?_⟩
  intro X R q N a β W v hX _hR hq hRs hN hqs hcop hβ hW hWv
  have h := wfsEst X R q N a β hX hq hRs hN hqs hcop hβ
  let H := (q:ℝ)*(1+X*|β|)
  let f := fun d : ℕ => wfSum (N/d) ((d:ℝ)*((a:ℝ)/(q:ℝ)+β))
  change ‖∑ d ∈ Finset.Icc 1 R, v d*(∑ j ∈ Finset.Icc 1 (N/d),
    wfExp ((d : ℝ)*(j : ℝ)*((a : ℝ)/(q : ℝ)+β)))‖ ≤ _
  have he : ∀ d : ℕ, (∑ j ∈ Finset.Icc 1 (N/d),
      wfExp ((d : ℝ)*(j : ℝ)*((a : ℝ)/(q : ℝ)+β))) = f d := by
    intro d
    unfold f wfSum
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ring
  simp_rw [he]
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 R, ‖v d*f d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 R, W*‖f d‖ := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hWv d hd) (norm_nonneg _)
    _ = W*(∑ d ∈ Finset.Icc 1 R, ‖f d‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ W*(12*(1+Real.log (2*X))*X/H) := mul_le_mul_of_nonneg_left h hW
    _ = _ := by dsimp [H]; ring
