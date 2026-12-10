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

private theorem wfFarey (X : ℝ) (q d N : ℕ) (a : ℤ) (β : ℝ)
    (hX : 2 ≤ X) (hq : 0 < q) (hd : 0 < d) (hN : (N : ℝ) ≤ 2*X)
    (hqs : (q : ℝ) ≤ Real.sqrt X) (hcop : a.natAbs.Coprime q)
    (hβ : |β| ≤ 2 / ((q : ℝ) * Real.sqrt X)) :
    ‖wfSum (N/d) ((d : ℝ) * ((a : ℝ)/(q : ℝ)+β))‖
      ≤ 24*X/((q : ℝ)*(1+X*|β|)) := by
  let s := Real.sqrt X
  let H := (q : ℝ)*(1+X*|β|)
  let t := (d : ℝ)*((a : ℝ)/(q : ℝ)+β)
  let A := ‖wfSum (N/d) t‖
  have hX0 : 0 ≤ X := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s*s = X := by simpa [pow_two] using Real.sq_sqrt hX0
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA : 0 ≤ A := norm_nonneg _
  have hH : 0 < H := by dsimp [H]; positivity
  change A ≤ 24*X/H
  apply (le_div_iff₀ hH).2
  have hβ' : |β| * ((q : ℝ)*s) ≤ 2 := (le_div_iff₀ (mul_pos hqr hs)).1 hβ
  have hbX : (q : ℝ)*X*|β| ≤ 2*s := by
    calc
      (q : ℝ)*X*|β| = (|β| * ((q : ℝ)*s))*s := by rw [← hs2]; ring
      _ ≤ 2*s := mul_le_mul_of_nonneg_right hβ' hs.le
  have hHs : H ≤ 3*s := by dsimp [H]; change (q : ℝ) ≤ s at hqs; nlinarith
  have htriv : A ≤ (N/d : ℕ) := by
    dsimp only [A, wfSum]
    calc
      ‖∑ j ∈ Finset.Icc 1 (N/d), wfExp ((j : ℝ)*t)‖ ≤
          ∑ j ∈ Finset.Icc 1 (N/d), ‖wfExp ((j : ℝ)*t)‖ := norm_sum_le _ _
      _ = (N/d : ℕ) := by simp [wfExp_norm, Nat.card_Icc]
  have hAd : A*(d : ℝ) ≤ 2*X :=
    (mul_le_mul_of_nonneg_right htriv hdr.le).trans
      ((by exact_mod_cast Nat.div_mul_le_self N d : (↑(N/d) : ℝ)* ↑d ≤ ↑N).trans hN)
  by_cases hlarge : H ≤ 12*(d : ℝ)
  · nlinarith [mul_le_mul_of_nonneg_left hlarge hA]
  have hds : 4*(d : ℝ) ≤ s := by linarith
  have hsmall : 2*((d : ℝ)*|β|)*(q : ℝ) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hds (mul_nonneg hqr.le (abs_nonneg β))]
  let k := round t
  let w : ℤ := (d : ℤ)*a-k*(q : ℤ)
  have hk : |t-(k : ℝ)| ≤ 1/2 := abs_sub_round t
  have hgeom : A*(4*|t-(k : ℝ)|) ≤ 2 := wfGeom (N/d) t k hk
  have hw : (w : ℝ) = ((d : ℝ)*((a : ℝ)/(q : ℝ))-(k : ℝ))*(q : ℝ) := by
    dsimp only [w]
    push_cast
    field_simp
  by_cases hz : w = 0
  · have hqa : (q : ℤ) ∣ (d : ℤ)*a := by
      refine ⟨k, ?_⟩
      exact (sub_eq_zero.mp hz).trans (mul_comm _ _)
    have hqd : q ∣ d := hcop.symm.dvd_of_dvd_mul_right (by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hqa)
    have hqdR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd hqd
    have ht : t-(k : ℝ) = (d : ℝ)*β := by
      have hw0 : (w : ℝ) = 0 := by exact_mod_cast hz
      have hp := (mul_eq_zero.mp (hw.symm.trans hw0)).resolve_right hqr.ne'
      dsimp [t]
      linarith [show (d : ℝ)*((a : ℝ)/(q : ℝ)+β) =
          (d : ℝ)*((a : ℝ)/(q : ℝ)) + (d : ℝ)*β by ring]
    rw [ht, abs_mul, abs_of_pos hdr] at hgeom
    have hAq : A*(q : ℝ) ≤ 2*X := (mul_le_mul_of_nonneg_left hqdR hA).trans hAd
    have hAβ : A*(q : ℝ)*|β| ≤ 1/2 := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqdR (abs_nonneg β)) hA
      nlinarith
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right hAβ hX0]
  · have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hwabs : |(w : ℝ)| ≤ (|t-(k : ℝ)|+(d : ℝ)*|β|)*(q : ℝ) := by
      rw [hw, abs_mul, abs_of_pos hqr]
      apply mul_le_mul_of_nonneg_right _ hqr.le
      rw [show (d : ℝ)*((a : ℝ)/(q : ℝ))-(k : ℝ) =
        (t-(k : ℝ)) + (-(d : ℝ)*β) by dsimp [t]; ring]
      calc
        _ ≤ |t-(k : ℝ)|+|-(d : ℝ)*β| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_neg, abs_of_pos hdr]
    have hdist : 1 ≤ 2*|t-(k : ℝ)| * (q : ℝ) := by nlinarith [hw1.trans hwabs]
    have hAq : A ≤ (q : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hdist hA, mul_le_mul_of_nonneg_right hgeom hqr.le]
    calc
      A*H ≤ (q : ℝ)*H := mul_le_mul_of_nonneg_right hAq hH.le
      _ ≤ s*(3*s) := mul_le_mul hqs hHs hH.le hs.le
      _ ≤ 24*X := by nlinarith

theorem Conjectures.Goldbach.AlpogeWangRamanujanWideFareyProgressionPrefix : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let height := fun (X : ℝ) (q : ℕ) (β : ℝ) => (q : ℝ)*(1+X*|β|)
    let row := fun (N d : ℕ) (α : ℝ) =>
      ∑ j ∈ Finset.Icc 1 (N/d), e ((d : ℝ)*(j : ℝ)*α)
    ∀ (X : ℝ) (q d N : ℕ) (a : ℤ) (β : ℝ),
      2 ≤ X → 0 < q → 0 < d → (N : ℝ) ≤ 2*X →
      (q : ℝ) ≤ Real.sqrt X → a.natAbs.Coprime q →
      |β| ≤ 2/((q : ℝ)*Real.sqrt X) →
      ‖row N d ((a : ℝ)/(q : ℝ)+β)‖ ≤ 24*X/height X q β) := by
  classical
  dsimp only
  intro X q d N a β hX hq hd hN hqs hcop hβ
  change ‖∑ j ∈ Finset.Icc 1 (N/d), wfExp ((d : ℝ)*(j : ℝ)*((a : ℝ)/(q : ℝ)+β))‖ ≤ _
  have he : (∑ j ∈ Finset.Icc 1 (N/d), wfExp ((d : ℝ)*(j : ℝ)*((a : ℝ)/(q : ℝ)+β))) =
      wfSum (N/d) ((d : ℝ)*((a : ℝ)/(q : ℝ)+β)) := by
    unfold wfSum
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    ring
  rw [he]
  exact wfFarey X q d N a β hX hq hd hN hqs hcop hβ
