import Mathlib

open scoped Classical

noncomputable section

private theorem gridBound (a : ℝ) (d : ℕ) (hd : 0 < d) :
    (Finset.univ.filter (fun j : Fin d =>
      Int.fract (a + (j.val : ℝ) / (d : ℝ)) ≤ (1 : ℝ) / 20 ∨
      (19 : ℝ) / 20 ≤ Int.fract (a + (j.val : ℝ) / (d : ℝ)))).card ≤ d / 10 + 1 := by
  let lo : ℝ := (d : ℝ) * (-1 / 20) - (d : ℝ) * a
  let hi : ℝ := (d : ℝ) * (1 / 20) - (d : ℝ) * a
  let f : ℤ → Fin d := fun z => ⟨z.natMod d, Int.natMod_lt hd.ne'⟩
  refine le_trans (Finset.card_le_card_of_surjOn (s := Finset.Icc ⌈lo⌉ ⌊hi⌋) f ?_) ?_
  · intro j hj
    let x := a + (j.val : ℝ) / (d : ℝ)
    have hx : Int.fract x ≤ 1 / 20 ∨ 19 / 20 ≤ Int.fract x :=
      (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t : ℤ, -1 / 20 ≤ x - (t : ℝ) ∧ x - (t : ℝ) ≤ 1 / 20 := by
      rcases hx with h | h
      · refine ⟨⌊x⌋, ?_, h⟩
        exact le_trans (by norm_num : (-1 : ℝ) / 20 ≤ 0) (Int.fract_nonneg x)
      · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
        · push_cast
          linarith only [h, Int.fract_add_floor x]
        · push_cast
          linarith only [Int.fract_lt_one x, Int.fract_add_floor x]
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    let z : ℤ := (j.val : ℤ) - (d : ℤ) * t
    have hz : (z : ℝ) = (d : ℝ) * (x - (t : ℝ)) - (d : ℝ) * a := by
      dsimp only [z, x]
      push_cast
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hdR.ne']
      ring
    refine ⟨z, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁ hdR.le) _
      · rw [hz]
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₂ hdR.le) _
    · apply Fin.ext
      change z.natMod d = j.val
      have hjd : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      dsimp only [z, Int.natMod]
      rw [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) hjd,
        Int.toNat_natCast]
  · rw [Int.card_Icc]
    have hgap : 10 * (⌊hi⌋ - ⌈lo⌉) ≤ (d : ℤ) := by
      have hreal : (10 : ℝ) * ((⌊hi⌋ : ℝ) - (⌈lo⌉ : ℝ)) ≤ (d : ℝ) := by
        have hlen : 10 * (hi - lo) = (d : ℝ) := by
          dsimp only [hi, lo]
          ring
        linarith only [Int.floor_le hi, Int.le_ceil lo, hlen]
      exact_mod_cast hreal
    omega

private theorem faceReduce (g L : ℕ) (v : ℤ) (hg : 0 < g) (hL : 0 < L) (hLg : L ∣ g) :
    let d := g / Nat.gcd g ((L : ℤ) * v).natAbs
    0 < d ∧ d ∣ g / L ∧ ∃ z : ℤ, IsCoprime z (d : ℤ) ∧
      (L : ℝ) * (v : ℝ) / (g : ℝ) = (z : ℝ) / (d : ℝ)
    := by
  intro d
  let c := Nat.gcd g ((L : ℤ) * v).natAbs
  have hcg : c ∣ g := Nat.gcd_dvd_left _ _
  have hcv : c ∣ ((L : ℤ) * v).natAbs := Nat.gcd_dvd_right _ _
  have hLc : L ∣ c := by
    apply Nat.dvd_gcd hLg
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_right _ _
  have hc : 0 < c :=
    lt_of_lt_of_le hL (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hg) hLc)
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hg hcg) hc
  have hzv : (c : ℤ) ∣ (L : ℤ) * v :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hcv)
  obtain ⟨z, hz⟩ := hzv
  refine ⟨hd, Nat.div_dvd_div_left hcg hLc, z, ?_, ?_⟩
  · have hcop : Nat.Coprime d (((L : ℤ) * v).natAbs / c) :=
      Nat.coprime_div_gcd_div_gcd (m := g) (n := ((L : ℤ) * v).natAbs) hc
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hc] at hcop
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop.symm
  · have hgcd : c * d = g := Nat.mul_div_cancel' hcg
    have hreal : (c : ℝ) * (d : ℝ) = (g : ℝ) := by exact_mod_cast hgcd
    have hzreal : (L : ℝ) * (v : ℝ) = (c : ℝ) * (z : ℝ) := by exact_mod_cast hz
    rw [hzreal, ← hreal, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc.ne')]

private theorem faceCover (h d : ℕ) (hd : 0 < d) (hdh : d ∣ h)
    (z : ℤ) (hz : IsCoprime z (d : ℤ)) :
    ∃ e : Fin h ≃ Fin (h / d) × Fin d,
      ∀ k : Fin h, (e k).2.val = ((↑(z * (k.val : ℤ)) : ZMod d)).val := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let r : Fin d ≃ ZMod d :=
    { toFun := fun i => (i.val : ZMod d)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  let p : Fin d ≃ Fin d :=
    r.trans ((ZMod.unitOfIsCoprime z hz).mulLeft.trans r.symm)
  let b : Fin h ≃ Fin (h / d) × Fin d :=
    (finCongr (Nat.div_mul_cancel hdh).symm).trans finProdFinEquiv.symm
  refine ⟨b.trans (Equiv.prodCongr (Equiv.refl _) p), ?_⟩
  intro k
  have hv : (b k).2.val = (k.val : ZMod d).val :=
    (ZMod.val_natCast d k.val).symm
  change ((z : ZMod d) * ((b k).2.val : ZMod d)).val = _
  rw [hv, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast]

private theorem faceGridInj (a : ℝ) (d : ℕ) (hd : 0 < d) :
    Function.Injective (fun i : Fin d => Int.fract (a + (i.val : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hf (i : Fin d) : Int.fract ((i.val : ℝ) / d) = (i.val : ℝ) / d := by
    apply Int.fract_eq_self.mpr
    refine ⟨div_nonneg (Nat.cast_nonneg _) hd'.le, (div_lt_one hd').mpr ?_⟩
    exact Nat.cast_lt.mpr i.isLt
  intro i j hij
  have he := congrArg (fun t : ℝ => Int.fract (-a + t)) hij
  simp only [Int.fract_add_fract, neg_add_cancel_left, hf, div_left_inj₀ hd'.ne'] at he
  exact Fin.ext (Nat.cast_injective (R := ℝ) he)

private theorem faceCount (h d : ℕ) (phase : Fin h → ℝ) (grid : Fin d → ℝ)
    (e : Fin h ≃ Fin (h / d) × Fin d) (he : ∀ k, phase k = grid (e k).2)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun k => P (phase k))).card =
      (h / d) * (Finset.univ.filter (fun j => P (grid j))).card := by
  calc
    _ = ((Finset.univ : Finset (Fin (h / d))) ×ˢ
        (Finset.univ.filter (fun j => P (grid j)))).card := by
      apply Finset.card_equiv e
      intro k
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, he]
    _ = _ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

private theorem faceRate (h d n : ℕ) (hh : 0 < h) (hd : 0 < d) (hdh : d ∣ h)
    (hb : n ≤ (h / d) * (d / 10 + 1)) :
    (n : ℝ) / (h : ℝ) ≤ (1 : ℝ) / 10 + 1 / (d : ℝ) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm : ((h / d : ℕ) : ℝ) * (d : ℝ) = (h : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdh
  have hq : ((d / 10 : ℕ) : ℝ) ≤ (d : ℝ) / 10 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := d) (n := 10))
  apply (div_le_iff₀ (Nat.cast_pos.mpr hh : (0 : ℝ) < h)).mpr
  calc
    _ ≤ ((h / d : ℕ) : ℝ) * (((d / 10 : ℕ) : ℝ) + 1) := by exact_mod_cast hb
    _ ≤ ((h / d : ℕ) : ℝ) * ((d : ℝ) / 10 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add hq le_rfl) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← hm]
      field_simp

theorem Conjectures.LonelyRunner.FaceSubgridClosedBadCount : (by
  classical
  exact ∀ (g L : ℕ) (v : ℤ) (a : ℝ), 0 < g → 0 < L → L ∣ g →
    let h := g / L
    let d := g / Nat.gcd g ((L : ℤ) * v).natAbs
    let phase : Fin h → ℝ := fun k =>
      Int.fract (a + (L : ℝ) * (v : ℝ) * (k.val : ℝ) / (g : ℝ))
    let bad := Finset.univ.filter (fun k : Fin h =>
      phase k ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ phase k)
    0 < d ∧ d ∣ h ∧
    (∀ y : ℝ, (Finset.univ.filter (fun k : Fin h => phase k = y)).card =
      if ∃ j : Fin d, Int.fract (a + (j.val : ℝ) / (d : ℝ)) = y
      then h / d else 0) ∧
    bad.card ≤ (h / d) * (d / 10 + 1) ∧
    (bad.card : ℝ) / (h : ℝ) ≤ (1 : ℝ) / 10 + 1 / (d : ℝ)) := by
  classical
  intro g L v a hg hL hLg h d phase bad
  obtain ⟨hd, hdh, z, hz, hstep⟩ := faceReduce g L v hg hL hLg
  change 0 < d at hd
  change d ∣ h at hdh
  change IsCoprime z (d : ℤ) at hz
  change (L : ℝ) * (v : ℝ) / g = (z : ℝ) / d at hstep
  let _ : NeZero d := ⟨hd.ne'⟩
  let grid : Fin d → ℝ := fun j => Int.fract (a + (j.val : ℝ) / d)
  obtain ⟨e, he⟩ := faceCover h d hd hdh z hz
  have hphase (k : Fin h) : phase k = grid (e k).2 := by
    have hcast : ((z * (k.val : ℤ) : ℤ) : ℝ) = (z : ℝ) * (k.val : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast]
    dsimp only [phase, grid]
    rw [← div_mul_eq_mul_div, hstep, div_mul_eq_mul_div, he, ← hcast,
      ← Int.fract_add_fract a, Int.fract_div_intCast_eq_div_intCast_mod,
      ← ZMod.val_intCast (n := d), Int.cast_natCast]
  have hinj : Function.Injective grid := faceGridInj a d hd
  have hbad : bad.card ≤ (h / d) * (d / 10 + 1) := by
    have hc := faceCount h d phase grid e hphase
      (fun t => t ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ t)
    exact hc.trans_le (Nat.mul_le_mul_left _ (gridBound a d hd))
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hg hLg) hL
  refine ⟨hd, hdh, ?_, hbad, faceRate h d bad.card hh hd hdh hbad⟩
  intro y
  refine (faceCount h d phase grid e hphase (fun t => t = y)).trans ?_
  split
  · rename_i hy
    obtain ⟨i, hi⟩ := hy
    change grid i = y at hi
    have hf : (Finset.univ.filter (fun j => grid j = y)) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ← hi, hinj.eq_iff]
    rw [hf, Finset.card_singleton, Nat.mul_one]
  · rename_i hy
    have hf : (Finset.univ.filter (fun j => grid j = y)).card = 0 :=
      Finset.card_filter_eq_zero_iff.mpr (fun j _ hj => hy ⟨j, hj⟩)
    rw [hf, Nat.mul_zero]

end
