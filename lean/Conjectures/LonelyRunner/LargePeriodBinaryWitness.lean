import Mathlib

open scoped Classical

noncomputable section

private def perS (n : ℕ) (m a b : ℤ) : ℤ :=
  ∑ k ∈ Finset.range n, (a * (k : ℤ) + b) / m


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

private theorem localFace : (by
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

private theorem lrFloorCount (n : ℕ) (t : ℤ) (h₀ : 0 ≤ t) (h₁ : t ≤ (n : ℤ)) :
    (∑ j ∈ Finset.range n, if (j : ℤ) < t then (1 : ℤ) else 0) = t := by
  have h : (Finset.range n).filter (fun j : ℕ => (j : ℤ) < t) = Finset.range t.toNat := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Finset.sum_boole, h, Finset.card_range, Int.toNat_of_nonneg h₀]

private theorem lrFloorTri (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  have h : 2 * (∑ k ∈ Finset.range n, (k : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  omega

private theorem lrFloorFlip (m a b k j : ℤ) (hm : 0 < m) (ha : 0 < a) :
    j < (a * k + b) / m ↔ ¬ k < (m * j + (m - b + a - 1)) / a := by
  simp only [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hm, Int.le_ediv_iff_mul_le ha]
  rw [add_mul, add_mul, mul_comm j m, mul_comm k a, one_mul, one_mul]
  omega

private theorem floorRules :
    (∀ (n : ℕ) (m a b : ℤ), 0 < m →
      perS n m a b = perS n m (a % m) (b % m) +
        (a / m) * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (b / m) * (n : ℤ)) ∧
    (∀ (n : ℕ) (m a b : ℤ), 0 < n → 0 < a → a < m → 0 ≤ b → b < m →
      let y := ((a * ((n : ℤ) - 1) + b) / m).toNat
      perS n m a b = (n : ℤ) * (y : ℤ) - perS y a m (m - b + a - 1)) ∧
    (∀ (n : ℕ) (m b : ℤ), 0 < m → 0 ≤ b → b < m → perS n m 0 b = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m a b hm
    have h (k : ℕ) : (a * (k : ℤ) + b) / m =
        ((a % m) * (k : ℤ) + b % m) / m + (a / m) * (k : ℤ) + b / m := by
      have he : a * (k : ℤ) + b =
          (a % m) * (k : ℤ) + b % m + m * ((a / m) * (k : ℤ) + b / m) := by
        linear_combination -(k : ℤ) * Int.emod_add_mul_ediv a m - Int.emod_add_mul_ediv b m
      rw [he, Int.add_mul_ediv_left _ _ hm.ne', add_assoc]
    unfold perS
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, lrFloorTri,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · intro n m a b hn ha ham hb hbm
    let q (k : ℤ) := (a * k + b) / m
    let c (j : ℤ) := (m * j + (m - b + a - 1)) / a
    let y := (q ((n : ℤ) - 1)).toNat
    change (∑ k ∈ Finset.range n, q k) =
      (n : ℤ) * (y : ℤ) - ∑ j ∈ Finset.range y, c j
    have hm := ha.trans ham
    have hq (k : ℤ) (hk : 0 ≤ k) : 0 ≤ q k :=
      Int.ediv_nonneg (add_nonneg (mul_nonneg ha.le hk) hb) hm.le
    have hy : (y : ℤ) = q ((n : ℤ) - 1) :=
      Int.toNat_of_nonneg (hq _ (by omega))
    have hc (j : ℕ) (hj : j ∈ Finset.range y) :
        (∑ k ∈ Finset.range n, if (k : ℤ) < c j then (1 : ℤ) else 0) = c j := by
      apply lrFloorCount
      · exact Int.ediv_nonneg
          (add_nonneg (mul_nonneg hm.le (Int.natCast_nonneg j)) (by omega)) ha.le
      · have hj' : (j : ℤ) < q ((n : ℤ) - 1) := by
          rw [← hy]
          exact_mod_cast Finset.mem_range.mp hj
        have hle : ¬ (n : ℤ) - 1 < c j := (lrFloorFlip m a b _ _ hm ha).mp hj'
        omega
    have hr (k : ℕ) (hk : k ∈ Finset.range n) :
        q k = (y : ℤ) - ∑ j ∈ Finset.range y, if (k : ℤ) < c j then (1 : ℤ) else 0 := by
      have hk' := Finset.mem_range.mp hk
      have hle : q k ≤ (y : ℤ) := by
        rw [hy]
        exact (Int.le_ediv_iff_mul_le hm).mpr ((Int.ediv_mul_le _ hm.ne').trans
          (add_le_add_left (mul_le_mul_of_nonneg_left (by omega : (k : ℤ) ≤ (n : ℤ) - 1)
            ha.le) b))
      apply eq_sub_iff_add_eq.mpr
      rw [← lrFloorCount y (q k) (hq _ (Int.natCast_nonneg k)) hle, ← Finset.sum_add_distrib]
      calc
        _ = ∑ _j ∈ Finset.range y, (1 : ℤ) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          have hf : (j : ℤ) < q k ↔ ¬ (k : ℤ) < c j := lrFloorFlip m a b _ _ hm ha
          by_cases hh : (k : ℤ) < c j <;> simp [hf, hh]
        _ = _ := by simp
    calc
      _ = ∑ k ∈ Finset.range n, ((y : ℤ) -
          ∑ j ∈ Finset.range y, if (k : ℤ) < c j then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl hr
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_comm]
        exact congrArg ((n : ℤ) * (y : ℤ) - ·) (Finset.sum_congr rfl hc)
  · intro n m b _ hb hbm
    simp [perS, Int.ediv_eq_zero_of_lt hb hbm]

private theorem budgetBisect (h : ℕ) (P : ℕ → ℤ) (hh : 0 < h)
    (hP : P h - P 0 < (h : ℤ)) :
    ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
      lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
      (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
        P (hi j) - P (lo j) < (hi j : ℤ) - (lo j : ℤ)) ∧
      (∀ j < depth,
        let mid := (lo j + hi j) / 2
        ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
          (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
      hi depth = lo depth + 1 := by
  let prepend (a : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
    Nat.casesOn (motive := fun _ => ℕ) j a f
  have go : ∀ (n l u : ℕ), u - l = n → l < u → u ≤ h →
      P u - P l < (u : ℤ) - (l : ℤ) →
      ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = l ∧ hi 0 = u ∧ 2 ^ depth < 2 * n ∧
        (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
          P (hi j) - P (lo j) < (hi j : ℤ) - (lo j : ℤ)) ∧
        (∀ j < depth,
          let mid := (lo j + hi j) / 2
          ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
            (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
        hi depth = lo depth + 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l u hlen hlu huh hbudget
      by_cases hone : u = l + 1
      · refine ⟨0, fun _ => l, fun _ => u, rfl, rfl, ?_, ?_, ?_, hone⟩
        · rw [pow_zero]
          omega
        · exact fun _ _ => ⟨hlu, huh, hbudget⟩
        · intro j hj
          omega
      let m := (l + u) / 2
      obtain ⟨a, b, hside, hcost⟩ :
          ∃ a b : ℕ, ((a = l ∧ b = m) ∨ (a = m ∧ b = u)) ∧
            P b - P a < (b : ℤ) - (a : ℤ) := by
        by_cases hleft : P m - P l < (m : ℤ) - (l : ℤ)
        · exact ⟨l, m, Or.inl ⟨rfl, rfl⟩, hleft⟩
        · exact ⟨m, u, Or.inr ⟨rfl, rfl⟩, by omega⟩
      have hs : a < b ∧ b ≤ h ∧ b - a < n ∧ 2 * (b - a) ≤ n + 1 := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp [m] <;> omega
      obtain ⟨d, lo, hi, hlo, hhi, hpow, hvalid, hstep, hend⟩ :=
        ih (b - a) hs.2.2.1 a b rfl hs.1 hs.2.1 hcost
      refine ⟨d + 1, prepend l lo, prepend u hi, rfl, rfl, ?_, ?_, ?_, hend⟩
      · have hlt : 2 ^ d < n := by
          cases d with
          | zero =>
            rw [pow_zero]
            omega
          | succ k =>
            rw [pow_succ] at hpow ⊢
            omega
        rw [pow_succ]
        omega
      · intro j hj
        cases j with
        | zero => exact ⟨hlu, huh, hbudget⟩
        | succ k => exact hvalid k (Nat.le_of_succ_le_succ hj)
      · intro j hj
        cases j with
        | zero =>
          change (lo 0 = l ∧ hi 0 = m) ∨ (lo 0 = m ∧ hi 0 = u)
          rw [hlo, hhi]
          exact hside
        | succ k => exact hstep k (Nat.lt_of_succ_lt_succ hj)
  exact go h 0 h (Nat.sub_zero h) hh le_rfl (by simpa using hP)

private theorem perDivIn (x m q : ℤ) (hm : 0 < m)
    (hl : q * m ≤ x) (hu : x < (q + 1) * m) : x / m = q := by
  have ha := (Int.le_ediv_iff_mul_le hm).mpr hl
  have hb : ¬ q + 1 ≤ x / m := fun he =>
    (not_le_of_gt hu) ((Int.le_ediv_iff_mul_le hm).mp he)
  omega

private theorem perTail (x g : ℤ) (hg : 0 < g) :
    (x + g) / (20 * g) - (x - g - 1) / (20 * g) =
      if x % (20 * g) ≤ g ∨ 19 * g ≤ x % (20 * g) then 1 else 0 := by
  have hm : 0 < 20 * g := by omega
  have hl := Int.emod_nonneg x hm.ne'
  have hu := Int.emod_lt_of_pos x hm
  have he := Int.ediv_mul_add_emod x (20 * g)
  have hp : (x + g) / (20 * g) =
      if 19 * g ≤ x % (20 * g) then x / (20 * g) + 1 else x / (20 * g) := by
    split <;> apply perDivIn _ _ _ hm <;> linarith
  have hn : (x - g - 1) / (20 * g) =
      if x % (20 * g) ≤ g then x / (20 * g) - 1 else x / (20 * g) := by
    split <;> apply perDivIn _ _ _ hm <;> linarith
  rw [hp, hn]
  split_ifs <;> omega

private theorem perCount (n g : ℕ) (s a : ℤ) (hg : 0 < g) :
    perS n (20 * (g : ℤ)) s (a + g) - perS n (20 * (g : ℤ)) s (a - g - 1) =
      (((Finset.range n).filter (fun k : ℕ =>
        (a + s * (k : ℤ)) % (20 * (g : ℤ)) ≤ g ∨
        19 * (g : ℤ) ≤ (a + s * (k : ℤ)) % (20 * (g : ℤ)))).card : ℤ) := by
  unfold perS
  rw [← Finset.sum_sub_distrib, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [show s * (k : ℤ) + (a + g) = a + s * k + g by ring,
      show s * (k : ℤ) + (a - g - 1) = a + s * k - g - 1 by ring]
  exact perTail _ _ (by exact_mod_cast hg)

private theorem perPhase (g L k : ℕ) (v a : ℤ) (hg : 0 < g) :
    let z := a + 20 * (L : ℤ) * v * (k : ℤ)
    let t := Int.fract ((a : ℝ) / (20 * (g : ℝ)) + (L : ℝ) * (v : ℝ) * (k : ℝ) / (g : ℝ))
    (z % (20 * (g : ℤ)) ≤ g ∨ 19 * (g : ℤ) ≤ z % (20 * (g : ℤ))) ↔
      (t ≤ (1 : ℝ) / 20 ∨ (19 : ℝ) / 20 ≤ t) := by
  intro z t
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hm : 0 < 20 * (g : ℝ) := by positivity
  have hf := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := z) (n := 20 * g)
  push_cast at hf
  have ht : t = (↑(z % (20 * (g : ℤ))) : ℝ) / (20 * (g : ℝ)) := by
    rw [← hf]
    unfold t
    congr 1
    unfold z
    push_cast
    field_simp
  rw [ht, div_le_iff₀ hm, le_div_iff₀ hm,
      show (1 : ℝ) / 20 * (20 * (g : ℝ)) = g by ring,
      show (19 : ℝ) / 20 * (20 * (g : ℝ)) = 19 * (g : ℝ) by ring]
  norm_cast

private theorem perCard (n : ℕ) (p : ℕ → Prop) (q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ k : Fin n, p k.val ↔ q k) :
    ((Finset.range n).filter p).card = (Finset.univ.filter q).card := by
  symm
  refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,
      (h k).mpr (Finset.mem_filter.mp hk).2⟩
  · intro i _ j _ he
    exact Fin.ext he
  · intro k hk
    obtain ⟨hk', hpk⟩ := Finset.mem_filter.mp hk
    let j : Fin n := ⟨k, Finset.mem_range.mp hk'⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (h j).mp hpk⟩, rfl⟩

private theorem perSmall (r d h c : ℕ) (hr : r ≤ 9) (hh : 0 < h)
    (hd : 0 < d) (hdh : d ∣ h) (ht : 10 * r / (10 - r) < d)
    (hc : c ≤ h / d * (d / 10 + 1)) : r * c < h := by
  have ht' := (Nat.div_lt_iff_lt_mul (by omega : 0 < 10 - r)).mp ht
  rw [Nat.mul_sub] at ht'
  have hq : r * (d / 10 + 1) < d := by
    have hu := Nat.mul_le_mul_left r (Nat.div_mul_le_self d 10)
    have hv : 10 * r + d * r < d * 10 := by omega
    nlinarith
  have hp := Nat.div_pos (Nat.le_of_dvd hh hdh) hd
  calc
    r * c ≤ r * (h / d * (d / 10 + 1)) := Nat.mul_le_mul_left _ hc
    _ = h / d * (r * (d / 10 + 1)) := by ring
    _ < h / d * d := Nat.mul_lt_mul_of_pos_left hq hp
    _ = h := Nat.div_mul_cancel hdh

theorem Conjectures.LonelyRunner.LargePeriodBinaryWitness : (by
  classical
  exact
    let S : ℕ → ℤ → ℤ → ℤ → ℤ := fun n m a b =>
      ∑ k ∈ Finset.range n, (a * (k : ℤ) + b) / m
    (∀ (n : ℕ) (m a b : ℤ), 0 < m →
      S n m a b = S n m (a % m) (b % m) +
        (a / m) * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (b / m) * (n : ℤ)) ∧
    (∀ (n : ℕ) (m a b : ℤ), 0 < n → 0 < a → a < m → 0 ≤ b → b < m →
      let y := ((a * ((n : ℤ) - 1) + b) / m).toNat
      S n m a b = (n : ℤ) * (y : ℤ) - S y a m (m - b + a - 1)) ∧
    (∀ (n : ℕ) (m b : ℤ), 0 < m → 0 ≤ b → b < m → S n m 0 b = 0) ∧
    (∀ (r g L : ℕ) (v a : Fin r → ℤ), 1 ≤ r → r ≤ 9 →
      0 < g → 0 < L → L ∣ g →
      let h := g / L
      let d : Fin r → ℕ := fun i => g / Nat.gcd g ((L : ℤ) * v i).natAbs
      let m : ℤ := 20 * (g : ℤ)
      let step : Fin r → ℤ := fun i => 20 * (L : ℤ) * v i
      let residue : Fin r → ℕ → ℤ := fun i k => (a i + step i * (k : ℤ)) % m
      let bad : Fin r → ℕ → Prop := fun i k =>
        residue i k ≤ (g : ℤ) ∨ 19 * (g : ℤ) ≤ residue i k
      let B : Fin r → ℕ → ℤ := fun i n =>
        S n m (step i) (a i + (g : ℤ)) - S n m (step i) (a i - (g : ℤ) - 1)
      let budget : ℕ → ℕ → ℤ := fun l u => ∑ i, (B i u - B i l)
      (∀ i, 10 * r / (10 - r) < d i) →
      (∀ (i : Fin r) (n : ℕ), n ≤ h →
        B i n = ((Finset.range n).filter (bad i)).card) ∧
      ∃ (depth : ℕ) (lo hi : ℕ → ℕ),
        lo 0 = 0 ∧ hi 0 = h ∧ 2 ^ depth < 2 * h ∧
        (∀ j ≤ depth, lo j < hi j ∧ hi j ≤ h ∧
          budget (lo j) (hi j) < (hi j : ℤ) - (lo j : ℤ)) ∧
        (∀ j < depth,
          let mid := (lo j + hi j) / 2
          ((lo (j+1) = lo j ∧ hi (j+1) = mid) ∨
            (lo (j+1) = mid ∧ hi (j+1) = hi j))) ∧
        hi depth = lo depth + 1 ∧ (∀ i, ¬ bad i (lo depth)))) := by
  classical
  refine ⟨floorRules.1, floorRules.2.1, floorRules.2.2, ?_⟩
  intro r g L v a hr hr9 hg hL hLg h d m step residue bad B budget hd
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hg hLg) hL
  have hcount : ∀ (i : Fin r) (n : ℕ),
      B i n = ((Finset.range n).filter (bad i)).card := by
    intro i n
    exact perCount n g (step i) (a i) hg
  refine ⟨fun i n _ => hcount i n, ?_⟩
  have hsingle : ∀ i, r * ((Finset.range h).filter (bad i)).card < h := by
    intro i
    have hf := localFace g L (v i) ((a i : ℝ) / (20 * (g : ℝ))) hg hL hLg
    refine perSmall r (d i) h _ hr9 hh hf.1 hf.2.1 (hd i) ?_
    refine le_trans (le_of_eq ?_) hf.2.2.2.1
    apply perCard
    intro k
    exact perPhase g L k.val (v i) (a i) hg
  let P : ℕ → ℤ := fun n => ∑ i, B i n
  have hP0 : P 0 = 0 := by
    unfold P
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [hcount]
    simp
  have hP : P h - P 0 < (h : ℤ) := by
    rw [hP0, sub_zero]
    have hsum : (∑ i, (r : ℤ) * B i h) < ∑ _i : Fin r, (h : ℤ) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ?_
      intro i _
      rw [hcount]
      exact_mod_cast hsingle i
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact lt_of_mul_lt_mul_left hsum (by positivity)
  obtain ⟨depth, lo, hi, hlo, hhi, hpow, htrace, hcut, hlast⟩ := budgetBisect h P hh hP
  refine ⟨depth, lo, hi, hlo, hhi, hpow, ?_, hcut, hlast, ?_⟩
  · intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := htrace j hj
    refine ⟨h₁, h₂, ?_⟩
    unfold budget
    rw [Finset.sum_sub_distrib]
    exact h₃
  · intro i hbad
    have hk := (htrace depth le_rfl).2.2
    rw [hlast] at hk
    unfold P at hk
    rw [← Finset.sum_sub_distrib] at hk
    have hs : ∀ j n, B j (n + 1) - B j n = if bad j n then (1 : ℤ) else 0 := by
      intro j n
      rw [hcount, hcount, Finset.natCast_card_filter, Finset.natCast_card_filter,
        Finset.sum_range_succ, add_sub_cancel_left]
    have hb : B i (lo depth + 1) - B i (lo depth) ≤
        ∑ j, (B j (lo depth + 1) - B j (lo depth)) := by
      refine Finset.single_le_sum (f := fun j => B j (lo depth + 1) - B j (lo depth))
        ?_ (Finset.mem_univ i)
      intro j _
      rw [hs]
      split <;> omega
    have hc := lt_of_le_of_lt hb hk
    rw [hs] at hc
    split at hc <;> omega

end
