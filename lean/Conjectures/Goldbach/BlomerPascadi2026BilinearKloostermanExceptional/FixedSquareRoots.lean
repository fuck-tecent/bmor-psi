import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimeMomentExponent

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

private theorem product_pair_count (d H D : ℕ) (hd : H < d) (r : ZMod d) (s : Finset (ℤ × ℤ))
    (hD : ∀ n : ℕ, 0 < n → n ≤ H ^ 2 → n.divisors.card ≤ D)
    (hs : ∀ t ∈ s, t.1 ∈ symmetricInterval H ∧ t.2 ∈ symmetricInterval H ∧
      (t.1 : ZMod d) * (t.2 : ZMod d) = r) :
    s.card ≤ (2 * D + 2) * (symmetricInterval H).card := by
  let I := symmetricInterval H
  let P (t : ℤ × ℤ) := t.1 * t.2
  let S := s.filter (fun t => P t ≠ 0)
  let Z := s.filter (fun t => ¬ P t ≠ 0)
  let W := S.image P
  have hwp (w : ℤ) (hw : w ∈ W) : w ≠ 0 ∧ w.natAbs ≤ H ^ 2 ∧ (w : ZMod d) = r := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hmem, hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx, hy, hprod⟩ := hs t hmem
    refine ⟨hn, ?_, ?_⟩
    · simpa only [P, Int.natAbs_mul, sq] using
        Nat.mul_le_mul (symmetricInterval_iff.mp hx) (symmetricInterval_iff.mp hy)
    · simpa only [P, Int.cast_mul] using hprod
  have hwcard : W.card ≤ I.card := by
    have h := same_class_card d (H ^ 2) W (fun w hw => symmetricInterval_iff.mpr (hwp w hw).2.1)
      (fun w hw w' hw' => (ZMod.intCast_eq_intCast_iff ..).mp ((hwp w hw).2.2.trans (hwp w' hw').2.2.symm))
    have hdiv : 2 * H ^ 2 / d ≤ 2 * H := by
      calc
        _ ≤ ((2 * H) * d) / d := Nat.div_le_div_right (by
          nlinarith [Nat.mul_le_mul_left H hd.le])
        _ = _ := Nat.mul_div_cancel _ (by omega)
    rw [show I.card = 2 * H + 1 from centered_interval_card H]
    omega
  let encode (t : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨P t, t.1⟩
  have hcS : S.card ≤ W.card * (2 * D) := by
    calc
      _ ≤ (W.sigma signedDivisors).card := by
        apply Finset.card_le_card_of_injOn encode
        · intro t ht
          have hp := (Finset.mem_filter.mp ht).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem P ht, mem_signedDivisors hp (dvd_mul_right ..)⟩
        · intro t ht u _ he
          have hpr : P t = P u := congrArg Sigma.fst he
          have hx : t.1 = u.1 := congrArg (fun z : Σ _ : ℤ, ℤ => z.2) he
          have hn : t.1 ≠ 0 := (mul_ne_zero_iff.mp (Finset.mem_filter.mp ht).2).1
          change t.1 * t.2 = u.1 * u.2 at hpr
          rw [← hx] at hpr
          exact Prod.ext hx (mul_left_cancel₀ hn hpr)
      _ = ∑ w ∈ W, (signedDivisors w).card := Finset.card_sigma _ _
      _ ≤ ∑ _w ∈ W, 2 * D := Finset.sum_le_sum (fun w hw => (card_signedDivisors w).trans
        (Nat.mul_le_mul_left 2 (hD _ (Int.natAbs_pos.mpr (hwp w hw).1) (hwp w hw).2.1)))
      _ = _ := by simp
  have hcZ : Z.card ≤ 2 * I.card := by
    let e (t : ℤ × ℤ) : Bool × ℤ := if t.1 = 0 then (true, t.2) else (false, t.1)
    calc
      _ ≤ ((Finset.univ : Finset Bool) ×ˢ I).card := by
        apply Finset.card_le_card_of_injOn e
        · intro t ht
          obtain ⟨hx, hy, _⟩ := hs t (Finset.mem_filter.mp ht).1
          by_cases h : t.1 = 0 <;> simp [e, h, I, hx, hy]
        · intro t ht u hu he
          have htu : t.1 = 0 ∨ t.2 = 0 := mul_eq_zero.mp (not_ne_iff.mp (Finset.mem_filter.mp ht).2)
          have huu : u.1 = 0 ∨ u.2 = 0 := mul_eq_zero.mp (not_ne_iff.mp (Finset.mem_filter.mp hu).2)
          by_cases h : t.1 = 0 <;> by_cases h' : u.1 = 0 <;> simp [e, h, h'] at he
          · exact Prod.ext (h.trans h'.symm) he
          · exact Prod.ext he ((htu.resolve_left h).trans (huu.resolve_left h').symm)
      _ = _ := by simp
  have hsz : S.card + Z.card = s.card := Finset.card_filter_add_card_filter_not ..
  rw [← hsz]
  calc
    _ ≤ (I.card * (2 * D)) + (2 * I.card) :=
      Nat.add_le_add (hcS.trans (Nat.mul_le_mul_right _ hwcard)) hcZ
    _ = _ := by ring

/-- All scalar four-step words at a level exceeding the shift radius. The bound
costs only the divisor function at sizes at most H². -/
theorem large_scalar_level_count (d H D : ℕ) (hd : H < d) (γ : ZMod d) (hγ : γ ^ 2 = 1)
    (s : Finset Quadruple) (hD : ∀ n : ℕ, 0 < n → n ≤ H ^ 2 → n.divisors.card ≤ D)
    (hs : ∀ v ∈ s, v ∈ shiftBox H ∧ scalarAt d γ v) :
    s.card ≤ 18 * (D + 1) * (symmetricInterval H).card := by
  let I := symmetricInterval H
  let xy (v : Quadruple) : ℤ × ℤ := (v.1, v.2.1)
  let J := s.image xy
  let fiber (x : ℤ) := I.filter (fun z : ℤ => (z : ZMod d) = -γ * (x : ZMod d))
  have hf (x : ℤ) : (fiber x).card ≤ 3 := by
    have h := fixed_class_size d H (-γ * (x : ZMod d))
    have hquot : 2 * H / d ≤ 2 := by
      calc
        _ ≤ (2 * d) / d := Nat.div_le_div_right (Nat.mul_le_mul_left 2 hd.le)
        _ = _ := Nat.mul_div_cancel _ (by omega)
    exact h.trans (by omega)
  have hJ : J.card ≤ (2 * D + 2) * I.card := by
    apply product_pair_count d H D hd (1 - γ) J hD
    intro u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hx, hy, _, _⟩ := by simpa only [shiftBox, Finset.mem_product] using (hs v hv).1
    exact ⟨hx, hy, (scalar_coordinates_necessary hγ (hs v hv).2).1⟩
  let K (u : ℤ × ℤ) := fiber u.1 ×ˢ fiber u.2
  let e (v : Quadruple) : Σ _ : ℤ × ℤ, ℤ × ℤ := ⟨xy v, v.2.2⟩
  calc
    _ ≤ (J.sigma K).card := by
      apply Finset.card_le_card_of_injOn e
      · intro v hv
        obtain ⟨_, _, hz, hr⟩ := by simpa only [shiftBox, Finset.mem_product] using (hs v hv).1
        obtain ⟨_, hz', hr'⟩ := scalar_coordinates_necessary hγ (hs v hv).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem xy hv,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hz, hz'⟩, Finset.mem_filter.mpr ⟨hr, hr'⟩⟩⟩
      · intro u _ v _ he
        have hxy : xy u = xy v := congrArg Sigma.fst he
        have hzr : u.2.2 = v.2.2 := congrArg (fun z : Σ _ : ℤ × ℤ, ℤ × ℤ => z.2) he
        exact Prod.ext (congrArg (fun t : ℤ × ℤ => t.1) hxy)
          (Prod.ext (congrArg (fun t : ℤ × ℤ => t.2) hxy) hzr)
    _ = ∑ u ∈ J, (K u).card := Finset.card_sigma _ _
    _ ≤ ∑ _u ∈ J, 3 * 3 := Finset.sum_le_sum (fun u _ => (Finset.card_product ..).trans_le
      (Nat.mul_le_mul (hf u.1) (hf u.2)))
    _ = J.card * 9 := by simp
    _ ≤ ((2 * D + 2) * I.card) * 9 := Nat.mul_le_mul_right _ hJ
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

def wordTriple (v : Quadruple) : ShiftTriple := (v.1, v.2.1, v.2.2.1)

def scalarRow {d : ℕ} (γ : ZMod d) (t : ShiftTriple) : Triple d :=
  (![t.1, t.2.1, t.2.2], -γ * (t.2.1 : ZMod d))

def nondegenerateRow (t : ShiftTriple) : Prop := t.2.1 ≠ 0 ∧ t.1 + t.2.2 ≠ 0

noncomputable def scalarGoodRows (d H : ℕ) (γ : ZMod d) : Finset ShiftTriple :=
  (tripleBox H).filter fun t => nondegenerateRow t ∧ scalarTriple d γ (scalarRow γ t)

theorem scalar_row_injective {d : ℕ} (γ : ZMod d) : Function.Injective (scalarRow γ) := by
  intro u v h
  exact Prod.ext (congrArg (fun t : Triple d => t.1 0) h)
    (Prod.ext (congrArg (fun t : Triple d => t.1 1) h) (congrArg (fun t : Triple d => t.1 2) h))

theorem scalar_word_row_iff {d : ℕ} {γ : ZMod d} (hγ : γ ^ 2 = 1) (v : Quadruple) :
    scalarAt d γ v ↔ scalarTriple d γ (scalarRow γ (wordTriple v)) ∧
      (v.2.2.2 : ZMod d) = (scalarRow γ (wordTriple v)).2 := by
  have hsame (hr : (v.2.2.2 : ZMod d) = (scalarRow γ (wordTriple v)).2) :
      scalarAt d γ v ↔ scalarTriple d γ (scalarRow γ (wordTriple v)) := by
    change scalarTriple d γ (firstShifts v, (v.2.2.2 : ZMod d)) ↔
      scalarTriple d γ (firstShifts v, (scalarRow γ (wordTriple v)).2)
    rw [hr]
  constructor
  · intro h
    have hr := (scalar_coordinates_necessary hγ h).2.2
    exact ⟨(hsame hr).mp h, hr⟩
  · rintro ⟨h, hr⟩
    exact (hsame hr).mpr h

noncomputable def mixedWordTerm (q : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ)
    (v : Quadruple) : ℂ := a (wordTriple v) * (w v.2.2.2 *
    (residueJacobi q ((traceArgument (wordTriple v) v.2.2.2 : ZMod q) ^ 2 - 4) : ℂ))

noncomputable def scalarLevelSum (q d H : ℕ) (γ : ZMod d) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ v ∈ (shiftBox H).filter (scalarAt d γ), mixedWordTerm q a w v

noncomputable def scalarGoodSum (q d H : ℕ) (γ : ZMod d) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ v ∈ (shiftBox H).filter (fun v => nondegenerateRow (wordTriple v) ∧ scalarAt d γ v),
    mixedWordTerm q a w v

noncomputable def scalarBadSet (d H : ℕ) (γ : ZMod d) : Finset Quadruple :=
  (shiftBox H).filter (fun v => ¬nondegenerateRow (wordTriple v) ∧ scalarAt d γ v)

private theorem scalar_good_sum_rows (q d H : ℕ) (γ : ZMod d) (hγ : γ ^ 2 = 1)
    (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    scalarGoodSum q d H γ a w = traceClassSum q d H ((scalarGoodRows d H γ).image (scalarRow γ))
      (fun t => a (t.1 0, t.1 1, t.1 2)) w := by
  classical
  rw [traceClassSum, Finset.sum_image (scalar_row_injective γ).injOn]
  simp only [scalarGoodSum, scalarGoodRows, Finset.sum_filter, shiftBox, tripleBox, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  let t : ShiftTriple := (x,y,z)
  by_cases hg : nondegenerateRow t ∧ scalarTriple d γ (scalarRow γ t)
  · rw [ite_eq_left hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [scalar_word_row_iff hγ]
    by_cases hr : (r : ZMod d) = (scalarRow γ t).2
    · rw [ite_eq_left (show nondegenerateRow (wordTriple (x,y,z,r)) ∧ scalarTriple d γ (scalarRow γ (wordTriple (x,y,z,r))) ∧ (((x,y,z,r) : Quadruple).2.2.2 : ZMod d) = (scalarRow γ (wordTriple (x,y,z,r))).2 from ⟨hg.1,hg.2,hr⟩), ite_eq_left hr]
      rfl
    · rw [ite_eq_right (fun h => hr h.2.2), ite_eq_right hr, mul_zero]
  · rw [ite_eq_right hg]
    apply Finset.sum_eq_zero
    intro r _
    rw [scalar_word_row_iff hγ]
    exact ite_eq_right (fun h => hg ⟨h.1, h.2.1⟩)

theorem scalar_good_sum_fourth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d], Squarefree q →
      (¬ 2 ∣ q) → d.Coprime q → d ≤ H → H ^ 2 ≤ d * q →
      ∀ (γ : ZMod d), γ ^ 2 = 1 → ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ),
      (∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) → (∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1) →
        (d : ℝ) ^ 9 * ‖scalarGoodSum q d H γ a w‖ ^ 4 ≤
          C * ((d : ℝ) * q) ^ ε * (H : ℝ) ^ 11 * ((d : ℝ) * q) ^ 2 := by
  obtain ⟨C, hC, hest⟩ := balanced_scalar_trace_fourth hε
  refine ⟨C, hC, ?_⟩
  intro q d H _ _ hq ho hcop hdH hHq γ hγ a w ha hw
  let S := (scalarGoodRows d H γ).image (scalarRow γ)
  have hs (t : Triple d) (ht : t ∈ S) : admissibleTriple d H H γ t := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hbox, ⟨hy, hsum⟩, hscalar⟩ := Finset.mem_filter.mp hv
    obtain ⟨hx, hy', hz⟩ := by simpa only [tripleBox, Finset.mem_product] using hbox
    exact ⟨hx, Finset.mem_erase.mpr ⟨hy, hy'⟩, hz, hscalar, hsum⟩
  have ha' (t : Triple d) (ht : t ∈ S) : ‖a (t.1 0,t.1 1,t.1 2)‖ ≤ 1 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    exact ha v (Finset.mem_filter.mp hv).1
  rw [scalar_good_sum_rows q d H γ hγ a w]
  exact hest q d H hq ho hcop hdH hHq γ hγ S hs _ w ha' hw

theorem scalar_level_split (q d H : ℕ) (γ : ZMod d) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    scalarLevelSum q d H γ a w = scalarGoodSum q d H γ a w +
      ∑ v ∈ scalarBadSet d H γ, mixedWordTerm q a w v := by
  classical
  simp only [scalarLevelSum, scalarGoodSum, scalarBadSet, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hg : nondegenerateRow (wordTriple v) <;> simp [hg]

theorem mixed_word_norm_le {q H : ℕ} {a : ShiftTriple → ℂ} {w : ℤ → ℂ}
    (ha : ∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) (hw : ∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1)
    {v : Quadruple} (hv : v ∈ shiftBox H) : ‖mixedWordTerm q a w v‖ ≤ 1 := by
  obtain ⟨hx, hy, hz, hr⟩ := by simpa only [shiftBox, Finset.mem_product] using hv
  have ht : wordTriple v ∈ tripleBox H := Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy,hz⟩⟩
  simp only [mixedWordTerm, norm_mul]
  exact (mul_le_mul (ha _ ht) (mul_le_mul (hw _ hr) (jacobi_norm_le q _) (norm_nonneg _) zero_le_one)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans (by norm_num)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- The estimate is uniform over all moduli, including large prime powers. -/
theorem fixed_square_roots_count (n : ℕ) [NeZero n] (D : ℤ) (hD : D ≠ 0) :
    (Finset.univ.filter (fun y : ZMod n => y ^ 2 = (D : ZMod n))).card ≤
      n.divisors.card * (4 * D.natAbs) := by
  classical
  let S := Finset.univ.filter (fun y : ZMod n => y ^ 2 = (D : ZMod n))
  change S.card ≤ _
  obtain hempty | hne := S.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨a,ha⟩ := hne
  let x : ℤ := a.val
  let z (y : ZMod n) : ℤ := y.val
  let g (y : ZMod n) := n.gcd (x - z y).natAbs
  let e (y : ZMod n) := n / g y
  let L (y : ZMod n) := (g y).lcm (e y)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hxn : (x : ZMod n) ^ 2 = (D : ZMod n) := by
    simpa [x] using (Finset.mem_filter.mp ha).2
  have hzn (y : ZMod n) (hy : y ∈ S) : (z y : ZMod n) ^ 2 = (D : ZMod n) := by
    simpa [z] using (Finset.mem_filter.mp hy).2
  have hgd (y : ZMod n) : g y ∣ n := Nat.gcd_dvd_left ..
  have hge (y : ZMod n) : g y * e y = n := Nat.mul_div_cancel' (hgd _)
  have hgp (y : ZMod n) : 0 < g y := Nat.gcd_pos_of_pos_left _ hn
  have hep (y : ZMod n) : 0 < e y := Nat.div_pos (Nat.le_of_dvd hn (hgd y)) (hgp y)
  have hlp (y : ZMod n) : 0 < L y := Nat.lcm_pos (hgp _) (hep _)
  have hfirst (y : ZMod n) : (g y : ℤ) ∣ x - z y :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have hsecond (y : ZMod n) (hy : y ∈ S) : (e y : ℤ) ∣ x + z y := by
    have h : (x + z y) * (x - z y) ≡ 0 * (x - z y) [ZMOD (n : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      push_cast
      linear_combination hxn - hzn y hy
    have he := h.cancel_right_div_gcd (by exact_mod_cast hn)
    have he' : x + z y ≡ 0 [ZMOD (e y : ℤ)] := by
      simpa only [e, g, Int.natCast_ediv, Int.gcd, Int.natAbs_natCast] using he
    simpa only [sub_zero] using he'.symm.dvd
  have hsmall (y : ZMod n) (hy : y ∈ S) : (g y).gcd (e y) ≤ 4 * D.natAbs := by
    let t := (g y).gcd (e y)
    have ht1 : (t : ℤ) ∣ (g y : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (g y) (e y)
    have ht2 : (t : ℤ) ∣ (e y : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (g y) (e y)
    have htx : (t : ℤ) ∣ 2 * x := by
      convert dvd_add (ht1.trans (hfirst y)) (ht2.trans (hsecond y hy)) using 1 <;> ring
    have htn : (t : ℤ) ∣ (n : ℤ) := ht1.trans (by exact_mod_cast hgd y)
    have hdvd : (n : ℤ) ∣ x ^ 2 - D := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using hxn
    have htD : (t : ℤ) ∣ 4 * D := by
      convert dvd_sub (dvd_mul_of_dvd_left htx (2*x)) (dvd_mul_of_dvd_right (htn.trans hdvd) 4) using 1 <;> ring
    have hnat := Int.natCast_dvd.mp htD
    simp only [Int.natAbs_mul] at hnat
    have hDpos := Int.natAbs_pos.mpr hD
    exact Nat.le_of_dvd (by positivity) hnat
  let code (y : ZMod n) := (g y, y.val / L y)
  calc
    S.card ≤ (n.divisors ×ˢ Finset.range (4 * D.natAbs)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro y hy
        refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hgd y,hn.ne'⟩, Finset.mem_range.mpr ?_⟩
        apply Nat.lt_of_lt_of_le _ (hsmall y hy)
        apply (Nat.div_lt_iff_lt_mul (hlp y)).mpr
        rw [show (g y).gcd (e y) * L y = n from (Nat.gcd_mul_lcm ..).trans (hge y)]
        exact ZMod.val_lt y
      · intro u hu v hv heq
        have hgu : g u = g v := congrArg Prod.fst heq
        have heu : e u = e v := by simp only [e, hgu]
        have hlu : L u = L v := by simp only [L, hgu, heu]
        have hmod₁ : (u.val : ℤ) ≡ (v.val : ℤ) [ZMOD (g v : ℤ)] := by
          apply Int.modEq_of_dvd
          have h1 := hfirst u
          rw [hgu] at h1
          convert dvd_sub h1 (hfirst v) using 1 <;> dsimp [z] <;> ring
        have hmod₂ : (u.val : ℤ) ≡ (v.val : ℤ) [ZMOD (e v : ℤ)] := by
          apply Int.modEq_of_dvd
          have h2 := hsecond u hu
          rw [heu] at h2
          convert dvd_sub (hsecond v hv) h2 using 1 <;> dsimp [z] <;> ring
        have hm : u.val ≡ v.val [MOD L v] :=
          Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨Int.natCast_modEq_iff.mp hmod₁, Int.natCast_modEq_iff.mp hmod₂⟩
        have hdiv : u.val / L u = v.val / L v := congrArg Prod.snd heq
        rw [hlu] at hdiv
        apply ZMod.val_injective n
        calc
          u.val = u.val % L v + L v * (u.val / L v) := (Nat.mod_add_div ..).symm
          _ = v.val % L v + L v * (v.val / L v) := by rw [show u.val % L v = v.val % L v from hm, hdiv]
          _ = _ := Nat.mod_add_div ..
    _ = _ := by simp

end BlomerPascadiResearch

end
