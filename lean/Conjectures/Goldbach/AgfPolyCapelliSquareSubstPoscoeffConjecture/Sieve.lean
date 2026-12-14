import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Conflict

/-! Sieve with a larger allowance for surviving positions. Adapted from
Packed and Coverage in AlgfPolyPoscoeffEqualDegreeConjecture. The charge is
one position for possible content and one per color for square obstructions. -/

noncomputable section
namespace CapelliSplit.Mid
open PosSplit PosSplit.Middle Polynomial Finset PosSplit.BitPoly PosSplit.Pack
open scoped Classical

private theorem countMany {q l : ℕ} (good : ℕ → Prop) (hit : ℕ → R → Prop) (cost : R → ℕ)
    (hg : ((range l).filter good).card ≤ 1 + q)
    (hbad : ∀ i < l, ¬good i → ∃ P, hit i P)
    (hcost : ∀ P, (∃ i < l, hit i P) →
      24 * ((range l).filter (fun i => hit i P)).card ≤ cost P) :
    ∃ S : Finset R, (∀ P ∈ S, ∃ i < l, hit i P) ∧ 24*l ≤ 24*(1+q) + ∑ P ∈ S, cost P := by
  choose! f hf using hbad
  let bad := (range l).filter (fun i => ¬good i)
  let S := bad.image f
  have hS (P : R) (hP : P ∈ S) : ∃ i < l, hit i P := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hP
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, hf i (mem_range.mp hi) hn⟩
  refine ⟨S, hS, ?_⟩
  have hb : bad ⊆ S.biUnion (fun P => (range l).filter (fun i => hit i P)) := by
    intro i hi
    refine mem_biUnion.mpr ⟨f i, mem_image_of_mem f hi, ?_⟩
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, hf i (mem_range.mp hi) hn⟩
  have he : 24 * bad.card ≤ ∑ P ∈ S, cost P := by
    refine (Nat.mul_le_mul_left 24 ((card_le_card hb).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun P hP => hcost P (hS P hP)
  have htot := card_filter_add_card_filter_not (s := range l) good
  rw [card_range] at htot
  unfold bad at he
  omega

variable {n l q : ℕ} {A Q : R} {B : ℕ → R} {f : ℤ[X]}

private theorem shift_bits {Y : R} (hd : Y.natDegree ≤ n/2) (hz : Y.coeff 0 = 0) :
    tag n (tpair n Q) (A + tpair n Y) = tag n (tpair n Q) A ∧
    dBit (A + tpair n Y) = dBit A ∧ pBit n (A + tpair n Y) = pBit n A :=
  profile_add (tpair_reflect hd) (fun hn => tpair_coeff_center hn hz hd)
    (tpair_degree_le hd) (dBit_tpair n Y hz hd)

private theorem red_deg (hf : Good f n) : (red f).natDegree ≤ n :=
  (natDegree_map_le (p := f)).trans hf.1.le

private theorem rev_add_shift {Y : R} (hd : Y.natDegree ≤ n/2) :
    revSum n (red f - (A + tpair n Y)) = revSum n (red f - A) := by
  rw [← sub_sub, revSum_sub, tpair_revSum hd, sub_zero]

private theorem rev_bound {H : R} (hd : H.natDegree ≤ n) :
    (revSum n H).natDegree ≤ n := by
  exact (natDegree_add_le _ _).trans
    (max_le hd (natDegree_reflect_le.trans (max_le le_rfl hd)))

private theorem good_or_hit (hn : 2 ≤ n) (hf : Good f n)
    (hr : Family n l A Q B) (hm : Match f n A Q)
    {i : ℕ} (hi : i < l) :
    (∃ Y, Side Q B i Y ∧ Usable f n (A + tpair n Y)) ∨
    ∃ P : R, Irreducible P ∧ 2 ≤ P.natDegree ∧
      ∃ Y, Side Q B i Y ∧ tprime P ∣ red f - (A + tpair n Y) := by
  have hb := hr.bounds i hi (B i) (Or.inl rfl)
  have ht := (shift_bits (Q := Q) (A := A) hb.1 hb.2).1.trans hm.alt
  obtain ⟨Y, hs, he⟩ : ∃ Y, Side Q B i Y ∧ (liftH f n (A + tpair n Y)).eval (-1) ≠ 0 := by
    rcases alt_pair_of_tag hn (tpair_reflect hr.qdeg)
        (fun he => tpair_coeff_center he hr.qzero hr.qdeg) ht with h | h
    · exact ⟨B i, Or.inl rfl, h⟩
    · exact ⟨B i + Q, Or.inr rfl, by rwa [tpair_add, ← add_assoc]⟩
  obtain ⟨hd,hz⟩ := hr.bounds i hi Y hs
  obtain ⟨_,hder,hphi⟩ := shift_bits (Q := Q) (A := A) hd hz
  have hp := hr.prime i hi Y hs
  have hdg := (mem_monics.mp (mem_primes.mp hp).1).2.le
  obtain ⟨h1,h2,h3⟩ := not_dvd_lin (red_deg hf) hdg
    (hm.deriv.trans_eq hder.symm) (hm.phi.trans_eq hphi.symm)
  by_cases h : badRev (red f - (A + tpair n Y))
  · obtain ⟨P,hp,hdv⟩ := bad_tprime h
    right
    refine ⟨P,hp,?_,Y,hs,hdv⟩
    by_contra! hlt
    have := hp.natDegree_pos
    rcases Recip.degree_one hp (by omega) with rfl|rfl
    · exact h1 (tprime_X ▸ hdv)
    · exact h2 (tprime_X_add_one ▸ hdv)
  · exact Or.inl ⟨Y,hs,hp,h,he,fun _ _ => liftH_ne_rev hn hf hp h3⟩

private theorem class_eq {P Y Z : R} (hp : Irreducible P) (hd : 2 ≤ P.natDegree)
    (hy : Y.natDegree ≤ n/2) (hz : Z.natDegree ≤ n/2)
    (h₁ : tprime P ∣ red f - (A + tpair n Y))
    (h₂ : tprime P ∣ red f - (A + tpair n Z)) : Y % P = Z % P := by
  have ht : tprime P ∣ tpair n (Y+Z) := by
    have he : tpair n (Y+Z) =
        (red f - (A + tpair n Z)) - (red f - (A + tpair n Y)) := by
      rw [tpair_add, ← CharTwo.sub_eq_add (tpair n Y)]
      abel
    rw [he]
    exact dvd_sub h₂ h₁
  have hdv := (tprime_dvd_tpair_iff hp hd
    ((natDegree_add_le _ _).trans (max_le hy hz))).mp ht
  have hmon := Recip.monic_of_ne hp.ne_zero
  rw [← modByMonic_eq_mod _ hmon, ← modByMonic_eq_mod _ hmon]
  exact modByMonic_eq_of_dvd_sub hmon (by rwa [CharTwo.sub_eq_add])

private theorem rowBound (hn : 2 ≤ n) (hf : Good f n)
    (hr : Family n l A Q B) (hm : Match f n A Q)
    {cost : R → ℕ} (hl : Limited l Q B cost) (hg : ((range l).filter (fun i => ∃ Y, Side Q B i Y ∧
        Usable f n (A + tpair n Y))).card ≤ 1 + q) :
    ∃ S : Finset R, (∀ P ∈ S, Irreducible P ∧ 2 ≤ P.natDegree ∧
      tprime P ∣ revSum n (red f - A)) ∧
      (∑ P ∈ S, P.natDegree) ≤ n/2 ∧ 24*l ≤ 24*(1+q) + ∑ P ∈ S, cost P := by
  let good := fun i => ∃ Y, Side Q B i Y ∧ Usable f n (A + tpair n Y)
  let hit := fun i (P : R) => Irreducible P ∧ 2 ≤ P.natDegree ∧
    ∃ Y, Side Q B i Y ∧ tprime P ∣ red f - (A + tpair n Y)
  have hc : ∀ P, (∃ i < l, hit i P) →
      24 * ((range l).filter (fun i => hit i P)).card ≤ cost P := by
    rintro P ⟨j,hj,hp,hd,Y,hy,hdy⟩
    refine le_trans (Nat.mul_le_mul_left 24 (card_le_card ?_)) (hl P hp hd (Y % P))
    intro i hi
    obtain ⟨hi,_,_,Z,hz,hdz⟩ := mem_filter.mp hi
    have he := class_eq hp hd (hr.bounds i (mem_range.mp hi) Z hz).1
      (hr.bounds j hj Y hy).1 hdz hdy
    refine mem_filter.mpr ⟨hi,?_⟩
    rcases hz with rfl|rfl
    · exact Or.inl he
    · exact Or.inr he
  obtain ⟨S,hs,hsum⟩ := countMany good hit cost hg
    (fun i hi => (good_or_hit hn hf hr hm hi).resolve_left) (by
      intro P hP
      convert hc P hP using 4)
  have hs' (P : R) (hP : P ∈ S) :
      Irreducible P ∧ 2 ≤ P.natDegree ∧ tprime P ∣ revSum n (red f - A) := by
    obtain ⟨i,hi,hp,hd,Y,hy,hdy⟩ := hs P hP
    have hb := (hr.bounds i hi Y hy).1
    rw [← rev_add_shift hb]
    exact ⟨hp,hd,tprime_dvd_revSum hp ((natDegree_sub_le _ _).trans
      (max_le (red_deg hf) ((natDegree_add_le _ _).trans
        (max_le hr.deg (tpair_degree_le hb))))) hdy⟩
  refine ⟨S,hs',?_,hsum⟩
  have hne := (not_dvd_lin (red_deg hf) hr.deg hm.deriv hm.phi).2.2
  have hsum' := degree_budget hne S (fun P hP => ⟨(hs' P hP).1,(hs' P hP).2.2⟩)
  have hd := rev_bound ((natDegree_sub_le _ _).trans (max_le (red_deg hf) hr.deg))
  omega

private theorem decode_lt {w m : ℕ} (h : (decode w).natDegree ≤ m) :
    w < 2^(m+1) := by
  by_cases hw : w = 0
  · rw [hw]; positivity
  have hdeg := (decode_degree (Nat.log2_self_le hw) (Nat.lt_log2_self (n := w))).2
  exact (Nat.lt_log2_self (n := w)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private def Low (s : Sheet) (loss : R → ℕ) : Prop :=
  ∀ {N l : ℕ}, checkLow s.K 1806 s.C N l = true →
    (∀ i < l, lane N i < 2^23) → N < 2^(24*l) →
    ∀ {P : R}, Irreducible P → 2 ≤ P.natDegree → P.natDegree ≤ s.K → ∀ B : R,
      24 * ((range l).filter (fun i => decode (lane N i) % P = B ∨
        (decode (lane N i) + decode 1806) % P = B)).card ≤ s.w*P.natDegree + loss P

private def Supports (q : ℕ) (f : ℤ[X]) (n : ℕ) (s : Sheet) (loss : R → ℕ)
    (r : Row) (S : Finset R) : Prop :=
  (∀ P ∈ S, Irreducible P ∧ 2 ≤ P.natDegree ∧ tprime P ∣ revSum n (red f - decode r.a)) ∧
  (∑ P ∈ S, P.natDegree) ≤ n/2 ∧
  24*r.l ≤ 24*(1+q) + ∑ P ∈ S, (s.w * P.natDegree + loss P)

variable {n t e : ℕ} {p : Bool} {s : Sheet} {r : Row} {f : ℤ[X]} {loss : R → ℕ}

private theorem row_sound (hr : verifyColor n t e p q s r = true) (hn : 20 ≤ n)
    (hu : n < 128) (hq' : 0 < q) (small : ∃ k ≤ n, f.coeff k ≤ 6)
    (hK : 1 ≤ s.K) (hk : s.k + (if p then 1 else 0) ≤ n/2)
    (hw : 24 * 2^(s.k-(s.K+1)) ≤ s.w*(s.K+1)) (hl : Low s loss)
    (hf : Good f n) (ht : (t : F) = askTag n (tpair n (decode 1806)) (red f))
    (he : dBit (red f) ≠ (e : F)) (hp : pBit n (red f) ≠ p) (hno : ¬ Solved f n) :
    ∃ S : Finset R, Supports q f n s loss r S := by
  obtain ⟨hr,hcolor⟩ := Bool.and_eq_true _ _ |>.mp hr
  simp only [verifyRow, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hprofile,hL⟩,hprime⟩,hcheck⟩ := hr
  have hshift : decode (Shift n) = tpair n (decode 1806) := by
    apply makeTFast_eq
    exact lt_of_lt_of_le (by decide : 1806 < 2^11) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hdeg,ha,hb,hc⟩ := pCheck_sound hprofile
  rw [hshift] at ha
  have hm : Match f n (decode r.a) (decode 1806) :=
    ⟨ha.trans ht, he.trans_eq hb.symm, hp.trans_eq hc.symm⟩
  obtain ⟨hN,hv,hinj,hbs,hz,hres⟩ := lanesOK_sound hL
  let B := fun i => decode (lane r.data i)
  let D := fun i => decode (lane (both r.data r.l 1806) i)
  have hdax {i : ℕ} (hi : i < r.l) : D i = B i := by
    simp only [D, B, both_low hN 1806 hi]
  have hside {i : ℕ} (hi : i < r.l) {Y : R} (hs : Side (decode 1806) B i Y) :
      ∃ j, (j = i ∨ j = r.l + i) ∧ j < 2*r.l ∧ D j = Y := by
    rcases hs with rfl|rfl
    · exact ⟨i, Or.inl rfl, by omega, hdax hi⟩
    · refine ⟨r.l+i, Or.inr rfl, by omega, ?_⟩
      change decode (lane (both r.data r.l 1806) (r.l+i)) = decode _ + decode _
      rw [both_high hN (by decide) hi, decode_xor]
  have hq : (decode 1806).natDegree ≤ n/2 :=
    (decode_degree (w := 1806) (n := 10) (by decide) (by decide)).2.le.trans (by omega)
  have hrow : Family n r.l (decode r.a) (decode 1806) B := by
    refine ⟨hdeg,hq,by rw [coeff_decode]; rfl,?_,?_,?_⟩
    · intro i hi Y hy
      obtain ⟨j,_,hj,rfl⟩ := hside hi hy
      exact ⟨(hbs j hj).trans hk, hz j hj⟩
    · intro i hi j hj Y hy hy'
      obtain ⟨a,ha,ha',he⟩ := hside hi hy
      obtain ⟨b,hb,hb',he'⟩ := hside hj hy'
      have eq := hinj (mem_range.mpr ha') (mem_range.mpr hb') (he.trans he'.symm)
      omega
    · intro i hi Y hy
      have hbi : (B i).natDegree ≤ n/2 := (hdax hi ▸
        ((hbs i (by omega)).trans hk) : (B i).natDegree ≤ n/2)
      have hpr := pairPrime_sound hprime hi (decode_lt hbi)
      rw [hshift] at hpr
      rcases hy with rfl | rfl
      · exact hpr.1
      · rw [tpair_add, ← add_assoc]
        exact hpr.2
  have hlim : Limited r.l (decode 1806) B (fun P => s.w*P.natDegree + loss P) := by
    intro P hP hd C
    by_cases hle : P.natDegree ≤ s.K
    · convert hl hcheck hv hN hP hd hle C using 4
    · have hhi := capHigh hK (by decide : 1806 < 2^23) hN hinj hbs hz hres hP (by omega) C
      have hhi' := (Nat.mul_le_mul_left 24 hhi).trans hw
      have hlast := (Nat.mul_le_mul_left s.w (by omega : s.K+1 ≤ P.natDegree)).trans
        (Nat.le_add_right _ (loss P))
      convert hhi'.trans hlast using 4
  exact rowBound (by omega) hf hrow hm hlim (survivors hn hu hf small hno hq' hrow hcolor)

private theorem disjoint_rows {r' : Row} {v : ℕ} {S T : Finset R}
    (h : sepPair n r.a r'.a v true = true)
    (hi : Supports q f n s loss r S) (hj : Supports q f n s loss r' T) : Disjoint S T := by
  apply disjoint_left.mpr
  intro P hP hP'
  obtain ⟨hp,hd,h₁⟩ := hi.1 P hP
  have h₂ := (hj.1 P hP').2.2
  apply sepPair_sound h hp hd (Or.inl rfl)
  rw [revSum_sub] at h₁ h₂
  have hh := dvd_sub h₂ h₁
  rw [← CharTwo.sub_eq_add]
  convert hh using 1
  abel

private theorem single_sum {S : Finset R} (h : Supports q f n s loss r S) :
    24*r.l ≤ 24*(1+q) + s.w*(n/2) + ∑ P ∈ S, loss P := by
  have hl := h.2.2
  rw [sum_add_distrib, ← Finset.mul_sum, ← add_assoc] at hl
  exact hl.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.2.1) _) _)

private theorem sheet_sound (hf : Good f n) (small : ∃ k ≤ n, f.coeff k ≤ 6)
    (ht : (t : F) = askTag n (tpair n (decode 1806)) (red f))
    (he : dBit (red f) ≠ (e : F)) (hp : pBit n (red f) ≠ p)
    (hv : Certified n t e p) : Solved f n := by
  by_contra hno
  obtain ⟨s,q,hs,h₀,h₁,h₂,h₃⟩ := hv
  simp only [checkSheet, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq,hu⟩,hn⟩,hK⟩,hK'⟩,hk⟩,hw⟩,hsize⟩,hsep⟩,hprice⟩ := hs
  obtain ⟨T,loss,htot,ht',hlow⟩ := priceOK_sound hprice hK'
  have hl : Low s loss := by
    intro N l h hv hN P hP hp2 hpK B
    exact hlow rfl h hv hN hP hp2 hpK B
  obtain ⟨S₀,h₀⟩ := row_sound h₀ hn hu hq small hK hk hw hl hf ht he hp hno
  obtain ⟨S₁,h₁⟩ := row_sound h₁ hn hu hq small hK hk hw hl hf ht he hp hno
  obtain ⟨S₂,h₂⟩ := row_sound h₂ hn hu hq small hK hk hw hl hf ht he hp hno
  obtain ⟨S₃,h₃⟩ := row_sound h₃ hn hu hq small hK hk hw hl hf ht he hp hno
  simp only [separated, Bool.and_eq_true] at hsep
  obtain ⟨⟨⟨⟨⟨h01,h02⟩,h03⟩,h12⟩,h13⟩,h23⟩ := hsep
  have hdis : Disjoint (S₀ ∪ S₁) (S₂ ∪ S₃) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨disjoint_rows h02 h₀ h₂, disjoint_rows h03 h₀ h₃⟩,
      ⟨disjoint_rows h12 h₁ h₂, disjoint_rows h13 h₁ h₃⟩⟩
  have hsum : ∑ P ∈ (S₀ ∪ S₁) ∪ (S₂ ∪ S₃), loss P ≤ s.budget := by
    refine le_trans ?_ htot
    rw [sum_subset (subset_union_left (s₁ := T) (s₂ := (S₀ ∪ S₁) ∪ (S₂ ∪ S₃))) ?_]
    · exact sum_le_sum_of_subset (subset_union_right)
    · exact fun P _ hn => of_not_not fun h => hn (ht' P h)
  rw [sum_union hdis, sum_union (disjoint_rows h01 h₀ h₁),
    sum_union (disjoint_rows h23 h₂ h₃)] at hsum
  have hs₀ := single_sum h₀
  have hs₁ := single_sum h₁
  have hs₂ := single_sum h₂
  have hs₃ := single_sum h₃
  omega

theorem middle (h : Ready n) (hf : Good f n) (small : ∃ k ≤ n, f.coeff k ≤ 6) :
    Solved f n := by
  let t := askTag n (tpair n (decode 1806)) (red f)
  let e := 1 + dBit (red f)
  let p := !(pBit n (red f))
  have ht : t.val ≤ 1 := Nat.le_of_lt_succ t.val_lt
  have he : e.val ≤ 1 := Nat.le_of_lt_succ e.val_lt
  refine sheet_sound hf small (ZMod.natCast_zmod_val t) ?_ ?_ (h _ _ ht he p)
  · rw [ZMod.natCast_zmod_val]
    exact (show ∀ x : F, x ≠ 1+x by decide) _
  · simp [p]

end CapelliSplit.Mid

end
