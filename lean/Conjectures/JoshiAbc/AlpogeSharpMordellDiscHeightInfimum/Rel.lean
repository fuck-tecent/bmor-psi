import Mathlib

namespace DNUR

variable {L : Type} [Field L]

theorem ul_mul {x y : LaurentSeries L} {m n : ℤ} (hx : x.order = m) (hxl : x.leadingCoeff = 1)
    (hy : y.order = n) (hyl : y.leadingCoeff = 1) :
    (x * y).order = m + n ∧ (x * y).leadingCoeff = 1 := by
  have h : x.leadingCoeff * y.leadingCoeff ≠ 0 := by simp [hxl, hyl]
  exact ⟨by rw [HahnSeries.order_mul_of_ne_zero h, hx, hy],
    by rw [HahnSeries.leadingCoeff_mul, hxl, hyl, one_mul]⟩

theorem ul_pow {x : LaurentSeries L} {m : ℤ} (hx : x.order = m) (hxl : x.leadingCoeff = 1)
    (k : ℕ) : (x ^ k).order = k * m ∧ (x ^ k).leadingCoeff = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := ul_mul ih.1 ih.2 hx hxl
    exact ⟨by rw [h1]; push_cast; ring, h2⟩

theorem coeff_ul_eq {x : LaurentSeries L} {m : ℤ} (hx : x.order = m) (hxl : x.leadingCoeff = 1) :
    x.coeff m = 1 := by
  rw [← hx, ← HahnSeries.leadingCoeff_eq, hxl]

theorem coeff_ul_lt {x : LaurentSeries L} {m n : ℤ} (hx : x.order = m) (hn : n < m) :
    x.coeff n = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_order (hx ▸ hn)

theorem wt_inj {p q : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q) {i j i' j' : ℕ} (hj : j < p)
    (hj' : j' < p) (h : p * i + q * j = p * i' + q * j') : i = i' ∧ j = j' := by
  have e1 : (p * i + q * j) % p = (q * j) % p := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  have e2 : (p * i' + q * j') % p = (q * j') % p := by
    rw [add_comm, Nat.add_mul_mod_self_left]
  have hmod : q * j ≡ q * j' [MOD p] := by
    unfold Nat.ModEq; rw [← e1, ← e2, h]
  have hjj : j = j' :=
    Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop hmod) hj hj'
  refine ⟨?_, hjj⟩
  rw [hjj] at h
  exact Nat.eq_of_mul_eq_mul_left hp (by omega)

theorem mono_ul {a b : LaurentSeries L} {p q : ℕ}
    (hao : a.order = -(p : ℤ)) (hal : a.leadingCoeff = 1)
    (hbo : b.order = -(q : ℤ)) (hbl : b.leadingCoeff = 1) (i j : ℕ) :
    (a ^ i * b ^ j).order = -((p * i + q * j : ℕ) : ℤ) ∧ (a ^ i * b ^ j).leadingCoeff = 1 := by
  obtain ⟨h1, h2⟩ := ul_pow hao hal i
  obtain ⟨h3, h4⟩ := ul_pow hbo hbl j
  obtain ⟨h5, h6⟩ := ul_mul h1 h2 h3 h4
  exact ⟨by rw [h5]; push_cast; ring, h6⟩

theorem shape {a b : LaurentSeries L} {p q : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (hao : a.order = -(p : ℤ)) (hal : a.leadingCoeff = 1)
    (hbo : b.order = -(q : ℤ)) (hbl : b.leadingCoeff = 1)
    (T : Finset (ℕ × ℕ)) (hT : ∀ ij ∈ T, ij.2 < p) (γ : ℕ × ℕ → L)
    (hrel : b ^ p + ∑ ij ∈ T, γ ij • (a ^ ij.1 * b ^ ij.2) = 0) :
    (∀ ij ∈ T, p * q < p * ij.1 + q * ij.2 → γ ij = 0) ∧ (q, 0) ∈ T ∧ γ (q, 0) = -1 := by
  classical
  have hbp := ul_pow hbo hbl p
  have hbpo : (b ^ p).order = -((p * q : ℕ) : ℤ) := by rw [hbp.1]; push_cast; ring
  have hcoef : ∀ n : ℤ, (b ^ p).coeff n +
      ∑ ij ∈ T, γ ij * (a ^ ij.1 * b ^ ij.2).coeff n = 0 := by
    intro n
    have := congrArg (fun s : LaurentSeries L => s.coeff n) hrel
    simpa [HahnSeries.coeff_sum, HahnSeries.coeff_smul] using this
  have claim1 : ∀ ij ∈ T, p * q < p * ij.1 + q * ij.2 → γ ij = 0 := by
    by_contra hcon
    push Not at hcon
    set bad := T.filter (fun ij => γ ij ≠ 0 ∧ p * q < p * ij.1 + q * ij.2) with hbad
    have hne : bad.Nonempty := by
      obtain ⟨ij, h1, h2, h3⟩ := hcon
      exact ⟨ij, by simp [hbad, h1, h2, h3]⟩
    obtain ⟨ij0, h0, hmax⟩ := Finset.exists_max_image bad (fun ij => p * ij.1 + q * ij.2) hne
    simp only [hbad, Finset.mem_filter] at h0
    set n0 := p * ij0.1 + q * ij0.2 with hn0
    have h := hcoef (-(n0 : ℤ))
    rw [coeff_ul_lt hbpo (by push_cast; omega), zero_add,
      Finset.sum_eq_single_of_mem ij0 h0.1] at h
    · rw [coeff_ul_eq (mono_ul hao hal hbo hbl _ _).1 (mono_ul hao hal hbo hbl _ _).2,
        mul_one] at h
      exact h0.2.1 h
    · intro ij hij hne'
      rcases lt_trichotomy (p * ij.1 + q * ij.2) n0 with hl | he | hg
      · rw [coeff_ul_lt (mono_ul hao hal hbo hbl _ _).1 (by push_cast; omega), mul_zero]
      · exfalso
        obtain ⟨e1, e2⟩ := wt_inj hp hcop (hT ij hij) (hT ij0 h0.1) he
        exact hne' (Prod.ext e1 e2)
      · have : γ ij = 0 := by
          by_contra hγ
          have := hmax ij (by simp [hbad, hij, hγ]; omega)
          omega
        rw [this, zero_mul]
  refine ⟨claim1, ?_⟩
  have h := hcoef (-((p * q : ℕ) : ℤ))
  rw [coeff_ul_eq hbpo hbp.2] at h
  have hsum : ∑ ij ∈ T, γ ij * (a ^ ij.1 * b ^ ij.2).coeff (-((p * q : ℕ) : ℤ)) =
      ∑ ij ∈ T, if (q, 0) = ij then γ (q, 0) else 0 := by
    refine Finset.sum_congr rfl fun ij hij => ?_
    rcases lt_trichotomy (p * ij.1 + q * ij.2) (p * q) with hl | he | hg
    · rw [coeff_ul_lt (mono_ul hao hal hbo hbl _ _).1 (by push_cast; omega), mul_zero]
      rw [if_neg]
      rintro rfl
      simp at hl
    · have he' : p * ij.1 + q * ij.2 = p * q + q * 0 := by omega
      obtain ⟨e1, e2⟩ := wt_inj hp hcop (hT ij hij) hp he'
      have hij' : ij = (q, 0) := Prod.ext e1 e2
      subst hij'
      rw [if_pos rfl]
      rw [coeff_ul_eq (by simpa using (mono_ul hao hal hbo hbl q 0).1)
        (mono_ul hao hal hbo hbl q 0).2, mul_one]
    · rw [claim1 ij hij hg, zero_mul, if_neg]
      rintro rfl
      simp at hg
  rw [hsum, Finset.sum_ite_eq] at h
  by_cases hq : (q, 0) ∈ T
  · rw [if_pos hq] at h
    exact ⟨hq, by linear_combination h⟩
  · rw [if_neg hq] at h
    simp at h

theorem order_eq_of_coeff {x : LaurentSeries L} {m : ℤ} (hm : x.coeff m ≠ 0)
    (hlt : ∀ n < m, x.coeff n = 0) : x.order = m := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  have hx : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  exact (HahnSeries.coeff_order_eq_zero.not.2 hx) (hlt _ h)

theorem smul_memW (W : Subalgebra L (LaurentSeries L)) (c : L) {x : LaurentSeries L}
    (hx : x ∈ W) : c • x ∈ W := by
  have h : algebraMap L (LaurentSeries L) c = HahnSeries.C c := by
    simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← h]
  exact W.mul_mem (W.algebraMap_mem c) hx

theorem div_lemma (W : Subalgebra L (LaurentSeries L))
    (hW : ∀ w ∈ W, w ≠ 0 → w.order ≤ 0) {p : ℕ} (hp : 0 < p)
    {a : LaurentSeries L} (ha : a ∈ W) (hao : a.order = -(p : ℤ)) (hal : a.leadingCoeff = 1) :
    ∃ u : Fin p → LaurentSeries L, (∀ r, u r ∈ W) ∧ u ⟨0, hp⟩ ≠ 0 ∧
      ∀ w ∈ W, ∃ P : Fin p → Polynomial L, w = ∑ r, Polynomial.aeval a (P r) * u r := by
  classical
  let Γ : Fin p → Set ℕ := fun r =>
    {m | ∃ w ∈ W, w ≠ 0 ∧ w.order = -(m : ℤ) ∧ m % p = r.val}
  have key : ∀ r : Fin p, ∃ u ∈ W, ∃ mr : ℕ, (Γ r).Nonempty →
      (u.order = -(mr : ℤ) ∧ u.leadingCoeff = 1 ∧ mr % p = r.val ∧ ∀ m ∈ Γ r, mr ≤ m) := by
    intro r
    by_cases hne : (Γ r).Nonempty
    · obtain ⟨w, hw, hw0, hwo, hwr⟩ := Nat.find_spec hne
      have hlc : w.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hw0
      have hc1 : (w.leadingCoeff⁻¹ • w).coeff (-(Nat.find hne : ℤ)) = 1 := by
        rw [HahnSeries.coeff_smul, smul_eq_mul, ← hwo, ← HahnSeries.leadingCoeff_eq,
          inv_mul_cancel₀ hlc]
      have ho : (w.leadingCoeff⁻¹ • w).order = -(Nat.find hne : ℤ) := by
        refine order_eq_of_coeff (by rw [hc1]; exact one_ne_zero) fun n hn => ?_
        rw [HahnSeries.coeff_smul, coeff_ul_lt hwo hn, smul_zero]
      refine ⟨w.leadingCoeff⁻¹ • w, smul_memW W _ hw, Nat.find hne,
        fun _ => ⟨ho, ?_, hwr, fun m hm => Nat.find_min' hne hm⟩⟩
      rw [HahnSeries.leadingCoeff_eq, ho, hc1]
    · exact ⟨0, W.zero_mem, 0, fun h => absurd h hne⟩
  choose u hu mr hmr using key
  refine ⟨u, hu, ?_, ?_⟩
  · have h0 : (Γ ⟨0, hp⟩).Nonempty := ⟨0, 1, W.one_mem, one_ne_zero, by simp, by simp⟩
    intro h
    have := (hmr _ h0).2.1
    rw [h] at this
    simp at this
  have main : ∀ m : ℕ, ∀ w ∈ W, w ≠ 0 → w.order = -(m : ℤ) →
      ∃ P : Fin p → Polynomial L, w = ∑ r, Polynomial.aeval a (P r) * u r := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro w hw hw0 hwo
    set r : Fin p := ⟨m % p, Nat.mod_lt _ hp⟩ with hr
    have hmΓ : m ∈ Γ r := ⟨w, hw, hw0, hwo, rfl⟩
    obtain ⟨huo, hul, hmrr, hmin⟩ := hmr r ⟨m, hmΓ⟩
    have hle : mr r ≤ m := hmin m hmΓ
    have hdvd : p ∣ m - mr r := by
      apply Nat.dvd_of_mod_eq_zero
      exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hmrr])
    set k := (m - mr r) / p with hk
    have hpk : p * k = m - mr r := Nat.mul_div_cancel' hdvd
    obtain ⟨hvo, hvl⟩ := ul_mul (ul_pow hao hal k).1 (ul_pow hao hal k).2 huo hul
    have hvo' : (a ^ k * u r).order = -(m : ℤ) := by
      rw [hvo]
      have : (k : ℤ) * p = (m : ℤ) - (mr r : ℤ) := by
        have := congrArg (fun t : ℕ => (t : ℤ)) hpk
        push_cast [Nat.cast_sub hle] at this
        linarith
      linarith
    set c := w.leadingCoeff with hc
    set w' := w - c • (a ^ k * u r) with hw'
    have hw'W : w' ∈ W :=
      W.sub_mem hw (smul_memW W c (W.mul_mem (W.pow_mem ha k) (hu r)))
    have hsum1 : Polynomial.aeval a (Polynomial.C c * Polynomial.X ^ k) * u r =
        c • (a ^ k * u r) := by
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_assoc,
        ← HahnSeries.C_mul_eq_smul]
      congr 1
      simp [HahnSeries.algebraMap_apply']
    have hsingle : ∀ Q : Fin p → Polynomial L,
        ∑ s, Polynomial.aeval a ((Q + (Pi.single r (Polynomial.C c * Polynomial.X ^ k) : Fin p → Polynomial L)) s) * u s =
          (∑ s, Polynomial.aeval a (Q s) * u s) + c • (a ^ k * u r) := by
      intro Q
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single r]
      · rw [Pi.single_eq_same, hsum1]
      · intro s _ hs
        rw [Pi.single_eq_of_ne hs, map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    by_cases hw'0 : w' = 0
    · refine ⟨0 + Pi.single r (Polynomial.C c * Polynomial.X ^ k), ?_⟩
      rw [hsingle]
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
      exact (sub_eq_zero.1 hw'0)
    · have hcoef : ∀ n ≤ -(m : ℤ), w'.coeff n = 0 := by
        intro n hn
        rw [hw', HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
        rcases lt_or_eq_of_le hn with hlt | heq
        · rw [coeff_ul_lt hwo hlt, coeff_ul_lt hvo' hlt, mul_zero, sub_zero]
        · rw [heq, coeff_ul_eq hvo' hvl, mul_one, hc, HahnSeries.leadingCoeff_eq, hwo, sub_self]
      have hgt : -(m : ℤ) < w'.order := by
        by_contra h
        push Not at h
        exact (HahnSeries.coeff_order_eq_zero.not.2 hw'0) (hcoef _ h)
      have hle0 := hW w' hw'W hw'0
      obtain ⟨P', hP'⟩ := ih (-w'.order).toNat (by omega) w' hw'W hw'0 (by omega)
      refine ⟨P' + Pi.single r (Polynomial.C c * Polynomial.X ^ k), ?_⟩
      rw [hsingle, ← hP', hw', sub_add_cancel]
  intro w hw
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  · have := hW w hw hw0
    exact main (-w.order).toNat w hw hw0 (by omega)

theorem alg_mul (c : L) (y : LaurentSeries L) : algebraMap L (LaurentSeries L) c * y = c • y := by
  have h : algebraMap L (LaurentSeries L) c = HahnSeries.C c := by
    simp [HahnSeries.algebraMap_apply']
  rw [h, HahnSeries.C_mul_eq_smul]

end DNUR

namespace DLRel

noncomputable section

/-- S = {(i, j) : i ≤ q, j < p, p i + q j < p q}（与 DLF2a.S 逐字相同）。 -/
def S (p q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (q + 1)) ×ˢ (Finset.range p)).filter (fun ij => p * ij.1 + q * ij.2 < p * q)

theorem exists_plane_relation {L : Type} [Field L] (W : Subalgebra L (LaurentSeries L))
    (hW : ∀ w ∈ W, w ≠ 0 → w.order ≤ 0) {p q : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    {a b : LaurentSeries L} (ha : a ∈ W) (hb : b ∈ W)
    (hao : a.order = -(p : ℤ)) (hbo : b.order = -(q : ℤ))
    (hal : a.leadingCoeff = 1) (hbl : b.leadingCoeff = 1) :
    ∃ γ : ℕ × ℕ → L, b ^ p - a ^ q + ∑ ij ∈ S p q, γ ij • (a ^ ij.1 * b ^ ij.2) = 0 := by
  classical
  obtain ⟨u, hu, hu0, hdiv⟩ := DNUR.div_lemma W hW hp ha hao hal
  have hbu : ∀ s, ∃ P : Fin p → Polynomial L,
      b * u s = ∑ r, Polynomial.aeval a (P r) * u r := fun s => hdiv _ (W.mul_mem hb (hu s))
  choose Pm hPm using hbu
  let M : Matrix (Fin p) (Fin p) (Polynomial L) := Matrix.of Pm
  let Q := M.charpoly
  let φ : Polynomial (Polynomial L) →+* LaurentSeries L :=
    Polynomial.eval₂RingHom (Polynomial.aeval a).toRingHom b
  let N := φ.mapMatrix M.charmatrix
  have hN : ∀ s r, N s r = (if s = r then b else 0) - Polynomial.aeval a (Pm s r) := by
    intro s r
    simp only [N, φ, M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
      Matrix.diagonal_apply, Matrix.of_apply, map_sub]
    split_ifs <;> simp
  have hNu : N.mulVec u = 0 := by
    funext s
    simp only [Matrix.mulVec, dotProduct, hN, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hPm s, sub_self]
  have hdet : N.det * u ⟨0, hp⟩ = 0 := by
    have h := congrArg (fun v => (N.adjugate.mulVec v) ⟨0, hp⟩) hNu
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    exact h
  have hdet0 : N.det = 0 := (mul_eq_zero.1 hdet).resolve_right hu0
  have hφQ : φ Q = 0 := by
    have : φ Q = N.det := RingHom.map_det φ M.charmatrix
    rw [this, hdet0]
  have hQm : Q.Monic := Matrix.charpoly_monic M
  have hQd : Q.natDegree = p := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set D := ∑ j ∈ Finset.range p, (Q.coeff j).natDegree + q + 1 with hD
  have hDj : ∀ j ∈ Finset.range p, (Q.coeff j).natDegree < D := by
    intro j hj
    have := Finset.single_le_sum (f := fun j => (Q.coeff j).natDegree)
      (fun _ _ => Nat.zero_le _) hj
    omega
  let T := Finset.range D ×ˢ Finset.range p
  let γ : ℕ × ℕ → L := fun ij => (Q.coeff ij.2).coeff ij.1
  have hrel : b ^ p + ∑ ij ∈ T, γ ij • (a ^ ij.1 * b ^ ij.2) = 0 := by
    have h1 : φ Q = ∑ j ∈ Finset.range (p + 1), Polynomial.aeval a (Q.coeff j) * b ^ j := by
      have := Polynomial.eval₂_eq_sum_range (p := Q) (Polynomial.aeval a).toRingHom b
      rw [hQd] at this
      exact this
    rw [Finset.sum_range_succ] at h1
    have hcp : Q.coeff p = 1 := by
      have := hQm.leadingCoeff
      rwa [Polynomial.leadingCoeff, hQd] at this
    rw [hcp, map_one, one_mul] at h1
    have h2 : ∀ j ∈ Finset.range p, Polynomial.aeval a (Q.coeff j) * b ^ j =
        ∑ i ∈ Finset.range D, γ (i, j) • (a ^ i * b ^ j) := by
      intro j hj
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (hDj j hj), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, DNUR.alg_mul]
    rw [Finset.sum_congr rfl h2] at h1
    have h3 : ∑ ij ∈ T, γ ij • (a ^ ij.1 * b ^ ij.2) =
        ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range D, γ (i, j) • (a ^ i * b ^ j) := by
      rw [Finset.sum_product_right]
    rw [hφQ] at h1
    rw [h3, add_comm]
    exact h1.symm
  have hT : ∀ ij ∈ T, ij.2 < p := by
    intro ij hij
    simp only [T, Finset.mem_product, Finset.mem_range] at hij
    exact hij.2
  obtain ⟨claim1, hqT, hγq⟩ := DNUR.shape hp hcop hao hal hbo hbl T hT γ hrel
  refine ⟨γ, ?_⟩
  have hfilt : T.filter (fun ij => p * ij.1 + q * ij.2 < p * q) = S p q := by
    ext ⟨i, j⟩
    simp only [T, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hj⟩, hw⟩
      refine ⟨⟨?_, hj⟩, hw⟩
      have : p * i < p * (q + 1) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    · rintro ⟨⟨hi, hj⟩, hw⟩
      exact ⟨⟨by omega, hj⟩, hw⟩
  have hrest : ∑ ij ∈ T.filter (fun ij => ¬ p * ij.1 + q * ij.2 < p * q),
      γ ij • (a ^ ij.1 * b ^ ij.2) = -(a ^ q) := by
    rw [Finset.sum_eq_single_of_mem (q, 0)]
    · simp [hγq]
    · simp only [Finset.mem_filter]
      exact ⟨hqT, by omega⟩
    · intro ij hij hne
      simp only [Finset.mem_filter] at hij
      rcases lt_or_eq_of_le (not_lt.1 hij.2) with hlt | heq
      · rw [claim1 ij hij.1 hlt, zero_smul]
      · exfalso
        have he' : p * ij.1 + q * ij.2 = p * q + q * 0 := by omega
        obtain ⟨e1, e2⟩ := DNUR.wt_inj hp hcop (hT ij hij.1) hp he'
        exact hne (Prod.ext e1 e2)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun ij => p * ij.1 + q * ij.2 < p * q),
    hfilt, hrest] at hrel
  linear_combination hrel

end

end DLRel
