import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms

/- Dec12RowPatterns. Adapted from GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms, with separate offsets on the progression and difference edges. -/
section
open Finset GreenTao
open private blk7_D_le blk7_G_le blk7_Pr blk7_R_ge blk7_R_pow_le blk7_Sp blk7_box blk7_box_card blk7_box_crt blk7_card_X blk7_card_idx blk7_card_supp blk7_collision blk7_cover blk7_euler blk7_exists_other blk7_fiber_card blk7_lin_iff blk7_mem_Pr blk7_mem_box blk7_nu_le blk7_sep blk7_sqf_dvd blk7_supp_sq blk7_translate blk7_val_add from Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.LinearForms

namespace PrimeHalfGap.Dispersion.RowForms
noncomputable section

def coeff {k : ℕ} (j i : Fin k) : ℤ :=
  if j.val = 0 then (if i.val = 0 then 0 else 1)
  else if i.val = 0 then 1 else (j.val : ℤ) - (i.val : ℤ)

theorem coeff_diag {k : ℕ} (j : Fin k) : coeff j j = 0 := by
  unfold coeff
  split_ifs <;> omega

private theorem coeff_nonzero {k q : ℕ} (hkq : k < q) {j i : Fin k} (hji : i ≠ j) :
    (coeff j i : ZMod q) ≠ 0 := by
  have h1 : (1 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  unfold coeff
  split_ifs with hj hi hi
  · exact absurd (Fin.ext (hi.trans hj.symm)) hji
  · simpa only [Int.cast_one] using h1
  · simpa only [Int.cast_one] using h1
  · push_cast
    intro h
    have hh := sub_eq_zero.mp h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hh
    exact hji (Fin.ext hh.symm)

def progForm {k N : ℕ} (j : Fin k) (x : Fin k → ZMod N) : ZMod N :=
  ∑ i, (coeff j i : ZMod N) * x i

theorem progForm_indep {k N : ℕ} (j : Fin k) (f : ZMod N → ℝ) :
    IndepOf j (fun x => f (progForm j x)) := by
  intro x y h
  apply congrArg f
  apply sum_congr rfl
  intro i _
  by_cases hij : i = j
  · simp [hij,coeff_diag]
  · rw [h i hij]

private def row_lf (k q : ℕ) (s : Fin k × (Fin k → Bool)) (X : Bool × Fin k → ZMod q) :
    ZMod q :=
  ∑ i : Fin k, (coeff s.1 i : ZMod q) * X (s.2 i, i)

private def row_lfHom (k q : ℕ) (s : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q where
  toFun := row_lf k q s
  map_zero' := by simp [row_lf]
  map_add' X Y := by simp only [row_lf, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem row_lf_add (k q : ℕ) (s : Fin k × (Fin k → Bool))
    (X Y : Bool × Fin k → ZMod q) :
    row_lf k q s (X + Y) = row_lf k q s X + row_lf k q s Y :=
  (row_lfHom k q s).map_add X Y

private theorem row_lf_single (k q : ℕ) (s : Fin k × (Fin k → Bool)) (β : Bool) (i : Fin k)
    (c : ZMod q) :
    row_lf k q s (Pi.single (β, i) c) =
      if s.2 i = β then (coeff s.1 i : ZMod q) * c else 0 := by
  unfold row_lf
  rw [Finset.sum_eq_single i]
  · by_cases h : s.2 i = β
    · simp only [h, ↓reduceIte, Pi.single_eq_same]
    · simp only [h, ↓reduceIte]
      rw [Pi.single_eq_of_ne (fun h' => h (Prod.mk.inj h').1), mul_zero]
  · intro i' _ hi'
    rw [Pi.single_eq_of_ne (fun h' => hi' (Prod.mk.inj h').2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem row_lf_surj {k q : ℕ} (hq : q.Prime) (hkq : k < q) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) : Function.Surjective (row_lfHom k q s) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi⟩ := blk7_exists_other hk s.1
  intro u
  refine ⟨Pi.single (s.2 i, i) (u / (coeff s.1 i : ZMod q)), ?_⟩
  show row_lf k q s _ = u
  rw [row_lf_single]
  simp only [↓reduceIte]
  exact mul_div_cancel₀ u (coeff_nonzero hkq hi)

private def row_pairHom (k q : ℕ) (s s' : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q × ZMod q :=
  AddMonoidHom.prod (row_lfHom k q s) (row_lfHom k q s')

private theorem row_sep_zero {k q : ℕ} {s s' : Fin k × (Fin k → Bool)} {i : Fin k}
    (hi : s'.2 i ≠ s.2 i ∨ i = s'.1) (c : ZMod q) :
    row_lf k q s' (Pi.single (s.2 i, i) c) = 0 := by
  rw [row_lf_single]
  rcases hi with h | h
  · simp only [h, ↓reduceIte]
  · split_ifs
    · rw [h, coeff_diag,Int.cast_zero, zero_mul]
    · rfl

private theorem row_pair_surj {k q : ℕ} (hq : q.Prime) (hkq : k < q)
    {s s' : Fin k × (Fin k → Bool)} (hs : s.2 s.1 = false) (hs' : s'.2 s'.1 = false)
    (hne : s ≠ s') : Function.Surjective (row_pairHom k q s s') := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi, hi'⟩ := blk7_sep hs hs' hne
  obtain ⟨i2, hi2, hi2'⟩ := blk7_sep hs' hs (Ne.symm hne)
  rintro ⟨u, u'⟩
  refine ⟨Pi.single (s.2 i, i) (u / (coeff s.1 i : ZMod q)) +
    Pi.single (s'.2 i2, i2) (u' / (coeff s'.1 i2 : ZMod q)), ?_⟩
  show (row_lf k q s _, row_lf k q s' _) = (u, u')
  rw [row_lf_add, row_lf_add, row_sep_zero hi', row_sep_zero hi2', row_lf_single,
    row_lf_single]
  simp only [↓reduceIte, add_zero, zero_add]
  rw [mul_div_cancel₀ u (coeff_nonzero hkq hi), mul_div_cancel₀ u' (coeff_nonzero hkq hi2)]

private def row_lfZ (k : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) : ℤ :=
  ∑ i : Fin k, (coeff s.1 i : ℤ) * (Y (s.2 i, i) : ℤ)

private theorem row_lfZ_cast (k q : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) :
    ((row_lfZ k s Y : ℤ) : ZMod q) = row_lf k q s (fun x => (Y x : ZMod q)) := by
  unfold row_lfZ row_lf
  push_cast
  rfl

private theorem row_lfZ_abs_le (k L : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ)
    (hY : ∀ x, Y x < L) : |row_lfZ k s Y| ≤ ((k * k * L : ℕ) : ℤ) := by
  unfold row_lfZ
  calc |∑ i : Fin k, (coeff s.1 i : ℤ) * (Y (s.2 i, i) : ℤ)|
      ≤ ∑ i : Fin k, |(coeff s.1 i : ℤ) * (Y (s.2 i, i) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ((k * L : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h1 : |coeff s.1 i| ≤ (k : ℤ) := by
          unfold coeff
          rw [abs_le]
          split_ifs <;> omega
        have h2 : |((Y (s.2 i, i) : ℕ) : ℤ)| ≤ (L : ℤ) := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hY _).le
        calc |coeff s.1 i| * |((Y (s.2 i, i) : ℕ) : ℤ)|
            ≤ (k : ℤ) * (L : ℤ) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = ((k * L : ℕ) : ℤ) := by push_cast; ring
    _ = ((k * k * L : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

private theorem row_nu_expand {σ : Type*} [Fintype σ] [DecidableEq σ] (W R : ℕ) (b : σ → ℕ)
    (n : σ → ℕ) :
    ∏ s, selbergNu W R (b s) (n s) =
      selbergG W R ^ Fintype.card σ *
        ∑ f ∈ Fintype.piFinset (fun _ : σ => selbergSupp W R ×ˢ selbergSupp W R),
          (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) *
            (if ∀ s, (f s).1 ∣ W * n s + b s ∧ (f s).2 ∣ W * n s + b s then 1 else 0) := by
  have hsq : ∀ M : ℕ, selbergSum W R M ^ 2 =
      ∑ q ∈ selbergSupp W R ×ˢ selbergSupp W R,
        selbergLam W R q.1 * selbergLam W R q.2 * (if q.1 ∣ M ∧ q.2 ∣ M then 1 else 0) := by
    intro M
    rw [selbergSum, sq, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h1 : d ∣ M
    · simp only [h1, ↓reduceIte, true_and]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d' _
      by_cases h2 : d' ∣ M <;> simp [h2]
    · simp [h1]
  have h1 : ∀ s, selbergNu W R (b s) (n s) =
      selbergG W R * ∑ q ∈ selbergSupp W R ×ˢ selbergSupp W R,
        selbergLam W R q.1 * selbergLam W R q.2 *
          (if q.1 ∣ W * n s + b s ∧ q.2 ∣ W * n s + b s then 1 else 0) := by
    intro s
    rw [selbergNu, hsq]
  rw [Finset.prod_congr rfl (fun s _ => h1 s), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Finset.prod_univ_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, Finset.prod_boole]
  simp only [Finset.mem_univ, true_imp_iff]

private def row_cnt (k W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + row_lf k p s.1 z) + b s.1.1 = 0)).card : ℝ)

private def row_al (k W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  row_cnt k W b S v p A / (p : ℝ) ^ (2 * k)

private theorem row_cnt_eq (k W : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ)
    (p : ℕ) [NeZero p] (A : Finset ↥S) :
    row_cnt k W b S v p A = ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + row_lf k p s.1 z) + b s.1.1 = 0)).card : ℝ) := by
  unfold row_cnt
  simp only [NeZero.ne p, ↓reduceDIte]

private theorem row_al_vals (k W : ℕ) (b : Fin k → ℕ) (hk : 2 ≤ k) (S : Finset (Fin k × (Fin k → Bool)))
    (hS : ∀ s ∈ S, s.2 s.1 = false) (v : ↥S → ℕ) (p : ℕ) (hp : p.Prime) (hkp : k < p)
    (hpW : ¬ p ∣ W) :
    row_al k W b S v p ∅ = 1 ∧
    (∀ A : Finset ↥S, A.card = 1 → row_al k W b S v p A = 1 / p) ∧
    (∀ A : Finset ↥S, A.card = 2 → row_al k W b S v p A = 1 / p ^ 2) ∧
    (∀ A : Finset ↥S, 3 ≤ A.card →
      0 ≤ row_al k W b S v p A ∧ row_al k W b S v p A ≤ 1 / p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpt : ((p : ℝ)) ^ (2 * k) ≠ 0 := pow_ne_zero _ hp0
  have hW : (W : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpW
  set e : ↥S → ZMod p := fun s => -(b s.1.1 : ZMod p) / W - v s with he
  have hcond : ∀ (s : ↥S) (z : Bool × Fin k → ZMod p),
      ((W : ZMod p) * ((v s : ZMod p) + row_lf k p s.1 z) + b s.1.1 = 0) ↔
        row_lf k p s.1 z = e s := fun s z => blk7_lin_iff _ _ _ _ hW
  have h1 : ∀ s : ↥S, ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      row_lf k p s.1 z = e s)).card : ℝ) * p = (p : ℝ) ^ (2 * k) := by
    intro s
    have := blk7_fiber_card (row_lfHom k p s.1) (row_lf_surj hp hkp hk s.1) (e s)
    rw [ZMod.card, blk7_card_X] at this
    exact_mod_cast this
  have h2 : ∀ s s' : ↥S, s ≠ s' → ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      row_lf k p s.1 z = e s ∧ row_lf k p s'.1 z = e s')).card : ℝ) * p ^ 2 =
        (p : ℝ) ^ (2 * k) := by
    intro s s' hne
    have hne' : s.1 ≠ s'.1 := fun h => hne (Subtype.ext h)
    have := blk7_fiber_card (row_pairHom k p s.1 s'.1)
      (row_pair_surj hp hkp (hS _ s.2) (hS _ s'.2) hne') (e s, e s')
    rw [Fintype.card_prod, ZMod.card, blk7_card_X] at this
    have hf : (univ.filter (fun z : Bool × Fin k → ZMod p =>
        row_lf k p s.1 z = e s ∧ row_lf k p s'.1 z = e s')) =
        univ.filter (fun z => row_pairHom k p s.1 s'.1 z = (e s, e s')) := by
      apply Finset.filter_congr
      intro z _
      rw [Prod.ext_iff]
      rfl
    rw [hf]
    have : ((univ.filter (fun z => row_pairHom k p s.1 s'.1 z = (e s, e s'))).card : ℝ) *
        ((p : ℝ) * p) = (p : ℝ) ^ (2 * k) := by exact_mod_cast this
    rw [sq]
    exact this
  have hcnt : ∀ A : Finset ↥S, row_cnt k W b S v p A =
      ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
        row_lf k p s.1 z = e s)).card : ℝ) := by
    intro A
    rw [row_cnt_eq]
    congr 2
    apply Finset.filter_congr
    intro z _
    exact forall₂_congr (fun s _ => hcond s z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold row_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ (∅ : Finset ↥S),
        row_lf k p s.1 z = e s)) = univ := by
      apply Finset.filter_true_of_mem
      intro z _ s hs
      exact absurd hs (Finset.notMem_empty s)
    rw [this, Finset.card_univ, blk7_card_X]
    push_cast
    exact div_self hpt
  · intro A hA
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hA
    unfold row_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s' ∈ ({s} : Finset ↥S),
        row_lf k p s'.1 z = e s')) = univ.filter (fun z => row_lf k p s.1 z = e s) := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_singleton, forall_eq]
    rw [this, div_eq_iff hpt, ← h1 s]
    field_simp
  · intro A hA
    obtain ⟨s, s', hne, rfl⟩ := Finset.card_eq_two.mp hA
    unfold row_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ ({s, s'} : Finset ↥S),
        row_lf k p s''.1 z = e s'')) =
        univ.filter (fun z => row_lf k p s.1 z = e s ∧ row_lf k p s'.1 z = e s') := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [this, div_eq_iff hpt, ← h2 s s' hne]
    field_simp
  · intro A hA
    obtain ⟨s, hs, s', hs', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    unfold row_al
    rw [hcnt]
    refine ⟨by positivity, ?_⟩
    have hsub : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        row_lf k p s''.1 z = e s'')) ⊆
        univ.filter (fun z => row_lf k p s.1 z = e s ∧ row_lf k p s'.1 z = e s') := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz s hs, hz s' hs'⟩
    have hle := Finset.card_le_card hsub
    have hle' : ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        row_lf k p s''.1 z = e s'')).card : ℝ) ≤
        ((univ.filter (fun z => row_lf k p s.1 z = e s ∧ row_lf k p s'.1 z = e s')).card : ℝ) := by
      exact_mod_cast hle
    rw [div_le_iff₀ (by positivity)]
    have := h2 s s' hne
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    calc ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
          row_lf k p s''.1 z = e s'')).card : ℝ)
        ≤ ((univ.filter (fun z => row_lf k p s.1 z = e s ∧
            row_lf k p s'.1 z = e s')).card : ℝ) := hle'
      _ = (p : ℝ) ^ (2 * k) / p ^ 2 := by rw [eq_div_iff hp2.ne']; exact this
      _ = 1 / (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * k) := by ring

private theorem row_ind_conv (k W R : ℕ) (b : Fin k → ℕ) (S : Finset (Fin k × (Fin k → Bool)))
    (v : ↥S → ℕ) (n : ↥S → ℕ) (y : Bool × Fin k → ℕ)
    (hny : ∀ s, (n s : ℤ) = v s + row_lfZ k s.1 y)
    (f : ↥S → ℕ × ℕ) (hf : f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R)) :
    (if ∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1 then (1 : ℝ) else 0) =
      ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty),
        (if ∀ s ∈ blk7_Sp p f, (W : ZMod p) *
          ((v s : ZMod p) + row_lf k p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 then 1 else 0) := by
  rw [Finset.prod_boole]
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    exact Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have hloc : ∀ (p : ℕ) (s : ↥S), (W : ZMod p) *
      ((v s : ZMod p) + row_lf k p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 ↔
        p ∣ W * n s + b s.1.1 := by
    intro p s
    rw [← ZMod.natCast_eq_zero_iff]
    have e1 : ((n s : ℕ) : ZMod p) = (v s : ZMod p) + row_lf k p s.1 (fun i => (y i : ZMod p)) := by
      rw [← row_lfZ_cast, ← Int.cast_natCast, hny s]
      push_cast
      rfl
    push_cast
    rw [e1]
  have hiff : (∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1) ↔
      ∀ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), ∀ s ∈ blk7_Sp p f,
        (W : ZMod p) * ((v s : ZMod p) + row_lf k p s.1 (fun i => (y i : ZMod p))) + b s.1.1 = 0 := by
    constructor
    · intro h p hp s hs
      rw [hloc]
      have hpP := (Finset.mem_filter.mp hp).1
      have hpr := (blk7_mem_Pr.mp hpP).2.1
      simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rcases (Nat.Prime.dvd_lcm hpr).mp hs with h1 | h1
      · exact dvd_trans h1 (h s).1
      · exact dvd_trans h1 (h s).2
    · intro h s
      have key : ∀ q, q.Prime → q ∣ Nat.lcm (f s).1 (f s).2 → q ∣ W * n s + b s.1.1 := by
        intro q hq hql
        have hqP : q ∈ blk7_Pr W R := by
          rcases (Nat.Prime.dvd_lcm hq).mp hql with h1 | h1
          · exact blk7_cover W R _ (hfs s).1 q hq h1
          · exact blk7_cover W R _ (hfs s).2 q hq h1
        have hsq : s ∈ blk7_Sp q f := by
          simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hql
        have hq' : q ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty) :=
          Finset.mem_filter.mpr ⟨hqP, ⟨s, hsq⟩⟩
        exact (hloc q s).mp (h q hq' s hsq)
      constructor
      · exact blk7_sqf_dvd (blk7_supp_sq (hfs s).1)
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_left _ _)))
      · exact blk7_sqf_dvd (blk7_supp_sq (hfs s).2)
          (fun q hq hqd => key q hq (dvd_trans hqd (Nat.dvd_lcm_right _ _)))
  by_cases hc : ∀ s, (f s).1 ∣ W * n s + b s.1.1 ∧ (f s).2 ∣ W * n s + b s.1.1
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

private theorem row_good (k W R : ℕ) (b : Fin k → ℕ) (L : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ W)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false)
    (v : ↥S → ℕ) (n : ↥S → (Bool × Fin k → ℕ) → ℕ)
    (hn : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + row_lfZ k s.1 y) :
    |(∑ y ∈ blk7_box (Bool × Fin k) L, ∏ s : ↥S, selbergNu W R (b s.1.1) (n s y)) /
        (L : ℝ) ^ (2 * k) - 1| ≤
      (∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ S.card / (p : ℝ) ^ 2) - 1) +
        4 ^ k * (R : ℝ) ^ (5 * S.card) / L := by
  set box := blk7_box (Bool × Fin k) L with hbox
  set G := selbergG W R with hG
  set supp := selbergSupp W R with hsupp
  set Pr := blk7_Pr W R with hPrdef
  set m := S.card with hm
  have hmσ : Fintype.card ↥S = m := Fintype.card_coe S
  have hPr : ∀ p ∈ Pr, p.Prime := fun p hp => (blk7_mem_Pr.mp hp).2.1
  have hPrk : ∀ p ∈ Pr, k < p := by
    intro p hp
    by_contra h
    exact (blk7_mem_Pr.mp hp).2.2 (hW p (hPr p hp) (by omega))
  set α := row_al k W b S v with hα
  set PI := Fintype.piFinset (fun _ : ↥S => supp ×ˢ supp) with hPI
  set wt : (↥S → ℕ × ℕ) → ℝ := fun f => ∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2
    with hwt
  set cf : (↥S → ℕ × ℕ) → (p : ℕ) → (Bool × Fin k → ZMod p) → ℝ := fun f p z =>
    if ∀ s ∈ blk7_Sp p f, (W : ZMod p) * ((v s : ZMod p) + row_lf k p s.1 z) + b s.1.1 = 0
      then 1 else 0 with hcf
  set Pf : (↥S → ℕ × ℕ) → Finset ℕ := fun f => Pr.filter (fun p => (blk7_Sp p f).Nonempty)
    with hPf
  set Bf : (↥S → ℕ × ℕ) → ℝ := fun f =>
    (∑ y ∈ box, ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p))) / (L : ℝ) ^ (2 * k) with hBf
  
  have hexp : ∀ y ∈ box, ∏ s : ↥S, selbergNu W R (b s.1.1) (n s y) =
      G ^ m * ∑ f ∈ PI, wt f * ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p)) := by
    intro y hy
    rw [row_nu_expand W R (fun s : ↥S => b s.1.1) (fun s => n s y), hmσ]
    congr 1
    apply Finset.sum_congr rfl
    intro f hf
    congr 1
    exact row_ind_conv k W R b S v (fun s => n s y) y (fun s => hn s y hy) f hf
  have hsum : (∑ y ∈ box, ∏ s : ↥S, selbergNu W R (b s.1.1) (n s y)) / (L : ℝ) ^ (2 * k) =
      G ^ m * ∑ f ∈ PI, wt f * Bf f := by
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc,
      Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [hBf]
    dsimp only
    rw [← Finset.mul_sum, mul_div_assoc]
  
  have hbox1 : ∀ f ∈ PI, |Bf f - ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤
      4 ^ k * (R : ℝ) ^ (2 * m) / L := by
    intro f hf
    have hc : ∀ p z, 0 ≤ cf f p z ∧ cf f p z ≤ 1 := by
      intro p z
      rw [hcf]
      dsimp only
      split_ifs <;> norm_num
    have hPfP : ∀ p ∈ Pf f, p.Prime := fun p hp => hPr p (Finset.mem_filter.mp hp).1
    have hS' : ∀ p ∈ Pf f, ∀ [NeZero p], ∑ z : Bool × Fin k → ZMod p, cf f p z =
        row_cnt k W b S v p (blk7_Sp p f) := by
      intro p _ _
      rw [row_cnt_eq, hcf]
      dsimp only
      rw [Finset.sum_boole]
    have h := blk7_box_crt L hL (Pf f) hPfP (cf f) hc
      (fun p => row_cnt k W b S v p (blk7_Sp p f)) hS'
    rw [blk7_card_idx] at h
    have hprod : ∏ p ∈ Pf f, row_cnt k W b S v p (blk7_Sp p f) / (p : ℝ) ^ (2 * k) =
        ∏ p ∈ Pr, α p (blk7_Sp p f) := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hpn
      have hemp : blk7_Sp p f = ∅ := by
        by_contra hne
        exact hpn (Finset.mem_filter.mpr ⟨hp, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      rw [hemp]
      exact (row_al_vals k W b hk S hS v p (hPr p hp) (hPrk p hp)
        (blk7_mem_Pr.mp hp).2.2).1
    rw [hprod] at h
    have hD := blk7_D_le W R S f hf
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h4] at h
    refine h.trans ?_
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_div_iff_of_pos_right hL0]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  
  have hvals := fun p hp => row_al_vals k W b hk S hS v p (hPr p hp) (hPrk p hp)
    (blk7_mem_Pr.mp hp).2.2
  have hcoll := blk7_collision (σ := ↥S) W R hR Pr hPr (blk7_cover W R) α
    (fun p hp => (hvals p hp).1) (fun p hp => (hvals p hp).2.1)
    (fun p hp => (hvals p hp).2.2.1) (fun p hp => (hvals p hp).2.2.2)
  rw [hmσ] at hcoll
  
  have hwt1 : ∀ f, |wt f| ≤ 1 := by
    intro f
    rw [hwt]
    dsimp only
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun s _ => abs_nonneg _)
    intro s _
    rw [abs_mul]
    have h1 := abs_selbergLam_le_one W R (f s).1
    have h2 := abs_selbergLam_le_one W R (f s).2
    nlinarith [abs_nonneg (selbergLam W R (f s).1), abs_nonneg (selbergLam W R (f s).2)]
  have hG0 : 0 ≤ G := selbergG_nonneg W R
  have hGR : G ≤ R := blk7_G_le W R
  have hcardPI : (PI.card : ℝ) ≤ (R : ℝ) ^ (2 * m) := by
    rw [hPI, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hmσ,
      Finset.card_product]
    have h1 := blk7_card_supp W R
    have h2 : supp.card * supp.card ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h1
    have h3 : (supp.card * supp.card) ^ m ≤ (R ^ 2) ^ m := Nat.pow_le_pow_left h2 m
    rw [← pow_mul] at h3
    exact_mod_cast h3
  have herr : |G ^ m * ∑ f ∈ PI, wt f * Bf f - G ^ m * ∑ f ∈ PI, wt f *
      ∏ p ∈ Pr, α p (blk7_Sp p f)| ≤ 4 ^ k * (R : ℝ) ^ (5 * m) / L := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (pow_nonneg hG0 m)]
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    calc G ^ m * |∑ f ∈ PI, (wt f * Bf f - wt f * ∏ p ∈ Pr, α p (blk7_Sp p f))|
        ≤ G ^ m * ∑ f ∈ PI, |wt f * Bf f - wt f * ∏ p ∈ Pr, α p (blk7_Sp p f)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hG0 m)
      _ ≤ G ^ m * ∑ _f ∈ PI, 4 ^ k * (R : ℝ) ^ (2 * m) / L := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hG0 m)
          apply Finset.sum_le_sum
          intro f hf
          rw [← mul_sub, abs_mul]
          calc |wt f| * |Bf f - ∏ p ∈ Pr, α p (blk7_Sp p f)|
              ≤ 1 * (4 ^ k * (R : ℝ) ^ (2 * m) / L) :=
                mul_le_mul (hwt1 f) (hbox1 f hf) (abs_nonneg _) zero_le_one
            _ = 4 ^ k * (R : ℝ) ^ (2 * m) / L := one_mul _
      _ = G ^ m * (PI.card : ℝ) * (4 ^ k * (R : ℝ) ^ (2 * m) / L) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (R : ℝ) ^ m * (R : ℝ) ^ (2 * m) * (4 ^ k * (R : ℝ) ^ (2 * m) / L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ hG0 hGR m) hcardPI (by positivity) (by positivity)
      _ = 4 ^ k * (R : ℝ) ^ (5 * m) / L := by
          rw [show 5 * m = m + 2 * m + 2 * m by ring, pow_add, pow_add]
          ring
  rw [hsum]
  have e : G ^ m * ∑ f ∈ PI, wt f * Bf f - 1 =
      (G ^ m * ∑ f ∈ PI, wt f * Bf f - G ^ m * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f)) +
      (G ^ m * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f) - 1) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hcoll' : |G ^ m * ∑ f ∈ PI, wt f * ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 := hcoll
  linarith [herr, hcoll']

private theorem row_bad_one (k N C : ℕ) [NeZero N] (hN : N.Prime) (hkN : k < N) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) :
    ((univ.filter (fun A : Bool × Fin k → ZMod N =>
        (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C)).card : ℝ) * N ≤
      2 * C * (N : ℝ) ^ (2 * k) := by
  set P : ZMod N → Prop := fun u => u.val < C ∨ N ≤ u.val + C with hP
  have hfib : ∀ u, (univ.filter (fun A => row_lfHom k N s A = u)).card * N = N ^ (2 * k) := by
    intro u
    have := blk7_fiber_card (row_lfHom k N s) (row_lf_surj hN hkN hk s) u
    rw [ZMod.card, blk7_card_X] at this
    exact this
  have h1 : (univ.filter (fun A => P (row_lf k N s A))).card =
      ∑ u ∈ univ.filter P, (univ.filter (fun A => row_lfHom k N s A = u)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := row_lf k N s) (t := univ.filter P)]
    · apply Finset.sum_congr rfl
      intro u hu
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        refine ⟨?_, h⟩
        have hu' := (Finset.mem_filter.mp hu).2
        have h' : row_lf k N s A = u := h
        rw [h']
        exact hu'
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA ⊢
      exact hA
  have h2 : (univ.filter P).card ≤ 2 * C := by
    calc (univ.filter P).card ≤ (range C ∪ Finset.Ico (N - C) N).card := by
          apply Finset.card_le_card_of_injOn (fun u : ZMod N => u.val)
          · intro u hu
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hP]
              at hu
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union,
              Set.mem_Iio, Set.mem_Ico]
            have := ZMod.val_lt u
            omega
          · intro u _ u' _ h
            exact ZMod.val_injective N h
      _ ≤ (range C).card + (Finset.Ico (N - C) N).card := Finset.card_union_le _ _
      _ ≤ 2 * C := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h3 : (univ.filter (fun A => P (row_lf k N s A))).card * N =
      (univ.filter P).card * N ^ (2 * k) := by
    rw [h1, Finset.sum_mul, Finset.sum_congr rfl (fun u _ => hfib u), Finset.sum_const,
      smul_eq_mul]
  have h4 : (univ.filter (fun A => P (row_lf k N s A))).card * N ≤ 2 * C * N ^ (2 * k) := by
    rw [h3]
    exact Nat.mul_le_mul_right _ h2
  exact_mod_cast h4

private theorem row_bridge (k N : ℕ) [NeZero N] (S : Finset (Fin k × (Fin k → Bool)))
    (ν : Fin k → ZMod N → ℝ) :
    ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, ∏ s ∈ S, ν s.1 (progForm s.1 (selPt s.2 x0 x1)) =
      ∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, ν s.1 (row_lf k N s X) := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin k → ZMod N) × (Fin k → ZMod N) ≃ (Bool × Fin k → ZMod N) :=
    { toFun := fun x bi => cond bi.1 (x.2 bi.2) (x.1 bi.2)
      invFun := fun X => (fun i => X (false, i), fun i => X (true, i))
      left_inv := fun x => rfl
      right_inv := fun X => by
        funext bi
        obtain ⟨b, i⟩ := bi
        cases b <;> rfl }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

private theorem row_avg (k w N : ℕ) (b : Fin k → ℕ) [NeZero N] (hN : N.Prime) (hk : 2 ≤ k) (hkN : k < N)
    (hR : 1 ≤ gtR k N) (L : ℕ) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ gtW w)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false) :
    |(∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, gtNu k w N (b s.1) (row_lf k N s X)) /
        (N : ℝ) ^ (2 * k) - 1| ≤
      ((∏ p ∈ blk7_Pr (gtW w) (gtR k N), (1 + (36 : ℝ) ^ S.card / (p : ℝ) ^ 2) - 1) +
        4 ^ k * ((gtR k N : ℕ) : ℝ) ^ (5 * S.card) / L) +
      (((gtR k N : ℕ) : ℝ) ^ (3 * S.card) + 1) * ((S.card : ℝ) * (2 * (k * k * L : ℕ))) /
        N := by
  set W := gtW w with hWdef
  set R := gtR k N with hRdef
  set m := S.card with hm
  set box := blk7_box (Bool × Fin k) L with hbox
  set ε₁ := (∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1) +
    4 ^ k * (R : ℝ) ^ (5 * m) / L with hε₁
  set B := (R : ℝ) ^ (3 * m) + 1 with hB
  set C := k * k * L with hC
  set g : (Bool × Fin k → ZMod N) → ℝ := fun X => ∏ s : ↥S, gtNu k w N (b s.1.1) (row_lf k N s.1 X)
    with hg
  have hgX : ∀ X, ∏ s ∈ S, gtNu k w N (b s.1) (row_lf k N s X) = g X := fun X => by
    rw [hg]
    exact (Finset.prod_coe_sort S (fun s => gtNu k w N (b s.1) (row_lf k N s X))).symm
  rw [Finset.sum_congr rfl (fun X _ => hgX X)]
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hLt : (0 : ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  have hNt : (0 : ℝ) < (N : ℝ) ^ (2 * k) := by positivity
  set a : (Bool × Fin k → ZMod N) → ℝ := fun A =>
    (∑ y ∈ box, g (A + fun i => (y i : ZMod N))) / (L : ℝ) ^ (2 * k) with ha
  have htr := blk7_translate N L g
  rw [blk7_card_idx] at htr
  have hsumg : ∑ X, g X = ∑ A, a A := by
    rw [ha]
    dsimp only
    rw [← Finset.sum_div, ← htr]
    field_simp
  have hcardA : ((Finset.univ : Finset (Bool × Fin k → ZMod N)).card : ℝ) =
      (N : ℝ) ^ (2 * k) := by
    rw [Finset.card_univ, blk7_card_X]
    push_cast
    rfl
  have hmain : (∑ X, g X) / (N : ℝ) ^ (2 * k) - 1 =
      (∑ A, (a A - 1)) / (N : ℝ) ^ (2 * k) := by
    rw [hsumg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcardA]
    field_simp
  rw [hmain]
  
  have hg0 : ∀ X, 0 ≤ g X := fun X => Finset.prod_nonneg (fun s _ => selbergNu_nonneg _ _ _ _)
  have hgR : ∀ X, g X ≤ (R : ℝ) ^ (3 * m) := by
    intro X
    calc g X ≤ ∏ _s : ↥S, (R : ℝ) ^ 3 :=
          Finset.prod_le_prod₀ (fun s _ => selbergNu_nonneg _ _ _ _)
            (fun s _ => blk7_nu_le _ _ _ _)
      _ = (R : ℝ) ^ (3 * m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul]
  have ha0 : ∀ A, 0 ≤ a A := fun A => div_nonneg (Finset.sum_nonneg (fun y _ => hg0 _)) hLt.le
  have haR : ∀ A, a A ≤ (R : ℝ) ^ (3 * m) := by
    intro A
    rw [ha]
    dsimp only
    rw [div_le_iff₀ hLt]
    calc ∑ y ∈ box, g (A + fun i => (y i : ZMod N)) ≤ ∑ _y ∈ box, (R : ℝ) ^ (3 * m) :=
          Finset.sum_le_sum (fun y _ => hgR _)
      _ = (R : ℝ) ^ (3 * m) * (L : ℝ) ^ (2 * k) := by
          rw [Finset.sum_const, hbox, blk7_box_card, blk7_card_idx, nsmul_eq_mul]
          push_cast
          ring
  
  set good : (Bool × Fin k → ZMod N) → Prop := fun A =>
    ∀ s : ↥S, C ≤ (row_lf k N s.1 A).val ∧ (row_lf k N s.1 A).val + C < N with hgood
  have hε0 : 0 ≤ ε₁ := by
    have h1 : 1 ≤ ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
      calc (1 : ℝ) = ∏ _p ∈ blk7_Pr W R, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
            apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
            intro p _
            have : (0 : ℝ) ≤ (36 : ℝ) ^ m / (p : ℝ) ^ 2 := by positivity
            linarith
    have h2 : (0 : ℝ) ≤ 4 ^ k * (R : ℝ) ^ (5 * m) / L := by positivity
    rw [hε₁]
    linarith
  have hgoodA : ∀ A, good A → |a A - 1| ≤ ε₁ := by
    intro A hA
    set v : ↥S → ℕ := fun s => (row_lf k N s.1 A).val with hv
    set n : ↥S → (Bool × Fin k → ℕ) → ℕ := fun s y =>
      (row_lf k N s.1 (A + fun i => (y i : ZMod N))).val with hn
    have hnv : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + row_lfZ k s.1 y := by
      intro s y hy
      have hY := blk7_mem_box.mp hy
      have habs := row_lfZ_abs_le k L s.1 y hY
      rw [abs_le] at habs
      obtain ⟨hA1, hA2⟩ := hA s
      have e1 : row_lf k N s.1 (A + fun i => (y i : ZMod N)) =
          row_lf k N s.1 A + ((row_lfZ k s.1 y : ℤ) : ZMod N) := by
        rw [row_lf_add, row_lfZ_cast]
      rw [hn, hv]
      dsimp only
      rw [e1]
      apply blk7_val_add
      · have : ((C : ℕ) : ℤ) ≤ ((row_lf k N s.1 A).val : ℤ) := by exact_mod_cast hA1
        rw [hC] at this
        linarith
      · have : ((row_lf k N s.1 A).val : ℤ) + ((C : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hA2
        rw [hC] at this
        linarith
    have := row_good k W R b L hk hR hL hW S hS v n hnv
    exact this
  have hall : ∀ A, |a A - 1| ≤ ε₁ + (if good A then 0 else B) := by
    intro A
    by_cases hA : good A
    · rw [ite_eq_left hA, add_zero]
      exact hgoodA A hA
    · rw [ite_eq_right hA]
      have h1 := ha0 A
      have h2 := haR A
      rw [abs_le]
      constructor <;> linarith
  
  have hbad : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N ≤
      (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
    have hsub : univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A) ⊆
        S.biUnion (fun s => univ.filter (fun A : Bool × Fin k → ZMod N =>
          (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C)) := by
      intro A hA
      rw [Finset.mem_filter] at hA
      rw [hgood] at hA
      obtain ⟨s, hs⟩ := not_forall.mp hA.2
      rw [Finset.mem_biUnion]
      refine ⟨s.1, s.2, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hc
      apply hs
      constructor <;> omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := S) (t := fun s => univ.filter
      (fun A : Bool × Fin k → ZMod N =>
        (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C))
    have h3 : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) ≤
        ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    calc ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N
        ≤ (∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C)).card : ℝ)) * N :=
          mul_le_mul_of_nonneg_right h3 hNpos.le
      _ = ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (row_lf k N s A).val < C ∨ N ≤ (row_lf k N s A).val + C)).card : ℝ) * N :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ S, 2 * (C : ℝ) * (N : ℝ) ^ (2 * k) := by
          apply Finset.sum_le_sum
          intro s _
          exact row_bad_one k N C hN hkN hk s
      _ = (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  
  have hsumabs : |∑ A, (a A - 1)| ≤ ∑ A : Bool × Fin k → ZMod N, (ε₁ + (if good A then 0 else B)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun A _ => hall A))
  have hsplit : ∑ A : Bool × Fin k → ZMod N, (ε₁ + (if good A then 0 else B)) =
      (N : ℝ) ^ (2 * k) * ε₁ +
        B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardA]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not univ good]
    rw [Finset.sum_congr rfl (fun A hA => ite_eq_left (Finset.mem_filter.mp hA).2),
      Finset.sum_congr rfl (fun A hA => ite_eq_right (Finset.mem_filter.mp hA).2),
      Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [abs_div, abs_of_pos hNt, div_le_iff₀ hNt]
  have hB0 : 0 ≤ B := by positivity
  have key : B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) ≤
      B * ((m : ℝ) * (2 * (C : ℝ))) / N * (N : ℝ) ^ (2 * k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hNpos, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB0
    calc ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N
        ≤ (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := hbad
      _ = (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := rfl
  have hCcast : ((C : ℕ) : ℝ) = ((k * k * L : ℕ) : ℝ) := rfl
  calc |∑ A, (a A - 1)| ≤ (N : ℝ) ^ (2 * k) * ε₁ +
        B * ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) := by
        rw [← hsplit]
        exact hsumabs
    _ ≤ (N : ℝ) ^ (2 * k) * ε₁ + B * ((m : ℝ) * (2 * (C : ℝ))) / N * (N : ℝ) ^ (2 * k) := by
        linarith [key]
    _ = (ε₁ + B * ((m : ℝ) * (2 * ((k * k * L : ℕ) : ℝ))) / N) * (N : ℝ) ^ (2 * k) := by
        rw [hCcast]
        ring

theorem progressions_with_step_linear_forms (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ b : Fin k → ℕ, HLinearForms k N (fun j x => gtNu k w N (b j) (progForm j x)) η := by
  have hk2 : 2 ≤ k := by omega
  set M : ℕ := k * 2 ^ k with hM
  have hM1 : 1 ≤ M := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc 1 ≤ k * 1 := by omega
      _ ≤ k * 2 ^ k := Nat.mul_le_mul_left k this
  set K₀ : ℝ := (36 : ℝ) ^ M with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨⌈16 * K₀ / η⌉₊ + ⌈2 * K₀⌉₊ + k + 4, fun w hw => ?_⟩
  set R₀ : ℕ := ⌈(4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η⌉₊ + 1 with hR₀
  refine ⟨R₀ ^ gtExpo k + k + 1, fun N _ hN hN₀ b => ?_⟩
  refine ⟨fun j x => selbergNu_nonneg _ _ _ _, fun j => progForm_indep j _, fun S hS => ?_⟩
  have hwk : k ≤ w := by omega
  have hw4 : 4 ≤ w := by omega
  have hw16 : 16 * K₀ / η ≤ (w : ℝ) := by
    have h1 := Nat.le_ceil (16 * K₀ / η)
    have h2 : ((⌈16 * K₀ / η⌉₊ : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
    linarith
  have hw2 : 2 * K₀ ≤ (w : ℝ) := by
    have h1 := Nat.le_ceil (2 * K₀)
    have h2 : ((⌈2 * K₀⌉₊ : ℕ) : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega)
    linarith
  set W := gtW w with hWdef
  set R := gtR k N with hRdef
  set m := S.card with hmdef
  have hmM : m ≤ M := by
    have := Finset.card_le_univ S
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
  have hRge : R₀ ≤ R := blk7_R_ge k N R₀ (by omega) (by omega)
  have hR1 : 1 ≤ R := le_trans (by omega) hRge
  have hRN : R ^ (16 * M) ≤ N := by
    have := blk7_R_pow_le k N (by omega)
    have he : gtExpo k = 16 * M := by
      unfold gtExpo
      rw [hM]
      ring
    rwa [he] at this
  have hkN : k < N := by omega
  have hW : ∀ p, p.Prime → p ≤ k → p ∣ W := fun p hp hpk =>
    (TZPS.prime_dvd_primorial_iff hp).mpr (by omega)
  set L : ℕ := R ^ (6 * M) with hL
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  rw [row_bridge k N S (fun j => gtNu k w N (b j))]
  refine (row_avg k w N b hN hk2 hkN hR1 L hL1 hW S hS).trans ?_
  
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < (R : ℝ) := by linarith
  have hR₀r : (4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η < (R : ℝ) := by
    have h1 := Nat.le_ceil ((4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2) / η)
    have h2 : ((R₀ : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRge
    rw [hR₀] at h2
    push_cast at h2
    linarith
  have hRη : 4 * 4 ^ k + 16 * (M : ℝ) * (k : ℝ) ^ 2 < η * R := by
    rw [div_lt_iff₀ hη] at hR₀r
    linarith
  
  have hn1 : ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 ≤ η / 4 := by
    have hsub : blk7_Pr W R ⊆ (Finset.Ioc w R).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpR, hpp, hpW⟩ := blk7_mem_Pr.mp hp
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, hpR⟩, hpp⟩
      by_contra h
      exact hpW ((TZPS.prime_dvd_primorial_iff hpp).mpr (by omega))
    have h36 : (36 : ℝ) ^ m ≤ K₀ := pow_le_pow_right₀ (by norm_num) hmM
    have hmono : ∏ p ∈ blk7_Pr W R, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) ≤
        ∏ p ∈ blk7_Pr W R, (1 + K₀ / (p : ℝ) ^ 2) := by
      apply Finset.prod_le_prod₀
      · intro p _
        positivity
      · intro p _
        have : (36 : ℝ) ^ m / (p : ℝ) ^ 2 ≤ K₀ / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h36 (by positivity)
        linarith
    have he := blk7_euler w R hw4 K₀ hK₀0 hw2 (blk7_Pr W R) hsub
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
    have h4 : 4 * K₀ / w ≤ η / 4 := by
      rw [div_le_div_iff₀ hw0 (by norm_num)]
      rw [div_le_iff₀ hη] at hw16
      linarith
    linarith
  
  have hn2 : 4 ^ k * (R : ℝ) ^ (5 * m) / L ≤ η / 4 := by
    have hLr : (L : ℝ) = (R : ℝ) ^ (6 * M) := by rw [hL]; push_cast; rfl
    have hpow : (R : ℝ) ^ (5 * m) * R ≤ (R : ℝ) ^ (6 * M) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hRr (by omega)
    have hLpos : (0 : ℝ) < (L : ℝ) := by rw [hLr]; positivity
    rw [div_le_iff₀ hLpos, hLr]
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have hM0 : (0 : ℝ) ≤ 16 * (M : ℝ) * (k : ℝ) ^ 2 := by positivity
    have hR6 : (0 : ℝ) < (R : ℝ) ^ (6 * M) := by positivity
    calc 4 ^ k * (R : ℝ) ^ (5 * m) = 4 ^ k * ((R : ℝ) ^ (5 * m) * R) / R := by
          field_simp
      _ ≤ 4 ^ k * (R : ℝ) ^ (6 * M) / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hpow h4k.le
      _ ≤ η / 4 * (R : ℝ) ^ (6 * M) := by
          rw [div_le_iff₀ hR0]
          nlinarith
  
  have hn3 : ((R : ℝ) ^ (3 * m) + 1) * ((m : ℝ) * (2 * ((k * k * L : ℕ) : ℝ))) / N ≤
      η / 4 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.pos
    have hNR : (R : ℝ) ^ (16 * M) ≤ N := by exact_mod_cast hRN
    have hLr : ((k * k * L : ℕ) : ℝ) = (k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M) := by
      rw [hL]
      push_cast
      ring
    have hmr : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have h3m : (R : ℝ) ^ (3 * m) + 1 ≤ 2 * (R : ℝ) ^ (3 * M) := by
      have h1 : (R : ℝ) ^ (3 * m) ≤ (R : ℝ) ^ (3 * M) := pow_le_pow_right₀ hRr (by omega)
      have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * M) := one_le_pow₀ hRr
      linarith
    have hpow : (R : ℝ) ^ (3 * M) * (R : ℝ) ^ (6 * M) * R ≤ (R : ℝ) ^ (16 * M) := by
      rw [← pow_add, ← pow_succ]
      exact pow_le_pow_right₀ hRr (by omega)
    rw [div_le_iff₀ hNpos, hLr]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have hR3 : (0 : ℝ) ≤ (R : ℝ) ^ (3 * M) := by positivity
    have hR6 : (0 : ℝ) ≤ (R : ℝ) ^ (6 * M) := by positivity
    calc ((R : ℝ) ^ (3 * m) + 1) * ((m : ℝ) * (2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M))))
        ≤ (2 * (R : ℝ) ^ (3 * M)) * ((M : ℝ) * (2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ (6 * M)))) := by
          apply mul_le_mul h3m _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = 4 * (M : ℝ) * (k : ℝ) ^ 2 * ((R : ℝ) ^ (3 * M) * (R : ℝ) ^ (6 * M) * R) / R := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hR0.ne']
          ring
      _ ≤ 4 * (M : ℝ) * (k : ℝ) ^ 2 * (R : ℝ) ^ (16 * M) / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 4 * (M : ℝ) * (k : ℝ) ^ 2 * N / R := by
          apply div_le_div_of_nonneg_right _ hR0.le
          exact mul_le_mul_of_nonneg_left hNR (by positivity)
      _ ≤ η / 4 * N := by
          rw [div_le_iff₀ hR0]
          have h4k : (0 : ℝ) ≤ 4 * 4 ^ k := by positivity
          nlinarith
  linarith

end
end PrimeHalfGap.Dispersion.RowForms
end
