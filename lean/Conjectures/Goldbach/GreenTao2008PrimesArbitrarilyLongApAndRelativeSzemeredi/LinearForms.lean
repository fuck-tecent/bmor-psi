import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

namespace GreenTao
noncomputable section
open Finset BigOperators

/-! ### blk7, part A: the forms in one variable `X : Bool × Fin k → ZMod q`, fibre counts -/

/-- The form attached to `s = (j, ω)`; coordinate `i` is read at `(ω i, i)`. -/
private def blk7_lf (k q : ℕ) (s : Fin k × (Fin k → Bool)) (X : Bool × Fin k → ZMod q) :
    ZMod q :=
  ∑ i : Fin k, (((s.1 : ℕ) : ZMod q) - ((i : ℕ) : ZMod q)) * X (s.2 i, i)

private def blk7_lfHom (k q : ℕ) (s : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q where
  toFun := blk7_lf k q s
  map_zero' := by simp [blk7_lf]
  map_add' X Y := by simp only [blk7_lf, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem blk7_lf_add (k q : ℕ) (s : Fin k × (Fin k → Bool))
    (X Y : Bool × Fin k → ZMod q) :
    blk7_lf k q s (X + Y) = blk7_lf k q s X + blk7_lf k q s Y :=
  (blk7_lfHom k q s).map_add X Y

private theorem blk7_lf_single (k q : ℕ) (s : Fin k × (Fin k → Bool)) (β : Bool) (i : Fin k)
    (c : ZMod q) :
    blk7_lf k q s (Pi.single (β, i) c) =
      if s.2 i = β then (((s.1 : ℕ) : ZMod q) - ((i : ℕ) : ZMod q)) * c else 0 := by
  unfold blk7_lf
  rw [Finset.sum_eq_single i]
  · by_cases h : s.2 i = β
    · simp only [h, ↓reduceIte, Pi.single_eq_same]
    · simp only [h, ↓reduceIte]
      rw [Pi.single_eq_of_ne (fun h' => h (Prod.mk.inj h').1), mul_zero]
  · intro i' _ hi'
    rw [Pi.single_eq_of_ne (fun h' => hi' (Prod.mk.inj h').2), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

private theorem blk7_coef_ne {k q : ℕ} (hkq : k < q) {j i : Fin k} (hji : i ≠ j) :
    (((j : ℕ) : ZMod q) - ((i : ℕ) : ZMod q)) ≠ 0 := by
  intro h
  apply hji
  have h1 : ((j : ℕ) : ZMod q) = ((i : ℕ) : ZMod q) := sub_eq_zero.mp h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1
  exact Fin.ext h1.symm

private theorem blk7_exists_other {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : ∃ i : Fin k, i ≠ j := by
  by_cases h : (j : ℕ) = 0
  · refine ⟨⟨1, by omega⟩, fun h' => ?_⟩
    have := congrArg Fin.val h'
    simp only at this
    omega
  · refine ⟨⟨0, by omega⟩, fun h' => ?_⟩
    have := congrArg Fin.val h'
    simp only at this
    omega

/-- Every fibre of a surjective additive map of finite groups has the same size. -/
private theorem blk7_fiber_card {V U : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup U]
    [Fintype U] [DecidableEq U] (φ : V →+ U) (hφ : Function.Surjective φ) (u : U) :
    (univ.filter (fun v => φ v = u)).card * Fintype.card U = Fintype.card V := by
  have h1 : ∀ u' : U, (univ.filter (fun v => φ v = u')).card =
      (univ.filter (fun v => φ v = u)).card :=
    fun u' => AddMonoidHom.card_fiber_eq_of_mem_range φ (hφ u') (hφ u)
  have h2 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := (univ : Finset V))
    (t := (univ : Finset U)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [Finset.card_univ] at h2
  rw [h2, Finset.sum_congr rfl (fun u' _ => h1 u'), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

private theorem blk7_lf_surj {k q : ℕ} (hq : q.Prime) (hkq : k < q) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) : Function.Surjective (blk7_lfHom k q s) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi⟩ := blk7_exists_other hk s.1
  intro u
  refine ⟨Pi.single (s.2 i, i) (u / (((s.1 : ℕ) : ZMod q) - ((i : ℕ) : ZMod q))), ?_⟩
  show blk7_lf k q s _ = u
  rw [blk7_lf_single]
  simp only [↓reduceIte]
  exact mul_div_cancel₀ u (blk7_coef_ne hkq hi)

/-- Two distinct normalised forms are separated by a coordinate. -/
private theorem blk7_sep {k : ℕ} {s s' : Fin k × (Fin k → Bool)} (hs : s.2 s.1 = false)
    (hs' : s'.2 s'.1 = false) (hne : s ≠ s') :
    ∃ i : Fin k, i ≠ s.1 ∧ (s'.2 i ≠ s.2 i ∨ i = s'.1) := by
  by_cases hj : s.1 = s'.1
  · have hω : s.2 ≠ s'.2 := fun h => hne (Prod.ext hj h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hω
    refine ⟨i, fun h => hi (by rw [h, hs, hj, hs']), Or.inl (Ne.symm hi)⟩
  · exact ⟨s'.1, Ne.symm hj, Or.inr rfl⟩

private def blk7_pairHom (k q : ℕ) (s s' : Fin k × (Fin k → Bool)) :
    (Bool × Fin k → ZMod q) →+ ZMod q × ZMod q :=
  AddMonoidHom.prod (blk7_lfHom k q s) (blk7_lfHom k q s')

/-- Testing `s'` on the vector that separates it from `s`. -/
private theorem blk7_sep_zero {k q : ℕ} {s s' : Fin k × (Fin k → Bool)} {i : Fin k}
    (hi : s'.2 i ≠ s.2 i ∨ i = s'.1) (c : ZMod q) :
    blk7_lf k q s' (Pi.single (s.2 i, i) c) = 0 := by
  rw [blk7_lf_single]
  rcases hi with h | h
  · simp only [h, ↓reduceIte]
  · split_ifs
    · rw [h, sub_self, zero_mul]
    · rfl

private theorem blk7_pair_surj {k q : ℕ} (hq : q.Prime) (hkq : k < q)
    {s s' : Fin k × (Fin k → Bool)} (hs : s.2 s.1 = false) (hs' : s'.2 s'.1 = false)
    (hne : s ≠ s') : Function.Surjective (blk7_pairHom k q s s') := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨i, hi, hi'⟩ := blk7_sep hs hs' hne
  obtain ⟨i2, hi2, hi2'⟩ := blk7_sep hs' hs (Ne.symm hne)
  rintro ⟨u, u'⟩
  refine ⟨Pi.single (s.2 i, i) (u / (((s.1 : ℕ) : ZMod q) - ((i : ℕ) : ZMod q))) +
    Pi.single (s'.2 i2, i2) (u' / (((s'.1 : ℕ) : ZMod q) - ((i2 : ℕ) : ZMod q))), ?_⟩
  show (blk7_lf k q s _, blk7_lf k q s' _) = (u, u')
  rw [blk7_lf_add, blk7_lf_add, blk7_sep_zero hi', blk7_sep_zero hi2', blk7_lf_single,
    blk7_lf_single]
  simp only [↓reduceIte, add_zero, zero_add]
  rw [mul_div_cancel₀ u (blk7_coef_ne hkq hi), mul_div_cancel₀ u' (blk7_coef_ne hkq hi2)]

/-- The integer version of the form, on natural coordinates. -/
private def blk7_lfZ (k : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) : ℤ :=
  ∑ i : Fin k, (((s.1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (Y (s.2 i, i) : ℤ)

private theorem blk7_lfZ_cast (k q : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ) :
    ((blk7_lfZ k s Y : ℤ) : ZMod q) = blk7_lf k q s (fun x => (Y x : ZMod q)) := by
  unfold blk7_lfZ blk7_lf
  push_cast
  rfl

private theorem blk7_lfZ_abs_le (k L : ℕ) (s : Fin k × (Fin k → Bool)) (Y : Bool × Fin k → ℕ)
    (hY : ∀ x, Y x < L) : |blk7_lfZ k s Y| ≤ ((k * k * L : ℕ) : ℤ) := by
  unfold blk7_lfZ
  calc |∑ i : Fin k, (((s.1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (Y (s.2 i, i) : ℤ)|
      ≤ ∑ i : Fin k, |(((s.1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)) * (Y (s.2 i, i) : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, ((k * L : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have h1 : |((s.1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)| ≤ (k : ℤ) := by
          rw [abs_le]
          constructor <;> omega
        have h2 : |((Y (s.2 i, i) : ℕ) : ℤ)| ≤ (L : ℤ) := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hY _).le
        calc |((s.1 : ℕ) : ℤ) - ((i : ℕ) : ℤ)| * |((Y (s.2 i, i) : ℕ) : ℤ)|
            ≤ (k : ℤ) * (L : ℤ) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = ((k * L : ℕ) : ℤ) := by push_cast; ring
    _ = ((k * k * L : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### blk7, part C: counting in boxes -/

private def blk7_box (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ : ι => range L)

private theorem blk7_box_card (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    (blk7_box ι L).card = L ^ Fintype.card ι := by
  rw [blk7_box, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ]

private theorem blk7_mem_box {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ} {y : ι → ℕ} :
    y ∈ blk7_box ι L ↔ ∀ i, y i < L := by
  simp only [blk7_box, Fintype.mem_piFinset, Finset.mem_range]

/-- One-dimensional fibres of the reduction map on `[0, L)`. -/
private theorem blk7_fib1 (D L : ℕ) [NeZero D] (r : ZMod D) :
    L / D ≤ ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ∧
      ((range L).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ L / D + 1 := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hr := ZMod.val_lt r
  have key : ∀ n : ℕ, (n : ZMod D) = r ↔ n % D = r.val := by
    intro n
    constructor
    · intro h
      rw [← h, ZMod.val_natCast]
    · intro h
      rw [← ZMod.natCast_zmod_val r, ZMod.natCast_eq_natCast_iff', h,
        Nat.mod_eq_of_lt hr]
  constructor
  · have h := Finset.card_le_card_of_injOn (s := range (L / D))
      (t := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun u => r.val + D * u) ?_ ?_
    · simpa using h
    · intro u hu
      simp only [Finset.coe_range, Set.mem_Iio] at hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · have h1 : D * (u + 1) ≤ D * (L / D) := Nat.mul_le_mul_left D hu
        have h2 : D * (L / D) ≤ L := Nat.mul_div_le L D
        nlinarith
      · rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro u _ u' _ h
      simp only at h
      have := Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel h)
      exact this
  · have h := Finset.card_le_card_of_injOn (t := range (L / D + 1))
      (s := (range L).filter (fun n : ℕ => (n : ZMod D) = r)) (fun n => n / D) ?_ ?_
    · simpa using h
    · intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := D) hn.1.le
      omega
    · intro n hn n' hn' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn hn'
      simp only at h
      have e1 := Nat.mod_add_div n D
      have e2 := Nat.mod_add_div n' D
      rw [(key n).mp hn.2] at e1
      rw [(key n').mp hn'.2] at e2
      rw [← e1, ← e2, h]

/-- Box sums of functions of the residues, sandwiched by the full sum. -/
private theorem blk7_box_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D L : ℕ) [NeZero D]
    (F : (ι → ZMod D) → ℝ) (hF : ∀ r, 0 ≤ F r) :
    ((L / D : ℕ) : ℝ) ^ Fintype.card ι * ∑ r, F r ≤
        ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) ∧
      ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) ≤
        (((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι * ∑ r, F r := by
  set c : (ι → ℕ) → (ι → ZMod D) := fun y i => (y i : ZMod D) with hc
  have hfib : ∀ r : ι → ZMod D, ((blk7_box ι L).filter (fun y => c y = r)).card =
      ∏ i, ((range L).filter (fun n : ℕ => (n : ZMod D) = r i)).card := by
    intro r
    rw [← Fintype.card_piFinset]
    congr 1
    ext y
    simp only [blk7_box, Finset.mem_filter, Fintype.mem_piFinset, hc, funext_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hsum : ∑ y ∈ blk7_box ι L, F (c y) =
      ∑ r, F r * (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) := by
    rw [← Finset.sum_fiberwise (blk7_box ι L) c]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hlo : ∀ r, ((L / D : ℕ) : ℝ) ^ Fintype.card ι ≤
      (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) := by
    intro r
    rw [hfib r, Nat.cast_prod, ← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact_mod_cast (blk7_fib1 D L (r i)).1
  have hhi : ∀ r, (((blk7_box ι L).filter (fun y => c y = r)).card : ℝ) ≤
      (((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι := by
    intro r
    rw [hfib r, Nat.cast_prod, ← Finset.card_univ (α := ι), ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro i _
      positivity
    · intro i _
      exact_mod_cast (blk7_fib1 D L (r i)).2
  rw [hsum]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hlo r) (hF r)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [mul_comm ((((L / D : ℕ) : ℝ) + 1) ^ Fintype.card ι)]
    exact mul_le_mul_of_nonneg_left (hhi r) (hF r)

/-- Chinese remainder theorem for sums of products of local factors. -/
private theorem blk7_crt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (p : ℕ) → (ι → ZMod p) → ℝ) (S : ℕ → ℝ) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) →
      ∀ (D : ℕ) [NeZero D], D = ∏ p ∈ P, p →
        ∑ r : ι → ZMod D, ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p)) =
          ∏ p ∈ P, S p := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ D _ hD
    simp only [Finset.prod_empty] at hD ⊢
    subst hD
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow,
      one_smul]
  | insert p P hpP ih =>
    intro hP hS D _ hD
    rw [Finset.prod_insert hpP] at hD
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hS' : ∀ q ∈ P, ∀ [NeZero q], ∑ z : ι → ZMod q, c q z = S q :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hSp : ∑ z : ι → ZMod p, c p z = S p := hS p (Finset.mem_insert_self p P)
    set D' := ∏ q ∈ P, q with hD'
    have hD'0 : D' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP' q hq).ne_zero)
    have : NeZero D' := ⟨hD'0⟩
    have hcop : Nat.Coprime p D' := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hP' q hq)).mpr (fun h => hpP (h ▸ hq))
    subst hD
    have hcrt : ∀ x : ZMod (p * D'),
        ZMod.chineseRemainder hcop x = (((x.val : ℕ) : ZMod p), ((x.val : ℕ) : ZMod D')) := by
      intro x
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
      exact Prod.ext (Prod.fst_natCast _) (Prod.snd_natCast _)
    let E : (ι → ZMod (p * D')) ≃ (ι → ZMod p) × (ι → ZMod D') :=
      (Equiv.piCongrRight (fun _ => (ZMod.chineseRemainder hcop).toEquiv)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have hE : ∀ r : ι → ZMod (p * D'), E r =
        ((fun i => (((r i).val : ℕ) : ZMod p)), (fun i => (((r i).val : ℕ) : ZMod D'))) := by
      intro r
      ext i
      · show (ZMod.chineseRemainder hcop (r i)).1 = _
        rw [hcrt]
      · show (ZMod.chineseRemainder hcop (r i)).2 = _
        rw [hcrt]
    rw [Fintype.sum_equiv E _
      (fun w => c p w.1 * ∏ q ∈ P, c q (fun i => (((w.2 i).val : ℕ) : ZMod q)))]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [← Finset.sum_mul_sum, hSp, ih hP' hS' D' rfl, Finset.prod_insert hpP]
    · intro r
      rw [hE r, Finset.prod_insert hpP]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      congr 1
      funext i
      rw [ZMod.val_natCast]
      apply (ZMod.natCast_eq_natCast_iff' _ _ q).mpr
      have hqD : q ∣ D' := Finset.dvd_prod_of_mem (fun q : ℕ => q) hq
      exact (Nat.mod_mod_of_dvd _ hqD).symm

/-- `(1 + a)^n ≤ 1 + (2^n - 1) a` on `[0, 1]`. -/
private theorem blk7_pow_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    (1 + a) ^ n ≤ 1 + (2 ^ n - 1) * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have ha2 : a * a ≤ a := by nlinarith
    calc (1 + a) ^ (n + 1) = (1 + a) ^ n * (1 + a) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * a) * (1 + a) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * (a * a) := by ring
      _ ≤ 1 + a + (2 ^ n - 1) * a + (2 ^ n - 1) * a := by nlinarith
      _ = 1 + (2 ^ (n + 1) - 1) * a := by rw [pow_succ]; ring

/-- Box counts of products of local factors: the main term with relative error `2^t D / L`. -/
private theorem blk7_box_crt {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (hL : 1 ≤ L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (c : (p : ℕ) → (ι → ZMod p) → ℝ)
    (hc : ∀ p z, 0 ≤ c p z ∧ c p z ≤ 1) (S : ℕ → ℝ)
    (hS : ∀ p ∈ P, ∀ [NeZero p], ∑ z : ι → ZMod p, c p z = S p) :
    |(∑ y ∈ blk7_box ι L, ∏ p ∈ P, c p (fun i => (y i : ZMod p))) /
          (L : ℝ) ^ Fintype.card ι -
        ∏ p ∈ P, (S p / (p : ℝ) ^ Fintype.card ι)| ≤
      2 ^ Fintype.card ι * (∏ p ∈ P, (p : ℝ)) / L := by
  set t := Fintype.card ι with ht
  set D := ∏ p ∈ P, p with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).ne_zero)
  have : NeZero D := ⟨hD0⟩
  have hDR : (D : ℝ) = ∏ p ∈ P, (p : ℝ) := by rw [hD, Nat.cast_prod]
  rw [← hDR]
  set x := ∏ p ∈ P, (S p / (p : ℝ) ^ t) with hx
  have hpos : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ t := fun p hp => by
    have := (hP p hp).pos
    positivity
  have hsum_le : ∀ p ∈ P, 0 ≤ S p ∧ S p ≤ (p : ℝ) ^ t := by
    intro p hp
    have : NeZero p := ⟨(hP p hp).ne_zero⟩
    rw [← hS p hp]
    refine ⟨Finset.sum_nonneg (fun z _ => (hc p z).1), ?_⟩
    calc ∑ z : ι → ZMod p, c p z ≤ ∑ _z : ι → ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum (fun z _ => (hc p z).2)
      _ = (p : ℝ) ^ t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one]
          push_cast
          rfl
  have hx0 : 0 ≤ x := Finset.prod_nonneg (fun p hp =>
    div_nonneg (hsum_le p hp).1 (hpos p hp).le)
  have hx1 : x ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      exact div_nonneg (hsum_le p hp).1 (hpos p hp).le
    · intro p hp
      rw [div_le_one (hpos p hp)]
      exact (hsum_le p hp).2
  set F : (ι → ZMod D) → ℝ := fun r => ∏ p ∈ P, c p (fun i => (((r i).val : ℕ) : ZMod p))
    with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => Finset.prod_nonneg (fun p _ => (hc p _).1)
  have hFy : ∀ y : ι → ℕ, F (fun i => (y i : ZMod D)) =
      ∏ p ∈ P, c p (fun i => (y i : ZMod p)) := by
    intro y
    apply Finset.prod_congr rfl
    intro p hp
    congr 1
    funext i
    rw [ZMod.val_natCast]
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mpr
    exact Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem _ hp)
  have hFsum : ∑ r, F r = (D : ℝ) ^ t * x := by
    rw [hF, blk7_crt c S P hP hS D hD, hx, hDR, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    field_simp [(hpos p hp).ne']
  obtain ⟨hlo, hhi⟩ := blk7_box_sum D L F hF0
  set B := ∑ y ∈ blk7_box ι L, ∏ p ∈ P, c p (fun i => (y i : ZMod p)) with hB
  have hB' : ∑ y ∈ blk7_box ι L, F (fun i => (y i : ZMod D)) = B := by
    rw [hB]
    exact Finset.sum_congr rfl (fun y _ => hFy y)
  rw [hB', hFsum] at hlo hhi
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLt : (0 : ℝ) < (L : ℝ) ^ t := by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun y _ => Finset.prod_nonneg (fun p _ => (hc p _).1))
  have hBL : B ≤ (L : ℝ) ^ t := by
    calc B ≤ ∑ _y ∈ blk7_box ι L, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          exact Finset.prod_le_one₀ (fun p _ => (hc p _).1) (fun p _ => (hc p _).2)
      _ = (L : ℝ) ^ t := by
          rw [Finset.sum_const, blk7_box_card, nsmul_eq_mul, mul_one]
          push_cast
          rfl
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  rcases le_or_gt D L with hDL | hDL
  · set q := L / D with hq
    have hq1 : ((q : ℕ) : ℝ) * D ≤ L := by exact_mod_cast Nat.div_mul_le_self L D
    have hq2 : (L : ℝ) < ((q : ℕ) + 1 : ℝ) * D := by
      have := Nat.lt_div_mul_add (a := L) (Nat.pos_of_ne_zero hD0)
      have h' : L < (q + 1) * D := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h'
    have hy : (D : ℝ) / L ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast hDL
    have hy0 : 0 ≤ (D : ℝ) / L := by positivity
    -- lower bound
    have hlow : x - t * ((D : ℝ) / L) ≤ B / (L : ℝ) ^ t := by
      have e1 : (1 - (D : ℝ) / L) ^ t ≤ ((q : ℝ) * D / L) ^ t := by
        apply pow_le_pow_left₀
        · linarith
        · rw [le_div_iff₀ hLpos]
          have h3 : (1 - (D : ℝ) / L) * L = L - D := by field_simp
          rw [h3]
          linarith [hq2]
      have e2 : 1 - t * ((D : ℝ) / L) ≤ (1 - (D : ℝ) / L) ^ t := by
        have := one_add_mul_le_pow (a := -((D : ℝ) / L)) (by linarith) t
        simp only [mul_neg, ← sub_eq_add_neg] at this
        exact this
      have e3 : ((q : ℝ) * D / L) ^ t * x ≤ B / (L : ℝ) ^ t := by
        rw [le_div_iff₀ hLt, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hLt.ne',
          mul_pow]
        linarith [hlo]
      have e4 : (1 - t * ((D : ℝ) / L)) * x ≤ ((q : ℝ) * D / L) ^ t * x :=
        mul_le_mul_of_nonneg_right (e2.trans e1) hx0
      have e5 : x - t * ((D : ℝ) / L) ≤ (1 - t * ((D : ℝ) / L)) * x := by
        have : 0 ≤ (t : ℝ) * ((D : ℝ) / L) := by positivity
        nlinarith
      linarith
    have hupp : B / (L : ℝ) ^ t ≤ x + (2 ^ t - 1) * ((D : ℝ) / L) := by
      have e1 : (((q : ℝ) + 1) * D / L) ^ t ≤ (1 + (D : ℝ) / L) ^ t := by
        apply pow_le_pow_left₀
        · positivity
        · rw [div_le_iff₀ hLpos, add_mul, one_mul, add_mul, div_mul_cancel₀ _ hLpos.ne']
          nlinarith [hq1]
      have e2 := blk7_pow_le ((D : ℝ) / L) hy0 hy t
      have e3 : B / (L : ℝ) ^ t ≤ (((q : ℝ) + 1) * D / L) ^ t * x := by
        rw [div_le_iff₀ hLt, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hLt.ne',
          mul_pow]
        linarith [hhi]
      have e4 : (((q : ℝ) + 1) * D / L) ^ t * x ≤ (1 + (2 ^ t - 1) * ((D : ℝ) / L)) * x :=
        mul_le_mul_of_nonneg_right (e1.trans e2) hx0
      have e5 : (1 + (2 ^ t - 1) * ((D : ℝ) / L)) * x ≤ x + (2 ^ t - 1) * ((D : ℝ) / L) := by
        have : 0 ≤ (2 ^ t - 1) * ((D : ℝ) / L) := mul_nonneg (by linarith) hy0
        nlinarith
      linarith
    have htle : (t : ℝ) ≤ 2 ^ t := by
      have := Nat.lt_two_pow_self (n := t)
      exact_mod_cast this.le
    rw [abs_le, mul_div_assoc]
    constructor
    · nlinarith
    · nlinarith
  · have h1 : 1 ≤ (D : ℝ) / L := by
      rw [le_div_iff₀ hLpos, one_mul]
      exact_mod_cast hDL.le
    have hBL' : B / (L : ℝ) ^ t ≤ 1 := by rw [div_le_one hLt]; exact hBL
    have hB0' : 0 ≤ B / (L : ℝ) ^ t := div_nonneg hB0 hLt.le
    rw [abs_le, mul_div_assoc]
    constructor <;> nlinarith

/-! ### blk7, part B: collision expansion of the local densities -/

/-- Mobius transform on the Boolean lattice. -/
private def blk7_mob {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) : ℝ :=
  (-1) ^ P.card * ∑ Q ∈ P.powerset, (-1) ^ Q.card * g Q

private theorem blk7_alt_real {X : Type*} [DecidableEq X] (x : Finset X) :
    ∑ m ∈ x.powerset, ((-1 : ℝ)) ^ m.card = if x = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := x)
  have h2 : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
      ((if x = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

private theorem blk7_alt_sum {X : Type*} [DecidableEq X] {Q' P : Finset X} (h : Q' ⊆ P) :
    ∑ Q ∈ P.powerset.filter (fun Q => Q' ⊆ Q), ((-1 : ℝ)) ^ Q.card =
      (-1) ^ Q'.card * (if P \ Q' = ∅ then 1 else 0) := by
  rw [← blk7_alt_real, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun U => U ∪ Q') (fun Q => Q \ Q')
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) h, Finset.subset_union_right⟩
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hQ.1 (le_refl _)
  · intro U hU
    rw [Finset.mem_powerset] at hU
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint)
  · intro Q hQ
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    exact Finset.sdiff_union_of_subset hQ.2
  · intro U hU
    rw [Finset.mem_powerset] at hU
    have hdisj : Disjoint U Q' := Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
    rw [(Finset.card_union_eq_card_add_card).mpr hdisj, pow_add, mul_comm]

/-- Mobius inversion on the Boolean lattice. -/
private theorem blk7_mob_inv {X : Type*} [DecidableEq X] (g : Finset X → ℝ) (P : Finset X) :
    ∑ Q ∈ P.powerset, blk7_mob g Q = g P := by
  unfold blk7_mob
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := P.powerset)
    (s' := fun Q' => P.powerset.filter (fun Q => Q' ⊆ Q))]
  · rw [Finset.sum_eq_single P]
    · rw [← Finset.sum_mul, blk7_alt_sum (le_refl P), Finset.sdiff_self]
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, ← mul_pow]
      norm_num
    · intro Q' hQ' hne
      rw [Finset.mem_powerset] at hQ'
      rw [← Finset.sum_mul, blk7_alt_sum hQ']
      have : P \ Q' ≠ ∅ := by
        intro h'
        exact hne (Finset.Subset.antisymm hQ' (Finset.sdiff_eq_empty_iff_subset.mp h'))
      simp only [this, ↓reduceIte, mul_zero, zero_mul]
    · intro h'
      exact absurd (Finset.mem_powerset_self P) h'
  · intro Q Q'
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hQ, hQ'⟩
      exact ⟨⟨hQ, hQ'⟩, hQ'.trans hQ⟩
    · rintro ⟨⟨hQ, hQ'⟩, _⟩
      exact ⟨hQ, hQ'⟩

section Coll
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private def blk7_sel (ε : Bool) (q : ℕ × ℕ) : ℕ := cond ε q.2 q.1

/-- Divisibility pattern of the tuple `f` at `p`. -/
private def blk7_pat (p : ℕ) (f : σ → ℕ × ℕ) : Finset (σ × Bool) :=
  univ.filter (fun x => p ∣ blk7_sel x.2 (f x.1))

/-- The indices whose modulus is divisible by `p`. -/
private def blk7_Sp (p : ℕ) (f : σ → ℕ × ℕ) : Finset σ :=
  univ.filter (fun s => p ∣ Nat.lcm (f s).1 (f s).2)

private theorem blk7_Sp_eq_image {p : ℕ} (hp : p.Prime) (f : σ → ℕ × ℕ) :
    blk7_Sp p f = (blk7_pat p f).image Prod.fst := by
  ext s
  simp only [blk7_Sp, blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  rw [Nat.Prime.dvd_lcm hp]
  constructor
  · rintro (h | h)
    · exact ⟨(s, false), h, rfl⟩
    · exact ⟨(s, true), h, rfl⟩
  · rintro ⟨⟨s', ε⟩, h, rfl⟩
    cases ε
    · exact Or.inl h
    · exact Or.inr h

/-- Local weight relative to the independent model. -/
private def blk7_beta (α : ℕ → Finset σ → ℝ) (p : ℕ) (A : Finset σ) : ℝ :=
  α p A * (p : ℝ) ^ A.card

/-- Mobius coefficients of the local weight on divisibility patterns. -/
private def blk7_hc (α : ℕ → Finset σ → ℝ) (p : ℕ) (Q : Finset (σ × Bool)) : ℝ :=
  blk7_mob (fun Q' => blk7_beta α p (Q'.image Prod.fst)) Q

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_small {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2) {A : Finset σ} (hA : A.card ≤ 2) :
    blk7_beta α p A = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold blk7_beta
  interval_cases h : A.card
  · rw [Finset.card_eq_zero.mp h, hα0]
    simp
  · rw [hα1 A h]
    field_simp
  · rw [hα2 A h]
    field_simp

omit [Fintype σ] [DecidableEq σ] in
private theorem blk7_beta_big {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) {A : Finset σ}
    (hA : 3 ≤ A.card) :
    0 ≤ blk7_beta α p A ∧ blk7_beta α p A ≤ (p : ℝ) ^ A.card / p ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h0, h1⟩ := hα3 A hA
  unfold blk7_beta
  refine ⟨mul_nonneg h0 (by positivity), ?_⟩
  calc α p A * (p : ℝ) ^ A.card ≤ 1 / p ^ 2 * (p : ℝ) ^ A.card :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (p : ℝ) ^ A.card / p ^ 2 := by ring

omit [Fintype σ] in
private theorem blk7_hc_empty (α : ℕ → Finset σ → ℝ) (p : ℕ) (hα0 : α p ∅ = 1) :
    blk7_hc α p ∅ = 1 := by
  simp [blk7_hc, blk7_mob, blk7_beta, hα0]

omit [Fintype σ] in
private theorem blk7_hc_zero {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2) {Q : Finset (σ × Bool)}
    (hQ : Q ≠ ∅) (hQ2 : (Q.image Prod.fst).card ≤ 2) : blk7_hc α p Q = 0 := by
  unfold blk7_hc blk7_mob
  have h1 : ∀ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst) =
      (-1) ^ Q'.card := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [blk7_beta_small hp hα0 hα1 hα2
      ((Finset.card_le_card (Finset.image_subset_image hQ')).trans hQ2), mul_one]
  rw [Finset.sum_congr rfl h1, blk7_alt_real]
  simp [hQ]

omit [Fintype σ] in
private theorem blk7_hc_abs {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2)
    {Q : Finset (σ × Bool)} (hQ3 : 3 ≤ (Q.image Prod.fst).card) :
    |blk7_hc α p Q| ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  set B := (p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2 with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ hp1 (by omega)
  have hbd : ∀ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| ≤
      B := by
    intro Q' hQ'
    rw [Finset.mem_powerset] at hQ'
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsub : (Q'.image Prod.fst).card ≤ (Q.image Prod.fst).card :=
      Finset.card_le_card (Finset.image_subset_image hQ')
    rcases le_or_gt (Q'.image Prod.fst).card 2 with h2 | h3
    · rw [blk7_beta_small hp hα0 hα1 hα2 h2, abs_one]
      exact hB1
    · obtain ⟨b0, b1⟩ := blk7_beta_big hp hα3 (A := Q'.image Prod.fst) h3
      rw [abs_of_nonneg b0]
      refine b1.trans ?_
      rw [hB]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ hp1 hsub
  unfold blk7_hc blk7_mob
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc |∑ Q' ∈ Q.powerset, ((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)|
      ≤ ∑ Q' ∈ Q.powerset, |((-1 : ℝ)) ^ Q'.card * blk7_beta α p (Q'.image Prod.fst)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Q' ∈ Q.powerset, B := Finset.sum_le_sum hbd
    _ = 2 ^ Q.card * B := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
        push_cast
        ring

/-- The weighted Mobius coefficients have total mass at most `1 + 36^m / p^2`. -/
private theorem blk7_hc_sum {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (hα0 : α p ∅ = 1) (hα1 : ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) :
    ∑ Q : Finset (σ × Bool), |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
      1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hterm : ∀ Q : Finset (σ × Bool), Q ≠ ∅ →
      |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card ≤
        2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
    intro Q hQ
    have hcard : (Q.image Prod.fst).card ≤ Fintype.card σ := Finset.card_le_univ _
    rcases le_or_gt (Q.image Prod.fst).card 2 with h2 | h3
    · rw [blk7_hc_zero hp hα0 hα1 hα2 hQ h2, abs_zero, zero_mul]
      positivity
    · have := blk7_hc_abs hp hα0 hα1 hα2 hα3 (Q := Q) h3
      calc |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
          ≤ 2 ^ Q.card * ((p : ℝ) ^ (Q.image Prod.fst).card / p ^ 2) *
              (4 / (p : ℝ)) ^ (Q.image Prod.fst).card :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ Q.card * (4 : ℝ) ^ (Q.image Prod.fst).card / (p : ℝ) ^ 2 := by
            rw [div_pow]
            field_simp
        _ ≤ 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hcard
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (σ × Bool)))]
  rw [blk7_hc_empty α p hα0, abs_one, Finset.image_empty, Finset.card_empty, pow_zero,
    mul_one]
  gcongr
  calc ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
        |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card
      ≤ ∑ Q ∈ univ.erase (∅ : Finset (σ × Bool)),
          2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun Q hQ => hterm Q (Finset.ne_of_mem_erase hQ))
    _ ≤ ∑ Q : Finset (σ × Bool), 2 ^ Q.card * (4 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.sum_mul]
        have h3 : ∑ Q : Finset (σ × Bool), (2 : ℝ) ^ Q.card = 3 ^ Fintype.card (σ × Bool) := by
          have := Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 (univ : Finset (σ × Bool))
          simp only [one_pow, mul_one, Finset.powerset_univ] at this
          rw [this, Finset.card_univ]
          norm_num
        rw [h3, Fintype.card_prod, Fintype.card_bool, pow_mul, ← pow_mul,
          mul_comm (Fintype.card σ) 2, pow_mul, ← mul_pow]
        norm_num

/-- Expansion of the local weight along the divisibility pattern. -/
private theorem blk7_beta_expand {α : ℕ → Finset σ → ℝ} {p : ℕ} (hp : p.Prime)
    (f : σ → ℕ × ℕ) :
    blk7_beta α p (blk7_Sp p f) =
      ∑ Q : Finset (σ × Bool), blk7_hc α p Q * (if Q ⊆ blk7_pat p f then 1 else 0) := by
  rw [blk7_Sp_eq_image hp f]
  rw [← blk7_mob_inv (fun Q' => blk7_beta α p (Q'.image Prod.fst)) (blk7_pat p f)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext Q
  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem blk7_sq_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  have hl0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_factorization_le_one hl0, Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

private theorem blk7_supp_sq {W R d : ℕ} (hd : d ∈ selbergSupp W R) : Squarefree d := by
  simp only [selbergSupp, Finset.mem_filter] at hd
  exact hd.2.1

/-- `∏_p α_p = (∏_s 1 / lcm) * ∏_p β_p`. -/
private theorem blk7_alpha_prod (W R : ℕ) (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ d ∈ selbergSupp W R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ) (f : σ → ℕ × ℕ)
    (hf : f ∈ Fintype.piFinset (fun _ : σ => selbergSupp W R ×ˢ selbergSupp W R)) :
    ∏ p ∈ Pr, α p (blk7_Sp p f) =
      (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) * ∏ p ∈ Pr, blk7_beta α p (blk7_Sp p f) := by
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    have := Fintype.mem_piFinset.mp hf s
    exact Finset.mem_product.mp this
  have hlcm : ∀ s, ∏ p ∈ Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2), p =
      Nat.lcm (f s).1 (f s).2 := by
    intro s
    have hsq := blk7_sq_lcm (blk7_supp_sq (hfs s).1) (blk7_supp_sq (hfs s).2)
    have : Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2) =
        (Nat.lcm (f s).1 (f s).2).primeFactors := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpn⟩
        exact ⟨hPr p hp, hpn, hsq.ne_zero⟩
      · rintro ⟨hp, hpn, _⟩
        refine ⟨?_, hpn⟩
        rcases (Nat.Prime.dvd_lcm hp).mp hpn with h | h
        · exact hcov _ (hfs s).1 p hp h
        · exact hcov _ (hfs s).2 p hp h
    rw [this, Nat.prod_primeFactors_of_squarefree hsq]
  have h1 : ∀ p ∈ Pr, α p (blk7_Sp p f) =
      blk7_beta α p (blk7_Sp p f) * ((1 : ℝ) / p) ^ (blk7_Sp p f).card := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hPr p hp).ne_zero
    unfold blk7_beta
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hp0, one_pow, mul_one]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, mul_comm]
  congr 1
  have h2 : ∀ p ∈ Pr, ((1 : ℝ) / p) ^ (blk7_Sp p f).card = ∏ _s ∈ blk7_Sp p f, (1 : ℝ) / p :=
    fun p _ => (Finset.prod_const _).symm
  rw [Finset.prod_congr rfl h2]
  rw [Finset.prod_comm' (t' := (univ : Finset σ))
    (s' := fun s => Pr.filter (fun p => p ∣ Nat.lcm (f s).1 (f s).2))]
  · apply Finset.prod_congr rfl
    intro s _
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, hlcm s]
  · intro p s
    simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto

section Fam
variable {Pr : Finset ℕ}

/-- The squarefree modulus attached to a family of patterns. -/
private def blk7_aQ (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) (ε : Bool) : ℕ :=
  ∏ p ∈ univ.filter (fun p : ↥Pr => (s, ε) ∈ Fm p), (p : ℕ)

private theorem blk7_prod_sub_dvd (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) (n : ℕ) :
    (∏ p ∈ X, (p : ℕ)) ∣ n ↔ ∀ p ∈ X, (p : ℕ) ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun q : ↥Pr => (q : ℕ)) hp) h
  · intro h
    have e : ∏ p ∈ X, (p : ℕ) = ∏ q ∈ X.map (Function.Embedding.subtype _), q := by
      rw [Finset.prod_map]
      rfl
    rw [e]
    apply Finset.prod_primes_dvd
    · intro a ha
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
      exact (hPr p p.2).prime
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp ha
      exact h p hp

private theorem blk7_prod_sub_ne (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) :
    (∏ p ∈ X, (p : ℕ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => (hPr p p.2).ne_zero)

private theorem blk7_prime_dvd_sub (hPr : ∀ p ∈ Pr, p.Prime) (X : Finset ↥Pr) {q : ℕ}
    (hq : q.Prime) : q ∣ ∏ p ∈ X, (p : ℕ) ↔ ∃ p ∈ X, (p : ℕ) = q := by
  rw [Prime.dvd_finsetProd_iff hq.prime]
  constructor
  · rintro ⟨p, hp, hqp⟩
    exact ⟨p, hp, ((Nat.prime_dvd_prime_iff_eq hq (hPr p p.2)).mp hqp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, dvd_refl _⟩

/-- All patterns are realised iff the attached moduli divide. -/
private theorem blk7_pat_iff (hPr : ∀ p ∈ Pr, p.Prime) (Fm : ↥Pr → Finset (σ × Bool))
    (f : σ → ℕ × ℕ) :
    (∀ p : ↥Pr, Fm p ⊆ blk7_pat (p : ℕ) f) ↔
      ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
  have key : ∀ s ε, blk7_aQ Fm s ε ∣ blk7_sel ε (f s) ↔
      ∀ p : ↥Pr, (s, ε) ∈ Fm p → (p : ℕ) ∣ blk7_sel ε (f s) := by
    intro s ε
    rw [blk7_aQ, blk7_prod_sub_dvd hPr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h s
    have k0 := (key s false).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    have k1 := (key s true).mpr (fun p hp => by
      have := h p hp
      simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this)
    exact ⟨k0, k1⟩
  · intro h p x hx
    simp only [blk7_pat, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨s, ε⟩ := x
    cases ε
    · exact (key s false).mp (h s).1 p hx
    · exact (key s true).mp (h s).2 p hx

omit [Fintype σ] in
/-- Restricted bilinear sums for the moduli attached to a family. -/
private theorem blk7_T_bound (W R : ℕ) (hPr : ∀ p ∈ Pr, p.Prime)
    (Fm : ↥Pr → Finset (σ × Bool)) (s : σ) :
    |∑ d ∈ (selbergSupp W R).filter (fun d => blk7_aQ Fm s false ∣ d),
      ∑ d' ∈ (selbergSupp W R).filter (fun d' => blk7_aQ Fm s true ∣ d'),
        selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ)| ≤
      (1 / selbergG W R) * ∏ p : ↥Pr,
        (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) := by
  refine (selberg_restricted_le W R _ _).trans (le_of_eq ?_)
  congr 1
  set a := blk7_aQ Fm s false
  set a' := blk7_aQ Fm s true
  have ha0 : a ≠ 0 := blk7_prod_sub_ne hPr _
  have ha'0 : a' ≠ 0 := blk7_prod_sub_ne hPr _
  have hpf : (Nat.lcm a a').primeFactors =
      (univ.filter (fun p : ↥Pr => (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p)).map
        (Function.Embedding.subtype _) := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      rcases (Nat.Prime.dvd_lcm hq).mp hdvd with h | h
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inl (Finset.mem_filter.mp hp).2, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (blk7_prime_dvd_sub hPr _ hq).mp h
        exact ⟨p, Or.inr (Finset.mem_filter.mp hp).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hPr p p.2, ?_, Nat.lcm_ne_zero ha0 ha'0⟩
      rw [Nat.Prime.dvd_lcm (hPr p p.2)]
      rcases hp with h | h
      · left
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · right
        exact (blk7_prime_dvd_sub hPr _ (hPr p p.2)).mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hpf, Finset.prod_map, ← Finset.prod_filter]
  rfl

end Fam

/-- The collision expansion: with Selberg weights the local densities give `G^{-m}`
up to a relative error `∏_p (1 + 36^m / p^2) - 1`. -/
private theorem blk7_collision (W R : ℕ) (hR : 1 ≤ R) (Pr : Finset ℕ)
    (hPr : ∀ p ∈ Pr, p.Prime)
    (hcov : ∀ d ∈ selbergSupp W R, ∀ p, p.Prime → p ∣ d → p ∈ Pr)
    (α : ℕ → Finset σ → ℝ)
    (hα0 : ∀ p ∈ Pr, α p ∅ = 1)
    (hα1 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 1 → α p A = 1 / p)
    (hα2 : ∀ p ∈ Pr, ∀ A : Finset σ, A.card = 2 → α p A = 1 / p ^ 2)
    (hα3 : ∀ p ∈ Pr, ∀ A : Finset σ, 3 ≤ A.card → 0 ≤ α p A ∧ α p A ≤ 1 / p ^ 2) :
    |selbergG W R ^ Fintype.card σ *
        ∑ f ∈ Fintype.piFinset (fun _ : σ => selbergSupp W R ×ˢ selbergSupp W R),
          (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) *
            ∏ p ∈ Pr, α p (blk7_Sp p f) - 1| ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ Fintype.card σ / (p : ℝ) ^ 2) - 1 := by
  set G := selbergG W R with hG
  set supp := selbergSupp W R with hsupp
  set m := Fintype.card σ with hm
  have hGpos : 0 < G := selbergG_pos W R hR
  set T : ℕ → ℕ → ℝ := fun a a' =>
    ∑ d ∈ supp.filter (fun d => a ∣ d), ∑ d' ∈ supp.filter (fun d' => a' ∣ d'),
      selbergLam W R d * selbergLam W R d' / (Nat.lcm d d' : ℝ) with hT
  -- the family term
  set τ : (↥Pr → Finset (σ × Bool)) → ℝ := fun Fm =>
    G ^ m * ((∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
      ∏ s, T (blk7_aQ Fm s false) (blk7_aQ Fm s true)) with hτ
  -- step 1: expansion of each summand
  have step1 : ∀ f ∈ Fintype.piFinset (fun _ : σ => supp ×ˢ supp),
      (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          ∏ s, (selbergLam W R (f s).1 * selbergLam W R (f s).2 /
            (Nat.lcm (f s).1 (f s).2 : ℝ) *
              ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
                (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) := by
    intro f hf
    rw [blk7_alpha_prod W R Pr hPr hcov α f hf, ← Finset.prod_coe_sort Pr]
    have e1 : ∏ p : ↥Pr, blk7_beta α (p : ℕ) (blk7_Sp (p : ℕ) f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), (∏ p : ↥Pr, blk7_hc α (p : ℕ) (Fm p)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_beta_expand (hPr (p : ℕ) p.2) f),
        Finset.prod_univ_sum, Fintype.piFinset_univ]
      apply Finset.sum_congr rfl
      intro Fm _
      rw [Finset.prod_mul_distrib, Finset.prod_boole]
      congr 1
      have hiff : (∀ p ∈ (univ : Finset ↥Pr), Fm p ⊆ blk7_pat (p : ℕ) f) ↔
          ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2 := by
        rw [← blk7_pat_iff hPr Fm f]
        simp only [Finset.mem_univ, true_imp_iff]
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
    rw [e1, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    have e2 : ∏ s, (selbergLam W R (f s).1 * selbergLam W R (f s).2 /
          (Nat.lcm (f s).1 (f s).2 : ℝ) *
            ((if blk7_aQ Fm s false ∣ (f s).1 then 1 else 0) *
              (if blk7_aQ Fm s true ∣ (f s).2 then 1 else 0))) =
        (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) *
          (∏ s, (1 : ℝ) / (Nat.lcm (f s).1 (f s).2 : ℝ)) *
          (if ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
            then 1 else 0) := by
      by_cases hc : ∀ s, blk7_aQ Fm s false ∣ (f s).1 ∧ blk7_aQ Fm s true ∣ (f s).2
      · rw [ite_eq_left hc, mul_one, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro s _
        rw [ite_eq_left (hc s).1, ite_eq_left (hc s).2]
        ring
      · rw [ite_eq_right hc, mul_zero]
        obtain ⟨s, hs⟩ := not_forall.mp hc
        apply Finset.prod_eq_zero (Finset.mem_univ s)
        by_cases h1 : blk7_aQ Fm s false ∣ (f s).1
        · have h2 : ¬ blk7_aQ Fm s true ∣ (f s).2 := fun h2 => hs ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
    rw [e2]
    ring
  -- step 2: exchange and factor the sum over tuples
  have step2 : G ^ m * ∑ f ∈ Fintype.piFinset (fun _ : σ => supp ×ˢ supp),
      (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) * ∏ p ∈ Pr, α p (blk7_Sp p f) =
        ∑ Fm : ↥Pr → Finset (σ × Bool), τ Fm := by
    rw [Finset.sum_congr rfl step1, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Fm _
    rw [hτ]
    dsimp only
    rw [← Finset.mul_sum]
    congr 2
    have e3 : ∀ s, T (blk7_aQ Fm s false) (blk7_aQ Fm s true) =
        ∑ q ∈ supp ×ˢ supp, selbergLam W R q.1 * selbergLam W R q.2 /
          (Nat.lcm q.1 q.2 : ℝ) * ((if blk7_aQ Fm s false ∣ q.1 then 1 else 0) *
            (if blk7_aQ Fm s true ∣ q.2 then 1 else 0)) := by
      intro s
      rw [hT]
      dsimp only
      rw [Finset.sum_product]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h1 : blk7_aQ Fm s false ∣ d
      · simp only [h1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl
        intro d' _
        by_cases h2 : blk7_aQ Fm s true ∣ d' <;> simp [h2]
      · simp [h1]
    rw [Finset.prod_congr rfl (fun s _ => e3 s), Finset.prod_univ_sum]
  -- step 3: the empty family gives exactly 1
  have hT11 : T 1 1 = 1 / G := by
    rw [hT]
    dsimp only
    simp only [one_dvd, Finset.filter_true_of_mem, implies_true]
    exact selberg_quadform W R hR
  have hempty : τ (fun _ => ∅) = 1 := by
    rw [hτ]
    dsimp only
    have ha : ∀ s ε, blk7_aQ (Pr := Pr) (fun _ => (∅ : Finset (σ × Bool))) s ε = 1 := by
      intro s ε
      simp [blk7_aQ]
    simp only [ha, hT11]
    rw [Finset.prod_congr rfl (fun (p : ↥Pr) _ => blk7_hc_empty α (p : ℕ) (hα0 (p : ℕ) p.2)),
      Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ, ← hm]
    rw [← mul_pow, mul_one_div_cancel hGpos.ne', one_pow]
  -- step 4: each family term is bounded by the product of the local masses
  set cc : ℕ → Finset (σ × Bool) → ℝ := fun p Q =>
    |blk7_hc α p Q| * (4 / (p : ℝ)) ^ (Q.image Prod.fst).card with hcc
  have hbound : ∀ Fm : ↥Pr → Finset (σ × Bool), |τ Fm| ≤ ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
    intro Fm
    rw [hτ]
    dsimp only
    have hTs : ∀ s, |T (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (1 / G) * ∏ p : ↥Pr,
          (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1) :=
      fun s => blk7_T_bound W R hPr Fm s
    have hprodT : |∏ s, T (blk7_aQ Fm s false) (blk7_aQ Fm s true)| ≤
        (1 / G) ^ m * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
      rw [Finset.abs_prod]
      calc ∏ s, |T (blk7_aQ Fm s false) (blk7_aQ Fm s true)|
          ≤ ∏ s, ((1 / G) * ∏ p : ↥Pr,
              (if (s, false) ∈ Fm p ∨ (s, true) ∈ Fm p then 4 / ((p : ℕ) : ℝ) else 1)) :=
            Finset.prod_le_prod₀ (fun s _ => abs_nonneg _) (fun s _ => hTs s)
        _ = (1 / G) ^ m * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← hm,
              Finset.prod_comm]
            congr 1
            apply Finset.prod_congr rfl
            intro p _
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            congr 1
            congr 1
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro (h | h)
              · exact ⟨(s, false), h, rfl⟩
              · exact ⟨(s, true), h, rfl⟩
            · rintro ⟨⟨s', ε⟩, h, rfl⟩
              cases ε
              · exact Or.inl h
              · exact Or.inr h
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hGpos m), Finset.abs_prod]
    calc G ^ m * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          |∏ s, T (blk7_aQ Fm s false) (blk7_aQ Fm s true)|)
        ≤ G ^ m * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
          ((1 / G) ^ m * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card)) := by
          gcongr
      _ = ∏ p : ↥Pr, cc (p : ℕ) (Fm p) := by
          rw [hcc]
          dsimp only
          rw [Finset.prod_mul_distrib]
          have : G ^ m * (1 / G) ^ m = 1 := by
            rw [← mul_pow, mul_one_div_cancel hGpos.ne', one_pow]
          calc G ^ m * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                ((1 / G) ^ m * ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card))
              = (G ^ m * (1 / G) ^ m) * ((∏ p : ↥Pr, |blk7_hc α (p : ℕ) (Fm p)|) *
                  ∏ p : ↥Pr, (4 / ((p : ℕ) : ℝ)) ^ ((Fm p).image Prod.fst).card) := by ring
            _ = _ := by rw [this, one_mul]
  -- step 5: sum up
  have hsumc : ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) =
      ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hcc0 : ∏ p : ↥Pr, cc (p : ℕ) ∅ = 1 := by
    apply Finset.prod_eq_one
    intro p _
    rw [hcc]
    dsimp only
    rw [blk7_hc_empty α (p : ℕ) (hα0 p p.2), abs_one, Finset.image_empty, Finset.card_empty,
      pow_zero, mul_one]
  have hcc_le : ∏ p : ↥Pr, ∑ Q : Finset (σ × Bool), cc (p : ℕ) Q ≤
      ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) := by
    rw [← Finset.prod_coe_sort Pr]
    apply Finset.prod_le_prod₀
    · intro p _
      exact Finset.sum_nonneg (fun Q _ => by rw [hcc]; positivity)
    · intro p _
      exact blk7_hc_sum (hPr p p.2) (hα0 p p.2) (hα1 p p.2) (hα2 p p.2) (hα3 p p.2)
  rw [step2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
    hempty, add_sub_cancel_left]
  calc |∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), τ Fm|
      ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), |τ Fm| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Fm ∈ univ.erase (fun _ => (∅ : Finset (σ × Bool))), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) :=
        Finset.sum_le_sum (fun Fm _ => hbound Fm)
    _ = ∑ Fm : ↥Pr → Finset (σ × Bool), ∏ p : ↥Pr, cc (p : ℕ) (Fm p) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (∅ : Finset (σ × Bool)))),
          hcc0, add_sub_cancel_left]
    _ ≤ ∏ p ∈ Pr, (1 + (36 : ℝ) ^ m / (p : ℝ) ^ 2) - 1 := by
        rw [hsumc]
        linarith [hcc_le]

end Coll

/-! ### blk7, part D: local densities, good and bad translates, assembly -/

private theorem blk7_card_X (k q : ℕ) [NeZero q] :
    Fintype.card (Bool × Fin k → ZMod q) = q ^ (2 * k) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private theorem blk7_card_idx (k : ℕ) : Fintype.card (Bool × Fin k) = 2 * k := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

private theorem blk7_lin_iff {F : Type*} [Field F] (W b v x : F) (hW : W ≠ 0) :
    W * (v + x) + b = 0 ↔ x = -b / W - v := by
  constructor
  · intro h
    rw [eq_sub_iff_add_eq, eq_div_iff hW]
    linear_combination h
  · intro h
    rw [h, show W * (v + (-b / W - v)) = W * (-b) / W by ring, mul_div_cancel_left₀ _ hW]
    ring

/-- Number of solutions of the local system at `p` (zero for `p = 0`). -/
private def blk7_cnt (k W b : ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  if h : p = 0 then 0 else
    letI : NeZero p := ⟨h⟩
    ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + blk7_lf k p s.1 z) + b = 0)).card : ℝ)

/-- Local density at `p`. -/
private def blk7_al (k W b : ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ) (p : ℕ)
    (A : Finset ↥S) : ℝ :=
  blk7_cnt k W b S v p A / (p : ℝ) ^ (2 * k)

private theorem blk7_cnt_eq (k W b : ℕ) (S : Finset (Fin k × (Fin k → Bool))) (v : ↥S → ℕ)
    (p : ℕ) [NeZero p] (A : Finset ↥S) :
    blk7_cnt k W b S v p A = ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
      (W : ZMod p) * ((v s : ZMod p) + blk7_lf k p s.1 z) + b = 0)).card : ℝ) := by
  unfold blk7_cnt
  simp only [NeZero.ne p, ↓reduceDIte]

/-- The local densities: `1`, `1/p`, `1/p^2`, and at most `1/p^2` beyond. -/
private theorem blk7_al_vals (k W b : ℕ) (hk : 2 ≤ k) (S : Finset (Fin k × (Fin k → Bool)))
    (hS : ∀ s ∈ S, s.2 s.1 = false) (v : ↥S → ℕ) (p : ℕ) (hp : p.Prime) (hkp : k < p)
    (hpW : ¬ p ∣ W) :
    blk7_al k W b S v p ∅ = 1 ∧
    (∀ A : Finset ↥S, A.card = 1 → blk7_al k W b S v p A = 1 / p) ∧
    (∀ A : Finset ↥S, A.card = 2 → blk7_al k W b S v p A = 1 / p ^ 2) ∧
    (∀ A : Finset ↥S, 3 ≤ A.card →
      0 ≤ blk7_al k W b S v p A ∧ blk7_al k W b S v p A ≤ 1 / p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpt : ((p : ℝ)) ^ (2 * k) ≠ 0 := pow_ne_zero _ hp0
  have hW : (W : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpW
  set e : ↥S → ZMod p := fun s => -(b : ZMod p) / W - v s with he
  have hcond : ∀ (s : ↥S) (z : Bool × Fin k → ZMod p),
      ((W : ZMod p) * ((v s : ZMod p) + blk7_lf k p s.1 z) + b = 0) ↔
        blk7_lf k p s.1 z = e s := fun s z => blk7_lin_iff _ _ _ _ hW
  have h1 : ∀ s : ↥S, ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      blk7_lf k p s.1 z = e s)).card : ℝ) * p = (p : ℝ) ^ (2 * k) := by
    intro s
    have := blk7_fiber_card (blk7_lfHom k p s.1) (blk7_lf_surj hp hkp hk s.1) (e s)
    rw [ZMod.card, blk7_card_X] at this
    exact_mod_cast this
  have h2 : ∀ s s' : ↥S, s ≠ s' → ((univ.filter (fun z : Bool × Fin k → ZMod p =>
      blk7_lf k p s.1 z = e s ∧ blk7_lf k p s'.1 z = e s')).card : ℝ) * p ^ 2 =
        (p : ℝ) ^ (2 * k) := by
    intro s s' hne
    have hne' : s.1 ≠ s'.1 := fun h => hne (Subtype.ext h)
    have := blk7_fiber_card (blk7_pairHom k p s.1 s'.1)
      (blk7_pair_surj hp hkp (hS _ s.2) (hS _ s'.2) hne') (e s, e s')
    rw [Fintype.card_prod, ZMod.card, blk7_card_X] at this
    have hf : (univ.filter (fun z : Bool × Fin k → ZMod p =>
        blk7_lf k p s.1 z = e s ∧ blk7_lf k p s'.1 z = e s')) =
        univ.filter (fun z => blk7_pairHom k p s.1 s'.1 z = (e s, e s')) := by
      apply Finset.filter_congr
      intro z _
      rw [Prod.ext_iff]
      rfl
    rw [hf]
    have : ((univ.filter (fun z => blk7_pairHom k p s.1 s'.1 z = (e s, e s'))).card : ℝ) *
        ((p : ℝ) * p) = (p : ℝ) ^ (2 * k) := by exact_mod_cast this
    rw [sq]
    exact this
  have hcnt : ∀ A : Finset ↥S, blk7_cnt k W b S v p A =
      ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ A,
        blk7_lf k p s.1 z = e s)).card : ℝ) := by
    intro A
    rw [blk7_cnt_eq]
    congr 2
    apply Finset.filter_congr
    intro z _
    exact forall₂_congr (fun s _ => hcond s z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s ∈ (∅ : Finset ↥S),
        blk7_lf k p s.1 z = e s)) = univ := by
      apply Finset.filter_true_of_mem
      intro z _ s hs
      exact absurd hs (Finset.notMem_empty s)
    rw [this, Finset.card_univ, blk7_card_X]
    push_cast
    exact div_self hpt
  · intro A hA
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hA
    unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s' ∈ ({s} : Finset ↥S),
        blk7_lf k p s'.1 z = e s')) = univ.filter (fun z => blk7_lf k p s.1 z = e s) := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_singleton, forall_eq]
    rw [this, div_eq_iff hpt, ← h1 s]
    field_simp
  · intro A hA
    obtain ⟨s, s', hne, rfl⟩ := Finset.card_eq_two.mp hA
    unfold blk7_al
    rw [hcnt]
    have : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ ({s, s'} : Finset ↥S),
        blk7_lf k p s''.1 z = e s'')) =
        univ.filter (fun z => blk7_lf k p s.1 z = e s ∧ blk7_lf k p s'.1 z = e s') := by
      apply Finset.filter_congr
      intro z _
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rw [this, div_eq_iff hpt, ← h2 s s' hne]
    field_simp
  · intro A hA
    obtain ⟨s, hs, s', hs', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    unfold blk7_al
    rw [hcnt]
    refine ⟨by positivity, ?_⟩
    have hsub : (univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        blk7_lf k p s''.1 z = e s'')) ⊆
        univ.filter (fun z => blk7_lf k p s.1 z = e s ∧ blk7_lf k p s'.1 z = e s') := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz s hs, hz s' hs'⟩
    have hle := Finset.card_le_card hsub
    have hle' : ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
        blk7_lf k p s''.1 z = e s'')).card : ℝ) ≤
        ((univ.filter (fun z => blk7_lf k p s.1 z = e s ∧ blk7_lf k p s'.1 z = e s')).card : ℝ) := by
      exact_mod_cast hle
    rw [div_le_iff₀ (by positivity)]
    have := h2 s s' hne
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
    calc ((univ.filter (fun z : Bool × Fin k → ZMod p => ∀ s'' ∈ A,
          blk7_lf k p s''.1 z = e s'')).card : ℝ)
        ≤ ((univ.filter (fun z => blk7_lf k p s.1 z = e s ∧
            blk7_lf k p s'.1 z = e s')).card : ℝ) := hle'
      _ = (p : ℝ) ^ (2 * k) / p ^ 2 := by rw [eq_div_iff hp2.ne']; exact this
      _ = 1 / (p : ℝ) ^ 2 * (p : ℝ) ^ (2 * k) := by ring

/-- Squarefree numbers divide whatever all their prime factors divide. -/
private theorem blk7_sqf_dvd {d M : ℕ} (hd : Squarefree d)
    (h : ∀ q, q.Prime → q ∣ d → q ∣ M) : d ∣ M := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).prime
  · intro q hq
    exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

/-- Expansion of a product of Selberg majorants over divisor tuples. -/
private theorem blk7_nu_expand {σ : Type*} [Fintype σ] [DecidableEq σ] (W R b : ℕ)
    (n : σ → ℕ) :
    ∏ s, selbergNu W R b (n s) =
      selbergG W R ^ Fintype.card σ *
        ∑ f ∈ Fintype.piFinset (fun _ : σ => selbergSupp W R ×ˢ selbergSupp W R),
          (∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2) *
            (if ∀ s, (f s).1 ∣ W * n s + b ∧ (f s).2 ∣ W * n s + b then 1 else 0) := by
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
  have h1 : ∀ s, selbergNu W R b (n s) =
      selbergG W R * ∑ q ∈ selbergSupp W R ×ˢ selbergSupp W R,
        selbergLam W R q.1 * selbergLam W R q.2 *
          (if q.1 ∣ W * n s + b ∧ q.2 ∣ W * n s + b then 1 else 0) := by
    intro s
    rw [selbergNu, hsq]
  rw [Finset.prod_congr rfl (fun s _ => h1 s), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Finset.prod_univ_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.prod_mul_distrib, Finset.prod_boole]
  simp only [Finset.mem_univ, true_imp_iff]

private def blk7_Pr (W R : ℕ) : Finset ℕ := (range (R + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ W)

private theorem blk7_mem_Pr {W R p : ℕ} : p ∈ blk7_Pr W R ↔ p ≤ R ∧ p.Prime ∧ ¬ p ∣ W := by
  simp only [blk7_Pr, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

private theorem blk7_supp_mem {W R d : ℕ} :
    d ∈ selbergSupp W R ↔ (1 ≤ d ∧ d ≤ R) ∧ Squarefree d ∧ Nat.Coprime d W := by
  simp only [selbergSupp, Finset.mem_filter, Finset.mem_Icc]

private theorem blk7_cover (W R : ℕ) :
    ∀ d ∈ selbergSupp W R, ∀ p, p.Prime → p ∣ d → p ∈ blk7_Pr W R := by
  intro d hd p hp hpd
  obtain ⟨⟨hd1, hdR⟩, _, hcop⟩ := blk7_supp_mem.mp hd
  refine blk7_mem_Pr.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hpd) hdR, hp, fun hpW => ?_⟩
  have h := Nat.dvd_gcd hpd hpW
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one h)

private theorem blk7_card_supp (W R : ℕ) : (selbergSupp W R).card ≤ R := by
  calc (selbergSupp W R).card ≤ (Finset.Icc 1 R).card := Finset.card_filter_le _ _
    _ = R := by rw [Nat.card_Icc]; omega

private theorem blk7_G_le (W R : ℕ) : selbergG W R ≤ R := by
  have h : selbergG W R = ∑ d ∈ selbergSupp W R, (1 : ℝ) / (d.totient : ℝ) := rfl
  rw [h]
  calc ∑ d ∈ selbergSupp W R, (1 : ℝ) / (d.totient : ℝ) ≤ ∑ _d ∈ selbergSupp W R, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := by have := (blk7_supp_mem.mp hd).1.1; omega
        have : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
        rw [div_le_one (by linarith)]
        exact this
    _ = ((selbergSupp W R).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ R := by exact_mod_cast blk7_card_supp W R

private theorem blk7_nu_le (W R b n : ℕ) : selbergNu W R b n ≤ (R : ℝ) ^ 3 := by
  have hG0 := selbergG_nonneg W R
  have hGR := blk7_G_le W R
  have hS : |selbergSum W R (W * n + b)| ≤ R := by
    unfold selbergSum
    calc |∑ d ∈ (selbergSupp W R).filter (fun d => d ∣ W * n + b), selbergLam W R d|
        ≤ ∑ d ∈ (selbergSupp W R).filter (fun d => d ∣ W * n + b), |selbergLam W R d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (selbergSupp W R).filter (fun d => d ∣ W * n + b), (1 : ℝ) :=
          Finset.sum_le_sum (fun d _ => abs_selbergLam_le_one W R d)
      _ ≤ ((selbergSupp W R).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ R := by exact_mod_cast blk7_card_supp W R
  unfold selbergNu
  have h2 : selbergSum W R (W * n + b) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  calc selbergG W R * selbergSum W R (W * n + b) ^ 2 ≤ (R : ℝ) * (R : ℝ) ^ 2 :=
        mul_le_mul hGR h2 (sq_nonneg _) (by positivity)
    _ = (R : ℝ) ^ 3 := by ring

/-- Conversion of the divisibility conditions into local conditions at the primes. -/
private theorem blk7_ind_conv (k W R b : ℕ) (S : Finset (Fin k × (Fin k → Bool)))
    (v : ↥S → ℕ) (n : ↥S → ℕ) (y : Bool × Fin k → ℕ)
    (hny : ∀ s, (n s : ℤ) = v s + blk7_lfZ k s.1 y)
    (f : ↥S → ℕ × ℕ) (hf : f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R)) :
    (if ∀ s, (f s).1 ∣ W * n s + b ∧ (f s).2 ∣ W * n s + b then (1 : ℝ) else 0) =
      ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty),
        (if ∀ s ∈ blk7_Sp p f, (W : ZMod p) *
          ((v s : ZMod p) + blk7_lf k p s.1 (fun i => (y i : ZMod p))) + b = 0 then 1 else 0) := by
  rw [Finset.prod_boole]
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    exact Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have hloc : ∀ (p : ℕ) (s : ↥S), (W : ZMod p) *
      ((v s : ZMod p) + blk7_lf k p s.1 (fun i => (y i : ZMod p))) + b = 0 ↔
        p ∣ W * n s + b := by
    intro p s
    rw [← ZMod.natCast_eq_zero_iff]
    have e1 : ((n s : ℕ) : ZMod p) = (v s : ZMod p) + blk7_lf k p s.1 (fun i => (y i : ZMod p)) := by
      rw [← blk7_lfZ_cast, ← Int.cast_natCast, hny s]
      push_cast
      rfl
    push_cast
    rw [e1]
  have hiff : (∀ s, (f s).1 ∣ W * n s + b ∧ (f s).2 ∣ W * n s + b) ↔
      ∀ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), ∀ s ∈ blk7_Sp p f,
        (W : ZMod p) * ((v s : ZMod p) + blk7_lf k p s.1 (fun i => (y i : ZMod p))) + b = 0 := by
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
      have key : ∀ q, q.Prime → q ∣ Nat.lcm (f s).1 (f s).2 → q ∣ W * n s + b := by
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
  by_cases hc : ∀ s, (f s).1 ∣ W * n s + b ∧ (f s).2 ∣ W * n s + b
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]

/-- The product of the active primes is at most `R^(2m)`. -/
private theorem blk7_D_le {k : ℕ} (W R : ℕ) (S : Finset (Fin k × (Fin k → Bool)))
    (f : ↥S → ℕ × ℕ) (hf : f ∈ Fintype.piFinset (fun _ => selbergSupp W R ×ˢ selbergSupp W R)) :
    ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), (p : ℝ) ≤
      (R : ℝ) ^ (2 * S.card) := by
  have hfs : ∀ s, (f s).1 ∈ selbergSupp W R ∧ (f s).2 ∈ selbergSupp W R := by
    intro s
    exact Finset.mem_product.mp (Fintype.mem_piFinset.mp hf s)
  have hdvd : ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), p ∣
      ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (blk7_mem_Pr.mp (Finset.mem_filter.mp hp).1).2.1.prime
    · intro p hp
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hp).2
      simp only [blk7_Sp, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact dvd_trans hs (Finset.dvd_prod_of_mem (fun s : ↥S => Nat.lcm (f s).1 (f s).2)
        (Finset.mem_univ s))
  have hne : ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro s _
    apply Nat.lcm_ne_zero
    · have := (blk7_supp_mem.mp (hfs s).1).1.1; omega
    · have := (blk7_supp_mem.mp (hfs s).2).1.1; omega
  have hle : ∏ s : ↥S, Nat.lcm (f s).1 (f s).2 ≤ ∏ _s : ↥S, R * R := by
    apply Finset.prod_le_prod
    intro s _
    calc Nat.lcm (f s).1 (f s).2 ≤ (f s).1 * (f s).2 := by
          apply Nat.le_of_dvd _ (Nat.lcm_dvd_mul _ _)
          have h1 := (blk7_supp_mem.mp (hfs s).1).1.1
          have h2 := (blk7_supp_mem.mp (hfs s).2).1.1
          positivity
      _ ≤ R * R := Nat.mul_le_mul (blk7_supp_mem.mp (hfs s).1).1.2
          (blk7_supp_mem.mp (hfs s).2).1.2
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hle
  have h4 : ∏ p ∈ (blk7_Pr W R).filter (fun p => (blk7_Sp p f).Nonempty), p ≤
      R ^ (2 * S.card) := by
    calc _ ≤ (R * R) ^ S.card := h3.trans hle
      _ = R ^ (2 * S.card) := by rw [← sq, ← pow_mul]
  rw [← Nat.cast_prod]
  exact_mod_cast h4

/-- Main estimate on one good translate. -/
private theorem blk7_good (k W R b L : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ W)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false)
    (v : ↥S → ℕ) (n : ↥S → (Bool × Fin k → ℕ) → ℕ)
    (hn : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + blk7_lfZ k s.1 y) :
    |(∑ y ∈ blk7_box (Bool × Fin k) L, ∏ s : ↥S, selbergNu W R b (n s y)) /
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
  set α := blk7_al k W b S v with hα
  set PI := Fintype.piFinset (fun _ : ↥S => supp ×ˢ supp) with hPI
  set wt : (↥S → ℕ × ℕ) → ℝ := fun f => ∏ s, selbergLam W R (f s).1 * selbergLam W R (f s).2
    with hwt
  set cf : (↥S → ℕ × ℕ) → (p : ℕ) → (Bool × Fin k → ZMod p) → ℝ := fun f p z =>
    if ∀ s ∈ blk7_Sp p f, (W : ZMod p) * ((v s : ZMod p) + blk7_lf k p s.1 z) + b = 0
      then 1 else 0 with hcf
  set Pf : (↥S → ℕ × ℕ) → Finset ℕ := fun f => Pr.filter (fun p => (blk7_Sp p f).Nonempty)
    with hPf
  set Bf : (↥S → ℕ × ℕ) → ℝ := fun f =>
    (∑ y ∈ box, ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p))) / (L : ℝ) ^ (2 * k) with hBf
  -- step 1: expansion
  have hexp : ∀ y ∈ box, ∏ s : ↥S, selbergNu W R b (n s y) =
      G ^ m * ∑ f ∈ PI, wt f * ∏ p ∈ Pf f, cf f p (fun i => (y i : ZMod p)) := by
    intro y hy
    rw [blk7_nu_expand W R b (fun s => n s y), hmσ]
    congr 1
    apply Finset.sum_congr rfl
    intro f hf
    congr 1
    exact blk7_ind_conv k W R b S v (fun s => n s y) y (fun s => hn s y hy) f hf
  have hsum : (∑ y ∈ box, ∏ s : ↥S, selbergNu W R b (n s y)) / (L : ℝ) ^ (2 * k) =
      G ^ m * ∑ f ∈ PI, wt f * Bf f := by
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc,
      Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    rw [hBf]
    dsimp only
    rw [← Finset.mul_sum, mul_div_assoc]
  -- step 2: each box average is close to the product of the local densities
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
        blk7_cnt k W b S v p (blk7_Sp p f) := by
      intro p _ _
      rw [blk7_cnt_eq, hcf]
      dsimp only
      rw [Finset.sum_boole]
    have h := blk7_box_crt L hL (Pf f) hPfP (cf f) hc
      (fun p => blk7_cnt k W b S v p (blk7_Sp p f)) hS'
    rw [blk7_card_idx] at h
    have hprod : ∏ p ∈ Pf f, blk7_cnt k W b S v p (blk7_Sp p f) / (p : ℝ) ^ (2 * k) =
        ∏ p ∈ Pr, α p (blk7_Sp p f) := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro p hp hpn
      have hemp : blk7_Sp p f = ∅ := by
        by_contra hne
        exact hpn (Finset.mem_filter.mpr ⟨hp, Finset.nonempty_iff_ne_empty.mpr hne⟩)
      rw [hemp]
      exact (blk7_al_vals k W b hk S hS v p (hPr p hp) (hPrk p hp)
        (blk7_mem_Pr.mp hp).2.2).1
    rw [hprod] at h
    have hD := blk7_D_le W R S f hf
    have h4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [h4] at h
    refine h.trans ?_
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_div_iff_of_pos_right hL0]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  -- step 3: collision
  have hvals := fun p hp => blk7_al_vals k W b hk S hS v p (hPr p hp) (hPrk p hp)
    (blk7_mem_Pr.mp hp).2.2
  have hcoll := blk7_collision (σ := ↥S) W R hR Pr hPr (blk7_cover W R) α
    (fun p hp => (hvals p hp).1) (fun p hp => (hvals p hp).2.1)
    (fun p hp => (hvals p hp).2.2.1) (fun p hp => (hvals p hp).2.2.2)
  rw [hmσ] at hcoll
  -- step 4: error of the box averages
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

/-- Translates with an offset close to `0` mod `N` are rare. -/
private theorem blk7_bad_one (k N C : ℕ) [NeZero N] (hN : N.Prime) (hkN : k < N) (hk : 2 ≤ k)
    (s : Fin k × (Fin k → Bool)) :
    ((univ.filter (fun A : Bool × Fin k → ZMod N =>
        (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C)).card : ℝ) * N ≤
      2 * C * (N : ℝ) ^ (2 * k) := by
  set P : ZMod N → Prop := fun u => u.val < C ∨ N ≤ u.val + C with hP
  have hfib : ∀ u, (univ.filter (fun A => blk7_lfHom k N s A = u)).card * N = N ^ (2 * k) := by
    intro u
    have := blk7_fiber_card (blk7_lfHom k N s) (blk7_lf_surj hN hkN hk s) u
    rw [ZMod.card, blk7_card_X] at this
    exact this
  have h1 : (univ.filter (fun A => P (blk7_lf k N s A))).card =
      ∑ u ∈ univ.filter P, (univ.filter (fun A => blk7_lfHom k N s A = u)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := blk7_lf k N s) (t := univ.filter P)]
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
        have h' : blk7_lf k N s A = u := h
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
  have h3 : (univ.filter (fun A => P (blk7_lf k N s A))).card * N =
      (univ.filter P).card * N ^ (2 * k) := by
    rw [h1, Finset.sum_mul, Finset.sum_congr rfl (fun u _ => hfib u), Finset.sum_const,
      smul_eq_mul]
  have h4 : (univ.filter (fun A => P (blk7_lf k N s A))).card * N ≤ 2 * C * N ^ (2 * k) := by
    rw [h3]
    exact Nat.mul_le_mul_right _ h2
  exact_mod_cast h4

/-! ### blk7, part E: averaging over translates and the parameters -/

private theorem blk7_val_add {N : ℕ} [NeZero N] (u : ZMod N) (z : ℤ)
    (h0 : 0 ≤ (u.val : ℤ) + z) (h1 : (u.val : ℤ) + z < N) :
    ((u + (z : ZMod N)).val : ℤ) = (u.val : ℤ) + z := by
  have : u + (z : ZMod N) = (((u.val : ℤ) + z : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

private theorem blk7_translate {ι : Type*} [Fintype ι] [DecidableEq ι] (N L : ℕ) [NeZero N]
    (g : (ι → ZMod N) → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ∑ X, g X =
      ∑ A : ι → ZMod N, ∑ y ∈ blk7_box ι L, g (A + fun i => (y i : ZMod N)) := by
  rw [Finset.sum_comm]
  have h : ∀ y : ι → ℕ, ∑ A : ι → ZMod N, g (A + fun i => (y i : ZMod N)) = ∑ X, g X := by
    intro y
    exact Fintype.sum_equiv (Equiv.addRight (fun i => (y i : ZMod N))) _ _ (fun A => rfl)
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_const, blk7_box_card, nsmul_eq_mul]
  push_cast
  ring

private theorem blk7_bridge (k N : ℕ) [NeZero N] (S : Finset (Fin k × (Fin k → Bool)))
    (ν : ZMod N → ℝ) :
    ∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N, ∏ s ∈ S, ν (gtForm k s.1 (selPt s.2 x0 x1)) =
      ∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, ν (blk7_lf k N s X) := by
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

private theorem blk7_expo_pos (k : ℕ) (hk : 1 ≤ k) : (0 : ℝ) < (gtExpo k : ℝ) := by
  unfold gtExpo
  have : 0 < 16 * k * 2 ^ k := by positivity
  exact_mod_cast this

private theorem blk7_R_pow_le (k N : ℕ) (hk : 1 ≤ k) : (gtR k N) ^ gtExpo k ≤ N := by
  have he := blk7_expo_pos k hk
  have h1 : ((gtR k N : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
    unfold gtR
    exact Nat.floor_le (by positivity)
  have h2 : ((gtR k N : ℕ) : ℝ) ^ (gtExpo k) ≤
      ((N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))) ^ (gtExpo k) :=
    pow_le_pow_left₀ (by positivity) h1 _
  rw [← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at h2
  exact_mod_cast h2

private theorem blk7_R_ge (k N R₀ : ℕ) (hk : 1 ≤ k) (hN : R₀ ^ gtExpo k ≤ N) :
    R₀ ≤ gtR k N := by
  have he := blk7_expo_pos k hk
  unfold gtR
  apply Nat.le_floor
  have h1 : (R₀ : ℝ) ^ (gtExpo k) ≤ (N : ℝ) := by exact_mod_cast hN
  calc (R₀ : ℝ) = ((R₀ : ℝ) ^ ((gtExpo k : ℕ) : ℝ)) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel he.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) := by
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [Real.rpow_natCast]
        exact h1

/-- Euler product over primes beyond `w`. -/
private theorem blk7_euler (w R : ℕ) (hw : 4 ≤ w) (K : ℝ) (hK : 0 ≤ K) (hKw : 2 * K ≤ w)
    (Pr : Finset ℕ) (hPr : Pr ⊆ (Finset.Ioc w R).filter Nat.Prime) :
    ∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2) - 1 ≤ 4 * K / w := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hsum : ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / w := by
    calc ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (Finset.Ioc w R).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hPr (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.Ioc w R).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          apply one_div_le_one_div_of_le (by nlinarith)
          nlinarith
      _ ≤ 2 / w := TZPS.sum_inv_prime_sub_one_sq_le w R hw
  set x := ∑ p ∈ Pr, K / (p : ℝ) ^ 2 with hxdef
  have hx : x ≤ 2 * K / w := by
    calc x = K * ∑ p ∈ Pr, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [hxdef, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ ≤ K * (2 / w) := mul_le_mul_of_nonneg_left hsum hK
      _ = 2 * K / w := by ring
  have hprod : ∏ p ∈ Pr, (1 + K / (p : ℝ) ^ 2) ≤ Real.exp x := by
    rw [hxdef, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p _
      positivity
    · intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hx0 : 0 ≤ x := Finset.sum_nonneg (fun p _ => by positivity)
  have hx1 : x ≤ 1 := by
    refine hx.trans ?_
    rw [div_le_one hw0]
    exact hKw
  have hexp : Real.exp x ≤ 1 + 2 * x := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    have h2 : x ^ 2 ≤ x := by nlinarith
    have h3 := (abs_le.mp h).2
    linarith
  have : 4 * K / w = 2 * (2 * K / w) := by ring
  linarith

/-- Averaging over translates: good translates carry the main term, bad ones are rare. -/
private theorem blk7_avg (k w N b : ℕ) [NeZero N] (hN : N.Prime) (hk : 2 ≤ k) (hkN : k < N)
    (hR : 1 ≤ gtR k N) (L : ℕ) (hL : 1 ≤ L)
    (hW : ∀ p, p.Prime → p ≤ k → p ∣ gtW w)
    (S : Finset (Fin k × (Fin k → Bool))) (hS : ∀ s ∈ S, s.2 s.1 = false) :
    |(∑ X : Bool × Fin k → ZMod N, ∏ s ∈ S, gtNu k w N b (blk7_lf k N s X)) /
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
  set g : (Bool × Fin k → ZMod N) → ℝ := fun X => ∏ s : ↥S, gtNu k w N b (blk7_lf k N s.1 X)
    with hg
  have hgX : ∀ X, ∏ s ∈ S, gtNu k w N b (blk7_lf k N s X) = g X := fun X => by
    rw [hg]
    exact (Finset.prod_coe_sort S (fun s => gtNu k w N b (blk7_lf k N s X))).symm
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
  -- the pointwise bounds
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
  -- good translates
  set good : (Bool × Fin k → ZMod N) → Prop := fun A =>
    ∀ s : ↥S, C ≤ (blk7_lf k N s.1 A).val ∧ (blk7_lf k N s.1 A).val + C < N with hgood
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
    set v : ↥S → ℕ := fun s => (blk7_lf k N s.1 A).val with hv
    set n : ↥S → (Bool × Fin k → ℕ) → ℕ := fun s y =>
      (blk7_lf k N s.1 (A + fun i => (y i : ZMod N))).val with hn
    have hnv : ∀ s y, y ∈ blk7_box (Bool × Fin k) L → (n s y : ℤ) = v s + blk7_lfZ k s.1 y := by
      intro s y hy
      have hY := blk7_mem_box.mp hy
      have habs := blk7_lfZ_abs_le k L s.1 y hY
      rw [abs_le] at habs
      obtain ⟨hA1, hA2⟩ := hA s
      have e1 : blk7_lf k N s.1 (A + fun i => (y i : ZMod N)) =
          blk7_lf k N s.1 A + ((blk7_lfZ k s.1 y : ℤ) : ZMod N) := by
        rw [blk7_lf_add, blk7_lfZ_cast]
      rw [hn, hv]
      dsimp only
      rw [e1]
      apply blk7_val_add
      · have : ((C : ℕ) : ℤ) ≤ ((blk7_lf k N s.1 A).val : ℤ) := by exact_mod_cast hA1
        rw [hC] at this
        linarith
      · have : ((blk7_lf k N s.1 A).val : ℤ) + ((C : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hA2
        rw [hC] at this
        linarith
    have := blk7_good k W R b L hk hR hL hW S hS v n hnv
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
  -- counting bad translates
  have hbad : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N ≤
      (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
    have hsub : univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A) ⊆
        S.biUnion (fun s => univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C)) := by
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
        (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C))
    have h3 : ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) ≤
        ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    calc ((univ.filter (fun A : Bool × Fin k → ZMod N => ¬ good A)).card : ℝ) * N
        ≤ (∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C)).card : ℝ)) * N :=
          mul_le_mul_of_nonneg_right h3 hNpos.le
      _ = ∑ s ∈ S, ((univ.filter (fun A : Bool × Fin k → ZMod N =>
          (blk7_lf k N s A).val < C ∨ N ≤ (blk7_lf k N s A).val + C)).card : ℝ) * N :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _s ∈ S, 2 * (C : ℝ) * (N : ℝ) ^ (2 * k) := by
          apply Finset.sum_le_sum
          intro s _
          exact blk7_bad_one k N C hN hkN hk s
      _ = (m : ℝ) * (2 * (C : ℝ)) * (N : ℝ) ^ (2 * k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  -- combine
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

/-- The Selberg majorant satisfies the `k`-linear forms condition. -/
theorem gtNu_linear_forms (k : ℕ) (hk : 3 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
      ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
        LinearForms k N (gtNu k w N b) η := by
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
  refine ⟨R₀ ^ gtExpo k + k + 1, fun N _ hN hN₀ b _ _ => ?_⟩
  refine ⟨fun x => selbergNu_nonneg _ _ _ _, fun S hS => ?_⟩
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
  rw [blk7_bridge k N S (gtNu k w N b)]
  refine (blk7_avg k w N b hN hk2 hkN hR1 L hL1 hW S hS).trans ?_
  -- numerics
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
  -- (n1) Euler product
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
  -- (n2) box error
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
  -- (n3) bad translates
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
end GreenTao
