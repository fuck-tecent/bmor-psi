import Mathlib
import Conjectures.Erdos.SkolemActiveSubsum
import Conjectures.Erdos.SkolemExplicitHeightGap
import Conjectures.Erdos.SkolemOrbitContact
import Conjectures.Erdos.SkolemOrbitIndex.UniformRadical

namespace SkolemOrbitIndexAux

private def gapN (D : ℕ) : ℕ :=
  D * (2 * 6 ^ D + 1) ^ (D + 1)

private lemma computable_gapN : Computable gapN := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : Primrec (fun D : ℕ => 6 ^ D) := hpow.comp (Primrec.const 6) Primrec.id
  have h2 : Primrec (fun D : ℕ => 2 * 6 ^ D + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) h1) (Primrec.const 1)
  have h3 : Primrec (fun D : ℕ => (2 * 6 ^ D + 1) ^ (D + 1)) :=
    hpow.comp h2 (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
  have h4 : Primrec gapN := Primrec.nat_mul.comp Primrec.id h3
  exact h4.to_comp

private def maxPrefix (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  Nat.rec (f (0, p.2)) (fun k ih => ih + (f (k + 1, p.2) - ih)) p.1

private lemma computable_maxPrefix {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (maxPrefix f) := by
  unfold maxPrefix
  have hbase : Computable (fun p : ℕ × ℕ => f (0, p.2)) :=
    hf.comp (Computable.pair (Computable.const 0) Computable.snd)
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 + (f (q.1 + 1, p.2) - q.2)) := by
    apply Computable₂.mk
    have hD : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.2) :=
      Computable.snd.comp Computable.fst
    have hk1 : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.1 + 1) :=
      Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 1)
    have hih : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.2.2) :=
      Computable.snd.comp Computable.snd
    have hfval : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => f (x.2.1 + 1, x.1.2)) :=
      hf.comp (Computable.pair hk1 hD)
    have hsub : Computable (fun x : (ℕ × ℕ) × (ℕ × ℕ) => f (x.2.1 + 1, x.1.2) - x.2.2) :=
      Primrec.nat_sub.to_comp.comp hfval hih
    exact Primrec.nat_add.to_comp.comp hih hsub
  exact Computable.nat_rec Computable.fst hbase hstep

private lemma le_maxPrefix (f : ℕ × ℕ → ℕ) (D s m : ℕ) (hm : m ≤ s) :
    f (m, D) ≤ maxPrefix f (s, D) := by
  induction s with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact le_rfl
  | succ k ih =>
    change f (m, D) ≤ maxPrefix f (k, D) + (f (k + 1, D) - maxPrefix f (k, D))
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · omega
    · have := ih (by omega)
      omega

private lemma logHeight₁_div_le_logHeight {K : Type} [Field K] [NumberField K]
    {m : ℕ} (y : Fin m → K) (i0 i1 : Fin m) (hy1 : y i1 ≠ 0) :
    Height.logHeight₁ (y i0 / y i1) ≤ Height.logHeight y := by
  have h1 : Height.logHeight₁ (y i0 / y i1) = Height.logHeight ![y i0 / y i1, (1 : K)] :=
    Height.logHeight₁_eq_logHeight (y i0 / y i1)
  have h2 : Height.logHeight ![y i0 / y i1, (1 : K)] =
      Height.logHeight (y i1 • ![y i0 / y i1, (1 : K)]) :=
    (Height.logHeight_smul_eq_logHeight ![y i0 / y i1, (1 : K)] hy1).symm
  have h3 : y i1 • ![y i0 / y i1, (1 : K)] = y ∘ ![i0, i1] := by
    ext j
    fin_cases j
    · simp [mul_div_cancel₀ _ hy1]
    · simp
  rw [h1, h2, h3]
  exact Height.logHeight_comp_le ![i0, i1] y

end SkolemOrbitIndexAux

theorem Conjectures.Erdos.SkolemOrbitIndex : (by
  classical
  exact
    ∃ C : ℕ × ℕ → ℕ, Computable C ∧
    ∀ D : ℕ, 1 ≤ D →
    ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ D →
    ∀ (s n : ℕ) (a b : Fin s → K), (∀ i, a i ≠ 0) →
    (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (a i)^q ≠ (a j)^q) →
    (∑ i, b i * (a i)^n) = 0 → (∃ i, b i ≠ 0) →
    (n : ℝ) ≤ (C (s,D) : ℝ) *
      (1 + (Real.log |(NumberField.discr K : ℝ)| +
        ∑ i, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) / (Module.finrank ℚ K : ℝ))) := by
  classical
  obtain ⟨A, B, hA_comp, hB_comp, hUR⟩ := SkolemOrbitIndexUR.uniformRadical
  let Amax : ℕ × ℕ → ℕ := SkolemOrbitIndexAux.maxPrefix A
  let Bmax : ℕ × ℕ → ℕ := SkolemOrbitIndexAux.maxPrefix B
  let C : ℕ × ℕ → ℕ := fun p => SkolemOrbitIndexAux.gapN p.2 * (2 * Amax p + Bmax p + 1)
  have hAmax_comp : Computable Amax := SkolemOrbitIndexAux.computable_maxPrefix hA_comp
  have hBmax_comp : Computable Bmax := SkolemOrbitIndexAux.computable_maxPrefix hB_comp
  have hC_comp : Computable C := by
    have hgap : Computable (fun p : ℕ × ℕ => SkolemOrbitIndexAux.gapN p.2) :=
      SkolemOrbitIndexAux.computable_gapN.comp Computable.snd
    have h2A : Computable (fun p : ℕ × ℕ => 2 * Amax p) :=
      Primrec.nat_mul.to_comp.comp (Computable.const 2) hAmax_comp
    have h2AB : Computable (fun p : ℕ × ℕ => 2 * Amax p + Bmax p) :=
      Primrec.nat_add.to_comp.comp h2A hBmax_comp
    have h2AB1 : Computable (fun p : ℕ × ℕ => 2 * Amax p + Bmax p + 1) :=
      Primrec.nat_add.to_comp.comp h2AB (Computable.const 1)
    exact Primrec.nat_mul.to_comp.comp hgap h2AB1
  refine ⟨C, hC_comp, ?_⟩
  intro D hD K _ _ hdeg s n a b ha_ne hnt hsum hb_ex
  let x : Fin s → K := fun i => b i * (a i) ^ n
  have hx_ex : ∃ i, x i ≠ 0 := by
    obtain ⟨i, hi⟩ := hb_ex
    exact ⟨i, mul_ne_zero hi (pow_ne_zero n (ha_ne i))⟩
  obtain ⟨m, hm2, hms, f, hf_ne, hf_sum, hf_min⟩ :=
    Conjectures.Erdos.SkolemActiveSubsum K s x hsum hx_ex
  let y : Fin m → K := fun j => x (f j)
  have hy_ne : ∀ j, y j ≠ 0 := hf_ne
  have hab_f : ∀ j, a (f j) ≠ 0 ∧ b (f j) ≠ 0 := by
    intro j
    have hxj : b (f j) * (a (f j)) ^ n ≠ 0 := hy_ne j
    exact ⟨ha_ne (f j), left_ne_zero_of_mul hxj⟩
  let e : ℝ := (Module.finrank ℚ K : ℝ)
  have he_pos : (0 : ℝ) < e := by
    dsimp only [e]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨T, hT_iff, hT_bound⟩ := hUR m D hm2 hD K hdeg y hy_ne hf_sum hf_min
  have hT_contact :
      (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) ≤
        2 * ∑ j : Fin m, (Height.logHeight₁ (a (f j)) + Height.logHeight₁ (b (f j))) :=
    Conjectures.Erdos.SkolemOrbitContact K m n (fun j => a (f j)) (fun j => b (f j))
      hab_f T (fun w hw => (hT_iff w).mp hw)
  have hH_nn : ∀ i : Fin s, 0 ≤ Height.logHeight₁ (a i) + Height.logHeight₁ (b i) :=
    fun i => by
      exact add_nonneg (Real.log_nonneg (Height.one_le_mulHeight₁ _))
        (Real.log_nonneg (Height.one_le_mulHeight₁ _))
  let Hab : ℝ := ∑ i : Fin s, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))
  have hHab_nn : 0 ≤ Hab := Finset.sum_nonneg fun i _ => hH_nn i
  have hsum_f_le : (∑ j : Fin m, (Height.logHeight₁ (a (f j)) + Height.logHeight₁ (b (f j)))) ≤ Hab := by
    have hmap : (∑ j : Fin m, (Height.logHeight₁ (a (f j)) + Height.logHeight₁ (b (f j)))) =
        ∑ i ∈ Finset.univ.map f, (Height.logHeight₁ (a i) + Height.logHeight₁ (b i)) := by
      rw [Finset.sum_map]
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hH_nn i)
  have hT_le_Hab :
      (∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) ≤ 2 * Hab / e := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hT_contact.trans (by linarith)) he_pos.le
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hfi01 : f i0 ≠ f i1 := fun h => hi01 (f.injective h)
  let r : K := a (f i0) / a (f i1)
  have hr_ne : r ≠ 0 := div_ne_zero (hab_f i0).1 (hab_f i1).1
  have hr_nt : ∀ q : ℕ, 1 ≤ q → r ^ q ≠ 1 := by
    intro q hq h1
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero q (hab_f i1).1)] at h1
    exact hnt (f i0) (f i1) hfi01 q hq h1
  have hgap : e ≤ (SkolemOrbitIndexAux.gapN D : ℝ) * Height.logHeight₁ r :=
    Conjectures.Erdos.SkolemExplicitHeightGap D hD K hdeg r hr_ne hr_nt
  have hrn_eq : r ^ n = (y i0 / y i1) * (b (f i1) * (b (f i0))⁻¹) := by
    dsimp only [r, y, x]
    have ha1 : a (f i1) ≠ 0 := (hab_f i1).1
    have hb0 : b (f i0) ≠ 0 := (hab_f i0).2
    have hb1 : b (f i1) ≠ 0 := (hab_f i1).2
    rw [div_pow]
    field_simp [ha1, hb0, hb1]
  have hnr_le : (n : ℝ) * Height.logHeight₁ r ≤
      Height.logHeight y + Height.logHeight₁ (b (f i1)) + Height.logHeight₁ (b (f i0)) := by
    calc
      (n : ℝ) * Height.logHeight₁ r = Height.logHeight₁ (r ^ n) :=
        (Height.logHeight₁_pow r n).symm
      _ = Height.logHeight₁ ((y i0 / y i1) * (b (f i1) * (b (f i0))⁻¹)) := by rw [hrn_eq]
      _ ≤ Height.logHeight₁ (y i0 / y i1) + Height.logHeight₁ (b (f i1) * (b (f i0))⁻¹) :=
        Height.logHeight₁_mul_le _ _
      _ ≤ Height.logHeight₁ (y i0 / y i1) +
            (Height.logHeight₁ (b (f i1)) + Height.logHeight₁ ((b (f i0))⁻¹)) := by
        linarith [Height.logHeight₁_mul_le (b (f i1)) ((b (f i0))⁻¹)]
      _ = Height.logHeight₁ (y i0 / y i1) +
            Height.logHeight₁ (b (f i1)) + Height.logHeight₁ (b (f i0)) := by
        rw [Height.logHeight₁_inv]
        ring
      _ ≤ Height.logHeight y + Height.logHeight₁ (b (f i1)) + Height.logHeight₁ (b (f i0)) := by
        linarith [SkolemOrbitIndexAux.logHeight₁_div_le_logHeight y i0 i1 (hy_ne i1)]
  have hb_pair_le : Height.logHeight₁ (b (f i1)) + Height.logHeight₁ (b (f i0)) ≤ Hab := by
    have hpair : (Height.logHeight₁ (a (f i0)) + Height.logHeight₁ (b (f i0))) +
        (Height.logHeight₁ (a (f i1)) + Height.logHeight₁ (b (f i1))) =
        ∑ i ∈ ({f i0, f i1} : Finset (Fin s)), (Height.logHeight₁ (a i) + Height.logHeight₁ (b i)) := by
      rw [Finset.sum_pair hfi01]
    have hsub : (∑ i ∈ ({f i0, f i1} : Finset (Fin s)),
        (Height.logHeight₁ (a i) + Height.logHeight₁ (b i))) ≤ Hab :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hH_nn i)
    have ha0_nn : 0 ≤ Height.logHeight₁ (a (f i0)) := Real.log_nonneg (Height.one_le_mulHeight₁ _)
    have ha1_nn : 0 ≤ Height.logHeight₁ (a (f i1)) := Real.log_nonneg (Height.one_le_mulHeight₁ _)
    linarith
  have hnr_le_Hab : (n : ℝ) * Height.logHeight₁ r ≤ Height.logHeight y + Hab := by linarith
  have hL_nn : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs (NumberField.discr_ne_zero K)
    exact_mod_cast h1
  let L : ℝ := Real.log |(NumberField.discr K : ℝ)|
  have hA_le : (A (m, D) : ℝ) ≤ (Amax (s, D) : ℝ) := by
    exact_mod_cast SkolemOrbitIndexAux.le_maxPrefix A D s m hms
  have hB_le : (B (m, D) : ℝ) ≤ (Bmax (s, D) : ℝ) := by
    exact_mod_cast SkolemOrbitIndexAux.le_maxPrefix B D s m hms
  have hA_nn : (0 : ℝ) ≤ (A (m, D) : ℝ) := Nat.cast_nonneg _
  have hAmax_nn : (0 : ℝ) ≤ (Amax (s, D) : ℝ) := Nat.cast_nonneg _
  have hBmax_nn : (0 : ℝ) ≤ (Bmax (s, D) : ℝ) := Nat.cast_nonneg _
  have hN_pos : (0 : ℝ) < (SkolemOrbitIndexAux.gapN D : ℝ) := by
    have hN : 0 < SkolemOrbitIndexAux.gapN D := by
      unfold SkolemOrbitIndexAux.gapN
      positivity
    exact_mod_cast hN
  have hdiv_bound : (n : ℝ) * (Height.logHeight₁ r / e) ≤
      ((2 * Amax (s, D) + Bmax (s, D) + 1 : ℕ) : ℝ) * (1 + (L + Hab) / e) := by
    have h1 : (n : ℝ) * (Height.logHeight₁ r / e) ≤ Height.logHeight y / e + Hab / e := by
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hnr_le_Hab he_pos.le
    have h2 : Height.logHeight y / e ≤
        (A (m, D) : ℝ) * (L / e + 2 * Hab / e) + (B (m, D) : ℝ) := by
      have := hT_bound
      have hmul : (A (m, D) : ℝ) *
          (L / e + ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) ≤
          (A (m, D) : ℝ) * (L / e + 2 * Hab / e) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hT_le_Hab) hA_nn
      dsimp only [L, e] at hmul ⊢
      linarith
    have h3 : (A (m, D) : ℝ) * (L / e + 2 * Hab / e) ≤
        (Amax (s, D) : ℝ) * (2 * ((L + Hab) / e)) := by
      have hLH : L / e + 2 * Hab / e ≤ 2 * ((L + Hab) / e) := by
        have hLe : 0 ≤ L / e := div_nonneg hL_nn he_pos.le
        rw [add_div, mul_div_assoc]
        linarith
      have hpos_rhs : 0 ≤ 2 * ((L + Hab) / e) := by
        have := div_nonneg (add_nonneg hL_nn hHab_nn) he_pos.le
        linarith
      exact (mul_le_mul_of_nonneg_left hLH hA_nn).trans
        (mul_le_mul_of_nonneg_right hA_le hpos_rhs)
    have h4 : Hab / e ≤ (L + Hab) / e := by
      have hLe : 0 ≤ L / e := div_nonneg hL_nn he_pos.le
      rw [add_div]
      linarith
    have hLH_nn : 0 ≤ (L + Hab) / e := div_nonneg (add_nonneg hL_nn hHab_nn) he_pos.le
    push_cast
    nlinarith
  have h1_le : (1 : ℝ) ≤ (SkolemOrbitIndexAux.gapN D : ℝ) * (Height.logHeight₁ r / e) := by
    rw [← mul_div_assoc, one_le_div he_pos]
    exact hgap
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hC_cast : (C (s, D) : ℝ) =
      (SkolemOrbitIndexAux.gapN D : ℝ) * ((2 * Amax (s, D) + Bmax (s, D) + 1 : ℕ) : ℝ) := by
    dsimp only [C]
    push_cast
    ring
  rw [hC_cast]
  calc
    (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) * ((SkolemOrbitIndexAux.gapN D : ℝ) * (Height.logHeight₁ r / e)) :=
      mul_le_mul_of_nonneg_left h1_le hn_nn
    _ = (SkolemOrbitIndexAux.gapN D : ℝ) * ((n : ℝ) * (Height.logHeight₁ r / e)) := by ring
    _ ≤ (SkolemOrbitIndexAux.gapN D : ℝ) *
          (((2 * Amax (s, D) + Bmax (s, D) + 1 : ℕ) : ℝ) * (1 + (L + Hab) / e)) :=
      mul_le_mul_of_nonneg_left hdiv_bound hN_pos.le
    _ = (SkolemOrbitIndexAux.gapN D : ℝ) * ((2 * Amax (s, D) + Bmax (s, D) + 1 : ℕ) : ℝ) *
          (1 + (L + Hab) / e) := by ring
