import Mathlib

private def gaussGe (p : ℕ) (w : ℤ) (f : Polynomial ℚ) : Prop :=
  ∀ d : ℕ, f.coeff d = 0 ∨ w ≤ padicValRat p (f.coeff d)

private lemma gaussGe_zero (p : ℕ) (w : ℤ) : gaussGe p w 0 := by
  intro d; left; simp

private lemma gaussGe_mono {p : ℕ} {w₁ w₂ : ℤ} {f : Polynomial ℚ}
    (hw : w₁ ≤ w₂) (hf : gaussGe p w₂ f) : gaussGe p w₁ f := by
  intro d
  rcases hf d with h0 | hle
  · exact Or.inl h0
  · exact Or.inr (le_trans hw hle)

private lemma gaussGe_neg {p : ℕ} {w : ℤ} {f : Polynomial ℚ}
    (hf : gaussGe p w f) : gaussGe p w (-f) := by
  intro d
  rw [Polynomial.coeff_neg]
  rcases hf d with h0 | hle
  · left; simp [h0]
  · right; rwa [padicValRat.neg]

private lemma gaussGe_add {p : ℕ} [Fact p.Prime] {w : ℤ} {f g : Polynomial ℚ}
    (hf : gaussGe p w f) (hg : gaussGe p w g) : gaussGe p w (f + g) := by
  intro d
  rw [Polynomial.coeff_add]
  by_cases hfg : f.coeff d + g.coeff d = 0
  · exact Or.inl hfg
  · right
    rcases hf d with hf0 | hfw
    · rw [hf0, zero_add] at hfg ⊢
      rcases hg d with hg0 | hgw
      · exact absurd hg0 hfg
      · exact hgw
    · rcases hg d with hg0 | hgw
      · rw [hg0, add_zero] at hfg ⊢
        exact hfw
      · exact le_trans (le_min hfw hgw) (padicValRat.min_le_padicValRat_add hfg)

private lemma gaussGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {w : ℤ}
    (f : ι → Polynomial ℚ) (hf : ∀ i ∈ s, gaussGe p w (f i)) :
    gaussGe p w (Finset.sum s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussGe_zero p w
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact gaussGe_add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma gaussGe_mul {p : ℕ} [Fact p.Prime] {w₁ w₂ : ℤ} {f g : Polynomial ℚ}
    (hf : gaussGe p w₁ f) (hg : gaussGe p w₂ g) : gaussGe p (w₁ + w₂) (f * g) := by
  intro d
  rw [Polynomial.coeff_mul]
  have hsum : ∀ s : Finset (ℕ × ℕ),
      (∀ x ∈ s, f.coeff x.1 * g.coeff x.2 = 0 ∨ w₁ + w₂ ≤ padicValRat p (f.coeff x.1 * g.coeff x.2)) →
      Finset.sum s (fun x => f.coeff x.1 * g.coeff x.2) = 0 ∨
        w₁ + w₂ ≤ padicValRat p (Finset.sum s (fun x => f.coeff x.1 * g.coeff x.2)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; left; simp
    | insert a t ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      have h1 := hs a (Finset.mem_insert_self a t)
      have h2 := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      by_cases htot : f.coeff a.1 * g.coeff a.2 + Finset.sum t (fun x => f.coeff x.1 * g.coeff x.2) = 0
      · exact Or.inl htot
      · right
        rcases h1 with h10 | h1w
        · rw [h10, zero_add] at htot ⊢
          exact h2.resolve_left htot
        · rcases h2 with h20 | h2w
          · rw [h20, add_zero] at htot ⊢
            exact h1w
          · exact le_trans (le_min h1w h2w) (padicValRat.min_le_padicValRat_add htot)
  apply hsum
  intro x _
  rcases hf x.1 with h10 | h1w
  · left; simp [h10]
  · rcases hg x.2 with h20 | h2w
    · left; simp [h20]
    · by_cases h1z : f.coeff x.1 = 0
      · left; simp [h1z]
      · by_cases h2z : g.coeff x.2 = 0
        · left; simp [h2z]
        · right
          rw [padicValRat.mul h1z h2z]
          linarith

private lemma gaussGe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (w : ι → ℤ) (f : ι → Polynomial ℚ) (hf : ∀ i ∈ s, gaussGe p (w i) (f i)) :
    gaussGe p (Finset.sum s w) (Finset.prod s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    intro d
    rw [Polynomial.coeff_one]
    split_ifs with hd
    · right; simp
    · left; rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact gaussGe_mul (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma gaussGe_C_int {p : ℕ} [Fact p.Prime] (z : ℤ) :
    gaussGe p 0 (Polynomial.C (z : ℚ)) := by
  intro d
  rw [Polynomial.coeff_C]
  split_ifs with hd
  · by_cases hz : (z : ℚ) = 0
    · left; exact hz
    · right
      have hzZ : z ≠ 0 := by exact_mod_cast hz
      rw [padicValRat.of_int]
      exact Int.natCast_nonneg _
  · left; rfl

private lemma gaussGe_C_pow_p {p : ℕ} [Fact p.Prime] (a : ℕ) :
    gaussGe p (a : ℤ) (Polynomial.C ((p : ℚ) ^ a)) := by
  induction a with
  | zero =>
    simpa using gaussGe_C_int (p := p) 1
  | succ k ih =>
    have h1 : gaussGe p 1 (Polynomial.C (p : ℚ)) := by
      intro d
      rw [Polynomial.coeff_C]
      split_ifs with hd
      · right
        rw [padicValRat.self (Fact.out : p.Prime).one_lt]
      · left; rfl
    have heq : Polynomial.C ((p : ℚ) ^ (k + 1)) = Polynomial.C ((p : ℚ) ^ k) * Polynomial.C (p : ℚ) := by
      rw [pow_succ, map_mul]
    rw [heq]
    simpa [Nat.cast_add, Nat.cast_one] using gaussGe_mul ih h1

private lemma gaussGe_zsmul_int {p : ℕ} [Fact p.Prime] {w : ℤ} {f : Polynomial ℚ}
    (s : ℤ) (hf : gaussGe p w f) : gaussGe p w (s • f) := by
  have heq : s • f = Polynomial.C (s : ℚ) * f := by
    ext d; simp
  rw [heq]
  simpa using gaussGe_mul (gaussGe_C_int (p := p) s) hf

private lemma gaussGe_det_nonneg {p : ℕ} [Fact p.Prime] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (hM : ∀ i j : Fin n, gaussGe p 0 (M i j)) :
    gaussGe p 0 (Matrix.det M) := by
  rw [Matrix.det_apply]
  apply gaussGe_sum
  intro σ _
  have hprod : gaussGe p 0 (Finset.prod Finset.univ (fun i : Fin n => M (σ i) i)) := by
    have h := gaussGe_prod (p := p) (Finset.univ : Finset (Fin n)) (fun _ => (0 : ℤ))
      (fun i => M (σ i) i) (fun i _ => hM (σ i) i)
    simpa using h
  exact gaussGe_zsmul_int (Equiv.Perm.sign σ : ℤ) hprod

private lemma det_row_sum_expand {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (A : Fin n → ι → (Fin n → R)) :
    Matrix.det (Matrix.of (fun i j : Fin n => Finset.sum Finset.univ (fun a : ι => A i a j))) =
      Finset.sum Finset.univ (fun f : Fin n → ι => Matrix.det (Matrix.of (fun i j : Fin n => A i (f i) j))) := by
  rw [Matrix.det_apply]
  simp_rw [Matrix.det_apply, Matrix.of_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      Finset.prod Finset.univ (fun j : Fin n => Finset.sum Finset.univ (fun a : ι => A (σ j) a j)) =
      Finset.sum Finset.univ (fun f : Fin n → ι => Finset.prod Finset.univ (fun j : Fin n => A (σ j) (f (σ j)) j)) := by
    intro σ
    rw [Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.piCongrLeft (fun _ => ι) σ) _ _ ?_
    intro g
    apply Finset.prod_congr rfl
    intro j _
    simp
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma sum_nat_inj_ge_tri {α : Type*} (s : Finset α) (f : α → ℕ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) :
    s.card * (s.card - 1) / 2 ≤ Finset.sum s f := by
  classical
  have himg : Finset.sum s f = Finset.sum (s.image f) id := by
    rw [Finset.sum_image hinj]
    rfl
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injOn hinj
  rw [himg, ← hcard]
  generalize s.image f = T
  induction hN : T.card generalizing T with
  | zero => simp
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let m := T.max' hne
    have hm_mem : m ∈ T := Finset.max'_mem T hne
    have hm_ge : k ≤ m := by
      have hsub : T ⊆ Finset.range (m + 1) := by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' T x hx))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range, hN] at hc
      omega
    have herase_card : (T.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hN]; omega
    have hih := ih (T.erase m) herase_card
    have hsum_eq : Finset.sum T id = m + Finset.sum (T.erase m) id := by
      rw [← Finset.add_sum_erase T id hm_mem]; rfl
    rw [hsum_eq]
    have htri : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
      have h2 : (k + 1) * k = 2 * k + k * (k - 1) := by
        cases k with
        | zero => simp
        | succ j => simp only [Nat.add_sub_cancel]; ring
      rw [h2, Nat.mul_add_div (by norm_num)]
    rw [Nat.add_sub_cancel, htri]
    omega

private lemma det_congruent_rows_gaussGe {p : ℕ} [Fact p.Prime] {n S : ℕ}
    (M : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (R : Finset (Fin n)) (cls : Fin n → Fin S) (y : Fin n → ℤ) (g : Fin n → ℕ)
    (hV : ∀ i : Fin n, i ∉ R → ∀ j : Fin n, gaussGe p 0 (M i j))
    (hR : ∀ i ∈ R, ∀ j : Fin n, M i j = Polynomial.C ((y i : ℚ) ^ (g j)))
    (hcong : ∀ i₁ ∈ R, ∀ i₂ ∈ R, cls i₁ = cls i₂ → (p : ℤ) ∣ (y i₁ - y i₂)) :
    gaussGe p
      (Finset.sum Finset.univ (fun σ : Fin S =>
        let r := (R.filter (fun i => cls i = σ)).card
        ((r * (r - 1) / 2 : ℕ) : ℤ)))
      (Matrix.det M) := by
  classical
  let maxG : ℕ := Finset.univ.sup g
  let x₀ : Fin S → ℤ := fun σ =>
    if h : ∃ i ∈ R, cls i = σ then y (Classical.choose h) else 0
  have hd_ex : ∀ i ∈ R, ∃ d : ℤ, y i = x₀ (cls i) + (p : ℤ) * d := by
    intro i hi
    have hex : ∃ i' ∈ R, cls i' = cls i := ⟨i, hi, rfl⟩
    have hx0 : x₀ (cls i) = y (Classical.choose hex) := by simp [x₀, hex]
    have hspec := Classical.choose_spec hex
    have hdvd := hcong i hi (Classical.choose hex) hspec.1 hspec.2.symm
    rcases hdvd with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [hx0]; linarith
  let d : Fin n → ℤ := fun i =>
    if h : i ∈ R then Classical.choose (hd_ex i h) else 0
  have hy_eq : ∀ i ∈ R, y i = x₀ (cls i) + (p : ℤ) * d i := by
    intro i hi
    simp only [d, hi, ↓reduceDIte]
    exact Classical.choose_spec (hd_ex i hi)
  let A : Fin n → Fin (maxG + 1) → (Fin n → Polynomial ℚ) := fun i a j =>
    if i ∈ R then
      Polynomial.C ((p : ℚ) ^ (a : ℕ) * (d i : ℚ) ^ (a : ℕ) *
        ((Nat.choose (g j) (a : ℕ) : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - (a : ℕ))))
    else
      if (a : ℕ) = 0 then M i j else 0
  have hM_eq : M = Matrix.of (fun i j : Fin n => Finset.sum Finset.univ (fun a : Fin (maxG + 1) => A i a j)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply]
    by_cases hi : i ∈ R
    · rw [hR i hi j, hy_eq i hi]
      have hgle : g j ≤ maxG := Finset.le_sup (f := g) (Finset.mem_univ j)
      have hbin : ((x₀ (cls i) + (p : ℤ) * d i : ℤ) : ℚ) ^ (g j) =
          Finset.sum (Finset.range (g j + 1)) (fun a =>
            (p : ℚ) ^ a * (d i : ℚ) ^ a * ((Nat.choose (g j) a : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - a))) := by
        push_cast
        rw [add_comm, add_pow]
        apply Finset.sum_congr rfl
        intro a _
        rw [mul_pow]
        ring
      rw [hbin, map_sum]
      have hfin : Finset.sum (Finset.univ : Finset (Fin (maxG + 1))) (fun a => A i a j) =
          Finset.sum (Finset.range (maxG + 1)) (fun a =>
            Polynomial.C ((p : ℚ) ^ a * (d i : ℚ) ^ a *
              ((Nat.choose (g j) a : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - a)))) := by
        simp only [A, hi, ↓reduceIte]
        rw [Fin.sum_univ_eq_sum_range (fun a =>
          Polynomial.C ((p : ℚ) ^ a * (d i : ℚ) ^ a *
            ((Nat.choose (g j) a : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - a))))]
      rw [hfin]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hgle)) ?_
      intro a _ hna
      have hgt : g j < a := by
        have := Finset.mem_range.not.mp hna
        omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    · have h0 : Finset.sum (Finset.univ : Finset (Fin (maxG + 1))) (fun a => A i a j) =
          A i (⟨0, Nat.succ_pos maxG⟩ : Fin (maxG + 1)) j := by
        refine Finset.sum_eq_single (⟨0, Nat.succ_pos maxG⟩ : Fin (maxG + 1)) ?_ ?_
        · intro a _ ha
          have ha0 : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
          dsimp only [A]
          rw [if_neg hi, if_neg ha0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0]
      simp [A, hi]
  rw [hM_eq, det_row_sum_expand]
  apply gaussGe_sum
  intro f _
  by_cases hinj : ∀ i₁ ∈ R, ∀ i₂ ∈ R, cls i₁ = cls i₂ → f i₁ = f i₂ → i₁ = i₂
  · let scale : Fin n → Polynomial ℚ := fun i =>
      if i ∈ R then Polynomial.C ((p : ℚ) ^ (f i : ℕ) * (d i : ℚ) ^ (f i : ℕ)) else 1
    let N : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Matrix.of fun i j =>
      if i ∈ R then Polynomial.C ((Nat.choose (g j) (f i : ℕ) : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - (f i : ℕ)))
      else if (f i : ℕ) = 0 then M i j else 0
    have hfactor : Matrix.of (fun i j : Fin n => A i (f i) j) = Matrix.diagonal scale * N := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A, scale, N]
      split_ifs with hi
      · rw [← map_mul]
      · simp
      · simp
    rw [hfactor, Matrix.det_mul, Matrix.det_diagonal]
    have hscale_w : gaussGe p (Finset.sum Finset.univ (fun i : Fin n => if i ∈ R then ((f i : ℕ) : ℤ) else 0))
        (Finset.prod Finset.univ scale) := by
      apply gaussGe_prod
      intro i _
      dsimp only [scale]
      split_ifs with hi
      · rw [map_mul]
        have h1 := gaussGe_C_pow_p (p := p) (f i : ℕ)
        have h2 : gaussGe p 0 (Polynomial.C ((d i : ℚ) ^ (f i : ℕ))) := by
          have : ((d i : ℚ) ^ (f i : ℕ)) = (((d i ^ (f i : ℕ) : ℤ) : ℚ)) := by push_cast; rfl
          rw [this]; exact gaussGe_C_int (p := p) _
        simpa using gaussGe_mul h1 h2
      · intro k; rw [Polynomial.coeff_one]; split_ifs
        · right; simp
        · left; rfl
    have hN_w : gaussGe p 0 (Matrix.det N) := by
      apply gaussGe_det_nonneg
      intro i j
      simp only [N, Matrix.of_apply]
      split_ifs with hi h0
      · have : ((Nat.choose (g j) (f i : ℕ) : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - (f i : ℕ))) =
            (((Nat.choose (g j) (f i : ℕ) : ℤ) * x₀ (cls i) ^ (g j - (f i : ℕ)) : ℤ) : ℚ) := by
          push_cast; rfl
        rw [this]; exact gaussGe_C_int (p := p) _
      · exact hV i hi j
      · exact gaussGe_zero p 0
    have hmul := gaussGe_mul hscale_w hN_w
    rw [add_zero] at hmul
    refine gaussGe_mono ?_ hmul
    have hsum_R : Finset.sum Finset.univ (fun i : Fin n => if i ∈ R then ((f i : ℕ) : ℤ) else 0) =
        Finset.sum Finset.univ (fun σ : Fin S =>
          Finset.sum (R.filter (fun i => cls i = σ)) (fun i => ((f i : ℕ) : ℤ))) := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ R) = R := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt, ← Finset.sum_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hi => ⟨cls i, hi, rfl⟩, fun ⟨_, hi, _⟩ => hi⟩
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum_R]
    apply Finset.sum_le_sum
    intro σ _
    have hinj_σ : ∀ a ∈ R.filter (fun i => cls i = σ), ∀ b ∈ R.filter (fun i => cls i = σ),
        (f a : ℕ) = (f b : ℕ) → a = b := by
      intro a ha b hb hfab
      exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) (Fin.ext hfab)
    have htri := sum_nat_inj_ge_tri (R.filter (fun i => cls i = σ)) (fun i => (f i : ℕ)) hinj_σ
    dsimp only
    exact_mod_cast htri
  · push_neg at hinj
    rcases hinj with ⟨i₁, hi₁, i₂, hi₂, hcls, hf_eq, hne⟩
    let scale : Fin n → Polynomial ℚ := fun i =>
      if i ∈ R then Polynomial.C ((p : ℚ) ^ (f i : ℕ) * (d i : ℚ) ^ (f i : ℕ)) else 1
    let N : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Matrix.of fun i j =>
      if i ∈ R then Polynomial.C ((Nat.choose (g j) (f i : ℕ) : ℚ) * (x₀ (cls i) : ℚ) ^ (g j - (f i : ℕ)))
      else if (f i : ℕ) = 0 then M i j else 0
    have hfactor : Matrix.of (fun i j : Fin n => A i (f i) j) = Matrix.diagonal scale * N := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A, scale, N]
      split_ifs with hi
      · rw [← map_mul]
      · simp
      · simp
    have hrow_eq : N i₁ = N i₂ := by
      ext j
      simp [N, hi₁, hi₂, hcls, hf_eq]
    have hdet0 : Matrix.det N = 0 := Matrix.det_zero_of_row_eq hne hrow_eq
    rw [hfactor, Matrix.det_mul, hdet0, mul_zero]
    exact gaussGe_zero p _

private lemma sum_mono_subset_ge {n : ℕ} (w : Fin n → ℤ)
    (hw : ∀ t₁ t₂ : Fin n, t₁ ≤ t₂ → w t₁ ≤ w t₂) (B : Finset (Fin n)) :
    Finset.sum (Finset.univ.filter (fun k : Fin n => (k : ℕ) < B.card)) w ≤ Finset.sum B w := by
  let e : Fin B.card ≃o ↥B := B.orderIsoOfFin rfl
  have hle : ∀ j : Fin B.card, (j : ℕ) ≤ ((e j).1 : ℕ) := by
    intro j
    induction hj : (j : ℕ) generalizing j with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : k < B.card := by omega
      let j' : Fin B.card := ⟨k, hk⟩
      have hlt : j' < j := by change k < (j : ℕ); omega
      have hlt_e : (e j').1 < (e j).1 := e.strictMono hlt
      have hih := ih j' rfl
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hih hlt_e)
  have hB_sum : Finset.sum B w = Finset.sum Finset.univ (fun j : Fin B.card => w (e j).1) := by
    symm
    refine Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ ?_
    · intro j _; exact (e j).2
    · intro j₁ _ j₂ _ h
      exact e.injective (Subtype.ext h)
    · intro x hx
      refine ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp
    · intro _ _; rfl
  have hL_sum : Finset.sum (Finset.univ.filter (fun k : Fin n => (k : ℕ) < B.card)) w =
      Finset.sum Finset.univ (fun j : Fin B.card => w ⟨j.1, lt_of_lt_of_le j.2 (by
        calc B.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ B
          _ = n := Fintype.card_fin n)⟩) := by
    symm
    refine Finset.sum_bij (fun j _ => ⟨j.1, lt_of_lt_of_le j.2 (by
        calc B.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ B
          _ = n := Fintype.card_fin n)⟩) ?_ ?_ ?_ ?_
    · intro j _; simp [j.2]
    · intro j₁ _ j₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro k hk
      have hlt : (k : ℕ) < B.card := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hB_sum, hL_sum]
  apply Finset.sum_le_sum
  intro j _
  exact hw _ _ (hle j)

private lemma sum_two_k_eq_mul_pred (r : ℕ) :
    Finset.sum (Finset.range r) (fun k => 2 * (k : ℤ)) = ((r * (r - 1) : ℕ) : ℤ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ j => simp only [Nat.add_sub_cancel]; ring
    rw [Nat.add_sub_cancel, h2]
    push_cast
    ring

theorem Conjectures.Goldbach.CongruentHankelGaussValuation :
    ∀ (p : ℕ), Nat.Prime p →
      let gaussGeP : ℤ → Polynomial ℚ → Prop := fun w f =>
        ∀ d : ℕ, f.coeff d = 0 ∨ w ≤ padicValRat p (f.coeff d)
      ∀ (h S : ℕ) (C : Fin S → ℕ)
        (V : Matrix (Fin h) (Fin h) (Polynomial ℚ))
        (x : (σ : Fin S) → Fin (C σ) → ℤ)
        (γ : (σ : Fin S) → Fin (C σ) → Polynomial ℚ)
        (w : (σ : Fin S) → Fin (C σ) → ℤ),
        (∀ i j : Fin h, gaussGeP 0 (V i j)) →
        (∀ (σ : Fin S) (t₁ t₂ : Fin (C σ)), (p : ℤ) ∣ (x σ t₁ - x σ t₂)) →
        (∀ (σ : Fin S) (t : Fin (C σ)), gaussGeP (w σ t) (γ σ t)) →
        (∀ (σ : Fin S) (t₁ t₂ : Fin (C σ)), t₁ ≤ t₂ → w σ t₁ ≤ w σ t₂) →
        let H : Matrix (Fin h) (Fin h) (Polynomial ℚ) :=
          Matrix.of (fun i j : Fin h =>
            V i j + Finset.sum Finset.univ (fun σ : Fin S =>
              Finset.sum Finset.univ (fun t : Fin (C σ) =>
                γ σ t * Polynomial.C ((x σ t : ℚ) ^ ((i : ℕ) + (j : ℕ))))))
        gaussGeP (Finset.sum Finset.univ (fun σ : Fin S =>
          Finset.sum Finset.univ (fun k : Fin (C σ) => min (w σ k + 2 * (k : ℤ)) 0))) (Matrix.det H) := by
  classical
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  intro h S C V x γ w hV hcong hγ hw
  let I := Sigma (fun σ : Fin S => Fin (C σ))
  let xI : I → ℤ := fun α => x α.1 α.2
  let γI : I → Polynomial ℚ := fun α => γ α.1 α.2
  let wI : I → ℤ := fun α => w α.1 α.2
  let Wmin : ℤ := Finset.sum Finset.univ (fun σ : Fin S =>
    Finset.sum Finset.univ (fun k : Fin (C σ) => min (w σ k + 2 * (k : ℤ)) 0))
  change gaussGe p Wmin (Matrix.det (Matrix.of (fun i j : Fin h =>
    V i j + Finset.sum Finset.univ (fun σ : Fin S =>
      Finset.sum Finset.univ (fun t : Fin (C σ) =>
        γ σ t * Polynomial.C ((x σ t : ℚ) ^ ((i : ℕ) + (j : ℕ))))))))
  let A : Fin h → Option I → (Fin h → Polynomial ℚ) := fun i opt j =>
    match opt with
    | none => V i j
    | some α => γI α * Polynomial.C ((xI α : ℚ) ^ ((i : ℕ) + (j : ℕ)))
  have hH_eq :
      Matrix.of (fun i j : Fin h =>
        V i j + Finset.sum Finset.univ (fun σ : Fin S =>
          Finset.sum Finset.univ (fun t : Fin (C σ) =>
            γ σ t * Polynomial.C ((x σ t : ℚ) ^ ((i : ℕ) + (j : ℕ)))))) =
      Matrix.of (fun i j : Fin h => Finset.sum Finset.univ (fun opt : Option I => A i opt j)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Fintype.sum_option, A, γI, xI]
    rw [Fintype.sum_sigma]
  rw [hH_eq, det_row_sum_expand]
  -- Group functions f : Fin h → Option I by (R, B) where R = {i | f i ≠ none}, B = image of R
  let rowsOf : (Fin h → Option I) → Finset (Fin h) := fun f =>
    Finset.univ.filter (fun i => (f i).isSome)
  let valsOf : (Fin h → Option I) → Finset I := fun f =>
    Finset.univ.biUnion (fun i => Option.toFinset (f i))
  let isInjChoice : (Fin h → Option I) → Prop := fun f =>
    ∀ i₁ i₂ : Fin h, ∀ α : I, f i₁ = some α → f i₂ = some α → i₁ = i₂
  have hzero_noninj : ∀ f : Fin h → Option I, ¬ isInjChoice f →
      Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j)) = 0 := by
    intro f hni
    dsimp only [isInjChoice] at hni
    push_neg at hni
    rcases hni with ⟨i₁, i₂, α, h1, h2, hne⟩
    let sc : Fin h → Polynomial ℚ := fun i =>
      if i = i₁ then Polynomial.C ((xI α : ℚ) ^ (i₁ : ℕ))
      else if i = i₂ then Polynomial.C ((xI α : ℚ) ^ (i₂ : ℕ))
      else 1
    let N : Matrix (Fin h) (Fin h) (Polynomial ℚ) := Matrix.of fun i j =>
      if i = i₁ ∨ i = i₂ then γI α * Polynomial.C ((xI α : ℚ) ^ (j : ℕ))
      else A i (f i) j
    have hfac : Matrix.of (fun i j : Fin h => A i (f i) j) = Matrix.diagonal sc * N := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sc, N]
      by_cases hi1 : i = i₁
      · subst hi1
        simp only [↓reduceIte, true_or, A, h1]
        rw [pow_add, map_mul]; ring
      · by_cases hi2 : i = i₂
        · subst hi2
          simp only [hi1, ↓reduceIte, or_true, A, h2]
          rw [pow_add, map_mul]; ring
        · simp [hi1, hi2]
    have hrow : N i₁ = N i₂ := by
      ext j; simp [N]
    rw [hfac, Matrix.det_mul, Matrix.det_zero_of_row_eq hne hrow, mul_zero]
  have hfilter_sum :
      Finset.sum (Finset.univ : Finset (Fin h → Option I))
        (fun f => Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j))) =
      Finset.sum (Finset.univ.filter isInjChoice)
        (fun f => Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j))) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro f _ hnf
    have hni : ¬ isInjChoice f := by simpa using hnf
    exact hzero_noninj f hni
  rw [hfilter_sum]
  have hgroup :
      Finset.sum (Finset.univ.filter isInjChoice)
        (fun f => Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j))) =
      Finset.sum (Finset.univ : Finset (Finset (Fin h) × Finset I)) (fun RB =>
        Finset.sum ((Finset.univ.filter isInjChoice).filter (fun f => rowsOf f = RB.1 ∧ valsOf f = RB.2))
          (fun f => Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j)))) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hf => ⟨(rowsOf f, valsOf f), hf, rfl, rfl⟩, fun ⟨_, hf, _, _⟩ => hf⟩
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2))
  rw [hgroup]
  apply gaussGe_sum
  intro RB _
  rcases RB with ⟨R, B⟩
  by_cases hcard : R.card = B.card
  · let eR : Fin R.card ≃ ↥R := (R.orderIsoOfFin rfl).toEquiv
    let eB : Fin R.card ≃ ↥B := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcard])
    let eRB : ↥R ≃ ↥B := eR.symm.trans eB
    -- For each permutation π : Perm (Fin R.card), construct choice f_π
    let choiceOf : Equiv.Perm (Fin R.card) → (Fin h → Option I) := fun π i =>
      if hi : i ∈ R then some (eB (π (eR.symm ⟨i, hi⟩))).1 else none
    have hbij_fib :
        Finset.sum ((Finset.univ.filter isInjChoice).filter (fun f => rowsOf f = R ∧ valsOf f = B))
          (fun f => Matrix.det (Matrix.of (fun i j : Fin h => A i (f i) j))) =
        Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin R.card)))
          (fun π => Matrix.det (Matrix.of (fun i j : Fin h => A i (choiceOf π i) j))) := by
      symm
      refine Finset.sum_bij (fun π _ => choiceOf π) ?_ ?_ ?_ ?_
      · intro π _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · intro i₁ i₂ α h1 h2
          dsimp only [choiceOf] at h1 h2
          split_ifs at h1 with hi1
          split_ifs at h2 with hi2
          have hval : (eB (π (eR.symm ⟨i₁, hi1⟩))).1 = (eB (π (eR.symm ⟨i₂, hi2⟩))).1 := by
            have := Option.some.inj (h1.trans h2.symm); exact this
          have hsub := eR.symm.injective (π.injective (eB.injective (Subtype.ext hval)))
          exact congrArg Subtype.val hsub
        · ext i
          simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and, choiceOf]
          by_cases hi : i ∈ R <;> simp [hi]
        · ext α
          simp only [valsOf, Finset.mem_biUnion, Finset.mem_univ, true_and, choiceOf]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hiR : i ∈ R
            · simp only [hiR, ↓reduceDIte, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hi
              rw [← hi]; exact (eB _).2
            · simp [hiR] at hi
          · intro hα
            let k : Fin R.card := π.symm (eB.symm ⟨α, hα⟩)
            refine ⟨(eR k).1, ?_⟩
            have hmem : (eR k).1 ∈ R := (eR k).2
            simp only [hmem, ↓reduceDIte, Option.mem_toFinset, Option.mem_def, Option.some.injEq, k]
            simp
      · intro π₁ _ π₂ _ h
        ext k
        have hi := congrFun h (eR k).1
        have hmem : (eR k).1 ∈ R := (eR k).2
        simp only [choiceOf, hmem, ↓reduceDIte, Option.some.injEq] at hi
        have hsub : (⟨(eR k).1, hmem⟩ : ↥R) = eR k := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply] at hi
        exact congrArg Fin.val (eB.injective (Subtype.ext hi))
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨hinj, hrows, hvals⟩
        have hf_some : ∀ i ∈ R, ∃ α ∈ B, f i = some α := by
          intro i hi
          have his : (f i).isSome := by
            have : i ∈ rowsOf f := by rwa [hrows]
            exact (Finset.mem_filter.mp this).2
          rcases Option.isSome_iff_exists.mp his with ⟨α, hα⟩
          have hαB : α ∈ B := by
            rw [← hvals]
            simp only [valsOf, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, by simp [hα]⟩
          exact ⟨α, hαB, hα⟩
        have hf_none : ∀ i : Fin h, i ∉ R → f i = none := by
          intro i hi
          have hns : ¬ (f i).isSome := by
            intro hs
            apply hi
            rw [← hrows]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
          exact Option.not_isSome_iff_eq_none.mp hns
        let gfun : Fin R.card → Fin R.card := fun k =>
          eB.symm ⟨Classical.choose (hf_some (eR k).1 (eR k).2),
            (Classical.choose_spec (hf_some (eR k).1 (eR k).2)).1⟩
        have hginj : Function.Injective gfun := by
          intro k₁ k₂ hk
          have hval : Classical.choose (hf_some (eR k₁).1 (eR k₁).2) =
              Classical.choose (hf_some (eR k₂).1 (eR k₂).2) :=
            congrArg Subtype.val (eB.symm.injective hk)
          have h1 := (Classical.choose_spec (hf_some (eR k₁).1 (eR k₁).2)).2
          have h2 := (Classical.choose_spec (hf_some (eR k₂).1 (eR k₂).2)).2
          rw [hval] at h1
          exact eR.injective (Subtype.ext (hinj _ _ _ h1 h2))
        let π : Equiv.Perm (Fin R.card) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hginj)
        refine ⟨π, Finset.mem_univ _, ?_⟩
        funext i
        dsimp only [choiceOf]
        split_ifs with hi
        · have hπ : π (eR.symm ⟨i, hi⟩) = gfun (eR.symm ⟨i, hi⟩) := rfl
          rw [hπ]
          dsimp only [gfun]
          simp only [Equiv.apply_symm_apply]
          exact ((Classical.choose_spec (hf_some i hi)).2).symm
        · exact (hf_none i hi).symm
      · intro _ _; rfl
    rw [hbij_fib]
    -- Base matrix N₀ where row i ∈ R is fun j => C (xI (eRB ⟨i, hi⟩) ^ j)
    let N₀ : Matrix (Fin h) (Fin h) (Polynomial ℚ) := Matrix.of fun i j =>
      if hi : i ∈ R then Polynomial.C ((xI (eRB ⟨i, hi⟩).1 : ℚ) ^ (j : ℕ)) else V i j
    -- Row Vandermonde matrix M_row (k, l) = C (xI (eB l) ^ (eR k).1)
    let Mrow : Matrix (Fin R.card) (Fin R.card) (Polynomial ℚ) := Matrix.of fun k l =>
      Polynomial.C ((xI (eB l).1 : ℚ) ^ ((eR k).1 : ℕ))
    have hterm_eq : ∀ π : Equiv.Perm (Fin R.card),
        Matrix.det (Matrix.of (fun i j : Fin h => A i (choiceOf π i) j)) =
        (Finset.prod B γI) *
        ((Equiv.Perm.sign π : ℤ) • Finset.prod Finset.univ (fun k : Fin R.card => Mrow k (π k))) *
        Matrix.det N₀ := by
      intro π
      -- Extend π to a permutation σ of Fin h fixing Rᶜ
      let σ : Equiv.Perm (Fin h) := Equiv.Perm.ofSubtype ((eR.symm.trans π).trans eR)
      have hσ_in : ∀ (i : Fin h) (hi : i ∈ R), σ i = (eR (π (eR.symm ⟨i, hi⟩))).1 := by
        intro i hi
        change (Equiv.Perm.ofSubtype ((eR.symm.trans π).trans eR)) (⟨i, hi⟩ : ↥R).1 = _
        rw [Equiv.Perm.ofSubtype_apply_coe]
        rfl
      have hσ_out : ∀ i : Fin h, i ∉ R → σ i = i := by
        intro i hi
        exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
      have hsign_σ : Equiv.Perm.sign σ = Equiv.Perm.sign π := by
        dsimp only [σ]
        rw [Equiv.Perm.sign_ofSubtype]
        have hconj : ((eR.symm.trans π).trans eR) = eR.permCongr π := by
          ext ⟨i, hi⟩; rfl
        rw [hconj, Equiv.Perm.sign_permCongr]
      let sc : Fin h → Polynomial ℚ := fun i =>
        if hi : i ∈ R then
          γI (eB (π (eR.symm ⟨i, hi⟩))).1 * Polynomial.C ((xI (eB (π (eR.symm ⟨i, hi⟩))).1 : ℚ) ^ (i : ℕ))
        else 1
      have hfac : Matrix.of (fun i j : Fin h => A i (choiceOf π i) j) =
          Matrix.diagonal sc * N₀.submatrix σ id := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq,
          A, choiceOf, sc, N₀]
        by_cases hi : i ∈ R
        · have hσi : σ i = (eR (π (eR.symm ⟨i, hi⟩))).1 := hσ_in i hi
          have hσR : σ i ∈ R := by rw [hσi]; exact (eR _).2
          simp only [hi, hσR, ↓reduceDIte]
          have heRB_eq : (eRB ⟨σ i, hσR⟩).1 = (eB (π (eR.symm ⟨i, hi⟩))).1 := by
            have hsub : (⟨σ i, hσR⟩ : ↥R) = eR (π (eR.symm ⟨i, hi⟩)) := Subtype.ext hσi
            rw [hsub]
            simp [eRB]
          rw [heRB_eq, pow_add, map_mul]; ring
        · simp only [hi, ↓reduceDIte, hσ_out i hi, one_mul]
      rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute σ N₀, hsign_σ]
      have hprod_sc : Finset.prod Finset.univ sc =
          (Finset.prod B γI) * Finset.prod Finset.univ (fun k : Fin R.card => Mrow k (π k)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin h => i ∈ R)]
        have h1 : Finset.prod (Finset.univ.filter (fun i : Fin h => i ∉ R)) sc = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          have hni : i ∉ R := (Finset.mem_filter.mp hi).2
          simp [sc, hni]
        have hfR : Finset.univ.filter (fun i : Fin h => i ∈ R) = R := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [h1, mul_one, hfR]
        have hR_prod : Finset.prod R sc =
            Finset.prod Finset.univ (fun k : Fin R.card => γI (eB (π k)).1 * Mrow k (π k)) := by
          symm
          refine Finset.prod_bij (fun k _ => (eR k).1) ?_ ?_ ?_ ?_
          · intro k _; exact (eR k).2
          · intro k₁ _ k₂ _ h; exact eR.injective (Subtype.ext h)
          · intro i hi; exact ⟨eR.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩
          · intro k _
            have hmem : (eR k).1 ∈ R := (eR k).2
            simp [sc, hmem, Mrow]
        rw [hR_prod, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun k _ => (eB (π k)).1) ?_ ?_ ?_ ?_
        · intro k _; exact (eB (π k)).2
        · intro k₁ _ k₂ _ h; exact π.injective (eB.injective (Subtype.ext h))
        · intro α hα; exact ⟨π.symm (eB.symm ⟨α, hα⟩), Finset.mem_univ _, by simp⟩
        · intro _ _; rfl
      rw [hprod_sc]
      simp [zsmul_eq_mul]
      ring
    simp_rw [hterm_eq]
    have hsum_fac :
        Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin R.card)))
          (fun π => (Finset.prod B γI) *
            ((Equiv.Perm.sign π : ℤ) • Finset.prod Finset.univ (fun k : Fin R.card => Mrow k (π k))) *
            Matrix.det N₀) =
        (Finset.prod B γI) * Matrix.det Mrow.transpose * Matrix.det N₀ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Matrix.det_apply]
      rfl
    rw [hsum_fac]
    -- Bound gaussGe of each of the 3 factors
    have hγ_w : gaussGe p (Finset.sum B wI) (Finset.prod B γI) := by
      apply gaussGe_prod
      intro α _
      exact hγ α.1 α.2
    have hMrow_w : gaussGe p
        (Finset.sum Finset.univ (fun σ : Fin S =>
          let r := (B.filter (fun α : I => α.1 = σ)).card
          ((r * (r - 1) / 2 : ℕ) : ℤ)))
        (Matrix.det Mrow.transpose) := by
      have hraw := det_congruent_rows_gaussGe (p := p) Mrow.transpose Finset.univ
        (fun l => (eB l).1.1) (fun l => xI (eB l).1) (fun k => ((eR k).1 : ℕ))
        (fun i hi => absurd (Finset.mem_univ i) hi)
        (fun l _ k => by simp [Mrow])
        (fun l₁ _ l₂ _ hcls => by
          dsimp only [xI]
          rcases h1 : (eB l₁).1 with ⟨σ₁, t₁⟩
          rcases h2 : (eB l₂).1 with ⟨σ₂, t₂⟩
          rw [h1, h2] at hcls
          dsimp only at hcls
          subst hcls
          exact hcong σ₁ t₁ t₂)
      have heq_w :
          Finset.sum Finset.univ (fun σ : Fin S =>
            ((Finset.univ.filter (fun l : Fin R.card => (eB l).1.1 = σ)).card *
              ((Finset.univ.filter (fun l : Fin R.card => (eB l).1.1 = σ)).card - 1) / 2 : ℕ)) =
          Finset.sum Finset.univ (fun σ : Fin S =>
            ((B.filter (fun α : I => α.1 = σ)).card *
              ((B.filter (fun α : I => α.1 = σ)).card - 1) / 2 : ℕ)) := by
        apply Finset.sum_congr rfl; intro σ _
        have hc : (Finset.univ.filter (fun l : Fin R.card => (eB l).1.1 = σ)).card =
            (B.filter (fun α : I => α.1 = σ)).card := by
          refine Finset.card_bij (fun l _ => (eB l).1) ?_ ?_ ?_
          · intro l hl
            exact Finset.mem_filter.mpr ⟨(eB l).2, (Finset.mem_filter.mp hl).2⟩
          · intro l₁ _ l₂ _ h; exact eB.injective (Subtype.ext h)
          · intro α hα
            rcases Finset.mem_filter.mp hα with ⟨hαB, hασ⟩
            refine ⟨eB.symm ⟨α, hαB⟩, ?_, by simp⟩
            simp [hασ]
        rw [hc]
      have heq_wZ :
          Finset.sum Finset.univ (fun σ : Fin S =>
            (((Finset.univ.filter (fun l : Fin R.card => (eB l).1.1 = σ)).card *
              ((Finset.univ.filter (fun l : Fin R.card => (eB l).1.1 = σ)).card - 1) / 2 : ℕ) : ℤ)) =
          Finset.sum Finset.univ (fun σ : Fin S =>
            (((B.filter (fun α : I => α.1 = σ)).card *
              ((B.filter (fun α : I => α.1 = σ)).card - 1) / 2 : ℕ) : ℤ)) := by
        exact_mod_cast heq_w
      rwa [← heq_wZ]
    have hN0_w : gaussGe p
        (Finset.sum Finset.univ (fun σ : Fin S =>
          let r := (B.filter (fun α : I => α.1 = σ)).card
          ((r * (r - 1) / 2 : ℕ) : ℤ)))
        (Matrix.det N₀) := by
      by_cases hS0 : S = 0
      · subst hS0
        have hR0 : R = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hi; exact Fin.elim0 (eRB ⟨i, hi⟩).1.1
        have hN0_V : N₀ = V := by
          ext i j; simp [N₀, hR0]
        rw [hN0_V]
        simpa using gaussGe_det_nonneg V hV
      · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
        let clsR' : Fin h → Fin S := fun i =>
          if hi : i ∈ R then (eRB ⟨i, hi⟩).1.1 else ⟨0, hSpos⟩
        let yR : Fin h → ℤ := fun i =>
          if hi : i ∈ R then xI (eRB ⟨i, hi⟩).1 else 0
        have hraw := det_congruent_rows_gaussGe (p := p) N₀ R clsR' yR (fun j => (j : ℕ))
          (fun i hi j => by simp [N₀, hi]; exact hV i j)
          (fun i hi j => by simp [N₀, yR, hi])
          (fun i₁ hi₁ i₂ hi₂ hcls => by
            simp only [clsR', yR, hi₁, hi₂, ↓reduceDIte] at hcls ⊢
            dsimp only [xI]
            rcases h1 : (eRB ⟨i₁, hi₁⟩).1 with ⟨σ₁, t₁⟩
            rcases h2 : (eRB ⟨i₂, hi₂⟩).1 with ⟨σ₂, t₂⟩
            rw [h1, h2] at hcls
            dsimp only at hcls
            subst hcls
            exact hcong σ₁ t₁ t₂)
        have heq_wZ :
            Finset.sum Finset.univ (fun σ : Fin S =>
              (((R.filter (fun i => clsR' i = σ)).card *
                ((R.filter (fun i => clsR' i = σ)).card - 1) / 2 : ℕ) : ℤ)) =
            Finset.sum Finset.univ (fun σ : Fin S =>
              (((B.filter (fun α : I => α.1 = σ)).card *
                ((B.filter (fun α : I => α.1 = σ)).card - 1) / 2 : ℕ) : ℤ)) := by
          apply Finset.sum_congr rfl; intro σ _
          have hc : (R.filter (fun i => clsR' i = σ)).card =
              (B.filter (fun α : I => α.1 = σ)).card := by
            refine Finset.card_bij (fun i hi => (eRB ⟨i, (Finset.mem_filter.mp hi).1⟩).1) ?_ ?_ ?_
            · intro i hi
              rcases Finset.mem_filter.mp hi with ⟨hiR, hσ⟩
              simp only [clsR', hiR, ↓reduceDIte] at hσ
              exact Finset.mem_filter.mpr ⟨(eRB ⟨i, hiR⟩).2, hσ⟩
            · intro i₁ hi₁ i₂ hi₂ h
              have hsub := eRB.injective (Subtype.ext h)
              exact congrArg Subtype.val hsub
            · intro α hα
              rcases Finset.mem_filter.mp hα with ⟨hαB, hασ⟩
              let r := eRB.symm ⟨α, hαB⟩
              refine ⟨r.1, ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨r.2, ?_⟩
                simp only [clsR', r.2, ↓reduceDIte]
                have : (eRB ⟨r.1, r.2⟩).1 = α := by simp [r]
                rw [this]; exact hασ
              · simp [r]
          rw [hc]
        rwa [← heq_wZ]
    have hprod_w := gaussGe_mul (gaussGe_mul hγ_w hMrow_w) hN0_w
    refine gaussGe_mono ?_ hprod_w
    have hB_split : Finset.sum B wI =
        Finset.sum Finset.univ (fun σ : Fin S =>
          Finset.sum (Finset.univ.filter (fun t : Fin (C σ) => (⟨σ, t⟩ : I) ∈ B)) (w σ)) := by
      have h1 : Finset.sum B wI = Finset.sum (Finset.univ : Finset I) (fun α => if α ∈ B then wI α else 0) := by
        rw [← Finset.sum_filter]
        congr 1; ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h1, Fintype.sum_sigma]
      apply Finset.sum_congr rfl; intro σ _
      rw [← Finset.sum_filter]
    have hcard_σ : ∀ σ : Fin S,
        (B.filter (fun α : I => α.1 = σ)).card =
        (Finset.univ.filter (fun t : Fin (C σ) => (⟨σ, t⟩ : I) ∈ B)).card := by
      intro σ
      refine Finset.card_bij (fun α hα => (Finset.mem_filter.mp hα).2 ▸ α.2) ?_ ?_ ?_
      · intro α hα
        rcases α with ⟨σ', t⟩
        rcases Finset.mem_filter.mp hα with ⟨hB, hσ⟩
        dsimp only at hσ
        subst hσ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
      · intro α₁ hα₁ α₂ hα₂ h
        rcases α₁ with ⟨σ₁, t₁⟩
        rcases α₂ with ⟨σ₂, t₂⟩
        have h1 : σ₁ = σ := (Finset.mem_filter.mp hα₁).2
        have h2 : σ₂ = σ := (Finset.mem_filter.mp hα₂).2
        subst h1; subst h2
        have ht : t₁ = t₂ := by simpa using h
        rw [ht]
      · intro t ht
        refine ⟨⟨σ, t⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩, rfl⟩
    rw [hB_split, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro σ _
    let Bσ : Finset (Fin (C σ)) := Finset.univ.filter (fun t : Fin (C σ) => (⟨σ, t⟩ : I) ∈ B)
    have hr_eq : (B.filter (fun α : I => α.1 = σ)).card = Bσ.card := hcard_σ σ
    rw [hr_eq]
    have h2tri :
        ((Bσ.card * (Bσ.card - 1) / 2 : ℕ) : ℤ) + ((Bσ.card * (Bσ.card - 1) / 2 : ℕ) : ℤ) =
        Finset.sum (Finset.univ.filter (fun k : Fin (C σ) => (k : ℕ) < Bσ.card)) (fun k => 2 * (k : ℤ)) := by
      have heven : 2 ∣ Bσ.card * (Bσ.card - 1) := by
        cases hB : Bσ.card with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨(2 * m + 1) * m, by subst hm; ring⟩
          · exact ⟨(m + 1) * (2 * m + 1), by subst hm; ring⟩
      have hmul2 : ((Bσ.card * (Bσ.card - 1) / 2 : ℕ) : ℤ) + ((Bσ.card * (Bσ.card - 1) / 2 : ℕ) : ℤ) =
          ((Bσ.card * (Bσ.card - 1) : ℕ) : ℤ) := by
        have hnat : Bσ.card * (Bσ.card - 1) / 2 + Bσ.card * (Bσ.card - 1) / 2 = Bσ.card * (Bσ.card - 1) := by
          have := Nat.mul_div_cancel' heven
          omega
        exact_mod_cast hnat
      rw [hmul2, ← sum_two_k_eq_mul_pred Bσ.card]
      refine Finset.sum_bij (fun k hk => ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) (by
        calc Bσ.card ≤ (Finset.univ : Finset (Fin (C σ))).card := Finset.card_le_univ Bσ
          _ = C σ := Fintype.card_fin (C σ))⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp [Finset.mem_range.mp hk]
      · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
      · intro k hk
        exact ⟨k.1, Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, rfl⟩
      · intro _ _; rfl
    have hw_ge := sum_mono_subset_ge (w σ) (hw σ) Bσ
    have hlow_sum :
        Finset.sum (Finset.univ : Finset (Fin (C σ))) (fun k => min (w σ k + 2 * (k : ℤ)) 0) ≤
        Finset.sum (Finset.univ.filter (fun k : Fin (C σ) => (k : ℕ) < Bσ.card)) (fun k => w σ k + 2 * (k : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (C σ) => (k : ℕ) < Bσ.card)]
      have h1 : Finset.sum (Finset.univ.filter (fun k : Fin (C σ) => (k : ℕ) < Bσ.card))
          (fun k => min (w σ k + 2 * (k : ℤ)) 0) ≤
          Finset.sum (Finset.univ.filter (fun k : Fin (C σ) => (k : ℕ) < Bσ.card))
            (fun k => w σ k + 2 * (k : ℤ)) :=
        Finset.sum_le_sum fun k _ => min_le_left _ _
      have h2 : Finset.sum (Finset.univ.filter (fun k : Fin (C σ) => ¬ (k : ℕ) < Bσ.card))
          (fun k => min (w σ k + 2 * (k : ℤ)) 0) ≤ 0 :=
        Finset.sum_nonpos fun k _ => min_le_right _ _
      linarith
    rw [Finset.sum_add_distrib] at hlow_sum
    linarith
  · -- R.card ≠ B.card means fiber is empty
    have hempty : (Finset.univ.filter isInjChoice).filter (fun f => rowsOf f = R ∧ valsOf f = B) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hinj, rfl, rfl⟩
      apply hcard
      refine Finset.card_bij (fun i hi => Option.get (f i) (Finset.mem_filter.mp hi).2) ?_ ?_ ?_
      · intro i hi
        have hs := (Finset.mem_filter.mp hi).2
        simp only [valsOf, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, by simp [Option.mem_toFinset, Option.mem_def]⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : f i₁ = some (Option.get (f i₁) (Finset.mem_filter.mp hi₁).2) := (Option.some_get _).symm
        have h2 : f i₂ = some (Option.get (f i₂) (Finset.mem_filter.mp hi₂).2) := (Option.some_get _).symm
        rw [h] at h1
        exact hinj i₁ i₂ _ h1 h2
      · intro α hα
        simp only [valsOf, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset, Option.mem_def] at hα
        rcases hα with ⟨i, hi⟩
        have hs : (f i).isSome := by simp [hi]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, ?_⟩
        simp [hi]
    rw [hempty, Finset.sum_empty]
    exact gaussGe_zero p Wmin
