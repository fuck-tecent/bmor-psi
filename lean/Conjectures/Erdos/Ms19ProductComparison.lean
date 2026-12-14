import Mathlib
import Conjectures.Erdos.Ms19CertificateBound
import Conjectures.Erdos.Ms19CertificateHeight

open Height

namespace Ms19ProductComparisonAux

private abbrev Data := ℕ × ℕ × List (List (ℤ × List ℕ))

private lemma map_ev {N : ℕ} {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (x : Fin (N + 1) → K) (p : List (ℤ × List ℕ)) :
    (p.map fun t => (t.1 : L) *
      (t.2.map fun i => φ (x ⟨Nat.mod i (N + 1), Nat.mod_lt _ (by omega)⟩)).prod).sum =
      φ ((p.map fun t => (t.1 : K) *
        (t.2.map fun i => x ⟨Nat.mod i (N + 1), Nat.mod_lt _ (by omega)⟩).prod).sum) := by
  induction p with
  | nil => simp
  | cons t ps ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, map_mul, map_intCast]
    congr 2
    induction t.2 with
    | nil => simp
    | cons i is ih2 =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih2]

private lemma aeval_P {N : ℕ} {K : Type} [Field K]
    (x : Fin (N + 1) → K) (p : List (ℤ × List ℕ)) :
    let R := MvPolynomial (Fin (N + 1)) ℤ
    let X : Fin (N + 1) → R := MvPolynomial.X
    let P := fun q : List (ℤ × List ℕ) =>
      (q.map fun t => (t.1 : R) *
        (t.2.map fun k => X ⟨Nat.mod k (N + 1), Nat.mod_lt _ (by omega)⟩).prod).sum
    MvPolynomial.aeval x (P p) =
      (p.map fun t => (t.1 : K) *
        (t.2.map fun i => x ⟨Nat.mod i (N + 1), Nat.mod_lt _ (by omega)⟩).prod).sum := by
  intro R X P
  induction p with
  | nil => simp [P]
  | cons t ps ih =>
    simp only [P, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast] at ih ⊢
    rw [ih]
    congr 2
    induction t.2 with
    | nil => simp
    | cons k ks ih2 =>
      simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.aeval_X, X, ih2]

private lemma logHeight_pair_c_one {K : Type} [Field K] [NumberField K] (c : K) :
    Height.logHeight (![c, (1 : K)] : Fin 2 → K) = Height.logHeight₁ c := by
  rw [Height.logHeight₁_eq_logHeight]

private lemma real_log_nat_le (n : ℕ) : Real.log (n : ℝ) ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith [Real.log_le_sub_one_of_pos hpos]

private lemma logHeight_const_prod {K : Type} [Field K] [NumberField K]
    {α : Type} [Fintype α] (m : ℕ) (f : α → K) (hf : f ≠ 0) :
    Height.logHeight (fun w : Fin m → α => ∏ k, f (w k)) = (m : ℝ) * Height.logHeight f := by
  have h := Height.logHeight_fun_prod_eq (ι := fun _ : Fin m => α) (x := fun _ => f) (fun _ => hf)
  simpa using h

private lemma computable_bound (F₀ : Data → ℕ) (hF₀ : Computable F₀) :
    Computable (fun d : Data => (d.1 + 1) + (F₀ d) * (d.1 + d.2.1 + 1) + (F₀ d + 1)) := by
  let gF : Data × ℕ → ℕ := fun p => (p.1.1 + 1) + p.2 * (p.1.1 + p.1.2.1 + 1) + (p.2 + 1)
  have hgF_prim : Primrec gF := by
    have hm1 : Primrec (fun p : Data × ℕ => p.1.1 + 1) :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)
    have hmn1 : Primrec (fun p : Data × ℕ => p.1.1 + p.1.2.1 + 1) :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.const 1)
    have hmul : Primrec (fun p : Data × ℕ => p.2 * (p.1.1 + p.1.2.1 + 1)) :=
      Primrec.nat_mul.comp Primrec.snd hmn1
    have hadd1 : Primrec (fun p : Data × ℕ => (p.1.1 + 1) + p.2 * (p.1.1 + p.1.2.1 + 1)) :=
      Primrec.nat_add.comp hm1 hmul
    have hb : Primrec (fun p : Data × ℕ => p.2 + 1) :=
      Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
    exact Primrec.nat_add.comp hadd1 hb
  exact hgF_prim.to_comp.comp (Computable.pair Computable.id hF₀)

private lemma combine_heights
    {K : Type} [Field K] [NumberField K]
    {S U V : Type} [Fintype S] [Fintype U] [Fintype V]
    {m n r M : ℕ}
    (x : Fin (m + n + 1) → K)
    (a : S → K) (h : U → K) (g : V → K) (c : K)
    (ha : a ≠ 0) (hh : h ≠ 0) (hg : g ≠ 0)
    (u v : ℕ)
    (σ : Fin (m + 1) → (Fin v → S))
    (τ : ((Fin v → U) × (Fin u → Fin 2) × V) → Fin (m + n + 1))
    (hσ : ∀ j : Fin (m + 1), x ⟨j.val, by omega⟩ = ∏ k, a (σ j k))
    (hτ : ∀ j, x (τ j) = (∏ k, h (j.1 k)) * ((∏ k, ![c, (1 : K)] (j.2.1 k)) * g j.2.2))
    (hr_le : r ≤ M)
    (hCH : Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
      Height.logHeight (fun j : Fin (m + 1) => x ⟨j.val, by omega⟩) / (Module.finrank ℚ K : ℝ) +
      Real.log (Nat.card (Fin (m + 1) × (Fin r → Fin (m + n + 1))) : ℝ) +
      Real.log ((M + 1 : ℕ) : ℝ)) :
    let e := (Module.finrank ℚ K : ℝ)
    (u : ℝ) * (Height.logHeight₁ c / e) ≤
      (v : ℝ) * ((Height.logHeight a - Height.logHeight h) / e) +
      (((m + 1) + M * (m + n + 1) + (M + 1) : ℕ) : ℝ) := by
  intro e
  let y : Fin (m + 1) → K := fun j => x ⟨j.val, by omega⟩
  let f2 : Fin 2 → K := ![c, (1 : K)]
  have hf2 : f2 ≠ 0 := by
    intro h0
    have h1 : f2 1 = 0 := congrFun h0 1
    simp [f2] at h1
  let Hprod : (Fin v → U) → K := fun w => ∏ k, h (w k)
  let Cprod : (Fin u → Fin 2) → K := fun w => ∏ k, f2 (w k)
  let Rprod : ((Fin u → Fin 2) × V) → K := fun p => Cprod p.1 * g p.2
  let Q : ((Fin v → U) × (Fin u → Fin 2) × V) → K := fun j => Hprod j.1 * Rprod j.2
  have hHprod : Hprod ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hh
    exact Function.ne_iff.mpr ⟨fun _ => u₀, Finset.prod_ne_zero_iff.mpr fun _ _ => hu₀⟩
  have hCprod : Cprod ≠ 0 :=
    Function.ne_iff.mpr ⟨fun _ => (1 : Fin 2),
      Finset.prod_ne_zero_iff.mpr fun _ _ => by simp [f2]⟩
  have hRprod : Rprod ≠ 0 := by
    obtain ⟨w₂, hw₂⟩ := Function.ne_iff.mp hCprod
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hg
    exact Function.ne_iff.mpr ⟨(w₂, v₀), mul_ne_zero hw₂ hv₀⟩
  have hlogT : Real.log (Nat.card (Fin (m + 1) × (Fin r → Fin (m + n + 1))) : ℝ) +
      Real.log ((M + 1 : ℕ) : ℝ) ≤ (((m + 1) + M * (m + n + 1) + (M + 1) : ℕ) : ℝ) := by
    have hcardT : Nat.card (Fin (m + 1) × (Fin r → Fin (m + n + 1))) =
        (m + 1) * (m + n + 1) ^ r := by simp
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmn1_pos : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by positivity
    have hlog_eq : Real.log (Nat.card (Fin (m + 1) × (Fin r → Fin (m + n + 1))) : ℝ) =
        Real.log ((m + 1 : ℕ) : ℝ) + (r : ℝ) * Real.log ((m + n + 1 : ℕ) : ℝ) := by
      rw [hcardT, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul hm1_pos.ne' (pow_pos hmn1_pos r).ne', Real.log_pow]
    have h1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := real_log_nat_le (m + 1)
    have h2 : Real.log ((m + n + 1 : ℕ) : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) :=
      real_log_nat_le (m + n + 1)
    have h2_nn : 0 ≤ Real.log ((m + n + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + n + 1))
    have h3 : (r : ℝ) * Real.log ((m + n + 1 : ℕ) : ℝ) ≤
        (M : ℝ) * ((m + n + 1 : ℕ) : ℝ) :=
      mul_le_mul (by exact_mod_cast hr_le) h2 h2_nn (Nat.cast_nonneg _)
    have h4 : Real.log ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := real_log_nat_le (M + 1)
    have hF_eq : (((m + 1) + M * (m + n + 1) + (M + 1) : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) + (M : ℝ) * ((m + n + 1 : ℕ) : ℝ) + ((M + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    linarith only [hlog_eq, h1, h3, h4, hF_eq]
  have hy_le : Height.logHeight y ≤ (v : ℝ) * Height.logHeight a := by
    let Aprod : (Fin v → S) → K := fun w => ∏ k, a (w k)
    have hy_comp : y = Aprod ∘ σ := funext fun j => hσ j
    rw [hy_comp]
    have h1 := Height.logHeight_comp_le σ Aprod
    have h2 : Height.logHeight Aprod = (v : ℝ) * Height.logHeight a :=
      logHeight_const_prod v a ha
    linarith only [h1, h2]
  have hQ_le : Height.logHeight Q ≤ Height.logHeight x := by
    have hQ_comp : Q = x ∘ τ := funext fun j => (hτ j).symm
    rw [hQ_comp]
    exact Height.logHeight_comp_le τ x
  have hQ_eq : Height.logHeight Q =
      (v : ℝ) * Height.logHeight h + (u : ℝ) * Height.logHeight₁ c + Height.logHeight g := by
    have hQ1 : Height.logHeight Q = Height.logHeight Hprod + Height.logHeight Rprod :=
      Height.logHeight_fun_mul_eq hHprod hRprod
    have hR1 : Height.logHeight Rprod = Height.logHeight Cprod + Height.logHeight g :=
      Height.logHeight_fun_mul_eq hCprod hg
    have hH1 : Height.logHeight Hprod = (v : ℝ) * Height.logHeight h :=
      logHeight_const_prod v h hh
    have hC1 : Height.logHeight Cprod = (u : ℝ) * Height.logHeight₁ c := by
      have hc0 : Height.logHeight Cprod = (u : ℝ) * Height.logHeight f2 :=
        logHeight_const_prod u f2 hf2
      rw [hc0, logHeight_pair_c_one c]
    linarith only [hQ1, hR1, hH1, hC1]
  have hg_nn : 0 ≤ Height.logHeight g := Height.logHeight_nonneg g
  have he_pos : 0 < e := by
    dsimp [e]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hQ_div : Height.logHeight Q / e ≤ Height.logHeight x / e :=
    div_le_div_of_nonneg_right hQ_le he_pos.le
  have hy_div : Height.logHeight y / e ≤ (v : ℝ) * Height.logHeight a / e :=
    div_le_div_of_nonneg_right hy_le he_pos.le
  rw [hQ_eq] at hQ_div
  have hcomb :
      ((v : ℝ) * Height.logHeight h + (u : ℝ) * Height.logHeight₁ c + Height.logHeight g) / e ≤
        (v : ℝ) * Height.logHeight a / e + (((m + 1) + M * (m + n + 1) + (M + 1) : ℕ) : ℝ) := by
    linarith only [hQ_div, hCH, hlogT, hy_div]
  have hg_div_nn : 0 ≤ Height.logHeight g / e := div_nonneg hg_nn he_pos.le
  have hsplit1 :
      ((v : ℝ) * Height.logHeight h + (u : ℝ) * Height.logHeight₁ c + Height.logHeight g) / e =
        (v : ℝ) * (Height.logHeight h / e) + (u : ℝ) * (Height.logHeight₁ c / e) +
          Height.logHeight g / e := by ring
  have hsplit2 :
      (v : ℝ) * Height.logHeight a / e - (v : ℝ) * (Height.logHeight h / e) =
        (v : ℝ) * ((Height.logHeight a - Height.logHeight h) / e) := by ring
  linarith only [hcomb, hg_div_nn, hsplit1, hsplit2]

end Ms19ProductComparisonAux

theorem Conjectures.Erdos.Ms19ProductComparison : (by
  classical
  exact
    let Data := ℕ × ℕ × List (List (ℤ × List ℕ))
    let ev := fun (N : ℕ) (K : Type) [Field K] (x : Fin (N+1) → K) (p : List (ℤ × List ℕ)) =>
      (p.map fun t => (t.1 : K) * (t.2.map fun i => x ⟨i % (N+1), Nat.mod_lt _ (by omega)⟩).prod).sum
    let good := fun d : Data =>
      let m := d.1
      let n := d.2.1
      (∀ p ∈ d.2.2, ∃ k : ℕ, ∀ t ∈ p, t.2.length = k) ∧
      ∀ x : Fin (m+n+1) → ℂ, (∀ p ∈ d.2.2, ev (m+n) ℂ x p = 0) →
        (∀ j : Fin (m+1), x ⟨j.val, by omega⟩ = 0) → x = 0
    ∃ F : Data → ℕ, Computable F ∧
    ∀ d : Data, good d →
    let m := d.1
    let n := d.2.1
    let I := Fin (m+n+1)
    let J := Fin (m+1)
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ x : I → K, (∀ p ∈ d.2.2, ev (m+n) K x p = 0) →
    ∀ (S U V : Type) [Fintype S] [Fintype U] [Fintype V],
    ∀ (a : S → K) (h : U → K) (g : V → K) (c : K), a ≠ 0 → h ≠ 0 → g ≠ 0 →
    ∀ u v : ℕ, 0 < u → 0 < v →
    ∀ (σ : J → (Fin v → S)) (τ : ((Fin v → U) × (Fin u → Fin 2) × V) → I),
    (∀ j : J, x ⟨j.val, by omega⟩ = ∏ k, a (σ j k)) →
    (∀ j, x (τ j) = (∏ k, h (j.1 k)) * ((∏ k, ![c, (1 : K)] (j.2.1 k)) * g j.2.2)) →
    let e := (Module.finrank ℚ K : ℝ)
    (u : ℝ) * (Height.logHeight₁ c / e) ≤
      (v : ℝ) * ((Height.logHeight a - Height.logHeight h) / e) + (F d : ℝ)) := by
  classical
  intro Data ev good
  obtain ⟨F₀, hF₀, hCert⟩ := Conjectures.Erdos.Ms19CertificateBound
  refine ⟨fun d => (d.1 + 1) + (F₀ d) * (d.1 + d.2.1 + 1) + (F₀ d + 1),
    Ms19ProductComparisonAux.computable_bound F₀ hF₀, ?_⟩
  intro d hd m n I J K _ _ x hx_ev S U V _ _ _ a h g c ha hh hg u v _hu _hv σ τ hσ hτ _e
  obtain ⟨r, hr_le, A, b, hb_ne, hA_le, _, h_ideal⟩ := hCert d hd
  let y : J → K := fun j => x ⟨j.val, by omega⟩
  have hx_ne : x ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hh
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hg
    intro hx0
    have hval := hτ (fun _ => u₀, fun _ => (1 : Fin 2), v₀)
    rw [hx0] at hval
    have hne : (∏ _k : Fin v, h u₀) * ((∏ _k : Fin u, (![c, (1 : K)] : Fin 2 → K) 1) * g v₀) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => hu₀)
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by simp) hv₀)
    exact hne hval.symm
  have hy_ne : y ≠ 0 := by
    intro hy0
    let φ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    let xC : I → ℂ := fun i => φ (x i)
    have hxC_eq : xC = 0 := by
      apply hd.2 xC
      · intro p hp
        change (p.map fun t => (t.1 : ℂ) *
          (t.2.map fun i => φ (x ⟨Nat.mod i (m + n + 1), Nat.mod_lt _ (by omega)⟩)).prod).sum = 0
        rw [Ms19ProductComparisonAux.map_ev φ x p]
        change φ (ev (m + n) K x p) = 0
        rw [hx_ev p hp, map_zero]
      · intro j
        change φ (y j) = 0
        rw [hy0]
        simp
    apply hx_ne
    funext i
    exact (map_eq_zero_iff φ φ.injective).mp (congrFun hxC_eq i)
  let T := J × (Fin r → I)
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb_ne
  have h_eval_eq : ∀ i : I, (b : K) * x i ^ (r + 1) =
      ∑ j : T, (A (i, j) : K) * (y j.1 * ∏ k, x (j.2 k)) := by
    intro i
    have hmem := h_ideal i
    have hzero : MvPolynomial.aeval x
        ((b : MvPolynomial I ℤ) * MvPolynomial.X i ^ (r + 1) -
          ∑ j : T, (A (i, j) : MvPolynomial I ℤ) *
            (MvPolynomial.X ⟨j.1.val, by omega⟩ * ∏ k, MvPolynomial.X (j.2 k))) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨p, hp, rfl⟩
        exact (Ms19ProductComparisonAux.aeval_P x p).trans (hx_ev p hp)
      · exact map_zero _
      · intro u₁ u₂ _ _ hu₁ hu₂
        rw [map_add, hu₁, hu₂, add_zero]
      · intro r₁ u₁ _ hu₁
        rw [smul_eq_mul, map_mul, hu₁, mul_zero]
    rw [map_sub, map_mul, map_intCast, map_pow, MvPolynomial.aeval_X, map_sum] at hzero
    have hsum : (∑ j : T, MvPolynomial.aeval x
        ((A (i, j) : MvPolynomial I ℤ) *
          (MvPolynomial.X ⟨j.1.val, by omega⟩ * ∏ k, MvPolynomial.X (j.2 k)))) =
        ∑ j : T, (A (i, j) : K) * (y j.1 * ∏ k, x (j.2 k)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [y]
    rw [hsum] at hzero
    exact sub_eq_zero.mp hzero
  have hCH := Conjectures.Erdos.Ms19CertificateHeight K I J x y hx_ne hy_ne r (F₀ d + 1)
    (by omega) A (b : K) hbK (fun j => (hA_le j).trans (Nat.le_succ _)) h_eval_eq
  exact Ms19ProductComparisonAux.combine_heights x a h g c ha hh hg u v σ τ hσ hτ hr_le hCH
