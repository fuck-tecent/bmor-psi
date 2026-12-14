import Mathlib

theorem Conjectures.Erdos.Ms19BasisUnit : (by
  classical
  exact
    ∀ (K : Type) [CommRing K] (d : ℕ), 2 ≤ d →
    ∀ F : Fin 2 × Fin (d+1) → K,
    let p := fun i : Fin 2 => ∑ j : Fin (d+1), Polynomial.C (F (i,j)) * Polynomial.X ^ j.val
    let R := (Polynomial.sylvester (p 0) (p 1) d d).det
    let B := fun i : Fin 2 => ∑ j : Fin (d+1),
      MvPolynomial.C (F (i,j)) * MvPolynomial.X (0 : Fin 2) ^ j.val *
        MvPolynomial.X (1 : Fin 2) ^ (d-j.val)
    IsUnit R → ∀ k : ℕ, 1 ≤ k →
    let q := d ^ k
    let U : ℕ → Fin 2 → MvPolynomial (Fin 2) K := fun n =>
      Nat.rec (fun c : Fin 2 => MvPolynomial.X c)
        (fun _ prev c => MvPolynomial.bind₁ prev (B c)) n
    ∀ a : Fin q ≃ (Fin k → Fin d),
    let H := fun j : Fin q => ∏ i : Fin k,
      (U i.val 0) ^ (a j i).val * (U i.val 1) ^ (d-1-(a j i).val)
    let C : Matrix (Fin q) (Fin q) K := fun i j =>
      (H j).coeff (Finsupp.single 0 i.val + Finsupp.single 1 (q-1-i.val))
    IsUnit C.det) := by
  classical
  intro K inst d hd F p R B hR k hk q U a H C
  let A := MvPolynomial (Fin 2) K
  let G := fun (x y : A) (b : Fin 2) =>
    ∑ j : Fin (d+1), MvPolynomial.C (F (b,j)) * x ^ j.val * y ^ (d-j.val)
  have transfer {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι K)
      (hD : IsUnit D.det) (v : ι → A) (M : Submodule K A)
      (hm : ∀ j, (∑ i, D i j • v i) ∈ M) (l : ι) : v l ∈ M := by
    have hs : (∑ j, D⁻¹ j l • ∑ i, D i j • v i) ∈ M :=
      M.sum_mem fun j _ => M.smul_mem _ (hm j)
    have swap (i j : ι) : D⁻¹ j l * D i j = D i j * D⁻¹ j l := mul_comm _ _
    have entry (i : ι) : (∑ j, D i j * D⁻¹ j l) = if i = l then 1 else 0 := by
      change (D * D⁻¹) i l = _
      rw [Matrix.mul_nonsing_inv D hD, Matrix.one_apply]
    simp_rw [Finset.smul_sum, smul_smul, swap] at hs
    rw [Finset.sum_comm] at hs
    simp_rw [← Finset.sum_smul, entry] at hs
    simpa [ite_smul] using hs
  have hc (b : Fin 2) (l i : ℕ) : (p b * Polynomial.X ^ l).coeff i =
      ∑ j : Fin (d+1), if j.val + l = i then F (b,j) else 0 := by
    dsimp only [p]
    rw [Finset.sum_mul]
    change Polynomial.lcoeff K i _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (Polynomial.C (F (b,j)) * Polynomial.X ^ j.val * Polynomial.X ^ l).coeff i = _
    rw [mul_assoc, ← pow_add]
    simp [eq_comm]
  have col (x y z : A) (b : Fin 2) (l : ℕ) (hl : l < d) :
      (∑ i : Fin (d+d), ((p b * Polynomial.X ^ l).coeff i.val) •
        (z * x ^ i.val * y ^ (d+d-1-i.val))) =
      z * x ^ l * y ^ (d-1-l) * G x y b := by
    simp_rw [hc, Finset.sum_smul]
    rw [Finset.sum_comm]
    unfold G
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let u : Fin (d+d) := ⟨j.val+l, by omega⟩
    rw [Finset.sum_eq_single u]
    · dsimp only [u]
      rw [ite_eq_left rfl, show d+d-1-(j.val+l) = (d-j.val)+(d-1-l) by omega,
        pow_add, pow_add, MvPolynomial.smul_eq_C_mul]
      ac_rfl
    · intro i _ hi
      rw [ite_eq_right (show j.val+l ≠ i.val from fun e => hi (Fin.ext e.symm)), zero_smul]
    · simp
  let S := Polynomial.sylvester (p 0) (p 1) d d
  have hS : IsUnit S.det := hR
  have shifted (b : Fin 2) (l i : ℕ) :
      (if l ≤ i ∧ i ≤ l+d then (p b).coeff (i-l) else 0) =
        (p b * Polynomial.X ^ l).coeff i := by
    have h0 := hc b 0 (i-l)
    rw [pow_zero, mul_one] at h0
    rw [hc b l i, h0]
    split
    · apply Finset.sum_congr rfl
      intro j _
      simp only [show j.val + 0 = i-l ↔ j.val + l = i by omega]
    · symm
      apply Finset.sum_eq_zero
      intro j _
      rw [ite_eq_right (show j.val + l ≠ i by omega)]
  have usable : ∃ D : Matrix (Fin (d+d)) (Fin (d+d)) K, IsUnit D.det ∧
      ∀ j, ∃ (b : Fin 2) (l : ℕ), l < d ∧
        ∀ i, D i j = (p b * Polynomial.X ^ l).coeff i.val := by
    refine ⟨S, hS, ?_⟩
    intro j
    refine Fin.addCases ?_ ?_ j
    · intro t
      refine ⟨1, t.val, t.isLt, ?_⟩
      intro i
      simpa [S, Polynomial.sylvester] using shifted 1 t.val i.val
    · intro t
      refine ⟨0, t.val, t.isLt, ?_⟩
      intro i
      simpa only [S, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
        using shifted 0 t.val i.val
  have block (x y z : A) (M : Submodule K A)
      (hm : ∀ (b : Fin 2) (l : ℕ), l < d →
        z * x^l * y^(d-1-l) * G x y b ∈ M)
      (r s : ℕ) (hrs : r+s = d+d-1) : z * x^r * y^s ∈ M := by
    obtain ⟨D, hD, ht⟩ := usable
    have hv (j : Fin (d+d)) :
        (∑ i, D i j • (z * x^i.val * y^(d+d-1-i.val))) ∈ M := by
      obtain ⟨b, l, hl, he⟩ := ht j
      simp_rw [he]
      rw [col x y z b l hl]
      exact hm b l hl
    have ht' := transfer D hD (fun i => z * x^i.val * y^(d+d-1-i.val)) M hv
      ⟨r, by omega⟩
    change z * x^r * y^(d+d-1-r) ∈ M at ht'
    rwa [show d+d-1-r = s by omega] at ht'
  have liftForms (x y : A) (M : Submodule K A) (n : ℕ) :
      ∀ z : A, (∀ l m u v : ℕ, l+m = d-1 → u+v = n →
        z * x^l * y^m * G x y 0 ^ u * G x y 1 ^ v ∈ M) →
      ∀ r s : ℕ, r+s = d*n+(d-1) → z * x^r * y^s ∈ M := by
    induction n with
    | zero =>
      intro z hz r s hrs
      simp only [mul_zero, zero_add] at hrs
      simpa using hz r s 0 0 hrs rfl
    | succ n ih =>
      intro z hz r s hrs
      rw [Nat.mul_succ] at hrs
      have hstep (b : Fin 2) (i j : ℕ) (hij : i+j = d*n+(d-1)) :
          z * G x y b * x^i * y^j ∈ M := by
        refine ih (z * G x y b) ?_ i j hij
        intro l m u v hlm huv
        have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
        rcases hb with rfl | rfl
        · convert hz l m (u+1) v hlm (by omega) using 1
          rw [pow_succ]
          ac_rfl
        · convert hz l m u (v+1) hlm (by omega) using 1
          rw [pow_succ]
          ac_rfl
      let i := min r (d+d-1)
      let j := d+d-1-i
      have hi : i ≤ r := min_le_left _ _
      have hj : j ≤ s := by dsimp [j, i]; omega
      have hij : i+j = d+d-1 := by dsimp [j, i]; omega
      have h := block x y (z * x^(r-i) * y^(s-j)) M
        (by
          intro b l hl
          have h' := hstep b (r-i+l) (s-j+(d-1-l)) (by omega)
          rw [pow_add, pow_add] at h'
          convert h' using 1
          ac_rfl) i j hij
      rw [show z * x^(r-i) * y^(s-j) * x^i * y^j =
          z * x^r * y^s by
            calc
              _ = z * x^(r-i+i) * y^(s-j+j) := by rw [pow_add, pow_add]; ac_rfl
              _ = _ := by rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]] at h
      exact h
  have digits (M : Submodule K A) (n : ℕ) :
      ∀ W : ℕ → Fin 2 → A, (∀ i b, W (i+1) b = G (W i 0) (W i 1) b) →
      ∀ z : A, (∀ f : Fin n → Fin d,
        z * (∏ i : Fin n, (W i.val 0) ^ (f i).val *
          (W i.val 1) ^ (d-1-(f i).val)) ∈ M) →
      ∀ r s : ℕ, r+s = d^n-1 → z * W 0 0 ^ r * W 0 1 ^ s ∈ M := by
    induction n with
    | zero =>
      intro W hW z hz r s hrs
      simp at hrs
      have hr : r = 0 := by omega
      have hs : s = 0 := by omega
      simpa [hr, hs] using hz Fin.elim0
    | succ n ih =>
      intro W hW z hz r s hrs
      have hp : 0 < d^n := pow_pos (by omega) _
      have he : d^(n+1)-1 = d*(d^n-1)+(d-1) := by
        rw [pow_succ, Nat.mul_comm (d^n), Nat.mul_sub, Nat.mul_one]
        have : d ≤ d*d^n := by simpa using Nat.mul_le_mul_left d hp
        omega
      rw [he] at hrs
      refine liftForms (W 0 0) (W 0 1) M (d^n-1) z ?_ r s hrs
      intro l m u v hlm huv
      rw [← hW 0 0, ← hW 0 1]
      refine ih (fun i => W (i+1)) (fun i b => hW (i+1) b)
        (z * W 0 0 ^ l * W 0 1 ^ m) ?_ u v huv
      intro f
      let c : Fin d := ⟨l, by omega⟩
      have h := hz (Fin.cons c f)
      rw [Fin.prod_univ_succ] at h
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, c,
        show d-1-l = m by omega, mul_assoc] at h
      simpa only [mul_assoc] using h
  have hU (i : ℕ) (b : Fin 2) : U (i+1) b = G (U i 0) (U i 1) b := by
    change MvPolynomial.bind₁ (U i) (B b) = _
    simp [B, G]
  let M : Submodule K A := Submodule.span K (Set.range H)
  have express (g : A) (hg : g ∈ M) : ∃ w : Fin q → K, (∑ j, w j • H j) = g := by
    change g ∈ Submodule.span K (Set.range H) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact ⟨fun t => if t = j then 1 else 0, by simp [ite_smul]⟩
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add g h _ _ ig ih =>
      obtain ⟨w, rfl⟩ := ig
      obtain ⟨v, rfl⟩ := ih
      exact ⟨fun j => w j + v j, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul c g _ ig =>
      obtain ⟨w, rfl⟩ := ig
      exact ⟨fun j => c * w j, by simp [Finset.smul_sum, smul_smul]⟩
  have hH (f : Fin k → Fin d) :
      (1 : A) * (∏ i : Fin k, (U i.val 0) ^ (f i).val *
        (U i.val 1) ^ (d-1-(f i).val)) ∈ M := by
    obtain ⟨j, rfl⟩ := a.surjective f
    rw [one_mul]
    change H j ∈ M
    exact Submodule.subset_span (Set.mem_range_self j)
  let e : Fin q → (Fin 2 →₀ ℕ) := fun i =>
    Finsupp.single 0 i.val + Finsupp.single 1 (q-1-i.val)
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    simpa [e, Finsupp.single_apply] using congrArg (fun u : Fin 2 →₀ ℕ => u 0) hij
  have hh (j : Fin q) : ∃ w : Fin q → K, (∑ t, w t • H t) =
      MvPolynomial.monomial (e j) (1 : K) := by
    have hj := digits M k U hU 1 hH j.val (q-1-j.val) (by change _ = q-1; omega)
    rw [one_mul] at hj
    change MvPolynomial.X (0 : Fin 2) ^ j.val *
      MvPolynomial.X (1 : Fin 2) ^ (q-1-j.val) ∈ M at hj
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul] at hj
    exact express _ hj
  choose w hw using hh
  let D : Matrix (Fin q) (Fin q) K := fun i j => w j i
  have hCD : C * D = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have cs (s : Finset (Fin q)) :
        (∑ t ∈ s, w j t • H t).coeff (e i) =
          ∑ t ∈ s, (H t).coeff (e i) * w j t := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert t s ht ih =>
        rw [Finset.sum_insert ht, Finset.sum_insert ht, ← ih]
        simp [mul_comm]
    change (∑ t, (H t).coeff (e i) * w j t) = _
    rw [← cs Finset.univ, hw j]
    change (Finsupp.single (e j) (1 : K)) (e i) = _
    rw [Finsupp.single_apply]
    have hij : e i = e j ↔ i = j := he.eq_iff
    have hji : e j = e i ↔ j = i := he.eq_iff
    grind
  have hdet := congrArg Matrix.det hCD
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact ⟨⟨C.det, D.det, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
