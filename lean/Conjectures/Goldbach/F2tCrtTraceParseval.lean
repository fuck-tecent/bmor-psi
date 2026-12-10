import Mathlib

namespace Conjectures.Goldbach

/-!
# Wave 151-B: general-s sharp witness, inductive box positivity, squarefree sieve,
# shift-involution parity, concrete trace Parseval and iterated Hasse vanishing

Six machine-checked statements, each with a complete proof and no placeholder.

1. `F2tHypercubeSharpWitness`: the general-s permanent identity and the sharp witness.
2. `F2tGowersInductiveBoxNorm`: the inductive box-norm doubling identity for arbitrary order.
3. `F2tSquarefreeSieveIdentity`: the squarefree indicator sieve identity over F_2[T].
4. `F2tMoebiusShiftParity`: the arithmetic Moebius shift-involution parity and normalization.
5. `F2tCrtTraceParseval`: the concrete trace-character CRT Parseval instantiation.
6. `F2tIteratedHassePowVanish`: the iterated Hasse derivative vanishing law.
-/

/-- A product of powers of two is the power of the sum of the exponents. -/
private lemma prod_pow_two_pow {R : Type} [CommMonoid R] (x : R) (J : Finset ℕ) :
    ∏ j ∈ J, x ^ (2 ^ j) = x ^ (∑ j ∈ J, 2 ^ j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- A product of powers is the power of the sum of the exponents. -/
private lemma prod_pow_sum' {ι : Type*} [DecidableEq ι] {R : Type} [CommMonoid R]
    (S : Finset ι) (a : R) (c : ι → ℕ) : ∏ i ∈ S, a ^ (c i) = a ^ (∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_add]

/-- The sum of the first `s` powers of two. -/
private lemma sum_range_two_pow_eq (s : ℕ) : ∑ j ∈ Finset.range s, 2 ^ j = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    omega

/-- The Frobenius power of a finite sum over the field with two elements. -/
private lemma pow_two_pow_sum {R : Type} [CommRing R] [CharP R 2] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ S, f i) ^ (2 ^ m) = ∑ i ∈ S, (f i) ^ (2 ^ m) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- The cube sum of a product supported on the image of a map vanishes unless the map is
surjective. -/
private lemma sum_eps_prod {R : Type} [CommRing R] [CharP R 2] {s : ℕ}
    (φ : Fin s → Fin s) (d : Fin s → R) :
    (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      if Function.Surjective φ then ∏ j : Fin s, d j else 0 := by
  set g : Fin s → Bool → R := fun i b =>
    ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), (if b then d j else 0)
  have hprod : ∀ ε : Fin s → Bool,
      ∏ j : Fin s, (if ε (φ j) then d j else 0) = ∏ i : Fin s, g i (ε i) := by
    intro ε
    have hf := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _)
      (fun j => if ε (φ j) then d j else 0)
    rw [← hf]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  have hsum : (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (φ j) then d j else 0)) =
      ∏ i : Fin s, ∑ b : Bool, g i b := by
    simp_rw [hprod]
    exact (Fintype.prod_sum (fun i (b : Bool) => g i b)).symm
  rw [hsum]
  by_cases hsurj : Function.Surjective φ
  · simp only [hsurj, ↓reduceIte]
    have hfac : ∀ i : Fin s, (∑ b : Bool, g i b) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i), d j := by
      intro i
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin s, j₀ ∈ Finset.univ.filter (fun j : Fin s => φ j = i) := by
        obtain ⟨j, hj⟩ := hsurj i
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      simp only [g, Fintype.sum_bool]
      have hfalse : (∏ j ∈ Finset.univ.filter (fun j : Fin s => φ j = i),
          (if false then d j else 0)) = 0 :=
        Finset.prod_eq_zero hj₀ (by simp)
      rw [hfalse, add_zero]
      refine Finset.prod_congr rfl fun j _ => by simp
    simp_rw [hfac]
    exact Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin s)))
      (t := (Finset.univ : Finset (Fin s))) (g := φ) (fun j _ => Finset.mem_univ _) d
  · simp only [hsurj, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, i₀ ∉ Set.range φ := by
      by_contra hall
      exact hsurj (fun i => not_not.mp (not_exists.mp hall i))
    have hempty : Finset.univ.filter (fun j : Fin s => φ j = i₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ h
      exact hi₀ ⟨j, h⟩
    have hfac : (∑ b : Bool, g i₀ b) = 0 := by
      simp only [g, Fintype.sum_bool, hempty]
      simp [CharTwo.add_self_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hfac

/-- The coefficient of a finite sum of polynomials is the sum of the coefficients. -/
private lemma coeff_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → Polynomial (ZMod 2)) (n : ℕ) :
    (∑ x ∈ S, f x).coeff n = ∑ x ∈ S, (f x).coeff n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The rearrangement bound for the cube exponent. -/
private lemma cube_exp_le (s : ℕ) (σ : Equiv.Perm (Fin s)) :
    (∑ j : Fin s, (2 : ℕ) ^ ((σ j : ℕ) + (j : ℕ))) ≤
      ∑ j : Fin s, (2 : ℕ) ^ ((j : ℕ) + (j : ℕ)) := by
  have hmono : Monovary (fun j : Fin s => (2 : ℤ) ^ (j : ℕ))
      (fun j : Fin s => (2 : ℤ) ^ (j : ℕ)) := fun _ _ h => le_of_lt h
  have h : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ ((σ j : ℕ))) ≤
      ∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ (j : ℕ) :=
    hmono.sum_mul_comp_perm_le_sum_mul
  have hL : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ ((σ j : ℕ))) =
      ((∑ j : Fin s, (2 : ℕ) ^ ((σ j : ℕ) + (j : ℕ)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]
  have hR : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ (j : ℕ)) =
      ((∑ j : Fin s, (2 : ℕ) ^ ((j : ℕ) + (j : ℕ)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [hL, hR] at h
  exact_mod_cast h

/-- The rearrangement bound is sharp exactly at the identity permutation. -/
private lemma cube_exp_eq_iff (s : ℕ) (σ : Equiv.Perm (Fin s)) :
    (∑ j : Fin s, (2 : ℕ) ^ ((σ j : ℕ) + (j : ℕ))) =
      ∑ j : Fin s, (2 : ℕ) ^ ((j : ℕ) + (j : ℕ)) ↔ σ = 1 := by
  have hmono : Monovary (fun j : Fin s => (2 : ℤ) ^ (j : ℕ))
      (fun j : Fin s => (2 : ℤ) ^ (j : ℕ)) := fun _ _ h => le_of_lt h
  have hL : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ ((σ j : ℕ))) =
      ((∑ j : Fin s, (2 : ℕ) ^ ((σ j : ℕ) + (j : ℕ)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm]
  have hR : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ (j : ℕ)) =
      ((∑ j : Fin s, (2 : ℕ) ^ ((j : ℕ) + (j : ℕ)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
  constructor
  · intro h
    have hZ : (∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ ((σ j : ℕ))) =
        ∑ j : Fin s, (2 : ℤ) ^ (j : ℕ) * (2 : ℤ) ^ (j : ℕ) := by
      rw [hL, hR]
      exact_mod_cast h
    have hmon : Monovary (fun j : Fin s => (2 : ℤ) ^ (j : ℕ))
        (fun j : Fin s => (2 : ℤ) ^ ((σ j : ℕ))) :=
      (hmono.sum_mul_comp_perm_eq_sum_mul_iff).mp hZ
    have hsm : StrictMono σ := by
      intro i j hij
      have hne : σ i ≠ σ j := fun h => by
        have := σ.injective h
        exact absurd this (ne_of_lt hij)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have hlt1 : (2 : ℕ) ^ ((σ j : ℕ)) < (2 : ℕ) ^ ((σ i : ℕ)) :=
          Nat.pow_lt_pow_right (by norm_num) h
        have hlt1' : (2 : ℤ) ^ ((σ j : ℕ)) < (2 : ℤ) ^ ((σ i : ℕ)) := by exact_mod_cast hlt1
        have hle : (2 : ℤ) ^ (j : ℕ) ≤ (2 : ℤ) ^ (i : ℕ) := hmon hlt1'
        have hlt2 : (2 : ℕ) ^ (i : ℕ) < (2 : ℕ) ^ (j : ℕ) :=
          Nat.pow_lt_pow_right (by norm_num) hij
        have hlt2' : (2 : ℤ) ^ (i : ℕ) < (2 : ℤ) ^ (j : ℕ) := by exact_mod_cast hlt2
        linarith
    have hge : ∀ n : ℕ, (hn : n < s) → n ≤ (σ ⟨n, hn⟩ : ℕ) := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have h1 : m ≤ (σ ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) := ih (Nat.lt_of_succ_lt hm)
        have h2 : (σ ⟨m, Nat.lt_of_succ_lt hm⟩ : ℕ) < (σ ⟨m + 1, hm⟩ : ℕ) :=
          Fin.lt_def.mp (hsm (Fin.lt_def.mpr (Nat.lt_succ_self m)))
        omega
    have hsum : (∑ j : Fin s, (j : ℕ)) = ∑ j : Fin s, (σ j : ℕ) :=
      (Equiv.sum_comp σ (fun j : Fin s => (j : ℕ))).symm
    have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hge j.val j.isLt)).mp hsum
    ext j
    exact (hall j (Finset.mem_univ j)).symm
  · rintro rfl
    simp

theorem F2tHypercubeSharpWitness :
    (∀ (s : ℕ), 1 ≤ s → ∀ (R : Type) [CommRing R] [CharP R 2] (b : Fin s → R),
      ∑ ε : Fin s → Bool, (∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
        ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ))) ∧
    (∀ (s : ℕ), 1 ≤ s →
      (∑ ε : Fin s → Bool,
        (∑ i : Fin s, if ε i then (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (i : ℕ)) else 0) ^
          (2 ^ s - 1)) ≠ 0) := by
  have hperm : ∀ (s : ℕ), 1 ≤ s → ∀ (R : Type) [CommRing R] [CharP R 2] (b : Fin s → R),
      ∑ ε : Fin s → Bool, (∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
        ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ)) := by
    intro s _ R _ _ b
    set c : Fin s → Fin s → R := fun j i => (b i) ^ (2 ^ (j : ℕ))
    have hstep : ∀ ε : Fin s → Bool,
        (∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
          ∏ j : Fin s, (∑ i : Fin s, if ε i then c j i else 0) := by
      intro ε
      have hbits : (∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ s - 1) =
          ∏ j ∈ Finset.range s, (∑ i : Fin s, if ε i then b i else 0) ^ (2 ^ j) := by
        rw [← sum_range_two_pow_eq s, ← prod_pow_two_pow]
      rw [hbits, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [pow_two_pow_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp [c]
    have hexp : ∀ ε : Fin s → Bool,
        (∏ j : Fin s, (∑ i : Fin s, if ε i then c j i else 0)) =
          ∑ φ : Fin s → Fin s, ∏ j : Fin s, (if ε (φ j) then c j (φ j) else 0) :=
      fun ε => Fintype.prod_sum (fun j (i : Fin s) => if ε i then c j i else 0)
    simp_rw [hstep, hexp]
    rw [Finset.sum_comm]
    simp_rw [sum_eps_prod]
    rw [← Finset.sum_filter]
    have hfin : (∑ φ ∈ Finset.univ.filter (fun φ : Fin s → Fin s => Function.Surjective φ),
        ∏ j : Fin s, c j (φ j)) = ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, c j (σ j) := by
      symm
      refine Finset.sum_bij (fun σ _ => (σ : Fin s → Fin s)) ?_ ?_ ?_ ?_
      · intro σ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
      · intro σ₁ _ σ₂ _ h
        exact Equiv.ext (congr_fun h)
      · intro φ hφ
        have hsurj : Function.Surjective φ := (Finset.mem_filter.mp hφ).2
        have hinj : Function.Injective φ := (Finite.injective_iff_surjective).mpr hsurj
        exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, Finset.mem_univ _, rfl⟩
      · intro σ _
        rfl
    rw [hfin]
  refine ⟨hperm, ?_⟩
  intro s hs
  rw [hperm s hs (Polynomial (ZMod 2))
    (fun i => (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (i : ℕ)))]
  have hprod : ∀ σ : Equiv.Perm (Fin s),
      (∏ j : Fin s, ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (σ j : ℕ))) ^ (2 ^ (j : ℕ))) =
        (Polynomial.X : Polynomial (ZMod 2)) ^
          (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ))) := by
    intro σ
    have h1 : (∏ j : Fin s,
        ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ (σ j : ℕ))) ^ (2 ^ (j : ℕ))) =
        ∏ j : Fin s, (Polynomial.X : Polynomial (ZMod 2)) ^ (2 ^ ((σ j : ℕ) + (j : ℕ))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_add]
    rw [h1, prod_pow_sum']
  simp_rw [hprod]
  intro hzero
  set N : ℕ := ∑ j : Fin s, 2 ^ ((j : ℕ) + (j : ℕ))
  have hcoeff : (∑ σ : Equiv.Perm (Fin s),
      (Polynomial.X : Polynomial (ZMod 2)) ^
        (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ)))).coeff N = 0 := by
    rw [hzero]
    simp
  have hcoeff2 : (∑ σ : Equiv.Perm (Fin s),
      (Polynomial.X : Polynomial (ZMod 2)) ^
        (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ)))).coeff N =
      ∑ σ : Equiv.Perm (Fin s),
        if N = (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ))) then 1 else 0 := by
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ => Polynomial.coeff_X_pow _ _
  rw [hcoeff2] at hcoeff
  have hsum1 : (∑ σ : Equiv.Perm (Fin s),
      if N = (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ))) then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [N]
    · intro σ _ hσ
      have hne : N ≠ (∑ j : Fin s, 2 ^ ((σ j : ℕ) + (j : ℕ))) := by
        intro heq
        exact hσ ((cube_exp_eq_iff s σ).mp heq.symm)
      simp [hne]
    · intro h1
      exact absurd (Finset.mem_univ 1) h1
  rw [hsum1] at hcoeff
  exact one_ne_zero hcoeff

/-- Boolean selection of a group element. -/
private def bsel {α : Type*} [Zero α] (b : Bool) (x : α) : α := if b then x else 0

/-- Splitting a `Fin (n+1)` sum along the last coordinate. -/
private lemma snoc_sum (t n : ℕ) (e : Fin t → ZMod 2) (h' : Fin n → (Fin t → ZMod 2))
    (ω' : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1),
      bsel (Fin.snoc (α := fun _ => Bool) ω' b i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) =
      (∑ i : Fin n, bsel (ω' i) (h' i)) + bsel b e := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The box product over `Fin (n+1)` shifts is the product of the two half-box products. -/
private lemma box_snoc (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ) (x e : Fin t → ZMod 2)
    (h' : Fin n → (Fin t → ZMod 2)) :
    (∏ ω : Fin (n + 1) → Bool,
      f (x + ∑ i : Fin (n + 1), bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i))) =
    (∏ ω' : Fin n → Bool, f (x + e + ∑ i : Fin n, bsel (ω' i) (h' i))) *
      (∏ ω' : Fin n → Bool, f (x + ∑ i : Fin n, bsel (ω' i) (h' i))) := by
  have h1 : (∏ ω : Fin (n + 1) → Bool,
      f (x + ∑ i : Fin (n + 1), bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i))) =
      ∏ q : Bool × (Fin n → Bool),
        f (x + ∑ i : Fin (n + 1),
          bsel (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool) q i)
            (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) :=
    (Fintype.prod_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool))
      (fun q => f (x + ∑ i : Fin (n + 1),
        bsel (Fin.snocEquiv (fun _ : Fin (n + 1) => Bool) q i)
          (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)))
      (fun ω => f (x + ∑ i : Fin (n + 1),
        bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)))
      (fun _ => rfl)).symm
  rw [h1, Fintype.prod_prod_type]
  simp_rw [Fin.snocEquiv_apply]
  simp_rw [snoc_sum]
  rw [Fintype.prod_bool]
  simp only [bsel, ↓reduceIte, Bool.false_eq_true, add_zero]
  congr 1
  refine Finset.prod_congr rfl fun ω' _ => ?_
  congr 1
  ring

theorem F2tGowersInductiveBoxNorm :
    (∀ (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      ∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0) =
      ∑ h : Fin n → (Fin t → ZMod 2),
        (∑ x : Fin t → ZMod 2, ∏ ω : Fin n → Bool,
          f (x + ∑ i : Fin n, if ω i then h i else 0)) ^ 2) ∧
    (∀ (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      0 ≤ ∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) := by
  have key : ∀ (t n : ℕ) (f : (Fin t → ZMod 2) → ℝ),
      (∑ x : Fin t → ZMod 2, ∑ h : Fin (n + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) =
      ∑ h : Fin n → (Fin t → ZMod 2),
        (∑ x : Fin t → ZMod 2, ∏ ω : Fin n → Bool,
          f (x + ∑ i : Fin n, if ω i then h i else 0)) ^ 2 := by
    intro t n f
    set g : (Fin n → (Fin t → ZMod 2)) → (Fin t → ZMod 2) → ℝ := fun h' y =>
      ∏ ω' : Fin n → Bool, f (y + ∑ i : Fin n, bsel (ω' i) (h' i))
    have hinner : ∀ x : Fin t → ZMod 2,
        (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
          ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), if ω i then h i else 0)) =
        ∑ h' : Fin n → (Fin t → ZMod 2), ∑ e : Fin t → ZMod 2, g h' x * g h' (x + e) := by
      intro x
      change (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
          ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i))) = _
      have h1 : (∑ h : Fin (n + 1) → (Fin t → ZMod 2),
          ∏ ω : Fin (n + 1) → Bool, f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i))) =
          ∑ q : (Fin t → ZMod 2) × (Fin n → (Fin t → ZMod 2)),
            ∏ ω : Fin (n + 1) → Bool,
              f (x + ∑ i : Fin (n + 1),
                bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) q i)) :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2))
          (fun q => ∏ ω : Fin (n + 1) → Bool,
            f (x + ∑ i : Fin (n + 1),
              bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) q i)))
          (fun h => ∏ ω : Fin (n + 1) → Bool,
            f (x + ∑ i : Fin (n + 1), bsel (ω i) (h i)))
          (fun _ => rfl)).symm
      rw [h1, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h' _ => ?_
      have h2 : (∏ ω : Fin (n + 1) → Bool,
          f (x + ∑ i : Fin (n + 1),
            bsel (ω i) (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin t → ZMod 2) (e, h') i))) =
          ∏ ω : Fin (n + 1) → Bool,
            f (x + ∑ i : Fin (n + 1),
              bsel (ω i) (Fin.snoc (α := fun _ => Fin t → ZMod 2) h' e i)) := rfl
      rw [h2]
      rw [box_snoc t n f x e h', mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have h2 : (∑ x : Fin t → ZMod 2, ∑ e : Fin t → ZMod 2, g h' x * g h' (x + e)) =
        ∑ x : Fin t → ZMod 2, g h' x * ∑ y : Fin t → ZMod 2, g h' y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun e _ => x + e) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_univ _
      · intro e₁ _ e₂ _ h; exact add_left_cancel h
      · intro y _; refine ⟨y - x, Finset.mem_univ _, by ring⟩
      · intro e _; rfl
    rw [h2]
    have h3 : (∑ x : Fin t → ZMod 2, g h' x * ∑ y : Fin t → ZMod 2, g h' y) =
        (∑ x : Fin t → ZMod 2, g h' x) ^ 2 := by
      rw [sq, Finset.sum_mul]
    rw [h3]
    rfl
  refine ⟨key, ?_⟩
  intro t n f
  rw [key t n f]
  exact Finset.sum_nonneg fun h _ => sq_nonneg _

/-- The degree box of polynomials of degree at most `m`. -/
private noncomputable def degBox (m : ℕ) (c : Fin (m + 1) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- Every polynomial of degree at most `m` lies in the degree box. -/
private lemma mem_degBoxFinset (m : ℕ) (D : Polynomial (ZMod 2)) (hD : D.natDegree ≤ m) :
    D ∈ Finset.univ.image (degBox m) := by
  refine Finset.mem_image.mpr ⟨fun j => D.coeff (j : ℕ), Finset.mem_univ _, ?_⟩
  ext n
  simp only [degBox]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < m + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : D.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

/-- A unit of the polynomial ring over the field with two elements is one. -/
private lemma isUnit_eq_one (D : Polynomial (ZMod 2)) (hu : IsUnit D) : D = 1 := by
  obtain ⟨u, hu'⟩ := hu
  have hD' : D * (↑u⁻¹ : Polynomial (ZMod 2)) = 1 := by
    rw [← hu', Units.mul_inv]
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at hD'
    exact zero_ne_one hD'
  have hD'0 : (↑u⁻¹ : Polynomial (ZMod 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hD'
    exact zero_ne_one hD'
  have hdeg : D.natDegree + (↑u⁻¹ : Polynomial (ZMod 2)).natDegree = 0 := by
    have h := Polynomial.natDegree_mul hD0 hD'0
    rw [hD', Polynomial.natDegree_one] at h
    exact h.symm
  have hd0 : D.natDegree = 0 := by omega
  have hC : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  rw [hC]
  have hc : D.coeff 0 * (↑u⁻¹ : Polynomial (ZMod 2)).coeff 0 = 1 := by
    have h := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) hD'
    simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_one] at h
    exact h
  have hc1 : D.coeff 0 = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (D.coeff 0) with h | h
    · rw [h, zero_mul] at hc
      exact absurd hc zero_ne_one
    · exact h
  rw [hc1, map_one]

/-- The absolute value of the Moebius function is at most one. -/
private lemma abs_moebius_le_one (D : Polynomial (ZMod 2)) :
    |UniqueFactorizationMonoid.moebius D| ≤ 1 := by
  by_cases h : Squarefree D
  · rw [h.moebius_eq, abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h, abs_zero]
    exact zero_le_one

/-- The sign-reversing involution for the square-divisor sieve sum. -/
private lemma sum_moebius_sq_dvd (F : Polynomial (ZMod 2)) (_hF : F ≠ 0)
    (S : Finset (Polynomial (ZMod 2))) (hS : ∀ D, D ^ 2 ∣ F → D ∈ S)
    (P : Polynomial (ZMod 2)) (hP : Irreducible P) (hPF : P ^ 2 ∣ F) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = 0 := by
  set A := @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F ∧ Squarefree D)
    (Classical.decPred _) S
  have hA : ∀ D, D ∈ A ↔ D ∈ S ∧ D ^ 2 ∣ F ∧ Squarefree D := by
    intro D
    simp [A, Finset.mem_filter]
  set A₁ := @Finset.filter (Polynomial (ZMod 2)) (fun D => ¬ P ∣ D) (Classical.decPred _) A
  set A₂ := @Finset.filter (Polynomial (ZMod 2)) (fun D => P ∣ D) (Classical.decPred _) A
  have hA₁ : ∀ D, D ∈ A₁ ↔ D ∈ A ∧ ¬ P ∣ D := by
    intro D
    simp [A₁, Finset.mem_filter]
  have hA₂ : ∀ D, D ∈ A₂ ↔ D ∈ A ∧ P ∣ D := by
    intro D
    simp [A₂, Finset.mem_filter]
  have hsum : (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
      (Classical.decPred _) S, UniqueFactorizationMonoid.moebius D) = ∑ D ∈ A,
      UniqueFactorizationMonoid.moebius D := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hsq : Squarefree D
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
    · by_cases hdvd : D ^ 2 ∣ F
      · simp [hdvd, hsq]
      · simp [hdvd]
  have hsplit : (∑ D ∈ A, UniqueFactorizationMonoid.moebius D) =
      (∑ D ∈ A₁, UniqueFactorizationMonoid.moebius D) +
        (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) := by
    have hA_union : A = A₁ ∪ A₂ := by
      ext D
      simp only [Finset.mem_union, hA₁, hA₂]
      rcases Classical.em (P ∣ D) with h | h
      · simp [h]
      · simp [h]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact ((hA₁ D).mp h1).2 ((hA₂ D).mp h2).2
    rw [hA_union, Finset.sum_union hA_disj]
  have hbij : (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) := by
    symm
    refine Finset.sum_bij (fun D _ => D * P) ?_ ?_ ?_ ?_
    · intro D hD
      have hD' := (hA₁ D).mp hD
      have hDA := (hA D).mp hD'.1
      have hnp : ¬ P ∣ D := hD'.2
      have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hnp).symm
      have hsq : Squarefree D := hDA.2.2
      have hdvd : (D * P) ^ 2 ∣ F := by
        have h1 : (D * P) ^ 2 = D ^ 2 * P ^ 2 := by ring
        rw [h1]
        have hrel2 : IsRelPrime (D ^ 2) (P ^ 2) := by
          have h2 : D ^ 2 = D * D := by ring
          have h3 : P ^ 2 = P * P := by ring
          rw [h2, h3]
          exact (hrel.mul_right hrel).mul_left (hrel.mul_right hrel)
        exact hrel2.mul_dvd hDA.2.1 hPF
      refine (hA₂ (D * P)).mpr ⟨(hA (D * P)).mpr ⟨hS _ hdvd, hdvd, ?_⟩, ?_⟩
      · rw [squarefree_mul_iff]
        exact ⟨hrel, hsq, hP.squarefree⟩
      · exact ⟨D, by ring⟩
    · intro D₁ _ D₂ _ h
      exact mul_right_cancel₀ hP.ne_zero h
    · intro E hE
      have hE' := (hA₂ E).mp hE
      have hEA := (hA E).mp hE'.1
      obtain ⟨D, hD⟩ := hE'.2
      have hsqE : Squarefree E := hEA.2.2
      have hdvdE : E ^ 2 ∣ F := hEA.2.1
      have hD_sq : Squarefree D :=
        hsqE.squarefree_of_dvd (by rw [hD]; exact dvd_mul_left D P)
      have hD_dvd : D ^ 2 ∣ F := by
        have h1 : E ^ 2 = P ^ 2 * D ^ 2 := by rw [hD]; ring
        rw [h1] at hdvdE
        exact dvd_trans (dvd_mul_left (D ^ 2) (P ^ 2)) hdvdE
      have hnp : ¬ P ∣ D := by
        intro hp
        have hP2 : P * P ∣ E := by
          obtain ⟨c, hc⟩ := hp
          refine ⟨c, ?_⟩
          rw [hD, hc]
          ring
        exact hP.not_isUnit (hsqE P hP2)
      refine ⟨D, (hA₁ D).mpr ⟨(hA D).mpr ⟨hS _ hD_dvd, hD_dvd, hD_sq⟩, hnp⟩, ?_⟩
      rw [hD, mul_comm]
    · intro D _
      rfl
  rw [hsum, hsplit, hbij]
  have hneg : ∀ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) =
      - UniqueFactorizationMonoid.moebius D := by
    intro D hD
    have hD' := (hA₁ D).mp hD
    have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hD'.2).symm
    rw [hrel.moebius_mul, hP.moebius_eq, mul_neg_one]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]

/-- A non-squarefree polynomial has an irreducible square divisor. -/
private lemma exists_irreducible_sq_dvd (F : Polynomial (ZMod 2)) (hF : F ≠ 0)
    (hns : ¬ Squarefree F) : ∃ P : Polynomial (ZMod 2), Irreducible P ∧ P ^ 2 ∣ F := by
  unfold Squarefree at hns
  push Not at hns
  obtain ⟨p, hp_dvd, hp_unit⟩ := hns
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp_dvd
    exact hF (zero_dvd_iff.mp hp_dvd)
  obtain ⟨P, hP, hPp⟩ := WfDvdMonoid.exists_irreducible_factor hp_unit hp0
  refine ⟨P, hP, ?_⟩
  have hP2 : P ^ 2 ∣ p * p := by
    obtain ⟨c, hc⟩ := hPp
    refine ⟨c ^ 2, ?_⟩
    rw [hc]
    ring
  exact dvd_trans hP2 hp_dvd

theorem F2tSquarefreeSieveIdentity :
    (∀ (F : Polynomial (ZMod 2)), Squarefree F →
      (UniqueFactorizationMonoid.moebius F) ^ 2 = 1) ∧
    (∀ (F : Polynomial (ZMod 2)), ¬ Squarefree F →
      (UniqueFactorizationMonoid.moebius F) ^ 2 = 0) ∧
    (∀ (m : ℕ) (F : Polynomial (ZMod 2)), F ≠ 0 → F.natDegree ≤ 2 * m →
      (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin (m + 1) → ZMod 2 =>
            ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
        UniqueFactorizationMonoid.moebius D) = (UniqueFactorizationMonoid.moebius F) ^ 2) ∧
    (∀ (m : ℕ) (F : Polynomial (ZMod 2)) (S : Finset (Polynomial (ZMod 2))), F ≠ 0 →
      F.natDegree ≤ 2 * m →
      |(∑ D ∈ (@Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin (m + 1) → ZMod 2 =>
            ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)))) \ S,
        UniqueFactorizationMonoid.moebius D)| ≤
        ((@Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin (m + 1) → ZMod 2 =>
            ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)))) \ S).card) := by
  have hind : ∀ (F : Polynomial (ZMod 2)), Squarefree F →
      (UniqueFactorizationMonoid.moebius F) ^ 2 = 1 := by
    intro F h
    rw [h.moebius_eq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hzero : ∀ (F : Polynomial (ZMod 2)), ¬ Squarefree F →
      (UniqueFactorizationMonoid.moebius F) ^ 2 = 0 := by
    intro F h
    rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h]
    norm_num
  have hsieve : ∀ (m : ℕ) (F : Polynomial (ZMod 2)), F ≠ 0 → F.natDegree ≤ 2 * m →
      (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
          (Finset.univ.image (degBox m)), UniqueFactorizationMonoid.moebius D) =
        (UniqueFactorizationMonoid.moebius F) ^ 2 := by
    intro m F hF hm
    set S := Finset.univ.image (degBox m)
    have hS : ∀ D, D ^ 2 ∣ F → D ∈ S := by
      intro D hD
      refine mem_degBoxFinset m D ?_
      have hdeg : (D ^ 2).natDegree ≤ F.natDegree :=
        Polynomial.natDegree_le_of_dvd hD hF
      rw [Polynomial.natDegree_pow] at hdeg
      omega
    rcases Classical.em (Squarefree F) with hsq | hsq
    · rw [hind F hsq]
      have h1mem : (1 : Polynomial (ZMod 2)) ∈ @Finset.filter (Polynomial (ZMod 2))
          (fun D => D ^ 2 ∣ F) (Classical.decPred _) S := by
        simp only [Finset.mem_filter]
        exact ⟨hS 1 (by rw [one_pow]; exact one_dvd F), by rw [one_pow]; exact one_dvd F⟩
      rw [Finset.sum_eq_single 1]
      · simp
      · intro D hD hne
        simp only [Finset.mem_filter] at hD
        have hA : D ^ 2 ∣ F := hD.2
        have hu : IsUnit D := hsq D (by simpa [sq] using hA)
        exact absurd (isUnit_eq_one D hu) hne
      · intro h
        exact absurd h1mem h
    · obtain ⟨P, hP, hPF⟩ := exists_irreducible_sq_dvd F hF hsq
      rw [sum_moebius_sq_dvd F hF S hS P hP hPF, hzero F hsq]
  refine ⟨hind, hzero, ?_, ?_⟩
  · intro m F hF hm
    exact hsieve m F hF hm
  · intro m F S hF hm
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun D _ => abs_moebius_le_one D) ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The monic cylinder of degree `d`, indexed by the coefficient vector. -/
private noncomputable def monicBox (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- The degree box recovers a polynomial of degree at most `m` from its coefficients. -/
private lemma degBox_coeff (m : ℕ) (c : Polynomial (ZMod 2)) (hc : c.natDegree ≤ m) :
    degBox m (fun j => c.coeff (j : ℕ)) = c := by
  ext n
  simp only [degBox]
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < m + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : c.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

/-- The truncated coefficient expansion of a polynomial of degree below `d`. -/
private lemma sum_coeff_eq (d : ℕ) (c : Polynomial (ZMod 2)) (hc : c.natDegree < d) :
    (∑ j : Fin d, Polynomial.C (c.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ)) = c := by
  ext n
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < d
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : c.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : n ≠ (j : ℕ) := by omega
    simp [hne]

/-- The Moebius function takes only the values zero, one and minus one. -/
private lemma moebius_trichotomy (F : Polynomial (ZMod 2)) :
    UniqueFactorizationMonoid.moebius F = 0 ∨ UniqueFactorizationMonoid.moebius F = 1 ∨
      UniqueFactorizationMonoid.moebius F = -1 := by
  rcases Classical.em (Squarefree F) with h | h
  · right
    rcases Nat.even_or_odd (UniqueFactorizationMonoid.factors F).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      rw [h.moebius_eq, hk, ← two_mul, pow_mul]
      norm_num
    · right
      rw [h.moebius_eq, hk, pow_add, pow_mul]
      norm_num
  · left
    exact UniqueFactorizationMonoid.moebius_of_not_squarefree h

/-- The sign-reversing involution for the divisor sum. -/
private lemma sum_moebius_dvd (F : Polynomial (ZMod 2)) (hF0 : F ≠ 0) (hF1 : F ≠ 1)
    (S : Finset (Polynomial (ZMod 2))) (hS : ∀ D, D ∣ F → D ∈ S) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F) (Classical.decPred _) S,
      UniqueFactorizationMonoid.moebius D) = 0 := by
  have hnu : ¬ IsUnit F := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have hF' : F * (↑u⁻¹ : Polynomial (ZMod 2)) = 1 := by
      rw [← hu', Units.mul_inv]
    have hdeg : F.natDegree + (↑u⁻¹ : Polynomial (ZMod 2)).natDegree = 0 := by
      have h := Polynomial.natDegree_mul hF0 (by
        intro h
        have h' : (↑u⁻¹ : Polynomial (ZMod 2)) = 0 := h
        rw [h', mul_zero] at hF'
        exact zero_ne_one hF')
      rw [hF', Polynomial.natDegree_one] at h
      exact h.symm
    have hd0 : F.natDegree = 0 := by omega
    have hC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc : F.coeff 0 * (↑u⁻¹ : Polynomial (ZMod 2)).coeff 0 = 1 := by
      have h := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff 0) hF'
      simp only [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        Polynomial.coeff_one] at h
      exact h
    have hc1 : F.coeff 0 = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (F.coeff 0) with h | h
      · rw [h, zero_mul] at hc
        exact absurd hc zero_ne_one
      · exact h
    rw [hC, hc1, map_one] at hF1
    exact hF1 rfl
  obtain ⟨P, hP, hPF⟩ := WfDvdMonoid.exists_irreducible_factor hnu hF0
  set A := @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F ∧ Squarefree D)
    (Classical.decPred _) S
  have hA : ∀ D, D ∈ A ↔ D ∈ S ∧ D ∣ F ∧ Squarefree D := by
    intro D
    simp [A, Finset.mem_filter]
  set A₁ := @Finset.filter (Polynomial (ZMod 2)) (fun D => ¬ P ∣ D) (Classical.decPred _) A
  set A₂ := @Finset.filter (Polynomial (ZMod 2)) (fun D => P ∣ D) (Classical.decPred _) A
  have hA₁ : ∀ D, D ∈ A₁ ↔ D ∈ A ∧ ¬ P ∣ D := by
    intro D
    simp [A₁, Finset.mem_filter]
  have hA₂ : ∀ D, D ∈ A₂ ↔ D ∈ A ∧ P ∣ D := by
    intro D
    simp [A₂, Finset.mem_filter]
  have hsum : (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) S, UniqueFactorizationMonoid.moebius D) = ∑ D ∈ A,
      UniqueFactorizationMonoid.moebius D := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D _ => ?_
    rcases Classical.em (Squarefree D) with hsq | hsq
    · rcases Classical.em (D ∣ F) with hdvd | hdvd
      · simp [hdvd, hsq]
      · simp [hdvd]
    · rcases Classical.em (D ∣ F) with hdvd | hdvd
      · simp [hdvd, hsq]
      · simp [hdvd]
  have hsplit : (∑ D ∈ A, UniqueFactorizationMonoid.moebius D) =
      (∑ D ∈ A₁, UniqueFactorizationMonoid.moebius D) +
        (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) := by
    have hA_union : A = A₁ ∪ A₂ := by
      ext D
      simp only [Finset.mem_union, hA₁, hA₂]
      rcases Classical.em (P ∣ D) with h | h
      · simp [h]
      · simp [h]
    have hA_disj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro D h1 h2
      exact ((hA₁ D).mp h1).2 ((hA₂ D).mp h2).2
    rw [hA_union, Finset.sum_union hA_disj]
  have hbij : (∑ D ∈ A₂, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) := by
    symm
    refine Finset.sum_bij (fun D _ => D * P) ?_ ?_ ?_ ?_
    · intro D hD
      have hD' := (hA₁ D).mp hD
      have hDA := (hA D).mp hD'.1
      have hnp : ¬ P ∣ D := hD'.2
      have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hnp).symm
      have hsq : Squarefree D := hDA.2.2
      have hdvd : D * P ∣ F := hrel.mul_dvd hDA.2.1 hPF
      refine (hA₂ (D * P)).mpr ⟨(hA (D * P)).mpr ⟨hS _ hdvd, hdvd, ?_⟩, ?_⟩
      · rw [squarefree_mul_iff]
        exact ⟨hrel, hsq, hP.squarefree⟩
      · exact ⟨D, by ring⟩
    · intro D₁ _ D₂ _ h
      exact mul_right_cancel₀ hP.ne_zero h
    · intro E hE
      have hE' := (hA₂ E).mp hE
      have hEA := (hA E).mp hE'.1
      obtain ⟨D, hD⟩ := hE'.2
      have hsqE : Squarefree E := hEA.2.2
      have hdvdE : E ∣ F := hEA.2.1
      have hD_sq : Squarefree D :=
        hsqE.squarefree_of_dvd (by rw [hD]; exact dvd_mul_left D P)
      have hD_dvd : D ∣ F := by
        rw [hD] at hdvdE
        exact dvd_trans (dvd_mul_left D P) hdvdE
      have hnp : ¬ P ∣ D := by
        intro hp
        have hP2 : P * P ∣ E := by
          obtain ⟨c, hc⟩ := hp
          refine ⟨c, ?_⟩
          rw [hD, hc]
          ring
        exact hP.not_isUnit (hsqE P hP2)
      refine ⟨D, (hA₁ D).mpr ⟨(hA D).mpr ⟨hS _ hD_dvd, hD_dvd, hD_sq⟩, hnp⟩, ?_⟩
      rw [hD, mul_comm]
    · intro D _
      rfl
  rw [hsum, hsplit, hbij]
  have hneg : ∀ D ∈ A₁, UniqueFactorizationMonoid.moebius (D * P) =
      - UniqueFactorizationMonoid.moebius D := by
    intro D hD
    have hD' := (hA₁ D).mp hD
    have hrel : IsRelPrime D P := ((hP.isRelPrime_iff_not_dvd).mpr hD'.2).symm
    rw [hrel.moebius_mul, hP.moebius_eq, mul_neg_one]
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib, add_neg_cancel]

theorem F2tMoebiusShiftParity :
    (∀ (F : Polynomial (ZMod 2)),
      UniqueFactorizationMonoid.moebius F = 0 ∨ UniqueFactorizationMonoid.moebius F = 1 ∨
        UniqueFactorizationMonoid.moebius F = -1) ∧
    (∀ (d : ℕ),
      (∀ (r : ℕ) (h : Fin r → Polynomial (ZMod 2)), (∀ i, (h i).natDegree < d) →
        ((∀ (c : Polynomial (ZMod 2)), c.natDegree < d →
            (∑ e : Fin d → ZMod 2, ∏ i : Fin r,
              UniqueFactorizationMonoid.moebius
                (Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) +
                  h i)) =
              (∑ e : Fin d → ZMod 2, ∏ i : Fin r,
                UniqueFactorizationMonoid.moebius
                  (Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) +
                    h i + c))) ∧
         ((∑ e : Fin d → ZMod 2, ∏ i : Fin r,
            UniqueFactorizationMonoid.moebius
              (Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) +
                h i)) ≡
            (∑ e : Fin d → ZMod 2, ∏ i : Fin r,
              if UniqueFactorizationMonoid.moebius
                (Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) +
                  h i) = 0 then 0 else 1) [ZMOD 2]) ∧
         |(∑ e : Fin d → ZMod 2, ∏ i : Fin r,
            UniqueFactorizationMonoid.moebius
              (Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)) +
                h i))| ≤ 2 ^ d)) ∧
      (1 ≤ d → (∑ e : Fin d → ZMod 2,
        ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣
          Polynomial.X ^ d + (∑ j : Fin d, Polynomial.C (e j) * Polynomial.X ^ (j : ℕ)))
          (Classical.decPred _) (Finset.univ.image (fun c : Fin (d + 1) → ZMod 2 =>
            ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
        UniqueFactorizationMonoid.moebius D) = 0)) := by
  refine ⟨moebius_trichotomy, ?_⟩
  intro d
  refine ⟨?_, ?_⟩
  · intro r h hh
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      set δ : Fin d → ZMod 2 := fun j => c.coeff (j : ℕ)
      have hbij : (∑ e : Fin d → ZMod 2, ∏ i : Fin r,
          UniqueFactorizationMonoid.moebius (monicBox d e + h i)) =
          ∑ e : Fin d → ZMod 2, ∏ i : Fin r,
            UniqueFactorizationMonoid.moebius (monicBox d e + h i + c) := by
        refine Finset.sum_bij (fun e _ => e + δ) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_univ _
        · intro e₁ _ e₂ _ h; exact add_right_cancel h
        · intro e _; refine ⟨e - δ, Finset.mem_univ _, by ring⟩
        · intro e _
          have hbox : monicBox d (e + δ) = monicBox d e + c := by
            simp only [monicBox, Pi.add_apply, Polynomial.C_add, add_mul, Finset.sum_add_distrib]
            have h1 : (∑ j : Fin d, Polynomial.C (δ j) * Polynomial.X ^ (j : ℕ)) = c :=
              sum_coeff_eq d c hc
            rw [h1]
            ring
          have hcc : ∀ i : Fin r, monicBox d e + c + h i + c = monicBox d e + h i := by
            intro i
            calc monicBox d e + c + h i + c = monicBox d e + h i + (c + c) := by ring
              _ = monicBox d e + h i + 0 := by rw [CharTwo.add_self_eq_zero]
              _ = monicBox d e + h i := add_zero _
          simp_rw [hbox, hcc]
      exact hbij
    · refine Int.ModEq.sum fun e _ => Int.ModEq.prod fun i _ => ?_
      change UniqueFactorizationMonoid.moebius (monicBox d e + h i) ≡
        (if UniqueFactorizationMonoid.moebius (monicBox d e + h i) = 0 then 0 else 1) [ZMOD 2]
      rcases moebius_trichotomy (monicBox d e + h i) with h0 | h1 | h2
      · rw [h0]; simp
      · rw [h1]; simp
      · rw [h2]; decide
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h1 : (∑ e : Fin d → ZMod 2,
          |∏ i : Fin r, UniqueFactorizationMonoid.moebius (monicBox d e + h i)|) ≤
          ∑ _e : Fin d → ZMod 2, (1 : ℤ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.abs_prod]
        have hprod : ∀ (S : Finset (Fin r)),
            (∏ i ∈ S, |UniqueFactorizationMonoid.moebius (monicBox d e + h i)|) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have h1 := abs_moebius_le_one (monicBox d e + h a)
            have h2 : 0 ≤ ∏ i ∈ s, |UniqueFactorizationMonoid.moebius (monicBox d e + h i)| := by
              clear ih ha
              induction s using Finset.induction_on with
              | empty => simp
              | insert b t hb iht =>
                rw [Finset.prod_insert hb]
                exact mul_nonneg (abs_nonneg _) iht
            nlinarith
        exact hprod Finset.univ
      refine le_trans h1 ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      simp
  · intro hd
    refine Finset.sum_eq_zero fun e _ => ?_
    have hF0 : monicBox d e ≠ 0 := by
      intro h0
      have hcoeff := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff d) h0
      simp only [monicBox, Polynomial.coeff_add, coeff_finset_sum, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hcoeff
      have hsum0 : (∑ x : Fin d, e x * (if d = (x : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : d ≠ (x : ℕ) := by omega
        simp [hne]
      rw [hsum0] at hcoeff
      simp at hcoeff
    have hF1 : monicBox d e ≠ 1 := by
      intro h1
      have hcoeff := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff d) h1
      simp only [monicBox, Polynomial.coeff_add, coeff_finset_sum, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_one] at hcoeff
      have hsum0 : (∑ x : Fin d, e x * (if d = (x : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : d ≠ (x : ℕ) := by omega
        simp [hne]
      rw [hsum0] at hcoeff
      simp only [↓reduceIte, add_zero] at hcoeff
      have hd0 : d = 0 := by
        by_contra hne
        simp [hne] at hcoeff
      omega
    exact sum_moebius_dvd (monicBox d e) hF0 hF1 _ (fun D hD => by
      refine Finset.mem_image.mpr ⟨fun j => D.coeff (j : ℕ), Finset.mem_univ _, ?_⟩
      have hdeg : D.natDegree ≤ d := by
        have hle := Polynomial.natDegree_le_of_dvd hD hF0
        have hdegF : (monicBox d e).natDegree = d := by
          have h1 : (monicBox d e).natDegree ≤ d := by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            rw [Polynomial.natDegree_X_pow]
            refine max_le (le_refl d) ?_
            refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le d, fun j _ => ?_⟩
            refine le_trans (Polynomial.natDegree_mul_le) ?_
            rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
            exact le_of_lt j.isLt
          have h2 : d ≤ (monicBox d e).natDegree := by
            have hcoeff : (monicBox d e).coeff d ≠ 0 := by
              simp only [monicBox, Polynomial.coeff_add, coeff_finset_sum, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_pow]
              have hsum0 : (∑ x : Fin d, e x * (if d = (x : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                have hne : d ≠ (x : ℕ) := by omega
                simp [hne]
              rw [hsum0]
              simp
            exact Polynomial.le_natDegree_of_ne_zero hcoeff
          omega
        omega
      exact degBox_coeff d D hdeg)

/-- The absolute trace sign character on the field with `2 ^ d` elements. -/
private noncomputable def tsign (d : ℕ) [DecidableEq (GaloisField 2 d)] (y : GaloisField 2 d) : ℤ :=
  if (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 0 then 1 else -1

/-- The Frobenius power `2 ^ d` is the identity on the field with `2 ^ d` elements. -/
private lemma gf_pow_card (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    (y : GaloisField 2 d) : y ^ (2 ^ d) = y := by
  have hcard : Fintype.card (GaloisField 2 d) = 2 ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 d hd]
  rw [← hcard]
  exact FiniteField.pow_card y

/-- The absolute trace is additive. -/
private lemma tr_add (d : ℕ) (u v : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, (u + v) ^ (2 ^ j)) =
      (∑ j ∈ Finset.range d, u ^ (2 ^ j)) + (∑ j ∈ Finset.range d, v ^ (2 ^ j)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact add_pow_char_pow u v 2 j

/-- In characteristic two the square of a finite sum is the sum of the squares. -/
private lemma sum_sq_char2 {ι : Type*} [DecidableEq ι] (d : ℕ) (S : Finset ι)
    (f : ι → GaloisField 2 d) : (∑ i ∈ S, f i) ^ 2 = ∑ i ∈ S, (f i) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h : (f a + ∑ x ∈ s, f x) ^ 2 = (f a) ^ 2 + (∑ x ∈ s, f x) ^ 2 :=
      (add_pow_char_pow (f a) (∑ x ∈ s, f x) 2 1)
    rw [h, ih]

/-- The absolute trace of a field element is fixed by Frobenius. -/
private lemma tr_sq (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)] (y : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, y ^ (2 ^ j)) ^ 2 = ∑ j ∈ Finset.range d, y ^ (2 ^ j) := by
  rw [sum_sq_char2 d]
  have h1 : (∑ j ∈ Finset.range d, (y ^ (2 ^ j)) ^ 2) =
      ∑ j ∈ Finset.range d, y ^ (2 ^ (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, ← pow_succ]
  rw [h1]
  have h3 := Finset.sum_range_succ' (fun j => y ^ (2 ^ j)) d
  have h4 := Finset.sum_range_succ (fun j => y ^ (2 ^ j)) d
  simp only [pow_zero, pow_one] at h3
  rw [gf_pow_card d hd y] at h4
  exact add_right_cancel (h3.symm.trans h4)

/-- The absolute trace takes only the values zero and one. -/
private lemma tr_zero_or_one (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    (y : GaloisField 2 d) :
    (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 0 ∨ (∑ j ∈ Finset.range d, y ^ (2 ^ j)) = 1 := by
  set t : GaloisField 2 d := ∑ j ∈ Finset.range d, y ^ (2 ^ j)
  have hsq : t ^ 2 = t := tr_sq d hd y
  have hmul : t * (t + 1) = 0 := by
    calc t * (t + 1) = t ^ 2 + t := by ring
      _ = t + t := by rw [hsq]
      _ = 0 := CharTwo.add_self_eq_zero t
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · right
    calc t = t + 0 := (add_zero t).symm
      _ = t + (t + 1) := by rw [h1]
      _ = (t + t) + 1 := by ring
      _ = 0 + 1 := by rw [CharTwo.add_self_eq_zero t]
      _ = 1 := zero_add 1

/-- The trace character is multiplicative with respect to addition. -/
private lemma sign_mul (d : ℕ) (hd : d ≠ 0) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] (u v : GaloisField 2 d) :
    tsign d (u + v) = tsign d u * tsign d v := by
  unfold tsign
  rw [tr_add]
  rcases tr_zero_or_one d hd u with hu | hu <;> rcases tr_zero_or_one d hd v with hv | hv
  · simp [hu, hv]
  · have h10 : (0 : GaloisField 2 d) + 1 = 1 := zero_add 1
    simp [hu, hv, h10]
  · have h01 : (1 : GaloisField 2 d) + 0 = 1 := add_zero 1
    simp [hu, hv, h01]
  · have h11 : (1 : GaloisField 2 d) + 1 = 0 := CharTwo.add_self_eq_zero 1
    simp [hu, hv, h11]

/-- The trace of the unit is one when the degree is odd. -/
private lemma tr_one_odd (d : ℕ) (hodd : Odd d) :
    (∑ j ∈ Finset.range d, (1 : GaloisField 2 d) ^ (2 ^ j)) = 1 := by
  have h1 : (∑ j ∈ Finset.range d, (1 : GaloisField 2 d) ^ (2 ^ j)) =
      (d : GaloisField 2 d) := by
    simp [Finset.sum_const]
  rw [h1]
  obtain ⟨k, hk⟩ := hodd
  calc (d : GaloisField 2 d) = ((2 * k + 1 : ℕ) : GaloisField 2 d) :=
        congr_arg (fun n : ℕ => (n : GaloisField 2 d)) hk
    _ = 2 * (k : GaloisField 2 d) + 1 := by push_cast; ring
    _ = 1 := by
        calc 2 * (k : GaloisField 2 d) + 1 = (k : GaloisField 2 d) + (k : GaloisField 2 d) + 1 := by ring
          _ = 0 + 1 := by rw [CharTwo.add_self_eq_zero (k : GaloisField 2 d)]
          _ = 1 := zero_add 1

/-- The sum of the trace character over the whole field vanishes. -/
private lemma sign_sum_zero (d : ℕ) (hd : d ≠ 0) (hodd : Odd d) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] : (∑ x : GaloisField 2 d, tsign d x) = 0 := by
  set S : ℤ := ∑ x : GaloisField 2 d, tsign d x
  have hshift : S = ∑ x : GaloisField 2 d, tsign d (x + 1) := by
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact add_right_cancel h
    · intro y _; refine ⟨y - 1, Finset.mem_univ _, by ring⟩
    · intro x _
      have hx : x = x + 1 + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact congr_arg (tsign d) hx
  have hone : tsign d 1 = -1 := by
    unfold tsign
    rw [tr_one_odd d hodd]
    simp
  have hS : S = -S := by
    calc S = ∑ x : GaloisField 2 d, tsign d (x + 1) := hshift
      _ = ∑ x : GaloisField 2 d, tsign d x * tsign d 1 :=
          Finset.sum_congr rfl fun x _ => sign_mul d hd x 1
      _ = ∑ x : GaloisField 2 d, tsign d x * (-1) := by rw [hone]
      _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
  have h2 : (2 : ℤ) * S = 0 := by
    have : S + S = 0 := by linear_combination hS
    linarith
  have hne : (2 : ℤ) ≠ 0 := by decide
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hne
  · exact h

/-- Orthogonality of the trace character. -/
private lemma sign_orth (d : ℕ) (hd : d ≠ 0) (hodd : Odd d) [Fintype (GaloisField 2 d)]
    [DecidableEq (GaloisField 2 d)] (c : GaloisField 2 d) :
    (∑ x : GaloisField 2 d, tsign d (x * c)) =
    if c = 0 then (Fintype.card (GaloisField 2 d) : ℤ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp only [mul_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h0 : tsign d 0 = 1 := by
      unfold tsign
      simp
    rw [h0, mul_one]
  · simp only [hc, ↓reduceIte]
    have hbij : (∑ x : GaloisField 2 d, tsign d (x * c)) = ∑ y : GaloisField 2 d, tsign d y := by
      refine Finset.sum_bij (fun x _ => x * c) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x₁ _ x₂ _ h
        calc x₁ = x₁ * c * c⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
          _ = x₂ * c * c⁻¹ := by rw [h]
          _ = x₂ := by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
      · intro y _; refine ⟨y * c⁻¹, Finset.mem_univ _, by rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
      · intro x _; rfl
    rw [hbij]
    exact sign_sum_zero d hd hodd

/-- In characteristic two the sum of two elements vanishes exactly when they are equal. -/
private lemma gf_add_eq_zero_iff (d : ℕ) (a b : GaloisField 2 d) :
    a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (a + b) := by rw [h]
      _ = (a + a) + b := by ring
      _ = 0 + b := by rw [CharTwo.add_self_eq_zero a]
      _ = b := zero_add b
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

/-- The composite CRT Parseval identity for an abstract family of characters. -/
private lemma crt_plancherel {r : ℕ} (A : Fin r → Type) [∀ i, CommRing (A i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ψ : ∀ i, A i → A i → ℤ)
    (hmul : ∀ i (a x y : A i), ψ i a (x + y) = ψ i a x * ψ i a y)
    (horth : ∀ i (a b : A i), ∑ x : A i, ψ i x (a + b) =
      if a = b then (Fintype.card (A i) : ℤ) else 0)
    (f : (∀ i, A i) → ℤ) :
    ∑ a : ∀ i, A i, (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
      (∏ i, (Fintype.card (A i) : ℤ)) * ∑ x : ∀ i, A i, f x ^ 2 := by
  have horth' : ∀ (a b : ∀ i, A i),
      ∑ x : ∀ i, A i, ∏ i, ψ i (x i) (a i + b i) =
        ∏ i, (if a i = b i then (Fintype.card (A i) : ℤ) else 0) := by
    intro a b
    rw [← Fintype.prod_sum (fun i (x : A i) => ψ i x (a i + b i))]
    refine Finset.prod_congr rfl fun i _ => horth i (a i) (b i)
  have hsq : ∀ a : ∀ i, A i,
      (∑ x : ∀ i, A i, f x * ∏ i, ψ i (a i) (x i)) ^ 2 =
        ∑ x : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i) := by
    intro a
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hpp : (∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i)) =
        ∏ i, ψ i (a i) (x i + y i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => (hmul i (a i) (x i) (y i)).symm
    calc f x * (∏ i, ψ i (a i) (x i)) * (f y * ∏ i, ψ i (a i) (y i))
        = f x * f y * ((∏ i, ψ i (a i) (x i)) * (∏ i, ψ i (a i) (y i))) := by ring
      _ = f x * f y * ∏ i, ψ i (a i) (x i + y i) := by rw [hpp]
  have hinner : ∀ x : ∀ i, A i,
      (∑ a : ∀ i, A i, ∑ y : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
        f x * f x * ∏ i, (Fintype.card (A i) : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hstep : ∀ y : ∀ i, A i,
        (∑ a : ∀ i, A i, f x * f y * ∏ i, ψ i (a i) (x i + y i)) =
          f x * f y * ∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0) := by
      intro y
      rw [← Finset.mul_sum, horth' x y]
    simp_rw [hstep]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hall
        exact hyx (funext fun i => (not_not.mp (not_exists.mp hall i)).symm)
      have hz : (∏ i, (if x i = y i then (Fintype.card (A i) : ℤ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hz, mul_zero]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

theorem F2tCrtTraceParseval :
    ∀ (r : ℕ) (d : Fin r → ℕ) (_hd : ∀ i, d i ≠ 0) (_hodd : ∀ i, Odd (d i)),
      let _ : ∀ i, Fintype (GaloisField 2 (d i)) := fun _i => Fintype.ofFinite _
      let _ : ∀ i, DecidableEq (GaloisField 2 (d i)) := fun _i => Classical.decEq _
      (∀ (i : Fin r) (a x y : GaloisField 2 (d i)),
        (if (∑ j ∈ Finset.range (d i), (a * (x + y)) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) =
        (if (∑ j ∈ Finset.range (d i), (a * x) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) *
        (if (∑ j ∈ Finset.range (d i), (a * y) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1)) ∧
      (∀ (i : Fin r) (a b : GaloisField 2 (d i)), a ≠ b →
        ∑ x : GaloisField 2 (d i),
          (if (∑ j ∈ Finset.range (d i), (x * (a + b)) ^ (2 ^ j)) = 0 then (1 : ℤ) else -1) = 0) ∧
      (∀ (f : (∀ i, GaloisField 2 (d i)) → ℤ),
        ∑ a : ∀ i, GaloisField 2 (d i),
          (∑ x : ∀ i, GaloisField 2 (d i), f x *
            ∏ i, (if (∑ j ∈ Finset.range (d i), (a i * x i) ^ (2 ^ j)) = 0 then (1 : ℤ)
              else -1)) ^ 2 =
        (∏ i, (Fintype.card (GaloisField 2 (d i)) : ℤ)) * ∑ x : ∀ i, GaloisField 2 (d i), f x ^ 2) := by
  intro r d hd hodd _ _
  refine ⟨?_, ?_, ?_⟩
  · intro i a x y
    change tsign (d i) (a * (x + y)) = tsign (d i) (a * x) * tsign (d i) (a * y)
    rw [mul_add, sign_mul (d i) (hd i)]
  · intro i a b hab
    change (∑ x : GaloisField 2 (d i), tsign (d i) (x * (a + b))) = 0
    rw [sign_orth (d i) (hd i) (hodd i)]
    have hne : a + b ≠ 0 := by
      intro h
      exact hab ((gf_add_eq_zero_iff (d i) a b).mp h)
    simp [hne]
  · intro f
    exact crt_plancherel (fun i => GaloisField 2 (d i)) (fun i a x => tsign (d i) (a * x))
      (fun i a x y => by rw [mul_add, sign_mul (d i) (hd i)])
      (fun i a b => by rw [sign_orth (d i) (hd i) (hodd i)]; simp only [gf_add_eq_zero_iff])
      f

/-- Two is zero in the polynomial ring over the field with two elements. -/
private lemma poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero

/-- The even-order Hasse derivative of a square is the square of the half-order one. -/
private lemma hasse_even_sq (j : ℕ) (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv (2 * j) (p ^ 2) = (Polynomial.hasseDeriv j p) ^ 2 := by
  set f : ℕ → Polynomial (ZMod 2) := fun k =>
    Polynomial.hasseDeriv k p * Polynomial.hasseDeriv (2 * j - k) p
  have hsymm : ∀ k, k ≤ 2 * j → f (2 * j - k) = f k := by
    intro k hk
    dsimp only [f]
    have hsub : 2 * j - (2 * j - k) = k := by omega
    rw [hsub, mul_comm]
  have hsum : Polynomial.hasseDeriv (2 * j) (p ^ 2) = ∑ k ∈ Finset.range (2 * j + 1), f k := by
    rw [sq, Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : (∑ k ∈ Finset.range (2 * j + 1), f k) =
      (∑ k ∈ Finset.range (j + 1), f k) + ∑ k ∈ Finset.range j, f (j + 1 + k) := by
    have h := Finset.sum_range_add f (j + 1) j
    have heq : j + 1 + j = 2 * j + 1 := by omega
    rw [heq] at h
    exact h
  have hrefl : (∑ k ∈ Finset.range j, f (j + 1 + k)) = ∑ k ∈ Finset.range j, f k := by
    calc (∑ k ∈ Finset.range j, f (j + 1 + k))
        = ∑ k ∈ Finset.range j, f (2 * j - (j + 1 + k)) := by
          refine Finset.sum_congr rfl fun k hk => (hsymm (j + 1 + k) (by have := Finset.mem_range.mp hk; omega)).symm
      _ = ∑ k ∈ Finset.range j, f (j - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < j := Finset.mem_range.mp hk
          congr 1
          omega
      _ = ∑ k ∈ Finset.range j, f k := Finset.sum_range_reflect f j
  have hlast : (∑ k ∈ Finset.range (j + 1), f k) = (∑ k ∈ Finset.range j, f k) + f j :=
    Finset.sum_range_succ f j
  have hfj : f j = (Polynomial.hasseDeriv j p) ^ 2 := by
    dsimp only [f]
    have hsub : 2 * j - j = j := by omega
    rw [hsub, sq]
  rw [hsum, hsplit, hrefl, hlast]
  have h2 : (∑ k ∈ Finset.range j, f k) + f j + (∑ k ∈ Finset.range j, f k) =
      2 * (∑ k ∈ Finset.range j, f k) + f j := by ring
  rw [h2, poly_two_eq_zero, zero_mul, zero_add, hfj]

/-- The odd-order Hasse derivative of a square vanishes in characteristic two. -/
private lemma hasse_odd_sq (j : ℕ) (p : Polynomial (ZMod 2)) :
    Polynomial.hasseDeriv (2 * j + 1) (p ^ 2) = 0 := by
  set f : ℕ → Polynomial (ZMod 2) := fun k =>
    Polynomial.hasseDeriv k p * Polynomial.hasseDeriv (2 * j + 1 - k) p
  have hsymm : ∀ k, k ≤ 2 * j + 1 → f (2 * j + 1 - k) = f k := by
    intro k hk
    dsimp only [f]
    have hsub : 2 * j + 1 - (2 * j + 1 - k) = k := by omega
    rw [hsub, mul_comm]
  have hsum : Polynomial.hasseDeriv (2 * j + 1) (p ^ 2) =
      ∑ k ∈ Finset.range (2 * j + 2), f k := by
    rw [sq, Polynomial.hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsplit : (∑ k ∈ Finset.range (2 * j + 2), f k) =
      (∑ k ∈ Finset.range (j + 1), f k) + ∑ k ∈ Finset.range (j + 1), f (j + 1 + k) := by
    have h := Finset.sum_range_add f (j + 1) (j + 1)
    have heq : j + 1 + (j + 1) = 2 * j + 2 := by omega
    rw [heq] at h
    exact h
  have hrefl : (∑ k ∈ Finset.range (j + 1), f (j + 1 + k)) = ∑ k ∈ Finset.range (j + 1), f k := by
    calc (∑ k ∈ Finset.range (j + 1), f (j + 1 + k))
        = ∑ k ∈ Finset.range (j + 1), f (2 * j + 1 - (j + 1 + k)) := by
          refine Finset.sum_congr rfl fun k hk => (hsymm (j + 1 + k) (by have := Finset.mem_range.mp hk; omega)).symm
      _ = ∑ k ∈ Finset.range (j + 1), f (j + 1 - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < j + 1 := Finset.mem_range.mp hk
          congr 1
          omega
      _ = ∑ k ∈ Finset.range (j + 1), f k := Finset.sum_range_reflect f (j + 1)
  rw [hsum, hsplit, hrefl]
  have h2 : (∑ k ∈ Finset.range (j + 1), f k) + (∑ k ∈ Finset.range (j + 1), f k) =
      2 * (∑ k ∈ Finset.range (j + 1), f k) := by ring
  rw [h2, poly_two_eq_zero, zero_mul]

theorem F2tIteratedHassePowVanish :
    (∀ (j : ℕ) (p : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv (2 * j) (p ^ 2) = (Polynomial.hasseDeriv j p) ^ 2) ∧
    (∀ (j : ℕ) (p : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv (2 * j + 1) (p ^ 2) = 0) ∧
    (∀ (m j : ℕ) (p : Polynomial (ZMod 2)), 0 < j → j < 2 ^ m →
      Polynomial.hasseDeriv j (p ^ (2 ^ m)) = 0) ∧
    (∀ (m : ℕ) (p : Polynomial (ZMod 2)),
      Polynomial.hasseDeriv (2 ^ m) (p ^ (2 ^ m)) = (Polynomial.derivative p) ^ (2 ^ m)) := by
  refine ⟨hasse_even_sq, hasse_odd_sq, ?_, ?_⟩
  · intro m
    induction m with
    | zero =>
      intro j p hj hlt
      omega
    | succ m ih =>
      intro j p hj hlt
      have hpow : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      rw [hpow]
      rcases Nat.even_or_odd j with ⟨j', rfl⟩ | ⟨j', rfl⟩
      · have hev : j' + j' = 2 * j' := by ring
        rw [hev, hasse_even_sq, ih j' p (by omega) (by omega), zero_pow (by omega)]
      · rw [hasse_odd_sq]
  · intro m
    induction m with
    | zero =>
      intro p
      simp
    | succ m ih =>
      intro p
      have hpow : p ^ (2 ^ (m + 1)) = (p ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, ← pow_mul]
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hpow, h2, hasse_even_sq, ih p, ← pow_mul, mul_comm]

end Conjectures.Goldbach
