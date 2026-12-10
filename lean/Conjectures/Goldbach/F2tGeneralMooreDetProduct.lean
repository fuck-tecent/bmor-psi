import Mathlib

namespace Conjectures.Goldbach

private lemma shiftP (G : Polynomial (ZMod 2)) :
    G ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1) =
      (G + Polynomial.X + 1) ^ 2 + Polynomial.X := by
  have h : (G + Polynomial.X + 1) ^ 2 = G ^ 2 + Polynomial.X ^ 2 + 1 := by
    rw [CharTwo.add_sq, CharTwo.add_sq]; ring
  rw [h]
  calc G ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)
      = G ^ 2 + Polynomial.X ^ 2 + Polynomial.X + 1 := by ring
    _ = G ^ 2 + Polynomial.X ^ 2 + Polynomial.X + 1 + (Polynomial.X ^ 2 + Polynomial.X ^ 2)
          + (1 + 1) := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring
    _ = G ^ 2 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring
    _ = G ^ 2 + Polynomial.X ^ 2 + 1 + Polynomial.X := by ring

private lemma shiftX (G : Polynomial (ZMod 2)) :
    G ^ 2 + Polynomial.X = (G + Polynomial.X + 1) ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1) := by
  have h : (G + Polynomial.X + 1) ^ 2 = G ^ 2 + Polynomial.X ^ 2 + 1 := by
    rw [CharTwo.add_sq, CharTwo.add_sq]; ring
  rw [h]
  calc G ^ 2 + Polynomial.X
      = G ^ 2 + Polynomial.X + (Polynomial.X ^ 2 + Polynomial.X ^ 2) + (1 + 1) := by
        rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]; ring
    _ = G ^ 2 + Polynomial.X ^ 2 + 1 + (Polynomial.X ^ 2 + Polynomial.X + 1) := by ring

private lemma shift1 (G : Polynomial (ZMod 2)) :
    G ^ 2 + Polynomial.X = (G + 1) ^ 2 + (Polynomial.X + 1) := by
  have h : (G + 1) ^ 2 = G ^ 2 + 1 := by rw [CharTwo.add_sq]; ring
  rw [h]
  calc G ^ 2 + Polynomial.X = G ^ 2 + Polynomial.X + (1 + 1) := by
        rw [CharTwo.add_self_eq_zero]; ring
    _ = G ^ 2 + 1 + (Polynomial.X + 1) := by ring

private lemma sum_ite_monomial {n m : ℕ} (hm : m < n) :
    (∑ j : Fin n, (if (j : ℕ) = m then (1 : Polynomial (ZMod 2)) else 0) *
      Polynomial.X ^ (j : ℕ)) = Polynomial.X ^ m := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro j _ hj
    simp [show (j : ℕ) ≠ m from fun h => hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def mbox (n : ℕ) (c : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private noncomputable def del (n : ℕ) (j : Fin n) : ZMod 2 :=
  (if (j : ℕ) = 0 then 1 else 0) + (if (j : ℕ) = 1 then 1 else 0)

private lemma mbox_add_del {n : ℕ} (hn : 2 ≤ n) (c : Fin n → ZMod 2) :
    mbox n (fun j => c j + del n j) = mbox n c + Polynomial.X + 1 := by
  unfold mbox del
  simp only [map_add, add_mul, Finset.sum_add_distrib,
    apply_ite (Polynomial.C : ZMod 2 → Polynomial (ZMod 2)), map_one, map_zero]
  have h0 := sum_ite_monomial (m := 0) (n := n) (by omega)
  have h1 := sum_ite_monomial (m := 1) (n := n) (by omega)
  rw [h0, h1]
  ring

private lemma sum_mbox_shift {n : ℕ} (hn : 2 ≤ n)
    (g : Polynomial (ZMod 2) → ℤ) :
    (∑ c : Fin n → ZMod 2, g (mbox n c + Polynomial.X + 1)) =
      ∑ c : Fin n → ZMod 2, g (mbox n c) := by
  have h : ∀ c, g (mbox n c + Polynomial.X + 1) = g (mbox n (fun j => c j + del n j)) := by
    intro c; rw [← mbox_add_del hn c]
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.addRight (del n)) _ _ (fun _ => rfl)

theorem F2tFrobeniusShiftMod3Vanishing :
    (∀ (F : Polynomial (ZMod 2)),
      F ^ 2 + Polynomial.X =
        (F + Polynomial.X + 1) ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)) ∧
    (∀ (F : Polynomial (ZMod 2)),
      F ^ 2 + Polynomial.X = (F + 1) ^ 2 + (Polynomial.X + 1)) ∧
    (∀ (F : Polynomial (ZMod 2)),
      (F ^ 2 + Polynomial.X).comp (Polynomial.X ^ 2 + Polynomial.X + 1) =
        (F.comp (Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X + 1) ^ 2 + Polynomial.X) ∧
    (∀ (n : ℕ), 2 ≤ n →
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius
          ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ 2 +
            Polynomial.X)) =
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius
          ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) +
            Polynomial.X + 1) ^ 2 + Polynomial.X))) ∧
    (∀ (n : ℕ), 2 ≤ n →
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius
          ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ 2 +
            Polynomial.X)) =
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius
          ((Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)) ^ 2 +
            (Polynomial.X ^ 2 + Polynomial.X + 1)))) := by
  refine ⟨fun F => shiftX F, fun F => shift1 F, ?_, ?_, ?_⟩
  · intro F
    have h : (F ^ 2 + Polynomial.X).comp (Polynomial.X ^ 2 + Polynomial.X + 1) =
        (F.comp (Polynomial.X ^ 2 + Polynomial.X + 1)) ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1) := by
      simp [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [h]
    exact shiftP (F.comp (Polynomial.X ^ 2 + Polynomial.X + 1))
  · intro n hn
    change (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius (mbox n c ^ 2 + Polynomial.X)) =
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius ((mbox n c + Polynomial.X + 1) ^ 2 + Polynomial.X))
    exact (sum_mbox_shift hn
      (fun G => UniqueFactorizationMonoid.moebius (G ^ 2 + Polynomial.X))).symm
  · intro n hn
    change (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius (mbox n c ^ 2 + Polynomial.X)) =
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius
          (mbox n c ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)))
    calc (∑ c : Fin n → ZMod 2,
          UniqueFactorizationMonoid.moebius (mbox n c ^ 2 + Polynomial.X))
        = ∑ c : Fin n → ZMod 2, UniqueFactorizationMonoid.moebius
            ((mbox n c + Polynomial.X + 1) ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [shiftX]
      _ = ∑ c : Fin n → ZMod 2, UniqueFactorizationMonoid.moebius
            (mbox n c ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)) :=
          sum_mbox_shift hn (fun G => UniqueFactorizationMonoid.moebius
            (G ^ 2 + (Polynomial.X ^ 2 + Polynomial.X + 1)))

private lemma prod_ite_all {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] (K : Finset ι)
    (p : ι → Prop) [DecidablePred p] (v : ι → R) :
    (∏ j ∈ K, if p j then v j else 0) = if ∀ j ∈ K, p j then ∏ j ∈ K, v j else 0 := by
  induction K using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha]
    by_cases hp : p a
    · simp [hp]
    · simp [hp]

private lemma sum_bool_eps {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (S : Finset (Fin s)) :
    (∑ ε : Fin s → Bool, (if ∀ i ∈ S, ε i = true then (1 : R) else 0)) =
      ∏ i : Fin s, (if i ∈ S then (1 : R) else 0) := by
  have h1 : ∀ ε : Fin s → Bool, (if ∀ i ∈ S, ε i = true then (1 : R) else 0) =
      ∏ i : Fin s, (if i ∈ S then (if ε i = true then (1 : R) else 0) else 1) := by
    intro ε
    rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [prod_ite_all S (fun i => ε i = true) (fun _ => (1 : R))]
    simp
  simp_rw [h1]
  have h2 : (∑ ε : Fin s → Bool, ∏ i : Fin s,
      (if i ∈ S then (if ε i = true then (1 : R) else 0) else 1)) =
      ∏ i : Fin s, ∑ b : Bool, (if i ∈ S then (if b = true then (1 : R) else 0) else 1) :=
    (Fintype.prod_sum (f := fun (i : Fin s) (b : Bool) =>
      if i ∈ S then (if b = true then (1 : R) else 0) else 1)).symm
  rw [h2]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi, CharTwo.add_self_eq_zero]

private lemma prod_ite_mem_univ {R : Type*} [CommRing R] {s : ℕ} (S : Finset (Fin s)) :
    (∏ i : Fin s, (if i ∈ S then (1 : R) else 0)) = if S = Finset.univ then 1 else 0 := by
  by_cases h : S = Finset.univ
  · subst h; simp
  · simp only [ite_eq_right h]
    obtain ⟨i₀, hi₀⟩ : ∃ i, i ∉ S := by
      by_contra hall; exact h (Finset.eq_univ_of_forall (fun i => by_contra fun hi => hall ⟨i, hi⟩))
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma master {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (c : Fin s → Fin s → R) (K : Finset (Fin s)) :
    (∑ ε : Fin s → Bool, ∏ j ∈ K, (∑ i : Fin s, if ε i = true then c j i else 0)) =
      ∑ g : ↑K → Fin s,
        (if (Finset.univ : Finset ↑K).image g = Finset.univ then ∏ j : ↑K, c j (g j) else 0) := by
  have hA : ∀ ε : Fin s → Bool, (∏ j ∈ K, (∑ i : Fin s, if ε i = true then c j i else 0)) =
      ∑ g : ↑K → Fin s, ∏ j : ↑K, (if ε (g j) = true then c j (g j) else 0) := by
    intro ε
    rw [← Finset.prod_coe_sort K]
    exact Fintype.prod_sum (f := fun (j : ↑K) (i : Fin s) =>
      if ε i = true then c j i else 0)
  simp_rw [hA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  have hB : ∀ ε : Fin s → Bool, (∏ j : ↑K, (if ε (g j) = true then c j (g j) else 0)) =
      (∏ j : ↑K, c j (g j)) * (∏ j : ↑K, (if ε (g j) = true then (1 : R) else 0)) := by
    intro ε
    have : (∏ j : ↑K, (if ε (g j) = true then c j (g j) else 0)) =
        ∏ j : ↑K, (if ε (g j) = true then (1 : R) else 0) * c j (g j) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases h : ε (g j) = true <;> simp [h]
    rw [this, Finset.prod_mul_distrib]; ring
  simp_rw [hB]
  rw [← Finset.mul_sum]
  have hC : ∀ ε : Fin s → Bool, (∏ j : ↑K, (if ε (g j) = true then (1 : R) else 0)) =
      (if ∀ i ∈ (Finset.univ : Finset ↑K).image g, ε i = true then (1 : R) else 0) := by
    intro ε
    rw [prod_ite_all (Finset.univ : Finset ↑K) (fun j => ε (g j) = true) (fun _ => (1 : R))]
    simp only [Finset.prod_const_one]
    congr 1
    apply propext
    constructor
    · intro h i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact h j (Finset.mem_univ j)
    · intro h j _
      exact h (g j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hD : (∑ ε : Fin s → Bool, ∏ j : ↑K, (if ε (g j) = true then (1 : R) else 0)) =
      ∏ i : Fin s, (if i ∈ (Finset.univ : Finset ↑K).image g then (1 : R) else 0) := by
    simp_rw [hC]; exact sum_bool_eps _
  rw [hD, prod_ite_mem_univ]
  by_cases h : (Finset.univ : Finset ↑K).image g = Finset.univ
  · rw [ite_eq_left h, ite_eq_left h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private lemma sum_eps_prod_eq_zero {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (c : Fin s → Fin s → R) (K : Finset (Fin s)) (hK : K ≠ Finset.univ) :
    (∑ ε : Fin s → Bool, ∏ j ∈ K, (∑ i : Fin s, if ε i = true then c j i else 0)) = 0 := by
  rw [master c K]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  have hne : (Finset.univ : Finset ↑K).image g ≠ Finset.univ := by
    intro h
    have hcard : ((Finset.univ : Finset ↑K).image g).card ≤ K.card := by
      calc ((Finset.univ : Finset ↑K).image g).card
          ≤ (Finset.univ : Finset ↑K).card := Finset.card_image_le
        _ = K.card := by simp
    rw [h, Finset.card_fin] at hcard
    have hlt : K.card < s := by
      have hss : K ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ K, hK⟩
      have := Finset.card_lt_card hss
      simpa using this
    omega
  rw [ite_eq_right hne]

private lemma sum_eps_prod_perm {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (c : Fin s → Fin s → R) :
    (∑ ε : Fin s → Bool, ∏ j : Fin s, (∑ i : Fin s, if ε i = true then c j i else 0)) =
      ∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, c j (σ j) := by
  have hA : ∀ ε : Fin s → Bool,
      (∏ j : Fin s, (∑ i : Fin s, if ε i = true then c j i else 0)) =
      ∑ g : Fin s → Fin s, ∏ j : Fin s, (if ε (g j) = true then c j (g j) else 0) := by
    intro ε
    exact Fintype.prod_sum (f := fun (j : Fin s) (i : Fin s) => if ε i = true then c j i else 0)
  simp_rw [hA]
  rw [Finset.sum_comm]
  have hS : (∑ g : Fin s → Fin s, ∑ ε : Fin s → Bool,
      ∏ j : Fin s, (if ε (g j) = true then c j (g j) else 0)) =
      ∑ g : Fin s → Fin s, (if Function.Surjective g then ∏ j : Fin s, c j (g j) else 0) := by
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have hB : ∀ ε : Fin s → Bool, (∏ j : Fin s, (if ε (g j) = true then c j (g j) else 0)) =
        (∏ j : Fin s, c j (g j)) * (∏ j : Fin s, (if ε (g j) = true then (1 : R) else 0)) := by
      intro ε
      have : (∏ j : Fin s, (if ε (g j) = true then c j (g j) else 0)) =
          ∏ j : Fin s, (if ε (g j) = true then (1 : R) else 0) * c j (g j) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        by_cases h : ε (g j) = true <;> simp [h]
      rw [this, Finset.prod_mul_distrib]; ring
    simp_rw [hB]
    rw [← Finset.mul_sum]
    have hC : ∀ ε : Fin s → Bool, (∏ j : Fin s, (if ε (g j) = true then (1 : R) else 0)) =
        (if ∀ i ∈ (Finset.univ : Finset (Fin s)).image g, ε i = true then (1 : R) else 0) := by
      intro ε
      rw [prod_ite_all (Finset.univ : Finset (Fin s)) (fun j => ε (g j) = true) (fun _ => (1 : R))]
      simp only [Finset.prod_const_one]
      congr 1
      apply propext
      constructor
      · intro h i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact h j (Finset.mem_univ j)
      · intro h j _; exact h (g j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hD : (∑ ε : Fin s → Bool, ∏ j : Fin s, (if ε (g j) = true then (1 : R) else 0)) =
        ∏ i : Fin s, (if i ∈ (Finset.univ : Finset (Fin s)).image g then (1 : R) else 0) := by
      simp_rw [hC]; exact sum_bool_eps _
    rw [hD, prod_ite_mem_univ]
    have hsurj : (Finset.univ : Finset (Fin s)).image g = Finset.univ ↔ Function.Surjective g := by
      constructor
      · intro h i; have hi : i ∈ (Finset.univ : Finset (Fin s)).image g := by rw [h]; exact Finset.mem_univ i
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; exact ⟨j, hj⟩
      · intro h; exact Finset.image_univ_of_surjective h
    by_cases h : Function.Surjective g
    · simp [h, hsurj.mpr h]
    · simp [h, mt hsurj.mp h]
  rw [hS]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun (σ : Equiv.Perm (Fin s)) _ => (σ : Fin s → Fin s)) ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  · intro σ₁ _ σ₂ _ h; exact Equiv.ext (fun i => congr_fun h i)
  · intro g hg
    have hgs : Function.Surjective g := (Finset.mem_filter.mp hg).2
    exact ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hgs), Finset.mem_univ _,
      by ext i; rfl⟩
  · intro σ _; rfl

private lemma add_pow_two {R : Type*} [CommRing R] [CharP R 2] (x y : R) (n : ℕ) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul, pow_mul, pow_mul, ih,
      CharTwo.add_sq]

private lemma sum_pow_two {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → R) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ n) = ∑ i ∈ s, (f i) ^ (2 ^ n) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact add_pow_two (f a) (∑ i ∈ s, f i) n

private lemma sum_two_pow (s : ℕ) : (∑ j : Fin s, 2 ^ (j : ℕ)) = 2 ^ s - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    have hc : (∑ i : Fin s, 2 ^ ((i.castSucc : Fin (s + 1)) : ℕ)) = ∑ i : Fin s, 2 ^ (i : ℕ) := by
      refine Finset.sum_congr rfl (fun i _ => by rw [Fin.val_castSucc])
    rw [hc, ih, Fin.val_last, pow_succ]
    omega

private lemma exists_bits : ∀ (s k : ℕ), k < 2 ^ s →
    ∃ K : Finset (Fin s), k = ∑ j ∈ K, 2 ^ (j : ℕ)
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    exact ⟨∅, by rw [hk0, Finset.sum_empty]⟩
  | s + 1, k, hk => by
    obtain ⟨K', hK'⟩ := exists_bits s (k % 2 ^ s) (Nat.mod_lt _ (by positivity))
    have hq : k / 2 ^ s = 0 ∨ k / 2 ^ s = 1 := by
      have hk' : k < 2 ^ s * 2 := by rw [← pow_succ]; exact hk
      have hlt : k / 2 ^ s < 2 := Nat.div_lt_of_lt_mul hk'
      have hd0 : 0 ≤ k / 2 ^ s := Nat.zero_le _
      omega
    have hdm := Nat.div_add_mod k (2 ^ s)
    have hc : (∑ j ∈ K', 2 ^ ((Fin.castSuccEmb j : Fin (s + 1)) : ℕ)) = ∑ j ∈ K', 2 ^ (j : ℕ) :=
      Finset.sum_congr rfl (fun j _ => by congr 1)
    rcases hq with hq0 | hq1
    · refine ⟨K'.map Fin.castSuccEmb, ?_⟩
      rw [Finset.sum_map, hc, ← hK']
      rw [hq0] at hdm; simp only [mul_zero, zero_add] at hdm
      omega
    · refine ⟨insert (Fin.last s) (K'.map Fin.castSuccEmb), ?_⟩
      have hne : Fin.last s ∉ K'.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, not_exists, not_and]
        intro j _; exact (Fin.castSucc_lt_last j).ne
      rw [Finset.sum_insert hne, Finset.sum_map, hc, ← hK', Fin.val_last]
      rw [hq1] at hdm; simp only [mul_one] at hdm
      omega

private lemma pow_sum_finset {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (x : R) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

private lemma sum_eps_pow_eq_zero {R : Type*} [CommRing R] [CharP R 2] {s : ℕ}
    (b : Fin s → R) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ s - 2) :
    (∑ ε : Fin s → Bool, (∑ i : Fin s, if ε i = true then b i else 0) ^ k) = 0 := by
  obtain ⟨K, hK⟩ := exists_bits s k (by omega)
  have hKne : K ≠ Finset.univ := by
    intro h
    rw [h, sum_two_pow] at hK
    omega
  have hA : ∀ ε : Fin s → Bool,
      (∑ i : Fin s, if ε i = true then b i else 0) ^ k =
        ∏ j ∈ K, (∑ i : Fin s, if ε i = true then b i ^ (2 ^ (j : ℕ)) else 0) := by
    intro ε
    rw [hK, pow_sum_finset]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [sum_pow_two]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : ε i = true <;> simp [h]
  simp_rw [hA]
  exact sum_eps_prod_eq_zero (fun j i => b i ^ (2 ^ (j : ℕ))) K hKne

private noncomputable def Lf {R : Type*} [CommRing R] {s : ℕ} (b : Fin s → R)
    (ε : Fin s → Bool) : R := ∑ i : Fin s, if ε i = true then b i else 0

private noncomputable def phi {R : Type*} [CommRing R] {s : ℕ} (b : Fin s → R) :
    Polynomial R :=
  ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false),
    (Polynomial.X + Polynomial.C (Lf b c))

private lemma phi_natDegree {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ} (b : Fin s → R) :
    (phi b).natDegree = 2 ^ s - 1 := by
  unfold phi
  rw [Polynomial.natDegree_prod_of_monic]
  · have h1 : ∀ c ∈ Finset.univ.erase (fun _ : Fin s => false),
        ((Polynomial.X : Polynomial R) + Polynomial.C (Lf b c)).natDegree = 1 :=
      fun c _ => Polynomial.natDegree_X_add_C (Lf b c)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul, mul_one]
  · intro c _; exact Polynomial.monic_X_add_C (Lf b c)

private lemma phi_coeff {R : Type*} [CommRing R] [Nontrivial R] {s : ℕ} (b : Fin s → R) :
    (phi b).coeff (2 ^ s - 1) = 1 := by
  have hdeg := phi_natDegree b
  have hmon : (phi b).Monic := by
    unfold phi
    exact Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_add_C _)
  rw [← hdeg]
  exact hmon.leadingCoeff

theorem F2tGeneralMooreDetProduct :
    ∀ (s : ℕ), 1 ≤ s → ∀ (R : Type) [CommRing R] [CharP R 2] (b : Fin s → R),
      (∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ))) =
        ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false),
          (∑ i : Fin s, if c i = true then b i else 0) := by
  intro s hs R _ _ b
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by norm_num : 2 ≠ 1)
  have h1 : (∑ σ : Equiv.Perm (Fin s), ∏ j : Fin s, b (σ j) ^ (2 ^ (j : ℕ))) =
      ∑ ε : Fin s → Bool, (Lf b ε) ^ (2 ^ s - 1) := by
    rw [← sum_eps_prod_perm (fun j i => b i ^ (2 ^ (j : ℕ)))]
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    have hA : (∏ j : Fin s, (∑ i : Fin s, if ε i = true then b i ^ (2 ^ (j : ℕ)) else 0)) =
        ∏ j : Fin s, (Lf b ε) ^ (2 ^ (j : ℕ)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      unfold Lf
      rw [sum_pow_two]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : ε i = true <;> simp [h]
    rw [hA, ← pow_sum_finset, sum_two_pow]
  have hE : ∀ ε : Fin s → Bool, (phi b).eval (Lf b ε) =
      ∑ k ∈ Finset.range (2 ^ s), (phi b).coeff k * (Lf b ε) ^ k := by
    intro ε
    have hlt : (phi b).natDegree < 2 ^ s := by
      rw [phi_natDegree b]; have : 1 ≤ 2 ^ s := Nat.one_le_two_pow; omega
    rw [Polynomial.eval_eq_sum_range' hlt]
  have h2 : (∑ ε : Fin s → Bool, (Lf b ε) ^ (2 ^ s - 1)) =
      ∑ ε : Fin s → Bool, (phi b).eval (Lf b ε) := by
    simp_rw [hE]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hz : (∑ _ε : Fin s → Bool, (1 : R)) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
      have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
      rw [Nat.cast_two, h2]
      exact zero_pow (by positivity)
    have hS : (∑ k ∈ Finset.range (2 ^ s),
        (phi b).coeff k * ∑ ε : Fin s → Bool, (Lf b ε) ^ k) =
        ∑ ε : Fin s → Bool, (Lf b ε) ^ (2 ^ s - 1) := by
      have h1s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have h2s : 2 ≤ 2 ^ s := by
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      rw [show 2 ^ s = (2 ^ s - 1) + 1 by omega, Finset.sum_range_succ]
      have hlow : (∑ k ∈ Finset.range (2 ^ s - 1),
          (phi b).coeff k * ∑ ε : Fin s → Bool, (Lf b ε) ^ k) = 0 := by
        rw [show 2 ^ s - 1 = (2 ^ s - 2) + 1 by omega, Finset.sum_range_succ']
        have hrest : (∑ k ∈ Finset.range (2 ^ s - 2),
            (phi b).coeff (k + 1) * ∑ ε : Fin s → Bool, (Lf b ε) ^ (k + 1)) = 0 := by
          refine Finset.sum_eq_zero (fun k hk => ?_)
          have hk' : k < 2 ^ s - 2 := Finset.mem_range.mp hk
          unfold Lf
          rw [sum_eps_pow_eq_zero b (k + 1) (by omega) (by omega), mul_zero]
        rw [hrest, zero_add]
        simp only [pow_zero, hz, mul_zero]
      rw [hlow, zero_add, phi_coeff b, one_mul]
      simp only [Nat.add_sub_cancel]
    exact hS.symm
  have h3 : (∑ ε : Fin s → Bool, (phi b).eval (Lf b ε)) =
      ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false), Lf b c := by
    have hEv : ∀ ε : Fin s → Bool, (phi b).eval (Lf b ε) =
        ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false), (Lf b ε + Lf b c) := by
      intro ε
      simp [phi, Polynomial.eval_prod]
    simp_rw [hEv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin s => false))]
    have h0 : (∏ c ∈ Finset.univ.erase (fun _ : Fin s => false),
        (Lf b (fun _ : Fin s => false) + Lf b c)) =
        ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false), Lf b c := by
      refine Finset.prod_congr rfl (fun c _ => ?_)
      have : Lf b (fun _ : Fin s => false) = 0 := by simp [Lf]
      rw [this, zero_add]
    have hrest : (∑ ε ∈ Finset.univ.erase (fun _ : Fin s => false),
        ∏ c ∈ Finset.univ.erase (fun _ : Fin s => false), (Lf b ε + Lf b c)) = 0 := by
      refine Finset.sum_eq_zero (fun ε hε => ?_)
      have hmem : ε ∈ Finset.univ.erase (fun _ : Fin s => false) := hε
      refine Finset.prod_eq_zero hmem ?_
      rw [CharTwo.add_self_eq_zero]
    rw [h0, hrest, add_zero]
  rw [h1, h2, h3]
  rfl

private lemma add_pow_two' {R : Type*} [CommRing R] [CharP R 2] (x y : R) (n : ℕ) :
    (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul, pow_mul, pow_mul, ih,
      CharTwo.add_sq]

private lemma qcoeff_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private lemma qMonic (P : Polynomial (ZMod 2)) (hPi : Irreducible P) : P.Monic := by
  rw [Polynomial.Monic]
  have h1 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPi.ne_zero
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h2 _ h1

private lemma qCharP (P : Polynomial (ZMod 2)) (hPi : Irreducible P) :
    CharP (AdjoinRoot P) 2 := by
  have hPm := qMonic P hPi
  have hnt : Nontrivial (AdjoinRoot P) :=
    (AdjoinRoot.nontrivial_iff_of_monic hPm).mpr
      (Polynomial.natDegree_pos_iff_degree_pos.mp hPi.natDegree_pos)
  have hinj : Function.Injective (algebraMap (ZMod 2) (AdjoinRoot P)) :=
    RingHom.injective (algebraMap (ZMod 2) (AdjoinRoot P))
  exact charP_of_injective_algebraMap hinj 2

private noncomputable def qFintype (P : Polynomial (ZMod 2)) (hPi : Irreducible P) :
    Fintype (AdjoinRoot P) :=
  @Fintype.ofFinite (AdjoinRoot P)
    (@Module.finite_of_finite (ZMod 2) (AdjoinRoot P) _ _ _ _
      ((AdjoinRoot.powerBasis (f := P) hPi.ne_zero).finite))

private lemma qCard (P : Polynomial (ZMod 2)) (hPi : Irreducible P) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree := by
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  haveI : Module.Finite (ZMod 2) (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis (f := P) hPi.ne_zero).finite
  have hc1 : Fintype.card (AdjoinRoot P) =
      Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (AdjoinRoot P) :=
    Module.card_eq_pow_finrank
  rw [hc1, (AdjoinRoot.powerBasis (f := P) hPi.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, ZMod.card]

private noncomputable def qTr (P : Polynomial (ZMod 2)) (y : AdjoinRoot P) : AdjoinRoot P :=
  ∑ j ∈ Finset.range P.natDegree, y ^ (2 ^ j)

private lemma qTr_add (P : Polynomial (ZMod 2)) (hPi : Irreducible P) (x y : AdjoinRoot P) :
    qTr P (x + y) = qTr P x + qTr P y := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  unfold qTr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => add_pow_two' x y j)

private lemma qTr_zero (P : Polynomial (ZMod 2)) (hPi : Irreducible P) : qTr P 0 = 0 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  have h := qTr_add P hPi 0 0
  rw [add_zero, CharTwo.add_self_eq_zero] at h
  exact h

private lemma qsq_sum_w153b {R : Type*} [CommRing R] [CharP R 2] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, CharTwo.add_sq]

private lemma qTr_sq_mul (P : Polynomial (ZMod 2)) (hPi : Irreducible P) (y : AdjoinRoot P) :
    qTr P y ^ 2 = qTr P (y ^ 2) := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  unfold qTr
  rw [qsq_sum_w153b]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← pow_mul, ← pow_mul]
  exact congrArg (fun n => y ^ n) (mul_comm _ _)

private lemma qTr_sq (P : Polynomial (ZMod 2)) (hPi : Irreducible P) (x : AdjoinRoot P) :
    qTr P (x ^ 2) = qTr P x := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  haveI : Fintype (AdjoinRoot P) := qFintype P hPi
  have hfer : x ^ (2 ^ P.natDegree) = x := by
    rw [← qCard P hPi]
    exact FiniteField.pow_card x
  unfold qTr
  have h1 : (∑ j ∈ Finset.range P.natDegree, (x ^ 2) ^ (2 ^ j)) =
      ∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ (j + 1)) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul, pow_succ, mul_comm 2 (2 ^ j)]
  rw [h1]
  have h2 : (∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ (j + 1))) =
      (∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ j)) + x ^ (2 ^ P.natDegree) - x ^ (2 ^ 0) := by
    have ha := Finset.sum_range_succ' (fun j => x ^ (2 ^ j)) P.natDegree
    have hb := Finset.sum_range_succ (fun j => x ^ (2 ^ j)) P.natDegree
    rw [hb] at ha
    calc (∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ (j + 1)))
        = (∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ (j + 1))) + x ^ (2 ^ 0) - x ^ (2 ^ 0) := by ring
      _ = (∑ j ∈ Finset.range P.natDegree, x ^ (2 ^ j)) + x ^ (2 ^ P.natDegree) -
            x ^ (2 ^ 0) := by rw [← ha]
  rw [h2, hfer]
  have hx0 : x ^ (2 ^ 0) = x := by simp
  rw [hx0]
  ring

private lemma qTr_val (P : Polynomial (ZMod 2)) (hPi : Irreducible P) (y : AdjoinRoot P) :
    qTr P y = 0 ∨ qTr P y = 1 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  have h2 : qTr P y ^ 2 = qTr P y := by
    rw [qTr_sq_mul P hPi y, qTr_sq P hPi y]
  have h3 : qTr P y * (qTr P y - 1) = 0 := by
    calc qTr P y * (qTr P y - 1) = qTr P y ^ 2 - qTr P y := by ring
      _ = 0 := by rw [h2]; ring
  rcases mul_eq_zero.mp h3 with h0 | h1
  · left
    exact h0
  · right
    exact sub_eq_zero.mp h1

private lemma qTr_surj (P : Polynomial (ZMod 2)) (hPi : Irreducible P) :
    ∃ x : AdjoinRoot P, qTr P x = 1 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  haveI : Fintype (AdjoinRoot P) := qFintype P hPi
  set d := P.natDegree
  have hd : 1 ≤ d := hPi.natDegree_pos
  have hcard : Fintype.card (AdjoinRoot P) = 2 ^ d := qCard P hPi
  set p : Polynomial (AdjoinRoot P) := ∑ j ∈ Finset.range d, Polynomial.X ^ (2 ^ j)
  have heval : ∀ y : AdjoinRoot P, p.eval y = qTr P y := by
    intro y
    have h1 : p.eval y = ∑ j ∈ Finset.range d, (Polynomial.X ^ (2 ^ j)).eval y := by
      dsimp only [p]
      exact map_sum (Polynomial.evalRingHom y) _ _
    rw [h1]
    simp [qTr, d, Polynomial.eval_pow]
  have hdeg : p.natDegree ≤ 2 ^ (d - 1) := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [qcoeff_sum]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjd : j ≤ d - 1 := by
      have := Finset.mem_range.mp hj
      omega
    have hne : n ≠ 2 ^ j := by
      have : 2 ^ j ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by norm_num) hjd
      omega
    simp [Polynomial.coeff_X_pow, hne]
  have hcoeff : p.coeff (2 ^ (d - 1)) = 1 := by
    rw [qcoeff_sum]
    simp only [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (d - 1)]
    · simp
    · intro j _ hj
      have hne : 2 ^ (d - 1) ≠ 2 ^ j := by
        intro heq
        exact hj (Nat.pow_right_injective (a := 2) (by norm_num) heq.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hex : ∃ y : AdjoinRoot P, p.eval y ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hpz : p = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := id)
        (fun _ _ h => h) (fun y => hall y) ?_
      rw [hcard]
      have : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact hp0 hpz
  obtain ⟨y, hy⟩ := hex
  rw [heval] at hy
  rcases qTr_val P hPi y with h0 | h1
  · exact absurd (h0 ▸ hy) (by simp)
  · exact ⟨y, h1⟩

private noncomputable def qChi (P : Polynomial (ZMod 2)) (a x : AdjoinRoot P) : ℤ :=
  if qTr P (a * x) = 0 then 1 else -1

private lemma qChi_mul (P : Polynomial (ZMod 2)) (hPi : Irreducible P) (s t : AdjoinRoot P) :
    (if qTr P s = 0 then (1 : ℤ) else -1) * (if qTr P t = 0 then 1 else -1) =
      (if qTr P (s + t) = 0 then 1 else -1) := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  have hadd : qTr P (s + t) = qTr P s + qTr P t := qTr_add P hPi s t
  rcases qTr_val P hPi s with hs | hs <;> rcases qTr_val P hPi t with ht | ht
  · have h3 : qTr P (s + t) = 0 := by rw [hadd, hs, ht, add_zero]
    rw [if_pos hs, if_pos ht, h3, if_pos rfl]
    norm_num
  · have h3 : qTr P (s + t) = 1 := by rw [hadd, hs, ht, zero_add]
    have hne : qTr P t ≠ 0 := by rw [ht]; exact one_ne_zero
    have hne2 : (1 : AdjoinRoot P) ≠ 0 := one_ne_zero
    rw [if_pos hs, if_neg hne, h3, if_neg hne2]
    norm_num
  · have h3 : qTr P (s + t) = 1 := by rw [hadd, hs, ht, add_zero]
    have hne : qTr P s ≠ 0 := by rw [hs]; exact one_ne_zero
    have hne2 : (1 : AdjoinRoot P) ≠ 0 := one_ne_zero
    rw [if_neg hne, if_pos ht, h3, if_neg hne2]
    norm_num
  · have h3 : qTr P (s + t) = 0 := by rw [hadd, hs, ht, CharTwo.add_self_eq_zero]
    have hne : qTr P s ≠ 0 := by rw [hs]; exact one_ne_zero
    have hne' : qTr P t ≠ 0 := by rw [ht]; exact one_ne_zero
    rw [if_neg hne, if_neg hne', h3, if_pos rfl]
    norm_num

private lemma qChi_add_left (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    (a b x : AdjoinRoot P) :
    qChi P a x * qChi P b x = qChi P (a + b) x := by
  unfold qChi
  have h : a * x + b * x = (a + b) * x := by ring
  rw [← h]
  exact qChi_mul P hPi (a * x) (b * x)

private lemma qChi_add_right (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    (a x y : AdjoinRoot P) :
    qChi P a x * qChi P a y = qChi P a (x + y) := by
  unfold qChi
  have h : a * x + a * y = a * (x + y) := by ring
  rw [← h]
  exact qChi_mul P hPi (a * x) (a * y)

private lemma qChi_sum_right (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    [Fintype (AdjoinRoot P)] (c : AdjoinRoot P) :
    (∑ x : AdjoinRoot P, qChi P c x) = if c = 0 then (2 ^ P.natDegree : ℤ) else 0 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  by_cases hc : c = 0
  · subst hc
    have h1 : ∀ x : AdjoinRoot P, qChi P 0 x = 1 := by
      intro x
      unfold qChi
      rw [zero_mul, qTr_zero P hPi, if_pos rfl]
    have hS : (∑ x : AdjoinRoot P, qChi P 0 x) = (Fintype.card (AdjoinRoot P) : ℤ) := by
      simp [h1]
    simp [hS, qCard P hPi]
  · rw [if_neg hc]
    obtain ⟨z, hz⟩ := qTr_surj P hPi
    set w := c⁻¹ * z
    have hw : c * w = z := by
      dsimp only [w]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have hchi : qChi P c w = -1 := by
      unfold qChi
      rw [hw, hz]
      simp
    set S := ∑ x : AdjoinRoot P, qChi P c x
    have hS : S = ∑ x : AdjoinRoot P, qChi P c (x + w) :=
      (Fintype.sum_equiv (Equiv.addRight w) (fun x => qChi P c (x + w))
        (fun x => qChi P c x) (fun x => by simp)).symm
    have hS2 : (∑ x : AdjoinRoot P, qChi P c (x + w)) = -S := by
      have h3 : (∑ x : AdjoinRoot P, qChi P c (x + w)) =
          ∑ x : AdjoinRoot P, -(qChi P c x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [← qChi_add_right P hPi c x w, hchi]
        ring
      rw [h3, Finset.sum_neg_distrib]
    have hS3 : S = -S := hS.trans hS2
    have hS4 : S = 0 := by omega
    exact hS4

private lemma qChi_sum_left (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    [Fintype (AdjoinRoot P)] (v : AdjoinRoot P) :
    (∑ a : AdjoinRoot P, qChi P a v) = if v = 0 then (2 ^ P.natDegree : ℤ) else 0 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  by_cases hv : v = 0
  · subst hv
    have h1 : ∀ a : AdjoinRoot P, qChi P a 0 = 1 := by
      intro a
      unfold qChi
      rw [mul_zero, qTr_zero P hPi, if_pos rfl]
    have hS : (∑ a : AdjoinRoot P, qChi P a 0) = (Fintype.card (AdjoinRoot P) : ℤ) := by
      simp [h1]
    simp [hS, qCard P hPi]
  · rw [if_neg hv]
    obtain ⟨z, hz⟩ := qTr_surj P hPi
    set w := z * v⁻¹
    have hw : w * v = z := by
      simp [w, mul_assoc, inv_mul_cancel₀ hv]
    have hchi : qChi P w v = -1 := by
      unfold qChi
      rw [hw, hz]
      simp
    set S := ∑ a : AdjoinRoot P, qChi P a v
    have hS : S = ∑ a : AdjoinRoot P, qChi P (a + w) v :=
      (Fintype.sum_equiv (Equiv.addRight w) (fun a => qChi P (a + w) v)
        (fun a => qChi P a v) (fun a => by simp)).symm
    have hS2 : (∑ a : AdjoinRoot P, qChi P (a + w) v) = -S := by
      have h3 : (∑ a : AdjoinRoot P, qChi P (a + w) v) =
          ∑ a : AdjoinRoot P, -(qChi P a v) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← qChi_add_left P hPi a w v, hchi]
        ring
      rw [h3, Finset.sum_neg_distrib]
    have hS3 : S = -S := hS.trans hS2
    have hS4 : S = 0 := by omega
    exact hS4

private lemma qChi_orth (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    [Fintype (AdjoinRoot P)] (a b : AdjoinRoot P) :
    (∑ x : AdjoinRoot P, qChi P a x * qChi P b x) =
      if a = b then (2 ^ P.natDegree : ℤ) else 0 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  have h1 : (∑ x : AdjoinRoot P, qChi P a x * qChi P b x) =
      ∑ x : AdjoinRoot P, qChi P (a + b) x :=
    Finset.sum_congr rfl (fun x _ => qChi_add_left P hPi a b x)
  rw [h1, qChi_sum_right P hPi (a + b)]
  have hiff : a + b = 0 ↔ a = b := by
    constructor
    · intro h
      calc a = a + 0 := by ring
        _ = a + (b + b) := by rw [CharTwo.add_self_eq_zero b]
        _ = (a + b) + b := by ring
        _ = 0 + b := by rw [h]
        _ = b := by ring
    · intro h
      rw [h, CharTwo.add_self_eq_zero]
  by_cases hab : a = b
  · rw [if_pos (hiff.mpr hab), if_pos hab]
  · rw [if_neg (mt hiff.mp hab), if_neg hab]

private lemma qChi_plancherel (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    [Fintype (AdjoinRoot P)] (f : AdjoinRoot P → ℤ) :
    (∑ a : AdjoinRoot P, (∑ x : AdjoinRoot P, f x * qChi P a x) ^ 2) =
      (2 ^ P.natDegree : ℤ) * ∑ x : AdjoinRoot P, (f x) ^ 2 := by
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  set c : ℤ := (2 ^ P.natDegree : ℤ)
  have h1 : (∑ a : AdjoinRoot P, (∑ x : AdjoinRoot P, f x * qChi P a x) ^ 2) =
      ∑ a : AdjoinRoot P, ∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * qChi P a x) * (f x' * qChi P a x') := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [sq, Finset.sum_mul_sum]
  rw [h1]
  have h2 : (∑ a : AdjoinRoot P, ∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * qChi P a x) * (f x' * qChi P a x')) =
      ∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * f x') * (∑ a : AdjoinRoot P, qChi P a (x + x')) := by
    rw [Finset.sum_comm]
    have h2a : (∑ x : AdjoinRoot P, ∑ a : AdjoinRoot P, ∑ x' : AdjoinRoot P,
          (f x * qChi P a x) * (f x' * qChi P a x')) =
        ∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P, ∑ a : AdjoinRoot P,
          (f x * qChi P a x) * (f x' * qChi P a x') := by
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [h2a]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← qChi_add_right P hPi a x x']
    ring
  rw [h2]
  have h3 : (∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * f x') * (∑ a : AdjoinRoot P, qChi P a (x + x'))) =
      ∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * f x') * (if x + x' = 0 then c else 0) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x' _ => ?_))
    rw [qChi_sum_left P hPi (x + x')]
  rw [h3]
  have h4 : ∀ x : AdjoinRoot P,
      (∑ x' : AdjoinRoot P, (f x * f x') * (if x + x' = 0 then c else 0)) = c * (f x) ^ 2 := by
    intro x
    rw [Finset.sum_eq_single (-x)]
    · rw [add_neg_cancel, if_pos rfl]
      have hnx : -x = x := by
        calc -x = -x + 0 := by ring
          _ = -x + (x + x) := by rw [CharTwo.add_self_eq_zero x]
          _ = (-x + x) + x := by ring
          _ = 0 + x := by rw [neg_add_cancel]
          _ = x := by ring
      rw [hnx]
      ring
    · intro x' _ hx'
      have hne : x + x' ≠ 0 := by
        intro h
        apply hx'
        calc x' = (x + x') - x := by ring
          _ = 0 - x := by rw [h]
          _ = -x := by ring
      rw [if_neg hne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h5 : (∑ x : AdjoinRoot P, ∑ x' : AdjoinRoot P,
        (f x * f x') * (if x + x' = 0 then c else 0)) =
      ∑ x : AdjoinRoot P, c * (f x) ^ 2 :=
    Finset.sum_congr rfl (fun x _ => h4 x)
  rw [h5, ← Finset.mul_sum]

theorem F2tQuotientFieldIsoTrace :
    ∀ (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P),
      letI : Fintype (AdjoinRoot P) :=
        @Fintype.ofFinite (AdjoinRoot P)
          (@Module.finite_of_finite (ZMod 2) (AdjoinRoot P) _ _ _ _
            ((AdjoinRoot.powerBasis (f := P) hPm.ne_zero).finite))
      let Tr : AdjoinRoot P → AdjoinRoot P :=
        fun y => ∑ j ∈ Finset.range P.natDegree, y ^ (2 ^ j)
      let Ch : AdjoinRoot P → AdjoinRoot P → ℤ := fun a x => if Tr (a * x) = 0 then 1 else -1
      (Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree) ∧
      (∀ (x y : AdjoinRoot P), Tr (x + y) = Tr x + Tr y) ∧
      (∀ (x : AdjoinRoot P), Tr (x ^ 2) = Tr x) ∧
      (∃ x : AdjoinRoot P, Tr x = 1) ∧
      (∀ (a b : AdjoinRoot P), (∑ x : AdjoinRoot P, Ch a x * Ch b x) =
        if a = b then (2 ^ P.natDegree : ℤ) else 0) ∧
      (∀ (g : AdjoinRoot P → ℤ),
        (∑ a : AdjoinRoot P, (∑ x : AdjoinRoot P, g x * Ch a x) ^ 2) =
          (2 ^ P.natDegree : ℤ) * ∑ x : AdjoinRoot P, (g x) ^ 2) := by
  intro P hPm hPi
  letI : Fintype (AdjoinRoot P) :=
    @Fintype.ofFinite (AdjoinRoot P)
      (@Module.finite_of_finite (ZMod 2) (AdjoinRoot P) _ _ _ _
        ((AdjoinRoot.powerBasis (f := P) hPm.ne_zero).finite))
  haveI : CharP (AdjoinRoot P) 2 := qCharP P hPi
  haveI : Fact (Irreducible P) := ⟨hPi⟩
  refine ⟨qCard P hPi, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact qTr_add P hPi x y
  · intro x
    exact qTr_sq P hPi x
  · exact qTr_surj P hPi
  · intro a b
    exact qChi_orth P hPi a b
  · intro g
    exact qChi_plancherel P hPi g

private noncomputable def gcPt {t : ℕ} (s : ℕ) (x : Fin t → ZMod 2)
    (h : Fin s → (Fin t → ZMod 2)) (ω : Fin s → Bool) : Fin t → ZMod 2 :=
  x + ∑ i : Fin s, if ω i then h i else 0

private noncomputable def gcT {t : ℕ} (s : ℕ) (g : (Fin t → ZMod 2) → ℝ)
    (h : Fin s → (Fin t → ZMod 2)) : ℝ :=
  ∑ x : Fin t → ZMod 2, ∏ η : Fin s → Bool, g (gcPt s x h η)

private noncomputable def gcLam {t : ℕ} (s : ℕ)
    (f : (Fin s → Bool) → (Fin t → ZMod 2) → ℝ) : ℝ :=
  ∑ x : Fin t → ZMod 2, ∑ h : Fin s → (Fin t → ZMod 2),
    ∏ ω : Fin s → Bool, f ω (gcPt s x h ω)

private noncomputable def gcBox {t : ℕ} (s : ℕ) (g : (Fin t → ZMod 2) → ℝ) : ℝ :=
  ∑ x : Fin t → ZMod 2, ∑ h : Fin s → (Fin t → ZMod 2),
    ∏ η : Fin s → Bool, g (gcPt s x h η)

private lemma gcBox_eq {t : ℕ} (s : ℕ) (g : (Fin t → ZMod 2) → ℝ) :
    gcBox s g = ∑ h : Fin s → (Fin t → ZMod 2), gcT s g h := Finset.sum_comm

private lemma gcSumCons {t : ℕ} (s : ℕ)
    (d : (Fin (s + 1) → (Fin t → ZMod 2)) → ℝ) :
    (∑ h : Fin (s + 1) → (Fin t → ZMod 2), d h) =
      ∑ u : Fin t → ZMod 2, ∑ h' : Fin s → (Fin t → ZMod 2), d (Fin.cons u h') := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => (Fin t → ZMod 2)))
    (fun p => d (Fin.cons p.1 p.2)) d (fun p => by simp [Fin.consEquiv])]
  exact Fintype.sum_prod_type _

private lemma gcProdCons (s : ℕ) (d : (Fin (s + 1) → Bool) → ℝ) :
    (∏ ω : Fin (s + 1) → Bool, d ω) = ∏ b : Bool, ∏ ω' : Fin s → Bool, d (Fin.cons b ω') := by
  rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => Bool))
    (fun p => d (Fin.cons p.1 p.2)) d (fun p => by simp [Fin.consEquiv])]
  exact Fintype.prod_prod_type _

private lemma gcPtCons {t : ℕ} (s : ℕ) (x u : Fin t → ZMod 2)
    (h' : Fin s → (Fin t → ZMod 2)) (b : Bool) (ω' : Fin s → Bool) :
    gcPt (s + 1) x (Fin.cons u h') (Fin.cons b ω') = gcPt s x h' ω' + (if b then u else 0) := by
  unfold gcPt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma gcBoxSucc {t : ℕ} (s : ℕ) (g : (Fin t → ZMod 2) → ℝ) :
    gcBox (s + 1) g = ∑ h : Fin s → (Fin t → ZMod 2), (gcT s g h) ^ 2 := by
  rw [gcBox_eq]
  have h0 : (∑ h : Fin (s + 1) → (Fin t → ZMod 2), gcT (s + 1) g h) =
      ∑ p : (Fin t → ZMod 2) × (Fin s → (Fin t → ZMod 2)),
        gcT (s + 1) g (Fin.cons p.1 p.2) :=
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => (Fin t → ZMod 2)))
      (fun p => gcT (s + 1) g (Fin.cons p.1 p.2)) (fun h => gcT (s + 1) g h)
      (fun p => by simp [Fin.consEquiv])).symm
  rw [h0]
  have h0' : (∑ p : (Fin t → ZMod 2) × (Fin s → (Fin t → ZMod 2)),
      gcT (s + 1) g (Fin.cons p.1 p.2)) =
      ∑ u : Fin t → ZMod 2, ∑ h' : Fin s → (Fin t → ZMod 2),
        gcT (s + 1) g (Fin.cons u h') :=
    @Fintype.sum_prod_type ℝ (Fin t → ZMod 2) (Fin s → (Fin t → ZMod 2)) _ _ _
      (fun p => gcT (s + 1) g (Fin.cons p.1 p.2))
  rw [h0', Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h' _ => ?_)
  have h1 : ∀ u, gcT (s + 1) g (Fin.cons u h') =
      ∑ x : Fin t → ZMod 2, (∏ η : Fin s → Bool, g (gcPt s x h' η)) *
        (∏ η : Fin s → Bool, g (gcPt s x h' η + u)) := by
    intro u
    unfold gcT
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [gcProdCons, Fintype.prod_bool]
    have ha : (∏ ω' : Fin s → Bool, g (gcPt (s + 1) x (Fin.cons u h') (Fin.cons true ω'))) =
        ∏ η : Fin s → Bool, g (gcPt s x h' η + u) := by
      refine Finset.prod_congr rfl (fun η _ => ?_)
      rw [gcPtCons]; simp
    have hb : (∏ ω' : Fin s → Bool, g (gcPt (s + 1) x (Fin.cons u h') (Fin.cons false ω'))) =
        ∏ η : Fin s → Bool, g (gcPt s x h' η) := by
      refine Finset.prod_congr rfl (fun η _ => ?_)
      rw [gcPtCons]; simp
    rw [ha, hb, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x, (∑ u, (∏ η : Fin s → Bool, g (gcPt s x h' η)) *
      (∏ η : Fin s → Bool, g (gcPt s x h' η + u))) =
      (∏ η : Fin s → Bool, g (gcPt s x h' η)) * gcT s g h' := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    unfold gcT
    refine Fintype.sum_equiv (Equiv.addRight x)
      (fun u => ∏ η : Fin s → Bool, g (gcPt s x h' η + u))
      (fun y => ∏ η : Fin s → Bool, g (gcPt s y h' η)) (fun u => ?_)
    refine Finset.prod_congr rfl (fun η _ => ?_)
    have h3 : gcPt s x h' η + u = gcPt s (x + u) h' η := by unfold gcPt; ring
    rw [h3, show (Equiv.addRight x) u = u + x from rfl, add_comm x u]
  simp_rw [h2]
  rw [← Finset.sum_mul]
  unfold gcT
  ring

private lemma gcLamSucc {t : ℕ} (s : ℕ) (f : (Fin (s + 1) → Bool) → (Fin t → ZMod 2) → ℝ) :
    gcLam (s + 1) f = ∑ u : Fin t → ZMod 2, gcLam s (fun ω' z =>
      f (Fin.cons false ω') z * f (Fin.cons true ω') (z + u)) := by
  unfold gcLam
  have h0 : (∑ x : Fin t → ZMod 2, ∑ h : Fin (s + 1) → (Fin t → ZMod 2),
        ∏ ω : Fin (s + 1) → Bool, f ω (gcPt (s + 1) x h ω)) =
      ∑ x : Fin t → ZMod 2, ∑ u : Fin t → ZMod 2, ∑ h' : Fin s → (Fin t → ZMod 2),
        ∏ ω : Fin (s + 1) → Bool, f ω (gcPt (s + 1) x (Fin.cons u h') ω) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact gcSumCons s (fun h => ∏ ω : Fin (s + 1) → Bool, f ω (gcPt (s + 1) x h ω))
  rw [h0, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun x _ => ?_))
  refine Finset.sum_congr rfl (fun h' _ => ?_)
  rw [gcProdCons, Fintype.prod_bool]
  have ha : (∏ ω' : Fin s → Bool, f (Fin.cons true ω')
      (gcPt (s + 1) x (Fin.cons u h') (Fin.cons true ω'))) =
      ∏ ω' : Fin s → Bool, f (Fin.cons true ω') (gcPt s x h' ω' + u) := by
    refine Finset.prod_congr rfl (fun ω' _ => ?_)
    rw [gcPtCons]; simp
  have hb : (∏ ω' : Fin s → Bool, f (Fin.cons false ω')
      (gcPt (s + 1) x (Fin.cons u h') (Fin.cons false ω'))) =
      ∏ ω' : Fin s → Bool, f (Fin.cons false ω') (gcPt s x h' ω') := by
    refine Finset.prod_congr rfl (fun ω' _ => ?_)
    rw [gcPtCons]; simp
  rw [ha, hb, Finset.prod_mul_distrib]
  ring

private lemma gcBoxSumU {t : ℕ} (s : ℕ) (f : (Fin (s + 1) → Bool) → (Fin t → ZMod 2) → ℝ)
    (ω' : Fin s → Bool) :
    (∑ u : Fin t → ZMod 2, gcBox s (fun z =>
        f (Fin.cons false ω') z * f (Fin.cons true ω') (z + u))) =
      ∑ h : Fin s → (Fin t → ZMod 2),
        gcT s (f (Fin.cons false ω')) h * gcT s (f (Fin.cons true ω')) h := by
  simp_rw [gcBox_eq, gcT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_comm]
  have h1 : ∀ x, (∑ u, ∏ η : Fin s → Bool,
      (f (Fin.cons false ω') (gcPt s x h η) * f (Fin.cons true ω') (gcPt s x h η + u))) =
      (∏ η, f (Fin.cons false ω') (gcPt s x h η)) *
        (∑ u, ∏ η, f (Fin.cons true ω') (gcPt s x h η + u)) := by
    intro x
    have h1a : (∑ u, ∏ η : Fin s → Bool,
        (f (Fin.cons false ω') (gcPt s x h η) * f (Fin.cons true ω') (gcPt s x h η + u))) =
        ∑ u, (∏ η, f (Fin.cons false ω') (gcPt s x h η)) *
          (∏ η, f (Fin.cons true ω') (gcPt s x h η + u)) :=
      Finset.sum_congr rfl (fun u _ => by rw [Finset.prod_mul_distrib])
    rw [h1a, ← Finset.mul_sum]
  simp_rw [h1]
  have h2 : ∀ x, (∑ u, ∏ η : Fin s → Bool, f (Fin.cons true ω') (gcPt s x h η + u)) =
      ∑ y, ∏ η : Fin s → Bool, f (Fin.cons true ω') (gcPt s y h η) := by
    intro x
    refine Fintype.sum_equiv (Equiv.addRight x)
      (fun u => ∏ η : Fin s → Bool, f (Fin.cons true ω') (gcPt s x h η + u))
      (fun y => ∏ η : Fin s → Bool, f (Fin.cons true ω') (gcPt s y h η)) (fun u => ?_)
    refine Finset.prod_congr rfl (fun η _ => ?_)
    have h3 : gcPt s x h η + u = gcPt s (x + u) h η := by unfold gcPt; ring
    rw [h3, show (Equiv.addRight x) u = u + x from rfl, add_comm x u]
  simp_rw [h2]
  rw [← Finset.sum_mul]

private lemma gcBoxNonneg {t : ℕ} (s : ℕ) (hs : 1 ≤ s) (g : (Fin t → ZMod 2) → ℝ) :
    0 ≤ gcBox s g := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [gcBoxSucc]
  exact Finset.sum_nonneg (fun h _ => sq_nonneg _)

private noncomputable def gcRt (s : ℕ) (x : ℝ) : ℝ := x ^ ((1 : ℝ) / (2 ^ s : ℕ))

private lemma gcRt_pow_cancel (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : gcRt s x ^ (2 ^ s) = x := by
  unfold gcRt
  have h2 : ((1 : ℝ) / (2 ^ s : ℕ)) * ((2 ^ s : ℕ) : ℝ) = 1 :=
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero s (by norm_num)))
  calc (x ^ ((1 : ℝ) / (2 ^ s : ℕ))) ^ (2 ^ s)
      = (x ^ ((1 : ℝ) / (2 ^ s : ℕ))) ^ ((2 ^ s : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ = x ^ (((1 : ℝ) / (2 ^ s : ℕ)) * ((2 ^ s : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hx]
    _ = x ^ (1 : ℝ) := by rw [h2]
    _ = x := Real.rpow_one x

private lemma gcRt_nonneg (s : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gcRt s x :=
  Real.rpow_nonneg hx _

private lemma gc_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (h : ∀ i ∈ S, a i ≤ b i) :
    (∏ i ∈ S, a i) ≤ ∏ i ∈ S, b i := by
  induction S using Finset.induction with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have h1 : a x ≤ b x := h x (Finset.mem_insert_self x S)
    have h2 : (∏ i ∈ S, a i) ≤ ∏ i ∈ S, b i :=
      ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 : 0 ≤ ∏ i ∈ S, a i :=
      Finset.prod_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul h1 h2 h3 (le_trans (ha x (Finset.mem_insert_self x S)) h1)

private lemma gcRt_prod (s : ℕ) {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) : gcRt s (∏ i ∈ S, c i) = ∏ i ∈ S, gcRt s (c i) := by
  induction S using Finset.induction with
  | empty => simp [gcRt]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 : gcRt s (c a * ∏ i ∈ S, c i) = gcRt s (c a) * gcRt s (∏ i ∈ S, c i) :=
      Real.mul_rpow (hc a (Finset.mem_insert_self a S))
        (Finset.prod_nonneg (fun i hi => hc i (Finset.mem_insert_of_mem hi)))
    rw [h1, ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))]

private lemma gc_even_pow_nonneg (a : ℝ) (s : ℕ) (hs : 1 ≤ s) : 0 ≤ a ^ (2 ^ s) := by
  have h : (2 ^ s : ℕ) = 2 ^ (s - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hs]
  rw [h, pow_mul]
  exact sq_nonneg _

private lemma gc_abs_le_rt (s : ℕ) (hs : 1 ≤ s) {a b : ℝ} (hb : 0 ≤ b) (h : a ^ (2 ^ s) ≤ b) :
    |a| ≤ gcRt s b := by
  have ha : |a| ^ (2 ^ s) = a ^ (2 ^ s) := by
    rw [← abs_pow, abs_of_nonneg (gc_even_pow_nonneg a s hs)]
  have h1 : gcRt s (|a| ^ (2 ^ s)) = |a| := by
    unfold gcRt
    have h2 : ((2 ^ s : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ s : ℕ)) = 1 :=
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (pow_ne_zero s (by norm_num)))
    calc (|a| ^ (2 ^ s)) ^ ((1 : ℝ) / (2 ^ s : ℕ))
        = (|a| ^ ((2 ^ s : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 ^ s : ℕ)) := by rw [Real.rpow_natCast]
      _ = |a| ^ (((2 ^ s : ℕ) : ℝ) * ((1 : ℝ) / (2 ^ s : ℕ))) := by
          rw [← Real.rpow_mul (abs_nonneg a)]
      _ = |a| ^ (1 : ℝ) := by rw [h2]
      _ = |a| := Real.rpow_one |a|
  calc |a| = gcRt s (|a| ^ (2 ^ s)) := h1.symm
    _ = gcRt s (a ^ (2 ^ s)) := by rw [ha]
    _ ≤ gcRt s b := Real.rpow_le_rpow (gc_even_pow_nonneg a s hs) h (by positivity)

private lemma gcHolderNat (s : ℕ) {ι : Type*} [Fintype ι] (d : (Fin s → Bool) → ι → ℝ) :
    (∑ u, ∏ ω, d ω u) ^ (2 ^ s) ≤ ∏ ω, ∑ u, (d ω u) ^ (2 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hA : (∑ u, ∏ ω : Fin (s + 1) → Bool, d ω u) =
        ∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) *
          (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [gcProdCons, Fintype.prod_bool, mul_comm]
    rw [hA]
    have hcs : (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) *
        (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u)) ^ 2 ≤
        (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) ^ 2) *
          (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsq : ∀ (b : Bool),
        (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons b ω') u) ^ 2) ^ (2 ^ s) ≤
          ∏ ω' : Fin s → Bool, ∑ u, (d (Fin.cons b ω') u) ^ (2 ^ (s + 1)) := by
      intro b
      have h1 : (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons b ω') u) ^ 2) =
          ∑ u, ∏ ω' : Fin s → Bool, (d (Fin.cons b ω') u) ^ 2 :=
        Finset.sum_congr rfl (fun u _ => (Finset.prod_pow _ 2 _).symm)
      rw [h1]
      have h2 := ih (fun ω' u => (d (Fin.cons b ω') u) ^ 2)
      have h3 : (∏ ω' : Fin s → Bool, ∑ u, ((d (Fin.cons b ω') u) ^ 2) ^ (2 ^ s)) =
          ∏ ω' : Fin s → Bool, ∑ u, (d (Fin.cons b ω') u) ^ (2 ^ (s + 1)) := by
        refine Finset.prod_congr rfl (fun ω' _ => Finset.sum_congr rfl (fun u _ => ?_))
        rw [← pow_mul, mul_comm 2 (2 ^ s), ← pow_succ]
      rwa [h3] at h2
    have hX : ∀ Y : ℝ, Y ^ (2 ^ (s + 1)) = (Y ^ 2) ^ (2 ^ s) := by
      intro Y
      rw [pow_succ 2 s, mul_comm (2 ^ s) 2, pow_mul]
    rw [hX]
    calc ((∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) *
            (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u)) ^ 2) ^ (2 ^ s)
        ≤ ((∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) ^ 2) *
            (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u) ^ 2)) ^ (2 ^ s) :=
          pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ s)
      _ = (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons false ω') u) ^ 2) ^ (2 ^ s) *
            (∑ u, (∏ ω' : Fin s → Bool, d (Fin.cons true ω') u) ^ 2) ^ (2 ^ s) :=
          mul_pow _ _ _
      _ ≤ (∏ ω' : Fin s → Bool, ∑ u, (d (Fin.cons false ω') u) ^ (2 ^ (s + 1))) *
            (∏ ω' : Fin s → Bool, ∑ u, (d (Fin.cons true ω') u) ^ (2 ^ (s + 1))) :=
          mul_le_mul (hsq false) (hsq true)
            (pow_nonneg (Finset.sum_nonneg (fun u _ => sq_nonneg _)) _)
            (Finset.prod_nonneg (fun ω' _ => Finset.sum_nonneg (fun u _ =>
              gc_even_pow_nonneg _ (s + 1) (by omega))))
      _ = ∏ ω : Fin (s + 1) → Bool, ∑ u, (d ω u) ^ (2 ^ (s + 1)) := by
          rw [gcProdCons s (fun ω => ∑ u, (d ω u) ^ (2 ^ (s + 1))), Fintype.prod_bool]
          exact mul_comm _ _

private lemma gcHolder (s : ℕ) {ι : Type*} [Fintype ι] (c : (Fin s → Bool) → ι → ℝ)
    (hc : ∀ ω u, 0 ≤ c ω u) :
    (∑ u, ∏ ω, gcRt s (c ω u)) ^ (2 ^ s) ≤ ∏ ω, ∑ u, c ω u := by
  have h := gcHolderNat s (fun ω u => gcRt s (c ω u))
  have h2 : (∏ ω, ∑ u, (gcRt s (c ω u)) ^ (2 ^ s)) = ∏ ω, ∑ u, c ω u :=
    Finset.prod_congr rfl (fun ω _ => Finset.sum_congr rfl (fun u _ => gcRt_pow_cancel s (hc ω u)))
  rwa [h2] at h

private lemma gcSumAddMul {t : ℕ} (a b : (Fin t → ZMod 2) → ℝ) :
    (∑ u, ∑ x, a x * b (x + u)) = (∑ x, a x) * (∑ y, b y) := by
  have h1 : ∀ x, (∑ u, b (x + u)) = ∑ y, b y := by
    intro x
    exact Fintype.sum_equiv (Equiv.addRight x) (fun u => b (x + u)) (fun y => b y)
      (fun u => by rw [show (Equiv.addRight x) u = u + x from rfl, add_comm])
  rw [Finset.sum_comm]
  have h2 : ∀ x, (∑ u, a x * b (x + u)) = a x * ∑ y, b y := by
    intro x
    rw [← Finset.mul_sum, h1 x]
  simp_rw [h2]
  rw [← Finset.sum_mul]

private lemma gcD1 : @default (Fin 0 → Bool) Unique.instInhabited =
    @default (Fin 0 → Bool) Pi.instInhabited := Subsingleton.elim _ _

private lemma gcD2 {t : ℕ} : @default (Fin 0 → (Fin t → ZMod 2)) Unique.instInhabited =
    @default (Fin 0 → (Fin t → ZMod 2)) Pi.instInhabited := Subsingleton.elim _ _

private lemma gcOne {t : ℕ} (f : (Fin 1 → Bool) → (Fin t → ZMod 2) → ℝ) :
    gcLam 1 f ^ 2 ≤ ∏ ω : Fin 1 → Bool, gcBox 1 (f ω) := by
  have hB : ∀ g : (Fin t → ZMod 2) → ℝ, gcBox 1 g = (∑ z, g z) ^ 2 := by
    intro g
    rw [gcBoxSucc 0]
    have h1 : (∑ h : Fin 0 → (Fin t → ZMod 2), (gcT 0 g h) ^ 2) = (gcT 0 g default) ^ 2 := by
      rw [Fintype.sum_unique]
      rw [gcD2]
    have h2 : gcT 0 g default = ∑ z, g z := by
      unfold gcT
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Fintype.prod_unique]
      simp only [gcPt, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [h1, h2]
  have hL : gcLam 1 f = (∑ z, f (Fin.cons false default) z) * (∑ y, f (Fin.cons true default) y) := by
    rw [gcLamSucc 0 f]
    have h1 : (∑ u, gcLam 0 (fun ω' z =>
        f (Fin.cons false ω') z * f (Fin.cons true ω') (z + u))) =
        ∑ u, ∑ x, f (Fin.cons false default) x * f (Fin.cons true default) (x + u) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      unfold gcLam
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Fintype.sum_unique, Fintype.prod_unique]
      simp only [gcPt, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [gcD1]
    rw [h1, gcSumAddMul]
  have hP : (∏ ω : Fin 1 → Bool, gcBox 1 (f ω)) =
      gcBox 1 (f (Fin.cons true default)) * gcBox 1 (f (Fin.cons false default)) := by
    rw [gcProdCons 0, Fintype.prod_bool, Fintype.prod_unique, Fintype.prod_unique, gcD1]
  rw [hL, hP, hB, hB]
  exact le_of_eq (by ring)

private lemma gcStep (s : ℕ) (hs : 1 ≤ s)
    (ih : ∀ (t : ℕ) (f : (Fin s → Bool) → (Fin t → ZMod 2) → ℝ),
      gcLam s f ^ (2 ^ s) ≤ ∏ ω, gcBox s (f ω))
    (t : ℕ) (f : (Fin (s + 1) → Bool) → (Fin t → ZMod 2) → ℝ) :
    gcLam (s + 1) f ^ (2 ^ (s + 1)) ≤ ∏ ω, gcBox (s + 1) (f ω) := by
  set g : (Fin t → ZMod 2) → (Fin s → Bool) → (Fin t → ZMod 2) → ℝ :=
    fun u ω' z => f (Fin.cons false ω') z * f (Fin.cons true ω') (z + u)
  set c : (Fin s → Bool) → (Fin t → ZMod 2) → ℝ := fun ω' u => gcBox s (g u ω')
  have hc : ∀ ω' u, 0 ≤ c ω' u := fun ω' u => gcBoxNonneg s hs (g u ω')
  have hL : gcLam (s + 1) f = ∑ u, gcLam s (g u) := gcLamSucc s f
  have habs : ∀ u, |gcLam s (g u)| ≤ ∏ ω', gcRt s (c ω' u) := by
    intro u
    have h2 : gcLam s (g u) ^ (2 ^ s) ≤ ∏ ω', c ω' u := ih t (g u)
    have h3 : 0 ≤ ∏ ω', c ω' u := Finset.prod_nonneg (fun ω' _ => hc ω' u)
    have h4 := gc_abs_le_rt s hs h3 h2
    rwa [gcRt_prod s Finset.univ (fun ω' => c ω' u) (fun ω' _ => hc ω' u)] at h4
  set A : ℝ := ∑ u, ∏ ω', gcRt s (c ω' u)
  set X : ℝ := ∏ ω', ∑ u, c ω' u
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun u _ => Finset.prod_nonneg (fun ω' _ =>
    gcRt_nonneg s (hc ω' u)))
  have hH : A ^ (2 ^ s) ≤ X := gcHolder s c hc
  have hX0 : 0 ≤ X := le_trans (gc_even_pow_nonneg A s hs) hH
  have hA2 : A ≤ gcRt s X := by
    have h1 := gc_abs_le_rt s hs hX0 hH
    rwa [abs_of_nonneg hA0] at h1
  have hB : |gcLam (s + 1) f| ≤ gcRt s X := by
    have h1 : |gcLam (s + 1) f| ≤ A := by
      rw [hL]
      calc |∑ u, gcLam s (g u)| ≤ ∑ u, |gcLam s (g u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u, ∏ ω', gcRt s (c ω' u) := Finset.sum_le_sum (fun u _ => habs u)
    exact h1.trans hA2
  have hN : ∀ ω', (∑ u, c ω' u) ^ 2 ≤
      gcBox (s + 1) (f (Fin.cons false ω')) * gcBox (s + 1) (f (Fin.cons true ω')) := by
    intro ω'
    have h1 : (∑ u, c ω' u) = ∑ h : Fin s → (Fin t → ZMod 2),
        gcT s (f (Fin.cons false ω')) h * gcT s (f (Fin.cons true ω')) h := gcBoxSumU s f ω'
    rw [h1]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun h => gcT s (f (Fin.cons false ω')) h) (fun h => gcT s (f (Fin.cons true ω')) h)
    rwa [← gcBoxSucc s, ← gcBoxSucc s] at h2
  have hX2 : X ^ 2 ≤ ∏ ω, gcBox (s + 1) (f ω) := by
    have h1 : X ^ 2 = ∏ ω', (∑ u, c ω' u) ^ 2 := by
      dsimp only [X]
      rw [Finset.prod_pow]
    rw [h1]
    have h2 : (∏ ω', (∑ u, c ω' u) ^ 2) ≤
        ∏ ω', gcBox (s + 1) (f (Fin.cons false ω')) * gcBox (s + 1) (f (Fin.cons true ω')) :=
      gc_prod_le Finset.univ _ _ (fun ω' _ => sq_nonneg _) (fun ω' _ => hN ω')
    refine h2.trans ?_
    rw [Finset.prod_mul_distrib, gcProdCons s (fun ω => gcBox (s + 1) (f ω)), Fintype.prod_bool]
    exact (mul_comm _ _).le
  have hY : (gcRt s X) ^ (2 ^ (s + 1)) ≤ ∏ ω, gcBox (s + 1) (f ω) := by
    have h1 : (gcRt s X) ^ (2 ^ (s + 1)) = X ^ 2 := by
      rw [pow_succ 2 s, pow_mul, gcRt_pow_cancel s hX0]
    rw [h1]
    exact hX2
  have h2 : gcLam (s + 1) f ^ (2 ^ (s + 1)) = |gcLam (s + 1) f| ^ (2 ^ (s + 1)) := by
    rw [← abs_pow, abs_of_nonneg (gc_even_pow_nonneg _ (s + 1) (by omega))]
  rw [h2]
  exact (pow_le_pow_left₀ (abs_nonneg _) hB (2 ^ (s + 1))).trans hY

theorem F2tGowersCauchySchwarzInner :
    ∀ (s t : ℕ) (f : (Fin s → Bool) → (Fin t → ZMod 2) → ℝ),
      (∑ x : Fin t → ZMod 2, ∑ h : Fin s → (Fin t → ZMod 2),
        ∏ ω : Fin s → Bool,
          f ω (x + ∑ i : Fin s, if ω i then h i else 0)) ^ (2 ^ s) ≤
      ∏ ω : Fin s → Bool,
        (∑ x : Fin t → ZMod 2, ∑ h : Fin s → (Fin t → ZMod 2),
          ∏ η : Fin s → Bool,
            f ω (x + ∑ i : Fin s, if η i then h i else 0)) := by
  intro s t f
  change gcLam s f ^ (2 ^ s) ≤ ∏ ω, gcBox s (f ω)
  rcases s with _ | s
  · have hL : gcLam 0 f = ∑ x, f default x := by
      unfold gcLam
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Fintype.sum_unique, Fintype.prod_unique]
      simp only [gcPt, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [gcD1]
    have hB : gcBox 0 (f default) = ∑ x, f default x := by
      unfold gcBox
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Fintype.sum_unique, Fintype.prod_unique]
      simp only [gcPt, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hP : (∏ ω : Fin 0 → Bool, gcBox 0 (f ω)) = gcBox 0 (f default) := by
      rw [Fintype.prod_unique, gcD1]
    rw [hL, hP, hB]
    simp
  · have haux : ∀ n : ℕ, 1 ≤ n → ∀ (t' : ℕ) (g : (Fin n → Bool) → (Fin t' → ZMod 2) → ℝ),
        gcLam n g ^ (2 ^ n) ≤ ∏ ω, gcBox n (g ω) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ihn =>
        intro hn t' g
        rcases eq_or_ne n 0 with rfl | hn0
        · exact gcOne g
        · exact gcStep n (by omega) (ihn (by omega)) t' g
    exact haux (s + 1) (by omega) t f

private lemma coeff_finset_sum' {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private noncomputable def mBox (d : ℕ) (c : Fin d → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private noncomputable def dBox (m : ℕ) (c : Fin (m + 1) → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j : Fin (m + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

private lemma mBox_coeff (d : ℕ) (c : Fin d → ZMod 2) (n : ℕ) :
    (mBox d c).coeff n =
      (if n = d then (1 : ZMod 2) else 0) + ∑ j : Fin d, c j * (if n = (j : ℕ) then 1 else 0) := by
  simp only [mBox, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_finset_sum',
    Polynomial.coeff_C_mul]

private lemma mBox_natDegree (d : ℕ) (c : Fin d → ZMod 2) :
    (mBox d c).natDegree = d := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [mBox_coeff]
    have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by
      have hne : n ≠ d := by omega
      simp [hne]
    have h2 : (∑ j : Fin d, c j * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : n ≠ (j : ℕ) := by omega
      simp [hne]
    rw [h1, h2, add_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [mBox_coeff]
    have h1 : (if d = d then (1 : ZMod 2) else 0) = 1 := by simp
    have h2 : (∑ j : Fin d, c j * (if d = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : d ≠ (j : ℕ) := by omega
      simp [hne]
    rw [h1, h2, add_zero]
    exact one_ne_zero

private lemma mBox_monic (d : ℕ) (c : Fin d → ZMod 2) : (mBox d c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, mBox_natDegree, mBox_coeff]
  have h1 : (if d = d then (1 : ZMod 2) else 0) = 1 := by simp
  have h2 : (∑ j : Fin d, c j * (if d = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : d ≠ (j : ℕ) := by omega
    simp [hne]
  rw [h1, h2, add_zero]

private lemma mBox_coeff_lt (d : ℕ) (c : Fin d → ZMod 2) (j : Fin d) :
    (mBox d c).coeff (j : ℕ) = c j := by
  rw [mBox_coeff]
  have h1 : (if (j : ℕ) = d then (1 : ZMod 2) else 0) = 0 := by
    have hne : (j : ℕ) ≠ d := by omega
    simp [hne]
  rw [h1, zero_add, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma mBox_injective (d : ℕ) : Function.Injective (mBox d) := by
  intro c c' h
  ext j
  have h1 := congr_arg (fun p : Polynomial (ZMod 2) => p.coeff (j : ℕ)) h
  rw [mBox_coeff_lt, mBox_coeff_lt] at h1
  exact h1

private lemma mBox_of_monic (d : ℕ) (Q : Polynomial (ZMod 2)) (hQ : Q.Monic)
    (hd : Q.natDegree = d) : mBox d (fun j => Q.coeff (j : ℕ)) = Q := by
  ext n
  rw [mBox_coeff]
  by_cases hn : n < d
  · have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by
      have hne : n ≠ d := by omega
      simp [hne]
    rw [h1, zero_add, Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · by_cases hnd : n = d
    · have h1 : (if n = d then (1 : ZMod 2) else 0) = 1 := by simp [hnd]
      have h2 : (∑ j : Fin d, Q.coeff (j : ℕ) * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : n ≠ (j : ℕ) := by omega
        simp [hne]
      rw [h1, h2, add_zero]
      have hlc : Q.coeff n = 1 := by
        have hl : Q.leadingCoeff = 1 := hQ
        rw [Polynomial.leadingCoeff, hd] at hl
        rwa [← hnd] at hl
      exact hlc.symm
    · have h1 : (if n = d then (1 : ZMod 2) else 0) = 0 := by simp [hnd]
      have h2 : (∑ j : Fin d, Q.coeff (j : ℕ) * (if n = (j : ℕ) then (1 : ZMod 2) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : n ≠ (j : ℕ) := by omega
        simp [hne]
      rw [h1, h2, add_zero]
      have h3 : Q.natDegree < n := by omega
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt h3).symm

private lemma mem_mBox (d : ℕ) (F : Polynomial (ZMod 2)) (hF : F.Monic)
    (hd : F.natDegree = d) : F ∈ Finset.univ.image (mBox d) :=
  Finset.mem_image.mpr ⟨fun j => F.coeff (j : ℕ), Finset.mem_univ _, mBox_of_monic d F hF hd⟩

private lemma mem_monicBox' (d : ℕ) (F : Polynomial (ZMod 2)) (hF : F.Monic)
    (hd : F.natDegree = d) : ∃ c : Fin d → ZMod 2, mBox d c = F := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (mem_mBox d F hF hd)
  exact ⟨c, hc⟩

private lemma card_mBox (d : ℕ) : (Finset.univ.image (mBox d)).card = 2 ^ d := by
  rw [Finset.card_image_of_injective _ (mBox_injective d), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

private lemma dBox_natDegree_le (m : ℕ) (c : Fin (m + 1) → ZMod 2) :
    (dBox m c).natDegree ≤ m := by
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun j _ => ?_⟩
  dsimp only [Function.comp]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
  omega

private lemma mem_dBox (m : ℕ) (D : Polynomial (ZMod 2)) (hD : D.natDegree ≤ m) :
    D ∈ Finset.univ.image (dBox m) := by
  refine Finset.mem_image.mpr ⟨fun j => D.coeff (j : ℕ), Finset.mem_univ _, ?_⟩
  ext n
  simp only [dBox]
  rw [coeff_finset_sum']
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

private lemma mem_degBox' (m : ℕ) (D : Polynomial (ZMod 2)) (hD : D.natDegree ≤ m) :
    ∃ c : Fin (m + 1) → ZMod 2, dBox m c = D := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp (mem_dBox m D hD)
  exact ⟨c, hc⟩

private lemma monic_of_ne_zero (D : Polynomial (ZMod 2)) (hD : D ≠ 0) : D.Monic := by
  rw [Polynomial.Monic]
  have h1 : D.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h2 _ h1

private lemma mBox_dvd_set (d : ℕ) (D : Polynomial (ZMod 2)) (hD : D.Monic)
    (hdeg : D.natDegree ≤ d) :
    @Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _)
      (Finset.univ.image (mBox d)) =
      (Finset.univ.image (mBox (d - D.natDegree))).image (fun Q => D * Q) := by
  set e := D.natDegree
  have hD0 : D ≠ 0 := hD.ne_zero
  ext F
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hdvd⟩
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact (mBox_monic d c).ne_zero hQ
    have hQdeg : Q.natDegree = d - e := by
      have hmul : (mBox d c).natDegree = D.natDegree + Q.natDegree := by
        rw [hQ]
        exact Polynomial.natDegree_mul hD0 hQ0
      rw [mBox_natDegree] at hmul
      omega
    have hQmon : Q.Monic := by
      have hmul : (D * Q).Monic := by
        rw [← hQ]
        exact mBox_monic d c
      exact hD.of_mul_monic_left hmul
    refine ⟨mBox (d - e) (fun j => Q.coeff (j : ℕ)), ?_, ?_⟩
    · exact ⟨fun j => Q.coeff (j : ℕ), rfl⟩
    · rw [mBox_of_monic (d - e) Q hQmon hQdeg, hQ]
  · rintro ⟨Q, hQmem, rfl⟩
    obtain ⟨c, rfl⟩ := hQmem
    have hQc : (mBox (d - e) c).natDegree = d - e := mBox_natDegree (d - e) c
    have hQmon : (mBox (d - e) c).Monic := mBox_monic (d - e) c
    have hmon : (D * mBox (d - e) c).Monic := hD.mul hQmon
    have hdeg' : (D * mBox (d - e) c).natDegree = d := by
      rw [Polynomial.natDegree_mul hD0 (hQmon.ne_zero), hQc]
      omega
    exact ⟨mem_monicBox' d (D * mBox (d - e) c) hmon hdeg', dvd_mul_right D _⟩

private lemma divisor_count (d : ℕ) (D : Polynomial (ZMod 2)) (hD : D.Monic)
    (hdeg : D.natDegree ≤ d) :
    (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _)
      (Finset.univ.image (mBox d))).card = 2 ^ (d - D.natDegree) := by
  have hD0 : D ≠ 0 := hD.ne_zero
  rw [mBox_dvd_set d D hD hdeg, Finset.card_image_of_injective _
    (fun Q₁ Q₂ h => mul_left_cancel₀ hD0 h), card_mBox]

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

private lemma box_sum_zero (m : ℕ) (hm : 1 ≤ m) :
    (∑ D ∈ Finset.univ.image (dBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (m - D.natDegree)) = 0 := by
  set A := Finset.univ.image (mBox m)
  set B := Finset.univ.image (dBox m)
  have h1 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hF0 : mBox m c ≠ 0 := (mBox_monic m c).ne_zero
    have hF1 : mBox m c ≠ 1 := by
      intro h
      have hdeg := mBox_natDegree m c
      rw [h, Polynomial.natDegree_one] at hdeg
      omega
    exact sum_moebius_dvd (mBox m c) hF0 hF1 B (fun D hD => by
      have hle := Polynomial.natDegree_le_of_dvd hD hF0
      rw [mBox_natDegree m c] at hle
      exact mem_dBox m D hle)
  have h2 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card := by
    classical
    have hswap : ∀ F ∈ A, (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
        ∑ D ∈ B, if D ∣ F then UniqueFactorizationMonoid.moebius D else 0 := by
      intro F _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hcf : (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card =
        ∑ F ∈ A, if D ∣ F then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have h3 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card) = 0 :=
    h2.symm.trans h1
  have h4 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ∣ F) (Classical.decPred _) A).card) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D * 2 ^ (m - D.natDegree) := by
    refine Finset.sum_congr rfl fun D hD => ?_
    by_cases h0 : D = 0
    · subst h0
      rw [UniqueFactorizationMonoid.moebius_zero, zero_mul, zero_mul]
    · have hle : D.natDegree ≤ m := by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
        exact dBox_natDegree_le m c
      rw [divisor_count m D (monic_of_ne_zero D h0) hle]
      push_cast
      rfl
  rw [h4] at h3
  exact h3

private lemma dBox_succ_eq_union (m : ℕ) :
    Finset.univ.image (dBox (m + 1)) =
      Finset.univ.image (dBox m) ∪ Finset.univ.image (mBox (m + 1)) := by
  ext D
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hD
    obtain ⟨c, rfl⟩ := hD
    by_cases h : (dBox (m + 1) c).natDegree ≤ m
    · left
      exact mem_degBox' m (dBox (m + 1) c) h
    · right
      have hd : (dBox (m + 1) c).natDegree = m + 1 := by
        have := dBox_natDegree_le (m + 1) c
        omega
      have h0 : dBox (m + 1) c ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hd
        omega
      exact mem_monicBox' (m + 1) (dBox (m + 1) c) (monic_of_ne_zero _ h0) hd
  · rintro (hD | hD)
    · obtain ⟨c, rfl⟩ := hD
      have := dBox_natDegree_le m c
      exact mem_degBox' (m + 1) (dBox m c) (by omega)
    · obtain ⟨c, rfl⟩ := hD
      exact mem_degBox' (m + 1) (mBox (m + 1) c) (by rw [mBox_natDegree])

private lemma dBox_mBox_disjoint (m : ℕ) :
    Disjoint (Finset.univ.image (dBox m)) (Finset.univ.image (mBox (m + 1))) := by
  rw [Finset.disjoint_left]
  intro D h1 h2
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨c', _, hc'⟩ := Finset.mem_image.mp h2
  have hdeg1 := dBox_natDegree_le m c
  have hdeg2 : (mBox (m + 1) c').natDegree = m + 1 := mBox_natDegree (m + 1) c'
  rw [hc'] at hdeg2
  omega

private lemma box_split (m : ℕ) :
    (∑ D ∈ Finset.univ.image (dBox (m + 1)), UniqueFactorizationMonoid.moebius D *
      2 ^ (m + 1 - D.natDegree)) =
    2 * (∑ D ∈ Finset.univ.image (dBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (m - D.natDegree)) +
      (∑ F ∈ Finset.univ.image (mBox (m + 1)), UniqueFactorizationMonoid.moebius F) := by
  rw [dBox_succ_eq_union, Finset.sum_union (dBox_mBox_disjoint m)]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D hD => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
    have hdeg := dBox_natDegree_le m c
    have h1 : m + 1 - (dBox m c).natDegree = (m - (dBox m c).natDegree) + 1 := by omega
    rw [h1, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hdeg := mBox_natDegree (m + 1) c
    rw [hdeg, Nat.sub_self, pow_zero, mul_one]

private lemma moebius_monic_sum (d : ℕ) (hd : 2 ≤ d) :
    (∑ F ∈ Finset.univ.image (mBox d), UniqueFactorizationMonoid.moebius F) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have h1 := box_sum_zero (m + 1) (by omega)
  have h2 := box_sum_zero m hm
  have h3 := box_split m
  rw [h1, h2] at h3
  linarith

private lemma zmod2_sum {R : Type*} [AddCommMonoid R] (g : ZMod 2 → R) :
    (∑ x : ZMod 2, g x) = g 0 + g 1 := by
  have hbij : Function.Bijective (fun b : Bool => if b then (1 : ZMod 2) else 0) := by
    constructor
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂ <;> simp at h ⊢
    · intro x
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with h | h
      · exact ⟨false, by simp [h]⟩
      · exact ⟨true, by simp [h]⟩
  have h := (Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun b : Bool => g (if b then 1 else 0))
    (fun x : ZMod 2 => g x) (fun _ => rfl)).symm
  rw [h, Fintype.sum_bool]
  exact add_comm _ _

private lemma sum_dBox_zero {R : Type*} [AddCommMonoid R] (g : Polynomial (ZMod 2) → R) :
    (∑ D ∈ Finset.univ.image (dBox 0), g D) = g 0 + g 1 := by
  have hdeg0 : ∀ c : Fin 1 → ZMod 2, dBox 0 c = Polynomial.C (c 0) := by
    intro c
    simp [dBox]
  have hinj : Function.Injective (dBox 0) := by
    intro c c' h
    have h1 : Polynomial.C (c 0) = Polynomial.C (c' 0) := by
      rw [← hdeg0 c, ← hdeg0 c', h]
    have h2 : c 0 = c' 0 := Polynomial.C_inj.mp h1
    ext j
    rw [Fin.eq_zero j]
    exact h2
  rw [Finset.sum_image (fun c _ c' _ h => hinj h)]
  simp_rw [hdeg0]
  have hsum : (∑ c : Fin 1 → ZMod 2, g (Polynomial.C (c 0))) =
      ∑ x : ZMod 2, g (Polynomial.C x) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ ?_
    intro c
    simp
  rw [hsum, zmod2_sum]
  have h0 : (Polynomial.C (0 : ZMod 2)) = 0 := map_zero _
  have h1 : (Polynomial.C (1 : ZMod 2)) = 1 := map_one _
  rw [h0, h1]

private lemma box_sum_at_zero :
    (∑ D ∈ Finset.univ.image (dBox 0), UniqueFactorizationMonoid.moebius D *
      2 ^ (0 - D.natDegree)) = 1 := by
  rw [sum_dBox_zero]
  have h0 : (0 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_zero
  have h1 : (1 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_one
  rw [h0, h1, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  norm_num

private lemma weight_at_zero (d : ℕ) :
    (∑ D ∈ Finset.univ.image (dBox 0), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) = 2 ^ d := by
  rw [sum_dBox_zero]
  have h0 : (0 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_zero
  have h1 : (1 : Polynomial (ZMod 2)).natDegree = 0 := Polynomial.natDegree_one
  rw [h0, h1, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  simp

private lemma moebius_monic_sum_one :
    (∑ F ∈ Finset.univ.image (mBox 1), UniqueFactorizationMonoid.moebius F) = -2 := by
  have h1 := box_sum_zero 1 (by omega)
  have h2 := box_split 0
  have h3 := box_sum_at_zero
  rw [h1, h3] at h2
  linarith

private lemma weight_split (d m : ℕ) :
    (∑ D ∈ Finset.univ.image (dBox (m + 1)), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) =
    (∑ D ∈ Finset.univ.image (dBox m), UniqueFactorizationMonoid.moebius D *
      2 ^ (d - 2 * D.natDegree)) +
      2 ^ (d - 2 * (m + 1)) * (∑ F ∈ Finset.univ.image (mBox (m + 1)),
        UniqueFactorizationMonoid.moebius F) := by
  rw [dBox_succ_eq_union, Finset.sum_union (dBox_mBox_disjoint m)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF => ?_
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
  have hdeg := mBox_natDegree (m + 1) c
  rw [hdeg]
  ring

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

private lemma isUnit_eq_one (D : Polynomial (ZMod 2)) (hu : IsUnit D) : D = 1 := by
  obtain ⟨u, hu'⟩ := hu
  have hD' : D * (↑u⁻¹ : Polynomial (ZMod 2)) = 1 := by
    rw [← hu', Units.mul_inv]
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hD'
    exact zero_ne_one hD'
  have hdeg : D.natDegree + (↑u⁻¹ : Polynomial (ZMod 2)).natDegree = 0 := by
    have h := Polynomial.natDegree_mul hD0 (by
      intro h
      have h' : (↑u⁻¹ : Polynomial (ZMod 2)) = 0 := h
      rw [h', mul_zero] at hD'
      exact zero_ne_one hD')
    rw [hD', Polynomial.natDegree_one] at h
    exact h.symm
  have hd0 : D.natDegree = 0 := by omega
  have hC : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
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
  rw [hC, hc1, map_one]

private lemma moebius_sq_sieve (m : ℕ) (F : Polynomial (ZMod 2)) (hF0 : F ≠ 0)
    (hFdeg : F.natDegree ≤ 2 * m) :
    (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
      (Finset.univ.image (dBox m)), UniqueFactorizationMonoid.moebius D) =
      (UniqueFactorizationMonoid.moebius F) ^ 2 := by
  have hS : ∀ D, D ^ 2 ∣ F → D ∈ Finset.univ.image (dBox m) := by
    intro D hD
    have hD0 : D ≠ 0 := by
      intro h0
      rw [h0] at hD
      obtain ⟨c, hc⟩ := hD
      exact hF0 (by simpa using hc)
    have hle : D.natDegree ≤ m := by
      have h2 : (D ^ 2).natDegree = 2 * D.natDegree := by
        have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
        rw [Polynomial.natDegree_pow' hlc]
      have hle2 : (D ^ 2).natDegree ≤ F.natDegree :=
        Polynomial.natDegree_le_of_dvd hD hF0
      omega
    exact mem_dBox m D hle
  by_cases hsq : Squarefree F
  · have hunit : ∀ D, D ^ 2 ∣ F → D = 1 := by
      intro D hD
      have hD' : D * D ∣ F := by
        rw [← sq]
        exact hD
      exact isUnit_eq_one D (hsq D hD')
    have hfilt : @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F) (Classical.decPred _)
        (Finset.univ.image (dBox m)) = {1} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hD⟩
        exact hunit D hD
      · rintro rfl
        exact ⟨hS 1 (by simp), by simp⟩
    rw [hfilt, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one]
    rw [hsq.moebius_eq, ← pow_mul]
    norm_num
  · have h0 : (UniqueFactorizationMonoid.moebius F) ^ 2 = 0 := by
      rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
      norm_num
    rw [h0]
    have hns : ∃ P, Irreducible P ∧ P ^ 2 ∣ F := by
      have hex : ∃ x, x * x ∣ F ∧ ¬ IsUnit x := by
        by_contra hall
        exact hsq fun x hx => by
          by_contra hnu
          exact hall ⟨x, hx, hnu⟩
      obtain ⟨x, hx, hnu⟩ := hex
      have hx0 : x ≠ 0 := by
        intro h0'
        rw [h0'] at hx
        obtain ⟨c, hc⟩ := hx
        exact hF0 (by rw [hc]; simp)
      obtain ⟨P, hP, hPx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
      refine ⟨P, hP, ?_⟩
      have hP2 : P ^ 2 ∣ x ^ 2 := pow_dvd_pow_of_dvd hPx 2
      have hx2 : x ^ 2 ∣ F := by
        have h1 : x ^ 2 = x * x := by ring
        rw [h1]
        exact hx
      exact hP2.trans hx2
    obtain ⟨P, hP, hPF⟩ := hns
    exact sum_moebius_sq_dvd F hF0 (Finset.univ.image (dBox m)) hS P hP hPF

private lemma moebius_sq_monic_sum (d : ℕ) (hd : 2 ≤ d) :
    (∑ F ∈ Finset.univ.image (mBox d), (UniqueFactorizationMonoid.moebius F) ^ 2) =
      2 ^ (d - 1) := by
  set A := Finset.univ.image (mBox d)
  set B := Finset.univ.image (dBox d)
  have h1 : (∑ F ∈ A, (UniqueFactorizationMonoid.moebius F) ^ 2) =
      ∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D := by
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
    have hF0 : mBox d c ≠ 0 := (mBox_monic d c).ne_zero
    have hdeg : (mBox d c).natDegree ≤ 2 * d := by
      rw [mBox_natDegree]
      omega
    exact (moebius_sq_sieve d (mBox d c) hF0 hdeg).symm
  have h2 : (∑ F ∈ A, ∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
      (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
      ∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card := by
    classical
    have hswap : ∀ F ∈ A, (∑ D ∈ @Finset.filter (Polynomial (ZMod 2)) (fun D => D ^ 2 ∣ F)
        (Classical.decPred _) B, UniqueFactorizationMonoid.moebius D) =
        ∑ D ∈ B, if D ^ 2 ∣ F then UniqueFactorizationMonoid.moebius D else 0 := by
      intro F _
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hcf : (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card =
        ∑ F ∈ A, if D ^ 2 ∣ F then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> ring
  have hcount : ∀ D ∈ Finset.univ.image (dBox (d / 2)), D ≠ 0 →
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card =
        2 ^ (d - 2 * D.natDegree) := by
    intro D hD hD0
    have hmon : (D ^ 2).Monic := by
      have hDmon : D.Monic := monic_of_ne_zero D hD0
      exact hDmon.pow 2
    have hdeg2 : (D ^ 2).natDegree = 2 * D.natDegree := by
      have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
      rw [Polynomial.natDegree_pow' hlc]
    have hle : (D ^ 2).natDegree ≤ d := by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
      have hdeg := dBox_natDegree_le (d / 2) c
      omega
    rw [divisor_count d (D ^ 2) hmon hle, hdeg2]
  have hzero : ∀ D ∈ B, D = 0 →
      UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card = 0 := by
    intro D _ hD0
    rw [hD0, UniqueFactorizationMonoid.moebius_zero, zero_mul]
  have h3 : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
      (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
      ∑ D ∈ Finset.univ.image (dBox (d / 2)), UniqueFactorizationMonoid.moebius D *
        2 ^ (d - 2 * D.natDegree) := by
    have hsub : Finset.univ.image (dBox (d / 2)) ⊆ B := by
      intro D hD
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
      have hdeg := dBox_natDegree_le (d / 2) c
      exact mem_dBox d (dBox (d / 2) c) (by omega)
    have h3a : (∑ D ∈ B, UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
        ∑ D ∈ Finset.univ.image (dBox (d / 2)), UniqueFactorizationMonoid.moebius D *
          (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card := by
      refine (Finset.sum_subset hsub ?_).symm
      intro D hD hnot
      by_cases hD0 : D = 0
      · exact hzero D hD hD0
      · have hdeg : D.natDegree ≤ d := by
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hD
          exact dBox_natDegree_le d c
        have hbig : d < 2 * D.natDegree := by
          by_contra hle
          have hmem : D ∈ Finset.univ.image (dBox (d / 2)) := by
            refine mem_dBox (d / 2) D ?_
            omega
          exact hnot hmem
        have hempty : @Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F)
            (Classical.decPred _) A = ∅ := by
          ext F
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hF, hD2⟩
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF
          have hF0 : mBox d c ≠ 0 := (mBox_monic d c).ne_zero
          have hle := Polynomial.natDegree_le_of_dvd hD2 hF0
          have hdeg2 : (D ^ 2).natDegree = 2 * D.natDegree := by
            have hlc : D.leadingCoeff ^ 2 ≠ 0 :=
              pow_ne_zero 2 (Polynomial.leadingCoeff_ne_zero.mpr hD0)
            rw [Polynomial.natDegree_pow' hlc]
          rw [mBox_natDegree, hdeg2] at hle
          omega
        rw [hempty]
        simp
    have h3b : (∑ D ∈ Finset.univ.image (dBox (d / 2)), UniqueFactorizationMonoid.moebius D *
        (@Finset.filter (Polynomial (ZMod 2)) (fun F => D ^ 2 ∣ F) (Classical.decPred _) A).card) =
        ∑ D ∈ Finset.univ.image (dBox (d / 2)), UniqueFactorizationMonoid.moebius D *
          2 ^ (d - 2 * D.natDegree) := by
      refine Finset.sum_congr rfl fun D hD => ?_
      by_cases hD0 : D = 0
      · rw [hD0, UniqueFactorizationMonoid.moebius_zero, zero_mul, zero_mul]
      · rw [hcount D hD hD0]
        push_cast
        rfl
    exact h3a.trans h3b
  rw [h1, h2, h3]
  have hW : ∀ m : ℕ, 1 ≤ m →
      (∑ D ∈ Finset.univ.image (dBox m), UniqueFactorizationMonoid.moebius D *
        2 ^ (d - 2 * D.natDegree)) = 2 ^ (d - 1) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero =>
      have hsplit := weight_split d 0
      rw [weight_at_zero d, moebius_monic_sum_one] at hsplit
      have h1 : (2 : ℤ) ^ (d - 2 * (0 + 1)) * (-2 : ℤ) = -(2 : ℤ) ^ (d - 1) := by
        have h3 : d - 2 * (0 + 1) = d - 2 := by omega
        have h4 : d - 1 = (d - 2) + 1 := by omega
        rw [h3, h4, pow_succ]
        ring
      have h5 : (2 : ℤ) ^ d = 2 * (2 : ℤ) ^ (d - 1) := by
        have h6 : d = (d - 1) + 1 := by omega
        conv_lhs => rw [h6]
        rw [pow_succ]
        ring
      rw [h1, h5] at hsplit
      linarith
    | succ k ih =>
      have hk : 1 ≤ k + 1 := by omega
      have hsplit := weight_split d (k + 1)
      have hcm : (∑ F ∈ Finset.univ.image (mBox (k + 1 + 1)),
          UniqueFactorizationMonoid.moebius F) = 0 := moebius_monic_sum (k + 1 + 1) (by omega)
      rw [hcm, mul_zero, add_zero] at hsplit
      have hih := ih hk
      linarith
  have hdh : 1 ≤ d / 2 := by omega
  exact hW (d / 2) hdh

private lemma sum_box_split {R : Type*} [AddCommMonoid R] (m : ℕ)
    (g : Polynomial (ZMod 2) → R) :
    (∑ D ∈ Finset.univ.image (dBox (m + 1)), g D) =
      (∑ D ∈ Finset.univ.image (dBox m), g D) +
        (∑ F ∈ Finset.univ.image (mBox (m + 1)), g F) := by
  rw [dBox_succ_eq_union, Finset.sum_union (dBox_mBox_disjoint m)]

private lemma mBox_zero_image : Finset.univ.image (mBox 0) = {1} := by
  ext F
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp [mBox]
  · rintro rfl
    exact ⟨fun _ => 0, by simp [mBox]⟩

private lemma cylMu_val (n : ℕ) :
    (∑ Q ∈ Finset.univ.image (mBox n), UniqueFactorizationMonoid.moebius Q) =
      if n = 0 then 1 else if n = 1 then -2 else 0 := by
  rcases n with _ | _ | n
  · rw [if_pos rfl, mBox_zero_image, Finset.sum_singleton,
      UniqueFactorizationMonoid.moebius_one]
  · rw [if_neg (by omega), if_pos rfl]
    exact moebius_monic_sum_one
  · rw [if_neg (by omega), if_neg (by omega)]
    exact moebius_monic_sum (n + 2) (by omega)

private lemma sum_mu_dBox_zero :
    (∑ D ∈ Finset.univ.image (dBox 0), UniqueFactorizationMonoid.moebius D) = 1 := by
  rw [sum_dBox_zero, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  norm_num

private lemma sum_mu_sq_dBox_zero :
    (∑ D ∈ Finset.univ.image (dBox 0), (UniqueFactorizationMonoid.moebius D) ^ 2) = 1 := by
  rw [sum_dBox_zero, UniqueFactorizationMonoid.moebius_zero, UniqueFactorizationMonoid.moebius_one]
  norm_num

private lemma sum_mu_sq_mBox_one :
    (∑ F ∈ Finset.univ.image (mBox 1), (UniqueFactorizationMonoid.moebius F) ^ 2) = 2 := by
  rw [Finset.sum_image (fun c _ c' _ h => mBox_injective 1 h)]
  have hsum : (∑ c : Fin 1 → ZMod 2, (UniqueFactorizationMonoid.moebius (mBox 1 c)) ^ 2) =
      ∑ x : ZMod 2, (UniqueFactorizationMonoid.moebius (mBox 1 (fun _ => x))) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _ _ (fun c => ?_)
    have hc : c = fun _ => c 0 := by
      ext i
      rw [Fin.eq_zero i]
    rw [hc]
    rfl
  rw [hsum, zmod2_sum]
  have h0 : mBox 1 (fun _ => (0 : ZMod 2)) = Polynomial.X := by
    simp [mBox]
  have h1 : mBox 1 (fun _ => (1 : ZMod 2)) = Polynomial.X + 1 := by
    simp [mBox]
  rw [h0, h1]
  have hX : UniqueFactorizationMonoid.moebius (Polynomial.X : Polynomial (ZMod 2)) = -1 :=
    Polynomial.irreducible_X.moebius_eq
  have hX1 : UniqueFactorizationMonoid.moebius
      (Polynomial.X + 1 : Polynomial (ZMod 2)) = -1 := by
    have hC : (Polynomial.X + 1 : Polynomial (ZMod 2)) =
        Polynomial.X - Polynomial.C (-1 : ZMod 2) := by
      rw [map_neg, map_one, sub_neg_eq_add]
    rw [hC]
    exact (Polynomial.irreducible_X_sub_C (-1 : ZMod 2)).moebius_eq
  rw [hX, hX1]
  norm_num

private lemma sum_mu_dBox (d : ℕ) (hd : 1 ≤ d) :
    (∑ D ∈ Finset.univ.image (dBox d), UniqueFactorizationMonoid.moebius D) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m with
  | zero =>
    rw [sum_box_split 0 (fun D => UniqueFactorizationMonoid.moebius D),
      sum_mu_dBox_zero, moebius_monic_sum_one]
    norm_num
  | succ m ih =>
    rw [sum_box_split (m + 1) (fun D => UniqueFactorizationMonoid.moebius D), ih,
      moebius_monic_sum (m + 2) (by omega)]
    ring

private lemma sum_mu_sq_dBox (d : ℕ) (hd : 1 ≤ d) :
    (∑ D ∈ Finset.univ.image (dBox d), (UniqueFactorizationMonoid.moebius D) ^ 2) =
      2 ^ d + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  clear hd
  induction m with
  | zero =>
    rw [sum_box_split 0 (fun D => (UniqueFactorizationMonoid.moebius D) ^ 2),
      sum_mu_sq_dBox_zero, sum_mu_sq_mBox_one]
    norm_num
  | succ m ih =>
    rw [sum_box_split (m + 1) (fun D => (UniqueFactorizationMonoid.moebius D) ^ 2), ih,
      moebius_sq_monic_sum (m + 2) (by omega)]
    have h2 : ((2 : ℤ) ^ (m + 2)) = (2 : ℤ) ^ (m + 1) * 2 := pow_succ 2 (m + 1)
    have h3 : ((2 : ℤ) ^ (m + 2 - 1)) = (2 : ℤ) ^ (m + 1) := by norm_num
    rw [h3, h2]
    ring

theorem F2tDegBoxMoebiusPartialSum :
    (∀ (d : ℕ), 1 ≤ d →
      (∑ F ∈ Finset.univ.image (fun c : Fin (d + 1) → ZMod 2 =>
        ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)),
        UniqueFactorizationMonoid.moebius F) = -1) ∧
    (∀ (d : ℕ), 1 ≤ d →
      (∑ F ∈ Finset.univ.image (fun c : Fin (d + 1) → ZMod 2 =>
        ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)),
        (UniqueFactorizationMonoid.moebius F) ^ 2) = 2 ^ d + 1) := by
  refine ⟨fun d hd => sum_mu_dBox d hd, fun d hd => sum_mu_sq_dBox d hd⟩

private noncomputable def cylMuP (P : Polynomial (ZMod 2)) (d : ℕ) : ℤ :=
  ∑ F ∈ @Finset.filter (Polynomial (ZMod 2)) (fun F => P ∣ F) (Classical.decPred _)
    (Finset.univ.image (mBox d)), UniqueFactorizationMonoid.moebius F

private lemma cylMuP_lt (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P)
    (d : ℕ) (hd : d < P.natDegree) : cylMuP P d = 0 := by
  unfold cylMuP
  refine Finset.sum_eq_zero (fun F hF => ?_)
  have hF' : F ∈ Finset.univ.image (mBox d) ∧ P ∣ F := by
    simpa only [Finset.mem_filter] using hF
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hF'.1
  have hF0 : mBox d c ≠ 0 := (mBox_monic d c).ne_zero
  have hle := Polynomial.natDegree_le_of_dvd hF'.2 hF0
  rw [mBox_natDegree] at hle
  omega

private lemma cylMuP_rec (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P)
    (d : ℕ) (hd : P.natDegree ≤ d) :
    cylMuP P d =
      -(∑ Q ∈ Finset.univ.image (mBox (d - P.natDegree)), UniqueFactorizationMonoid.moebius Q) +
        cylMuP P (d - P.natDegree) := by
  have hP0 : P ≠ 0 := hPm.ne_zero
  set n := d - P.natDegree
  set S := Finset.univ.image (mBox n)
  set S1 := @Finset.filter (Polynomial (ZMod 2)) (fun Q => P ∣ Q) (Classical.decPred _) S
  set S2 := @Finset.filter (Polynomial (ZMod 2)) (fun Q => ¬ P ∣ Q) (Classical.decPred _) S
  have hunion : S = S1 ∪ S2 := by
    ext Q
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    rcases Classical.em (P ∣ Q) with h | h <;> simp [h]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    have ha : Q ∈ S ∧ P ∣ Q := by simpa only [S1, Finset.mem_filter] using h1
    have hb : Q ∈ S ∧ ¬ P ∣ Q := by simpa only [S2, Finset.mem_filter] using h2
    exact hb.2 ha.2
  have h1 : cylMuP P d = ∑ Q ∈ S, UniqueFactorizationMonoid.moebius (P * Q) := by
    unfold cylMuP
    rw [mBox_dvd_set d P hPm hd,
      Finset.sum_image (fun Q₁ _ Q₂ _ h => mul_left_cancel₀ hP0 h)]
  have hzero : (∑ Q ∈ S1, UniqueFactorizationMonoid.moebius (P * Q)) = 0 := by
    refine Finset.sum_eq_zero (fun Q hQ => ?_)
    have hQ' : Q ∈ S ∧ P ∣ Q := by simpa only [S1, Finset.mem_filter] using hQ
    obtain ⟨R, hR⟩ := hQ'.2
    have hnsq : ¬ Squarefree (P * Q) := by
      intro hsq
      have h2 : P * P ∣ P * Q := ⟨R, by rw [hR]; ring⟩
      exact hPi.not_isUnit (hsq P h2)
    exact UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq
  have hneg : (∑ Q ∈ S2, UniqueFactorizationMonoid.moebius (P * Q)) =
      -(∑ Q ∈ S2, UniqueFactorizationMonoid.moebius Q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun Q hQ => ?_)
    have hQ' : Q ∈ S ∧ ¬ P ∣ Q := by simpa only [S2, Finset.mem_filter] using hQ
    have hPQ : ¬ P ∣ Q := hQ'.2
    have hrel : IsRelPrime Q P := ((hPi.isRelPrime_iff_not_dvd).mpr hPQ).symm
    rw [mul_comm, hrel.moebius_mul, hPi.moebius_eq, mul_neg_one]
  have h2 : (∑ Q ∈ S, UniqueFactorizationMonoid.moebius Q) =
      (∑ Q ∈ S1, UniqueFactorizationMonoid.moebius Q) +
        (∑ Q ∈ S2, UniqueFactorizationMonoid.moebius Q) := by
    rw [hunion, Finset.sum_union hdisj]
  have h4 : (∑ Q ∈ S, UniqueFactorizationMonoid.moebius (P * Q)) =
      (∑ Q ∈ S1, UniqueFactorizationMonoid.moebius (P * Q)) +
        (∑ Q ∈ S2, UniqueFactorizationMonoid.moebius (P * Q)) := by
    rw [hunion, Finset.sum_union hdisj]
  have h3 : cylMuP P n = ∑ Q ∈ S1, UniqueFactorizationMonoid.moebius Q := rfl
  rw [h1, h4, hzero, hneg, h2, h3]
  ring

private lemma cylMuP_closed (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P)
    (d : ℕ) (hd : 1 ≤ d) :
    cylMuP P d = -(if P.natDegree ∣ d then 1 else 0) +
      (if P.natDegree ∣ d - 1 ∧ P.natDegree + 1 ≤ d then 2 else 0) := by
  set e := P.natDegree
  have he : 1 ≤ e := hPi.natDegree_pos
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hlt : d < e
    · rw [cylMuP_lt P hPm hPi d hlt]
      have h1 : ¬ (e ∣ d) := by
        intro h
        have : e ≤ d := Nat.le_of_dvd (by omega) h
        omega
      have h2 : ¬ (e ∣ d - 1 ∧ e + 1 ≤ d) := by omega
      rw [if_neg h1, if_neg h2]
      ring
    · have hge : e ≤ d := by omega
      rw [cylMuP_rec P hPm hPi d hge]
      set n := d - e
      have hdn : d = n + e := by omega
      have hd1 : e ∣ d ↔ e ∣ n := by
        rw [hdn, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
      rw [cylMu_val n]
      by_cases hn0 : n = 0
      · have hA : cylMuP P n = 0 := cylMuP_lt P hPm hPi n (by omega)
        rw [hA, hn0]
        have h1 : e ∣ d := by rw [hd1]; simp [hn0]
        have h2 : ¬ (e ∣ d - 1 ∧ e + 1 ≤ d) := by omega
        rw [if_pos h1, if_neg h2]
        norm_num
      · have hn1 : 1 ≤ n := by omega
        have hd2 : e ∣ d - 1 ↔ e ∣ n - 1 := by
          rw [show d - 1 = (n - 1) + e by omega, Nat.dvd_iff_mod_eq_zero,
            Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
        have hA : cylMuP P n = -(if e ∣ n then 1 else 0) +
            (if e ∣ n - 1 ∧ e + 1 ≤ n then 2 else 0) := ih n (by omega) hn1
        rw [hA]
        by_cases hn2 : n = 1
        · rw [if_neg hn0, if_pos hn2]
          by_cases he1 : e = 1
          · have h1 : e ∣ d := by rw [hd1]; simp [hn2, he1]
            have h2 : e ∣ d - 1 ∧ e + 1 ≤ d := ⟨by rw [hd2]; simp [hn2, he1], by omega⟩
            have h3 : e ∣ n := by simp [hn2, he1]
            have h4 : ¬ (e ∣ n - 1 ∧ e + 1 ≤ n) := by omega
            rw [if_pos h1, if_pos h2, if_pos h3, if_neg h4]
            norm_num
          · have h1 : ¬ (e ∣ d) := by
              rw [hd1]
              intro h
              have : e ≤ n := Nat.le_of_dvd (by omega) h
              omega
            have h2 : e ∣ d - 1 ∧ e + 1 ≤ d := ⟨by rw [hd2]; simp [hn2], by omega⟩
            have h3 : ¬ (e ∣ n) := by
              intro h
              have : e ≤ n := Nat.le_of_dvd (by omega) h
              omega
            have h4 : ¬ (e ∣ n - 1 ∧ e + 1 ≤ n) := by omega
            rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]
            norm_num
        · have hn3 : 2 ≤ n := by omega
          rw [if_neg hn0, if_neg hn2]
          have h3 : (e ∣ d - 1 ∧ e + 1 ≤ d) ↔ (e ∣ n - 1 ∧ e + 1 ≤ n) := by
            constructor
            · rintro ⟨h, _⟩
              have hn : e ∣ n - 1 := hd2.mp h
              refine ⟨hn, ?_⟩
              have : e ≤ n - 1 := Nat.le_of_dvd (by omega) hn
              omega
            · rintro ⟨h, _⟩
              exact ⟨hd2.mpr h, by omega⟩
          simp only [hd1, h3]
          ring

theorem F2tLinearDivisorMoebiusSum :
    ∀ (P : Polynomial (ZMod 2)), P.Monic → Irreducible P →
      (∀ (d : ℕ), P.natDegree ≤ d →
        (∑ F ∈ @Finset.filter (Polynomial (ZMod 2)) (fun F => P ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin d → ZMod 2 =>
            Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
          UniqueFactorizationMonoid.moebius F) =
        -(∑ Q ∈ Finset.univ.image (fun c : Fin (d - P.natDegree) → ZMod 2 =>
            Polynomial.X ^ (d - P.natDegree) +
              ∑ j : Fin (d - P.natDegree), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)),
          UniqueFactorizationMonoid.moebius Q) +
        (∑ F ∈ @Finset.filter (Polynomial (ZMod 2)) (fun F => P ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin (d - P.natDegree) → ZMod 2 =>
            Polynomial.X ^ (d - P.natDegree) +
              ∑ j : Fin (d - P.natDegree), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
          UniqueFactorizationMonoid.moebius F)) ∧
      (∀ (d : ℕ), d < P.natDegree →
        (∑ F ∈ @Finset.filter (Polynomial (ZMod 2)) (fun F => P ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin d → ZMod 2 =>
            Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
          UniqueFactorizationMonoid.moebius F) = 0) ∧
      (∀ (d : ℕ), 1 ≤ d →
        (∑ F ∈ @Finset.filter (Polynomial (ZMod 2)) (fun F => P ∣ F) (Classical.decPred _)
          (Finset.univ.image (fun c : Fin d → ZMod 2 =>
            Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ))),
          UniqueFactorizationMonoid.moebius F) =
        -(if P.natDegree ∣ d then 1 else 0) +
          (if P.natDegree ∣ d - 1 ∧ P.natDegree + 1 ≤ d then 2 else 0)) := by
  intro P hPm hPi
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    exact cylMuP_rec P hPm hPi d hd
  · intro d hd
    exact cylMuP_lt P hPm hPi d hd
  · intro d hd
    exact cylMuP_closed P hPm hPi d hd

end Conjectures.Goldbach