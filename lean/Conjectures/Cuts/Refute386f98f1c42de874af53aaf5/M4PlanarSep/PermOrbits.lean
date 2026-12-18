import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core

/-!
# Finite Permutation Orbits, Transposition Splitting, and Element Bypass

Pure combinatorial helper lemmas on finite permutations used by `M4PlanarSep.Euler`:
- `SameOrbit` equivalence relation and `numOrbits`
- Orbit-count change under multiplying by a transposition (`swap a b * p`, `p * swap a b`)
- Orbit-count additivity across invariant predicates
- Element `bypass` and `detach` constructions
- Minimal orbit period `orbitLen`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

/-- Two elements lie in the same orbit of a permutation `p`. -/
def SameOrbit {α : Type} (p : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℕ, (p ^ k) x = y

/-- Number of orbits of a permutation `p`. -/
noncomputable def numOrbits {α : Type} (p : Equiv.Perm α) : ℕ :=
  Nat.card (Quot (SameOrbit p))

lemma sameOrbit_refl {α : Type} (p : Equiv.Perm α) (x : α) : SameOrbit p x x :=
  ⟨0, rfl⟩

lemma sameOrbit_trans {α : Type} (p : Equiv.Perm α) {x y z : α}
    (h1 : SameOrbit p x y) (h2 : SameOrbit p y z) : SameOrbit p x z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k2 + k1, ?_⟩
  rw [pow_add]
  rfl

lemma exists_pos_pow_eq_self {α : Type} [Fintype α] (p : Equiv.Perm α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ (p ^ k) x = x := by
  have hfin : IsOfFinOrder p := isOfFinOrder_of_finite p
  refine ⟨orderOf p, orderOf_pos_iff.mpr hfin, ?_⟩
  rw [pow_orderOf_eq_one]
  rfl

lemma sameOrbit_symm {α : Type} [Fintype α] (p : Equiv.Perm α) {x y : α}
    (h : SameOrbit p x y) : SameOrbit p y x := by
  rcases h with ⟨k, rfl⟩
  obtain ⟨m, hmpos, hm⟩ := exists_pos_pow_eq_self p x
  have hpow : ∀ n : ℕ, (p ^ (n * m)) x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hm, ih]
  refine ⟨(k + 1) * m - k, ?_⟩
  have hle : k ≤ (k + 1) * m := by
    have : 1 ≤ m := hmpos
    nlinarith
  have hadd : (k + 1) * m - k + k = (k + 1) * m := Nat.sub_add_cancel hle
  calc
    (p ^ ((k + 1) * m - k)) ((p ^ k) x) = (p ^ ((k + 1) * m - k + k)) x := by
      rw [pow_add]; rfl
    _ = (p ^ ((k + 1) * m)) x := by rw [hadd]
    _ = x := hpow (k + 1)

lemma sameOrbit_equivalence {α : Type} [Fintype α] (p : Equiv.Perm α) :
    Equivalence (SameOrbit p) where
  refl := sameOrbit_refl p
  symm := fun h => sameOrbit_symm p h
  trans := fun h1 h2 => sameOrbit_trans p h1 h2

lemma sameOrbit_iff_quot_eq {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p x y ↔ Quot.mk (SameOrbit p) x = Quot.mk (SameOrbit p) y := by
  constructor
  · exact Quot.sound
  · intro h
    let s : Setoid α := ⟨SameOrbit p, sameOrbit_equivalence p⟩
    exact Quotient.exact (s := s) h

lemma sameOrbit_apply_left {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p (p x) y ↔ SameOrbit p x y := by
  constructor
  · intro h
    exact sameOrbit_trans p ⟨1, by simp⟩ h
  · intro h
    exact sameOrbit_trans p (sameOrbit_symm p ⟨1, by simp⟩) h

lemma sameOrbit_apply_right {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p x (p y) ↔ SameOrbit p x y := by
  constructor
  · intro h
    exact sameOrbit_trans p h (sameOrbit_symm p ⟨1, by simp⟩)
  · intro h
    exact sameOrbit_trans p h ⟨1, by simp⟩

lemma perm_apply_inv {α : Type} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

lemma perm_inv_apply {α : Type} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

lemma sameOrbit_inv_apply_left {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p (p⁻¹ x) y ↔ SameOrbit p x y := by
  conv_rhs => rw [← perm_apply_inv p x]
  exact (sameOrbit_apply_left p (p⁻¹ x) y).symm

lemma sameOrbit_inv_apply_right {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p x (p⁻¹ y) ↔ SameOrbit p x y := by
  conv_rhs => rw [← perm_apply_inv p y]
  exact (sameOrbit_apply_right p x (p⁻¹ y)).symm

lemma sameOrbit_inv_iff {α : Type} [Fintype α] (p : Equiv.Perm α) (x y : α) :
    SameOrbit p⁻¹ x y ↔ SameOrbit p x y := by
  constructor
  · rintro ⟨k, rfl⟩
    apply sameOrbit_symm p
    refine ⟨k, ?_⟩
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
  · rintro ⟨k, rfl⟩
    apply sameOrbit_symm p⁻¹
    refine ⟨k, ?_⟩
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]

lemma numOrbits_congr {α β : Type} [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (e : α ≃ β)
    (h : ∀ x, q (e x) = e (p x)) :
    numOrbits q = numOrbits p := by
  have hpow : ∀ (k : ℕ) (x : α), (q ^ k) (e x) = e ((p ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  have hpow_symm : ∀ (k : ℕ) (y : β), (p ^ k) (e.symm y) = e.symm ((q ^ k) y) := by
    intro k y
    apply e.injective
    rw [e.apply_symm_apply, ← hpow, e.apply_symm_apply]
  let eqv : Quot (SameOrbit p) ≃ Quot (SameOrbit q) :=
    { toFun := Quot.lift (fun x => Quot.mk _ (e x)) (by
        intro x y ⟨k, hk⟩
        apply Quot.sound
        exact ⟨k, by rw [hpow, hk]⟩)
      invFun := Quot.lift (fun y => Quot.mk _ (e.symm y)) (by
        intro x y ⟨k, hk⟩
        apply Quot.sound
        exact ⟨k, by rw [hpow_symm, hk]⟩)
      left_inv := by
        intro c
        refine Quot.inductionOn c ?_
        intro x
        simp
      right_inv := by
        intro c
        refine Quot.inductionOn c ?_
        intro y
        simp }
  exact Nat.card_congr eqv.symm

lemma numOrbits_conj {α : Type} [Fintype α] (g p : Equiv.Perm α) :
    numOrbits (g * p * g⁻¹) = numOrbits p := by
  apply numOrbits_congr p (g * p * g⁻¹) g
  intro x
  simp

lemma numOrbits_inv {α : Type} [Fintype α] (p : Equiv.Perm α) :
    numOrbits p⁻¹ = numOrbits p := by
  let eqv : Quot (SameOrbit p⁻¹) ≃ Quot (SameOrbit p) :=
    { toFun := Quot.lift (fun x => Quot.mk _ x) (fun _ _ h => Quot.sound ((sameOrbit_inv_iff p _ _).mp h))
      invFun := Quot.lift (fun x => Quot.mk _ x) (fun _ _ h => Quot.sound ((sameOrbit_inv_iff p _ _).mpr h))
      left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
      right_inv := fun c => Quot.inductionOn c (fun _ => rfl) }
  exact Nat.card_congr eqv

lemma numOrbits_eq_zero_of_isEmpty {α : Type} [IsEmpty α] (p : Equiv.Perm α) :
    numOrbits p = 0 := by
  have : IsEmpty (Quot (SameOrbit p)) :=
    ⟨fun c => Quot.inductionOn c isEmptyElim⟩
  simp [numOrbits]

/-- Restrict a permutation to a `p`-invariant subtype. -/
def restrictPerm {α : Type} (p : Equiv.Perm α) (P : α → Prop)
    (hP : ∀ x, P (p x) ↔ P x) : Equiv.Perm {x : α // P x} where
  toFun x := ⟨p x.1, (hP x.1).mpr x.2⟩
  invFun x := ⟨p⁻¹ x.1, by
    have h := hP (p⁻¹ x.1)
    rw [perm_apply_inv] at h
    exact h.mp x.2⟩
  left_inv x := Subtype.ext (p.symm_apply_apply x.1)
  right_inv x := Subtype.ext (p.apply_symm_apply x.1)

lemma restrictPerm_pow_val {α : Type} (p : Equiv.Perm α) (P : α → Prop)
    (hP : ∀ x, P (p x) ↔ P x) (k : ℕ) (x : {x : α // P x}) :
    ((restrictPerm p P hP ^ k) x).1 = (p ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change p ((restrictPerm p P hP ^ k) x).1 = p ((p ^ k) x.1)
    rw [ih]

lemma sameOrbit_restrictPerm_iff {α : Type} (p : Equiv.Perm α) (P : α → Prop)
    (hP : ∀ x, P (p x) ↔ P x) (x y : {x : α // P x}) :
    SameOrbit (restrictPerm p P hP) x y ↔ SameOrbit p x.1 y.1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← restrictPerm_pow_val p P hP k x, hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by rw [restrictPerm_pow_val, hk])⟩

lemma numOrbits_split {α : Type} [Fintype α] (p : Equiv.Perm α) (P : α → Prop)
    [DecidablePred P] (hP : ∀ x, P (p x) ↔ P x) :
    numOrbits p =
      numOrbits (restrictPerm p P hP) +
      numOrbits (restrictPerm p (fun x => ¬ P x) (fun x => not_congr (hP x))) := by
  classical
  have hP_orb : ∀ x y, SameOrbit p x y → (P x ↔ P y) := by
    rintro x y ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hP]
      exact ih
  let p1 := restrictPerm p P hP
  let p2 := restrictPerm p (fun x => ¬ P x) (fun x => not_congr (hP x))
  let eqv : Quot (SameOrbit p) ≃ Quot (SameOrbit p1) ⊕ Quot (SameOrbit p2) :=
    { toFun := Quot.lift
        (fun x => if h : P x then Sum.inl (Quot.mk _ ⟨x, h⟩) else Sum.inr (Quot.mk _ ⟨x, h⟩))
        (by
          intro x y hxy
          have hiff := hP_orb x y hxy
          by_cases hx : P x
          · have hy : P y := hiff.mp hx
            simp only [hx, hy, ↓reduceDIte]
            congr 1
            exact Quot.sound ((sameOrbit_restrictPerm_iff p P hP ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
          · have hy : ¬ P y := fun h => hx (hiff.mpr h)
            simp only [hx, hy, ↓reduceDIte]
            congr 1
            exact Quot.sound ((sameOrbit_restrictPerm_iff p (fun z => ¬ P z) _ ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
      invFun := Sum.elim
        (Quot.lift (fun x => Quot.mk _ x.1) (fun x y h =>
          Quot.sound ((sameOrbit_restrictPerm_iff p P hP x y).mp h)))
        (Quot.lift (fun x => Quot.mk _ x.1) (fun x y h =>
          Quot.sound ((sameOrbit_restrictPerm_iff p (fun z => ¬ P z) _ x y).mp h)))
      left_inv := by
        intro c
        refine Quot.inductionOn c ?_
        intro x
        by_cases hx : P x <;> simp [hx]
      right_inv := by
        intro s
        cases s with
        | inl c =>
          refine Quot.inductionOn c ?_
          intro x
          simp [x.2]
        | inr c =>
          refine Quot.inductionOn c ?_
          intro x
          simp [x.2] }
  have : Finite (Quot (SameOrbit p1)) := Finite.of_surjective _ Quot.exists_rep
  have : Finite (Quot (SameOrbit p2)) := Finite.of_surjective _ Quot.exists_rep
  calc
    numOrbits p = Nat.card (Quot (SameOrbit p1) ⊕ Quot (SameOrbit p2)) := Nat.card_congr eqv
    _ = numOrbits p1 + numOrbits p2 := Nat.card_sum

/-- Minimal positive period of `x` under `p`. -/
noncomputable def orbitLen {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α) : ℕ :=
  Nat.find (exists_pos_pow_eq_self p x)

lemma orbitLen_pos {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    0 < orbitLen p x :=
  (Nat.find_spec (exists_pos_pow_eq_self p x)).1

lemma pow_orbitLen_eq_self {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    (p ^ orbitLen p x) x = x :=
  (Nat.find_spec (exists_pos_pow_eq_self p x)).2

lemma pow_ne_self_of_lt_orbitLen {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α)
    {k : ℕ} (hk0 : 0 < k) (hk : k < orbitLen p x) :
    (p ^ k) x ≠ x := by
  intro heq
  exact Nat.find_min (exists_pos_pow_eq_self p x) hk ⟨hk0, heq⟩

lemma pow_inj_of_lt_orbitLen {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α)
    {i j : ℕ} (hi : i < orbitLen p x) (hj : j < orbitLen p x)
    (heq : (p ^ i) x = (p ^ j) x) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi heq.symm (Ne.symm hne) (by omega)
  have hdiff : (p ^ (j - i)) x = x := by
    apply (p ^ i).injective
    calc
      (p ^ i) ((p ^ (j - i)) x) = (p ^ (i + (j - i))) x := by rw [pow_add]; rfl
      _ = (p ^ j) x := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
      _ = (p ^ i) x := heq.symm
  exact pow_ne_self_of_lt_orbitLen p x (by omega) (by omega) hdiff

lemma pow_mod_orbitLen {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) (x : α) (k : ℕ) :
    (p ^ k) x = (p ^ (k % orbitLen p x)) x := by
  have hmul : ∀ q : ℕ, (p ^ (q * orbitLen p x)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, pow_orbitLen_eq_self, ih]
  have hdiv : k = k % orbitLen p x + (k / orbitLen p x) * orbitLen p x := by
    have := Nat.div_add_mod k (orbitLen p x)
    linarith
  conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]

lemma sameOrbit_iff_exists_lt_orbitLen {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (x y : α) :
    SameOrbit p x y ↔ ∃ k < orbitLen p x, (p ^ k) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k % orbitLen p x, Nat.mod_lt _ (orbitLen_pos p x), (pow_mod_orbitLen p x k).symm⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩

lemma orbitLen_eq_of_sameOrbit {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) {x y : α}
    (h : SameOrbit p x y) : orbitLen p x = orbitLen p y := by
  rcases h with ⟨r, rfl⟩
  have hiff : ∀ k : ℕ, (p ^ k) ((p ^ r) x) = (p ^ r) x ↔ (p ^ k) x = x := by
    intro k
    have hcomm : (p ^ k) ((p ^ r) x) = (p ^ r) ((p ^ k) x) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [hcomm]
    exact (p ^ r).injective.eq_iff
  have hle1 : orbitLen p ((p ^ r) x) ≤ orbitLen p x :=
    Nat.find_min' (exists_pos_pow_eq_self p ((p ^ r) x))
      ⟨orbitLen_pos p x, (hiff (orbitLen p x)).mpr (pow_orbitLen_eq_self p x)⟩
  have hle2 : orbitLen p x ≤ orbitLen p ((p ^ r) x) :=
    Nat.find_min' (exists_pos_pow_eq_self p x)
      ⟨orbitLen_pos p ((p ^ r) x), (hiff (orbitLen p ((p ^ r) x))).mp (pow_orbitLen_eq_self p ((p ^ r) x))⟩
  omega

/-- Minimal positive exponent `k` with `(p ^ k) a = b` when `SameOrbit p a b` and `a ≠ b`. -/
lemma exists_pos_pow_eq_of_ne {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α) {a b : α}
    (h : SameOrbit p a b) (hne : a ≠ b) : ∃ k : ℕ, 0 < k ∧ (p ^ k) a = b := by
  rcases (sameOrbit_iff_exists_lt_orbitLen p a b).mp h with ⟨k, _, hk⟩
  refine ⟨k, ?_, hk⟩
  by_contra hk0
  have hkz : k = 0 := by omega
  subst hkz
  exact hne hk

/-- Multiplying by `Equiv.swap a b` on the left splits the orbit of `a` and `b` into two orbits
    when `a ≠ b` lie in the same `p`-orbit. -/
theorem numOrbits_swap_mul_same {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hne : a ≠ b) (hSame : SameOrbit p a b) :
    numOrbits (Equiv.swap a b * p) = numOrbits p + 1 := by
  classical
  let q : Equiv.Perm α := Equiv.swap a b * p
  have hq_apply : ∀ x, q x = Equiv.swap a b (p x) := fun x => rfl
  let k1 := Nat.find (exists_pos_pow_eq_of_ne p hSame hne)
  have hk1_spec := Nat.find_spec (exists_pos_pow_eq_of_ne p hSame hne)
  have hk1_pos : 0 < k1 := hk1_spec.1
  have hk1_eq : (p ^ k1) a = b := hk1_spec.2
  let k2 := Nat.find (exists_pos_pow_eq_of_ne p (sameOrbit_symm p hSame) hne.symm)
  have hk2_spec := Nat.find_spec (exists_pos_pow_eq_of_ne p (sameOrbit_symm p hSame) hne.symm)
  have hk2_pos : 0 < k2 := hk2_spec.1
  have hk2_eq : (p ^ k2) b = a := hk2_spec.2
  have hk1_lt : k1 < orbitLen p a := by
    by_contra hge
    rcases (sameOrbit_iff_exists_lt_orbitLen p a b).mp hSame with ⟨m, hm, hmeq⟩
    have hmpos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; exact hne hmeq
    have hle : k1 ≤ m := Nat.find_min' _ ⟨hmpos, hmeq⟩
    omega
  have hk2_lt : k2 < orbitLen p a := by
    rw [orbitLen_eq_of_sameOrbit p hSame]
    by_contra hge
    rcases (sameOrbit_iff_exists_lt_orbitLen p b a).mp (sameOrbit_symm p hSame) with ⟨m, hm, hmeq⟩
    have hmpos : 0 < m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; exact hne.symm hmeq
    have hle : k2 ≤ m := Nat.find_min' _ ⟨hmpos, hmeq⟩
    omega
  have hk_sum : k1 + k2 = orbitLen p a := by
    have hpow_sum : (p ^ (k1 + k2)) a = a := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk1_eq, hk2_eq]
    have hge : orbitLen p a ≤ k1 + k2 :=
      Nat.find_min' (exists_pos_pow_eq_self p a) ⟨by omega, hpow_sum⟩
    have hlt2 : k1 + k2 < 2 * orbitLen p a := by omega
    have hmod : (k1 + k2) % orbitLen p a = 0 := by
      by_contra hnz
      have hpos : 0 < (k1 + k2) % orbitLen p a := Nat.pos_of_ne_zero hnz
      have heq : (p ^ ((k1 + k2) % orbitLen p a)) a = a := by
        rw [← pow_mod_orbitLen, hpow_sum]
      exact pow_ne_self_of_lt_orbitLen p a hpos (Nat.mod_lt _ (orbitLen_pos p a)) heq
    have hdvd : orbitLen p a ∣ k1 + k2 := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨c, hc⟩
    have hc1 : c = 1 := by nlinarith [orbitLen_pos p a]
    rw [hc1, mul_one] at hc
    exact hc
  -- Trace `q^i a` for `i < k1` and `q^k1 a = a`.
  have hq_a : ∀ i ≤ k1, (q ^ i) a = if i = k1 then a else (p ^ i) a := by
    intro i hi
    induction i with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      have : (0 : ℕ) ≠ k1 := by omega
      simp [this]
    | succ i ih =>
      have hi_lt : i < k1 := by omega
      have hih : (q ^ i) a = (p ^ i) a := by
        simpa [Nat.ne_of_lt hi_lt] using ih (le_of_lt hi_lt)
      rw [pow_succ', Equiv.Perm.mul_apply, hih, hq_apply]
      have hnext : p ((p ^ i) a) = (p ^ (i + 1)) a := by rw [pow_succ']; rfl
      rw [hnext]
      by_cases hlast : i + 1 = k1
      · simp [hlast, hk1_eq]
      · simp only [hlast, ↓reduceIte]
        have hlt1 : i + 1 < k1 := by omega
        have hne_b : (p ^ (i + 1)) a ≠ b := fun h =>
          Nat.find_min (exists_pos_pow_eq_of_ne p hSame hne) hlt1 ⟨by omega, h⟩
        have hne_a : (p ^ (i + 1)) a ≠ a :=
          pow_ne_self_of_lt_orbitLen p a (by omega) (by omega)
        exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  -- Trace `q^j b` for `j < k2` and `q^k2 b = b`.
  have hq_b : ∀ j ≤ k2, (q ^ j) b = if j = k2 then b else (p ^ j) b := by
    intro j hj
    induction j with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply]
      have : (0 : ℕ) ≠ k2 := by omega
      simp [this]
    | succ j ih =>
      have hj_lt : j < k2 := by omega
      have hih : (q ^ j) b = (p ^ j) b := by
        simpa [Nat.ne_of_lt hj_lt] using ih (le_of_lt hj_lt)
      rw [pow_succ', Equiv.Perm.mul_apply, hih, hq_apply]
      have hnext : p ((p ^ j) b) = (p ^ (j + 1)) b := by rw [pow_succ']; rfl
      rw [hnext]
      by_cases hlast : j + 1 = k2
      · simp [hlast, hk2_eq]
      · simp only [hlast, ↓reduceIte]
        have hlt2 : j + 1 < k2 := by omega
        have hne_a : (p ^ (j + 1)) b ≠ a := fun h =>
          Nat.find_min (exists_pos_pow_eq_of_ne p (sameOrbit_symm p hSame) hne.symm)
            hlt2 ⟨by omega, h⟩
        have hne_b : (p ^ (j + 1)) b ≠ b := by
          have horb : orbitLen p b = orbitLen p a := (orbitLen_eq_of_sameOrbit p hSame).symm
          exact pow_ne_self_of_lt_orbitLen p b (by omega) (by omega)
        exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hqa_k1 : (q ^ k1) a = a := by simpa using hq_a k1 (le_refl _)
  have hqb_k2 : (q ^ k2) b = b := by simpa using hq_b k2 (le_refl _)
  -- Every element of the `q`-orbit of `a` is `(p ^ i) a` for some `i < k1`.
  have hqa_orb : ∀ x, SameOrbit q a x ↔ ∃ i < k1, (p ^ i) a = x := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      have hmod : (q ^ m) a = (q ^ (m % k1)) a := by
        have hmul : ∀ t : ℕ, (q ^ (t * k1)) a = a := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hqa_k1, ih]
        have hdiv : m = m % k1 + (m / k1) * k1 := by
          have := Nat.div_add_mod m k1; linarith
        conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
      have hlt : m % k1 < k1 := Nat.mod_lt _ hk1_pos
      refine ⟨m % k1, hlt, ?_⟩
      simpa [Nat.ne_of_lt hlt] using (hq_a (m % k1) (le_of_lt hlt)).symm.trans hmod.symm
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_⟩
      simpa [Nat.ne_of_lt hi] using hq_a i (le_of_lt hi)
  -- Every element of the `q`-orbit of `b` is `(p ^ j) b` for some `j < k2`.
  have hqb_orb : ∀ x, SameOrbit q b x ↔ ∃ j < k2, (p ^ j) b = x := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      have hmod : (q ^ m) b = (q ^ (m % k2)) b := by
        have hmul : ∀ t : ℕ, (q ^ (t * k2)) b = b := by
          intro t
          induction t with
          | zero => simp
          | succ t ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hqb_k2, ih]
        have hdiv : m = m % k2 + (m / k2) * k2 := by
          have := Nat.div_add_mod m k2; linarith
        conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
      have hlt : m % k2 < k2 := Nat.mod_lt _ hk2_pos
      refine ⟨m % k2, hlt, ?_⟩
      simpa [Nat.ne_of_lt hlt] using (hq_b (m % k2) (le_of_lt hlt)).symm.trans hmod.symm
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, ?_⟩
      simpa [Nat.ne_of_lt hj] using hq_b j (le_of_lt hj)
  -- `a` and `b` are NOT in the same `q`-orbit!
  have hq_not_same : ¬ SameOrbit q a b := by
    rw [hqa_orb]
    rintro ⟨i, hi, heq⟩
    by_cases hi0 : i = 0
    · subst hi0; exact hne heq
    · exact Nat.find_min (exists_pos_pow_eq_of_ne p hSame hne) hi ⟨by omega, heq⟩
  -- Split both `p` and `q` along the invariant predicate `P x := SameOrbit p a x`!
  let P : α → Prop := fun x => SameOrbit p a x
  have hPp : ∀ x, P (p x) ↔ P x := fun x => sameOrbit_apply_right p a x
  have hPq : ∀ x, P (q x) ↔ P x := by
    intro x
    change SameOrbit p a (Equiv.swap a b (p x)) ↔ SameOrbit p a x
    by_cases hpx_a : p x = a
    · rw [hpx_a, Equiv.swap_apply_left]
      exact ⟨fun _ => (sameOrbit_apply_right p a x).mp (hpx_a ▸ sameOrbit_refl p a), fun _ => hSame⟩
    · by_cases hpx_b : p x = b
      · rw [hpx_b, Equiv.swap_apply_right]
        exact ⟨fun _ => (sameOrbit_apply_right p a x).mp (hpx_b ▸ hSame), fun _ => sameOrbit_refl p a⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hpx_a hpx_b]
        exact sameOrbit_apply_right p a x
  -- Outside `P`, `q` and `p` are identical!
  have hq_eq_p_out : ∀ x : {x : α // ¬ P x},
      restrictPerm q (fun z => ¬ P z) (fun z => not_congr (hPq z)) x =
      restrictPerm p (fun z => ¬ P z) (fun z => not_congr (hPp z)) x := by
    intro x
    apply Subtype.ext
    change Equiv.swap a b (p x.1) = p x.1
    have hpx_ne_a : p x.1 ≠ a := by
      intro h
      exact x.2 ((sameOrbit_apply_right p a x.1).mp (h ▸ sameOrbit_refl p a))
    have hpx_ne_b : p x.1 ≠ b := by
      intro h
      exact x.2 ((sameOrbit_apply_right p a x.1).mp (h ▸ hSame))
    exact Equiv.swap_apply_of_ne_of_ne hpx_ne_a hpx_ne_b
  have h_out_eq :
      numOrbits (restrictPerm q (fun z => ¬ P z) (fun z => not_congr (hPq z))) =
      numOrbits (restrictPerm p (fun z => ¬ P z) (fun z => not_congr (hPp z))) := by
    have hperm_eq :
        restrictPerm q (fun z => ¬ P z) (fun z => not_congr (hPq z)) =
        restrictPerm p (fun z => ¬ P z) (fun z => not_congr (hPp z)) := by
      ext x
      exact congrArg Subtype.val (hq_eq_p_out x)
    rw [hperm_eq]
  -- Inside `P`, `p` has 1 orbit and `q` has 2 orbits!
  have h_in_p : numOrbits (restrictPerm p P hPp) = 1 := by
    let p1 := restrictPerm p P hPp
    have : Unique (Quot (SameOrbit p1)) :=
      { default := Quot.mk _ ⟨a, sameOrbit_refl p a⟩
        uniq := by
          intro c
          refine Quot.inductionOn c ?_
          intro x
          exact Quot.sound ((sameOrbit_restrictPerm_iff p P hPp x ⟨a, sameOrbit_refl p a⟩).mpr
            (sameOrbit_symm p x.2)) }
    exact Nat.card_unique
  have h_in_q : numOrbits (restrictPerm q P hPq) = 2 := by
    let q1 := restrictPerm q P hPq
    have hcov : ∀ x : {z : α // P z}, SameOrbit q a x.1 ∨ SameOrbit q b x.1 := by
      intro x
      rcases (sameOrbit_iff_exists_lt_orbitLen p a x.1).mp x.2 with ⟨m, hm, hmeq⟩
      by_cases hlt : m < k1
      · exact Or.inl ((hqa_orb x.1).mpr ⟨m, hlt, hmeq⟩)
      · right
        apply (hqb_orb x.1).mpr
        refine ⟨m - k1, by omega, ?_⟩
        rw [← hk1_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hmeq]
    let eqv : Quot (SameOrbit q1) ≃ Bool :=
      { toFun := Quot.lift
          (fun x => if SameOrbit q a x.1 then true else false)
          (by
            intro x y hxy
            have hqxy : SameOrbit q x.1 y.1 := (sameOrbit_restrictPerm_iff q P hPq x y).mp hxy
            have hiff : SameOrbit q a x.1 ↔ SameOrbit q a y.1 :=
              ⟨fun h => sameOrbit_trans q h hqxy,
               fun h => sameOrbit_trans q h (sameOrbit_symm q hqxy)⟩
            simp [hiff])
        invFun := fun flag =>
          if flag then Quot.mk _ ⟨a, sameOrbit_refl p a⟩ else Quot.mk _ ⟨b, hSame⟩
        left_inv := by
          intro c
          refine Quot.inductionOn c ?_
          intro x
          by_cases ha : SameOrbit q a x.1
          · simp only [ha, ↓reduceIte]
            exact Quot.sound ((sameOrbit_restrictPerm_iff q P hPq ⟨a, sameOrbit_refl p a⟩ x).mpr ha)
          · simp only [ha, ↓reduceIte]
            have hb : SameOrbit q b x.1 := (hcov x).resolve_left ha
            exact Quot.sound ((sameOrbit_restrictPerm_iff q P hPq ⟨b, hSame⟩ x).mpr hb)
        right_inv := by
          intro flag
          cases flag
          · simp [hq_not_same]
          · simp [sameOrbit_refl] }
    rw [numOrbits, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [numOrbits_split q P hPq, numOrbits_split p P hPp, h_in_q, h_in_p, h_out_eq]
  omega

/-- Multiplying by `Equiv.swap a b` on the left merges the orbits of `a` and `b`
    when they lie in different `p`-orbits. -/
theorem numOrbits_swap_mul_diff {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hDiff : ¬ SameOrbit p a b) :
    numOrbits (Equiv.swap a b * p) + 1 = numOrbits p := by
  have hne : a ≠ b := fun h => hDiff (h ▸ sameOrbit_refl p a)
  let q : Equiv.Perm α := Equiv.swap a b * p
  have hp_eq : p = Equiv.swap a b * q := by
    simp [q, ← mul_assoc]
  -- Show `SameOrbit q a b`!
  let m := orbitLen p a
  have hm_pos : 0 < m := orbitLen_pos p a
  have hq_pow : ∀ i < m, (q ^ i) a = (p ^ i) a := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      change Equiv.swap a b (p ((p ^ i) a)) = (p ^ (i + 1)) a
      have hnext : p ((p ^ i) a) = (p ^ (i + 1)) a := by rw [pow_succ']; rfl
      rw [hnext]
      have hne_a : (p ^ (i + 1)) a ≠ a := pow_ne_self_of_lt_orbitLen p a (by omega) hi
      have hne_b : (p ^ (i + 1)) a ≠ b := fun h => hDiff ⟨i + 1, h⟩
      exact Equiv.swap_apply_of_ne_of_ne hne_a hne_b
  have hq_same : SameOrbit q a b := by
    refine ⟨m, ?_⟩
    have hm1 : m = (m - 1) + 1 := by omega
    rw [hm1, pow_succ', Equiv.Perm.mul_apply, hq_pow (m - 1) (by omega)]
    change Equiv.swap a b (p ((p ^ (m - 1)) a)) = b
    have hnext : p ((p ^ (m - 1)) a) = (p ^ m) a := by
      rw [hm1, pow_succ']; rfl
    rw [hnext, pow_orbitLen_eq_self, Equiv.swap_apply_left]
  have hsplit := numOrbits_swap_mul_same q hne hq_same
  rw [← hp_eq] at hsplit
  dsimp only [q] at hsplit
  omega

theorem numOrbits_mul_swap_same {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hne : a ≠ b) (hSame : SameOrbit p a b) :
    numOrbits (p * Equiv.swap a b) = numOrbits p + 1 := by
  have hconj : p * Equiv.swap a b = p * (Equiv.swap a b * p) * p⁻¹ := by
    group
  rw [hconj, numOrbits_conj]
  exact numOrbits_swap_mul_same p hne hSame

theorem numOrbits_mul_swap_diff {α : Type} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hDiff : ¬ SameOrbit p a b) :
    numOrbits (p * Equiv.swap a b) + 1 = numOrbits p := by
  have hconj : p * Equiv.swap a b = p * (Equiv.swap a b * p) * p⁻¹ := by
    group
  rw [hconj, numOrbits_conj]
  exact numOrbits_swap_mul_diff p hDiff

/-- Detach `x` from its cycle in `p`: fixes `x` and bypasses `x` on `{y // y ≠ x}`. -/
def detach {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) : Equiv.Perm α :=
  p * Equiv.swap x (p⁻¹ x)

lemma detach_self {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) :
    detach x p x = x := by
  simp [detach]

lemma detach_of_ne {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) {y : α} (hy : y ≠ x) :
    detach x p y = if p y = x then p x else p y := by
  simp only [detach, Equiv.Perm.mul_apply]
  by_cases hpy : p y = x
  · have hyinv : y = p⁻¹ x := by rw [← hpy, perm_inv_apply]
    simp only [hpy, ↓reduceIte]
    rw [hyinv, Equiv.swap_apply_right]
  · have hyinv : y ≠ p⁻¹ x := fun h => hpy (by rw [h, perm_apply_inv])
    simp only [hpy, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hy hyinv]

lemma detach_inv {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) :
    (detach x p)⁻¹ = Equiv.swap x (p⁻¹ x) * p⁻¹ := by
  simp [detach, mul_inv_rev]

/-- Bypass a single element `x` in a permutation `p`, yielding a permutation on `{y // y ≠ x}`. -/
def bypass {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) :
    Equiv.Perm {y : α // y ≠ x} :=
  restrictPerm (detach x p) (fun y => y ≠ x) (by
    intro y
    constructor
    · intro h heq
      rw [heq] at h
      exact h (detach_self x p)
    · intro h heq
      have hinj := (detach x p).injective (heq.trans (detach_self x p).symm)
      exact h hinj)

lemma bypass_apply_val {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α)
    (y : {y : α // y ≠ x}) :
    (bypass x p y).1 = if p y.1 = x then p x else p y.1 :=
  detach_of_ne x p y.2

lemma bypass_inv {α : Type} [DecidableEq α] (x : α) (p : Equiv.Perm α) :
    (bypass x p)⁻¹ = bypass x p⁻¹ := by
  apply Equiv.ext
  intro y
  apply (bypass x p).injective
  rw [perm_apply_inv]
  apply Subtype.ext
  rw [bypass_apply_val, bypass_apply_val]
  by_cases h : p⁻¹ y.1 = x
  · simp only [h, ↓reduceIte]
    have hy : y.1 = p x := (perm_apply_inv p y.1).symm.trans (congrArg p h)
    have hpx : p (p⁻¹ x) = x := perm_apply_inv p x
    simp only [hpx, ↓reduceIte, hy]
  · simp only [h, ↓reduceIte]
    have hpy : p (p⁻¹ y.1) = y.1 := perm_apply_inv p y.1
    simp only [hpy, y.2, ↓reduceIte]

lemma numOrbits_bypass_add_one {α : Type} [Fintype α] [DecidableEq α]
    (x : α) (p : Equiv.Perm α) :
    numOrbits (bypass x p) + 1 = numOrbits (detach x p) := by
  have hP : ∀ y, (y ≠ x) ↔ (detach x p y ≠ x) := by
    intro y
    constructor
    · intro h heq
      exact h ((detach x p).injective (heq.trans (detach_self x p).symm))
    · intro h heq
      rw [heq] at h
      exact h (detach_self x p)
  have hsplit := numOrbits_split (detach x p) (fun y => y ≠ x) (fun y => (hP y).symm)
  have hone : numOrbits (restrictPerm (detach x p) (fun y => ¬ y ≠ x)
      (fun y => not_congr (hP y).symm)) = 1 := by
    let q2 := restrictPerm (detach x p) (fun y => ¬ y ≠ x) (fun y => not_congr (hP y).symm)
    have : Unique (Quot (SameOrbit q2)) :=
      { default := Quot.mk _ ⟨x, not_not.mpr rfl⟩
        uniq := by
          intro c
          refine Quot.inductionOn c ?_
          intro y
          have hy : y.1 = x := not_not.mp y.2
          have : y = ⟨x, not_not.mpr rfl⟩ := Subtype.ext hy
          rw [this] }
    exact Nat.card_unique
  rw [hsplit, hone]
  rfl

lemma numOrbits_bypass_of_fixed {α : Type} [Fintype α] [DecidableEq α]
    (x : α) (p : Equiv.Perm α) (hfix : p x = x) :
    numOrbits (bypass x p) + 1 = numOrbits p := by
  have hdet : detach x p = p := by
    have hinv : p⁻¹ x = x := by
      apply p.injective
      rw [perm_apply_inv, hfix]
    apply Equiv.ext
    intro y
    simp [detach, hinv]
  have h1 := numOrbits_bypass_add_one x p
  rw [hdet] at h1
  exact h1

lemma numOrbits_bypass_of_ne {α : Type} [Fintype α] [DecidableEq α]
    (x : α) (p : Equiv.Perm α) (hne : p x ≠ x) :
    numOrbits (bypass x p) = numOrbits p := by
  have hne_inv : x ≠ p⁻¹ x := by
    intro h
    apply hne
    conv_lhs => rw [h]
    exact perm_apply_inv p x
  have hSame : SameOrbit p x (p⁻¹ x) :=
    (sameOrbit_inv_apply_right p x x).mpr (sameOrbit_refl p x)
  have h1 := numOrbits_bypass_add_one x p
  have h2 : numOrbits (detach x p) = numOrbits p + 1 :=
    numOrbits_mul_swap_same p hne_inv hSame
  omega

lemma sameOrbit_bypass_iff {α : Type} [Fintype α] [DecidableEq α]
    (x : α) (p : Equiv.Perm α) (y z : {y : α // y ≠ x}) :
    SameOrbit (bypass x p) y z ↔ SameOrbit p y.1 z.1 := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact sameOrbit_refl p y.1
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply sameOrbit_trans p ih
      rw [bypass_apply_val]
      split_ifs with h
      · have h1 : SameOrbit p ((bypass x p ^ k) y).1 x := ⟨1, h⟩
        exact sameOrbit_trans p h1 ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
  · rintro ⟨k, hk⟩
    induction k using Nat.strong_induction_on generalizing y with
    | ind k ih =>
      cases k with
      | zero =>
        have : y = z := Subtype.ext hk
        subst this
        exact sameOrbit_refl _ _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hk
        by_cases hpy : p y.1 = x
        · cases k with
          | zero =>
            simp only [pow_zero, Equiv.Perm.one_apply] at hk
            exact (z.2 (hk.symm.trans hpy)).elim
          | succ k' =>
            rw [pow_succ, Equiv.Perm.mul_apply] at hk
            have hstep : (bypass x p y).1 = p (p y.1) := by
              simp only [bypass_apply_val, hpy, ↓reduceIte]
            have hrec := ih k' (by omega) (bypass x p y) (by rw [hstep]; exact hk)
            exact sameOrbit_trans (bypass x p) ⟨1, rfl⟩ hrec
        · have hstep : (bypass x p y).1 = p y.1 := by
            simp only [bypass_apply_val, hpy, ↓reduceIte]
          have hrec := ih k (by omega) (bypass x p y) (by rw [hstep]; exact hk)
          exact sameOrbit_trans (bypass x p) ⟨1, rfl⟩ hrec

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
