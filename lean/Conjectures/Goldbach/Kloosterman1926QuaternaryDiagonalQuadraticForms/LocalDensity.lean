import Mathlib

namespace KloostermanQuaternary

open scoped BigOperators

private theorem exists_mul_modEq {p : ℕ} [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (b : ℤ) : ∃ t : ℤ, Int.ModEq p (a * t) b := by
  have ha' : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  let t : ZMod p := (a : ZMod p)⁻¹ * (b : ZMod p)
  refine ⟨ZMod.cast t, (ZMod.intCast_eq_intCast_iff _ _ p).mp ?_⟩
  rw [Int.cast_mul, ZMod.intCast_zmod_cast]
  dsimp only [t]
  rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul]

private theorem add_power_modEq {p x t : ℤ} (k : ℕ) :
    Int.ModEq p (x + p ^ (k + 1) * t) x := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(p ^ k * t), ?_⟩
  rw [pow_succ]
  ring

private theorem not_dvd_mul_of_modEq {p a x y : ℤ} (hxy : Int.ModEq p x y)
    (ha : ¬ p ∣ a * y) : ¬ p ∣ a * x :=
  fun h => ha <| Int.modEq_zero_iff_dvd.mp <| (hxy.mul_left a).symm.trans h.modEq_zero_int

private theorem exists_odd_prime_lift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a R x : ℤ} (ha : ¬ (p : ℤ) ∣ a * x) (h : Int.ModEq p (a * x ^ 2) R) (k : ℕ) :
    ∃ y : ℤ, Int.ModEq ((p : ℤ) ^ (k + 1)) (a * y ^ 2) R ∧ Int.ModEq p y x := by
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  induction k with
  | zero => exact ⟨x, by simpa using h, Int.ModEq.refl x⟩
  | succ k ih =>
      obtain ⟨y, hy, hyx⟩ := ih
      have hay := not_dvd_mul_of_modEq hyx ha
      have hcoef : ¬ (p : ℤ) ∣ 2 * a * y := by
        rw [mul_assoc, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, Int.cast_two]
        exact mul_ne_zero hp2 (fun heq => hay ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heq))
      obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp hy
      obtain ⟨t, ht⟩ := exists_mul_modEq hcoef r
      obtain ⟨s, hs⟩ := Int.modEq_iff_add_fac.mp ht
      refine ⟨y + (p : ℤ) ^ (k + 1) * t, ?_, (add_power_modEq k).trans hyx⟩
      apply Int.modEq_iff_dvd.mpr
      refine ⟨s - a * (p : ℤ) ^ k * t ^ 2, ?_⟩
      rw [hr, hs]
      simp only [pow_add, pow_one]
      ring

private theorem exists_two_prime_lift {a R x : ℤ} (ha : ¬ (2 : ℤ) ∣ a * x)
    (h : Int.ModEq 8 (a * x ^ 2) R) (k : ℕ) :
    ∃ y : ℤ, Int.ModEq ((2 : ℤ) ^ (k + 3)) (a * y ^ 2) R ∧ Int.ModEq 2 y x := by
  induction k with
  | zero => exact ⟨x, by norm_num; exact h, Int.ModEq.refl x⟩
  | succ k ih =>
      obtain ⟨y, hy, hyx⟩ := ih
      have hay := not_dvd_mul_of_modEq hyx ha
      obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp hy
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨t, ht⟩ := exists_mul_modEq (p := 2) hay r
      obtain ⟨s, hs⟩ := Int.modEq_iff_add_fac.mp ht
      refine ⟨y + 2 ^ (k + 2) * t, ?_, (add_power_modEq (k + 1)).trans hyx⟩
      apply Int.modEq_iff_dvd.mpr
      refine ⟨s - a * 2 ^ k * t ^ 2, ?_⟩
      have hexp : k.succ + 3 = k + 3 + 1 := by omega
      rw [hr, hs, hexp]
      norm_num [pow_add]
      ring

private abbrev LocalSolution (a : Fin 4 → ℤ) (N : ℤ) (m : ℕ) :=
  {v : Fin 4 → ZMod m // ∑ j, (a j : ZMod m) * v j ^ 2 = (N : ZMod m)}

def localSolutionCount (a : Fin 4 → ℤ) (N : ℤ) (m : ℕ) [NeZero m] : ℕ :=
  Fintype.card (LocalSolution a N m)

private theorem count_of_coordinate_lifts (a : Fin 4 → ℤ) (N : ℤ) (B M m : ℕ)
    [NeZero B] [NeZero m] (hm : m = B * M) (i : Fin 4) (x : Fin 4 → ℤ)
    (P : (Fin 4 → ZMod m) → Prop) [DecidablePred P]
    (hlift : ∀ y : Fin 4 → ℤ, (∀ j, j ≠ i → Int.ModEq B (y j) (x j)) →
      ∃ z : ℤ, Int.ModEq m (∑ j, a j * Function.update y i z j ^ 2) N ∧
        P (fun j => (Function.update y i z j : ZMod m))) :
    M ^ 3 ≤ Fintype.card {v : LocalSolution a N m // P v.val} := by
  let V := {j : Fin 4 // j ≠ i} → Fin M
  let rep (v : V) (j : Fin 4) : ℕ :=
    ((x j : ZMod B)).val + B * (if hj : j ≠ i then (v ⟨j, hj⟩).val else 0)
  have hrep (v : V) (j : Fin 4) (hj : j ≠ i) : rep v j < m := by
    simp only [hm, rep, dite_eq_left hj]
    calc
      _ < B + B * (v ⟨j, hj⟩).val :=
        Nat.add_lt_add_right (ZMod.val_lt _) _
      _ = B * ((v ⟨j, hj⟩).val + 1) := by ring
      _ ≤ B * M := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (v ⟨j, hj⟩).isLt)
  have hrel (v : V) (j : Fin 4) (hj : j ≠ i) : Int.ModEq B (rep v j : ℤ) (x j) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp [rep, hj]
  have hsol (v : V) :
      ∃ z : ℤ, Int.ModEq m
        (∑ j, a j * Function.update (fun j => (rep v j : ℤ)) i z j ^ 2) N ∧
          P (fun j => (Function.update (fun j => (rep v j : ℤ)) i z j : ZMod m)) :=
    hlift (fun j => (rep v j : ℤ)) (hrel v)
  choose root hroot using hsol
  let f (v : V) : {w : LocalSolution a N m // P w.val} :=
    ⟨⟨fun j => (Function.update (fun j => (rep v j : ℤ)) i (root v) j : ZMod m), by
      have hh := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hroot v).1
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hh⟩, (hroot v).2⟩
  have hf : Function.Injective f := by
    intro v w hvw
    funext j
    apply Fin.ext
    have hj := congrArg (fun u => u.val.val j.val) hvw
    change (Function.update (fun j => (rep v j : ℤ)) i (root v) j.val : ZMod m) =
      (Function.update (fun j => (rep w j : ℤ)) i (root w) j.val : ZMod m) at hj
    simp only [Function.update_of_ne j.property, Int.cast_natCast] at hj
    have hh := congrArg ZMod.val hj
    rw [ZMod.val_cast_of_lt (hrep v j.val j.property),
      ZMod.val_cast_of_lt (hrep w j.val j.property)] at hh
    change rep v j.val = rep w j.val at hh
    simp only [rep, dite_eq_left j.property] at hh
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne B))
      (Nat.add_left_cancel hh)
  have hcard : Fintype.card {j : Fin 4 // j ≠ i} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simpa only [V, Fintype.card_fun, Fintype.card_fin, hcard] using
    Fintype.card_le_of_injective f hf

private theorem coordinate_sum_update {a : Fin 4 → ℤ} (y : Fin 4 → ℤ) (i : Fin 4) (z : ℤ) :
    (∑ j, a j * Function.update y i z j ^ 2) =
      (∑ j ∈ Finset.univ.erase i, a j * y j ^ 2) + a i * z ^ 2 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private theorem count_of_square_lifts (a : Fin 4 → ℤ) (N : ℤ) (p : ℤ) (B M m : ℕ)
    [NeZero B] [NeZero m] (hm : m = B * M) (hpB : p ∣ (B : ℤ))
    (hpN : ¬ p ∣ N) {x : Fin 4 → ℤ} (hx : Int.ModEq B (∑ j, a j * x j ^ 2) N)
    (hlift : ∀ A R X : ℤ, (¬ p ∣ A * X) → Int.ModEq B (A * X ^ 2) R →
      ∃ Y : ℤ, Int.ModEq m (A * Y ^ 2) R) :
    M ^ 3 ≤ localSolutionCount a N m := by
  have hi : ∃ i : Fin 4, ¬ p ∣ a i * x i := by
    by_contra! hd
    have hall : p ∣ ∑ j, a j * x j ^ 2 := by
      apply Finset.dvd_sum
      intro j _
      simpa only [pow_two, ← mul_assoc] using dvd_mul_of_dvd_left (hd j) (x j)
    exact hpN (Int.modEq_zero_iff_dvd.mp ((hx.of_dvd hpB).symm.trans hall.modEq_zero_int))
  obtain ⟨i, hi⟩ := hi
  refine (count_of_coordinate_lifts a N B M m hm i x (fun _ => True) ?_).trans
    (Fintype.card_subtype_le _)
  intro y hy
  let Rx := ∑ j ∈ Finset.univ.erase i, a j * x j ^ 2
  let Ry := ∑ j ∈ Finset.univ.erase i, a j * y j ^ 2
  have htail : Int.ModEq B Rx Ry :=
    Int.ModEq.sum fun j hj => ((hy j (Finset.mem_erase.mp hj).1).symm.pow 2).mul_left (a j)
  have hsplit : (∑ j, a j * x j ^ 2) = Rx + a i * x i ^ 2 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hbase : Int.ModEq B (a i * x i ^ 2) (N - Ry) := by
    have h' := hx
    rw [hsplit] at h'
    convert h'.sub htail using 1
    ring
  obtain ⟨z, hz⟩ := hlift (a i) (N - Ry) (x i) hi hbase
  refine ⟨z, ?_, trivial⟩
  rw [coordinate_sum_update]
  convert hz.add_left Ry using 1
  ring

theorem localSolutionCount_odd_prime_lower (a : Fin 4 → ℤ) (N : ℤ) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hpN : ¬ (p : ℤ) ∣ N) {x : Fin 4 → ℤ}
    (hx : Int.ModEq p (∑ j, a j * x j ^ 2) N) (k : ℕ) :
    (p ^ k) ^ 3 ≤ localSolutionCount a N (p ^ (k + 1)) := by
  apply count_of_square_lifts a N (p : ℤ) p (p ^ k) (p ^ (k + 1))
    (pow_succ' _ _) (dvd_refl _) hpN hx
  intro A R X hX h
  obtain ⟨Y, hY, _⟩ := exists_odd_prime_lift hp hX h k
  exact ⟨Y, by simpa only [Nat.cast_pow] using hY⟩

theorem localSolutionCount_two_lower (a : Fin 4 → ℤ) (N : ℤ)
    (hN : ¬ (2 : ℤ) ∣ N) {x : Fin 4 → ℤ}
    (hx : Int.ModEq 8 (∑ j, a j * x j ^ 2) N) (k : ℕ) :
    (2 ^ k) ^ 3 ≤ localSolutionCount a N (2 ^ (k + 3)) := by
  apply count_of_square_lifts a N 2 8 (2 ^ k) (2 ^ (k + 3))
    (by rw [pow_add, mul_comm]; rfl) (by norm_num) hN hx
  intro A R X hX h
  obtain ⟨Y, hY, _⟩ := exists_two_prime_lift hX h k
  exact ⟨Y, by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hY⟩

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem card_sqrt_fiber (hF : ringChar F ≠ 2) (d : F) :
    (Fintype.card {y : F // y ^ 2 = d} : ℤ) = quadraticChar F d + 1 := by
  rw [Fintype.card_subtype]
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hF d

private def sqSubEquiv (h₂ : (2 : F) ≠ 0) {d : F} (hd : d ≠ 0) :
    {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} ≃ {u : F // u ≠ 0} where
  toFun v := ⟨v.1.1 - v.1.2, by
    intro he
    have h := v.property
    rw [sub_eq_zero.mp he, sub_self] at h
    exact hd h.symm⟩
  invFun u := ⟨((d / u.val + u.val) / 2, (d / u.val - u.val) / 2), by
    field_simp [h₂, u.property]
    ring⟩
  left_inv v := by
    have hu : v.1.1 - v.1.2 ≠ 0 := by
      intro he
      have h := v.property
      rw [sub_eq_zero.mp he, sub_self] at h
      exact hd h.symm
    have hv : d / (v.1.1 - v.1.2) = v.1.1 + v.1.2 := by
      apply (div_eq_iff hu).mpr
      linear_combination -v.property
    apply Subtype.ext
    change ((d / (v.1.1 - v.1.2) + (v.1.1 - v.1.2)) / 2,
      (d / (v.1.1 - v.1.2) - (v.1.1 - v.1.2)) / 2) = v.1
    rw [hv]
    apply Prod.ext <;> dsimp <;> field_simp [h₂] <;> ring
  right_inv u := by
    apply Subtype.ext
    change (d / u.val + u.val) / 2 - (d / u.val - u.val) / 2 = u.val
    field_simp [h₂, u.property]
    ring

private theorem sum_quadraticChar_sq_sub (hF : ringChar F ≠ 2) (d : F) :
    ∑ x : F, quadraticChar F (x ^ 2 - d) =
      if d = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hd : d = 0
  · subst d
    simp only [sub_zero, ite_true]
    have hh : (Finset.univ.filter fun x : F => ¬x = 0).card = Fintype.card F - 1 := by
      rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    calc
      _ = ∑ x : F, if x ≠ 0 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx, quadraticChar_sq_one' hx]
      _ = (Fintype.card F : ℤ) - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, hh, Nat.cast_sub Fintype.card_pos]
        norm_num
  · have h₂ : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have hcard : (Fintype.card {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} : ℤ) =
        (Fintype.card F : ℤ) - 1 := by
      rw [Fintype.card_congr (sqSubEquiv h₂ hd), Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      rw [Nat.cast_sub Fintype.card_pos]
      norm_num
    have hsum : (Fintype.card {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} : ℤ) =
        ∑ x : F, (quadraticChar F (x ^ 2 - d) + 1) := by
      let e : {v : F × F // v.1 ^ 2 - v.2 ^ 2 = d} ≃
          Σ x : F, {y : F // y ^ 2 = x ^ 2 - d} :=
        (Equiv.subtypeProdEquivSigmaSubtype fun x y : F => x ^ 2 - y ^ 2 = d).trans
          (Equiv.sigmaCongrRight fun _ =>
            Equiv.subtypeEquivRight (fun _ => by
              constructor <;> intro h <;> linear_combination -h))
      rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ => card_sqrt_fiber hF _
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
    rw [ite_eq_right hd]
    linarith

private def binaryValue (a b : F) (v : F × F) : F := a * v.1 ^ 2 + b * v.2 ^ 2

private def binaryCount (a b d : F) : ℤ :=
  Fintype.card {v : F × F // binaryValue a b v = d}

private theorem binary_count_formula (hF : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (d : F) :
    binaryCount a b d = (Fintype.card F : ℤ) +
      quadraticChar F (-(a * b)) * ((if d = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  let e : {v : F × F // binaryValue a b v = d} ≃
      Σ x : F, {y : F // y ^ 2 = (d - a * x ^ 2) / b} :=
    (Equiv.subtypeProdEquivSigmaSubtype fun x y => binaryValue a b (x, y) = d).trans
      (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ => by
        rw [eq_div_iff hb, mul_comm _ b, eq_sub_iff_add_eq, add_comm]
        rfl)
  unfold binaryCount
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  have hchar : quadraticChar F (-a / b) = quadraticChar F (-(a * b)) := by
    have h : (-a / b) * b ^ 2 = -(a * b) := by field_simp [hb]
    rw [← h, map_mul, quadraticChar_sq_one' hb, mul_one]
  have hterm (x : F) : (d - a * x ^ 2) / b = (-a / b) * (x ^ 2 - d / a) := by
    field_simp [ha, hb]
    ring
  simp_rw [card_sqrt_fiber hF, hterm, map_mul, hchar]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_quadraticChar_sq_sub hF, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ]
  rw [show (if d / a = 0 then (Fintype.card F : ℤ) - 1 else -1) =
      (if d = 0 then (Fintype.card F : ℤ) else 0) - 1 by
    by_cases ht : d = 0 <;> simp [ha, ht]]
  exact add_comm _ _

theorem binary_quadratic_represents_nonzero (hF : ringChar F ≠ 2) {a b d : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    ∃ x y : F, a * x ^ 2 + b * y ^ 2 = d := by
  have hc : 1 < Fintype.card F := Fintype.one_lt_card
  have hs : 0 < binaryCount a b d := by
    rw [binary_count_formula hF ha hb, ite_eq_right hd]
    rcases quadraticChar_dichotomy (F := F) (neg_ne_zero.mpr (mul_ne_zero ha hb)) with h | h
    · simp only [h]
      exact_mod_cast (show 0 < (Fintype.card F : ℤ) - 1 by exact sub_pos.mpr (by exact_mod_cast hc))
    · rw [h]
      positivity
  have ht : 0 < Fintype.card {v : F × F // binaryValue a b v = d} := by
    unfold binaryCount at hs
    exact_mod_cast hs
  obtain ⟨⟨⟨x, y⟩, hxy⟩⟩ := Fintype.card_pos_iff.mp ht
  exact ⟨x, y, hxy⟩

private def quadConvolutionEquiv (a b c d t : F) :
    {z : (F × F) × (F × F) // binaryValue a b z.1 + binaryValue c d z.2 = t} ≃
      Σ s : F, {x : F × F // binaryValue a b x = s} ×
        {y : F × F // binaryValue c d y = t - s} where
  toFun z := ⟨binaryValue a b z.1.1, ⟨z.1.1, rfl⟩, ⟨z.1.2, by
    have h := z.property
    linear_combination h⟩⟩
  invFun u := ⟨(u.2.1.val, u.2.2.val), by
    change binaryValue a b u.2.1.val + binaryValue c d u.2.2.val = t
    rw [u.2.1.property, u.2.2.property]
    ring⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s, ⟨x, hx⟩, y⟩
    cases hx
    rfl

private def fourPairEquiv : (Fin 4 → F) ≃ (F × F) × (F × F) where
  toFun x := ((x 0, x 1), (x 2, x 3))
  invFun x := ![x.1.1, x.1.2, x.2.1, x.2.2]
  left_inv x := by
    funext j
    fin_cases j <;> rfl
  right_inv _ := rfl

theorem finiteField_quaternary_count (hF : ringChar F ≠ 2) {A : Fin 4 → F}
    (hA : ∀ i, A i ≠ 0) (t : F) :
    (Fintype.card {x : Fin 4 → F // ∑ i, A i * x i ^ 2 = t} : ℤ) =
      (Fintype.card F : ℤ) ^ 3 + (Fintype.card F : ℤ) *
        quadraticChar F (∏ i, A i) * ((if t = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  let a := A 0
  let b := A 1
  let c := A 2
  let d := A 3
  let e : {x : Fin 4 → F // ∑ i, A i * x i ^ 2 = t} ≃
      {z : (F × F) × (F × F) // binaryValue a b z.1 + binaryValue c d z.2 = t} :=
    Equiv.subtypeEquiv fourPairEquiv fun x => by
      simp only [Fin.sum_univ_four, fourPairEquiv, binaryValue, a, b, c, d]
      rw [add_assoc (A 0 * x 0 ^ 2 + A 1 * x 1 ^ 2)]
      rfl
  rw [Fintype.card_congr (e.trans (quadConvolutionEquiv a b c d t)), Fintype.card_sigma,
    Nat.cast_sum]
  simp only [Fintype.card_prod, Nat.cast_mul]
  change (∑ s : F, binaryCount a b s * binaryCount c d (t - s)) = _
  let q : ℤ := Fintype.card F
  let u := quadraticChar F (-(a * b))
  let v := quadraticChar F (-(c * d))
  let f (s : F) : ℤ := if s = 0 then q else 0
  let g (s : F) : ℤ := if t - s = 0 then q else 0
  have hf : ∑ s : F, f s = q := by simp [f]
  have hg : ∑ s : F, g s = q := by simp [g, sub_eq_zero]
  have hfg : ∑ s : F, f s * g s = q * (if t = 0 then q else 0) := by
    calc
      _ = ∑ s : F, if s = 0 then q * g s else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : s = 0 <;> simp [f, hs]
      _ = _ := by rw [Finset.sum_ite_eq']; simp [g]
  have huv : u * v = quadraticChar F (∏ i, A i) := by
    simp only [u, v, ← map_mul, Fin.prod_univ_four, a, b, c, d]
    congr 1
    ring
  calc
    _ = ∑ s : F, ((q - u) * (q - v) + u * (q - v) * f s +
        v * (q - u) * g s + u * v * (f s * g s)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [binary_count_formula hF (hA 0) (hA 1), binary_count_formula hF (hA 2) (hA 3)]
      change (q + u * (f s - 1)) * (q + v * (g s - 1)) = _
      ring
    _ = q * ((q - u) * (q - v)) + u * (q - v) * q + v * (q - u) * q +
        u * v * (q * (if t = 0 then q else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg, hfg,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
    _ = _ := by
      change _ = q ^ 3 + q * quadraticChar F (∏ i, A i) * ((if t = 0 then q else 0) - 1)
      rw [← huv]
      ring

end FiniteField

private theorem odd_prime_power_binary_represents_unit {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b d : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) (hd : ¬ (p : ℤ) ∣ d)
    (k : ℕ) :
    ∃ x y : ZMod (p ^ (k + 1)),
      (a : ZMod (p ^ (k + 1))) * x ^ 2 + (b : ZMod (p ^ (k + 1))) * y ^ 2 =
        (d : ZMod (p ^ (k + 1))) := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp
  have ha' := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hb' := fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  have hd' := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
  obtain ⟨u, v, huv⟩ := binary_quadratic_represents_nonzero hF ha' hb' hd'
  let x : ℤ := ZMod.cast u
  let y : ℤ := ZMod.cast v
  have h0 : Int.ModEq p (a * x ^ 2 + b * y ^ 2) d := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simpa [x, y] using huv
  suffices h : ∃ X Y : ℤ, Int.ModEq ((p : ℤ) ^ (k + 1)) (a * X ^ 2 + b * Y ^ 2) d by
    obtain ⟨X, Y, hXY⟩ := h
    refine ⟨X, Y, ?_⟩
    have hf := (ZMod.intCast_eq_intCast_iff _ _ (p ^ (k + 1))).mpr
      (by simpa only [Nat.cast_pow] using hXY)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow] using hf
  by_cases hx : (p : ℤ) ∣ a * x
  · have hy : ¬ (p : ℤ) ∣ b * y := by
      intro hy
      have hxy : (p : ℤ) ∣ a * x ^ 2 + b * y ^ 2 := by
        simp only [pow_two, ← mul_assoc]
        exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
      exact hd (Int.modEq_zero_iff_dvd.mp (h0.symm.trans hxy.modEq_zero_int))
    have ht : Int.ModEq p (b * y ^ 2) (d - a * x ^ 2) := by
      convert h0.sub_right (a * x ^ 2) using 1
      ring
    obtain ⟨Y, hY, _⟩ := exists_odd_prime_lift hp hy ht k
    refine ⟨x, Y, ?_⟩
    convert hY.add_left (a * x ^ 2) using 1
    ring
  · have ht : Int.ModEq p (a * x ^ 2) (d - b * y ^ 2) := by
      convert h0.sub_right (b * y ^ 2) using 1
      ring
    obtain ⟨X, hX, _⟩ := exists_odd_prime_lift hp hx ht k
    refine ⟨X, y, ?_⟩
    convert hX.add_right (b * y ^ 2) using 1
    ring

theorem binary_odd_modulus_represents_int_unit (q : ℕ) (hq : Odd q) {a b d : ℤ}
    (ha : q.Coprime a.natAbs) (hb : q.Coprime b.natAbs) (hd : q.Coprime d.natAbs) :
    ∃ x y : ZMod q, (a : ZMod q) * x ^ 2 + (b : ZMod q) * y ^ 2 = (d : ZMod q) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hq
  | one => exact ⟨0, 0, Subsingleton.elim _ _⟩
  | prime_pow p n hp hn =>
      let : Fact p.Prime := ⟨hp⟩
      have hpn : p ∣ p ^ n := dvd_pow_self _ hn.ne'
      have hp2 : p ≠ 2 := hq.ne_two_of_dvd_nat hpn
      have hnd {s : ℤ} (hs : (p ^ n).Coprime s.natAbs) : ¬ (p : ℤ) ∣ s := by
        intro hs'
        exact (hp.coprime_iff_not_dvd.mp (hs.of_dvd_left hpn))
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hs'))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact odd_prime_power_binary_represents_unit hp2 (hnd ha) (hnd hb) (hnd hd) k
  | coprime m n _ _ hmn ihm ihn =>
      have hm : m ∣ m * n := dvd_mul_right _ _
      have hn : n ∣ m * n := dvd_mul_left _ _
      obtain ⟨xm, ym, hym⟩ := ihm (hq.of_dvd_nat hm) (ha.of_dvd_left hm)
        (hb.of_dvd_left hm) (hd.of_dvd_left hm)
      obtain ⟨xn, yn, hyn⟩ := ihn (hq.of_dvd_nat hn) (ha.of_dvd_left hn)
        (hb.of_dvd_left hn) (hd.of_dvd_left hn)
      let e := ZMod.chineseRemainder hmn
      refine ⟨e.symm (xm, xn), e.symm (ym, yn), e.injective ?_⟩
      simp only [map_add, map_mul, map_pow, map_intCast, RingEquiv.apply_symm_apply]
      exact Prod.ext hym hyn

theorem binary_odd_modulus_represents_unit {q : ℕ} (hq : Odd q) {a b d : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) (hd : IsUnit d) :
    ∃ x y : ZMod q, a * x ^ 2 + b * y ^ 2 = d := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  let : NeZero q := ⟨hq0⟩
  have hc {s : ZMod q} (hs : IsUnit s) : q.Coprime (s.val : ℤ).natAbs :=
    ((ZMod.isUnit_iff_coprime s.val q).mp (by simpa only [ZMod.natCast_zmod_val] using hs)).symm
  obtain ⟨x, y, hxy⟩ := binary_odd_modulus_represents_int_unit q hq (hc ha) (hc hb) (hc hd)
  exact ⟨x, y, by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hxy⟩

private def reduceSolution {a : Fin 4 → ℤ} {N : ℤ} {m p : ℕ} (hpm : p ∣ m)
    (u : LocalSolution a N m) : LocalSolution a N p := by
  let e := ZMod.castHom hpm (ZMod p)
  exact ⟨fun j => e (u.val j), by
    have hu := congrArg e u.property
    simpa only [map_sum, map_mul, map_pow, map_intCast] using hu⟩

private theorem count_of_nonsingular_root {a : Fin 4 → ℤ} {N : ℤ}
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ)
    (x : LocalSolution a N p) (i : Fin 4) (hi : (a i : ZMod p) * x.val i ≠ 0) :
    (p ^ k) ^ 3 ≤ Fintype.card {v : LocalSolution a N (p ^ (k + 1)) //
      reduceSolution (dvd_pow_self p (Nat.succ_ne_zero k)) v = x} := by
  let hpm := dvd_pow_self p (Nat.succ_ne_zero k)
  let e := ZMod.castHom hpm (ZMod p)
  let X (j : Fin 4) : ℤ := ZMod.cast (x.val j)
  have hX (j : Fin 4) : (X j : ZMod p) = x.val j := ZMod.intCast_zmod_cast _
  have hx : Int.ModEq p (∑ j, a j * X j ^ 2) N := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, hX] using x.property
  have ha : ¬ (p : ℤ) ∣ a i * X i := by
    intro ha
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
    exact hi (by simpa only [Int.cast_mul, hX] using h)
  let P (v : Fin 4 → ZMod (p ^ (k + 1))) : Prop := (fun j => e (v j)) = x.val
  let hD (v : Fin 4 → ZMod (p ^ (k + 1))) : Decidable (P v) := inferInstanceAs
    (Decidable ((fun j => e (v j)) = x.val))
  let : DecidablePred P := hD
  have hcount : (p ^ k) ^ 3 ≤ Fintype.card {v : LocalSolution a N (p ^ (k + 1)) // P v.val} := by
    apply count_of_coordinate_lifts a N p (p ^ k) (p ^ (k + 1)) (pow_succ' _ _) i X P
    intro y hy
    let Rx := ∑ j ∈ Finset.univ.erase i, a j * X j ^ 2
    let Ry := ∑ j ∈ Finset.univ.erase i, a j * y j ^ 2
    have htail : Int.ModEq p Rx Ry :=
      Int.ModEq.sum fun j hj => ((hy j (Finset.mem_erase.mp hj).1).symm.pow 2).mul_left (a j)
    have hsplit : (∑ j, a j * X j ^ 2) = Rx + a i * X i ^ 2 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hbase : Int.ModEq p (a i * X i ^ 2) (N - Ry) := by
      rw [hsplit] at hx
      convert hx.sub htail using 1
      ring
    obtain ⟨z, hz, hzi⟩ := exists_odd_prime_lift hp ha hbase k
    refine ⟨z, ?_, ?_⟩
    · rw [coordinate_sum_update, Nat.cast_pow]
      convert hz.add_left Ry using 1
      ring
    · funext j
      have hj : Int.ModEq p (Function.update y i z j) (X j) := by
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hzi
        · simpa only [Function.update_of_ne hji] using hy j hji
      change e (Function.update y i z j : ZMod (p ^ (k + 1))) = x.val j
      rw [map_intCast, ← hX j]
      exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr hj
  apply hcount.trans_eq
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight fun v => ?_
  change (reduceSolution hpm v).val = x.val ↔ reduceSolution hpm v = x
  exact Subtype.ext_iff.symm

private theorem count_of_nonsingular_roots (a : Fin 4 → ℤ) (N : ℤ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    Fintype.card {x : LocalSolution a N p // ∃ i, (a i : ZMod p) * x.val i ≠ 0} * (p ^ k) ^ 3 ≤
      localSolutionCount a N (p ^ (k + 1)) := by
  let W := {x : LocalSolution a N p // ∃ i, (a i : ZMod p) * x.val i ≠ 0}
  let red : LocalSolution a N (p ^ (k + 1)) → LocalSolution a N p :=
    reduceSolution (dvd_pow_self p (Nat.succ_ne_zero k))
  let U (x : W) := {v : LocalSolution a N (p ^ (k + 1)) // red v = x.val}
  let e (v : Σ x : W, U x) : LocalSolution a N (p ^ (k + 1)) := v.2.val
  have he : Function.Injective e := by
    rintro ⟨x, ⟨v, hv⟩⟩ ⟨y, ⟨w, hw⟩⟩ h
    change v = w at h
    subst w
    have hxy : x = y := Subtype.ext (hv.symm.trans hw)
    subst y
    rfl
  calc
    _ = ∑ _ : W, (p ^ k) ^ 3 := by
      change Fintype.card W * (p ^ k) ^ 3 = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    _ ≤ ∑ x : W, Fintype.card (U x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      obtain ⟨i, hi⟩ := x.property
      exact count_of_nonsingular_root hp k x.val i hi
    _ = Fintype.card (Σ x : W, U x) := by rw [Fintype.card_sigma]
    _ ≤ _ := Fintype.card_le_of_injective e he

theorem localSolutionCount_good_prime_lower (a : Fin 4 → ℤ) (N : ℤ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hA : ∀ j, (a j : ZMod p) ≠ 0) (k : ℕ) :
    (((p : ℤ) ^ k) ^ 3) *
      (if (N : ZMod p) = 0 then (p : ℤ) ^ 3 - (p : ℤ) ^ 2 + p - 1
        else (p : ℤ) ^ 3 - p) ≤ (localSolutionCount a N (p ^ (k + 1)) : ℤ) := by
  let S := LocalSolution a N p
  let W := {x : S // ∃ i, (a i : ZMod p) * x.val i ≠ 0}
  have hreg (x : S) : (∃ i, (a i : ZMod p) * x.val i ≠ 0) ↔ x.val ≠ 0 := by
    constructor
    · rintro ⟨i, hi⟩ h
      apply hi
      simp [h]
    · intro h
      by_contra! hn
      apply h
      funext i
      exact (mul_eq_zero.mp (hn i)).resolve_left (hA i)
  have hF : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp
  have hformula : (Fintype.card S : ℤ) = (p : ℤ) ^ 3 + (p : ℤ) *
      quadraticChar (ZMod p) (∏ i, (a i : ZMod p)) *
        ((if (N : ZMod p) = 0 then (p : ℤ) else 0) - 1) := by
    simpa only [ZMod.card] using finiteField_quaternary_count hF hA (N : ZMod p)
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hprod : (∏ i, (a i : ZMod p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hA i
  have hchar := quadraticChar_dichotomy hprod
  have hlower : (if (N : ZMod p) = 0 then (p : ℤ) ^ 3 - (p : ℤ) ^ 2 + p - 1
      else (p : ℤ) ^ 3 - p) ≤ (Fintype.card W : ℤ) := by
    by_cases ht : (N : ZMod p) = 0
    · let zero : S := ⟨0, by simp [ht]⟩
      have hcard : Fintype.card W = Fintype.card S - 1 := by
        let e : W ≃ {x : S // ¬ x = zero} := Equiv.subtypeEquivRight fun x => by
          rw [hreg]
          change x.val ≠ zero.val ↔ x ≠ zero
          exact not_congr Subtype.ext_iff.symm
        rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨zero⟩
      rw [hcard, Nat.cast_sub hpos, Nat.cast_one, hformula, ite_eq_left ht, ite_eq_left ht]
      rcases hchar with h | h
      · rw [h]
        have hh : 0 ≤ (p : ℤ) * ((p : ℤ) - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hp1)
        nlinarith
      · rw [h]
        ring_nf
        rfl
    · have hu (x : S) : ∃ i, (a i : ZMod p) * x.val i ≠ 0 := by
        apply (hreg x).mpr
        intro h
        exact ht (by simpa [h] using x.property.symm)
      let e : W ≃ S :=
        { toFun := Subtype.val, invFun := fun x => ⟨x, hu x⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, hformula, ite_eq_right ht, ite_eq_right ht]
      rcases hchar with h | h <;> rw [h] <;> nlinarith
  calc
    _ ≤ (((p : ℤ) ^ k) ^ 3) * (Fintype.card W : ℤ) :=
      mul_le_mul_of_nonneg_left hlower (by positivity)
    _ = (Fintype.card W : ℤ) * (((p : ℤ) ^ k) ^ 3) := mul_comm _ _
    _ ≤ _ := by exact_mod_cast count_of_nonsingular_roots a N hp k

private theorem prod_inverse_square_complement (m : ℕ) (hm : 1 ≤ m) :
    (∏ n ∈ Finset.Icc 2 m, (1 - ((n : ℝ)⁻¹) ^ 2)) =
      ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        norm_num [Finset.Icc_eq_empty_of_lt (show 1 < 2 by decide)]
      · have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        rw [Finset.prod_Icc_succ_top (by omega), ih (by omega), Nat.cast_succ]
        field_simp
        ring

private theorem inv_le_half {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)⁻¹ ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [one_div] using
    (inv_le_inv₀ (by linarith : 0 < (n : ℝ)) (by norm_num : (0 : ℝ) < 2)).mpr hn'

private theorem one_sub_inv_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ 1 - (n : ℝ)⁻¹ :=
  sub_nonneg.mpr ((inv_le_half hn).trans (by norm_num))

private theorem one_sub_sq_inv_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 - ((n : ℝ)⁻¹) ^ 2 := by
  have h0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  nlinarith [inv_le_half hn, mul_nonneg h0 (sub_nonneg.mpr (inv_le_half hn))]

private theorem half_le_prod_inverse_square_complement (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2 ≤ n) :
    (1 : ℝ) / 2 ≤ ∏ n ∈ s, (1 - ((n : ℝ)⁻¹) ^ 2) := by
  let m := max 1 (s.sup id)
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub : s ⊆ Finset.Icc 2 m := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, (Finset.le_sup (f := id) hn).trans (le_max_right _ _)⟩
  calc
    _ ≤ ((m : ℝ) + 1) / (2 * (m : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ = ∏ n ∈ Finset.Icc 2 m, (1 - ((n : ℝ)⁻¹) ^ 2) :=
      (prod_inverse_square_complement m hm).symm
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun n hn => one_sub_sq_inv_nonneg (Finset.mem_Icc.mp hn).1)
      (fun _ _ _ => sub_le_self _ (sq_nonneg _))

set_option maxHeartbeats 1000000 in
theorem goodPrimeProduct_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∀ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p) → ∀ f : ℕ → ℝ,
      (∀ p ∈ s, (if p ∣ N then 1 - (p : ℝ)⁻¹ else 1 - ((p : ℝ)⁻¹) ^ 2) ≤ f p) →
      c * (N : ℝ) ^ (-ε) ≤ ∏ p ∈ s, f p := by
  obtain ⟨B, hB⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  let h (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
  let g (p : ℕ) : ℝ := 1 - ((p : ℝ)⁻¹) ^ 2
  let C := ∏ p ∈ Finset.Icc 2 B, h p
  have hC : 0 < C := by
    apply Finset.prod_pos
    intro p hp
    have := inv_le_half (Finset.mem_Icc.mp hp).1
    dsimp [h]
    linarith
  refine ⟨(1 / 2) * C, by positivity, ?_⟩
  intro N hN s hs f hf
  let d := s.filter (· ∣ N)
  let large := d.filter (B ≤ ·)
  let small := d.filter (fun p => ¬ B ≤ p)
  have hd {p : ℕ} (hp : p ∈ d) : p.Prime ∧ p ∣ N :=
    let hh := Finset.mem_filter.mp hp
    ⟨hs p hh.1, hh.2⟩
  have hs0 {p : ℕ} (hp : p ∈ s) : 2 ≤ p := (hs p hp).two_le
  have hlarge' {p : ℕ} (hp : p ∈ large) : p ∈ d := (Finset.mem_filter.mp hp).1
  have hsmall' {p : ℕ} (hp : p ∈ small) : p ∈ d := (Finset.mem_filter.mp hp).1
  have hsmall : C ≤ ∏ p ∈ small, h p := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · intro p hp
      exact Finset.mem_Icc.mpr ⟨(hd (hsmall' hp)).1.two_le,
        (lt_of_not_ge (Finset.mem_filter.mp hp).2).le⟩
    · exact fun p hp => one_sub_inv_nonneg (Finset.mem_Icc.mp hp).1
    · exact fun _ _ _ => sub_le_self _ (by positivity)
  have hpowers {p : ℕ} (hp : p ∈ large) : (p : ℝ) ^ (-ε) ≤ h p := by
    have hp0 : 0 < (p : ℝ) := by
      exact_mod_cast (hd (hlarge' hp)).1.pos
    have hp' : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have hpow : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ) ^ (1 / ε)) (hB.trans hp') hε.le
      rw [← Real.rpow_mul (by norm_num), show 1 / ε * ε = 1 by field_simp, Real.rpow_one] at hh
      exact hh
    have hh : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
      rw [Real.rpow_neg hp0.le]
      simpa only [one_div] using
        (inv_le_inv₀ (by linarith : 0 < (p : ℝ) ^ ε) (by norm_num : (0 : ℝ) < 2)).mpr hpow
    have hinv := inv_le_half (hd (hlarge' hp)).1.two_le
    dsimp [h]
    linarith
  have hlarge : (N : ℝ) ^ (-ε) ≤ ∏ p ∈ large, h p := by
    have hsub : large ⊆ N.primeFactors := by
      intro p hp
      obtain ⟨hpp, hpN⟩ := hd (hlarge' hp)
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpN, hN.ne'⟩
    have hprod : (∏ p ∈ large, p) ≤ N :=
      Nat.le_of_dvd hN ((Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd N))
    have hR : (∏ p ∈ large, (p : ℝ)) ≤ (N : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod
    have hpos : 0 < ∏ p ∈ large, (p : ℝ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (hd (hlarge' hp)).1.pos
    calc
      _ ≤ (∏ p ∈ large, (p : ℝ)) ^ (-ε) := Real.rpow_le_rpow_of_nonpos hpos hR (neg_nonpos.mpr hε.le)
      _ = ∏ p ∈ large, (p : ℝ) ^ (-ε) :=
        (Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _).symm
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by positivity) _) (fun _ hp => hpowers hp)
  have hdiv : C * (N : ℝ) ^ (-ε) ≤ ∏ p ∈ d, h p := by
    rw [← Finset.prod_filter_mul_prod_filter_not d (fun p => B ≤ p) h]
    change C * (N : ℝ) ^ (-ε) ≤ (∏ p ∈ large, h p) * ∏ p ∈ small, h p
    rw [mul_comm]
    exact mul_le_mul hlarge hsmall hC.le (Finset.prod_nonneg fun p hp => one_sub_inv_nonneg (hd (hlarge' hp)).1.two_le)
  have hfg : (∏ p ∈ s, g p) * (∏ p ∈ d, h p) ≤ ∏ p ∈ s, f p := by
    rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro p hp
      apply mul_nonneg (one_sub_sq_inv_nonneg (hs0 hp))
      by_cases hpN : p ∣ N
      · rw [ite_eq_left hpN]
        exact one_sub_inv_nonneg (hs0 hp)
      · rw [ite_eq_right hpN]
        exact zero_le_one
    · intro p hp
      apply le_trans _ (hf p hp)
      by_cases hpN : p ∣ N
      · simp only [ite_eq_left hpN]
        exact mul_le_of_le_one_left (one_sub_inv_nonneg (hs0 hp)) (sub_le_self _ (sq_nonneg _))
      · simp only [ite_eq_right hpN, mul_one, g, le_refl]
  calc
    _ = (1 / 2) * (C * (N : ℝ) ^ (-ε)) := mul_assoc _ _ _
    _ ≤ (∏ p ∈ s, g p) * (∏ p ∈ d, h p) :=
      mul_le_mul (half_le_prod_inverse_square_complement s fun p hp => hs0 hp) hdiv
        (mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _))
        (Finset.prod_nonneg fun p hp => one_sub_sq_inv_nonneg (hs0 hp))
    _ ≤ _ := hfg

noncomputable def normalizedLocalCount (a : Fin 4 → ℤ) (N : ℤ) (m : ℕ) [NeZero m] : ℝ :=
  (localSolutionCount a N m : ℝ) / (m : ℝ) ^ 3

theorem normalizedLocalCount_odd_prime_lower (a : Fin 4 → ℤ) (N : ℤ) (p : ℕ)
    [Fact p.Prime] (hp : p ≠ 2) (hpN : ¬ (p : ℤ) ∣ N) {x : Fin 4 → ℤ}
    (hx : Int.ModEq p (∑ j, a j * x j ^ 2) N) (k : ℕ) :
    ((p : ℝ)⁻¹) ^ 3 ≤ normalizedLocalCount a N (p ^ (k + 1)) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h : ((p : ℝ) ^ k) ^ 3 ≤ (localSolutionCount a N (p ^ (k + 1)) : ℝ) := by
    exact_mod_cast localSolutionCount_odd_prime_lower a N p hp hpN hx k
  have hd : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) ^ 3 := by
    rw [Nat.cast_pow]
    exact pow_pos (pow_pos hp0 _) _
  apply (le_div_iff₀ hd).mpr
  rw [Nat.cast_pow, pow_succ (p : ℝ) k]
  calc
    _ = ((p : ℝ) ^ k) ^ 3 := by field_simp
    _ ≤ _ := h

theorem normalizedLocalCount_two_lower (a : Fin 4 → ℤ) (N : ℤ)
    (hN : ¬ (2 : ℤ) ∣ N) {x : Fin 4 → ℤ}
    (hx : Int.ModEq 8 (∑ j, a j * x j ^ 2) N) (k : ℕ) :
    ((8 : ℝ)⁻¹) ^ 3 ≤ normalizedLocalCount a N (2 ^ (k + 3)) := by
  have h : ((2 : ℝ) ^ k) ^ 3 ≤ (localSolutionCount a N (2 ^ (k + 3)) : ℝ) := by
    exact_mod_cast localSolutionCount_two_lower a N hN hx k
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ (k + 3) : ℕ) : ℝ) ^ 3)).mpr
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_pow]
  calc
    _ = ((2 : ℝ) ^ k) ^ 3 := by ring
    _ ≤ _ := h

theorem normalizedLocalCount_good_prime_lower (a : Fin 4 → ℤ) (N : ℤ)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hA : ∀ j, (a j : ZMod p) ≠ 0) (k : ℕ) :
    (if (p : ℤ) ∣ N then 1 - (p : ℝ)⁻¹ else 1 - ((p : ℝ)⁻¹) ^ 2) ≤
      normalizedLocalCount a N (p ^ (k + 1)) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h := localSolutionCount_good_prime_lower a N hp hA k
  have h' : (((p : ℝ) ^ k) ^ 3) *
      (if (N : ZMod p) = 0 then (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + p - 1
        else (p : ℝ) ^ 3 - p) ≤ (localSolutionCount a N (p ^ (k + 1)) : ℝ) := by
    by_cases hz : (N : ZMod p) = 0
    · rw [ite_eq_left hz] at h ⊢
      exact_mod_cast h
    · rw [ite_eq_right hz] at h ⊢
      exact_mod_cast h
  have hdiv := ZMod.intCast_zmod_eq_zero_iff_dvd N p
  have hd : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) ^ 3 := by
    rw [Nat.cast_pow]
    exact pow_pos (pow_pos hp0 _) _
  apply (le_div_iff₀ hd).mpr
  rw [Nat.cast_pow, pow_succ (p : ℝ) k, mul_pow]
  apply le_trans _ h'
  by_cases hz : (N : ZMod p) = 0
  · rw [ite_eq_left hz, ite_eq_left (hdiv.mp hz)]
    have hh : (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ 3 = (p : ℝ) ^ 3 - (p : ℝ) ^ 2 := by
      field_simp
    calc
      _ = (((p : ℝ) ^ k) ^ 3) * ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hh]; linarith) (by positivity)
  · rw [ite_eq_right hz, ite_eq_right (fun h => hz (hdiv.mpr h))]
    field_simp
    exact le_rfl

open Filter Topology

private theorem normalizedLocalCount_at_one (A : Fin 4 → ℤ) (N : ℤ) :
    normalizedLocalCount A N 1 = 1 := by
  have h : localSolutionCount A N 1 = 1 := by
    unfold localSolutionCount
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  simp [normalizedLocalCount, h]

private theorem local_factor_limit {A : Fin 4 → ℤ} {N : ℤ} {f : ℕ → ℂ}
    (h1 : f 1 = 1) (hsum : Summable (fun n => ‖f n‖))
    {p : ℕ} [Fact p.Prime]
    (hDiff : ∀ k : ℕ, f (p ^ (k + 1)) =
      (normalizedLocalCount A N (p ^ (k + 1)) : ℂ) - (normalizedLocalCount A N (p ^ k) : ℂ)) :
    Tendsto (fun k : ℕ => (normalizedLocalCount A N (p ^ k) : ℂ)) atTop
      (𝓝 (∑' k : ℕ, f (p ^ k))) := by
  have ht (k : ℕ) :
      (∑ e ∈ Finset.range (k + 1), f (p ^ e)) = (normalizedLocalCount A N (p ^ k) : ℂ) := by
    induction k with
    | zero => simp [h1, normalizedLocalCount_at_one]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, hDiff]
        ring
  have hs : Summable (fun k : ℕ => f (p ^ k)) :=
    (hsum.comp_injective (Nat.pow_right_injective (Fact.out : p.Prime).two_le)).of_norm
  simpa only [Function.comp_def, ht] using
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

set_option maxHeartbeats 1000000 in
theorem singularSeries_lower_of_multiplicative (A : Fin 4 → ℤ)
    (hA0 : ∀ i, A i ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      N.Coprime (2 * ∏ i, (A i).natAbs) →
      (∀ m : ℕ, 1 ≤ m → ∃ x : Fin 4 → ℤ, Int.ModEq m (∑ i, A i * x i ^ 2) N) →
      ∀ f : ℕ → ℂ, f 0 = 0 → f 1 = 1 →
      (∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n) →
      Summable (fun n => ‖f n‖) →
      (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), f (p ^ (k + 1)) =
        (normalizedLocalCount A N (p ^ (k + 1)) : ℂ) -
          (normalizedLocalCount A N (p ^ k) : ℂ)) →
      c * (N : ℝ) ^ (-ε) ≤ (∑' n, f n).re := by
  let D := 2 * ∏ i, (A i).natAbs
  have hD : D ≠ 0 := mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr
    fun i _ => (Int.natAbs_ne_zero).mpr (hA0 i))
  let bad := D.primeFactors
  let b (p : ℕ) : ℝ := if p = 2 then ((8 : ℝ)⁻¹) ^ 3 else ((p : ℝ)⁻¹) ^ 3
  let C := ∏ p ∈ bad, b p
  have hb0 (p : ℕ) (hp : p ∈ bad) : 0 < b p := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    unfold b
    split <;> positivity
  have hb1 (p : ℕ) (hp : p ∈ bad) : b p ≤ 1 := by
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_lt.le
    by_cases h : p = 2
    · norm_num [b, h]
    · simp only [b, ite_eq_right h]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1)
  have hC : 0 < C := Finset.prod_pos hb0
  obtain ⟨c, hc, hgood⟩ := goodPrimeProduct_lower hε
  refine ⟨C * c, mul_pos hC hc, ?_⟩
  intro N hN hcop hlocal f h0 h1 hmul hsum hDiff
  let F (p : ℕ) : ℂ := ∑' k : ℕ, f (p ^ k)
  let G (p : ℕ) : ℝ := (F p).re
  have hLimits (p : ℕ) [Fact p.Prime] :
      Tendsto (fun k : ℕ => (normalizedLocalCount A N (p ^ k) : ℂ)) atTop (𝓝 (F p)) :=
    local_factor_limit h1 hsum (hDiff p)
  have hReal (p : ℕ) [Fact p.Prime] :
      Tendsto (fun k : ℕ => normalizedLocalCount A N (p ^ k)) atTop (𝓝 (G p)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp (hLimits p))
  have hImag (p : ℕ) (hp : p.Prime) : (F p).im = 0 := by
    let : Fact p.Prime := ⟨hp⟩
    have hi : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (F p).im) := by
      simpa only [Function.comp_def, Complex.ofReal_im] using
        (Complex.continuous_im.continuousAt.tendsto.comp (hLimits p))
    exact tendsto_nhds_unique hi tendsto_const_nhds
  have hbad (p : ℕ) (hp : p ∈ bad) : b p ≤ G p := by
    obtain ⟨hpp, hpD, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hpp⟩
    have hpN : ¬ (p : ℤ) ∣ (N : ℤ) := fun h =>
      (hpp.coprime_iff_not_dvd.mp (hcop.symm.of_dvd_left hpD)) (Int.natCast_dvd_natCast.mp h)
    by_cases h2 : p = 2
    · subst p
      simp only [b, ite_true]
      obtain ⟨x, hx⟩ := hlocal 8 (by decide)
      apply ge_of_tendsto' ((hReal 2).comp (tendsto_add_atTop_nat 3))
      intro k
      exact normalizedLocalCount_two_lower A N hpN hx k
    · simp only [b, ite_eq_right h2]
      obtain ⟨x, hx⟩ := hlocal p hpp.one_lt.le
      apply ge_of_tendsto' ((hReal p).comp (tendsto_add_atTop_nat 1))
      intro k
      exact normalizedLocalCount_odd_prime_lower A N p h2 hpN hx k
  have hgg (p : ℕ) (hpp : p.Prime) (hp : p ∉ bad) :
      (if p ∣ N then 1 - (p : ℝ)⁻¹ else 1 - ((p : ℝ)⁻¹) ^ 2) ≤ G p := by
    let : Fact p.Prime := ⟨hpp⟩
    have hpD : ¬ p ∣ D := fun h => hp (Nat.mem_primeFactors.mpr ⟨hpp, h, hD⟩)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hpD (dvd_mul_right 2 _)
    have hA : ∀ j, (A j : ZMod p) ≠ 0 := by
      intro j hj
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (A j) p).mp hj
      have hd' := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
      exact hpD (dvd_mul_of_dvd_right
        (hd'.trans (Finset.dvd_prod_of_mem (fun i => (A i).natAbs) (Finset.mem_univ j))) 2)
    apply ge_of_tendsto' ((hReal p).comp (tendsto_add_atTop_nat 1))
    intro k
    simpa only [Int.natCast_dvd_natCast, Function.comp_def] using
      normalizedLocalCount_good_prime_lower A N hp2 hA k
  have hprod (n : ℕ) : C * (c * (N : ℝ) ^ (-ε)) ≤ ∏ p ∈ n.primesBelow, G p := by
    let s := n.primesBelow.filter (· ∈ bad)
    let t := n.primesBelow.filter (· ∉ bad)
    have hbs : C ≤ ∏ p ∈ s, G p := by
      calc
        _ ≤ ∏ p ∈ s, b p := Finset.prod_le_prod_of_subset_of_le_one₀
          (fun p hp => (Finset.mem_filter.mp hp).2) (fun p hp => (hb0 p hp).le)
            (fun p hp _ => hb1 p hp)
        _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => (hb0 p (Finset.mem_filter.mp hp).2).le)
          (fun p hp => hbad p (Finset.mem_filter.mp hp).2)
    have hgs : c * (N : ℝ) ^ (-ε) ≤ ∏ p ∈ t, G p := by
      apply hgood N hN t (fun p hp => Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
      exact fun p hp => hgg p (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1)
        (Finset.mem_filter.mp hp).2
    rw [← Finset.prod_filter_mul_prod_filter_not n.primesBelow (· ∈ bad) G]
    exact mul_le_mul hbs hgs (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _))
      (hC.le.trans hbs)
  have hconvert (n : ℕ) :
      (∏ p ∈ n.primesBelow, F p).re = ∏ p ∈ n.primesBelow, G p := by
    have hc' : (∏ p ∈ n.primesBelow, F p) =
        ((∏ p ∈ n.primesBelow, G p : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      exact Complex.ext (Complex.ofReal_re _).symm
        ((hImag p (Nat.prime_of_mem_primesBelow hp)).trans (Complex.ofReal_im _).symm)
    rw [hc', Complex.ofReal_re]
  have hlim : Tendsto (fun n : ℕ => (∏ p ∈ n.primesBelow, F p).re) atTop
      (𝓝 (∑' n, f n).re) := Complex.continuous_re.continuousAt.tendsto.comp
    (EulerProduct.eulerProduct h1 hmul hsum h0)
  rw [mul_assoc]
  apply ge_of_tendsto' hlim
  intro n
  rw [hconvert]
  exact hprod n


end KloostermanQuaternary
