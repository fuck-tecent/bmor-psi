import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitRad

/-!
# Uniform bound on coprime representations as a sum of two cubes

We apply the uniform linear forms theorem (`uniformFormsBound`) to four
coprime representations `a_j^3 + b_j^3 = n` (`j : Fin 4`), yielding eight
linear forms in a five-dimensional ambient space. At each finite place we
select a unimodular involution basis avoiding any omitted prime factor via
coprimality, while at the archimedean place the `a_j ≤ b_j` ordering bounds
each omitted term by `log 2`. Together with a `8/3 * log n` radical bound,
this forces `n ≤ N₀` outside the zero locus of a fixed nonzero homogeneous
polynomial `P`, and four-variable polynomial interpolation uniformly bounds
the fibre cardinality for `n > N₀`.
-/

noncomputable section

namespace Goldbach.CubicFibre

open Filter Real MvPolynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Goldbach.Splits

structure Rep (n a b : ℕ) : Prop where
  pos : 0 < a
  le : a ≤ b
  cop : a.Coprime b
  eq : a ^ 3 + b ^ 3 = n

lemma Rep.b_pos {n a b : ℕ} (h : Rep n a b) : 0 < b :=
  lt_of_lt_of_le h.pos h.le

lemma Rep.a3_pos {n a b : ℕ} (h : Rep n a b) : 0 < a ^ 3 :=
  pow_pos h.pos 3

lemma Rep.b3_pos {n a b : ℕ} (h : Rep n a b) : 0 < b ^ 3 :=
  pow_pos h.b_pos 3

lemma Rep.n_pos {n a b : ℕ} (h : Rep n a b) : 0 < n :=
  h.eq ▸ Nat.add_pos_left h.a3_pos _

lemma Rep.a3_le {n a b : ℕ} (h : Rep n a b) : a ^ 3 ≤ n :=
  h.eq ▸ Nat.le_add_right _ _

lemma Rep.b3_le {n a b : ℕ} (h : Rep n a b) : b ^ 3 ≤ n :=
  h.eq ▸ Nat.le_add_left _ _

lemma Rep.n_le_two_b3 {n a b : ℕ} (h : Rep n a b) : n ≤ 2 * b ^ 3 := by
  have hab : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h.le 3
  have heq : a ^ 3 + b ^ 3 = n := h.eq
  omega

lemma Rep.cop_cubes {n a b : ℕ} (h : Rep n a b) : (a ^ 3).Coprime (b ^ 3) :=
  (h.cop.pow_left 3).pow_right 3

lemma Rep.not_dvd_a3 {n a b p : ℕ} (h : Rep n a b) (hp : p.Prime) (hb : p ∣ b ^ 3) :
    ¬ p ∣ a ^ 3 :=
  fun ha => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, ha, hb⟩ h.cop_cubes

def forms (a b : Fin 4 → ℕ) : Fin 8 → ℕ :=
  ![a 0 ^ 3, b 0 ^ 3, a 1 ^ 3, b 1 ^ 3, a 2 ^ 3, b 2 ^ 3, a 3 ^ 3, b 3 ^ 3]

def point (a b : Fin 4 → ℕ) : Fin 8 → ℚ :=
  fun i => (forms a b i : ℚ)

lemma forms_pos {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) (i : Fin 8) :
    0 < forms a b i := by
  fin_cases i
  · exact (h 0).a3_pos
  · exact (h 0).b3_pos
  · exact (h 1).a3_pos
  · exact (h 1).b3_pos
  · exact (h 2).a3_pos
  · exact (h 2).b3_pos
  · exact (h 3).a3_pos
  · exact (h 3).b3_pos

lemma forms_le {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) (i : Fin 8) :
    forms a b i ≤ n := by
  fin_cases i
  · exact (h 0).a3_le
  · exact (h 0).b3_le
  · exact (h 1).a3_le
  · exact (h 1).b3_le
  · exact (h 2).a3_le
  · exact (h 2).b3_le
  · exact (h 3).a3_le
  · exact (h 3).b3_le

def bits : Fin 8 → Bool × Bool × Bool :=
  ![(false, false, false),
    (false, false, true),
    (false, true, false),
    (false, true, true),
    (true, false, false),
    (true, false, true),
    (true, true, false),
    (true, true, true)]

def mkBasis : Bool → Bool → Bool → Fin 8
  | false, false, false => 0
  | false, false, true  => 1
  | false, true,  false => 2
  | false, true,  true  => 3
  | true,  false, false => 4
  | true,  false, true  => 5
  | true,  true,  false => 6
  | true,  true,  true  => 7

lemma bits_mkBasis (c1 c2 c3 : Bool) : bits (mkBasis c1 c2 c3) = (c1, c2, c3) := by
  cases c1 <;> cases c2 <;> cases c3 <;> rfl

def idxOf (c1 c2 c3 : Bool) : Fin 5 → Fin 8 :=
  ![0, 1, if c1 then 3 else 2, if c2 then 5 else 4, if c3 then 7 else 6]

def idx (s : Fin 8) : Fin 5 → Fin 8 :=
  let b := bits s
  idxOf b.1 b.2.1 b.2.2

def flipMat (c1 c2 c3 : Bool) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    match i with
    | 0 => if j = 0 then 1 else 0
    | 1 => if j = 1 then 1 else 0
    | 2 => if c1 then (if j = 0 ∨ j = 1 then 1 else if j = 2 then -1 else 0)
           else (if j = 2 then 1 else 0)
    | 3 => if c2 then (if j = 0 ∨ j = 1 then 1 else if j = 3 then -1 else 0)
           else (if j = 3 then 1 else 0)
    | 4 => if c3 then (if j = 0 ∨ j = 1 then 1 else if j = 4 then -1 else 0)
           else (if j = 4 then 1 else 0)

def mat (s : Fin 8) : Matrix (Fin 5) (Fin 5) ℤ :=
  let b := bits s
  flipMat b.1 b.2.1 b.2.2

lemma mat_mul_self (s : Fin 8) : mat s * mat s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  revert s i j
  decide

def units (s : Fin 8) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ :=
  ⟨mat s, mat s, mat_mul_self s, mat_mul_self s⟩

lemma basis_eq {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) (s : Fin 8) :
    ((units s).val.map (Int.castRingHom ℚ)).mulVec (point a b ∘ idx s) =
      point a b ∘ idx 0 := by
  have heq (j : Fin 4) : (a j : ℚ) ^ 3 + (b j : ℚ) ^ 3 = (n : ℚ) := by
    exact_mod_cast (h j).eq
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  change ((flipMat (bits s).1 (bits s).2.1 (bits s).2.2).map (Int.castRingHom ℚ)).mulVec
      (point a b ∘ idxOf (bits s).1 (bits s).2.1 (bits s).2.2) =
    point a b ∘ idxOf false false false
  rcases bits s with ⟨c1, c2, c3⟩
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, flipMat, idxOf, point, forms]
  · simp [Matrix.mulVec, dotProduct, flipMat, idxOf, point, forms]
  · cases c1
    · simp [Matrix.mulVec, dotProduct, flipMat, idxOf, point, forms]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, flipMat, idxOf, point, forms]
      linarith
  · cases c2
    · simp [Matrix.mulVec, dotProduct, flipMat, idxOf, point, forms]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, flipMat, idxOf, point, forms]
      linarith
  · cases c3
    · simp [Matrix.mulVec, dotProduct, flipMat, idxOf, point, forms]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, flipMat, idxOf, point, forms]
      linarith

def chooseBasis (b : Fin 4 → ℕ) : Place ℚ → Fin 8
  | .inf _ => 0
  | .fin v =>
    mkBasis (decide (v.resPrime.val ∣ b 1 ^ 3))
            (decide (v.resPrime.val ∣ b 2 ^ 3))
            (decide (v.resPrime.val ∣ b 3 ^ 3))

lemma fin_max (v : FinPlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) : v.place.abvMax (point a b) = 1 := by
  refine le_antisymm (v.place.abvMax_le zero_le_one (fun _ => fin_le v _)) ?_
  by_cases hd : v.resPrime.val ∣ b 0 ^ 3
  · have hna : ¬ v.resPrime.val ∣ a 0 ^ 3 := (h 0).not_dvd_a3 v.resPrime.property hd
    have hle := v.place.le_abvMax (Set.finite_range (point a b)) 0
    change v.abv ((a 0 ^ 3 : ℕ) : ℚ) ≤ _ at hle
    rwa [fin_one v hna] at hle
  · have hle := v.place.le_abvMax (Set.finite_range (point a b)) 1
    change v.abv ((b 0 ^ 3 : ℕ) : ℚ) ≤ _ at hle
    rwa [fin_one v hd] at hle

lemma fin_lam (v : FinPlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) {i : Fin 8} (hd : ¬ v.resPrime.val ∣ forms a b i) :
    lam (point a b) v.place i = 0 := by
  unfold lam
  rw [fin_max v h]
  change log 1 - log (v.abv (forms a b i : ℚ)) = 0
  rw [fin_one v hd, sub_self]

lemma inf_max_le (v : InfinitePlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) : (Place.inf v).abvMax (point a b) ≤ (n : ℝ) := by
  refine (Place.inf v).abvMax_le (Nat.cast_nonneg n) ?_
  intro i
  change v (forms a b i : ℚ) ≤ (n : ℝ)
  rw [InfinitePlace.map_natCast]
  exact_mod_cast forms_le h i

lemma inf_max_ge (v : InfinitePlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) : (n : ℝ) / 2 ≤ (Place.inf v).abvMax (point a b) := by
  have hle := (Place.inf v).le_abvMax (Set.finite_range (point a b)) 1
  change v ((b 0 ^ 3 : ℕ) : ℚ) ≤ _ at hle
  rw [InfinitePlace.map_natCast] at hle
  have h2 : (n : ℝ) ≤ 2 * ((b 0 ^ 3 : ℕ) : ℝ) := by exact_mod_cast (h 0).n_le_two_b3
  linarith

lemma height_le {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) :
    projectiveHeight (point a b) ≤ log (n : ℝ) := by
  have hm := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (point a b))
  refine hm.le (Gauge.hasMean_arch (P := Place ℚ) (log (n : ℝ))) ?_
  intro v
  cases v with
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v), fin_max v h, log_one]
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v)]
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
    have hpos : 0 < (Place.inf v).abvMax (point a b) := lt_of_lt_of_le (by positivity) (inf_max_ge v h)
    exact log_le_log hpos (inf_max_le v h)

lemma height_ge {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) :
    log (n : ℝ) - log 2 ≤ projectiveHeight (point a b) := by
  have hm := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (point a b))
  refine (Gauge.hasMean_arch (P := Place ℚ) (log (n : ℝ) - log 2)).le hm ?_
  intro v
  cases v with
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v), fin_max v h, log_one]
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v)]
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
    rw [← log_div hn.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    exact log_le_log (by positivity) (inf_max_ge v h)

lemma finite_omitted (v : FinPlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) :
    (∑ i : Fin 8, lam (point a b) v.place i) =
      ∑ i : Fin 5, lam (point a b) v.place (idx (chooseBasis b v.place) i) := by
  let l := lam (point a b) v.place
  have pair1 : l 2 + l 3 = if decide (v.resPrime.val ∣ b 1 ^ 3) then l 3 else l 2 := by
    by_cases hd : v.resPrime.val ∣ b 1 ^ 3
    · simp only [hd, decide_true, ↓reduceIte]
      have h0 : l 2 = 0 := fin_lam v h ((h 1).not_dvd_a3 v.resPrime.property hd)
      linarith
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : l 3 = 0 := fin_lam v h hd
      linarith
  have pair2 : l 4 + l 5 = if decide (v.resPrime.val ∣ b 2 ^ 3) then l 5 else l 4 := by
    by_cases hd : v.resPrime.val ∣ b 2 ^ 3
    · simp only [hd, decide_true, ↓reduceIte]
      have h0 : l 4 = 0 := fin_lam v h ((h 2).not_dvd_a3 v.resPrime.property hd)
      linarith
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : l 5 = 0 := fin_lam v h hd
      linarith
  have pair3 : l 6 + l 7 = if decide (v.resPrime.val ∣ b 3 ^ 3) then l 7 else l 6 := by
    by_cases hd : v.resPrime.val ∣ b 3 ^ 3
    · simp only [hd, decide_true, ↓reduceIte]
      have h0 : l 6 = 0 := fin_lam v h ((h 3).not_dvd_a3 v.resPrime.property hd)
      linarith
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : l 7 = 0 := fin_lam v h hd
      linarith
  have hsum8 : (∑ i : Fin 8, l i) = l 0 + l 1 + (l 2 + l 3) + (l 4 + l 5) + (l 6 + l 7) := by
    simp only [Fin.sum_univ_eight]
    ring
  have hsum5 : (∑ i : Fin 5, l (idx (chooseBasis b v.place) i)) =
      l 0 + l 1 +
        (if decide (v.resPrime.val ∣ b 1 ^ 3) then l 3 else l 2) +
        (if decide (v.resPrime.val ∣ b 2 ^ 3) then l 5 else l 4) +
        (if decide (v.resPrime.val ∣ b 3 ^ 3) then l 7 else l 6) := by
    simp only [Fin.sum_univ_five, chooseBasis, idx, bits_mkBasis, idxOf,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, apply_ite l]
  change (∑ i : Fin 8, l i) = ∑ i : Fin 5, l (idx (chooseBasis b v.place) i)
  rw [hsum8, hsum5, pair1, pair2, pair3]

lemma inf_lam_b_le (v : InfinitePlace ℚ) {n : ℕ} {a b : Fin 4 → ℕ}
    (h : ∀ j, Rep n (a j) (b j)) {i : Fin 8} {j : Fin 4} (hi : forms a b i = b j ^ 3) :
    lam (point a b) (.inf v) i ≤ log 2 := by
  unfold lam
  change log ((Place.inf v).abvMax (point a b)) - log (v (forms a b i : ℚ)) ≤ log 2
  rw [hi, InfinitePlace.map_natCast]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
  have hpos : 0 < (Place.inf v).abvMax (point a b) := lt_of_lt_of_le (by positivity) (inf_max_ge v h)
  have hbpos : (0 : ℝ) < ((b j ^ 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (h j).b3_pos
  have h1 : log ((Place.inf v).abvMax (point a b)) ≤ log (n : ℝ) :=
    log_le_log hpos (inf_max_le v h)
  have h2 : log (n : ℝ) ≤ log 2 + log ((b j ^ 3 : ℕ) : ℝ) := by
    rw [← log_mul (by norm_num) hbpos.ne']
    exact log_le_log hn (by exact_mod_cast (h j).n_le_two_b3)
  linarith

lemma total_mean {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) :
    8 * projectiveHeight (point a b) - 3 * log 2 ≤
      Gauge.mean (fun v => ∑ i : Fin 5, lam (point a b) v (idx (chooseBasis b v) i)) := by
  have hall := hasMean_sum_lam (point a b)
  rw [Fintype.card_fin] at hall
  have hsub := hall.sub (Gauge.hasMean_arch (P := Place ℚ) (3 * log 2))
  have hle := hsub.le (light_sum_lam (point a b) (fun v => idx (chooseBasis b v))).hasMean (by
    intro v
    cases v with
    | fin v =>
      rw [Gauge.arch_eq_zero (Place.not_isInf_fin v), sub_zero]
      exact (finite_omitted v h).le
    | inf v =>
      rw [Gauge.arch_eq (Place.isInf_inf v)]
      have h3 : lam (point a b) (.inf v) 3 ≤ log 2 := inf_lam_b_le v h (j := 1) rfl
      have h5 : lam (point a b) (.inf v) 5 ≤ log 2 := inf_lam_b_le v h (j := 2) rfl
      have h7 : lam (point a b) (.inf v) 7 ≤ log 2 := inf_lam_b_le v h (j := 3) rfl
      have hsum8 : (∑ i : Fin 8, lam (point a b) (.inf v) i) -
          (∑ i : Fin 5, lam (point a b) (.inf v) (idx (chooseBasis b (.inf v)) i)) =
          lam (point a b) (.inf v) 3 + lam (point a b) (.inf v) 5 + lam (point a b) (.inf v) 7 := by
        simp only [Fin.sum_univ_eight, Fin.sum_univ_five, chooseBasis, idx, bits, idxOf,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte]
        ring
      linarith)
  simpa only [Nat.cast_ofNat] using hle

lemma radical_point {n : ℕ} {a b : Fin 4 → ℕ} (h : ∀ j, Rep n (a j) (b j)) :
    radical (point a b) ≤ (8 / 3 : ℝ) * log (n : ℝ) := by
  let m : ℕ := (a 0 * b 0) * (a 1 * b 1) * (a 2 * b 2) * (a 3 * b 3)
  have hm_pos : 0 < m := by
    have h0 := Nat.mul_pos (h 0).pos (h 0).b_pos
    have h1 := Nat.mul_pos (h 1).pos (h 1).b_pos
    have h2 := Nat.mul_pos (h 2).pos (h 2).b_pos
    have h3 := Nat.mul_pos (h 3).pos (h 3).b_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 h1) h2) h3
  have hcov : radical (point a b) ≤ log (m : ℝ) := by
    refine rad_cover hm_pos (forms_pos h) ?_
    intro p hp i hi
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hi) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hi) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hi) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hi) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hi) _) _
  have hm3 : m ^ 3 ≤ n ^ 8 := by
    have hp (j : Fin 4) : (a j * b j) ^ 3 ≤ n ^ 2 := by
      rw [mul_pow, sq]
      exact Nat.mul_le_mul (h j).a3_le (h j).b3_le
    calc m ^ 3
        = (a 0 * b 0) ^ 3 * (a 1 * b 1) ^ 3 * (a 2 * b 2) ^ 3 * (a 3 * b 3) ^ 3 := by
          simp only [m, mul_pow]
      _ ≤ n ^ 2 * n ^ 2 * n ^ 2 * n ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hp 0) (hp 1)) (hp 2)) (hp 3)
      _ = n ^ 8 := by ring
  have hlog : log ((m : ℝ) ^ 3) ≤ log ((n : ℝ) ^ 8) := by
    refine log_le_log (pow_pos (Nat.cast_pos.mpr hm_pos) 3) ?_
    exact_mod_cast hm3
  rw [log_pow, log_pow] at hlog
  push_cast at hlog
  linarith

lemma uniform_bound_n :
    ∃ (P : MvPolynomial (Fin 5) ℚ) (d N₀ : ℕ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ {n : ℕ} {a b : Fin 4 → ℕ}, (∀ j, Rep n (a j) (b j)) →
        eval ![(a 0 : ℚ) ^ 3, (b 0 : ℚ) ^ 3, (a 1 : ℚ) ^ 3, (a 2 : ℚ) ^ 3, (a 3 : ℚ) ^ 3] P ≠ 0 →
        n ≤ N₀ := by
  have hE : 10 * Fintype.card (Fin 5) ≤ 120000 := by decide
  obtain ⟨P, hp, hom, hbound⟩ :=
    (uniformFormsBound (Fin 5) (Fin 8)).2 (Fin 8) idx 0 units 120000 hE
  obtain ⟨B, hB⟩ := hbound 1 one_pos
  have hfac : factor (Fin 5) (Fin 8) 120000 = 31 / 6 := by
    norm_num [factor]
  let K : ℝ := 35 * log 2 + 6 * B * cost 1 ℚ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp K)
  refine ⟨P, _, N₀, hp, hom, ?_⟩
  intro n a b h heval
  have hv : aeval (point a b ∘ idx 0) P ≠ 0 := by
    rw [aeval_eq_eval, show point a b ∘ idx 0 =
        ![(a 0 : ℚ) ^ 3, (b 0 : ℚ) ^ 3, (a 1 : ℚ) ^ 3, (a 2 : ℚ) ^ 3, (a 3 : ℚ) ^ 3] from by
      funext i
      fin_cases i <;>
        simp [idx, bits, idxOf, point, forms]]
    exact heval
  have ha : ∀ i, point a b i ≠ 0 := fun i => by
    unfold point
    exact_mod_cast (forms_pos h i).ne'
  have hs := (total_mean h).trans
    (hB ℚ (point a b) hv ha (basis_eq h) (chooseBasis b))
  rw [hfac] at hs
  have hrad := radical_point h
  have hge := height_ge h
  have hle_n : log (n : ℝ) ≤ K := by
    unfold K
    linarith
  have hexp : (n : ℝ) ≤ Real.exp K := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
    rw [← Real.exp_log hn]
    exact Real.exp_le_exp.mpr hle_n
  have hlt : (n : ℝ) < (N₀ : ℝ) := lt_of_le_of_lt hexp hN₀
  exact Nat.le_of_lt (by exact_mod_cast hlt)

def line5 (f : Fin 5 → Polynomial ℚ) :=
  eval₂Hom Polynomial.C f

lemma line5_eval (P : MvPolynomial (Fin 5) ℚ) (f : Fin 5 → Polynomial ℚ) (r : ℚ) :
    Polynomial.eval r (line5 f P) = eval (fun i => Polynomial.eval r (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line5]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i h => rw [map_mul, Polynomial.eval_mul, h, map_mul, eval_X]; simp [line5]

lemma line5_bound (P : MvPolynomial (Fin 5) ℚ) :
    ∃ k : ℕ, ∀ f : Fin 5 → Polynomial ℚ,
      (∀ i, (f i).natDegree ≤ 1) → (line5 f P).natDegree ≤ k := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun f _ => by simp [line5]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun f hf => ?_⟩
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (ha f hf) (hb f hf))
  | mul_X p i h =>
    obtain ⟨a, ha⟩ := h
    refine ⟨a + 1, fun f hf => ?_⟩
    rw [map_mul, show line5 f (X i) = f i by simp [line5]]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha f hf) (hf i))

lemma line5_interp (P : MvPolynomial (Fin 5) ℚ) (f : Fin 5 → Polynomial ℚ) (s : Finset ℕ)
    (hk : (line5 f P).natDegree < s.card)
    (h : ∀ a ∈ s, eval (fun j => Polynomial.eval ((a : ℚ) ^ 3) (f j)) P = 0) (t : ℚ) :
    eval (fun j => Polynomial.eval t (f j)) P = 0 := by
  have he : line5 f P = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (line5 f P)
      (f := fun i : s => (i.val : ℚ) ^ 3)
    · intro i j hij
      dsimp only at hij
      apply Subtype.ext
      have hnat : i.val ^ 3 = j.val ^ 3 := by
        exact_mod_cast hij
      exact Nat.pow_left_injective (by decide : 3 ≠ 0) hnat
    · intro i
      rw [line5_eval]
      exact h i.val i.property
    · simpa using hk
  rw [← line5_eval, he, Polynomial.eval_zero]

lemma exists_nonzero_sum {P : MvPolynomial (Fin 5) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hom : P.IsHomogeneous d) {n : ℕ} (hn : 0 < n) :
    ∃ w : Fin 5 → ℚ, w 0 + w 1 = (n : ℚ) ∧ eval w P ≠ 0 := by
  have hX : (X (0 : Fin 5) + X (1 : Fin 5) : MvPolynomial (Fin 5) ℚ) ≠ 0 := by
    intro h0
    have hc := congr_arg (eval (![1, 0, 0, 0, 0] : Fin 5 → ℚ)) h0
    norm_num at hc
  have hne : P * (X 0 + X 1) ≠ 0 := mul_ne_zero hp hX
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℚ, eval v (P * (X 0 + X 1)) ≠ 0 := by
    by_contra! h
    exact hne (MvPolynomial.funext fun v => by rw [h, map_zero])
  rw [map_mul, map_add, eval_X, eval_X] at hv
  have hv1 : v 0 + v 1 ≠ 0 := right_ne_zero_of_mul hv
  let c : ℚ := (n : ℚ) / (v 0 + v 1)
  have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hv1
  refine ⟨c • v, ?_, ?_⟩
  · change c * v 0 + c * v 1 = (n : ℚ)
    rw [← mul_add]
    exact div_mul_cancel₀ _ hv1
  · rw [hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero d hc) (left_ne_zero_of_mul hv)

lemma grid4_zero (P : MvPolynomial (Fin 5) ℚ) (k : ℕ)
    (hk : ∀ f : Fin 5 → Polynomial ℚ, (∀ i, (f i).natDegree ≤ 1) → (line5 f P).natDegree ≤ k)
    (n : ℚ) (w : Fin 5 → ℚ) (hw : w 0 + w 1 = n) {s : Finset ℕ} (hs : k < s.card)
    (h : ∀ a0 ∈ s, ∀ a1 ∈ s, ∀ a2 ∈ s, ∀ a3 ∈ s,
      eval ![(a0 : ℚ) ^ 3, n - (a0 : ℚ) ^ 3, (a1 : ℚ) ^ 3, (a2 : ℚ) ^ 3, (a3 : ℚ) ^ 3] P = 0) :
    eval w P = 0 := by
  have hw_eq : w = ![w 0, n - w 0, w 2, w 3, w 4] := by
    funext i
    fin_cases i <;> simp
    linarith
  rw [hw_eq]
  let f0 : Fin 5 → Polynomial ℚ :=
    ![Polynomial.X, Polynomial.C n - Polynomial.X,
      Polynomial.C (w 2), Polynomial.C (w 3), Polynomial.C (w 4)]
  have hf0 (r : ℚ) : (fun j => Polynomial.eval r (f0 j)) = ![r, n - r, w 2, w 3, w 4] := by
    funext i; fin_cases i <;> simp [f0]
  rw [← hf0 (w 0)]
  refine line5_interp P f0 s (lt_of_le_of_lt (hk f0 ?_) hs) ?_ (w 0)
  · intro i
    fin_cases i
    · simp [f0]
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp [f0]
    · simp [f0]
    · simp [f0]
  intro a0 ha0
  rw [hf0]
  let f1 : Fin 5 → Polynomial ℚ :=
    ![Polynomial.C ((a0 : ℚ) ^ 3), Polynomial.C (n - (a0 : ℚ) ^ 3),
      Polynomial.X, Polynomial.C (w 3), Polynomial.C (w 4)]
  have hf1 (r : ℚ) : (fun j => Polynomial.eval r (f1 j)) =
      ![(a0 : ℚ) ^ 3, n - (a0 : ℚ) ^ 3, r, w 3, w 4] := by
    funext i; fin_cases i <;> simp [f1]
  rw [← hf1 (w 2)]
  refine line5_interp P f1 s (lt_of_le_of_lt (hk f1 ?_) hs) ?_ (w 2)
  · intro i
    fin_cases i
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · simp [f1]
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
  intro a1 ha1
  rw [hf1]
  let f2 : Fin 5 → Polynomial ℚ :=
    ![Polynomial.C ((a0 : ℚ) ^ 3), Polynomial.C (n - (a0 : ℚ) ^ 3),
      Polynomial.C ((a1 : ℚ) ^ 3), Polynomial.X, Polynomial.C (w 4)]
  have hf2 (r : ℚ) : (fun j => Polynomial.eval r (f2 j)) =
      ![(a0 : ℚ) ^ 3, n - (a0 : ℚ) ^ 3, (a1 : ℚ) ^ 3, r, w 4] := by
    funext i; fin_cases i <;> simp [f2]
  rw [← hf2 (w 3)]
  refine line5_interp P f2 s (lt_of_le_of_lt (hk f2 ?_) hs) ?_ (w 3)
  · intro i
    fin_cases i
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · simp [f2]
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
  intro a2 ha2
  rw [hf2]
  let f3 : Fin 5 → Polynomial ℚ :=
    ![Polynomial.C ((a0 : ℚ) ^ 3), Polynomial.C (n - (a0 : ℚ) ^ 3),
      Polynomial.C ((a1 : ℚ) ^ 3), Polynomial.C ((a2 : ℚ) ^ 3), Polynomial.X]
  have hf3 (r : ℚ) : (fun j => Polynomial.eval r (f3 j)) =
      ![(a0 : ℚ) ^ 3, n - (a0 : ℚ) ^ 3, (a1 : ℚ) ^ 3, (a2 : ℚ) ^ 3, r] := by
    funext i; fin_cases i <;> simp [f3]
  rw [← hf3 (w 4)]
  refine line5_interp P f3 s (lt_of_le_of_lt (hk f3 ?_) hs) ?_ (w 4)
  · intro i
    fin_cases i
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · exact (Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)
    · simp [f3]
  intro a3 ha3
  rw [hf3]
  exact h a0 ha0 a1 ha1 a2 ha2 a3 ha3

end Goldbach.CubicFibre

end

theorem Conjectures.Goldbach.AlpogeResearchCubicFibreUniform : (by
  classical
  exact
    ∃ C : ℕ, ∀ n : ℕ,
     ((Finset.Icc 1 n).filter fun a => ∃ b : ℕ, a ≤ b ∧ a.Coprime b ∧ a^3+b^3=n).card ≤ C) := by
  classical
  obtain ⟨P, d, N₀, hp, hom, hbound⟩ := Goldbach.CubicFibre.uniform_bound_n
  obtain ⟨k, hk⟩ := Goldbach.CubicFibre.line5_bound P
  refine ⟨max N₀ k, fun n => ?_⟩
  let S := (Finset.Icc 1 n).filter fun a => ∃ b : ℕ, a ≤ b ∧ a.Coprime b ∧ a ^ 3 + b ^ 3 = n
  change S.card ≤ max N₀ k
  by_cases hn : n ≤ N₀
  · have h1 : S.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 n).card = n := by simp
    omega
  · push Not at hn
    have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le N₀) hn
    by_contra hcard
    push Not at hcard
    have hk_lt : k < S.card := lt_of_le_of_lt (le_max_right N₀ k) hcard
    obtain ⟨w, hw_sum, hw_ne⟩ := Goldbach.CubicFibre.exists_nonzero_sum hp hom hn_pos
    have hnotall : ¬ ∀ a0 ∈ S, ∀ a1 ∈ S, ∀ a2 ∈ S, ∀ a3 ∈ S,
        MvPolynomial.eval
          ![(a0 : ℚ) ^ 3, (n : ℚ) - (a0 : ℚ) ^ 3, (a1 : ℚ) ^ 3, (a2 : ℚ) ^ 3, (a3 : ℚ) ^ 3]
          P = 0 :=
      fun hall => hw_ne (Goldbach.CubicFibre.grid4_zero P k hk (n : ℚ) w hw_sum hk_lt hall)
    push Not at hnotall
    obtain ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, heval⟩ := hnotall
    have mkRep : ∀ a ∈ S, ∃ b : ℕ, Goldbach.CubicFibre.Rep n a b := by
      intro a ha
      obtain ⟨hmem, b, hle, hcop, heq⟩ := Finset.mem_filter.mp ha
      obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hmem
      exact ⟨b, ⟨Nat.succ_le_iff.mp h1, hle, hcop, heq⟩⟩
    obtain ⟨b0, hb0⟩ := mkRep a0 ha0
    obtain ⟨b1, hb1⟩ := mkRep a1 ha1
    obtain ⟨b2, hb2⟩ := mkRep a2 ha2
    obtain ⟨b3, hb3⟩ := mkRep a3 ha3
    let a : Fin 4 → ℕ := ![a0, a1, a2, a3]
    let b : Fin 4 → ℕ := ![b0, b1, b2, b3]
    have hrep : ∀ j : Fin 4, Goldbach.CubicFibre.Rep n (a j) (b j) := by
      intro j
      fin_cases j
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
    have hb0_eq : (b 0 : ℚ) ^ 3 = (n : ℚ) - (a 0 : ℚ) ^ 3 := by
      have hq : (a 0 : ℚ) ^ 3 + (b 0 : ℚ) ^ 3 = (n : ℚ) := by exact_mod_cast hb0.eq
      linarith
    have heval' : MvPolynomial.eval
        ![(a 0 : ℚ) ^ 3, (b 0 : ℚ) ^ 3, (a 1 : ℚ) ^ 3, (a 2 : ℚ) ^ 3, (a 3 : ℚ) ^ 3] P ≠ 0 := by
      rw [hb0_eq]
      exact heval
    have hle : n ≤ N₀ := hbound hrep heval'
    omega
