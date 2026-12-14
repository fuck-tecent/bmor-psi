import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Residues

/-
Center each divisibility test by its mean. Keep track of the residues attached to the active
primes of a walk. The weighted row bound accounts separately for inserting a prime and
revisiting one.
-/

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

abbrev Move := Pair × Bool

structure Board where
  primes : Finset Poly
  row : Poly → Poly → Finset Move
  dest : Poly → Poly → Move → Poly

structure Tight (G : Board) (n m : ℕ) (D R : ℝ) : Prop where
  pos : 0 ≤ D
  large : 1 ≤ R
  mass_le : mass G.primes ≤ R ^ 2
  packet : Packet G.primes
  small : ∀ s ⊆ G.primes, s.card ≤ m → mass s ≤ 1
  degree : ∀ s ⊆ G.primes, s.card ≤ m → (pack s).natDegree ≤ n
  count : ∀ z, ∀ p ∈ G.primes, ((G.row z p).card : ℝ) ≤ D
  coll : ∀ z, ∀ p ∈ G.primes, ∀ q ∈ G.primes, q ≠ p → ∀ b : Poly,
    ((G.row z p).filter (fun a => q ∣ G.dest z p a - b)).card * ((m : ℝ) + 1) ≤ D

def matchesAt (s : Finset Poly) (b : Poly → Poly) (z : Poly) : ℝ :=
  ∑ q ∈ s, flag (q ∣ z - b q)

def wt (R : ℝ) (s : Finset Poly) : ℝ := ∏ p ∈ s, rho p / R

def basis (s : Finset Poly) (b : Poly → Poly) (x : Poly) : ℝ :=
  ∏ p ∈ s, fluct p (b p) x

def walk (G : Board) (t : Poly → ℝ) : ℕ → Poly → Poly → ℝ
  | 0, z, _ => t z
  | k + 1, z, x => ∑ p ∈ G.primes, ∑ a ∈ G.row z p,
      fluct p z x * walk G t k (G.dest z p a) x

theorem basis_avg {s : Finset Poly} (b : Poly → Poly) {n : ℕ}
    (hs : Packet s) (hd : (pack s).natDegree ≤ n) (hne : s.Nonempty) :
    avg n (basis s b) = 0 := by
  obtain ⟨p,hp⟩ := hne
  unfold basis
  rw [avg_prod hs hd (f := fun p => fluct p (b p)) (fun p _ => local_fluct _ _)]
  exact prod_eq_zero hp (avg_fluct (hs p hp).1
    ((natDegree_le_of_dvd (dvd_prod_of_mem id hp) hs.monic.ne_zero).trans hd) _)

theorem matches_pos (s : Finset Poly) (b : Poly → Poly) (z : Poly) : 0 ≤ matchesAt s b z :=
  sum_nonneg fun _ _ => flag_pos _

theorem wt_pos {R : ℝ} (hR : 0 < R) (s : Finset Poly) : 0 < wt R s :=
  prod_pos fun p _ => div_pos (rho_pos p) hR

theorem matches_erase {s : Finset Poly} {p : Poly} (hp : p ∈ s)
    (b : Poly → Poly) (z : Poly) :
    matchesAt (s.erase p) b z + flag (p ∣ z - b p) = matchesAt s b z :=
  sum_erase_add _ _ hp

theorem matches_insert {s : Finset Poly} {p : Poly} (hp : p ∉ s)
    (b : Poly → Poly) (z y : Poly) :
    matchesAt (insert p s) (Function.update b p z) y =
      flag (p ∣ y - z) + matchesAt s b y := by
  rw [matchesAt, sum_insert hp, Function.update_self]
  congr 1
  apply sum_congr rfl
  intro q hq
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)]

theorem basis_insert {s : Finset Poly} {p : Poly} (hp : p ∉ s)
    (b : Poly → Poly) (z x : Poly) :
    basis (insert p s) (Function.update b p z) x = fluct p z x * basis s b x := by
  rw [basis, prod_insert hp, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro q hq
  rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)]

theorem fluct_twice (p z b x : Poly) :
    fluct p z x * fluct p b x =
    (flag (p ∣ z - b) - rho p) * fluct p b x - rho p * fluct p z x +
    rho p * (flag (p ∣ z - b) - rho p) := by
  have he : hit p z x * hit p b x = flag (p ∣ z - b) * hit p b x := by
    unfold hit
    by_cases hb : p ∣ x + b
    · rw [show (p ∣ x + z) = (p ∣ z - b) from propext
        (dvd_congr_sub (by simpa only [show x + z - (z - b) = x + b by ring] using hb))]
    · rw [flag_no hb, mul_zero, mul_zero]
  unfold fluct
  linear_combination he

theorem basis_twice {s : Finset Poly} {p : Poly} (hp : p ∈ s)
    (b : Poly → Poly) (z x : Poly) :
    basis s b x * fluct p z x =
    (flag (p ∣ z - b p) - rho p) * basis s b x -
      rho p * basis s (Function.update b p z) x +
      rho p * (flag (p ∣ z - b p) - rho p) * basis (s.erase p) b x := by
  have he := basis_insert (notMem_erase p s) b z x
  rw [insert_erase hp] at he
  have hf : basis s b x = fluct p (b p) x * basis (s.erase p) b x :=
    (mul_prod_erase _ _ hp).symm
  rw [he,hf]
  linear_combination basis (s.erase p) b x * fluct_twice p z (b p) x

variable {G : Board} {n m : ℕ} {D R : ℝ}

theorem Tight.row_sum (h : Tight G n m D R) (z : Poly) {p : Poly} (hp : p ∈ G.primes)
    {s : Finset Poly} (hs : s ⊆ G.primes) (hm : s.card ≤ m) (b : Poly → Poly) :
    ∑ a ∈ G.row z p, (2 + matchesAt s b (G.dest z p a)) ≤ 4 * D := by
  have hc := h.count z p hp
  have hD := h.pos
  have hm' : (s.card : ℝ) ≤ m := by exact_mod_cast hm
  have he (q : Poly) (hq : q ∈ s) :
      ∑ a ∈ G.row z p, flag (q ∣ G.dest z p a - b q) ≤
        D / (m + 1 : ℝ) + flag (q = p) * D := by
    rw [flag_card]
    by_cases he : q = p
    · rw [flag_yes he, one_mul]
      have hle : (((G.row z p).filter (fun a => q ∣ G.dest z p a - b q)).card : ℝ) ≤
          (G.row z p).card := by exact_mod_cast card_filter_le _ _
      exact (hle.trans hc).trans (le_add_of_nonneg_left (by positivity))
    · rw [flag_no he, zero_mul, add_zero]
      exact (le_div_iff₀ (by positivity)).mpr (h.coll z p hp q (hs hq) he (b q))
  unfold matchesAt
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  apply le_trans (add_le_add le_rfl (sum_le_sum he))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, flag_card]
  have h1 : (s.card : ℝ) * (D / (m + 1 : ℝ)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm D]
    exact mul_le_mul_of_nonneg_right (by linarith) hD
  have h2 : ((s.filter (fun q => q = p)).card : ℝ) ≤ 1 := by
    have hh : s.filter (fun q => q = p) ⊆ {p} := by
      intro q hq
      exact mem_singleton.mpr (mem_filter.mp hq).2
    exact_mod_cast (card_le_card hh).trans (card_singleton _).le
  linarith [mul_le_mul_of_nonneg_right h2 hD]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

def toll (R : ℝ) (s : Finset Poly) (b : Poly → Poly) (z p : Poly) : ℝ :=
  rho p / R + 3 * R * (flag (p ∈ s) * (flag (p ∣ z - b p) + rho p))

theorem toll_pos {R : ℝ} (hR : 0 < R) (s : Finset Poly) (b : Poly → Poly) (z p : Poly) :
    0 ≤ toll R s b z p := by
  unfold toll
  have := rho_pos p
  have := flag_pos (p ∈ s)
  have := flag_pos (p ∣ z - b p)
  positivity

theorem Tight.tolls {G : Board} {n m : ℕ} {D R : ℝ} (h : Tight G n m D R)
    {s : Finset Poly} (hs : s ⊆ G.primes) (hm : s.card ≤ m)
    (b : Poly → Poly) (z : Poly) :
    ∑ p ∈ G.primes, toll R s b z p ≤ 4 * R * (1 + matchesAt s b z) := by
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one h.large
  have hd : mass G.primes / R ≤ R := (div_le_iff₀ hR).mpr (by rw [← sq]; exact h.mass_le)
  have he : G.primes.filter (fun p => p ∈ s) = s := by
    ext p
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  unfold toll
  rw [sum_add_distrib, ← sum_div, ← mul_sum, flag_sum, he, sum_add_distrib]
  change mass G.primes / R + 3 * R * (matchesAt s b z + mass s) ≤ _
  linarith [mul_le_mul_of_nonneg_left (h.small s hs hm) hR.le,
    mul_nonneg hR.le (matches_pos s b z)]

theorem active_toll {R : ℝ} (hR : 1 ≤ R) {s : Finset Poly} {p : Poly} (hp : p ∈ s)
    (b : Poly → Poly) (z : Poly) :
    |flag (p ∣ z - b p) - rho p| + rho p + R * |flag (p ∣ z - b p) - rho p| ≤
      toll R s b z p := by
  have hr := rho_pos p
  have hf := flag_pos (p ∣ z - b p)
  have ha := abs_sub_le_iff.mpr (show flag (p ∣ z - b p) - rho p ≤
    flag (p ∣ z - b p) + rho p ∧ rho p - flag (p ∣ z - b p) ≤
    flag (p ∣ z - b p) + rho p from ⟨by linarith,by linarith⟩)
  have hR' : 0 < R := by linarith
  unfold toll
  rw [flag_yes hp, one_mul]
  linarith [mul_le_mul_of_nonneg_left ha hR'.le,
    mul_le_mul_of_nonneg_right hR (add_nonneg hf hr.le), div_pos hr hR']

theorem abs_three (a b c : ℝ) :
    |a - b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)

theorem step_bound {n : ℕ} {Q R : ℝ} (hQ : 0 ≤ Q) (hR : 1 ≤ R)
    (f : Poly → ℝ) (p z y : Poly) (s : Finset Poly) (b : Poly → Poly)
    (h : ∀ t ⊆ insert p s, ∀ c : Poly → Poly,
      |avg n (fun x => basis t c x * f x)| ≤ Q * (1 + matchesAt t c y) * wt R t) :
    |avg n (fun x => basis s b x * (fluct p z x * f x))| ≤
      Q * (2 + matchesAt s b y) * wt R s * toll R s b z p := by
  have hr := rho_pos p
  have hR' : 0 < R := by linarith
  let B := Q * (2 + matchesAt s b y)
  have hB : 0 ≤ B := mul_nonneg hQ (by linarith [matches_pos s b y])
  have ht := wt_pos hR' s
  have hu (t : Finset Poly) (hs : t ⊆ insert p s) (c : Poly → Poly)
      (hm : matchesAt t c y ≤ 1 + matchesAt s b y) :
      |avg n (fun x => basis t c x * f x)| ≤ B * wt R t := by
    exact (h t hs c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hQ) (wt_pos hR' t).le)
  by_cases hp : p ∈ s
  · have he := matches_erase hp b y
    have h₁ := hu s (subset_insert _ _) b (by linarith)
    have h₂ := hu s (subset_insert _ _) (Function.update b p z) (by
      have hh := matches_insert (notMem_erase p s) b z y
      rw [insert_erase hp] at hh
      linarith [flag_pos (p ∣ y - b p), flag_le (p ∣ y - z)])
    have h₃ := hu (s.erase p) ((erase_subset _ _).trans (subset_insert _ _)) b
      (by linarith [flag_pos (p ∣ y - b p)])
    have hw : rho p * wt R (s.erase p) = R * wt R s := by
      have hw' : rho p / R * wt R (s.erase p) = wt R s := mul_prod_erase _ _ hp
      rw [← hw']
      field_simp
    have hlin (x : Poly) : basis s b x * (fluct p z x * f x) =
        (flag (p ∣ z - b p) - rho p) * (basis s b x * f x) -
        rho p * (basis s (Function.update b p z) x * f x) +
        (rho p * (flag (p ∣ z - b p) - rho p)) * (basis (s.erase p) b x * f x) := by
      rw [← mul_assoc, basis_twice hp]
      ring
    simp only [hlin]
    rw [avg_add, avg_sub, avg_smul, avg_smul, avg_smul]
    apply le_trans (abs_three _ _ _)
    rw [abs_mul, abs_mul (rho p), abs_mul (rho p * _), abs_mul, abs_of_pos hr]
    apply le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ hr.le))
      (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hr.le (abs_nonneg _))))
    apply le_trans _ (mul_le_mul_of_nonneg_left (active_toll hR hp b z) (mul_nonneg hB ht.le))
    change _ ≤ B * wt R s * _
    apply le_of_eq
    linear_combination B * |flag (p ∣ z - b p) - rho p| * hw
  · have he (x : Poly) : basis s b x * (fluct p z x * f x) =
        basis (insert p s) (Function.update b p z) x * f x := by
      rw [basis_insert hp, mul_left_comm, ← mul_assoc]
    simp only [he]
    apply le_trans (hu (insert p s) (Subset.refl _) (Function.update b p z) (by
      rw [matches_insert hp]; exact add_le_add (flag_le _) le_rfl))
    have hw : wt R (insert p s) = rho p / R * wt R s := prod_insert hp
    rw [hw, toll, flag_no hp, zero_mul, mul_zero, add_zero]
    dsimp [B]
    exact le_of_eq (by ring)

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {G : Board} {n m : ℕ} {D R : ℝ}

theorem Tight.weighted_walk (h : Tight G n m D R)
    {t : Poly → ℝ} (ht : ∀ z, |t z| ≤ 1)
    (k : ℕ) (z : Poly) (s : Finset Poly) (b : Poly → Poly)
    (hs : s ⊆ G.primes) (hm : s.card + k ≤ m) :
    |avg n (fun x => basis s b x * walk G t k z x)| ≤
    (16 * D * R) ^ k * (1 + matchesAt s b z) * wt R s := by
  have hD := h.pos
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one h.large
  have hw := wt_pos hR s
  induction k generalizing z s b with
  | zero =>
    by_cases hne : s.Nonempty
    · simp only [walk, avg_mul, basis_avg b (h.packet.sub hs) (h.degree s hs hm) hne,
        zero_mul, abs_zero, pow_zero, one_mul]
      have := matches_pos s b z
      positivity
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simpa only [walk, basis, wt, matchesAt, prod_empty, sum_empty, add_zero, pow_zero,
        one_mul, mul_one, avg_const] using ht z
  | succ k ih =>
    let Q := (16 * D * R) ^ k
    have hQ : 0 ≤ Q := by unfold Q; positivity
    let B := Q * (4 * D) * wt R s
    have hB : 0 ≤ B := by unfold B; positivity
    have hpbound (p : Poly) (hp : p ∈ G.primes) :
        |avg n (fun x => basis s b x * ∑ a ∈ G.row z p,
          fluct p z x * walk G t k (G.dest z p a) x)| ≤ B * toll R s b z p := by
      let f := fun a x => basis s b x * (fluct p z x * walk G t k (G.dest z p a) x)
      simp only [mul_sum]
      rw [avg_sum n (G.row z p) f]
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply le_trans (b := ∑ a ∈ G.row z p, Q * (2 + matchesAt s b (G.dest z p a)) *
          wt R s * toll R s b z p)
      · refine sum_le_sum fun a _ => step_bound hQ h.large (walk G t k (G.dest z p a))
          p z (G.dest z p a) s b ?_
        intro u hu c
        have hc := (card_le_card hu).trans (card_insert_le p s)
        exact ih _ u c (hu.trans (insert_subset hp hs)) (by omega) (wt_pos hR _)
      · rw [← sum_mul, ← sum_mul, ← mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.row_sum z hp hs (by omega) b) hQ) hw.le)
          (toll_pos hR _ _ _ _)
    let F := fun p x => basis s b x * ∑ a ∈ G.row z p,
      fluct p z x * walk G t k (G.dest z p a) x
    simp only [walk]
    have he (x : Poly) : basis s b x * (∑ p ∈ G.primes, ∑ a ∈ G.row z p,
        fluct p z x * walk G t k (G.dest z p a) x) = ∑ p ∈ G.primes, F p x := mul_sum _ _ _
    simp only [he]
    rw [avg_sum n G.primes F]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum hpbound)
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (h.tolls hs (by omega) b z) hB)
    unfold B Q
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem Tight.walk_bound (h : Tight G n m D R) {t : Poly → ℝ} (ht : ∀ z, |t z| ≤ 1)
    (z : Poly) : |avg n (walk G t m z)| ≤ (16 * D * R) ^ m := by
  simpa only [basis, wt, matchesAt, prod_empty, sum_empty, add_zero, one_mul, mul_one] using
    h.weighted_walk ht m z ∅ (fun _ => 0) (empty_subset _) (by simp only [card_empty,zero_add,le_refl])

end

end F3Chowla

end
