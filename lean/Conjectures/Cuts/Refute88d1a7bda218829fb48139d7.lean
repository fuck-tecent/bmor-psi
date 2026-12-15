import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity

private def bad (x d : ℕ) : Bool :=
  1 < d && d < x && x % d == 0

private theorem good {x : ℕ} (h : Nat.Prime x) (d : ℕ) : bad x d = false := by
  by_contra! e
  simp [bad] at e
  rcases e with ⟨a,b,c⟩
  have := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero c)
  omega

private def scan (x : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (bad x d || bad (2133376-x) d) && scan (x+1) ds

private theorem scanned (ds : List ℕ) (x p : ℕ) (hp : Nat.Prime p)
    (hq : Nat.Prime (2133376-p)) (h : scan x ds = true)
    (a : x ≤ p) (b : p < x + ds.length) : False := by
  induction ds generalizing x with
  | nil => simp at b; omega
  | cons d ds ih =>
    rw [scan, Bool.and_eq_true] at h
    simp only [List.length_cons] at b
    by_cases e : x = p
    · subst x
      simp [good hp, good hq] at h
    exact ih (x+1) h.2 (by omega) (by omega)

private def rows (x : ℕ) : List (List ℕ) → Bool
  | [] => true
  | ds :: rest => (ds.length == 14) && scan x ds && rows (x+33614) rest

private theorem excluded (rs : List (List ℕ)) (x p t : ℕ) (hp : Nat.Prime p)
    (hq : Nat.Prime (2133376-p)) (h : rows x rs = true)
    (ht : t < rs.length) (a : x + 33614*t ≤ p) (b : p < x + 33614*t + 14) : False := by
  induction rs generalizing x t with
  | nil => simp at ht
  | cons ds rs ih =>
    simp only [rows, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons] at ht
    cases t with
    | zero => exact scanned ds x p hp hq h.1.2 (by omega) (by omega)
    | succ t => exact ih (x+33614) t h.2 (by omega) (by omega) (by omega)

private def data0 : List (List ℕ) := [[2, 3, 2, 43, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3], [2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 109, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13], [2, 3, 2, 3, 2, 1327, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3], [2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3], [2, 3, 2, 97, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13], [2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 11, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 43], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 449, 2, 3, 2, 3, 2, 31, 2, 3, 2, 3], [2, 59, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 691, 2, 3, 2, 3, 2, 19, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11], [2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3], [2, 31, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3], [2, 3, 2, 179, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 41], [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 971, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 41], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 29, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3], [2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5]]
private theorem check0 : rows 14 data0 = true := by rfl

private def data1 : List (List ℕ) := [[2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13], [2, 3, 2, 3, 2, 181, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3], [2, 13, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 13, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13], [2, 3, 2, 3, 2, 23, 2, 3, 2, 3, 2, 53, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 157, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 19], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 271, 2, 3, 2, 3, 2, 113, 2, 3, 2, 3], [2, 103, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 101, 2, 3, 2, 3, 2, 11, 2, 3], [2, 3, 2, 29, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 43], [2, 3, 2, 3, 2, 239, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3], [2, 59, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 337, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11], [2, 3, 2, 3, 2, 89, 2, 3, 2, 3, 2, 43, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 719, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 17], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 17, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3], [2, 223, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 157, 2, 3], [2, 3, 2, 599, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29], [2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3]]
private theorem check1 : rows 700 data1 = true := by rfl

private def data3 : List (List ℕ) := [[2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 29], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 97, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3], [2, 311, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 79, 2, 3, 2, 3, 2, 17, 2, 3], [2, 3, 2, 37, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11], [2, 3, 2, 3, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 3], [2, 53, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3], [2, 3, 2, 59, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 599], [2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 47, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 37, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 59], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 661, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3], [2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 163, 2, 3], [2, 3, 2, 43, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 137], [2, 3, 2, 3, 2, 19, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 193, 2, 3, 2, 3], [2, 373, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 23, 2, 3], [2, 3, 2, 17, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 727], [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 41, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 19, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13]]
private theorem check3 : rows 2072 data3 = true := by rfl

private def data5 : List (List ℕ) := [[2, 3, 2, 3, 2, 433, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 37, 2, 3, 2, 3], [2, 29, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3], [2, 3, 2, 239, 2, 3, 2, 3, 2, 113, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 43], [2, 3, 2, 3, 2, 467, 2, 3, 2, 3, 2, 11, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 17], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 17, 2, 3, 2, 3, 2, 71, 2, 3, 2, 3], [2, 359, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 181, 2, 3, 2, 3, 2, 43, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 23], [2, 3, 2, 3, 2, 67, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3], [2, 19, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 29, 2, 3], [2, 3, 2, 47, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 521], [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13], [2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 109, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3], [2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5], [2, 3, 2, 3, 2, 13, 2, 3, 2, 3, 2, 643, 2, 3], [2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3], [2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11], [2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3], [2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3]]
private theorem check5 : rows 3444 data5 = true := by rfl

private theorem restrictDigit (p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (2133376-p))
    (lim : p < 1048576) (a : p / 14 % 7 = 1) (b : p / 98 % 7 = 0)
    (d : p / 4802 % 7 = 0) :
    p / 686 % 7 = 2 ∨ p / 686 % 7 = 4 ∨ p / 686 % 7 = 6 := by
  have ht : p / 33614 < 32 := by omega
  by_contra e
  have h : p / 686 % 7 = 0 ∨ p / 686 % 7 = 1 ∨ p / 686 % 7 = 3 ∨ p / 686 % 7 = 5 := by omega
  rcases h with h|h|h|h
  · exact excluded _ _ p (p / 33614) hp hq check0 ht (by omega) (by omega)
  · exact excluded _ _ p (p / 33614) hp hq check1 ht (by omega) (by omega)
  · exact excluded _ _ p (p / 33614) hp hq check3 ht (by omega) (by omega)
  · exact excluded _ _ p (p / 33614) hp hq check5 ht (by omega) (by omega)

private theorem idem7 (x : ℕ) (h : x*x % 7 = x) : x = 0 ∨ x = 1 := by
  have e : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem matrix7 (a b c d u : ℕ) (hu : u = (c+1) % 7)
    (hb : b < 7)
    (h : (a*a+b*c) % 7 = a) (i : (a*a+b*u) % 7 = a)
    (j : (u*a+d*c) % 7 = u) (k : (c*a+d*u) % 7 = c)
    (m : (u*b+d*d) % 7 = d) : a = 1 ∧ b = 0 ∧ d = 0 := by
  subst u
  have ib : b*((c+1) % 7) % 7 = b*(c+1) % 7 := Nat.mul_mod_mod _ _ _
  rw [Nat.mul_add, Nat.mul_one] at ib
  have bz : b = 0 := by omega
  subst b
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h m
  have ha := idem7 a h
  have hd := idem7 d m
  rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one] at j k <;> omega

theorem Conjectures.Cuts.Refute88d1a7bda218829fb48139d7 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Ico 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        ∀ l ∈ Finset.Icc 5 (k/3), Nat.Prime l →
          let A := fun p i : ℕ => p/(2*l^(i+1)) % l
          let M := fun (U V : ℕ → ℕ) (i : ℕ) =>
            (U (2*(i/2))*V (i % 2) + U (2*(i/2)+1)*V (2+i % 2)) % l
          ∀ C : ℕ → ℕ, (∀ i < 4, C i < l ∧ M C C i = 0) → (∃ i < 4, C i ≠ 0) →
            ∃ p ∈ P, ∃ q ∈ P, ∀ i < 4,
              M (A p) (A q) i = A p i ∧ M (A q) (A p) i = A q i ∧
              A p i = (A q i + C i) % l) := by
  intro H
  let C : ℕ → ℕ := fun i => if i = 2 then 1 else 0
  obtain ⟨p,hp,q,hq,h⟩ := H 21 (by omega) 2133376 (by change 2097152 ≤ _; omega)
    (by change _ < 4194304; omega) ⟨1066688,rfl⟩ 7
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) (by decide) C
    (by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> unfold C <;> decide)
    ⟨2, by omega, by unfold C; decide⟩
  obtain ⟨hp',pp,np⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq',pq,nq⟩ := Finset.mem_filter.mp hq
  let A := fun x i : ℕ => x / (2*7^(i+1)) % 7
  have same (i : ℕ) (hi : i < 4) (ne : i ≠ 2) : A p i = A q i := by
    have e : A p i = (A q i + C i) % 7 := (h i hi).2.2
    simpa [C, ne, A] using e
  have e0 := same 0 (by omega) (by omega)
  have e1 := same 1 (by omega) (by omega)
  have e3 := same 3 (by omega) (by omega)
  have e2 : A p 2 = (A q 2 + 1) % 7 := (h 2 (by omega)).2.2
  have f : (A p 0*A q 0 + A p 1*A q 2) % 7 = A p 0 := (h 0 (by omega)).1
  have g : (A q 0*A p 0 + A q 1*A p 2) % 7 = A q 0 := (h 0 (by omega)).2.1
  have j : (A p 2*A q 0 + A p 3*A q 2) % 7 = A p 2 := (h 2 (by omega)).1
  have k : (A q 2*A p 0 + A q 3*A p 2) % 7 = A q 2 := (h 2 (by omega)).2.1
  have m : (A p 2*A q 1 + A p 3*A q 3) % 7 = A p 3 := (h 3 (by omega)).1
  rw [e0,e1] at f
  rw [e0] at g k
  rw [e3] at j m
  obtain ⟨a,b,d⟩ := matrix7 _ _ _ _ _ e2 (Nat.mod_lt _ (by omega)) f g j k m
  have rp := restrictDigit p pp np (Finset.mem_Ico.mp hp').2 (e0.trans a) (e1.trans b) (e3.trans d)
  have rq := restrictDigit q pq nq (Finset.mem_Ico.mp hq').2 a b d
  change p / 686 % 7 = (q / 686 % 7 + 1) % 7 at e2
  clear * - rp rq e2
  omega
