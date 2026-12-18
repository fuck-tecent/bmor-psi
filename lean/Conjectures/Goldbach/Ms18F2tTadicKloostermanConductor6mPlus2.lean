import Mathlib
open Polynomial Finset
noncomputable section
namespace TadicSix
variable {F : Type} [Field F] {n k : ℕ}

def P (c : Fin n → F) : F[X] := ∑ i, C (c i) * X ^ i.val

lemma pc (c : Fin n → F) (i : Fin n) : (P c).coeff i.val = c i := by
  rw [P, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right (fun h => hj (Fin.ext h.symm))]
  · simp

def vec (n : ℕ) (p : F[X]) : Fin n → F := fun i => p.coeff i.val

lemma truncD (n : ℕ) (p : F[X]) : X ^ n ∣ P (vec n p) - p := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub, pc _ (⟨i,hi⟩ : Fin n)]
  exact sub_self _

def good (c : Fin n → F) := (P c).coeff 0 ≠ 0

lemma cop {c : Fin n → F} (hc : good c) : IsCoprime (X ^ n) (P c) :=
  (irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hc)).pow_left

lemma existsInv {c : Fin n → F} (hc : good c) : ∃ d : F[X], X ^ n ∣ P c * d - 1 := by
  obtain ⟨a,b,h⟩ := cop hc
  exact ⟨b,-a,by linear_combination h⟩

open Classical in
def D (c : Fin n → F) : F[X] := if h : good c then (existsInv h).choose else 0

lemma dinv {c : Fin n → F} (hc : good c) : X ^ n ∣ P c * D c - 1 := by
  rw [D, dite_eq_left hc]
  exact (existsInv hc).choose_spec

lemma uniq {c : Fin n → F} (hc : good c) {p : F[X]} (hp : X ^ n ∣ P c * p - 1) :
    X ^ n ∣ p - D c := by
  apply (cop hc).dvd_of_dvd_mul_left
  convert dvd_sub hp (dinv hc) using 1
  ring

lemma low {p q : F[X]} (h : X ^ n ∣ p - q) (hk : k < n) :
    p.coeff k = q.coeff k := by
  exact sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp h k hk)

lemma lower {p : F[X]} (h : X ^ n ∣ p) (hk : k ≤ n) : X ^ k ∣ p :=
  dvd_trans (pow_dvd_pow X hk) h

lemma swapD {p q : F[X]} (h : X ^ n ∣ p * q - 1) (hk : k ≤ n)
    (hp : X ^ k ∣ p - 1) : X ^ k ∣ q - 1 := by
  convert dvd_sub (lower h hk) (dvd_mul_of_dvd_left hp q) using 1
  ring

variable [CharP F 2]
lemma squareOdd (p : F[X]) (j : ℕ) (hj : ¬ 2 ∣ j) : (p ^ 2).coeff j = 0 := by
  rw [← p.map_frobenius_expand 2, map_expand, coeff_expand (by decide : 0 < 2), ite_eq_right hj]

variable [Fintype F] [Algebra (ZMod 2) F]
def psi (a : F) : ℤ := if Algebra.trace (ZMod 2) F a = 0 then 1 else -1

lemma flip (x y : F) (h : Algebra.trace (ZMod 2) F (y - x) ≠ 0) :
    psi x + psi y = 0 := by
  rw [map_sub] at h
  unfold psi
  generalize Algebra.trace (ZMod 2) F x = a at *
  generalize Algebra.trace (ZMod 2) F y = b at *
  revert h
  fin_cases a <;> fin_cases b <;> decide

lemma witness (a : F) (ha : a ≠ 0) :
    ∃ b : F, Algebra.trace (ZMod 2) F (b * a ^ 2) ≠ 0 := by
  by_contra! h
  apply pow_ne_zero 2 ha
  apply (traceForm_nondegenerate (ZMod 2) F).1
  intro b
  rw [Algebra.traceForm_apply, mul_comm]
  exact h b

section
omit [Fintype F] [Algebra (ZMod 2) F]
def shift (c : Fin n → F) (h : ℕ) (b : F) := vec n (P c + X ^ h * C b)

lemma shifted (c : Fin n → F) (h : ℕ) (b : F) :
    X ^ n ∣ P (shift c h b) - (P c + X ^ h * C b) := truncD _ _

lemma twice (c : Fin n → F) (h : ℕ) (b : F) : shift (shift c h b) h b = c := by
  funext i
  unfold shift vec
  rw [coeff_add, pc, coeff_add, pc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma stable {c : Fin n → F} (hc : good c) {h : ℕ} (hh : k < h) (hn : h < n) (b : F) :
    good (shift c h b) ∧ X ^ (k+1) ∣ D (shift c h b) - D c := by
  have e : X ^ (k+1) ∣ P (shift c h b) - P c := by
    convert dvd_add (lower (shifted c h b) (by omega : k+1 ≤ n))
      (lower (dvd_mul_right (X ^ h) (C b)) hh) using 1
    ring
  have g : good (shift c h b) := by
    unfold good
    rw [low e (Nat.zero_lt_succ k)]
    exact hc
  refine ⟨g, ?_⟩
  apply ((irreducible_X.coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hc)).pow_left
    (m := k+1)).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_sub (lower (dinv g) (by omega : k+1 ≤ n))
    (lower (dinv hc) (by omega : k+1 ≤ n))) (dvd_mul_of_dvd_left e (D (shift c h b))) using 1
  ring

set_option maxHeartbeats 800000 in
lemma diff {p q d e t : F[X]} (a : X ^ n ∣ p*d - 1) (b : X ^ n ∣ q*e - 1)
    (s : X ^ n ∣ q - (p+t)) (r : X ^ n ∣ (t*d)^2 * (e-1)) :
    X ^ n ∣ ((q+e)-(p+d)) - (t*(d-1)^2 + (t*d)^2) := by
  have u : X ^ n ∣ e-d+t*d*e := by
    convert dvd_sub (dvd_sub (dvd_mul_of_dvd_left b d) (dvd_mul_of_dvd_left a e))
      (dvd_mul_of_dvd_left s (d*e)) using 1
    ring
  have v : (d-1)^2 = 1-d^2 := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, one_pow, CharTwo.sub_eq_add, add_comm]
  rw [v]
  convert dvd_add (dvd_add s (dvd_mul_of_dvd_left u (1-t*d))) r using 1
  ring

def phase (c : Fin n → F) := (P c + D c).coeff (n-1)

set_option maxHeartbeats 600000 in
lemma delta {c : Fin n → F} (hc : good c) {h : ℕ} (hh : k < h) (hn : h < n)
    (he : n-1 = 2*k+h) (hr : n ≤ 2*h+k) (ho : ¬ 2 ∣ n-1)
    (hd : X ^ k ∣ D c - 1) (b : F) :
    phase (shift c h b) - phase c = b * ((D c - 1).coeff k)^2 := by
  obtain ⟨g,l⟩ := stable hc hh hn b
  have y : X ^ k ∣ D (shift c h b) - 1 := by
    convert dvd_add (lower l (Nat.le_succ k)) hd using 1
    ring
  let t := (X : F[X]) ^ h * C b
  have r : X ^ n ∣ (t * D c)^2 * (D (shift c h b)-1) := by
    apply lower (n := 2*h+k) _ hr
    rw [pow_add, mul_comm 2, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) 2) y
  have w := low (diff (dinv hc) (dinv g) (shifted c h b) r) (by omega : n-1 < n)
  unfold phase
  rw [← coeff_sub, w, coeff_add, squareOdd _ _ ho, add_zero]
  obtain ⟨z,hz⟩ := hd
  rw [hz, mul_pow, ← pow_mul, mul_comm k 2, show X ^ h * C b * (X ^ (2*k) * z^2) =
    X ^ (2*k+h) * (C b * z^2) by rw [pow_add]; ring, he, coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, coeff_C_mul, pow_two, mul_coeff_zero,
    coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, pow_two]
end

open Classical in
def S (F : Type) [Field F] [Fintype F] (n k : ℕ) : Finset (Fin n → F) :=
  univ.filter fun c => good c ∧ X ^ k ∣ D c - 1

lemma memS (c : Fin n → F) : c ∈ S F n k ↔ good c ∧ X ^ k ∣ D c - 1 := by
  classical
  simp [S]

def A (k : ℕ) (c : Fin n → F) := (D c - 1).coeff k

lemma nextS {c : Fin n → F} (hc : c ∈ S F n k) :
    c ∈ S F n (k+1) ↔ A k c = 0 := by
  obtain ⟨g,d⟩ := (memS c).mp hc
  rw [memS, and_iff_right g, X_pow_dvd_iff]
  constructor
  · exact fun h => h k (by omega)
  · intro a i hi
    by_cases e : i = k
    · subst i; exact a
    exact X_pow_dvd_iff.mp d i (by omega)

open Classical in
def pick (a : F) := if h : a ≠ 0 then (witness a h).choose else 0

lemma picked {a : F} (h : a ≠ 0) :
    Algebra.trace (ZMod 2) F (pick a * a ^ 2) ≠ 0 := by
  rw [pick, dite_eq_left h]
  exact (witness a h).choose_spec

set_option maxHeartbeats 800000 in
lemma step (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (m k : ℕ) (hk : k ≤ 2*m) :
    ∑ c ∈ S F (6*m+2) k, psi (phase c) =
    ∑ c ∈ S F (6*m+2) (k+1), psi (phase c) := by
  classical
  let n := 6*m+2
  let h := n-1-2*k
  have hh : k < h := by unfold h n; omega
  have hn : h < n := by unfold h n; omega
  let s := S F n k
  let t := S F n (k+1)
  let f := fun c : Fin n → F => psi (phase c)
  let u := s.filter fun c => c ∉ t
  let J := fun c : Fin n → F => shift c h (pick (A k c))
  have prop (c) (hc : c ∈ u) : J c ∈ u ∧ J (J c) = c ∧ f c + f (J c) = 0 := by
    obtain ⟨hs,ht⟩ := mem_filter.mp hc
    have ne := mt (nextS hs).mpr ht
    obtain ⟨g,d⟩ := (memS c).mp hs
    obtain ⟨g',l⟩ := stable g hh hn (pick (A k c))
    have eq : A k (J c) = A k c := by
      unfold A
      rw [coeff_sub, coeff_sub, low l (Nat.lt_succ_self k)]
    have hs' : J c ∈ s := by
      apply (memS _).mpr
      refine ⟨g', ?_⟩
      convert dvd_add (lower l (Nat.le_succ k)) d using 1
      ring
    refine ⟨mem_filter.mpr ⟨hs',mt (nextS hs').mp (by rw [eq]; exact ne)⟩, ?_, ?_⟩
    · change shift (J c) h (pick (A k (J c))) = c
      rw [eq]
      exact twice c h _
    · apply flip
      unfold J
      rw [delta g hh hn (by unfold h n; omega) (by unfold h n; omega)
        (by unfold n; omega) d]
      exact picked ne
  have zero : ∑ c ∈ u, f c = 0 := by
    refine sum_involution (fun c _ => J c) (fun c hc => (prop c hc).2.2) ?_
      (fun c hc => (prop c hc).1) (fun c hc => (prop c hc).2.1)
    intro c hc hf he
    have e := (prop c hc).2.2
    rw [he] at e
    omega
  have sub : s.filter (fun c => c ∈ t) = t := by
    ext c
    rw [mem_filter, and_iff_right_of_imp]
    intro hc
    obtain ⟨g,d⟩ := (memS c).mp hc
    exact (memS _).mpr ⟨g,lower d (Nat.le_succ k)⟩
  change ∑ c ∈ s, f c = ∑ c ∈ t, f c
  rw [← sum_filter_add_sum_filter_not s (fun c => c ∈ t) f, sub, zero, add_zero]

lemma memEnd (c : Fin n → F) (hk : 0 < k) (hn : k ≤ n) :
    c ∈ S F n k ↔ X ^ k ∣ P c - 1 := by
  rw [memS]
  constructor
  · rintro ⟨g,d⟩
    exact swapD (by rw [mul_comm]; exact dinv g : X ^ n ∣ D c * P c - 1) hn d
  · intro d
    have g : good c := by
      unfold good
      rw [low d hk]
      simp
    exact ⟨g,swapD (dinv g) hn d⟩

lemma endPhase {c : Fin n → F} (hk : 0 < k) (hn : k ≤ n) (hl : n ≤ 3*k)
    (ho : ¬ 2 ∣ n-1) (hc : c ∈ S F n k) : psi (phase c) = 1 := by
  have p := (memEnd c hk hn).mp hc
  obtain ⟨g,d⟩ := (memS c).mp hc
  have u : X ^ n ∣ (P c - 1) * (D c - 1)^2 := by
    apply lower (n := 3*k) _ hl
    rw [show 3*k = k+k*2 by omega, pow_add, pow_mul]
    exact mul_dvd_mul p (pow_dvd_pow_of_dvd d 2)
  have v : X ^ n ∣ P c + D c - (D c - 1)^2 := by
    convert dvd_sub u (dvd_mul_of_dvd_left (dinv g) (D c)) using 1
    rw [CharTwo.sub_eq_add (D c), CharTwo.add_sq]
    ring
  unfold psi phase
  rw [low v (by omega : n-1 < n), squareOdd _ _ ho, map_zero, ite_eq_left rfl]

lemma countEnd (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (hk : 0 < k) (hn : k ≤ n) :
    (S F n k).card = Fintype.card F ^ (n-k) := by
  classical
  let tail := fun (c : Fin n → F) (i : Fin (n-k)) => c ⟨k+i.val,by omega⟩
  have e : (S F n k).card = (univ : Finset (Fin (n-k) → F)).card := by
    refine card_bij (fun c _ => tail c) (fun _ _ => mem_univ _) ?_ ?_
    · intro c hc d hd he
      funext i
      by_cases hi : i.val < k
      · rw [← pc c i, ← pc d i, low ((memEnd c hk hn).mp hc) hi,
          low ((memEnd d hk hn).mp hd) hi]
      · have eq := congrFun he (⟨i.val-k,by omega⟩ : Fin (n-k))
        change c ⟨k+(i.val-k),_⟩ = d ⟨k+(i.val-k),_⟩ at eq
        exact (show (⟨k+(i.val-k),by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)) ▸ eq
    · intro y _
      let c : Fin n → F := fun i => if h : i.val < k then (1 : F[X]).coeff i.val
        else y ⟨i.val-k,by omega⟩
      refine ⟨c,(memEnd c hk hn).mpr ?_,?_⟩
      · apply X_pow_dvd_iff.mpr
        intro j hj
        rw [coeff_sub, pc c (⟨j,by omega⟩ : Fin n)]
        exact sub_eq_zero.mpr (dite_eq_left hj)
      · funext i
        simp [tail,c]
  rw [e,card_univ,Fintype.card_fun,Fintype.card_fin]

open Classical in
lemma inner (c : Fin n → F) (hn : 0 < n) :
    (∑ d : Fin n → F,
      if (∀ j : Fin n, (P c * P d).coeff j.val = if j.val = 0 then 1 else 0)
      then psi ((P c + P d).coeff (n-1)) else 0) =
    if c ∈ S F n 0 then psi (phase c) else 0 := by
  have iffD (d : Fin n → F) :
      (∀ j : Fin n, (P c * P d).coeff j.val = if j.val = 0 then 1 else 0) ↔
      X ^ n ∣ P c * P d - 1 := by
    rw [X_pow_dvd_iff]
    simp only [coeff_sub, sub_eq_zero, coeff_one]
    exact ⟨fun h i hi => h ⟨i,hi⟩, fun h j => h j.val j.isLt⟩
  simp only [iffD, memS, pow_zero, one_dvd, and_true]
  by_cases g : good c
  · rw [ite_eq_left g, Fintype.sum_eq_single (vec n (D c))]
    · have h : X ^ n ∣ P c * P (vec n (D c)) - 1 := by
        convert dvd_add (dvd_mul_of_dvd_right (truncD n (D c)) (P c)) (dinv g) using 1
        ring
      rw [ite_eq_left h, coeff_add, low (truncD n (D c)) (by omega : n-1 < n)]
      unfold phase
      rw [coeff_add]
    · intro d hd
      apply ite_eq_right
      intro h
      apply hd
      funext i
      rw [← pc d i]
      exact low (uniq g h) i.isLt
  · rw [ite_eq_right g]
    apply sum_eq_zero
    intro d _
    apply ite_eq_right
    intro h
    have e := low h hn
    rw [mul_coeff_zero, not_ne_iff.mp g, zero_mul] at e
    simp at e

lemma total (F : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (m : ℕ) :
    ∑ c ∈ S F (6*m+2) 0, psi (phase c) = (Fintype.card F : ℤ) ^ (4*m+1) := by
  have chain (j : ℕ) (hj : j ≤ 2*m+1) :
      ∑ c ∈ S F (6*m+2) 0, psi (phase c) =
      ∑ c ∈ S F (6*m+2) j, psi (phase c) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (step F m j (by omega))
  rw [chain (2*m+1) le_rfl]
  have e : ∑ c ∈ S F (6*m+2) (2*m+1), psi (phase c) =
      ∑ _c ∈ S F (6*m+2) (2*m+1), (1 : ℤ) := by
    apply sum_congr rfl
    intro c hc
    exact endPhase (by omega) (by omega) (by omega) (by omega) hc
  rw [e, sum_const, countEnd F (by omega) (by omega), show 6*m+2-(2*m+1) = 4*m+1 by omega]
  simp

end TadicSix
open TadicSix


theorem Conjectures.Goldbach.Ms18F2tTadicKloostermanConductor6mPlus2 : (∀ (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq 2] [Algebra (ZMod 2) Fq],
  ∀ (m : ℕ), 
  letI := Classical.propDecidable;
  let n : ℕ := 6 * m + 2
  let P : (Fin n → Fq) → Polynomial Fq :=
    fun c => ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let psi : Fq → ℤ := fun x => if Algebra.trace (ZMod 2) Fq x = 0 then 1 else -1
  (∑ c : Fin n → Fq, ∑ d : Fin n → Fq,
      if (∀ j : Fin n, (P c * P d).coeff (j : ℕ) = if (j : ℕ) = 0 then 1 else 0)
      then psi ((P c + P d).coeff (n - 1)) else 0)
    = (Fintype.card Fq : ℤ) ^ (4 * m + 1)) := by

  intro F _ _ _ _ m
  classical
  refine Eq.trans ?_ (total F m)
  have e : (S F (6*m+2) 0) = univ.filter (fun c => c ∈ S F (6*m+2) 0) := by ext; simp
  rw [e, sum_filter]
  refine Finset.sum_congr (by congr 1 <;> exact Subsingleton.elim _ _) ?_
  intro c _
  convert TadicSix.inner c (by omega) using 1
  · refine Finset.sum_congr (by congr 1 <;> exact Subsingleton.elim _ _) ?_
    intro d _
    unfold TadicSix.psi TadicSix.P
    congr!
  all_goals congr!
