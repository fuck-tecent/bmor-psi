import Mathlib

/-! The progression length is compared to a real length within one.
Selecting a single residue class preserves this invariant when the real
length is divided by the modulus. Thus each branch contributes at most
one unit of error at the end of the iteration. -/
namespace MS789
noncomputable section
open Finset

private def line (a : ℤ) (l t : ℕ) := a + (t : ℤ) * l

private def weight (h : ℤ) (f g : ℕ → ℝ) (n : ℤ) (p : ℕ) :=
  (if (p : ℤ) ∣ n then f p else 0) + (if (p : ℤ) ∣ n+h then g p else 0)

private def avg (f g : ℕ → ℝ) (p : ℕ) := (f p + g p) / (p : ℝ)

private theorem residue {p l : ℕ} (hp : p.Prime) (hl : ¬p ∣ l) (a z : ℤ) :
    ∃ r : ℕ, r < p ∧ ∀ t : ℕ, (p : ℤ) ∣ line a l t + z ↔ t % p = r := by
  let : Fact p.Prime := ⟨hp⟩
  have hl' : (l : ZMod p) ≠ 0 := (ZMod.isUnit_iff_coprime _ _).mpr
    (hp.coprime_iff_not_dvd.mpr hl).symm |>.ne_zero
  let x := (-((a : ZMod p) + z)) / l
  refine ⟨x.val, x.val_lt, fun t => ?_⟩
  have he : t % p = x.val ↔ (t : ZMod p) = x := by
    calc
      _ ↔ t ≡ x.val [MOD p] := by rw [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt]
      _ ↔ _ := by rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [he, ← ZMod.intCast_zmod_eq_zero_iff_dvd, line, Int.cast_add, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, Int.cast_natCast, show x = _ from rfl, eq_div_iff hl']
  constructor <;> intro h <;> linear_combination h

private theorem length_shift {M p r : ℕ} {R : ℝ} (hp : 0 < p) (hr : r < p)
    (hR : |(M:ℝ) - R| ≤ 1) :
    ∃ N : ℕ, |(N:ℝ) - R / p| ≤ 1 ∧ ∀ j : ℕ, j < N ↔ r + j*p < M := by
  let N := (M + (p-1-r)) / p
  refine ⟨N, ?_, ?_⟩
  · have hl : (M:ℝ) + 1 ≤ (N:ℝ)*p + p := by
      have : M + 1 ≤ N*p + p := by
        have := Nat.lt_div_mul_add (a := M + (p-1-r)) hp
        unfold N
        omega
      exact_mod_cast this
    have hu : (N:ℝ)*p + 1 ≤ (M:ℝ) + p := by
      have : N*p + 1 ≤ M+p := by
        have := Nat.div_mul_le_self (M + (p-1-r)) p
        unfold N
        omega
      exact_mod_cast this
    have hp' : (0:ℝ) < p := by exact_mod_cast hp
    obtain ⟨h₁,h₂⟩ := abs_le.mp hR
    rw [← mul_le_mul_iff_left₀ hp', ← abs_of_pos hp', ← abs_mul]
    rw [abs_of_pos hp', sub_mul, div_mul_cancel₀ _ hp'.ne', one_mul, abs_le]
    constructor <;> linarith
  · intro j
    rw [show N = _ from rfl, Nat.lt_div_iff_mul_lt hp]
    omega

private theorem split_class {M p l : ℕ} {R : ℝ} (hp : p.Prime) (hl : ¬p ∣ l)
    (hR : |(M:ℝ) - R| ≤ 1) (a z : ℤ) (d : ℝ) (F : ℤ → ℝ) :
    ∃ (N : ℕ) (a' : ℤ), |(N:ℝ) - R / p| ≤ 1 ∧
      (∑ t ∈ range M, (if (p : ℤ) ∣ line a l t + z then d else 0) * F (line a l t)) =
        d * ∑ j ∈ range N, F (line a' (l*p) j) := by
  obtain ⟨r,hr,he⟩ := residue hp hl a z
  obtain ⟨N,hN,hh⟩ := length_shift hp.pos hr hR
  refine ⟨N,line a l r,hN,?_⟩
  simp only [he, ite_mul, zero_mul, ← sum_filter, ← Finset.mul_sum]
  congr 1
  symm
  refine sum_bij (fun j _ => r + j*p) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((hh j).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · intro j _ k _ hjk
    exact Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel hjk)
  · intro t ht
    obtain ⟨hm,he'⟩ := mem_filter.mp ht
    have heq : r + t / p * p = t := by
      rw [← he', mul_comm, add_comm]
      exact Nat.div_add_mod t p
    exact ⟨t / p, mem_range.mpr ((hh _).mpr (heq.trans_lt (mem_range.mp hm))), heq⟩
  · intro j _
    congr 1
    unfold line
    push_cast
    ring

private theorem expectation (h : ℤ) (f g : ℕ → ℝ) (I : Finset ℕ)
    (M l : ℕ) (R : ℝ) (a : ℤ) (hR : |(M:ℝ) - R| ≤ 1)
    (hp : ∀ p ∈ I, Nat.Prime p ∧ ¬ p ∣ l)
    (hd : ∀ p ∈ I, 0 ≤ f p ∧ f p ≤ 1 ∧ 0 ≤ g p ∧ g p ≤ 1) :
    |(∑ t ∈ range M, ∏ p ∈ I, weight h f g (line a l t) p) -
      R * ∏ p ∈ I, avg f g p| ≤ (2:ℝ) ^ I.card := by
  induction I using Finset.induction_on generalizing M l R a with
  | empty => simpa using hR
  | @insert p I hpi ih =>
    obtain ⟨pp,pl⟩ := hp p (mem_insert_self _ _)
    obtain ⟨hf,hf',hg,hg'⟩ := hd p (mem_insert_self _ _)
    have hp' : ∀ q ∈ I, Nat.Prime q ∧ ¬ q ∣ l*p := by
      intro q hq
      obtain ⟨pq,ql⟩ := hp q (mem_insert_of_mem hq)
      refine ⟨pq, fun he => ?_⟩
      have hqp := (pq.dvd_mul.mp he).resolve_left ql
      exact hpi ((Nat.prime_dvd_prime_iff_eq pq pp).mp hqp ▸ hq)
    have hd' := fun q (hq : q ∈ I) => hd q (mem_insert_of_mem hq)
    let F := fun n : ℤ => ∏ q ∈ I, weight h f g n q
    let A := ∏ q ∈ I, avg f g q
    let U := fun (z : ℤ) (d : ℝ) =>
      ∑ t ∈ range M, (if (p : ℤ) ∣ line a l t + z then d else 0) * F (line a l t)
    have aux (z : ℤ) (d : ℝ) (h₀ : 0 ≤ d) (h₁ : d ≤ 1) :
        |U z d - d * (R / p * A)| ≤ (2:ℝ)^I.card := by
      obtain ⟨N,a',hN,he⟩ := split_class pp pl hR a z d F
      unfold U
      rw [he, ← mul_sub, abs_mul, abs_of_nonneg h₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans (ih N (l*p) (R/p) a' hN hp' hd')
    have hs : (∑ t ∈ range M, ∏ q ∈ insert p I, weight h f g (line a l t) q) =
        U 0 (f p) + U h (g p) := by
      unfold U
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [prod_insert hpi, ← add_mul, add_zero]
      rfl
    have hm : R * (∏ q ∈ insert p I, avg f g q) =
        f p * (R / p * A) + g p * (R / p * A) := by
      rw [prod_insert hpi, avg]
      unfold A
      ring
    rw [hs, hm, add_sub_add_comm, card_insert_of_notMem hpi, pow_succ, mul_two]
    exact (abs_add_le _ _).trans (add_le_add (aux 0 _ hf hf') (aux h _ hg hg'))

private theorem layer (M l : ℕ) (a h : ℤ) (P : Finset ℕ) (f g : ℕ → ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ ¬ (p : ℤ) ∣ h ∧ ¬ p ∣ l)
    (hd : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1 ∧ 0 ≤ g p ∧ g p ≤ 1) (k : ℕ) :
    |(∑ t ∈ range M, ∑ I ∈ P.powersetCard k, ∏ p ∈ I, weight h f g (line a l t) p) -
      (M:ℝ) * ∑ I ∈ P.powersetCard k, ∏ p ∈ I, avg f g p| ≤
      (2:ℝ)^k * Nat.choose P.card k := by
  rw [sum_comm, Finset.mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _I ∈ P.powersetCard k, (2:ℝ)^k := by
      apply sum_le_sum
      intro I hI
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hI
      have hpr := fun p (hpi : p ∈ I) => hp p (hs hpi)
      have hle := expectation h f g I M l M a (by simp)
        (fun p hpi => ⟨(hpr p hpi).1,(hpr p hpi).2.2⟩)
        (fun p hpi => hd p (hs hpi))
      rw [hk] at hle
      exact hle
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_comm]


private theorem classes (bon : (∀ (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ),
  (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
  let e_sym : ℕ → ℝ := fun k => (P.powersetCard k).sum (fun I => I.prod x)
  let S_alt : ℕ → ℝ := fun M => (Finset.Icc 0 M).sum (fun k => (-1 : ℝ) ^ k * e_sym k)
  P.prod (fun p => 1 - x p) ≤ S_alt (2 * m) ∧
  S_alt (2 * m + 1) ≤ P.prod (fun p => 1 - x p) ∧
  |S_alt m - P.prod (fun p => 1 - x p)| ≤ e_sym (m + 1) ∧
  e_sym (m + 1) ≤ ((P.sum x) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ))) : (∀ (M l m : ℕ) (n0 h : ℤ) (P : Finset ℕ) (d1 d2 : ℕ → ℝ),
  1 ≤ M → 1 ≤ l → h ≠ 0 →
  (∀ p ∈ P, p.Prime ∧ ¬ ((p : ℤ) ∣ h) ∧ ¬ (p ∣ l)) →
  (∀ p ∈ P, 0 ≤ d1 p ∧ d1 p ≤ 1 ∧ 0 ≤ d2 p ∧ d2 p ≤ 1) →
  let a_p : ℕ → ℝ := fun p => (d1 p + d2 p) / (p : ℝ)
  ((Finset.range M).sum (fun t =>
    P.prod (fun p =>
      1 - ((if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ)) then d1 p else 0) +
           (if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ) + h) then d2 p else 0))))) ≤
    (M : ℝ) * (P.prod (fun p => 1 - a_p p) +
      ((P.sum a_p) ^ (2 * m + 1)) / (Nat.factorial (2 * m + 1) : ℝ)) +
    (Finset.Icc 0 (2 * m)).sum (fun k => ((2 : ℝ) ^ k) * (Nat.choose P.card k : ℝ))) := by
  intro M l m a h P f g _ _ _ hp hd
  let W := fun t => weight h f g (line a l t)
  let A := avg f g
  let E := fun (x : ℕ → ℝ) (k : ℕ) => ∑ I ∈ P.powersetCard k, ∏ p ∈ I, x p
  let J := fun x => ∑ k ∈ Icc 0 (2*m), (-1:ℝ)^k * E x k
  let err := fun k => (2:ℝ)^k * Nat.choose P.card k
  let B := ((∑ p ∈ P, A p) ^ (2*m+1)) / (Nat.factorial (2*m+1) : ℝ)
  have hw (t : ℕ) : ∀ p ∈ P, 0 ≤ W t p ∧ W t p ≤ 1 := by
    intro p hpi
    obtain ⟨hf,hf',hg,hg'⟩ := hd p hpi
    by_cases h₁ : (p:ℤ) ∣ line a l t
    · have h₂ : ¬(p:ℤ) ∣ line a l t + h := by
        intro h₂
        exact (hp p hpi).2.1 (by simpa using Int.dvd_sub h₂ h₁)
      simpa [W,weight,h₁,h₂] using And.intro hf hf'
    · by_cases h₂ : (p:ℤ) ∣ line a l t + h
      · simpa [W,weight,h₁,h₂] using And.intro hg hg'
      · simp [W,weight,h₁,h₂]
  have ha : ∀ p ∈ P, 0 ≤ A p ∧ A p ≤ 1 := by
    intro p hpi
    obtain ⟨hf,hf',hg,hg'⟩ := hd p hpi
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p hpi).1.two_le
    refine ⟨div_nonneg (add_nonneg hf hg) (Nat.cast_nonneg _), ?_⟩
    exact (div_le_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith)
  have hj : J A ≤ (∏ p ∈ P, (1 - A p)) + B := by
    have h₁ : |J A - (∏ p ∈ P, (1 - A p))| ≤ E A (2*m+1) := (bon P A (2*m) ha).2.2.1
    have h₂ : E A (2*m+1) ≤ B := (bon P A (2*m) ha).2.2.2
    linarith only [(abs_le.mp h₁).2, h₂]
  have hk (k : ℕ) :
      (∑ t ∈ range M, (-1:ℝ)^k * E (W t) k) ≤
        (M:ℝ) * ((-1:ℝ)^k * E A k) + err k := by
    rw [← Finset.mul_sum, mul_left_comm (M:ℝ), ← sub_le_iff_le_add', ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact layer M l a h P f g hp hd k
  change (∑ t ∈ range M, ∏ p ∈ P, (1 - W t p)) ≤
    (M:ℝ) * ((∏ p ∈ P, (1 - A p)) + B) + ∑ k ∈ Icc 0 (2*m), err k
  calc
    _ ≤ ∑ t ∈ range M, J (W t) := sum_le_sum fun t _ => (bon P (W t) m (hw t)).1
    _ = ∑ k ∈ Icc 0 (2*m), ∑ t ∈ range M, (-1:ℝ)^k * E (W t) k := sum_comm
    _ ≤ ∑ k ∈ Icc 0 (2*m), ((M:ℝ) * ((-1:ℝ)^k * E A k) + err k) :=
      sum_le_sum fun k _ => hk k
    _ = (M:ℝ) * J A + ∑ k ∈ Icc 0 (2*m), err k := by
      rw [sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg M)) _

end
end MS789



namespace MS789
namespace Bon
open Finset

noncomputable def E (P : Finset ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ P.powersetCard n, ∏ p ∈ s, x p

theorem E_zero (P : Finset ℕ) (x : ℕ → ℝ) : E P x 0 = 1 := by
  simp [E]

theorem E_insert (x : ℕ → ℝ) {a : ℕ} {P : Finset ℕ} (ha : a ∉ P) (n : ℕ) :
    E (insert a P) x (n+1) = E P x (n+1) + x a * E P x n := by
  have hn {k : ℕ} {s : Finset ℕ} (hs : s ∈ P.powersetCard k) : a ∉ s :=
    fun h => ha ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (P.powersetCard (n+1)) ((P.powersetCard n).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨t, _, rfl⟩ := mem_image.mp h
    exact hn hs (mem_insert_self _ _)
  have hi : Set.InjOn (insert a) (P.powersetCard n : Set (Finset ℕ)) := by
    intro s hs t ht e
    simpa only [erase_insert (hn hs), erase_insert (hn ht)] using
      congrArg (fun u : Finset ℕ => u.erase a) e
  unfold E
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image hi, mul_sum]
  congr 1
  exact sum_congr rfl fun s hs => prod_insert (hn hs)

noncomputable def alt (P : Finset ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 0 n, (-1 : ℝ)^k * E P x k

theorem alt_zero (P : Finset ℕ) (x : ℕ → ℝ) : alt P x 0 = 1 := by
  simp [alt, E_zero]

theorem alt_succ (P : Finset ℕ) (x : ℕ → ℝ) (n : ℕ) :
    alt P x (n+1) = alt P x n + (-1 : ℝ)^(n+1) * E P x (n+1) := by
  simp only [alt, ← Nat.range_succ_eq_Icc_zero, sum_range_succ]

theorem alt_insert (x : ℕ → ℝ) {a : ℕ} {P : Finset ℕ} (ha : a ∉ P) (n : ℕ) :
    alt (insert a P) x n = (1-x a) * alt P x n + x a * (-1 : ℝ)^n * E P x n := by
  induction n with
  | zero => simp only [alt_zero, pow_zero, E_zero]; ring
  | succ n ih =>
    rw [alt_succ, alt_succ P, ih, E_insert x ha, pow_succ]
    ring

theorem sign (P : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) (n : ℕ) :
    0 ≤ (-1 : ℝ)^n * (alt P x n - ∏ p ∈ P, (1-x p)) := by
  induction P using Finset.induction_on with
  | empty =>
    have h : alt ∅ x n = 1 := by
      induction n with
      | zero => exact alt_zero _ _
      | succ n ih =>
        rw [alt_succ, ih, E, powersetCard_eq_empty.mpr (by simp), sum_empty, mul_zero, add_zero]
    simp [h]
  | @insert a P ha ih =>
    have hx' : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1 :=
      fun p hp => hx p (mem_insert_of_mem hp)
    have hp : 0 ≤ E P x n :=
      sum_nonneg fun _ hs => prod_nonneg fun p h => (hx' p ((mem_powersetCard.mp hs).1 h)).1
    obtain ⟨hl,hu⟩ := hx a (mem_insert_self _ _)
    rw [prod_insert ha, alt_insert x ha]
    have he : ((-1 : ℝ)^n)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have hi := mul_nonneg (sub_nonneg.mpr hu) (ih hx')
    have hj := mul_nonneg hl hp
    linear_combination hi + hj - x a * E P x n * he

theorem error (P : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) (n : ℕ) :
    |alt P x n - ∏ p ∈ P, (1-x p)| ≤ E P x (n+1) := by
  have h := sign P x hx (n+1)
  rw [alt_succ, pow_succ] at h
  have he : ((-1 : ℝ)^n)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hr : |(-1 : ℝ)^n| = 1 := by simp
  rw [← one_mul |alt P x n - _|]
  nth_rw 1 [← hr]
  rw [← abs_mul, abs_of_nonneg (sign P x hx n)]
  linear_combination h + E P x (n+1) * he

private theorem pow_linear_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    s^(n+1) + ((n:ℝ)+1) * t * s^n ≤ (s+t)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ ≤ (s^(n+1) + ((n:ℝ)+1)*t*s^n) * (s+t) := by
        have h : 0 ≤ ((n:ℝ)+1)*t^2*s^n := by positivity
        simp only [pow_succ]
        linarith only [h]
      _ ≤ _ := by
        rw [pow_succ (s+t) (n+1)]
        exact mul_le_mul_of_nonneg_right ih (add_nonneg hs ht)

theorem E_le (P : Finset ℕ) (x : ℕ → ℝ) (n : ℕ)
    (hx : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) :
    E P x n ≤ (P.sum x)^n / (n.factorial:ℝ) := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp [E]
    | succ n => simp [E, powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < n+1 by simp)]
  | @insert a P ha ih =>
    cases n with
    | zero => simp [E]
    | succ n =>
      have ha0 := (hx a (mem_insert_self _ _)).1
      have hx' : ∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (mem_insert_of_mem hp)
      have hs : 0 ≤ P.sum x := sum_nonneg fun p hp => (hx' p hp).1
      rw [E_insert x ha n, sum_insert ha, add_comm (x a)]
      refine (add_le_add (ih (n+1) hx') (mul_le_mul_of_nonneg_left (ih n hx') ha0)).trans ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn : 0 < (n.factorial:ℝ) := by positivity
      calc
        _ = ((P.sum x)^(n+1) + ((n:ℝ)+1) * x a * (P.sum x)^n) /
            (((n:ℝ)+1) * (n.factorial:ℝ)) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (pow_linear_le hs ha0 n) (by positivity)

end Bon

theorem bon : (∀ (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ),
  (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
  let e_sym : ℕ → ℝ := fun k => (P.powersetCard k).sum (fun I => I.prod x)
  let S_alt : ℕ → ℝ := fun M => (Finset.Icc 0 M).sum (fun k => (-1 : ℝ) ^ k * e_sym k)
  P.prod (fun p => 1 - x p) ≤ S_alt (2 * m) ∧
  S_alt (2 * m + 1) ≤ P.prod (fun p => 1 - x p) ∧
  |S_alt m - P.prod (fun p => 1 - x p)| ≤ e_sym (m + 1) ∧
  e_sym (m + 1) ≤ ((P.sum x) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ)) := by
  intro P x m hx
  refine ⟨?_, ?_, Bon.error P x hx m, Bon.E_le P x (m+1) hx⟩
  · have h := Bon.sign P x hx (2*m)
    rw [pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul] at h
    exact sub_nonneg.mp h
  · have h := Bon.sign P x hx (2*m+1)
    rw [pow_succ, pow_mul, show (-1 : ℝ)^2 = 1 by norm_num, one_pow, one_mul,
        neg_one_mul, neg_sub] at h
    exact sub_nonneg.mp h

end MS789

open MS789

theorem Conjectures.Goldbach.Ms03WeightedBonferroniAndTwoClassApSieve : (letI := Classical.propDecidable;
(∀ (P : Finset ℕ) (x : ℕ → ℝ) (m : ℕ),
  (∀ p ∈ P, 0 ≤ x p ∧ x p ≤ 1) →
  let e_sym : ℕ → ℝ := fun k => (P.powersetCard k).sum (fun I => I.prod x)
  let S_alt : ℕ → ℝ := fun M => (Finset.Icc 0 M).sum (fun k => (-1 : ℝ) ^ k * e_sym k)
  P.prod (fun p => 1 - x p) ≤ S_alt (2 * m) ∧
  S_alt (2 * m + 1) ≤ P.prod (fun p => 1 - x p) ∧
  |S_alt m - P.prod (fun p => 1 - x p)| ≤ e_sym (m + 1) ∧
  e_sym (m + 1) ≤ ((P.sum x) ^ (m + 1)) / (Nat.factorial (m + 1) : ℝ)) ∧
(∀ (M l m : ℕ) (n0 h : ℤ) (P : Finset ℕ) (d1 d2 : ℕ → ℝ),
  1 ≤ M → 1 ≤ l → h ≠ 0 →
  (∀ p ∈ P, p.Prime ∧ ¬ ((p : ℤ) ∣ h) ∧ ¬ (p ∣ l)) →
  (∀ p ∈ P, 0 ≤ d1 p ∧ d1 p ≤ 1 ∧ 0 ≤ d2 p ∧ d2 p ≤ 1) →
  let a_p : ℕ → ℝ := fun p => (d1 p + d2 p) / (p : ℝ)
  ((Finset.range M).sum (fun t =>
    P.prod (fun p =>
      1 - ((if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ)) then d1 p else 0) +
           (if (p : ℤ) ∣ (n0 + (t : ℤ) * (l : ℤ) + h) then d2 p else 0))))) ≤
    (M : ℝ) * (P.prod (fun p => 1 - a_p p) +
      ((P.sum a_p) ^ (2 * m + 1)) / (Nat.factorial (2 * m + 1) : ℝ)) +
    (Finset.Icc 0 (2 * m)).sum (fun k => ((2 : ℝ) ^ k) * (Nat.choose P.card k : ℝ)))) := by
  have he (a b : ℤ) (x : ℝ) :
      @ite ℝ (a ∣ b) (Classical.propDecidable _) x 0 = (if a ∣ b then x else 0) := by
    rw [Subsingleton.elim (Classical.propDecidable (a ∣ b)) (inferInstance : Decidable (a ∣ b))]
  refine ⟨bon, ?_⟩
  intro M l m a h P f g hM hl hh hp hd
  simpa only [he] using classes bon M l m a h P f g hM hl hh hp hd
