import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FourierBox
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RealBoxDecomposition

/-!
The prime-box evaluation lemmas are adapted from the Goldbach workbench's
`Conjectures.Cuts.Task24493166608cc9fd082eccfc`.
-/

namespace Dyadic2k.RI
noncomputable section

open Finset

open scoped Classical in
private noncomputable def factorAtom (d : ℕ) (c : ℂ) : ArithmeticFunction ℂ where
  toFun n := if n=d ∧ n≠0 then c else 0
  map_zero' := by simp
private theorem factor_atom_one : factorAtom 1 1=1 := by
  ext n; by_cases h : n=1
  · simp [h,factorAtom]
  · simp [factorAtom,h,ArithmeticFunction.one_apply_ne h]
open Finset in
private theorem factor_atom_mul {d e : ℕ} (hd : 0<d) (he : 0<e) (c b : ℂ) :
    factorAtom d c*factorAtom e b=factorAtom (d*e) (c*b) := by
  classical
  ext n; rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a v => factorAtom d c a*factorAtom e b v)]
  by_cases h : n=d*e
  · subst n
    have hde := Nat.mul_pos hd he
    have hmem := Nat.mem_divisors.mpr ⟨dvd_mul_right d e,hde.ne'⟩
    rw [sum_eq_single_of_mem d hmem (fun a _ ha => by simp [factorAtom,ha])]
    simp [factorAtom,hd.ne',he.ne',hde.ne',Nat.mul_div_cancel_left _ hd]
  · apply Eq.trans _ (show (0:ℂ)=factorAtom (d*e) (c*b) n by simp [factorAtom,h])
    apply sum_eq_zero; intro a ha; by_cases had : a=d
    · subst a
      have hne : n/d≠e := by
        intro hh; apply h; rw [←hh,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp [factorAtom,hne]
    · simp [factorAtom,had]
open Finset in
private theorem factor_atom_product {ι : Type*} (I : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i∈I,0<p i) :
    (∏ i∈I,factorAtom (p i) (c i))=factorAtom (∏ i∈I,p i) (∏ i∈I,c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [factor_atom_one]
  | @insert i S h ih =>
    rw [prod_insert h,prod_insert h,prod_insert h,ih (fun j hj => hp j (mem_insert_of_mem hj))]
    exact factor_atom_mul (hp i (mem_insert_self ..)) (prod_pos (fun j hj => hp j (mem_insert_of_mem hj))) _ _
open Finset in
private noncomputable def primeBoxFactor (S : Finset ℕ) (v : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p∈S,factorAtom p (v p)
private theorem prime_box_value (S : Finset ℕ) (v : ℕ → ℂ) (n : ℕ) :
    primeBoxFactor S v n=if n∈S ∧ n≠0 then v n else 0 := by
  classical
  have hsum (T : Finset ℕ) : (∑ p∈T,factorAtom p (v p)) n=∑ p∈T,factorAtom p (v p) n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp, add_apply, ih]
  unfold primeBoxFactor; rw [hsum]; by_cases h : n∈S
  · rw [Finset.sum_eq_single_of_mem n h (fun a _ ha => by simp [factorAtom,Ne.symm ha])]
    simp [factorAtom,h]
  · rw [Finset.sum_eq_zero (fun a ha => by have hh : n≠a := fun e => h (e ▸ ha); simp [factorAtom,hh])]
    simp [h]
open Finset in
private theorem prime_box_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0<p) :
    (∏ i,primeBoxFactor (S i) (v i)) =
      ∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,v i (x i)) := by
  classical
  unfold primeBoxFactor; rw [prod_univ_sum]; apply sum_congr rfl; intro x hx
  exact factor_atom_product univ x (fun i => v i (x i)) (fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i))

private theorem box_factor_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (c : ι → ℕ → ℂ) (hp : ∀ i,∀ p∈S i,0 < p) (d : ℕ) :
    (∏ i,primeBoxFactor (S i) (c i)) d =
      ∑ x∈Fintype.piFinset S,(∏ i,c i (x i))*(if d=∏ i,x i then (1:ℂ) else 0) := by
  classical
  rw [prime_box_tensor S c hp]
  let A := fun x : ι → ℕ => factorAtom (∏ i,x i) (∏ i,c i (x i))
  have he (T : Finset (ι → ℕ)) : (∑ x∈T,A x) d=∑ x∈T,A x d := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih => rw [sum_insert hx, sum_insert hx, add_apply, ih]
  rw [show (∑ x∈Fintype.piFinset S,factorAtom (∏ i,x i) (∏ i,c i (x i))) d=∑ x∈Fintype.piFinset S,A x d from he _]
  apply sum_congr rfl; intro x hx
  have hprod : 0<∏ i,x i := prod_pos fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i)
  by_cases h : d=∏ i,x i
  · simp [A,factorAtom,h,hprod.ne']
  · simp [A,factorAtom,h]

def maskedPrimeBox {r : ℕ} {κ : Type*} [Fintype κ]
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (n : ℕ) : ℂ :=
  ∑ x ∈ Fintype.piFinset P,
    (∏ k, if (∑ i, v k i (x i)) ≤ T k then (1 : ℂ) else 0) *
      (if n = ∏ i, x i then 1 else 0)

/-- A finite interval-cut prime box, with an optional pre-sieve convolution
    factor, has the exact real decomposition required by the high-modulus sum. -/
theorem masked_prime_box_real_split {r q A B u J : ℕ} [NeZero q]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Fin r → Finset ℕ) (T : κ → ℕ) (v : κ → Fin r → ℕ → ℕ) (size : Fin r → ℕ)
    (seed : ArithmeticFunction ℂ) (S : Finset ℕ)
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ p ≤ size i)
    (hseed : ∀ n, u < n → seed n = 0)
    (hseedBound : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ) ^ J)
    (hu : u ≤ A) (hB : 1 ≤ B)
    (hcut : prefixSquareBound size (u * 1) (A * B) (List.finRange r))
    (hT : ∀ k, T k + 1 < q)
    (hv : ∀ x ∈ Fintype.piFinset P, ∀ k, (∑ i, v k i (x i)) + 1 < q) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ j, |w j|) ≤ 4 * (3 + 2 * Real.log q) ^ Fintype.card κ ∧
      (∀ j n, |α j n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
        |β j n| ≤ (n.divisors.card : ℝ) ^ (J + r + 1)) ∧
      (∀ j n, (A < n → α j n = 0) ∧ (B < n → β j n = 0)) ∧
      ∀ n ∈ S, (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)).re =
        ∑ j, w j * ∑ d ∈ n.divisors, α j d * β j (n / d) := by
  classical
  obtain ⟨W, hW, hmask⟩ := multiple_box_cuts (ι := Fin r) T hT
  obtain ⟨ls, rs, hperm, hls, hrs⟩ :=
    split_product_of_prefix_square size A B (List.finRange r) u 1 hu hB hcut
  let C (a : κ → ZMod q) (i : Fin r) (p : ℕ) := ∏ k, boxPhase (a k) (v k i p)
  let factor (a : κ → ZMod q) (i : Fin r) := primeBoxFactor (P i) (C a i)
  let G (a : κ → ZMod q) := ∏ i, factor a i
  have hnorm (a : κ → ZMod q) (i : Fin r) (n : ℕ) : ‖factor a i n‖ ≤ 1 := by
    unfold factor
    rw [prime_box_value]
    split <;> simp [C, norm_prod, boxPhase, ZMod.stdAddChar_apply]
  have hsupport (a : κ → ZMod q) (i : Fin r) (n : ℕ) (h : size i < n) :
      factor a i n = 0 := by
    unfold factor
    rw [prime_box_value, ite_eq_right (fun hn => h.not_ge (hP i n hn.1).2)]
  have hG (a : κ → ZMod q) (n : ℕ) :
      G a n = ∑ x ∈ Fintype.piFinset P,
        (∏ i, C a i (x i)) * (if n = ∏ i, x i then (1 : ℂ) else 0) :=
    box_factor_evaluation P (C a) (fun i p hp => (hP i p hp).1.pos) n
  have hbox (n : ℕ) : maskedPrimeBox P T v n = ∑ a, W a * G a n := by
    unfold maskedPrimeBox
    calc
      _ = ∑ x ∈ Fintype.piFinset P, (∑ a, W a * ∏ i, C a i (x i)) *
          (if n = ∏ i, x i then (1 : ℂ) else 0) := by
        apply sum_congr rfl
        intro x hx
        rw [hmask (fun k i => v k i (x i)) (hv x hx)]
      _ = _ := by
        simp_rw [hG]
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
  let α (a : κ → ZMod q) := seed * (ls.map (factor a)).prod
  let β (a : κ → ZMod q) := (rs.map (factor a)).prod
  have hprod (a : κ → ZMod q) : α a * β a = seed * G a := by
    dsimp only [α, β]
    rw [mul_assoc, ← List.prod_append, ← List.map_append, (hperm.map (factor a)).prod_eq]
    simp only [G, ← Fin.prod_univ_def]
  have hαs (a : κ → ZMod q) (n : ℕ) (hn : A < n) : α a n = 0 :=
    convolution_support_mul hseed (convolution_mass_support ls size (factor a) (hsupport a))
      (hls.trans_lt hn)
  have hright : (rs.map size).prod ≤ B := by simpa only [one_mul] using hrs
  have hβs (a : κ → ZMod q) (n : ℕ) (hn : B < n) : β a n = 0 :=
    convolution_mass_support rs size (factor a) (hsupport a) _
      (hright.trans_lt hn)
  have hlen : ls.length + rs.length = r := by simpa using hperm.length_eq
  have hbound (a : κ → ZMod q) (n : ℕ) :
      ‖α a n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) ∧
      ‖β a n‖ ≤ (n.divisors.card : ℝ) ^ (J + r + 1) := by
    by_cases hn : n = 0
    · subst n
      simp [α, β]
    · have hcard : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
      have hl := convolution_box_norm_le_divisors_pow ls (factor a) (hnorm a)
      have hr := convolution_box_norm_le_divisors_pow rs (factor a) (hnorm a) n
      have hα := convolution_norm_le_divisors_pow hseedBound hl n
      exact ⟨hα.trans (pow_le_pow_right₀ hcard (by omega)),
        hr.trans (pow_le_pow_right₀ hcard (by omega))⟩
  have heq n : (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)) =
      ∑ a, W a * ∑ d ∈ n.divisors, α a d * β a (n / d) := by
    simp_rw [hbox, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    calc
      _ = ∑ d ∈ n.divisors, W a * (seed d * G a (n / d)) := by
        apply sum_congr rfl
        intro d _
        ring
      _ = W a * (seed * G a) n := by rw [convolution_apply, mul_sum]
      _ = _ := by rw [← hprod a, convolution_apply, mul_sum]
  obtain ⟨N, w, a, b, hw, hsize, hsupp, hre⟩ := real_box_decomposition S
    (fun n => (∑ d ∈ n.divisors, seed d * maskedPrimeBox P T v (n / d)).re)
    W (fun i => α i) (fun i => β i) A B (fun n => (n.divisors.card : ℝ) ^ (J + r + 1))
    (fun i n => (hbound i n).1) (fun i n => (hbound i n).2) hαs hβs
    (fun n _ => congrArg Complex.re (heq n))
  exact ⟨N, w, a, b, hw.trans (mul_le_mul_of_nonneg_left hW (by norm_num)), hsize, hsupp, hre⟩

end
end Dyadic2k.RI
