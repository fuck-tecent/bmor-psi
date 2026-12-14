import Mathlib
import Conjectures.Goldbach.Tp18Crt
import Conjectures.Goldbach.Tp18Stability
import Conjectures.Goldbach.Tp18FourierDivisors
import Conjectures.Goldbach.Tp18GoodPrimeError
open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction.Moebius Topology
noncomputable section
namespace Tp18FloorAux


open Conjectures.Goldbach.Tp18Stability_aux

theorem perG (c d : ℤ) (m : ℕ) (j : Bool) (N : ℤ) (hm : 0 < m) :
    G c d m j (red m N) = G c d m j N := by
  unfold G
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := (red_spec hm N).2.sub_right a
  unfold T R
  rw [perW c d h, unitEq h]

def cap (C : ℝ) := Real.exp (C * ∑' p : ℕ, 1 / (p : ℝ)^2)

theorem major (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h1 : f 1 = 1) (hn : ∀ m, 0 < m → 0 ≤ f m)
    (hm : ∀ a b, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b)
    (hp : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e → f (p^e) ≤ C / (p : ℝ)^2 + 1)
    (n : ℕ) (h : 0 < n) : f n ≤ cap C := by
  have hh : ∀ q : ℕ, 0 < q →
      f q ≤ Real.exp (C * ∑ p ∈ q.primeFactors, 1 / (p : ℝ)^2) := by
    intro q
    induction q using Nat.recOnPosPrimePosCoprime with
    | zero => intro hz; omega
    | one => simp [h1]
    | prime_pow p e hpr he =>
      intro _
      rw [Nat.primeFactors_prime_pow he.ne' hpr, sum_singleton, ← mul_div_assoc, mul_one]
      exact (hp p hpr e he).trans (Real.add_one_le_exp _)
    | coprime a b ha hb hab ia ib =>
      intro _
      rw [hm a b (by omega) (by omega) hab, Nat.primeFactors_mul (by omega) (by omega),
        sum_union hab.disjoint_primeFactors, mul_add, Real.exp_add]
      exact mul_le_mul (ia (by omega)) (ib (by omega)) (hn b (by omega)) (Real.exp_pos _).le
  apply (hh n h).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
      (fun _ _ => by positivity)) hC

def mass (A : ℕ → ℂ) (n : ℕ) := ∑ k ∈ n.divisors, ‖A k‖

theorem mass_mul (A : ℕ → ℂ) (g : ℕ → ℝ) (h0 : A 0 = 0)
    (hs : ∀ m, 0 < m → ∑ k ∈ m.divisors, A k = (g m : ℂ))
    (h1 : g 1 = 1)
    (hm : ∀ a b, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a * g b) :
    ∀ a b, 0 < a → 0 < b → a.Coprime b → mass A (a*b) = mass A a * mass A b := by
  let a : ArithmeticFunction ℂ := ⟨A,h0⟩
  have ht : (a * (zeta : ArithmeticFunction ℂ)).IsMultiplicative := by
    constructor
    · rw [coe_mul_zeta_apply]
      exact (hs 1 one_pos).trans (by simp [h1])
    · intro m n h
      by_cases hm0 : m = 0
      · simp [hm0]
      by_cases hn0 : n = 0
      · simp [hn0]
      have u := Nat.pos_of_ne_zero hm0
      have v := Nat.pos_of_ne_zero hn0
      simp only [coe_mul_zeta_apply, show ⇑a = A from rfl, hs _ (Nat.mul_pos u v), hs _ u, hs _ v,
        hm m n u v h, Complex.ofReal_mul]
  have ha : a.IsMultiplicative := by
    simpa only [mul_assoc, coe_zeta_mul_coe_moebius, mul_one] using
      ht.mul (isMultiplicative_moebius.intCast (R := ℂ))
  let b : ArithmeticFunction ℝ := ⟨fun i => ‖a i‖, by simp⟩
  have hb : b.IsMultiplicative :=
    ⟨by change ‖a 1‖ = 1; rw [ha.1, norm_one], fun {i j} hij => by
      change ‖a (i*j)‖ = ‖a i‖ * ‖a j‖
      rw [ha.2 hij, norm_mul]⟩
  intro m n _ _ h
  have t := (hb.mul (isMultiplicative_zeta.natCast (R := ℝ))).2 h
  simp only [coe_mul_zeta_apply] at t
  exact t

theorem mass_pp (A : ℕ → ℂ) (g : ℕ → ℝ)
    (hs : ∀ m, 0 < m → ∑ k ∈ m.divisors, A k = (g m : ℂ))
    (p : ℕ) (hp : p.Prime) (e : ℕ) :
    mass A (p^(e+1)) = mass A (p^e) + |g (p^(e+1)) - g (p^e)| := by
  have h := hs (p^(e+1)) (pow_pos hp.pos _)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, ← Nat.sum_divisors_prime_pow hp,
    hs _ (pow_pos hp.pos _)] at h
  have t : A (p^(e+1)) = ((g (p^(e+1)) - g (p^e) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, eq_sub_iff_add_eq', ← h]
  unfold mass
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, Nat.sum_divisors_prime_pow hp, t,
    Complex.norm_real, Real.norm_eq_abs]

def stable (g : ℕ → ℝ) :=
  (∀ (p : ℕ), p.Prime → 2 < p → ∀ e : ℕ, 1 ≤ e → g (p^e) = g p) ∧
  (∀ e : ℕ, 3 ≤ e → g (2^e) = g 8)

theorem mass_stable (A : ℕ → ℂ) (g : ℕ → ℝ)
    (hs : ∀ m, 0 < m → ∑ k ∈ m.divisors, A k = (g m : ℂ))
    (ht : stable g) : stable (mass A) := by
  constructor
  · intro p hp h e he
    induction e, he using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [mass_pp A g hs p hp, ht.1 p hp h _ (by omega), ht.1 p hp h k hk, ih]
      simp
  · intro e he
    induction e, he using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [mass_pp A g hs 2 Nat.prime_two, ht.2 _ (by omega), ht.2 k hk, ih]
      simp

theorem cap_pp (f : ℕ → ℝ) (M : ℕ) (C : ℝ) (hM : 8 ≤ M) (hC : 0 ≤ C)
    (ht : stable f) (b : ∀ m : ℕ, 0 < m → m ≤ M → f m * (m : ℝ)^2 ≤ C)
    (l : ∀ p : ℕ, p.Prime → M < p → f p ≤ C / (p : ℝ)^2 + 1) :
    ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e → f (p^e) ≤ C / (p : ℝ)^2 + 1 := by
  intro p hp e he
  have a := hp.two_le
  have u (m : ℕ) (hpm : p ≤ m) (hm : m ≤ M) : f m ≤ C / (p : ℝ)^2 + 1 := by
    have v : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    by_cases z : 0 ≤ f m
    · apply le_add_of_le_of_nonneg _ zero_le_one
      apply (le_div_iff₀ (by positivity : 0 < (p : ℝ)^2)).mpr
      exact (mul_le_mul_of_nonneg_left (by gcongr) z).trans (b m (by omega) hm)
    · exact (le_of_not_ge z).trans (by positivity)
  by_cases h : p = 2
  · subst p
    by_cases d : 3 ≤ e
    · rw [ht.2 e d]
      exact u 8 (by decide) hM
    · interval_cases e <;> apply u <;> norm_num <;> omega
  rw [ht.1 p hp (by omega) e he]
  rcases le_or_gt p M with h'|h'
  · exact u p le_rfl h'
  · exact l p hp h'

theorem series (A : ℕ → ℂ) (g : ℕ → ℝ) (h0 : A 0 = 0)
    (hs : ∀ m, 0 < m → ∑ k ∈ m.divisors, A k = (g m : ℂ))
    (U B : ℝ) (hm : ∀ m, 0 < m → mass A m ≤ U)
    (hb : ∀ m, 0 < m → B ≤ g m) :
    ∃ L : ℝ, B ≤ L ∧ HasSum A (L : ℂ) := by
  let F := fun n : ℕ => insert 0 n.factorial.divisors
  have ht : Tendsto F atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro x hx
    rcases eq_or_ne x 0 with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (Nat.mem_divisors.mpr
      ⟨Nat.dvd_factorial (Nat.pos_of_ne_zero h) ((le_sup (f := id) hx).trans hn),
        (Nat.factorial_pos _).ne'⟩))
  have hz (n : ℕ) : 0 ∉ n.factorial.divisors := by
    simp [Nat.mem_divisors, (Nat.factorial_pos n).ne']
  have H : Summable (fun n => ‖A n‖) := by
    apply summable_of_sum_le (c := U) (fun n => norm_nonneg _)
    intro s
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop s)).exists
    apply (sum_le_sum_of_subset_of_nonneg (show s ⊆ F n from hn)
        (fun x _ _ => norm_nonneg (A x))).trans
    unfold F
    rw [sum_insert (hz _), h0, norm_zero, zero_add]
    exact hm _ (Nat.factorial_pos _)
  have t : Tendsto (fun n => ∑ k ∈ F n, A k) atTop (𝓝 (∑' k, A k)) :=
    (show Tendsto (fun s : Finset ℕ => ∑ k ∈ s, A k) atTop (𝓝 (∑' k, A k))
      from H.of_norm.hasSum).comp ht
  have v : Tendsto (fun n : ℕ => (g n.factorial : ℂ)) atTop (𝓝 (∑' k, A k)) := by
    refine t.congr' (Eventually.of_forall fun n => ?_)
    dsimp [F]
    rw [sum_insert (hz _), h0, zero_add, hs _ (Nat.factorial_pos _)]
  have w : Tendsto (fun n : ℕ => g n.factorial) atTop (𝓝 (∑' k, A k).re) :=
    (Complex.continuous_re.tendsto _).comp v
  refine ⟨_,ge_of_tendsto' w (fun n => hb _ (Nat.factorial_pos _)),?_⟩
  rw [tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp w) v]
  exact H.of_norm.hasSum

theorem away (p : ℕ) (a : ℤ) (ha : 0 < a) (h : a.natAbs < p) : ¬(p : ℤ) ∣ a := by
  intro k
  have := Int.natAbs_le_of_dvd_ne_zero k ha.ne'
  simp at this
  omega

theorem inv_est (x p : ℝ) (hp : 5 ≤ p) (hx : 1 - 12 / p^2 ≤ x) :
    x⁻¹ ≤ 24 / p^2 + 1 := by
  have h : 0 < p^2 := by positivity
  have a : 12 / p^2 ≤ 1 / (2:ℝ) := by
    rw [div_le_iff₀ h]
    nlinarith
  have b : 1 / (2:ℝ) ≤ x := by linarith
  apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < x)).mpr
  have z := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 12 / p^2)
  rw [show 24 / p^2 = 2 * (12 / p^2) by ring]
  linarith

theorem assemble (A : ℕ → ℂ) (g : ℕ → ℝ) (h0 : A 0 = 0)
    (hs : ∀ m, 0 < m → ∑ k ∈ m.divisors, A k = (g m : ℂ))
    (hpos : ∀ m, 0 < m → 0 < g m)
    (hm : ∀ a b, 0 < a → 0 < b → a.Coprime b → g (a*b) = g a * g b)
    (ht : stable g) (M : ℕ) (hM : 8 ≤ M) (C : ℝ) (hC : 24 ≤ C)
    (b : ∀ m : ℕ, 0 < m → m ≤ M → (g m)⁻¹ * (m : ℝ)^2 ≤ C)
    (N : ℤ) (hN : 0 < N)
    (hg : ∀ p : ℕ, p.Prime → M < p →
        |g p - 1 - (if (p : ℤ) ∣ N then 1/(p : ℝ) else 0)| ≤ 12 / (p : ℝ)^2) :
    ∃ L : ℝ, (cap C)⁻¹ ≤ L ∧ HasSum A (L : ℂ) := by
  have h1 : g 1 = 1 := by
    have h := hm 1 1 one_pos one_pos (by decide)
    rw [one_mul] at h
    exact mul_left_cancel₀ (hpos 1 one_pos).ne' (h.symm.trans (mul_one _).symm)
  have i : stable (fun n => (g n)⁻¹) :=
    ⟨fun p hp h e he => congrArg Inv.inv (ht.1 p hp h e he),
      fun e he => congrArg Inv.inv (ht.2 e he)⟩
  have hi := major (fun n => (g n)⁻¹) C (by linarith) (by simp [h1])
    (fun n hn => inv_nonneg.mpr (hpos n hn).le)
    (fun a b ha hb h => by rw [hm a b ha hb h, mul_inv])
    (cap_pp _ M C hM (by linarith) i b (by
      intro p hp h
      have k := (abs_le.mp (hg p hp h)).1
      have z : 0 ≤ (if (p : ℤ) ∣ N then 1/(p : ℝ) else 0) := by split <;> positivity
      have v : 5 ≤ (p : ℝ) := by exact_mod_cast (by omega : 5 ≤ p)
      exact (inv_est (g p) p v (by linarith)).trans
        (add_le_add_left (div_le_div_of_nonneg_right hC (sq_nonneg _)) _)))
  have m1 : mass A 1 = 1 := by
    have h := hs 1 one_pos
    simp [h1] at h
    simp [mass,h]
  let P := M + N.natAbs
  obtain ⟨K,hK⟩ := Finite.bddAbove_range
    (fun m : Fin (P+1) => mass A m.val * (m.val : ℝ)^2)
  let D := max K 12
  have d : 12 ≤ D := le_max_right _ _
  have hD : 0 ≤ D := by linarith
  have md := major (mass A) D hD m1
    (fun n _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (mass_mul A g h0 hs h1 hm)
    (cap_pp _ P D (by unfold P; omega) hD (mass_stable A g hs ht)
      (by
        intro m _ hm'
        apply le_trans _ (le_max_left K 12)
        exact hK ⟨⟨m,by omega⟩,rfl⟩)
      (by
        intro p hp h
        unfold P at h
        have k := hg p hp (by omega)
        rw [ite_eq_right (away p N hN (by omega)), sub_zero] at k
        have x := mass_pp A g hs p hp 0
        simp only [zero_add, pow_zero, pow_one, m1,h1] at x
        rw [x, add_comm]
        exact add_le_add_left (k.trans (div_le_div_of_nonneg_right d (sq_nonneg _))) _))
  apply series A g h0 hs (cap D) _ md
  intro n hn
  exact (inv_le_iff_one_le_mul₀ (by unfold cap; positivity : 0 < cap C)).mpr
    (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ (hpos n hn)).mp (hi n hn))

end Tp18FloorAux

open Tp18FloorAux Conjectures.Goldbach.Tp18Stability_aux

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.Tp18SeriesFloor : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    let V := fun (q : ℕ) (j : Bool) (a : ℤ) => if j then R q a
      else if Int.gcd a q = 1 then (1 : ℚ)/(Nat.totient q : ℚ) else 0
    let H := fun (q : ℕ) (f : ℤ → ℚ) (b : ℕ) =>
      ∑ a ∈ Finset.range q, (f a : ℂ) * Complex.exp
        (2 * Real.pi * Complex.I * a * b / (q : ℂ))
    let A := fun (q : ℕ) (j : Bool) (N : ℤ) =>
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        H q (R q) b * H q (V q j) b *
          Complex.exp (-2 * Real.pi * Complex.I * b * N / (q : ℂ))
    ∃ B : ℝ, 0 < B ∧ ∀ (j : Bool) (N : ℤ), 0 < N →
      (∀ m : ℕ, 0 < m → 0 < G m j N) →
      ∃ L : ℝ, B ≤ L ∧ HasSum (fun q : ℕ => A q j N) (L : ℂ)) := by
  intro c d hc hd hcd
  intro S w R G V H A
  let M := 8 + (c*d).natAbs
  have hM : 8 ≤ M := by unfold M; omega
  obtain ⟨K,hK⟩ := Finite.bddAbove_range
    (fun x : Fin (M+1) × Bool × Fin (M+1) =>
      (G x.1.val x.2.1 x.2.2.val : ℝ)⁻¹ * (x.1.val : ℝ)^2)
  let C := max K 24
  refine ⟨(cap C)⁻¹, by unfold cap; positivity, ?_⟩
  intro j N hN hpos
  let g := fun m => (G m j N : ℝ)
  apply assemble (fun m => A m j N) g _ _ _ _ _ M hM C (le_max_right K _) _ N hN _
  · simp [A]
  · intro m hm
    change (∑ k ∈ m.divisors, A k j N) = ((G m j N : ℝ) : ℂ)
    rw [Complex.ofReal_ratCast]
    exact Conjectures.Goldbach.Tp18FourierDivisors c d hc hd hcd m hm j N
  · intro m hm
    exact Rat.cast_pos.mpr (hpos m hm)
  · intro m n hm hn hco
    have h : G (m*n) j N = G m j N * G n j N :=
      Conjectures.Goldbach.Tp18Crt c d hc hd hcd m n hm hn hco j N
    unfold g
    rw [h, Rat.cast_mul]
  · have t := Conjectures.Goldbach.Tp18Stability c d hc hd hcd j N
    exact ⟨fun p hp h e he => congrArg (fun x : ℚ => (x : ℝ)) (t.1 p hp h e he),
      fun e he => congrArg (fun x : ℚ => (x : ℝ)) (t.2.1 e he)⟩
  · intro m hm hm'
    apply le_trans _ (le_max_left K 24)
    have a := (red_spec hm N).1
    apply hK
    refine ⟨(⟨m,by omega⟩,j,⟨red m N,by omega⟩),?_⟩
    have t : G m j (red m N) = G m j N := perG c d m j N hm
    change (G m j (red m N) : ℝ)⁻¹ * (m : ℝ)^2 = _
    rw [t]
  · intro p hp h
    unfold M at h
    have t : |G p j N - 1 - (if (p : ℤ) ∣ N then 1/(p : ℚ) else 0)| ≤ 12 / (p : ℚ)^2 :=
      Conjectures.Goldbach.Tp18GoodPrimeError c d hc hd hcd p hp (by omega)
        (away p _ (mul_pos hc hd) (by omega)) j N
    have v := (Rat.cast_le (K := ℝ)).mpr t
    by_cases x : (p : ℤ) ∣ N <;> simp [x, g] at v ⊢ <;> exact v
