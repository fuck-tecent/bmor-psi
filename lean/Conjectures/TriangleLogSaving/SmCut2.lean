import Mathlib

/- Integrate the product characters on the unit cube. A number up
   to K has at most one prime divisor above sqrt K, with exponent one;
   grouping by that divisor leaves a disjoint collection of first modes. -/
section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace MCut

noncomputable section
variable {K : ℕ}
abbrev X (K : ℕ) := Fin (K+1) → ℝ
def cube (K : ℕ) := Set.Icc (0 : X K) (fun _ => 1)
def wave (a : Fin (K+1) → ℕ) (x : X K) : ℂ :=
  Complex.exp (I * ((∑ p : Fin (K+1), (a p : ℝ) * (2*Real.pi*x p) : ℝ) : ℂ))

theorem wc (a : Fin (K+1) → ℕ) : Continuous (wave a) := by
  unfold wave
  fun_prop

theorem wave_zero (x : X K) : wave 0 x = 1 := by
  simp [wave]

def factor (m n : ℕ) (x : ℝ) : ℂ :=
  Complex.exp ((((m:ℂ)-(n:ℂ))*(2*Real.pi*I))*x)

theorem factor_mean (m n : ℕ) :
    (∫ x in Set.Icc (0:ℝ) 1, factor m n x) = if m = n then 1 else 0 := by
  by_cases h : m = n
  · subst n
    simp [factor, Real.volume_real_Icc]
  have hc : (m:ℂ)-(n:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hd : ((m:ℂ)-(n:ℂ))*(2*Real.pi*I) ≠ 0 := by
    exact mul_ne_zero hc (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [ite_eq_right h, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold factor
  rw [integral_exp_mul_complex hd]
  simp [sub_mul, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I]

theorem pair_factor (a b : Fin (K+1) → ℕ) (x : X K) :
    wave a x * conj (wave b x) = ∏ p, factor (a p) (b p) (x p) := by
  unfold wave factor
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  push_cast
  ring

theorem orth (a b : Fin (K+1) → ℕ) :
    (∫ x in cube K, wave a x * conj (wave b x)) = if a = b then 1 else 0 := by
  classical
  simp_rw [pair_factor]
  unfold cube
  rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i => factor (a i) (b i))]
  simp only [Pi.zero_apply, factor_mean]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (mt funext h)
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem mass (K : ℕ) (u : ℂ) : (∫ _x in cube K, u) = u := by
  have h := orth (K:=K) 0 0
  simp only [wave_zero, map_one, mul_one, ↓reduceIte] at h
  simpa only [mul_one] using (integral_const_mul (μ:=volume.restrict (cube K)) u
      (fun _ => (1:ℂ))).trans (congrArg (u * ·) h)

theorem energy (S : Finset ℕ) (a : ℕ → Fin (K+1) → ℕ) (v : ℕ → ℂ)
    (ha : Set.InjOn a (↑S : Set ℕ)) :
    (∫ x in cube K, ‖∑ n ∈ S, v n * wave (a n) x‖^2) = ∑ n ∈ S, ‖v n‖^2 := by
  classical
  let B (i j : ℕ) (x : X K) := (v i * conj (v j)) * (wave (a i) x * conj (wave (a j) x))
  have hB (i j : ℕ) : Continuous (B i j) := by
    unfold B
    exact continuous_const.mul ((wc _).mul (wc _).star)
  have hpoint (x : X K) : ((‖∑ i ∈ S, v i * wave (a i) x‖^2 : ℝ) : ℂ)
      = ∑ i ∈ S, ∑ j ∈ S, B i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold B
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hpoint]
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun i _ => (show Continuous (fun x => ∑ j ∈ S, B i j x) from
    continuous_finsetSum _ (fun j _ => hB i j)).integrableOn_Icc)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [integral_finsetSum (μ:=volume.restrict (cube K)) S (fun j _ => (hB i j).integrableOn_Icc)]
  rw [Finset.sum_eq_single_of_mem i hi]
  · unfold B
    rw [integral_const_mul, orth, ite_eq_left rfl, mul_one,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro j hj hne
    have hd : a i ≠ a j := fun h => hne (ha hi hj h).symm
    unfold B
    rw [integral_const_mul, orth, ite_eq_right hd, mul_zero]

end
end MCut
end


section
namespace MCut
open Finset
variable {K p q n : ℕ}

def hi (K p : ℕ) : Prop := p.Prime ∧ K < p*p ∧ p ≤ K

noncomputable section
open scoped Classical

def big (K : ℕ) := (Finset.Icc 1 K).filter (hi K)
def bare (K n : ℕ) := ∀ p ∈ big K, ¬ p ∣ n
def unitv (K p : ℕ) (i : Fin (K+1)) := if i.val = p then 1 else 0
def coeff (K n : ℕ) (i : Fin (K+1)) := if hi K i.val then n.factorization i.val else 0

theorem mem_big : p ∈ big K ↔ hi K p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.pos,h.2.2⟩,h⟩

theorem prod_big (hp : hi K p) (hq : hi K q) : K < p*q := by
  rcases le_total p q with h|h
  · exact hp.2.1.trans_le (Nat.mul_le_mul_left _ h)
  · exact hq.2.1.trans_le (Nat.mul_le_mul_right _ h)

theorem uniq (hn : n ∈ Finset.Icc 1 K) (hp : p ∈ big K) (hq : q ∈ big K)
    (hp' : p ∣ n) (hq' : q ∣ n) : p = q := by
  by_contra h
  have hp1 := mem_big.mp hp
  have hq1 := mem_big.mp hq
  have hdiv := ((Nat.coprime_primes hp1.1 hq1.1).mpr h).mul_dvd_of_dvd_of_dvd hp' hq'
  exact (prod_big hp1 hq1).not_ge ((Nat.le_of_dvd (mem_Icc.mp hn).1 hdiv).trans
    (mem_Icc.mp hn).2)

theorem coeff_of_dvd (hn : n ∈ Finset.Icc 1 K) (hp : p ∈ big K) (hd : p ∣ n) :
    coeff K n = unitv K p := by
  have hp1 := mem_big.mp hp
  funext i
  unfold coeff unitv
  by_cases he : i.val = p
  · rw [he, ite_eq_left hp1, ite_eq_left rfl]
    obtain ⟨m,rfl⟩ := hd
    have hm : m ≠ 0 := by
      intro hm
      simp [hm] at hn
    have hlt : m < p := by
      by_contra! hh
      exact hp1.2.1.not_ge ((Nat.mul_le_mul_left p hh).trans (mem_Icc.mp hn).2)
    rw [Nat.factorization_mul hp1.1.ne_zero hm, Finsupp.add_apply,
      hp1.1.factorization_self, Nat.factorization_eq_zero_of_lt hlt, Nat.add_zero]
  · rw [ite_eq_right he]
    split
    next hi' =>
      exact Nat.factorization_eq_zero_of_not_dvd (fun h =>
        he (uniq hn (mem_big.mpr hi') hp h hd))
    next => rfl

theorem coeff_of_bare (h : bare K n) : coeff K n = 0 := by
  funext i
  unfold coeff
  split
  next hi' => exact Nat.factorization_eq_zero_of_not_dvd (h i.val (mem_big.mpr hi'))
  next => rfl

theorem unitv_ne_zero (hp : p ∈ big K) : unitv K p ≠ 0 := by
  intro h
  have hh := congrFun h ⟨p, Nat.lt_succ_of_le (mem_big.mp hp).2.2⟩
  simp [unitv] at hh

theorem unitv_inj (K : ℕ) : Set.InjOn (unitv K) (↑(big K) : Set ℕ) := by
  intro p hp q _ h
  have hh := congrFun h ⟨p, Nat.lt_succ_of_le (mem_big.mp hp).2.2⟩
  by_contra he
  simp [unitv,he] at hh

theorem multiples (hp : p ∈ big K) (v : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 (K/p), v (p*m)) =
      ∑ n ∈ (Finset.Icc 1 K).filter (fun n => p ∣ n), v n := by
  have hp0 := (mem_big.mp hp).1.pos
  apply Finset.sum_bij (fun m _ => p*m)
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 h1,
      (Nat.mul_comm p m) ▸ (Nat.le_div_iff_mul_le hp0).mp h2⟩, dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hp0 he
  · intro n hn
    obtain ⟨hn,m,rfl⟩ := mem_filter.mp hn
    refine ⟨m,mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp0).mpr ?_⟩, rfl⟩
    · by_contra! h
      simp [show m = 0 by omega] at hn
    · rw [Nat.mul_comm]
      exact (mem_Icc.mp hn).2
  · intros; rfl

end
end MCut
end


section
open MeasureTheory Finset
namespace MCut
open scoped Classical
noncomputable section
variable {K : ℕ}
def plain (K : ℕ) (v : ℕ → ℂ) :=
  ∑ n ∈ (Finset.Icc 1 K).filter (bare K), v n
def basket (K : ℕ) (v : ℕ → ℂ) (p : ℕ) :=
  ∑ m ∈ Finset.Icc 1 (K/p), v (p*m)

theorem split_sum (v : ℕ → ℂ) (x : X K) :
    ∑ n ∈ Finset.Icc 1 K, v n * wave (coeff K n) x =
      plain K v + ∑ p ∈ big K, basket K v p * wave (unitv K p) x := by
  have h (p : ℕ) (hp : p ∈ big K) :
      basket K v p * wave (unitv K p) x =
        ∑ n ∈ Finset.Icc 1 K, if p ∣ n then v n * wave (unitv K p) x else 0 := by
    unfold basket
    rw [multiples hp, Finset.sum_mul, Finset.sum_filter]
  rw [sum_congr (s₁:=big K) rfl h, Finset.sum_comm]
  unfold plain
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_congr rfl ?_
  intro n hn
  by_cases h0 : bare K n
  · rw [coeff_of_bare h0, wave_zero, mul_one, ite_eq_left h0,
      Finset.sum_eq_zero (fun p hp => ite_eq_right (h0 p hp)), add_zero]
  · rw [ite_eq_right h0, zero_add]
    unfold bare at h0
    push Not at h0
    obtain ⟨p,hp,hd⟩ := h0
    rw [coeff_of_dvd hn hp hd, Finset.sum_eq_single_of_mem p hp, ite_eq_left hd]
    intro q hq he
    exact ite_eq_right (fun hdq => he (uniq hn hq hp hdq hd))

theorem moments (K : ℕ) (v : ℕ → ℂ) :
    (∫ x in cube K, ∑ n ∈ Finset.Icc 1 K, v n * wave (coeff K n) x) = plain K v ∧
    (∫ x in cube K, ‖(∑ n ∈ Finset.Icc 1 K, v n * wave (coeff K n) x) - plain K v‖^2) =
      ∑ p ∈ big K, ‖basket K v p‖^2 := by
  simp_rw [split_sum, add_sub_cancel_left]
  refine ⟨?_,energy _ _ _ (unitv_inj K)⟩
  have hc (p : ℕ) : Continuous (fun x => basket K v p * wave (unitv K p) x) :=
    continuous_const.mul (wc _)
  rw [integral_add (μ:=volume.restrict (cube K)) continuous_const.integrableOn_Icc
       (continuous_finsetSum _ (fun p _ => hc p)).integrableOn_Icc,
      mass, integral_finsetSum (μ:=volume.restrict (cube K)) _ (fun p _ => (hc p).integrableOn_Icc)]
  suffices (∑ p ∈ big K, ∫ x in cube K, basket K v p * wave (unitv K p) x) = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro p hp
  have h := orth (unitv K p) 0
  simp only [wave_zero, map_one, mul_one, ite_eq_right (unitv_ne_zero hp)] at h
  rw [integral_const_mul, h, mul_zero]
end
end MCut
end


open MCut
theorem Conjectures.TriangleLogSaving.SmCut2 : open scoped Classical in
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (K : ℕ) (h : ℕ → ℂ) (z : ℂ), 4 ≤ K →
  let hi : ℕ → Prop := fun p => p.Prime ∧ K < p * p ∧ p ≤ K
  let X := Fin (K + 1) → ℝ
  let B : Set X := Set.Icc (0 : X) (fun _ => 1)
  let F : X → ℂ := fun x =>
    ∑ n ∈ Finset.Icc 1 K, h n *
      e (∑ p : Fin (K + 1), if hi p.val then
        (n.factorization p.val : ℝ) * (2 * Real.pi * x p) else 0) *
      (n : ℂ) ^ (-1 / 2 - Complex.I * z)
  let F₀ : ℂ :=
    ∑ n ∈ (Finset.Icc 1 K).filter (fun n => ∀ p ∈ (Finset.Icc 1 K).filter hi, ¬ p ∣ n),
      h n * (n : ℂ) ^ (-1 / 2 - Complex.I * z)
  (∫ x in B, F x) = F₀ ∧
  (∫ x in B, ‖F x - F₀‖ ^ 2) =
    ∑ p ∈ (Finset.Icc 1 K).filter hi,
      ‖∑ m ∈ Finset.Icc 1 (K / p), h (p * m) * ((p * m : ℕ) : ℂ) ^ (-1 / 2 - Complex.I * z)‖ ^ 2 := by
  classical
  intro e K h z _ hi' X' B F F₀
  let v (n : ℕ) := h n * (n : ℂ)^(-1 / 2 - Complex.I * z)
  have heq : F = fun x : X K => ∑ n ∈ Finset.Icc 1 K, v n * wave (coeff K n) x := by
    funext x
    apply Finset.sum_congr rfl
    intro n _
    unfold v
    rw [mul_right_comm]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      by_cases H : hi' i.val
      · simp only [coeff, ite_eq_left H, ite_eq_left (show hi K i.val from H)]
      · simp only [coeff, ite_eq_right H, ite_eq_right (show ¬ hi K i.val from H),
          Nat.cast_zero, zero_mul]
  have hP : (Finset.Icc 1 K).filter hi' = big K := by
    ext p
    rw [Finset.mem_filter, big, Finset.mem_filter]
    rfl
  have hf : F₀ = plain K v := by
    unfold F₀ plain bare
    simp only [hP]
    apply Finset.sum_congr
    · ext i
      simp only [Finset.mem_filter]
    · intros; rfl
  rw [heq,hf,hP]
  exact moments K v
