import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011

/-!
Prime and semiprime coefficients for the switched, ordered Chen boxes.
Uses the GRH estimate and change of character level from Goldbach-Proofs,
Dyadic2kLitHighModulusGhClosure, Part007, and the R4 short sequence condition
in Part011 (Apache-2.0).
Upstream module by logtrusoul
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open scoped Classical

/-- Count ordered representations of a product, allowing a singleton first set. -/
def packet (E Q : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ E, ∑ q ∈ Q, if p*q = n then (1:ℝ) else 0

theorem packet_witness {E Q : Finset ℕ} {n : ℕ} (hn : packet E Q n ≠ 0) :
    ∃ p ∈ E, ∃ q ∈ Q, p*q = n := by
  obtain ⟨p,hp,hs⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨q,hq,h⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact ⟨p,hp,q,hq,by by_contra he; simp [he] at h⟩

theorem packet_bound {E Q : Finset ℕ}
    (hE : E = {1} ∨ ∀ p ∈ E, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    |packet E Q n| ≤ 2 := by
  by_cases hn : packet E Q n = 0
  · simp [hn]
  obtain ⟨x,hx,y,hy,rfl⟩ := packet_witness hn
  have hy' := hQ _ hy
  rw [abs_of_nonneg (show 0 ≤ packet E Q (x*y) by
    unfold packet; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)]
  calc
    packet E Q (x*y) ≤
        ∑ p ∈ E, ((if p = x then (1:ℝ) else 0) + (if p = y then 1 else 0)) := by
      apply sum_le_sum
      intro p hp
      by_cases hz : (∑ q ∈ Q, if p*q = x*y then (1:ℝ) else 0) = 0
      · rw [hz]; split_ifs <;> norm_num
      obtain ⟨q,hq,hq'⟩ := exists_ne_zero_of_sum_ne_zero hz
      have he : p*q = x*y := by by_contra ha; simp [ha] at hq'
      have hp' : 0 < p ∧ (p = x ∨ p = y) := by
        rcases hE with hE|hE
        · simp [hE] at hp hx
          exact ⟨by omega,Or.inl (by omega)⟩
        have hp' := hE _ hp
        refine ⟨hp'.pos,?_⟩
        have hdiv : p ∣ x*y := ⟨q,he.symm⟩
        exact (hp'.dvd_mul.mp hdiv).imp
          (Nat.prime_dvd_prime_iff_eq hp' (hE _ hx)).mp
          (Nat.prime_dvd_prime_iff_eq hp' hy').mp
      rw [sum_eq_single_of_mem _ hq]
      · rw [ite_eq_left he]
        rcases hp'.2 with rfl|rfl <;> split_ifs <;> norm_num <;> contradiction
      · intro b _ hb
        exact ite_eq_right (fun hh => hb (Nat.eq_of_mul_eq_mul_left hp'.1 (hh.trans he.symm)))
    _ ≤ 2 := by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      split_ifs <;> norm_num

theorem packet_sum (E Q I : Finset ℕ) (f : ℕ → ℝ)
    (hs : ∀ p ∈ E, ∀ q ∈ Q, p*q ∈ I) :
    (∑ n ∈ I, packet E Q n * f n) = ∑ p ∈ E, ∑ q ∈ Q, f (p*q) := by
  simp only [packet, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left (hs p hp q hq)]

theorem packet_csum (E Q I : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ I, (packet E Q n : ℂ) * f n) =
      ∑ p ∈ E, ∑ q ∈ Q, if p*q ∈ I then f (p*q) else 0 := by
  simp only [packet, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq]

private theorem packet_inner {d p : ℕ} (χ : DirichletCharacter ℂ d)
    (D X a x : ℕ) (hp : 0 < p) :
    (∑ q ∈ primeInterval D X, if p*q ∈ Ioc a x then χ ((p*q : ℕ) : ZMod d) else 0) =
      χ (p : ZMod d) * ∑ q ∈ primeInterval (max D (a/p)) (min X (x/p)), χ (q : ZMod d) := by
  have he : (primeInterval D X).filter (fun q => p*q ∈ Ioc a x) =
      primeInterval (max D (a/p)) (min X (x/p)) := by
    ext q
    simp only [primeInterval, mem_filter, mem_Ioc, max_lt_iff, le_min_iff,
      Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, mul_comm p q]
    tauto
  rw [← sum_filter, he, mul_sum]
  exact sum_congr rfl fun q _ => by rw [Nat.cast_mul, map_mul]

private theorem packet_interval (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 2 ≤ H →
      ∀ d : ℕ, ∀ [NeZero d], ∀ χ : DirichletCharacter ℂ d,
        χ ≠ 1 → (d:ℝ) ≤ (H:ℝ)^4 → ∀ D X : ℕ, 2 ≤ D → X ≤ H →
        ‖∑ p ∈ primeInterval D X, χ (p : ZMod d)‖ ≤
          C * Real.sqrt (X:ℝ) * (Real.log H)^2 := by
  obtain ⟨C,hC,h⟩ := grh_prime_interval_nonprincipal hgrh
  refine ⟨36*C, by positivity, ?_⟩
  intro H hH d _ χ hχ hd D X hD hX
  by_cases hDX : D ≤ X
  · refine (h d χ hχ D X hD hDX).trans ?_
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from NeZero.pos d)
    have hX' : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hH' : (2:ℝ) ≤ H := by exact_mod_cast hH
    have hz : 1 ≤ 2*(d:ℝ)*X :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hd') hX'
    have hl : Real.log (2*(d:ℝ)*X) ≤ 6*Real.log H := by
      calc
        _ ≤ Real.log ((H:ℝ)^6) := by
          apply Real.log_le_log (by linarith)
          calc
            _ ≤ (H:ℝ) * (H:ℝ)^4 * H := by gcongr
            _ = _ := by ring
        _ = _ := by rw [Real.log_pow]; norm_num
    have hl' := Real.log_nonneg hz
    calc
      _ ≤ C * Real.sqrt (X:ℝ) * (6*Real.log H)^2 := by gcongr
      _ = _ := by ring
  · have h0 : primeInterval D X = ∅ := by
      ext p
      simp only [primeInterval,mem_filter,mem_Ioc,notMem_empty,iff_false]
      intro hh
      omega
    rw [h0,sum_empty,norm_zero]
    positivity

private theorem packet_total {H N U X J : ℕ} {C : ℝ}
    (hH : 2 ≤ H) (hX : (H:ℝ)^(333/1000:ℝ) ≤ X)
    (hUX : U*X ≤ 2*N) (hL : 2*C*(Real.log H)^(J+2) ≤ (H:ℝ)^(1/10:ℝ)) :
    (U:ℝ) * (C * Real.sqrt (X:ℝ) * (Real.log H)^2) ≤ (N:ℝ)/(Real.log H)^J := by
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by omega)
  have hX' : 0 < (X:ℝ) := lt_of_lt_of_le (by positivity) hX
  have hs : 2*C*(Real.log H)^(J+2) ≤ Real.sqrt (X:ℝ) := by
    refine hL.trans (le_trans ?_ (Real.sqrt_le_sqrt hX))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num)
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos hh
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 by norm_num)
  calc
    _ = (U:ℝ) * Real.sqrt (X:ℝ) * (2*C*(Real.log H)^(J+2)) := by rw [pow_add]; ring
    _ ≤ (U:ℝ) * Real.sqrt (X:ℝ) * Real.sqrt (X:ℝ) := by gcongr
    _ = (U:ℝ) * X := by rw [mul_assoc, Real.mul_self_sqrt hX'.le]
    _ ≤ (N:ℝ) * 2 := by rw [mul_comm (N:ℝ)]; exact_mod_cast hUX

/-- A packet with one large prime variable is a short sequence admissible for
the R4 small-character estimate. All ranges may move with the ambient scale. -/
theorem packet_short (hgrh : DirichletGRH) (u J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (E : Finset ℕ) (D X N : ℕ),
      (∀ p ∈ E, 0 < p) → 2 ≤ D → X ≤ H →
      (H:ℝ)^(333/1000:ℝ) ≤ X → E.card*X ≤ 2*N →
      R4ShortAt H N u 3 J (fun n => (packet E (primeInterval D X) n : ℂ)) := by
  obtain ⟨C,hC,h⟩ := packet_interval hgrh
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 2, ht.eventually
      (abl_eventually_logPower_mul_le_rpow u (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)<1 by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow (J+2)
      (show 0 < 2*C by positivity) (show (0:ℝ)<1/10 by norm_num))]
    with H hH hqH hL
  rw [one_mul,Real.rpow_one] at hqH
  intro E D X N hE hD hX hx hUX q _ χ hχ hq b a x hb hb'
  have : NeZero b := ⟨hb.ne'⟩
  let χ' := χ.changeLevel (dvd_mul_right q b)
  have hχ' : χ' ≠ 1 := fun e =>
    hχ (DirichletCharacter.changeLevel_injective (dvd_mul_right q b)
      (e.trans (DirichletCharacter.changeLevel_one _).symm))
  have hd : ((q*b:ℕ):ℝ) ≤ (H:ℝ)^4 := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (H:ℝ) * (H:ℝ)^3 := mul_le_mul (hq.trans hqH) hb' (by positivity) (by positivity)
      _ = _ := by ring
  rw [← sum_changeLevel_natCast]
  rw [packet_csum E _ _ (fun n => χ' (n : ZMod (q*b)))]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (packet_total hH hx hUX hL)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [packet_inner χ' D X a x (hE p hp), norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ'.norm_le_one _)).trans ?_
  refine (h H hH _ χ' hχ' hd _ _ (hD.trans (le_max_left _ _))
    ((min_le_left _ _).trans hX)).trans ?_
  have hmin := min_le_left X (x/p)
  gcongr

end ChenBox
end
