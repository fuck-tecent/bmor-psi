import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.MoebiusGoldbachComplement

-- Source: KcOmegaSatheShift.Prop118MajorBase by whyself.
section
namespace KcSatheShift.Major
open scoped Real Classical BigOperators FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachSubexp GoldbachSubexpMajor
open GoldbachQuasiRhComp GoldbachMod8aComp
noncomputable section

set_option maxHeartbeats 800000 in
lemma norm_nat_cpow_I {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp
set_option maxHeartbeats 800000 in
lemma nat_mul_cpow (m n : ℕ) (c : ℂ) :
    ((m * n : ℕ) : ℂ) ^ c = (m : ℂ) ^ c * (n : ℂ) ^ c := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
set_option maxHeartbeats 800000 in
lemma norm_moebius_le_one (m : ℕ) :
    ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := by
  unfold ArithmeticFunction.moebius
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> simp
set_option maxHeartbeats 800000 in
lemma card_dirichlet_eq_totient (Q : ℕ) [NeZero Q] :
    Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
  simpa only [Nat.card_eq_fintype_card] using
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
set_option maxHeartbeats 800000 in
lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_cons]
    rw [heq]; exact h1.add h2
set_option maxHeartbeats 800000 in
lemma continuous_nat_cpow_I {k : ℕ} (hk : 0 < k) :
    Continuous (fun s : ℝ => (k : ℂ) ^ ((s : ℂ) * Complex.I)) := by
  have heq : (fun s : ℝ => (k : ℂ) ^ ((s : ℂ) * Complex.I)) =
      fun s : ℝ => Complex.exp (Complex.log (k : ℂ) * ((s : ℂ) * Complex.I)) := by
    funext s; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hk.ne') _
  rw [heq]; fun_prop
set_option maxHeartbeats 800000 in
lemma continuous_q34 (A_set : Finset ℕ) (hA_pos : ∀ b ∈ A_set, 0 < b)
    (V Y ω : ℝ) (η : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q34 A_set V Y ω η Q χ s) := by
  unfold q34
  refine continuous_const.mul (continuous_sum_finset A_set _ fun b hb => ?_)
  exact continuous_const.mul (continuous_nat_cpow_I (hA_pos b hb))
set_option maxHeartbeats 800000 in
lemma continuous_q2w (M h Z : ℕ) (v0 : ℝ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q2w M h Z v0 Q χ s) := by
  unfold q2w
  refine continuous_const.mul (continuous_sum_finset (Finset.Ioc M (2 * M)) _ fun m hm => ?_)
  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have heq : (fun s : ℝ => (m : ℂ) ^ (((s + v0 : ℝ) : ℂ) * Complex.I)) =
      fun s => Complex.exp (Complex.log (m : ℂ) * (((s + v0 : ℝ) : ℂ) * Complex.I)) := by
    funext s; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hm_pos.ne') _
  exact continuous_const.mul (by rw [heq]; fun_prop)
set_option maxHeartbeats 800000 in
lemma continuous_q30 (N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun s : ℝ => q30 N β Q χ s) := by
  unfold q30
  refine continuous_const.mul (continuous_sum_finset (Finset.Ioc N (2 * N)) _ fun n hn => ?_)
  exact continuous_const.mul (continuous_nat_cpow_I (by have := (Finset.mem_Ioc.mp hn).1; omega))
set_option maxHeartbeats 800000 in

set_option maxHeartbeats 800000 in
lemma q72_comp_char_mellin_bound
    {G2D : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℂ} {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hG_cont : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω : ℝ),
      Continuous (Function.uncurry (fun t u : ℝ => G2D q5e r_xh ω t u)))
    (hG_dec : ∀ {r_xh : ℝ}, 1 ≤ r_xh → ∀ (ω t u : ℝ),
      ‖G2D q5e r_xh ω t u‖ ≤ C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)))
    (hG_sep : ∀ {r_xh ω Y X u1 u2 : ℝ}, 1 ≤ r_xh → 0 < Y → 0 < X →
      Y * X ≤ u1 → u1 ≤ 16 * (Y * X) → Y * X ≤ u2 → u2 ≤ 16 * (Y * X) →
      (q5e ((u1 - u2) / (Y * X / r_xh)) : ℂ) * q2h (-(-ω) * ((u1 - u2) / (Y * X / r_xh))) =
        ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * X : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          ((u1 : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ((u2 : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    {A_set : Finset ℕ} {M N q h Z : ℕ} [NeZero q] [NeZero h] [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hq : 1 ≤ q) (hh : 1 ≤ h) (hqZ : q ≤ Z)
    {V Y v0 ω : ℝ} (hV : 0 < V) (hY : 0 < Y)
    (hr : 1 ≤ ((M * N : ℕ) : ℝ) / (h : ℝ))
    (j_arc : ℤ) (η β : ℕ → ℂ)
    (hA_cop : ∀ a ∈ A_set, a.Coprime (q * h))
    (hA_rng : ∀ a ∈ A_set, Y ≤ (a : ℝ) ∧ (a : ℝ) ≤ 4 * Y)
    (hβ_cop : ∀ n ∈ Finset.Ioc N (2 * N), β n ≠ 0 → n.Coprime h ∧ ∀ p ∈ n.primeFactors, Z < p) :
    let X : ℕ := M * N
    let r_xh : ℝ := (X : ℝ) / (h : ℝ)
    let K_sep : ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun ω a b m n r s =>
      (q5e ((((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y)) : ℂ) *
        q2h (-(-ω) * (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) / ((h : ℝ) * Y))
    let lift := DirichletCharacter.changeLevel (dvd_mul_right q h)
    ‖q72_comp A_set M N q h Z V Y v0 ω j_arc η β K_sep‖ ≤
      ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
            ∑ χ : DirichletCharacter ℂ (q * h),
              ‖q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t *
                q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ *
              ‖q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (u - t) *
                q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ (u - t) *
                q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ (u - t)‖ := by
  intro X r_xh K_sep lift
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast Nat.mul_pos hM hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hr_pos : 0 < r_xh := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hYX_pos : 0 < Y * (X : ℝ) := mul_pos hY hX_pos
  have hG_int_t : ∀ u : ℝ, Integrable (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) volume := by
    intro u
    have hc : Continuous (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) :=
      ((hG_cont hr ω).comp (continuous_id.prodMk continuous_const)).norm
    have hdom : Integrable (fun t : ℝ => (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 *
        (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) * (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ))) volume :=
      (inv_sq_full_integral (mul_pos hpi hr_pos)).1.const_mul _
    refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (hG_dec hr ω t u).trans_eq (by ring)
  have hG_int_u : Integrable (fun u : ℝ => ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖) volume := by
    have hint_t_le : ∀ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ ≤
        (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh)) * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by
      intro u
      have hdom := (inv_sq_full_integral (mul_pos hpi hr_pos))
      calc ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖
          ≤ ∫ t : ℝ, (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) :=
            integral_mono (hG_int_t u) (hdom.1.const_mul _) fun t => (hG_dec hr ω t u).trans_eq (by ring)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              ∫ t : ℝ, (1 + |t| / (2 * Real.pi * r_xh)) ^ (-(2 : ℝ)) := integral_const_mul _ _
        _ ≤ (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ))) *
              (2 * (2 * Real.pi * r_xh)) :=
            mul_le_mul_of_nonneg_left hdom.2 (by positivity)
        _ = (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh)) *
              (1 + |u| / (2 * Real.pi)) ^ (-(2 : ℝ)) := by ring
    have hmeas : AEStronglyMeasurable (fun u : ℝ => ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖) volume := by
      have hc : Continuous (fun p : ℝ × ℝ => ‖G2D q5e r_xh ω p.2 p.1‖) :=
        ((hG_cont hr ω).comp continuous_swap).norm
      exact hc.aestronglyMeasurable.integral_prod_right'
    refine ((inv_sq_full_integral hpi).1.const_mul
      (C_G * (1 / r_xh) * (1 + |ω|) ^ 4 * (4 * Real.pi * r_xh))).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hint_t_le u
  have hcop_qh : ∀ k : ℕ, 0 < k → k.Coprime h → (∀ p ∈ k.primeFactors, Z < p) → k.Coprime (q * h) := by
    intro k hk hkh hkr
    refine Nat.coprime_mul_iff_right.mpr ⟨?_, hkh⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_k : Z < p := hkr p (Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (Nat.gcd_dvd_left k q), hk.ne'⟩)
    have hp_q : p ≤ q := Nat.le_of_dvd (by omega) (hdvd.trans (Nat.gcd_dvd_right k q))
    omega
  have hcpow3 : ∀ (x y z : ℕ) (c : ℂ), ((x * y * z : ℕ) : ℂ) ^ c = (x : ℂ) ^ c * (y : ℂ) ^ c * (z : ℂ) ^ c := by
    intro x y z c
    rw [nat_mul_cpow (x * y) z c, nat_mul_cpow x y c]
  have hstar_pow : ∀ (v : ℝ) {r : ℕ}, 0 < r → star ((r : ℂ) ^ ((v : ℂ) * Complex.I)) = (r : ℂ) ^ (((-v : ℝ) : ℂ) * Complex.I) := by
    intro v r hr_pos
    rw [Complex.star_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hr_pos.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hr_pos.ne'), ← Complex.exp_conj]
    congr 1
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_natCast r,
      ← Complex.ofReal_log (Nat.cast_nonneg r), Complex.conj_ofReal]
    push_cast; ring
  have hlift_inv : ∀ ψ₂ : DirichletCharacter ℂ q, (lift ψ₂)⁻¹ = lift ψ₂⁻¹ := fun ψ₂ =>
    (map_inv (DirichletCharacter.changeLevel (dvd_mul_right q h)) ψ₂).symm
  let B1 (χ : DirichletCharacter ℂ (q * h)) (ψ₁ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
    q34 A_set V Y ω η (q * h) (χ * lift ψ₁) t * q2w M h Z v0 (q * h) χ t * q30 N β (q * h) χ t
  let B2 (χ : DirichletCharacter ℂ (q * h)) (ξ ψ₂ : DirichletCharacter ℂ q) (s : ℝ) : ℂ :=
    q34 A_set V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) s *
      q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹ s * q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹ s
  let F_int (ξ ψ₁ ψ₂ : DirichletCharacter ℂ q) (u t : ℝ) : ℂ :=
    G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
      ∑ χ : DirichletCharacter ℂ (q * h), q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)
  have hq72_eq : q72_comp A_set M N q h Z V Y v0 ω j_arc η β K_sep =
      ((((X : ℝ) * Y : ℝ) : ℂ) ^ 2) *
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t := by
    let term_raw (a b m r n s : ℕ) : ℂ :=
      η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
        q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
        star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
        q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
        (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
          q2h ((-(j_arc : ℝ)) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) *
          K_sep ω a b m n r s)
    let term_int (ξ ψ₁ ψ₂ : DirichletCharacter ℂ q) (a b m r n s : ℕ) (u t : ℝ) : ℂ :=
      G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
        ∑ χ : DirichletCharacter ℂ (q * h), q2a_comp q h j_arc χ ξ ψ₁ ψ₂ *
          (η b * q2h (-ω * (b : ℝ) / Y) * (χ * lift ψ₁) (b : ZMod (q * h)) * (b : ℂ) ^ ((t : ℂ) * Complex.I) *
           (χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
            q25 Z m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) *
           (β n * χ (n : ZMod (q * h)) * (n : ℂ) ^ ((t : ℂ) * Complex.I))) *
          (η a * q2h (-(-ω) * (a : ℝ) / Y) * ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (a : ZMod (q * h)) *
            (a : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) *
           ((χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
            ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
            (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I)) *
           (star (β s) * (χ * lift ξ)⁻¹ (s : ZMod (q * h)) * (s : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)))
    have hpt : ∀ a ∈ A_set, ∀ b ∈ A_set, ∀ m ∈ Finset.Ioc M (2 * M), ∀ r ∈ Finset.Ioc M (2 * M),
        ∀ n ∈ Finset.Ioc N (2 * N), ∀ s ∈ Finset.Ioc N (2 * N),
        term_raw a b m r n s =
          ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
            ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t := by
      intro a ha b hb m hm r hr_m n hn s hs
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hr_pos' : 0 < r := by have := (Finset.mem_Ioc.mp hr_m).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hs_pos : 0 < s := by have := (Finset.mem_Ioc.mp hs).1; omega
      by_cases hnz : (m.Coprime h ∧ ∀ p ∈ m.primeFactors, Z < p) ∧
          (r.Coprime h ∧ ∀ p ∈ r.primeFactors, Z < p) ∧ β n ≠ 0 ∧ β s ≠ 0
      · rcases hnz with ⟨⟨hmc, hmr⟩, ⟨hrc, hrr⟩, hbn, hbs⟩
        have hKsep_eq : K_sep ω a b m n r s =
            ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
              (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
              (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
          have hu1_lo : Y * (X : ℝ) ≤ ((b * m * n : ℕ) : ℝ) := by
            have hb1 := (hA_rng b hb).1
            have hm1 : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
            have hn1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc Y * ((M : ℝ) * (N : ℝ)) = Y * (M : ℝ) * (N : ℝ) := by ring
              _ ≤ (b : ℝ) * (m : ℝ) * (n : ℝ) :=
                  mul_le_mul (mul_le_mul hb1 hm1 (by positivity) (by positivity)) hn1 (by positivity) (by positivity)
          have hu1_hi : ((b * m * n : ℕ) : ℝ) ≤ 16 * (Y * (X : ℝ)) := by
            have hb2 := (hA_rng b hb).2
            have hm2 : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm).2
            have hn2 : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc (b : ℝ) * (m : ℝ) * (n : ℝ) ≤ (4 * Y) * (2 * (M : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul hb2 hm2 (by positivity) (by positivity)) hn2 (by positivity) (by positivity)
              _ = 16 * (Y * ((M : ℝ) * (N : ℝ))) := by ring
          have hu2_lo : Y * (X : ℝ) ≤ ((a * r * s : ℕ) : ℝ) := by
            have ha1 := (hA_rng a ha).1
            have hr1 : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).1.le
            have hs1 : (N : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs).1.le
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc Y * ((M : ℝ) * (N : ℝ)) = Y * (M : ℝ) * (N : ℝ) := by ring
              _ ≤ (a : ℝ) * (r : ℝ) * (s : ℝ) :=
                  mul_le_mul (mul_le_mul ha1 hr1 (by positivity) (by positivity)) hs1 (by positivity) (by positivity)
          have hu2_hi : ((a * r * s : ℕ) : ℝ) ≤ 16 * (Y * (X : ℝ)) := by
            have ha2 := (hA_rng a ha).2
            have hr2 : (r : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr_m).2
            have hs2 : (s : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hs).2
            have hXeq : (X : ℝ) = (M : ℝ) * (N : ℝ) := by dsimp [X]; push_cast; rfl
            rw [hXeq]; push_cast
            calc (a : ℝ) * (r : ℝ) * (s : ℝ) ≤ (4 * Y) * (2 * (M : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul ha2 hr2 (by positivity) (by positivity)) hs2 (by positivity) (by positivity)
              _ = 16 * (Y * ((M : ℝ) * (N : ℝ))) := by ring
          have hsep := hG_sep (ω := ω) hr hY hX_pos hu1_lo hu1_hi hu2_lo hu2_hi
          have hden : Y * (X : ℝ) / r_xh = (h : ℝ) * Y := by
            dsimp only [r_xh]; field_simp [hh_pos.ne', hX_pos.ne']
          have hsub : ((b * m * n : ℕ) : ℝ) - ((a * r * s : ℕ) : ℝ) =
              (((b * m * n : ℤ) - (a * r * s : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [hden, hsub, ← mul_div_assoc] at hsep
          simpa [K_sep, r_xh, X] using hsep
        have hqgu := qgu_comp q h j_arc (hA_cop a ha) (hA_cop b hb)
          (hcop_qh m hm_pos hmc hmr) (hcop_qh n hn_pos (hβ_cop n hn hbn).1 (hβ_cop n hn hbn).2)
          (hcop_qh r hr_pos' hrc hrr) (hcop_qh s hs_pos (hβ_cop s hs hbs).1 (hβ_cop s hs hbs).2)
        dsimp only [term_raw]
        rw [hKsep_eq]
        let I_int : ℂ := ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
          (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
          (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
          (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))
        change _ * (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
              q2h ((-(j_arc : ℝ)) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int) = _
        rw [show q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
              q2h ((-(j_arc : ℝ)) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int =
            (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
              q2h ((-(j_arc : ℝ)) * (a : ℝ) / (q : ℝ))) *
              (q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int) by ring, hqgu]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ψ₁ _ => Finset.sum_congr rfl fun ψ₂ _ => ?_
        have hpull : ∀ C0 : ℂ, C0 * I_int =
            ∫ u : ℝ, ∫ t : ℝ, G2D q5e r_xh ω t u *
              (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
              (C0 * (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
                (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) := fun C0 => by
          dsimp only [I_int]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only; rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
        have hrearr : (∑ χ : DirichletCharacter ℂ (q * h),
              η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
                star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              (q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * ((χ * lift ψ₁) (b : ZMod (q * h)) * χ (m : ZMod (q * h)) * χ (n : ZMod (q * h))) *
                star ((χ * lift ξ * lift ψ₂) (a : ZMod (q * h)) * (χ * lift ξ) (r : ZMod (q * h)) *
                  (χ * lift ξ) (s : ZMod (q * h))) *
                (q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) * I_int))) =
            (∑ χ : DirichletCharacter ℂ (q * h),
              η a * η b * (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
                star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * ((χ * lift ψ₁) (b : ZMod (q * h)) * χ (m : ZMod (q * h)) * χ (n : ZMod (q * h))) *
              star ((χ * lift ξ * lift ψ₂) (a : ZMod (q * h)) * (χ * lift ξ) (r : ZMod (q * h)) *
                (χ * lift ξ) (s : ZMod (q * h))) *
              q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y)) * I_int := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hrearr, hpull]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [term_int]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
        have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
        have hst1 : star (if r.Coprime h then (1 : ℂ) else 0) = if r.Coprime h then (1 : ℂ) else 0 := by
          split_ifs; simp
        have hst2 : star (q25 Z r) = q25 Z r := by unfold q25; split_ifs; simp
        have hst3 : star (((ArithmeticFunction.moebius r : ℤ) : ℂ)) = ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
          simp
        have hq2 : q2h (-(-ω) * (a : ℝ) / Y) = q2h (ω * (a : ℝ) / Y) := by congr 1; ring
        rw [hcpow3 b m n, hcpow3 a r s, hmp, hrp, hq2]
        simp only [star_mul', q6l, mul_inv, MulChar.mul_apply, hlift_inv, hst1, hst2, hst3, hstar_pow v0 hr_pos']
        ring
      ·
        have hzero : ((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I) = 0) ∨
            ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
              q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I) = 0) ∨
            β n = 0 ∨ β s = 0 := by
          by_cases h1 : m.Coprime h ∧ ∀ p ∈ m.primeFactors, Z < p
          · by_cases h2 : r.Coprime h ∧ ∀ p ∈ r.primeFactors, Z < p
            · by_cases h3 : β n ≠ 0
              · right; right; right; by_contra h4; exact hnz ⟨h1, h2, h3, h4⟩
              · right; right; left; exact not_not.mp h3
            · right; left
              by_cases hrc : r.Coprime h
              · have hnr : ¬ ∀ p ∈ r.primeFactors, Z < p := fun h' => h2 ⟨hrc, h'⟩
                have : q25 Z r = 0 := ite_eq_right_of_eq_false _ _ (eq_false hnr)
                rw [this]; ring
              · simp [hrc]
          · left
            by_cases hmc : m.Coprime h
            · have hnm : ¬ ∀ p ∈ m.primeFactors, Z < p := fun h' => h1 ⟨hmc, h'⟩
              have : q25 Z m = 0 := ite_eq_right_of_eq_false _ _ (eq_false hnm)
              rw [this]; ring
            · simp [hmc]
        have hlhs0 : term_raw a b m r n s = 0 := by
          dsimp only [term_raw]
          rcases hzero with h0 | h0 | h0 | h0
          · rw [h0]; ring
          · rw [h0, star_zero]; ring
          · rw [h0]; ring
          · rw [h0, star_zero]; ring
        have hrhs0 : ∀ ξ ψ₁ ψ₂ u t, term_int ξ ψ₁ ψ₂ a b m r n s u t = 0 := by
          intro ξ ψ₁ ψ₂ u t
          dsimp only [term_int]
          apply mul_eq_zero_of_right
          refine Finset.sum_eq_zero fun χ _ => ?_
          have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
              (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
            rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
          have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
              star ((r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
            rw [hstar_pow v0 hr_pos', ← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
          rcases hzero with h0 | h0 | h0 | h0
          · have : (if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
                q25 Z m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) = 0 := by
              rw [hmp, ← mul_assoc, h0, zero_mul]
            rw [show χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m *
                (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
                χ (m : ZMod (q * h)) * ((if m.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m *
                (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) by ring, this]; simp
          · have hst0 : star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) = 0 := by rw [h0, star_zero]
            have hst1 : star (if r.Coprime h then (1 : ℂ) else 0) = if r.Coprime h then (1 : ℂ) else 0 := by
              split_ifs <;> simp
            have hst2 : star (q25 Z r) = q25 Z r := by unfold q25; split_ifs <;> simp
            have hst3 : star (((ArithmeticFunction.moebius r : ℤ) : ℂ)) = ((ArithmeticFunction.moebius r : ℤ) : ℂ) := by
              simp
            have hst_r : (if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * star ((r : ℂ) ^ ((v0 : ℂ) * Complex.I)) = 0 := by
              simp only [star_mul', hst1, hst2, hst3] at hst0
              linear_combination hst0
            have : (if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
                q25 Z r * (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) = 0 := by
              rw [hrp, ← mul_assoc, hst_r, zero_mul]
            rw [show (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
                (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
                (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * ((if r.Coprime h then (1 : ℂ) else 0) *
                ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r *
                (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I)) by ring, this]; simp
          · simp [h0]
          · simp [h0]
        rw [hlhs0]
        symm
        refine Finset.sum_eq_zero fun ξ _ => Finset.sum_eq_zero fun ψ₁ _ => Finset.sum_eq_zero fun ψ₂ _ => ?_
        simp [hrhs0 ξ ψ₁ ψ₂]
    have hterm_int : ∀ ξ ψ₁ ψ₂ a b m r n s,
        a ∈ A_set → b ∈ A_set → m ∈ Finset.Ioc M (2 * M) → r ∈ Finset.Ioc M (2 * M) →
        n ∈ Finset.Ioc N (2 * N) → s ∈ Finset.Ioc N (2 * N) →
        (∀ u : ℝ, Integrable (fun t : ℝ => term_int ξ ψ₁ ψ₂ a b m r n s u t) volume) ∧
        Integrable (fun u : ℝ => ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) volume := by
      intro ξ ψ₁ ψ₂ a b m r n s ha hb hm hr_m hn hs
      have ha_pos : 0 < a := by
        have := (hA_rng a ha).1; exact_mod_cast (by linarith : (0 : ℝ) < (a : ℝ))
      have hb_pos : 0 < b := by
        have := (hA_rng b hb).1; exact_mod_cast (by linarith : (0 : ℝ) < (b : ℝ))
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hr_pos' : 0 < r := by have := (Finset.mem_Ioc.mp hr_m).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hs_pos : 0 < s := by have := (Finset.mem_Ioc.mp hs).1; omega
      let C0 : ℂ := ∑ χ : DirichletCharacter ℂ (q * h), q2a_comp q h j_arc χ ξ ψ₁ ψ₂ *
        (η b * q2h (-ω * (b : ℝ) / Y) * (χ * lift ψ₁) (b : ZMod (q * h)) *
          χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I) *
          β n * χ (n : ZMod (q * h))) *
        (η a * q2h (-(-ω) * (a : ℝ) / Y) * ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹) (a : ZMod (q * h)) *
          (χ * lift ξ)⁻¹ (r : ZMod (q * h)) * (if r.Coprime h then (1 : ℂ) else 0) *
          ((ArithmeticFunction.moebius r : ℤ) : ℂ) * q25 Z r * (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) *
          star (β s) * (χ * lift ξ)⁻¹ (s : ZMod (q * h)))
      have hfac : ∀ u t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t =
          C0 * (G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) := by
        intro u t
        dsimp only [term_int, C0]
        rw [hcpow3 b m n, hcpow3 a r s, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hmp : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
            (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]; congr 1; push_cast; ring
        have hrp : (r : ℂ) ^ ((((u - t) + (-v0) : ℝ) : ℂ) * Complex.I) =
            (r : ℂ) ^ (((-v0 : ℝ) : ℂ) * Complex.I) * (r : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hr_pos'.ne')]; congr 1; push_cast; ring
        rw [hmp, hrp]; ring
      have hbmn_pos : (0 : ℝ) < ((b * m * n : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos hb_pos hm_pos) hn_pos
      have hars_pos : (0 : ℝ) < ((a * r * s : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.mul_pos ha_pos hr_pos') hs_pos
      have hcont_ut : Continuous (fun p : ℝ × ℝ =>
          G2D q5e r_xh ω p.2 p.1 * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
        have h1 : Continuous (fun p : ℝ × ℝ => G2D q5e r_xh ω p.2 p.1) :=
          (hG_cont hr ω).comp continuous_swap
        have h2 : Continuous (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((Y * (X : ℝ) : ℝ) : ℂ) * (-(p.1 : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hYX_pos.ne') _
          rw [heq]; fun_prop
        have h3 : Continuous (fun p : ℝ × ℝ => (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((b * m * n : ℕ) : ℂ) ^ ((p.2 : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((b * m * n : ℕ) : ℂ) * ((p.2 : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hbmn_pos.ne') _
          rw [heq]; fun_prop
        have h4 : Continuous (fun p : ℝ × ℝ => (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) := by
          have heq : (fun p : ℝ × ℝ => (((a * r * s : ℕ) : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * Complex.I))) =
              fun p => Complex.exp (Complex.log ((a * r * s : ℕ) : ℂ) * (((p.1 - p.2 : ℝ) : ℂ) * Complex.I)) := by
            funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hars_pos.ne') _
          rw [heq]; fun_prop
        exact ((h1.mul h2).mul h3).mul h4
      have hnorm_phase : ∀ u t : ℝ,
          ‖G2D q5e r_xh ω t u * (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))‖ = ‖G2D q5e r_xh ω t u‖ := by
        intro u t
        rw [norm_mul, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hYX_pos,
          norm_nat_cpow_I (Nat.mul_pos (Nat.mul_pos hb_pos hm_pos) hn_pos) t,
          norm_nat_cpow_I (Nat.mul_pos (Nat.mul_pos ha_pos hr_pos') hs_pos) (u - t)]
        simp
      have ht_int : ∀ u : ℝ, Integrable (fun t : ℝ => term_int ξ ψ₁ ψ₂ a b m r n s u t) volume := by
        intro u
        simp_rw [hfac u]
        refine ((hG_int_t u).mono' (hcont_ut.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => (hnorm_phase u t).le)).const_mul C0
      refine ⟨ht_int, ?_⟩
      have hu_int : Integrable (fun u : ℝ => ∫ t : ℝ, G2D q5e r_xh ω t u *
            (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I))) volume := by
        refine hG_int_u.mono' hcont_ut.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => hnorm_phase u t)
      have heq_u : (fun u : ℝ => ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) =
          fun u => C0 * ∫ t : ℝ, G2D q5e r_xh ω t u *
            (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(u : ℂ) * Complex.I)) *
            (((b * m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)) *
            (((a * r * s : ℕ) : ℂ) ^ (((u - t : ℝ) : ℂ) * Complex.I)) := by
        funext u; rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall (hfac u))
      rw [heq_u]
      exact hu_int.const_mul C0
    have hint_fin_aux : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
        (∀ i ∈ s, Integrable (f i) volume) →
        ((∑ i ∈ s, ∫ x : ℝ, f i x) = ∫ x : ℝ, ∑ i ∈ s, f i x) ∧
        Integrable (fun x : ℝ => ∑ i ∈ s, f i x) volume := by
      intro ι s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        obtain ⟨hsum_eq, hsum_int⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
        have ha_int := hf a (Finset.mem_cons_self a s)
        have heq_f : (fun x : ℝ => ∑ i ∈ Finset.cons a s ha, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
          funext x; rw [Finset.sum_cons]
        refine ⟨?_, by rw [heq_f]; exact ha_int.add hsum_int⟩
        rw [Finset.sum_cons, hsum_eq, ← integral_add ha_int hsum_int, heq_f]
    unfold q72_comp
    have hraw : (∑ a ∈ A_set, ∑ b ∈ A_set, η a * η b *
          ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            (((if m.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) *
              q25 Z m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)) *
              star ((if r.Coprime h then (1 : ℂ) else 0) * ((ArithmeticFunction.moebius r : ℤ) : ℂ) *
              q25 Z r * (r : ℂ) ^ ((v0 : ℂ) * Complex.I)) * β n * star (β s)) *
              (q51 q h (-j_arc) (b * m * n) (a * r * s) * q2h ((j_arc : ℝ) * (b : ℝ) / (q : ℝ)) *
                q2h ((-(j_arc : ℝ)) * (a : ℝ) / (q : ℝ)) * q2h (-ω * (b : ℝ) / Y) * q2h (ω * (a : ℝ) / Y) *
                K_sep ω a b m n r s)) =
        ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), term_raw a b m r n s := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => by dsimp only [term_raw]; ring
    rw [hraw]
    have hsubst : (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), term_raw a b m r n s) =
        ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
              ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t := by
      trans (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
              ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t)
      · exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
          Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r hr_m =>
            Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun s hs => hpt a ha b hb m hm r hr_m n hn s hs
      · simp_rw [Finset.sum_comm (s := Finset.Ioc N (2 * N)) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
        simp_rw [Finset.sum_comm (s := Finset.Ioc M (2 * M)) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
        simp_rw [Finset.sum_comm (s := A_set) (t := (Finset.univ : Finset (DirichletCharacter ℂ q)))]
    rw [hsubst, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ₂ _ => ?_
    let S6 : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := A_set ×ˢ (A_set ×ˢ (Finset.Ioc M (2 * M) ×ˢ (Finset.Ioc M (2 * M) ×ˢ
      (Finset.Ioc N (2 * N) ×ˢ Finset.Ioc N (2 * N)))))
    have hprod_sum : (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ a b m r n s u t) =
        ∑ p ∈ S6, ∫ u : ℝ, ∫ t : ℝ, term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t := by
      simp only [S6, Finset.sum_product]
    have hsum_u := (hint_fin_aux S6 (fun (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) u =>
        ∫ t : ℝ, term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t) (fun p hp => by
      dsimp only [S6] at hp; simp only [Finset.mem_product] at hp
      exact (hterm_int ξ ψ₁ ψ₂ _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2)).1
    rw [hprod_sum, hsum_u]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hsum_t := (hint_fin_aux S6 (fun (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) t =>
        term_int ξ ψ₁ ψ₂ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 u t) (fun p hp => by
      dsimp only [S6] at hp; simp only [Finset.mem_product] at hp
      exact (hterm_int ξ ψ₁ ψ₂ _ _ _ _ _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).1 u)).1
    rw [hsum_t]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F_int, B1, B2, q34, q2w, q30]
    simp only [S6, Finset.sum_product]
    dsimp only [term_int]
    simp_rw [← Finset.mul_sum]
    have hV_ne : (V : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
    have hY_ne : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hX_eq : ((X : ℝ) : ℂ) = (M : ℂ) * (N : ℂ) := by dsimp [X]; push_cast; rfl
    have hswapχ : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → DirichletCharacter ℂ (q * h) → ℂ),
        (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), ∑ χ : DirichletCharacter ℂ (q * h), f a b m r n s χ) =
        ∑ χ : DirichletCharacter ℂ (q * h), ∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M),
          ∑ r ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N), f a b m r n s χ := by
      intro f
      simp_rw [Finset.sum_comm (s := Finset.Ioc N (2 * N)) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
      simp_rw [Finset.sum_comm (s := Finset.Ioc M (2 * M)) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
      simp_rw [Finset.sum_comm (s := A_set) (t := (Finset.univ : Finset (DirichletCharacter ℂ (q * h))))]
    rw [hswapχ]
    have hmlc : ∀ a b c : ℂ, a * (b * c) = b * (a * c) := fun a b c => by ring
    rw [hmlc (((V ^ 2 : ℝ) : ℂ)⁻¹), hmlc ((((X : ℝ) * Y : ℝ) : ℂ) ^ 2)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have h6fac : ∀ (c0 : ℂ) (f1 f2 f3 f4 f5 f6 : ℕ → ℂ),
        (∑ a ∈ A_set, ∑ b ∈ A_set, ∑ m ∈ Finset.Ioc M (2 * M), ∑ r ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ Finset.Ioc N (2 * N), ∑ s ∈ Finset.Ioc N (2 * N),
            c0 * (f2 b * f3 m * f5 n) * (f1 a * f4 r * f6 s)) =
        c0 * ((∑ b ∈ A_set, f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n)) *
             ((∑ a ∈ A_set, f1 a) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) := by
      intro c0 f1 f2 f3 f4 f5 f6
      have h1 : ∀ a b m r n,
          (∑ s ∈ Finset.Ioc N (2 * N), c0 * (f2 b * f3 m * f5 n) * (f1 a * f4 r * f6 s)) =
          (c0 * f1 a * f2 b * f3 m * f4 r * f5 n) * ∑ s ∈ Finset.Ioc N (2 * N), f6 s := fun a b m r n => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have h2 : ∀ a b m r,
          (∑ n ∈ Finset.Ioc N (2 * N), (c0 * f1 a * f2 b * f3 m * f4 r * f5 n) * ∑ s ∈ Finset.Ioc N (2 * N), f6 s) =
          (c0 * f1 a * f2 b * f3 m * f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b m r => by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h3 : ∀ a b m,
          (∑ r ∈ Finset.Ioc M (2 * M), (c0 * f1 a * f2 b * f3 m * f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a * f2 b * f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b m => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have h4 : ∀ a b,
          (∑ m ∈ Finset.Ioc M (2 * M), (c0 * f1 a * f2 b * f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a * f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a b => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have h5 : ∀ a,
          (∑ b ∈ A_set, (c0 * f1 a * f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s)) =
          (c0 * f1 a) * (∑ b ∈ A_set, f2 b) * (∑ m ∈ Finset.Ioc M (2 * M), f3 m) * (∑ r ∈ Finset.Ioc M (2 * M), f4 r) * (∑ n ∈ Finset.Ioc N (2 * N), f5 n) * (∑ s ∈ Finset.Ioc N (2 * N), f6 s) := fun a => by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [h1, h2, h3, h4, h5]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h6fac]
    rw [Complex.ofReal_mul, hX_eq]
    push_cast
    field_simp [hV_ne, hY_ne, hM_ne, hN_ne]
  rw [hq72_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ((X : ℝ) * Y) ^ 2 * ‖∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖
      ≤ ((X : ℝ) * Y) ^ 2 * ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ‖∫ u : ℝ, ∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖ :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))) (sq_nonneg _)
    _ ≤ ((X : ℝ) * Y) ^ 2 * ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
          ∫ u : ℝ, ∫ t : ℝ, ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun ψ₁ _ =>
          Finset.sum_le_sum fun ψ₂ _ => ?_) (sq_nonneg _)
        have hB_bound : ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ (χ : DirichletCharacter ℂ (q * h)) (u t : ℝ),
            ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖ ≤ M_B := by
          let M_η : ℝ := (∑ a ∈ A_set, ‖η a‖) / (Y * V)
          let M_β : ℝ := (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖) / (N : ℝ)
          refine ⟨(M_η * 1 * M_β) * (M_η * 1 * M_β), by positivity, fun χ u t => ?_⟩
          have hq34_bd : ∀ (ω' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q34 A_set V Y ω' η (q * h) χ' s‖ ≤ M_η := by
            intro ω' χ' s
            unfold q34
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hY hV).le, inv_mul_eq_div]
            refine div_le_div_of_nonneg_right ?_ (mul_pos hY hV).le
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
            have hb_pos : 0 < b := by exact_mod_cast (by linarith [(hA_rng b hb).1] : (0 : ℝ) < (b : ℝ))
            rw [norm_mul, norm_mul, norm_mul, norm_nat_cpow_I hb_pos s, mul_one]
            have hq2h : ‖q2h (-ω' * (b : ℝ) / Y)‖ = 1 := by
              unfold q2h; rw [Complex.norm_exp]; simp
            rw [hq2h, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (χ'.norm_le_one _)
          have hq2w_bd : ∀ (v0' : ℝ) (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q2w M h Z v0' (q * h) χ' s‖ ≤ 1 := by
            intro v0' χ' s
            unfold q2w
            have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
            rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div, div_le_one hMpos]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ m ∈ Finset.Ioc M (2 * M), ‖χ' (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) *
                    ((ArithmeticFunction.moebius m : ℤ) : ℂ) * q25 Z m * (m : ℂ) ^ (((s + v0' : ℝ) : ℂ) * Complex.I)‖
                ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (1 : ℝ) := Finset.sum_le_sum fun m hm => by
                  have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_nat_cpow_I hm_pos (s + v0'), mul_one]
                  have h1 := χ'.norm_le_one (m : ZMod (q * h))
                  have h2 : ‖if m.Coprime h then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
                  have h3 : ‖((ArithmeticFunction.moebius m : ℤ) : ℂ)‖ ≤ 1 := norm_moebius_le_one m
                  have h4 : ‖q25 Z m‖ ≤ 1 := by unfold q25; split_ifs <;> simp
                  calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
                        h3 (norm_nonneg _) (by norm_num)) h4 (norm_nonneg _) (by norm_num)
                    _ = 1 := by ring
              _ = (M : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc]; simp; omega
          have hq30_bd : ∀ (β' : ℕ → ℂ) (hβ' : ∀ n ∈ Finset.Ioc N (2 * N), ‖β' n‖ = ‖β n‖)
              (χ' : DirichletCharacter ℂ (q * h)) (s : ℝ),
              ‖q30 N β' (q * h) χ' s‖ ≤ M_β := by
            intro β' hβ' χ' s
            unfold q30
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
            refine div_le_div_of_nonneg_right ?_ hNpos.le
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [norm_mul, norm_mul, hβ' n hn, norm_nat_cpow_I hn_pos s, mul_one]
            exact mul_le_of_le_one_right (norm_nonneg _) (χ'.norm_le_one _)
          have hB1 : ‖B1 χ ψ₁ t‖ ≤ M_η * 1 * M_β := by
            dsimp only [B1]; rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (hq34_bd ω _ t) (hq2w_bd v0 χ t) (norm_nonneg _) (by positivity))
              (hq30_bd β (fun _ _ => rfl) χ t) (norm_nonneg _) (by positivity)
          have hB2 : ‖B2 χ ξ ψ₂ (u - t)‖ ≤ M_η * 1 * M_β := by
            dsimp only [B2]; rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (hq34_bd (-ω) _ (u - t)) (hq2w_bd (-v0) _ (u - t)) (norm_nonneg _) (by positivity))
              (hq30_bd (fun n => star (β n)) (fun n _ => norm_star _) _ (u - t)) (norm_nonneg _) (by positivity)
          exact mul_le_mul hB1 hB2 (norm_nonneg _) (by positivity)
        obtain ⟨M_B, hMB_nn, hMB⟩ := hB_bound
        have hA_pos : ∀ b ∈ A_set, 0 < b := fun b hb => by
          exact_mod_cast (by linarith [(hA_rng b hb).1] : (0 : ℝ) < (b : ℝ))
        have hcont_B1 : ∀ χ, Continuous (fun s : ℝ => B1 χ ψ₁ s) := fun χ =>
          ((continuous_q34 A_set hA_pos V Y ω η (q * h) (χ * lift ψ₁)).mul
            (continuous_q2w M h Z v0 (q * h) χ)).mul (continuous_q30 N β (q * h) χ)
        have hcont_B2 : ∀ χ, Continuous (fun s : ℝ => B2 χ ξ ψ₂ s) := fun χ =>
          ((continuous_q34 A_set hA_pos V Y (-ω) η (q * h) ((χ * lift ξ)⁻¹ * lift ψ₂⁻¹)).mul
            (continuous_q2w M h Z (-v0) (q * h) (χ * lift ξ)⁻¹)).mul
            (continuous_q30 N (fun n => star (β n)) (q * h) (χ * lift ξ)⁻¹)
        have hcont_B : Continuous (fun p : ℝ × ℝ =>
            ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ p.2‖ * ‖B2 χ ξ ψ₂ (p.1 - p.2)‖) :=
          continuous_sum_finset Finset.univ _ fun χ _ =>
            ((hcont_B1 χ).comp continuous_snd).norm.mul
              ((hcont_B2 χ).comp (continuous_fst.sub continuous_snd)).norm
        have hrhs_int_t : ∀ u : ℝ, Integrable (fun t : ℝ =>
            ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) volume := by
          intro u
          have hc : Continuous (fun t : ℝ => ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) := by
            have hc1 : Continuous (fun t : ℝ => ‖G2D q5e r_xh ω t u‖) :=
              ((hG_cont hr ω).comp (continuous_id.prodMk (continuous_const (y := u)))).norm
            have hc2 : Continuous (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (hcont_B1 χ).norm.mul ((hcont_B2 χ).comp (continuous_const.sub continuous_id)).norm
            exact continuous_const.mul (hc1.mul hc2)
          have hdom := (hG_int_t u).const_mul (((q : ℝ) / ((q * h).totient : ℝ)) *
            ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B))
          refine hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
          rw [Real.norm_of_nonneg (by positivity)]
          have hsum_le : (∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) ≤
              (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by
            calc _ ≤ ∑ _χ : DirichletCharacter ℂ (q * h), M_B := Finset.sum_le_sum fun χ _ => hMB χ u t
              _ = (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by simp [Finset.sum_const]
          calc ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)
              ≤ ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ *
                  ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) * ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B) *
                  ‖G2D q5e r_xh ω t u‖ := by ring
        have hrhs_int_u : Integrable (fun u : ℝ => ∫ t : ℝ, ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)) volume := by
          have hc : Continuous (fun p : ℝ × ℝ => ((q : ℝ) / ((q * h).totient : ℝ)) *
              (‖G2D q5e r_xh ω p.2 p.1‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ p.2‖ * ‖B2 χ ξ ψ₂ (p.1 - p.2)‖)) :=
            continuous_const.mul (((hG_cont hr ω).comp continuous_swap).norm.mul hcont_B)
          have hdom := hG_int_u.const_mul (((q : ℝ) / ((q * h).totient : ℝ)) *
            ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B))
          refine hdom.mono' hc.aestronglyMeasurable.integral_prod_right' (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity), ← integral_const_mul]
          refine integral_mono (hrhs_int_t u) ((hG_int_t u).const_mul _) fun t => ?_
          have hsum_le : (∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) ≤
              (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by
            calc _ ≤ ∑ _χ : DirichletCharacter ℂ (q * h), M_B := Finset.sum_le_sum fun χ _ => hMB χ u t
              _ = (Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B := by simp [Finset.sum_const]
          calc ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖)
              ≤ ((q : ℝ) / ((q * h).totient : ℝ)) * (‖G2D q5e r_xh ω t u‖ *
                  ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) * ((Fintype.card (DirichletCharacter ℂ (q * h)) : ℝ) * M_B) *
                  ‖G2D q5e r_xh ω t u‖ := by ring
        have hpt_F : ∀ u t : ℝ, ‖F_int ξ ψ₁ ψ₂ u t‖ ≤ ((q : ℝ) / ((q * h).totient : ℝ)) *
            (‖G2D q5e r_xh ω t u‖ * ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
          intro u t
          dsimp only [F_int]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hYX_pos]
          simp only [Complex.mul_I_re, Complex.neg_im, Complex.ofReal_im, neg_zero, Real.rpow_zero, mul_one]
          calc ‖G2D q5e r_xh ω t u‖ * ‖∑ χ, q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)‖
              ≤ ‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
            _ ≤ ‖G2D q5e r_xh ω t u‖ * ∑ χ, ((q : ℝ) / ((q * h).totient : ℝ)) * (‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_) (norm_nonneg _)
                rw [norm_mul, norm_mul, mul_assoc]
                exact mul_le_mul_of_nonneg_right (qgb_comp q h j_arc χ ξ ψ₁ ψ₂) (by positivity)
            _ = ((q : ℝ) / ((q * h).totient : ℝ)) *
                  (‖G2D q5e r_xh ω t u‖ * ∑ χ, ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖) := by
                rw [← Finset.mul_sum]; ring
        have hF_int_t : ∀ u : ℝ, Integrable (fun t : ℝ => F_int ξ ψ₁ ψ₂ u t) volume := by
          intro u
          have hc : Continuous (fun t : ℝ => F_int ξ ψ₁ ψ₂ u t) := by
            have h1 : Continuous (fun t : ℝ => G2D q5e r_xh ω t u) :=
              (hG_cont hr ω).comp (continuous_id.prodMk continuous_const)
            have h2 : Continuous (fun t : ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
                q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ t * B2 χ ξ ψ₂ (u - t)) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (continuous_const.mul (hcont_B1 χ)).mul ((hcont_B2 χ).comp (continuous_const.sub continuous_id))
            exact (h1.mul continuous_const).mul h2
          exact (hrhs_int_t u).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (hpt_F u))
        have hF_int_u : Integrable (fun u : ℝ => ‖∫ t : ℝ, F_int ξ ψ₁ ψ₂ u t‖) volume := by
          have hc_ut : Continuous (fun p : ℝ × ℝ => F_int ξ ψ₁ ψ₂ p.1 p.2) := by
            have h1 : Continuous (fun p : ℝ × ℝ => G2D q5e r_xh ω p.2 p.1) := (hG_cont hr ω).comp continuous_swap
            have h2 : Continuous (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) := by
              have heq : (fun p : ℝ × ℝ => (((Y * (X : ℝ) : ℝ) : ℂ) ^ (-(p.1 : ℂ) * Complex.I))) =
                  fun p => Complex.exp (Complex.log ((Y * (X : ℝ) : ℝ) : ℂ) * (-(p.1 : ℂ) * Complex.I)) := by
                funext p; exact Complex.cpow_def_of_ne_zero (by exact_mod_cast hYX_pos.ne') _
              rw [heq]; fun_prop
            have h3 : Continuous (fun p : ℝ × ℝ => ∑ χ : DirichletCharacter ℂ (q * h),
                q2a_comp q h j_arc χ ξ ψ₁ ψ₂ * B1 χ ψ₁ p.2 * B2 χ ξ ψ₂ (p.1 - p.2)) :=
              continuous_sum_finset Finset.univ _ fun χ _ =>
                (continuous_const.mul ((hcont_B1 χ).comp continuous_snd)).mul
                  ((hcont_B2 χ).comp (continuous_fst.sub continuous_snd))
            exact (h1.mul h2).mul h3
          refine hrhs_int_u.mono' hc_ut.aestronglyMeasurable.integral_prod_right'.norm
            (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_integral_le_integral_norm _).trans
            (integral_mono (hF_int_t u).norm (hrhs_int_t u) (hpt_F u))
        refine (norm_integral_le_integral_norm _).trans (integral_mono hF_int_u hrhs_int_u fun u => ?_)
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono (hF_int_t u).norm (hrhs_int_t u) (hpt_F u))
    _ = ((X : ℝ) * Y) ^ 2 * ((q : ℝ) / ((q * h).totient : ℝ)) *
          ∑ ξ : DirichletCharacter ℂ q, ∑ ψ₁ : DirichletCharacter ℂ q, ∑ ψ₂ : DirichletCharacter ℂ q,
            ∫ u : ℝ, ∫ t : ℝ, ‖G2D q5e r_xh ω t u‖ *
              ∑ χ : DirichletCharacter ℂ (q * h), ‖B1 χ ψ₁ t‖ * ‖B2 χ ξ ψ₂ (u - t)‖ := by
        simp_rw [integral_const_mul, ← Finset.mul_sum]
        ring
set_option maxHeartbeats 1200000 in

set_option maxHeartbeats 2000000 in
lemma qfx_comp_asymptotic_thresholds
    {C_G C_grh C_M A0 C_beta C_0 A_pos E_t K1 K2 δ0 : ℝ}
    (_hCG_pos : 0 < C_G) (hC_grh : 0 < C_grh) (_hCM_ge1 : 1 ≤ C_M)
    (vu : 0 ≤ A0) (k0 : 0 ≤ C_beta) (hC0 : 0 ≤ C_0)
    (hA_pos : 1 ≤ A_pos) (hEt : E_t = A_pos + 6 * A0 + 2)
    (hK1 : K1 = E_t + 5 * A0 + 2 * C_beta + 10)
    (hK2 : K2 = E_t + K1 + 5 * A0 + 2 * C_beta + 10)
    (hδ0_pos : 0 < δ0) :
    ∀ᶠ L : ℝ in atTop,
    64 ≤ L ∧
    32 * (2 * L) ^ (3 * A0) + 32 < Real.exp ((L / 2) ^ (1 / 10 : ℝ)) ∧
    (2 * L) ^ (1 / 12 : ℝ) ≤ (L / 2) ^ (1 / 10 : ℝ) - Real.log 4 ∧
    (2 * L) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) ∧
    (2 * L) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) ∧
    Real.log 9 ≤ (L / 2) ^ (3 / 10 : ℝ) ∧
    Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 4) ∧
    L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 2) ∧
    16 ≤ Real.exp (L ^ (1 / 12 : ℝ)) ∧
    8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) ≤ L ^ (-K2) / 4 ∧
    8 * (12020 * (3 * L ^ A0)) * (2 * L) *
      (1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) * (10 * L) ^ 2) ≤
      L ^ (-K2) / 4 ∧
    2 * L ^ (K2 + 2 * A0 + 10) + 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) ≤
      L ^ (2 * K2 + 4 * A0 + 20) ∧
    2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ))) ≤
      Real.exp (10 * L) ∧
    2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) ∧
    1 ≤ Real.exp (L * δ0 / 10) - 1 ∧
    Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) - 1 ∧
    2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1) * L) ∧
    Real.exp (L / 2) * Real.exp (L / 4) ≤ Real.exp (L) ∧
    2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 ∧
    192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
      Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 ∧
    C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
      (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
      (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) ≤
      L ^ (-E_t) / 4 ∧
    C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
      L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) ≤
      L ^ (-E_t) / 4 := by
  have h1 : ∀ᶠ L : ℝ in atTop, 64 ≤ L := eventually_ge_atTop 64
  have h2 : ∀ᶠ L : ℝ in atTop, 32 * (2 * L) ^ (3 * A0) + 32 < Real.exp ((L / 2) ^ (1 / 10 : ℝ)) := by
    have ha := eventually_C_log_pow_le_exp_rpow (64 * (4 : ℝ) ^ (3 * A0) + 64) (3 * A0) (1 / 10 : ℝ) (by norm_num)
    have hb := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually ha
    filter_upwards [eventually_ge_atTop (4 : ℝ), hb] with L hL4 hLt
    have hL2 : 1 ≤ L / 2 := by linarith
    have hpow : (2 * L) ^ (3 * A0) = (4 : ℝ) ^ (3 * A0) * (L / 2) ^ (3 * A0) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]; congr 1; ring
    have hge1 : 1 ≤ (L / 2) ^ (3 * A0) := Real.one_le_rpow hL2 (by positivity)
    rw [hpow]
    have h32 : 32 ≤ 32 * (L / 2) ^ (3 * A0) := by nlinarith
    have hpos4 : 0 < (4 : ℝ) ^ (3 * A0) * (L / 2) ^ (3 * A0) := by positivity
    have hposL : 0 < (L / 2) ^ (3 * A0) := by positivity
    dsimp only [id] at hLt
    nlinarith
  have h3 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (1 / 12 : ℝ) ≤ (L / 2) ^ (1 / 10 : ℝ) - Real.log 4 := by
    have ha : Tendsto (fun L : ℝ => ((2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ)) +
        Real.log 4 * L ^ (-(1 / 10 : ℝ)))) atTop (𝓝 0) := by
      have h_a : Tendsto (fun L : ℝ => (2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 60)).const_mul ((2 : ℝ) ^ (1 / 12 : ℝ))
      have h_b : Tendsto (fun L : ℝ => Real.log 4 * L ^ (-(1 / 10 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul (Real.log 4)
      simpa using h_a.add h_b
    have hlt := (tendsto_order.mp ha).2 ((1 / 2 : ℝ) ^ (1 / 10 : ℝ)) (by positivity)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (1 / 10 : ℝ))
    have heq1 : (2 : ℝ) ^ (1 / 12 : ℝ) * L ^ (-(1 / 60 : ℝ)) * L ^ (1 / 10 : ℝ) = (2 * L) ^ (1 / 12 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 60 : ℝ) + 1 / 10 = 1 / 12 by norm_num,
        ← Real.mul_rpow (by norm_num) hLpos.le]
    have heq2 : Real.log 4 * L ^ (-(1 / 10 : ℝ)) * L ^ (1 / 10 : ℝ) = Real.log 4 := by
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 10 : ℝ) + 1 / 10 = 0 by norm_num, Real.rpow_zero, mul_one]
    have heq3 : (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = (L / 2) ^ (1 / 10 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hLpos.le]; congr 1; ring
    rw [add_mul, heq1, heq2, heq3] at hmul
    linarith
  have h4 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (1 / 5 : ℝ) ≤ 2 * L ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h2le : (2 : ℝ) ^ (1 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hLle : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact mul_le_mul h2le hLle (by positivity) (by norm_num)
  have h5 : ∀ᶠ L : ℝ in atTop, (2 * L) ^ (3 / 10 : ℝ) ≤ L ^ (1 / 3 : ℝ) := by
    have ha : Tendsto (fun L : ℝ => (2 : ℝ) ^ (3 / 10 : ℝ) * L ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 30)).const_mul ((2 : ℝ) ^ (3 / 10 : ℝ))
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (1 / 3 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hLpos, show -(1 / 30 : ℝ) + 1 / 3 = 3 / 10 by norm_num,
      ← Real.mul_rpow (by norm_num) hLpos.le, one_mul] at hmul
    exact hmul.le
  have h6 : ∀ᶠ L : ℝ in atTop, Real.log 9 ≤ (L / 2) ^ (3 / 10 : ℝ) := by
    have ha := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    exact (tendsto_atTop.mp ha) (Real.log 9)
  have h7 : ∀ᶠ L : ℝ in atTop, Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 4) := by
    have ha : Tendsto (fun L : ℝ => 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul (2 * (2 : ℝ) ^ (1 / 3 : ℝ))
    have hlt := (tendsto_order.mp ha).2 (1 / 4 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_lt_mul_of_pos_right hLlt hLpos
    have heq : 2 * (2 : ℝ) ^ (1 / 3 : ℝ) * L ^ (-(2 / 3 : ℝ)) * L = 2 * (2 * L) ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add_one hLpos.ne', show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num,
        ← mul_assoc, mul_assoc 2, ← Real.mul_rpow (by norm_num) hLpos.le]
    rw [heq] at hmul; linarith
  have h8 : ∀ᶠ L : ℝ in atTop, L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ)) ≤ Real.exp (L / 2) := by
    have ha := eventually_C_pow_le_rpow 1 A0 (1 / 4 : ℝ) (by norm_num)
    filter_upwards [h7, ha] with L hL7 hLa
    calc L ^ A0 * Real.exp (2 * (2 * L) ^ (1 / 3 : ℝ))
        ≤ Real.exp (1 / 4 * L) * Real.exp (L / 4) :=
          mul_le_mul (by simpa using hLa) hL7 (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (L / 2) := by rw [← Real.exp_add]; congr 1; ring
  have h9 : ∀ᶠ L : ℝ in atTop, 16 ≤ Real.exp (L ^ (1 / 12 : ℝ)) := by
    have ha := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12))
    exact (tendsto_atTop.mp ha) 16
  have h10 : ∀ᶠ L : ℝ in atTop,
      8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) ≤ L ^ (-K2) / 4 := by
    have ha : Tendsto (fun L : ℝ => (4 * 8 * 2 * 12000 * (2 * Real.pi) * 9) * L ^ (-(9 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).const_mul _
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hrew : 8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10)) =
        (8 * 2 * 12000 * (2 * Real.pi) * 9) * (L ^ (1 + 2 * A0) / L ^ (K2 + 2 * A0 + 10)) := by
      have hsq : (L ^ A0) ^ 2 = L ^ (2 * A0) := by
        rw [← Real.rpow_natCast (L ^ A0) 2, ← Real.rpow_mul hLpos.le]; push_cast; congr 1; ring
      have h1L : L * (L ^ A0) ^ 2 = L ^ (1 + 2 * A0) := by
        rw [hsq, Real.rpow_add hLpos, Real.rpow_one]
      calc 8 * (2 * L) * (12000 * (2 * Real.pi) * (3 * L ^ A0) ^ 2 / L ^ (K2 + 2 * A0 + 10))
          = (8 * 2 * 12000 * (2 * Real.pi) * 9) * ((L * (L ^ A0) ^ 2) / L ^ (K2 + 2 * A0 + 10)) := by ring
        _ = _ := by rw [h1L]
    rw [hrew, ← Real.rpow_sub hLpos, show (1 + 2 * A0) - (K2 + 2 * A0 + 10) = -(9 : ℝ) + (-K2) by ring,
      Real.rpow_add hLpos]
    have hpos_K2 : 0 < L ^ (-K2) := Real.rpow_pos_of_pos hLpos (-K2)
    nlinarith
  have h11 : ∀ᶠ L : ℝ in atTop,
      8 * (12020 * (3 * L ^ A0)) * (2 * L) *
        (1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) * (10 * L) ^ 2) ≤
        L ^ (-K2) / 4 := by
    let C11 : ℝ := 4 * 8 * 12020 * 3 * 2 * (1 + C_grh * 100)
    have ha := eventually_C_log_pow_le_exp_rpow (C11 * (4 : ℝ) ^ (A0 + K2 + 3)) (A0 + K2 + 3) (1 / 12 : ℝ) (by norm_num)
    have hb : ∀ᶠ L : ℝ in atTop, C11 * L ^ (A0 + K2 + 3) ≤ Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)) := by
      have hc := eventually_C_log_pow_le_exp_rpow (C11 * ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3))
        (A0 + K2 + 3) (1 / 12 : ℝ) (by norm_num)
      have hd := (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < (4 : ℝ) ^ (12 : ℝ))).eventually hc
      filter_upwards [eventually_ge_atTop (1 : ℝ), hd] with L hL1 hLd
      have hLpos : 0 < L := by linarith
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ (12 : ℝ) := by positivity
      have h1 : (L / (4 : ℝ) ^ (12 : ℝ)) ^ (1 / 12 : ℝ) = (1 / 4 : ℝ) * L ^ (1 / 12 : ℝ) := by
        rw [Real.div_rpow hLpos.le h4pos.le, ← Real.rpow_mul (by norm_num),
          show (12 : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one]
        ring
      have h2 : (L / (4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) = L ^ (A0 + K2 + 3) / ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) :=
        Real.div_rpow hLpos.le h4pos.le (A0 + K2 + 3)
      dsimp only [id] at hLd
      rw [h1, h2] at hLd
      have hne : ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) ≠ 0 := (Real.rpow_pos_of_pos h4pos _).ne'
      have hrew : C11 * ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3) *
          (L ^ (A0 + K2 + 3) / ((4 : ℝ) ^ (12 : ℝ)) ^ (A0 + K2 + 3)) = C11 * L ^ (A0 + K2 + 3) := by
        field_simp [hne]
      rwa [hrew] at hLd
    filter_upwards [eventually_ge_atTop (1 : ℝ), hb] with L hL1 hLb
    have hLpos : 0 < L := by linarith
    have hexp_ge : 1 ≤ Real.exp (L ^ (1 / 12 : ℝ)) := Real.one_le_exp (by positivity)
    have hinv1 : 1 / Real.exp (L ^ (1 / 12 : ℝ)) ≤ Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      rw [one_div, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hLpos.le (1 / 12 : ℝ)])
    have hinv2 : (Real.exp (L ^ (1 / 12 : ℝ))) ^ (-(1 / 4 : ℝ)) = Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hinv2]
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hsum : 1 / Real.exp (L ^ (1 / 12 : ℝ)) + C_grh * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) * (10 * L) ^ 2 ≤
        (1 + C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by
      have h1 : 1 / Real.exp (L ^ (1 / 12 : ℝ)) ≤ L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) :=
        hinv1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hL2)
      have h2 : C_grh * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) * (10 * L) ^ 2 =
          (C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))) := by ring
      linarith
    have hpow_comb : L ^ A0 * L * L ^ 2 = L ^ (A0 + 3) := by
      rw [mul_assoc, show L * L ^ 2 = L ^ (3 : ℝ) by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
        ← Real.rpow_add hLpos]
    have hfin : 4 * (8 * (12020 * (3 * L ^ A0)) * (2 * L) *
        ((1 + C_grh * 100) * L ^ 2 * Real.exp (-((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ))))) ≤ L ^ (-K2) := by
      rw [Real.exp_neg, show 4 * (8 * (12020 * (3 * L ^ A0)) * (2 * L) *
          ((1 + C_grh * 100) * L ^ 2 * (Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)))⁻¹)) =
          C11 * (L ^ A0 * L * L ^ 2) / Real.exp ((1 / 4 : ℝ) * L ^ (1 / 12 : ℝ)) by dsimp [C11]; ring,
        hpow_comb, div_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_right hLb (Real.rpow_pos_of_pos hLpos (-K2)).le
      have hpow_eq : C11 * L ^ (A0 + K2 + 3) * L ^ (-K2) = C11 * L ^ (A0 + 3) := by
        rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
      rw [hpow_eq] at hmul
      linarith
    have hstep := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 * (12020 * (3 * L ^ A0)) * (2 * L))
    linarith
  have h12 : ∀ᶠ L : ℝ in atTop,
      2 * L ^ (K2 + 2 * A0 + 10) + 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) ≤
        L ^ (2 * K2 + 4 * A0 + 20) := by
    have ha : Tendsto (fun L : ℝ => (2 + 32 * 12020 * 3 * 2 * C_grh) * L ^ (-(9 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).const_mul _
    have hlt := (tendsto_order.mp ha).2 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), hlt] with L hL1 hLlt
    have hLpos : 0 < L := by linarith
    have hK2_pos : 0 ≤ K2 := by linarith
    have h1 : L ^ (K2 + 2 * A0 + 10) ≤ L ^ (2 * K2 + 4 * A0 + 11) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : L ^ A0 * L / L ^ (-K2) = L ^ (K2 + A0 + 1) := by
      rw [← Real.rpow_add_one hLpos.ne', ← Real.rpow_sub hLpos]; congr 1; ring
    have h3 : L ^ (K2 + A0 + 1) ≤ L ^ (2 * K2 + 4 * A0 + 11) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h4 : (2 + 32 * 12020 * 3 * 2 * C_grh) * L ^ (2 * K2 + 4 * A0 + 11) ≤ L ^ (2 * K2 + 4 * A0 + 20) := by
      have hmul := mul_lt_mul_of_pos_right hLlt (Real.rpow_pos_of_pos hLpos (2 * K2 + 4 * A0 + 20))
      rw [mul_assoc, ← Real.rpow_add hLpos, show -(9 : ℝ) + (2 * K2 + 4 * A0 + 20) = 2 * K2 + 4 * A0 + 11 by ring,
        one_mul] at hmul
      exact hmul.le
    have hrew : 32 * (12020 * (3 * L ^ A0)) * (2 * L) * C_grh / L ^ (-K2) =
        (32 * 12020 * 3 * 2 * C_grh) * (L ^ A0 * L / L ^ (-K2)) := by ring
    rw [hrew, h2]
    nlinarith [hC_grh]
  have h13 : ∀ᶠ L : ℝ in atTop,
      2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ))) ≤
        Real.exp (10 * L) := by
    have ha := eventually_C_pow_le_rpow 1 K1 1 zero_lt_one
    have hb := eventually_C_pow_le_rpow 1 (K2 + 2 * A0 + 10) 1 zero_lt_one
    have hc : ∀ᶠ L : ℝ in atTop, 2 * L ^ (1 / 4 : ℝ) ≤ L := by
      have hlim : Tendsto (fun L : ℝ => 2 * L ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hlim).2 1 zero_lt_one] with L hL1 hLt
      have hLpos : 0 < L := by linarith
      have hmul := mul_lt_mul_of_pos_right hLt hLpos
      rw [mul_assoc, ← Real.rpow_add_one hLpos.ne', show -(3 / 4 : ℝ) + 1 = 1 / 4 by norm_num, one_mul] at hmul
      exact hmul.le
    filter_upwards [eventually_ge_atTop (4 : ℝ), ha, hb, hc] with L hL4 hLa hLb hLc
    have hexp1 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
    have h1 : 2 ≤ 2 * Real.exp (2 * L) := by nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2 * L)]
    have h2 : Real.exp L * L ^ K1 ≤ Real.exp (2 * L) := by
      calc Real.exp L * L ^ K1 ≤ Real.exp L * Real.exp (1 * L) :=
            mul_le_mul_of_nonneg_left (by simpa using hLa) (Real.exp_pos _).le
        _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : L ^ (K2 + 2 * A0 + 10) ≤ Real.exp (2 * L) :=
      (by simpa using hLb : L ^ (K2 + 2 * A0 + 10) ≤ Real.exp (1 * L)).trans (Real.exp_le_exp.mpr (by linarith))
    have h4 : 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)) ≤ 2 * Real.exp (2 * L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have h12 : (12 : ℝ) ≤ Real.exp (7 * L) := by
      linarith [Real.add_one_le_exp (7 * L)]
    calc 2 * Real.exp (L / 2) * (2 + Real.exp L * L ^ K1 + L ^ (K2 + 2 * A0 + 10) + 2 * Real.exp (2 * L ^ (1 / 4 : ℝ)))
        ≤ 2 * Real.exp L * (6 * Real.exp (2 * L)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
            (by linarith) (by positivity) (by positivity)
      _ = 12 * Real.exp (3 * L) := by
          rw [show 2 * Real.exp L * (6 * Real.exp (2 * L)) = 12 * (Real.exp L * Real.exp (2 * L)) by ring,
            ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (7 * L) * Real.exp (3 * L) := mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
      _ = Real.exp (10 * L) := by rw [← Real.exp_add]; congr 1; ring
  have h14 : ∀ᶠ L : ℝ in atTop, 2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) := by
    have ha : Tendsto (fun L : ℝ => Real.exp (L * δ0 / 60)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_mul_const hδ0_pos).atTop_div_const (by norm_num))
    filter_upwards [(tendsto_atTop.mp ha) 2] with L hL
    calc 2 * Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 60) * Real.exp (L * δ0 / 12) :=
          mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
      _ = Real.exp (L * δ0 / 10) := by rw [← Real.exp_add]; congr 1; ring
  have h15 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.exp (L * δ0 / 10) - 1 := by
    have ha : Tendsto (fun L : ℝ => Real.exp (L * δ0 / 10)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_mul_const hδ0_pos).atTop_div_const (by norm_num))
    filter_upwards [(tendsto_atTop.mp ha) 2] with L hL; linarith
  have h16 : ∀ᶠ L : ℝ in atTop, Real.exp (L * δ0 / 12) ≤ Real.exp (L * δ0 / 10) - 1 := by
    filter_upwards [h14, eventually_ge_atTop (1 : ℝ)] with L hL14 hL1
    have : 1 ≤ Real.exp (L * δ0 / 12) := Real.one_le_exp (by positivity)
    linarith
  have h17 : ∀ᶠ L : ℝ in atTop, 2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1) * L) := by
    have ha := eventually_C_pow_le_rpow 1 (2 * K2 + 4 * A0 + 20) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (6 : ℝ), ha] with L hL6 hLa
    have h1 : 3 ≤ Real.exp (L / 2) := by
      linarith [Real.add_one_le_exp (L / 2)]
    have h2 : L ^ (2 * K2 + 4 * A0 + 20) ≤ Real.exp ((C_0 + 1 / 2) * L) :=
      (by simpa using hLa : L ^ (2 * K2 + 4 * A0 + 20) ≤ Real.exp (1 / 2 * L)).trans
        (Real.exp_le_exp.mpr (by nlinarith))
    have h3 : Real.exp (C_0 * L) ≤ Real.exp ((C_0 + 1 / 2) * L) := Real.exp_le_exp.mpr (by nlinarith)
    have h4 : (2 : ℝ) ≤ Real.exp ((C_0 + 1 / 2) * L) := by
      have := Real.add_one_le_exp ((C_0 + 1 / 2) * L)
      nlinarith
    calc 2 + L ^ (2 * K2 + 4 * A0 + 20) + Real.exp (C_0 * L)
        ≤ 3 * Real.exp ((C_0 + 1 / 2) * L) := by linarith
      _ ≤ Real.exp (L / 2) * Real.exp ((C_0 + 1 / 2) * L) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((C_0 + 1) * L) := by rw [← Real.exp_add]; congr 1; ring
  have h18 : ∀ᶠ L : ℝ in atTop, Real.exp (L / 2) * Real.exp (L / 4) ≤ Real.exp L := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL0
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h19 : ∀ᶠ L : ℝ in atTop,
      2 * C_M * 2 * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 := by
    have ha : Tendsto (fun L : ℝ => Real.exp ((δ0 / 40) * L)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
    have hb : ∀ᶠ L : ℝ in atTop, L ^ (1 / 2 : ℝ) ≤ (δ0 / 40) * L := by
      have hlim : Tendsto (fun L : ℝ => L ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hlim).2 (δ0 / 40) (by positivity)] with L hL1 hLt
      have hLpos : 0 < L := by linarith
      have hmul := mul_lt_mul_of_pos_right hLt hLpos
      rw [← Real.rpow_add_one hLpos.ne', show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmul
      exact hmul.le
    filter_upwards [(tendsto_atTop.mp ha) (8 * C_M), hb] with L hLa hLb
    have h1 : 8 * C_M * Real.exp (-(δ0 / 20) * L) ≤ Real.exp (-(δ0 / 40) * L) := by
      calc 8 * C_M * Real.exp (-(δ0 / 20) * L)
          ≤ Real.exp ((δ0 / 40) * L) * Real.exp (-(δ0 / 20) * L) := mul_le_mul_of_nonneg_right hLa (Real.exp_pos _).le
        _ = Real.exp (-(δ0 / 40) * L) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(δ0 / 40) * L) ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h20 : ∀ᶠ L : ℝ in atTop,
      192 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
        Real.exp (-(L ^ (1 / 2 : ℝ))) / 2 := by
    have ha : Tendsto (fun L : ℝ => (6 * L ^ (-(1 / 3 : ℝ)) + L ^ (-(1 / 6 : ℝ)))) atTop (𝓝 0) := by
      have h_a : Tendsto (fun L : ℝ => 6 * L ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 6
      have h_b := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
      simpa using h_a.add h_b
    have hb : Tendsto (fun L : ℝ => Real.exp ((δ0 / 24) * L ^ (2 / 3 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).const_mul_atTop (by positivity))
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_order.mp ha).2 (δ0 / 24) (by positivity),
      (tendsto_atTop.mp hb) (384 * Real.exp 6)] with L hL1 hLa hLb
    have hLpos : 0 < L := by linarith
    have hmul := mul_lt_mul_of_pos_right hLa (Real.rpow_pos_of_pos hLpos (2 / 3 : ℝ))
    have heq1 : 6 * L ^ (-(1 / 3 : ℝ)) * L ^ (2 / 3 : ℝ) = 6 * L ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; norm_num
    have heq2 : L ^ (-(1 / 6 : ℝ)) * L ^ (2 / 3 : ℝ) = L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    rw [add_mul, heq1, heq2] at hmul
    have h1 : 384 * Real.exp 6 * Real.exp (6 * L ^ (1 / 3 : ℝ)) * Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) ≤
        Real.exp (-(L ^ (1 / 2 : ℝ))) := by
      calc _ ≤ Real.exp ((δ0 / 24) * L ^ (2 / 3 : ℝ)) * Real.exp (6 * L ^ (1 / 3 : ℝ)) *
            Real.exp (-(δ0 / 12) * L ^ (2 / 3 : ℝ)) := by
            gcongr
        _ = Real.exp (6 * L ^ (1 / 3 : ℝ) - (δ0 / 24) * L ^ (2 / 3 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(L ^ (1 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have h21 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta)) / Real.exp L ≤
        L ^ (-E_t) / 4 := by
    let C21 : ℝ := 4 * C_G * 81 * 256 * (2 * Real.pi) ^ 3
    have ha := eventually_C_pow_le_rpow C21 (5 * A0 + 2 * C_beta + E_t) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop (1 : ℝ), ha] with L hL1 hLa
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) = L ^ (5 * A0 + 2 * C_beta) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 * L ^ (2 * C_beta))) =
        C21 * L ^ (5 * A0 + 2 * C_beta) := by
      dsimp [C21]; rw [← hpow]; ring
    rw [div_le_iff₀ (Real.exp_pos L)]
    have hmul := mul_le_mul_of_nonneg_right (by simpa using hLa : C21 * L ^ (5 * A0 + 2 * C_beta + E_t) ≤ Real.exp L)
      (Real.rpow_pos_of_pos hLpos (-E_t)).le
    have heq : C21 * L ^ (5 * A0 + 2 * C_beta + E_t) * L ^ (-E_t) = C21 * L ^ (5 * A0 + 2 * C_beta) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
    rw [heq] at hmul
    linarith
  have h22 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1))) ≤
        L ^ (-E_t) / 4 := by
    let C22 : ℝ := 4 * C_G * 81 * 256 * (2 * Real.pi) ^ 3 * (4 * Real.exp 1 * Real.sqrt Real.pi * 27) * 17
    have ha : Tendsto (fun L : ℝ => C22 * L ^ (-(7 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).const_mul C22
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp ha).2 1 zero_lt_one] with L hL1 hLt
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) * L ^ 3 * L ^ (-K1) = L ^ (-(7 : ℝ)) * L ^ (-E_t) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L 3, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; rw [hK1]; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (256 * (2 * Real.pi) ^ 3 * L ^ A0 *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ (-K1)))) =
        (C22 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by
      calc _ = C22 * ((L ^ A0) ^ 4 * L ^ A0 * L ^ (2 * C_beta) * L ^ 3 * L ^ (-K1)) := by dsimp [C22]; ring
        _ = (C22 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by rw [hpow]; ring
    have hpos := Real.rpow_pos_of_pos hLpos (-E_t)
    nlinarith
  have h23 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1)) ≤
        L ^ (-E_t) / 4 := by
    let C23 : ℝ := 4 * C_G * 81 * 16 * (2 * Real.pi) * (4 * Real.exp 1 * Real.sqrt Real.pi * 27) * 17
    have ha : Tendsto (fun L : ℝ => C23 * L ^ (-(7 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7)).const_mul C23
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp ha).2 1 zero_lt_one] with L hL1 hLt
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L ^ A0 * L ^ (-K2) * L ^ (2 * C_beta) * L ^ 3 * L ^ K1 = L ^ (-(7 : ℝ)) * L ^ (-E_t) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le,
        ← Real.rpow_natCast L 3, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos,
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; rw [hK2]; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (16 * (2 * Real.pi) * L ^ A0 * L ^ (-K2) *
        (4 * Real.exp 1 * Real.sqrt Real.pi * L ^ (2 * C_beta) * (3 * L) ^ 3) * (17 * L ^ K1))) =
        (C23 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by
      calc _ = C23 * ((L ^ A0) ^ 4 * L ^ A0 * L ^ (-K2) * L ^ (2 * C_beta) * L ^ 3 * L ^ K1) := by dsimp [C23]; ring
        _ = (C23 * L ^ (-(7 : ℝ))) * L ^ (-E_t) := by rw [hpow]; ring
    have hpos := Real.rpow_pos_of_pos hLpos (-E_t)
    nlinarith
  have h24 : ∀ᶠ L : ℝ in atTop,
      C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
        L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ)))) ≤
        L ^ (-E_t) / 4 := by
    let C24 : ℝ := 4 * C_G * 81 * 64 * (2 * Real.pi) * 2
    have ha := eventually_C_log_pow_le_exp_rpow C24 (8 * A0 + 2 * C_beta + 2 * K2 + E_t + 21) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), ha] with L hL1 hLa
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ A0) ^ 4 * L * L ^ (2 * C_beta) * L ^ (2 * K2 + 4 * A0 + 20) =
        L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) := by
      rw [← Real.rpow_natCast (L ^ A0) 4, ← Real.rpow_mul hLpos.le, ← Real.rpow_add_one hLpos.ne',
        ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
      push_cast; congr 1; ring
    have hrew : 4 * (C_G * (3 * L ^ A0) ^ 4 * (64 * (2 * Real.pi) * (2 * L) * L ^ (2 * C_beta) *
        L ^ (2 * K2 + 4 * A0 + 20) * Real.exp (-(L ^ (1 / 2 : ℝ))))) =
        C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) / Real.exp (L ^ (1 / 2 : ℝ)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, ← hpow]; dsimp [C24]; ring
    have hmul := mul_le_mul_of_nonneg_right hLa (Real.rpow_pos_of_pos hLpos (-E_t)).le
    have heq : C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + E_t + 21) * L ^ (-E_t) =
        C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]; congr 2; ring
    rw [heq] at hmul
    have hdiv : C24 * L ^ (8 * A0 + 2 * C_beta + 2 * K2 + 21) / Real.exp (L ^ (1 / 2 : ℝ)) ≤ L ^ (-E_t) :=
      (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
    linarith
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]
    with L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24⟩

end
end KcSatheShift.Major

end
