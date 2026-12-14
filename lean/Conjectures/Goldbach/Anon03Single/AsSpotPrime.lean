import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

/-!
Adapted from Goldbach-Proofs contributors, Apache-2.0, CuPrimeAux.lean and
CuSpotAux.lean. For a Gram matrix of prime phases we use the character
of modulus one, keeping even those primes which divide the ambient scale.
-/

open Filter Finset GoldbachSubexpMajor
noncomputable section
namespace ASingle.MA

private lemma dyadic_sum {A H : ℕ} (f : ℕ → ℂ) (δ : ℝ)
    (h : ∀ a b : ℕ, A ≤ a → a ≤ b → b ≤ 2*a → b ≤ H →
      ‖∑ p ∈ (Ioc a b).filter Nat.Prime, f p‖ ≤ δ)
    (n : ℕ) {b : ℕ} (hl : A ≤ b) (hu : b ≤ 2^n*A) (hb : b ≤ H) :
    ‖∑ p ∈ (Ioc A b).filter Nat.Prime, f p‖ ≤ n * δ := by
  induction n generalizing b with
  | zero =>
    have he : b ≤ A := by simpa using hu
    simp [Ioc_eq_empty_of_le he]
  | succ n ih =>
    let c := min b (2^n*A)
    have hAc : A ≤ c := le_min hl (Nat.le_mul_of_pos_left A (by positivity))
    have hcb : c ≤ b := min_le_left _ _
    have hbc : b ≤ 2*c := by
      rw [pow_succ',mul_assoc] at hu
      dsimp [c]
      omega
    have hd : Disjoint ((Ioc A c).filter Nat.Prime) ((Ioc c b).filter Nat.Prime) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      exact (mem_Ioc.mp (mem_filter.mp hp').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
    rw [← Ioc_union_Ioc_eq_Ioc hAc hcb, filter_union, sum_union hd, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (ih hAc (min_le_right _ _) (hcb.trans hb))
      (h c b hAc hcb hbc hb))

private lemma prime_mass {A H : ℕ} (hL : 1 ≤ Real.log (H:ℝ)) :
    (∑ p ∈ (Ioc A H).filter Nat.Prime, (1:ℝ)/p) ≤ 2 * Real.log (H:ℝ) := by
  have hsub : (Ioc A H).filter Nat.Prime ⊆ Icc 1 H := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp.one_le,(mem_Ioc.mp hi).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have hh := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  simp only [one_div]
  linarith

private lemma dyadic_count {H : ℕ} (hH : 1 ≤ H) (hL : 3 ≤ Real.log (H:ℝ)) :
    ((Nat.log 2 H + 1 : ℕ):ℝ) ≤ (Real.log (H:ℝ))^2 := by
  have hpow : (2:ℝ)^Nat.log 2 H ≤ (H:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hH)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith only [hL,hlog,mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 H))]

private lemma phase_log {H b : ℕ} {u : ℝ} (hH : 10 ≤ (H:ℝ))
    (hb : b ≤ H) (hu : |u| ≤ (H:ℝ)^3) :
    Real.log (2 * (2 + |u| + (b:ℝ))) ^ 2 ≤ (6 * Real.log (H:ℝ)) ^ 2 := by
  have hn : 1 ≤ 2 * (2 + |u| + (b:ℝ)) := by linarith [abs_nonneg u,Nat.cast_nonneg (α := ℝ) b]
  refine pow_le_pow_left₀ (Real.log_nonneg hn) ?_ 2
  have h3 := le_self_pow₀ (by linarith : (1:ℝ) ≤ H) (by decide : (3:ℕ) ≠ 0)
  have hbh : (b:ℝ) ≤ H := by exact_mod_cast hb
  calc
    _ ≤ Real.log ((H:ℝ)^6) := by
      refine Real.log_le_log (zero_lt_one.trans_le hn) ?_
      calc
        _ ≤ 10 * (H:ℝ)^3 := by linarith
        _ ≤ (H:ℝ)^3 * (H:ℝ)^3 := by gcongr; linarith
        _ = (H:ℝ)^6 := by ring
    _ = _ := by rw [Real.log_pow]; norm_num

private lemma pay {D C L P t r : ℝ}
    (hC : 0 < C) (hL : 1 ≤ L) (hcap : 37*C ≤ L)
    (hlarge : L^(4*(D+4)) ≤ P)
    (ht : t ≤ L^(-(D+2))) (hr : r ≤ (6*L)^2) :
    C * (t + P^(-(1/4 : ℝ)) * r) ≤ L^(-D) := by
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hquarter : P ^ (-(1/4 : ℝ)) ≤ L^(-(D+4)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlarge (by norm_num : -(1/4 : ℝ) ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul h0.le]
    ring_nf
  have hP := (Real.rpow_pos_of_pos h0 _).trans_le hlarge
  have heq : L^(-(D+4)) * (6*L)^2 = 36 * L^(-(D+2)) := by
    rw [mul_pow, ← mul_assoc, mul_right_comm, ← Real.rpow_two, ← Real.rpow_add h0]
    ring_nf
  calc
    _ ≤ C * (L^(-(D+2)) + L^(-(D+4)) * (6*L)^2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ht ?_) hC.le
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
        (mul_le_mul_of_nonneg_right hquarter (sq_nonneg _))
    _ = (37*C) * L^(-(D+2)) := by rw [heq]; ring
    _ ≤ L^2 * L^(-(D+2)) :=
      mul_le_mul_of_nonneg_right (hcap.trans (le_self_pow₀ hL (by decide))) (by positivity)
    _ = _ := by rw [← Real.rpow_two, ← Real.rpow_add h0]; ring_nf

theorem spot_prime {ε D : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hD : 1 ≤ D) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H:ℝ)
    ∃ S : Finset ℕ, (∀ p ∈ S, 0 < p) ∧
      (∀ p : ℕ, p.Prime → Real.exp (L^(ε/8)) < (p:ℝ) → p ≤ H → p ∈ S) ∧
      (∑ p ∈ S, (1:ℝ)/p) ≤ 2 * L ∧
      ∀ u : ℝ, L^E ≤ |u| → |u| ≤ (H:ℝ)^3 →
      ‖∑ p ∈ S, (p:ℂ)^((u:ℂ)*Complex.I) / (p:ℂ)‖ ≤ L^(-D) := by
  let J := D+2
  refine ⟨J+2,by unfold J; linarith,?_⟩
  obtain ⟨C,hC,hr⟩ := GoldbachSubexp.grh_twisted_prime_reciprocal_sum
  have ht : Tendsto (fun H : ℕ => Real.log (H:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := eventually_C_log_pow_le_exp_rpow 2 (4*(J+4)) (ε/8) (by positivity)
  filter_upwards [ht.eventually hg, ht.eventually_ge_atTop 16,
    ht.eventually_ge_atTop (37*C), eventually_ge_atTop 10] with H hbig h16 hc hH
  intro L
  have hL : 16 ≤ L := h16
  have hL1 : 1 ≤ L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hHr : 10 ≤ (H:ℝ) := by exact_mod_cast hH
  let A := ⌊Real.exp (L^(ε/8))⌋₊
  have hpow : L ≤ L^(4*(J+4)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
      (show 1 ≤ 4*(J+4) by unfold J; linarith)
  have ha : L^(4*(J+4)) ≤ (A:ℝ) := by
    change 2 * L^(4*(J+4)) ≤ Real.exp (L^(ε/8)) at hbig
    have hu : Real.exp (L^(ε/8)) < (A:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hA : 16 ≤ A := by exact_mod_cast hL.trans (hpow.trans ha)
  have hAH : A ≤ H := by
    have he : L^(ε/8) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1
        (show ε/8 ≤ 1 by linarith)
    exact_mod_cast ((Nat.floor_le (Real.exp_nonneg _)).trans
      (Real.exp_le_exp.mpr he)).trans_eq (Real.exp_log (by linarith : 0 < (H:ℝ)))
  refine ⟨(Ioc A H).filter Nat.Prime,fun _ hp => (mem_filter.mp hp).2.pos,?_,
    prime_mass hL1,?_⟩
  · intro p hp hl hh
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (Real.exp_nonneg _)).mpr hl,hh⟩,hp⟩
  intro u hu hu'
  have hsize : H ≤ 2^(Nat.log 2 H + 1)*A :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) H).le.trans
      (Nat.le_mul_of_pos_right _ (by omega))
  refine (dyadic_sum (fun p => (p:ℂ)^((u:ℂ)*Complex.I) / (p:ℂ)) (L^(-J)) ?_
    (Nat.log 2 H + 1) hAH hsize le_rfl).trans ?_
  · intro a b hAa hab hb hbh
    have h16a := hA.trans hAa
    have hlarge := ha.trans (Nat.cast_le.mpr hAa)
    have hmain : 1/(1+|u|) ≤ L^(-(J+2)) := by
      rw [Real.rpow_neg hL0.le,one_div]
      exact inv_anti₀ (by positivity) (hu.trans (by linarith))
    have hrec := hr 1 1 a b h16a hab hb u
    simp only [DirichletCharacter.modOne_eq_one',one_mul,ite_true,Nat.cast_one,mul_one] at hrec
    exact hrec.trans (pay hC hL1 hc hlarge hmain (phase_log hHr hbh hu'))
  · refine (mul_le_mul_of_nonneg_right (dyadic_count (by omega : 1 ≤ H)
      (by linarith : 3 ≤ Real.log (H:ℝ))) (by positivity : 0 ≤ L^(-J))).trans_eq ?_
    change L^2 * L^(-J) = _
    rw [← Real.rpow_two,← Real.rpow_add hL0]
    unfold J
    ring_nf

end ASingle.MA
end
