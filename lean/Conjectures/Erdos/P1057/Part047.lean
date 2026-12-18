import Conjectures.Erdos.P1057.Part046

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_four_box_shifted_mean_square
    (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    {D₀ A₀ B₀ C₀ U : ℝ} (hD₀ : 0 ≤ D₀) (hA₀ : 0 ≤ A₀)
    (hB₀ : 0 ≤ B₀) (hC₀ : 0 ≤ C₀) (hU : 0 < U)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hδ : ∀ d ∈ D, ‖δ d‖ ≤ D₀) (hα : ∀ a ∈ A, ‖α a‖ ≤ A₀)
    (hβ : ∀ b ∈ B, ‖β b‖ ≤ B₀) (hγ : ∀ c ∈ C, ‖γ c‖ ≤ C₀)
    (N : ℕ) (hproduct : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      U ≤ ((d*a*b*c : ℕ) : ℝ) ∧ d*a*b*c ≤ N)
    (T v : ℝ) (hT : 0 ≤ T) :
    (∫ t in Set.Icc (-T) T,
      ‖(∑ d ∈ D, δ d * harmonicMellinWeight (t + v) d) *
        (∑ a ∈ A, α a * harmonicMellinWeight (t + v) a) *
        (∑ b ∈ B, β b * harmonicMellinWeight (t + v) b) *
        (∑ c ∈ C, γ c * harmonicMellinWeight (t + v) c)‖ ^ 2) ≤
      (2*T + 4*(N : ℝ)*(1 + Real.log N)) *
        ((D₀*A₀*B₀*C₀)^2 * ((N : ℝ)*(1 + Real.log N)^15) / U^2) := by
  classical
  let S := (D ×ˢ (A ×ˢ (B ×ˢ C))).image
    (fun q => q.1*q.2.1*q.2.2.1*q.2.2.2)
  let δ' : ℕ → ℂ := fun n => if n ∈ D then δ n else 0
  let α' : ℕ → ℂ := fun n => if n ∈ A then α n else 0
  let β' : ℕ → ℂ := fun n => if n ∈ B then β n else 0
  let γ' : ℕ → ℂ := fun n => if n ∈ C then γ n else 0
  have hS : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ U ≤ (n : ℝ) := by
    intro n hn
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hn
    obtain ⟨hd, ha, hb, hc⟩ := by simpa only [mem_product] using hq
    have hp := hproduct q.1 hd q.2.1 ha q.2.2.1 hb q.2.2.2 hc
    exact ⟨mul_pos (mul_pos (mul_pos (hD _ hd) (hA _ ha)) (hB _ hb)) (hC _ hc),
      hp.2, hp.1⟩
  have hrepr (z : ℝ) :
      (∑ n ∈ S, endpointFourConvolution δ' α' β' γ' n * harmonicMellinWeight z n) =
        (∑ d ∈ D, δ d * harmonicMellinWeight z d) *
        (∑ a ∈ A, α a * harmonicMellinWeight z a) *
        (∑ b ∈ B, β b * harmonicMellinWeight z b) *
        (∑ c ∈ C, γ c * harmonicMellinWeight z c) := by
    have he := endpoint_four_finite_mellin S D A B C δ' α' β' γ' hD hA hB hC
      (by intro n hn; simp [δ', hn]) (by intro n hn; simp [α', hn])
      (by intro n hn; simp [β', hn]) (by intro n hn; simp [γ', hn])
      (by
        intro d hd a ha b hb c hc
        exact mem_image.mpr ⟨(d,a,b,c), by simp [hd, ha, hb, hc], rfl⟩) z
    simpa [δ', α', β', γ', Finset.inter_self] using he
  have he := endpoint_four_convolution_reciprocal_energy δ' α' β' γ'
    hD₀ hA₀ hB₀ hC₀ hU
    (by
      intro n
      dsimp only [δ']
      split_ifs with hn
      · exact hδ n hn
      · simpa only [norm_zero] using hD₀)
    (by
      intro n
      dsimp only [α']
      split_ifs with hn
      · exact hα n hn
      · simpa only [norm_zero] using hA₀)
    (by
      intro n
      dsimp only [β']
      split_ifs with hn
      · exact hβ n hn
      · simpa only [norm_zero] using hB₀)
    (by
      intro n
      dsimp only [γ']
      split_ifs with hn
      · exact hγ n hn
      · simpa only [norm_zero] using hC₀)
    S N (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩) (fun n hn => (hS n hn).2.2)
  calc
    _ = ∫ t in Set.Icc (-T) T,
        ‖∑ n ∈ S, endpointFourConvolution δ' α' β' γ' n *
          harmonicMellinWeight (t + v) n‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only
      rw [hrepr]
    _ ≤ (2*T + 4*(N : ℝ)*(1 + Real.log N)) *
        ∑ n ∈ S, ‖endpointFourConvolution δ' α' β' γ' n / (n : ℂ)‖ ^ 2 :=
      harmonic_polynomial_shifted_mean_square S _ N T v hT
        (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩)
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by
      have hlog := Real.log_natCast_nonneg N
      positivity)
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_shift_local_energy_decay
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (k : ℤ)
    (bA : (∀ i : A, P i.val.1) → ℂ) (bB : (∀ i : B, P i.val.1) → ℂ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (hA : ∀ a, ‖bA a‖ ≤ 1) (hB : ∀ b, ‖bB b‖ ≤ 1)
    (S T : Finset ℤ) (f g : ℤ → ℂ) {L q K HA HB Y E D : ℝ}
    (hk : k ≠ 0) (hL : 5 ≤ L) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hkB : (k.natAbs : ℝ) ≤ L^K) (hHA : 0 < HA) (hHB : 0 < HB)
    (hY : 0 ≤ Y) (hscale : L^q ≤ HA*HB)
    (hf : (∑ n ∈ S, ‖f n‖^2) ≤ Y*L^E)
    (hg : (∑ n ∈ T, ‖g n‖^2) ≤ Y*L^E)
    (hminor : ∀ θ, θ ∉ productMajorArcSet k L q HA HB →
      ‖physicalAuxFourierMultiplier P V A B hU hAB k bA bB θ‖ ≤ L^(-(D+E+1)))
    (hlocal : ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^(K+q) → ∀ a : ℤ,
      (∫ x in Set.Icc
        ((a : ℝ)/r-1/(|(k : ℝ)| *(HA*HB)/L^q))
        ((a : ℝ)/r+1/(|(k : ℝ)| *(HA*HB)/L^q)),
        ‖finiteFourierSum S f x‖^2) ≤ Y*L^(-((2*D+E+2)+2*q+K+1))) :
    ‖∑ aux : PhysicalAuxLabels P (repeatedBigAuxCut A B),
      (physicalAuxMass V (repeatedBigAuxCut A B) aux : ℂ)*
        bA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1 *
        bB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2 *
        ∑ n ∈ S, let δ : ℤ := k*(∏ g, ∏ j : repeatedBigAuxCut A B g, (aux g j).val : ℕ)
          if n+δ ∈ T then conj (f n)*g (n+δ) else 0‖ ≤ Y*L^(-D) := by
  have hLp : 0 < L := by linarith
  have hm := product_major_energy_of_rational_local S f hk hL hq hK hkB hHA hHB
    hY hscale hlocal
  exact (physical_aux_shift_major_energy P V A B hU hAB k bA bB hV hMass hA hB
    S T f g (productMajorArcSet k L q HA HB)
    (product_major_arc_set_measurable k L q HA HB)
    (Real.rpow_pos_of_pos hLp _).le hminor).trans
    (major_minor_pairing_decay (by linarith) hY (by positivity) (by positivity)
      (integral_nonneg fun _ => sq_nonneg _) hf hg hm)
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_small_conductor_relative_power_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (A B : ℝ) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ N R : ℕ, (N : ℝ) ≤ Real.exp L → (R : ℝ) ≤ L^A →
        candidateSmallPrimitiveTypeIMass c L q r jStar N R ≤
          candidateCoefficientWindowMass c L q r jStar * L^(-B) := by
  obtain ⟨J, hnorm⟩ := exists_candidate_character_relative_power_bound
    hZ hc hr hq0 hq1 hcenter (A+B+2)
  refine ⟨J, ?_⟩
  filter_upwards [hnorm, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.log 2),
    eventually_ge_atTop (4*primeEulerProductUpperConstant)] with L hnormL hL1 hlog2 hlarge
  intro jStar hj N R hN hR
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let XA := candidateCoefficientWindowMass c L q r jStar
  have hXA : 0 ≤ XA := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hweight : 0 ≤ XA * L^(-(A+B+2)) := by positivity
  have hD : 1 ≤ Real.exp L := by
    exact (Real.one_le_exp_iff).mpr hL.le
  have hbound := candidate_small_primitive_mass_le c L q r jStar N R
    (fun _ => XA * L^(-(A+B+2))) (fun _ _ => hweight) hD hN (by
      intro d hd f hf ψ _ hψ
      have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdN : d ≤ N := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hffilt := mem_filter.mp hf
      have hfpos : 0 < f := lt_trans Nat.zero_lt_one hffilt.2.1
      have hfdvd : f ∣ d := Nat.dvd_of_mem_divisors hffilt.1
      have hfle : f ≤ d := Nat.le_of_dvd hdpos hfdvd
      have hfL : (f : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr (hfle.trans hdN)).trans hN
      have hdf : d/f ≠ 0 := (Nat.div_pos hfle hfpos).ne'
      have hdfL : ((d/f : ℕ) : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr ((Nat.div_le_self d f).trans hdN)).trans hN
      exact hnormL jStar hj f hfpos hfL ψ hψ (d/f) hdf hdfL)
  have hlog : Real.log (2*Real.exp L) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    linarith
  have hlog0 : 0 ≤ Real.log (2*Real.exp L) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    positivity
  have hcardN : (Icc 2 R).card ≤ R := by rw [Nat.card_Icc]; omega
  have hcard : ((Icc 2 R).card : ℝ) ≤ L^A := (Nat.cast_le.mpr hcardN).trans hR
  have hsum : (∑ _f ∈ Icc 2 R, XA * L^(-(A+B+2))) ≤
      L^A * (XA * L^(-(A+B+2))) := by
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hweight
  calc
    _ ≤ ((2*primeEulerProductUpperConstant) * Real.log (2*Real.exp L)) *
        ∑ _f ∈ Icc 2 R, XA * L^(-(A+B+2)) := hbound
    _ ≤ ((2*primeEulerProductUpperConstant) * (2*L)) *
        (L^A * (XA * L^(-(A+B+2)))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (by positivity [primeEulerProductUpperConstant_pos])
      · exact hsum
      · exact sum_nonneg (fun _ _ => hweight)
      · positivity [primeEulerProductUpperConstant_pos]
    _ = (4*primeEulerProductUpperConstant*L) * (L^A * (XA * L^(-(A+B+2)))) := by ring
    _ ≤ (L*L) * (L^A * (XA * L^(-(A+B+2)))) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right hlarge hL.le
      · positivity
    _ = XA * ((L^A * L^(2 : ℝ)) * L^(-(A+B+2))) := by rw [Real.rpow_two]; ring
    _ = XA * L^(-B) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 2
      ring
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_character_relative_exponential_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          candidateCoefficientWindowMass c L q r jStar * Real.exp (-(c/128)*L) := by
  obtain ⟨V, hV, hrest⟩ := exists_candidate_Q_rest_harmonic_upper hc r hr
  obtain ⟨K, hK, J, hlower⟩ :=
    exists_candidate_coefficient_window_mass_lower hc hr hq0 hq1 hcenter
  have hsmall := eventually_linear_exponential_profile_le_rpow
    (div_pos hc (by norm_num : (0 : ℝ) < 128))
    (div_pos hc (by norm_num : (0 : ℝ) < 128)) 0 ((16*V)/K) 0
  simp only [zero_mul, zero_add, neg_zero, Real.rpow_zero] at hsmall
  refine ⟨J, ?_⟩
  filter_upwards [eventually_candidate_character_exponential_cancellation hZ hc,
    hrest, hlower, hsmall, eventually_candidate_one_marked_mass_ge_one hc hq0 hq1.le,
    eventually_gt_atTop (0 : ℝ)] with L hcancel hrestL hlowerL hsmallL hPone hL
  intro jStar hj f hf hfL χ hχ m hm hmL
  have hj0 : 0 < jStar := (Nat.zero_le J).trans_lt hj
  have hP : 0 ≤ candidateOneMarkedHarmonicMass c L q := zero_le_one.trans hPone
  have hQ : 0 ≤ candidateQHarmonicMass c L r jStar := by
    apply tsum_nonneg
    intro n
    exact div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n)
  have hexp : Real.exp (-(c/128)*L) * Real.exp (-(c/128)*L) =
      Real.exp (-(c/64)*L) := by rw [← Real.exp_add]; congr 1; ring
  have hdecay : ((16*V)/K) * L * Real.exp (-(c/64)*L) ≤ Real.exp (-(c/128)*L) := by
    calc
      _ = (((16*V)/K) * L * Real.exp (-(c/128)*L)) * Real.exp (-(c/128)*L) := by
        rw [mul_assoc (((16*V)/K)*L), hexp]
      _ ≤ 1 * Real.exp (-(c/128)*L) :=
        mul_le_mul_of_nonneg_right hsmallL (Real.exp_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ (16*Real.exp L) * Real.exp (-(c/64)*L) * candidateOneMarkedHarmonicMass c L q *
        candidateQRestHarmonicMass c L r jStar hr :=
      hcancel q hq0 r jStar hr hj0 f hf hfL χ hχ m hm hmL
    _ ≤ (16*Real.exp L) * Real.exp (-(c/64)*L) * candidateOneMarkedHarmonicMass c L q *
        (V * candidateQHarmonicMass c L r jStar) :=
      mul_le_mul_of_nonneg_left (hrestL jStar hj0) (by positivity)
    _ = (((16*V)/K) * L * Real.exp (-(c/64)*L)) *
        (K * (Real.exp L/L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar) := by
      field_simp
    _ ≤ Real.exp (-(c/128)*L) *
        (K * (Real.exp L/L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity)
    _ ≤ Real.exp (-(c/128)*L) * candidateCoefficientWindowMass c L q r jStar :=
      mul_le_mul_of_nonneg_left (hlowerL jStar hj) (Real.exp_nonneg _)
    _ = _ := mul_comm _ _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K R : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_factor_two_block_decay {c q theta : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (htheta : theta < 1/2) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar → ∀ (h : ℕ) (R P U : ℝ),
      Real.exp ((c/512)*L) ≤ R → R ≤ Real.exp (theta*L) →
      ∀ Q S T : Finset ℕ,
        (∀ d ∈ Q, R/2 ≤ (d : ℝ)) → (∀ d ∈ Q, (d : ℝ) ≤ R) →
        S ⊆ candidateQBand (c*L) 0 → T ⊆ Icc 1 ⌊16*Real.exp L⌋₊ →
        (∀ p ∈ S, (p : ℝ) ≤ P ∧ P ≤ 2*(p : ℝ)) →
        (∀ n ∈ T, (n : ℝ) ≤ U ∧ U ≤ 2*(n : ℝ)) →
        primitiveCharacterBlockNorm Q
          (∑ p ∈ S, ∑ n ∈ T, fun f χ =>
            if Real.exp L < ((p*n : ℕ) : ℝ) ∧ ((p*n : ℕ) : ℝ) ≤ 16*Real.exp L then
              (if p.Coprime h then (1 : ℂ) else 0) *
              (if n.Coprime h then (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0) *
                χ ((p*n : ℕ) : ZMod f)
            else 0) ≤ Real.exp L * L^(-B) := by
  classical
  let H : ℝ := ((((6/5 : ℝ)*c + 2)*Real.log 2) + 1)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hblock := eventually_product_window_block_power_saving hc
    (div_pos hc (by norm_num : (0 : ℝ) < 512)) htheta hH (by norm_num : (0 : ℝ) ≤ 64) B
  filter_upwards [hblock, eventually_candidate_remainder_coefficient_le_exp_sqrt hc hr hq0 hq1,
    eventually_ge_atTop (0 : ℝ)] with L hblockL hremL hL
  intro jStar hj h R P U hRLo hRHi Q S T hQD hQR hSbase hTbase hSscale hTscale
  by_cases hactive : ∃ p ∈ S, ∃ n ∈ T,
      Real.exp L < ((p*n : ℕ) : ℝ) ∧ ((p*n : ℕ) : ℝ) ≤ 16*Real.exp L
  · obtain ⟨p, hp, n, hn, hpn⟩ := hactive
    have hwindow : p*n ∈ arithmeticProductWindow 1 (Real.exp L) := by
      apply (mem_arithmeticProductWindow_iff (by norm_num : (1 : ℕ) ≠ 0) (Real.exp L)).mpr
      simpa only [one_mul] using hpn
    obtain ⟨hPlo, hUlo, _, _, _, hUHi, hPU⟩ :=
      candidate_Q_zero_factor_two_geometry hc hr hcenter hL (hSbase hp) hwindow
        (hSscale p hp).1 (hSscale p hp).2 (hTscale n hn).1 (hTscale n hn).2
    have hSpos : ∀ p ∈ S, 0 < p := by
      intro p hp
      exact ((mem_dyadicPrimeBand_iff (c*L) 1 (6/5) 0 p).mp (hSbase hp)).1.pos
    have hTpos : ∀ n ∈ T, 0 < n := fun n hn => (mem_Icc.mp (hTbase hn)).1
    have hexp1 : 1 ≤ Real.exp (H*Real.sqrt L) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hH (Real.sqrt_nonneg L))
    have halpha : ∀ p ∈ S, ‖if p.Coprime h then (1 : ℂ) else 0‖ ≤ Real.exp (H*Real.sqrt L) := by
      intro p hp
      split_ifs
      · simpa only [norm_one] using hexp1
      · simp only [norm_zero]; positivity
    have hbeta : ∀ n ∈ T,
        ‖if n.Coprime h then (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0‖ ≤
          Real.exp (H*Real.sqrt L) := by
      intro n hn
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (candidate_remainder_coefficient_nonneg c L hq0 r jStar hr n)]
        apply hremL jStar hj n
        exact (Nat.cast_le.mpr (mem_Icc.mp (hTbase hn)).2).trans (Nat.floor_le (by positivity))
      · simp only [norm_zero]; positivity
    have hb := hblockL P U R hPlo.le hUlo.le hUHi hPU hRLo hRHi Q S T hQD hQR
      hSpos hTpos (fun p hp => (hSscale p hp).1) (fun n hn => (hTscale n hn).1)
      (fun p => if p.Coprime h then (1 : ℂ) else 0)
      (fun n => if n.Coprime h then (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0)
      halpha hbeta (Real.exp L) (16*Real.exp L) (Real.exp_pos L).le (by positivity)
    simpa only [primitiveCharacterBlockNorm, Finset.sum_apply, sum_filter, Nat.cast_mul] using hb
  · have hz : (∑ p ∈ S, ∑ n ∈ T, fun (f : ℕ) (χ : DirichletCharacter ℂ f) =>
          if Real.exp L < ((p*n : ℕ) : ℝ) ∧ ((p*n : ℕ) : ℝ) ≤ 16*Real.exp L then
            (if p.Coprime h then (1 : ℂ) else 0) *
            (if n.Coprime h then (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0) *
              χ ((p*n : ℕ) : ZMod f)
          else 0) = 0 := by
      apply sum_eq_zero
      intro p hp
      apply sum_eq_zero
      intro n hn
      funext f χ
      exact if_neg (fun hpn => hactive ⟨p, hp, n, hn, hpn⟩)
    rw [hz, primitiveCharacterBlockNorm_zero]
    exact mul_nonneg (Real.exp_nonneg L) (Real.rpow_nonneg hL _)
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_grouped_actual_comparison
    (hZ : PrimitiveZeroFreeHalfPlane) (c κ s z v D : ℝ)
    (hc : 0 < c) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hz : 0 ≤ z) (hD : 0 ≤ D) :
    let A₀ := D + 2 * (s + 1)
    let q := 2 * κ + (s + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type u} [Fintype G] [DecidableEq G]
      {I : G → Type u} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    (∀ g, 0 < V g) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, L ^ (-v) ≤ V g) →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ (probes tails : ∀ g, Finset (I g)),
    (∀ g, Disjoint (probes g) (tails g)) →
    ∀ m ell : ℕ, 0 < m →
    (∀ g, (probes g).card = m) → (∀ g, (tails g).card = ell) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ active : Finset (Sigma I), activeᶜ = univ.sigma tails →
    (∀ U ∈ cleanNonemptySubsets (r.sigma probes) ∪ cleanNonemptySubsets (t.sigma probes),
      ∀ a : (∀ i : U, P i.1.1), Real.log (∏ i : U, (a i).val : ℕ) ≤ L ^ s) →
    (∀ U ∈ cleanNonemptySubsets (r.sigma probes) ∪ cleanNonemptySubsets (t.sigma probes),
      ∀ n : ℕ, (∑ a ∈ univ.filter (fun a : (∀ i : U, P i.1.1) => (∏ i : U, (a i).val : ℕ) = n),
        finiteProductWeight (physicalLabelLaw (P := fun i : U => P i.1.1) (fun i => V i.1.1)) a)
          ≤ L ^ κ / (n : ℝ)) →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : (∀ g, I g → P g) → ℂ,
    (∀ a, finiteGroupSlotSymmetric a f) → (∀ a, finiteGroupSlotSymmetric a g) →
    let kept := fun U : Finset (Sigma I) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f)
        (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (r.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f)
            (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma probes).card + (t.sigma probes).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  intro A₀ q w x
  filter_upwards [eventually_prime_arbitrary_test_comparison.{u} hZ c κ s z v D hc hκ hs hz hD,
    eventually_gt_atTop (0 : ℝ)] with L hcomp hL
  intro Q h ξ G _ _ I _ _ P V hV hP hmass hVlower hband probes tails hpt
    m ell hm hp ht r t hrt active hactive hlog hatom ζ Θ hζ f g hf hg kept
  apply prime_grouped_block_bound_of_free_tuple_estimates P V hV
    (fun a p hp => (hP a p hp).1.pos) hmass probes tails hpt m ell hm hp ht
    r t hrt active hactive Q h kept kept ζ Θ f g hf hg (L ^ (-D)) (by positivity)
  intro A hA B hB α fA gB
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr ((clean_mem_nonempty_subsets _ _).mp hA).1
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr ((clean_mem_nonempty_subsets _ _).mp hB).1
  obtain ⟨a₀, a₁, hPa, ha₀, ha₁⟩ := hband a.1
  obtain ⟨b₀, b₁, hPb, hb₀, hb₁⟩ := hband b.1
  have he := hcomp (fun i : A => P i.1.1) (fun i => V i.1.1) ⟨a, ha⟩
    (fun i : B => P i.1.1) (fun i => V i.1.1) ⟨b, hb⟩
    (fun i => hV i.1.1) (fun i => hV i.1.1)
    (fun i => hP i.1.1) (fun i => hP i.1.1)
    (fun i => hmass i.1.1) (fun i => hmass i.1.1)
    (hVlower a.1) (hVlower b.1) a₀ a₁ b₀ b₁ hPa hPb ha₀ ha₁ hb₀ hb₁
    (hlog A (mem_union_left _ hA)) (hlog B (mem_union_right _ hB))
    (hatom A (mem_union_left _ hA)) (hatom B (mem_union_right _ hB)) fA gB α ζ hζ
  have hEA : 0 ≤ ∑ a : (∀ i : A, P i.1.1),
      finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1.1) (fun i => V i.1.1)) a *
        ‖fA a‖ ^ 2 := by
    apply sum_nonneg
    intro a _
    apply mul_nonneg _ (sq_nonneg _)
    exact prod_nonneg (fun i _ => physical_label_law_nonneg (P := fun i : A => P i.1.1) (fun i : A => V i.1.1)
      (fun i => (hV i.1.1).le) i (a i))
  dsimp only at he
  rw [Real.sqrt_mul hEA] at he
  simpa only [finiteTwoKernelPairingError, finiteWeightedEnergy, mul_assoc] using he
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_observed_selected_state_visit (j : I)
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = s.1 then F t else 0) s =
      globalBirthJointCutRawRow
        (fun g => GlobalBirthRawStep.visit (a := physicalGroupPhaseActivity s.1 g)
          (fun _ => 0) (β g) (1 - retention j) (V g) ρ (hV g) B)
        B B (physicalMarkRawExtension F s.1) (physicalMarkRawReadout s) := by
  unfold physicalObservedMarkRow
  dsimp only
  conv_lhs =>
    arg 4
    equals (physicalMarkRawExtension F s.1) =>
      funext u
      unfold physicalMarkRawExtension
      split_ifs <;> simp
  rfl
end Physical
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_observed_selected_edge (j : K) (aux : PhysicalAuxLabels P (C j))
    (R : PhysicalMarkLists P J ell)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j))
      (fun o t => if o = .inr (some ⟨j, aux⟩) ∧ t.1 = R then F (physicalMarkRawReadout t) else 0) s =
      (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
        (physicalFullMemoryState (C j) s.1 s.2.2)).1 aux : ℂ) *
        if physicalListAdmissible (C j) aux s.1 R then
          jointRawTensorCutoff B (physicalFullEdgeRawRow (B := B) (C j) (k j) s.1 R β ρ V aux)
            F (physicalMarkRawReadout s) else 0 := by
  unfold physicalObservedMarkRow
  dsimp only
  conv_lhs =>
    arg 2
    ext T
    arg 2
    ext a'
    arg 2
    arg 2
    arg 3
    equals (if (Sum.inr (some ⟨j, a'⟩) : PhysicalMarkObservation P ell C) =
        .inr (some ⟨j, aux⟩) ∧ T = R then
      physicalMarkRawExtension (B := B) (F ∘ physicalMarkRawReadout) T else fun _ => 0) =>
      funext u
      by_cases ho : (Sum.inr (some ⟨j, a'⟩) : PhysicalMarkObservation P ell C) = .inr (some ⟨j, aux⟩) <;>
        by_cases hT : T = R <;>
        simp only [physicalMarkRawExtension, ho, hT, and_self, and_true, and_false,
          if_true, if_false, dite_eq_ite, ite_self, Function.comp_apply]
  refine (sum_eq_single R ?_ (by simp)).trans ?_
  · intro T _ hT
    apply sum_eq_zero
    intro a' _
    have hm : ¬ ((Sum.inr (some ⟨j, a'⟩) : PhysicalMarkObservation P ell C) =
        .inr (some ⟨j, aux⟩) ∧ T = R) := fun h => hT h.2
    rw [if_neg hm]
    by_cases ha : physicalListAdmissible (C j) a' s.1 T
    · rw [if_pos ha, physical_full_edge_tensor_zero, mul_zero]
    · rw [if_neg ha, mul_zero]
  · refine (sum_eq_single aux ?_ (by simp)).trans ?_
    · intro a' _ ha'
      have ho : (Sum.inr (some ⟨j, a'⟩) : PhysicalMarkObservation P ell C) ≠
          .inr (some ⟨j, aux⟩) := by simpa using ha'
      simp only [ho, false_and, if_false]
      by_cases ha : physicalListAdmissible (C j) a' s.1 R
      · rw [if_pos ha, physical_full_edge_tensor_zero, mul_zero]
      · rw [if_neg ha, mul_zero]
    · simp only [eq_self, and_self, if_true]
      by_cases ha : physicalListAdmissible (C j) aux s.1 R
      · simp only [ha, if_true]
        rw [physical_mark_raw_tensor_readout]
        rfl
      · simp only [ha, if_false]
end Physical
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEmptyMemoryTerminal
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (s : PhysicalBoundedMarkState P J ell B) : ℂ :=
  if ∀ g, (s.2.2 g).1.val = 0 then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_empty_memory_terminal_extension
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (R : PhysicalMarkLists P J ell) :
    physicalMarkRawExtension (B := B) physicalEmptyMemoryTerminal R =
      fun s => if ∀ g, (s g).2.1 = 0 then (1 : ℂ) else 0 := by
  apply physical_mark_raw_extension_eq_of_total_cutoff
  · intro s hs
    have hn : ¬ ∀ g, (s g).2.1 = 0 := by
      intro h
      have hz : globalBirthJointLength s = 0 := by
        simp only [globalBirthJointLength, h, Finset.sum_const_zero]
      omega
    exact if_neg hn
  · intro s _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalInitialMarkState
    {N J ell : ℕ} {P : Fin N → Finset ℕ} (B : ℕ)
    (R : PhysicalMarkLists P J ell) : PhysicalBoundedMarkState P J ell B :=
  (R, (fun g => ghostPhaseActivitySupport (physicalGroupPhaseActivity R g)),
    fun _ => ⟨⟨0, Nat.zero_lt_succ B⟩, Fin.elim0⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_initial_mark_state_readout
    {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (L : Fin (n + 1) → PhysicalMarkLists P J ell) :
    physicalMarkRawReadout (physicalInitialMarkState B (L 0)) =
      globalBirthJointInitial (fun g => physicalGroupBareAtomicActivity L g 0) := by
  funext g
  simp only [physicalMarkRawReadout, physicalInitialMarkState, globalBirthJointInitial,
    physical_group_bare_atomic_activity_initial]
  rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveRemainder (A B C D m : ℕ) (rough banned : ℕ → Bool)
    (d : ℕ) : ℝ :=
  ((pairSieveIntersection A B C D m d.primeFactors rough banned).card : ℝ) -
    (((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
      ∏ p ∈ d.primeFactors, pairSieveDensity p (rough p) (banned p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_exact_moment (A B C D m : ℕ) (rough banned : ℕ → Bool)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((pairSieveIntersection A B C D m S rough banned).card : ℝ) =
      (((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
        (∏ p ∈ S, pairSieveDensity p (rough p) (banned p)) +
      pairSieveRemainder A B C D m rough banned (∏ p ∈ S, p) := by
  simp only [pairSieveRemainder, Nat.primeFactors_prod hS]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_remainder_bound (A B C D m d : ℕ) [NeZero m]
    (rough banned : ℕ → Bool) (hAB : A ≤ B) (hCD : C ≤ D)
    (hd : Squarefree d) (hdm : ∀ p ∈ d.primeFactors, ¬p ∣ m) :
    |pairSieveRemainder A B C D m rough banned d| ≤
      (m : ℝ)*(d : ℝ)^2 + (((B : ℝ)-A)+((D : ℝ)-C))*(d : ℝ) := by
  have hb := actual_pair_sieve_intersection_error A B C D m hAB hCD d.primeFactors
    rough banned (fun p hp => (Nat.mem_primeFactors.mp hp).1) hdm
  simpa only [pairSieveRemainder, Nat.prod_primeFactors_of_squarefree hd] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_remainder_sum_le (A B C D m : ℕ) [NeZero m]
    (rough banned : ℕ → Bool) (hAB : A ≤ B) (hCD : C ≤ D)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m)
    (R : ℝ) (hR : 0 ≤ R) :
    (∑ d ∈ blockSieveModuli P R, |pairSieveRemainder A B C D m rough banned d|) ≤
      (m : ℝ)*R^3 + (((B : ℝ)-A)+((D : ℝ)-C))*R^2 := by
  have hprod : (∏ p ∈ P, p) ≠ 0 := ne_of_gt (prod_pos (fun p hp => (hP p hp).pos))
  have hX : 0 ≤ ((B : ℝ)-A)+((D : ℝ)-C) := add_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hAB)) (sub_nonneg.mpr (Nat.cast_le.mpr hCD))
  have hb (d : ℕ) (hd : d ∈ blockSieveModuli P R) :
      |pairSieveRemainder A B C D m rough banned d| ≤
        (m : ℝ)*R^2 + (((B : ℝ)-A)+((D : ℝ)-C))*R := by
    obtain ⟨hd0, hdR, hdsf, hdprod⟩ := block_sieve_modulus_properties P hP R hd
    have hsub : d.primeFactors ⊆ P := by
      rw [← Nat.primeFactors_prod hP]
      exact Nat.primeFactors_mono hdprod hprod
    apply (pair_sieve_remainder_bound A B C D m d rough banned hAB hCD hdsf
      (fun p hp => hPm p (hsub hp))).trans
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg d) hdR 2)
      (Nat.cast_nonneg m)) (mul_le_mul_of_nonneg_left hdR hX)
  have hcard : ((blockSieveModuli P R).card : ℝ) ≤ R := by
    calc
      _ ≤ ((Icc 1 ⌊R⌋₊).card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset (fun d => d ∣ ∏ p ∈ P, p) (Icc 1 ⌊R⌋₊))
      _ = (⌊R⌋₊ : ℝ) := by simp
      _ ≤ R := Nat.floor_le hR
  calc
    _ ≤ ∑ _d ∈ blockSieveModuli P R,
        ((m : ℝ)*R^2 + (((B : ℝ)-A)+((D : ℝ)-C))*R) := sum_le_sum hb
    _ = ((blockSieveModuli P R).card : ℝ) *
        ((m : ℝ)*R^2 + (((B : ℝ)-A)+((D : ℝ)-C))*R) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ R * ((m : ℝ)*R^2 + (((B : ℝ)-A)+((D : ℝ)-C))*R) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_birth_freshness_iff (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (hx : FullMixedLedgerCovers n B x)
    (hp : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps x p ≠ 0) :
    ((∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        z.2 ∉ (finiteEventPathOccurrence
          (fun tag (s : FullMixedLedgerState n (M := M) B) =>
            FullPermutationMixedEvent n S B A Δ D tag s.2)
          (fullMixedLedgerTarget n S B A Δ D) steps x p a.1).1.1 z.1) ∧
      (∀ (a b : FullMixedBirthAddress S B steps) z, a.1.val = b.1.val →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p b = some z → a = b)) ↔
    ((∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z → z.2 ∉ x.1 z.1) ∧
      (∀ (a b : FullMixedBirthAddress S B steps) z,
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p b = some z → a = b)) := by
  have h := birth_ledger_freshness_iff
    (fun a : FullMixedBirthAddress S B steps => a.1.val)
    (fullMixedLedgerPathBirthLabel n S B A Δ D steps x p)
    (fullMixedLedgerTaggedImage n B x)
    (fun a => fullMixedLedgerTaggedImage n B (finiteEventPathOccurrence
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D) steps x p a.1).1)
    (fun a z => by
      rw [mem_full_mixed_ledger_tagged, mem_full_mixed_ledger_tagged]
      exact full_mixed_ledger_mem_before n S B A Δ D ω μ q ρ V steps x p hx hp a.1 z.1 z.2)
  simpa only [mem_full_mixed_ledger_tagged] using h
end Full
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_cell_mellin_power_bound {a T : ℝ}
    (ha : 0 < a) (hT : 0 ≤ T) (S Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y Z : ℝ, Real.exp (a*L) ≤ Y → Real.exp (a*L) ≤ Z →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ⌊Z⌋₊ ≤ m → n ≤ ⌊Real.exp (L^(-S))*Z⌋₊ →
        ‖∑ i ∈ Ioc m n, (primeCellProxy L S Z i : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  obtain ⟨C, _, hcoeff⟩ := exists_prime_cell_proxy_bound ha
  filter_upwards [eventually_rough_interval_mellin_power_bound ha hT Bsave, hcoeff S]
    with L hrough hco
  intro Y Z hY hZ r hr χ hχ hrT v hv m n hmn hYm hn hZm hnZ
  have hc := hco Z hZ
  have hraw := hrough Y hY r χ hχ hrT v hv m n hmn hYm hn
  have hid : (∑ i ∈ Ioc m n, (primeCellProxy L S Z i : ℂ)*
      harmonicMellinWeight v i*χ (i : ZMod r)) =
      (primeCellProxyCoefficient L S Z : ℂ)*
        ∑ i ∈ (Ioc m n).filter (fun i : ℕ =>
          ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)),
          harmonicMellinWeight v i*χ (i : ZMod r) := by
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro i hi
    have hiI : i ∈ Ioc ⌊Z⌋₊ ⌊Real.exp (L^(-S))*Z⌋₊ :=
      mem_Ioc.mpr ⟨hZm.trans_lt (mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hnZ⟩
    by_cases hp : ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)
    · have hiR : i ∈ roughBand Z (Real.exp (L^(-S))*Z) (Real.exp (Real.sqrt L)) :=
        mem_filter.mpr ⟨hiI, hp⟩
      simp only [primeCellProxy, if_pos hiR, if_pos hp, mul_assoc]
    · have hiR : i ∉ roughBand Z (Real.exp (L^(-S))*Z) (Real.exp (Real.sqrt L)) :=
        fun hh => hp (mem_filter.mp hh).2
      simp only [primeCellProxy, if_neg hiR, if_neg hp, Complex.ofReal_zero, zero_mul]
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact (mul_le_mul hc.2.1 hraw (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Suffix
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K)))
    (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
    (initial : (g : Fin N) → Finset (P g))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
      Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
    (encode : ((g : Fin N) × P g) → ℤ)
end Suffix
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicCellIndex (δ : ℝ) (n : ℕ) : ℤ :=
  ⌈Real.log (n : ℝ)/δ⌉-1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicCellBase (δ : ℝ) (k : ℤ) : ℝ :=
  Real.exp ((k : ℝ)*δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicCellSet (δ : ℝ) (k : ℤ) : Finset ℕ :=
  Ioc ⌊logarithmicCellBase δ k⌋₊ ⌊Real.exp δ*logarithmicCellBase δ k⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def logarithmicCellIndices (δ : ℝ) (F : Finset ℕ) : Finset ℤ :=
  F.image (logarithmicCellIndex δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeLogarithmicProxy (L S : ℝ) (n : ℕ) : ℝ :=
  primeCellProxy L S (logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) n)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_base_pos (δ : ℝ) (k : ℤ) : 0 < logarithmicCellBase δ k :=
  Real.exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_index_bounds {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (logarithmicCellIndex δ n : ℝ)*δ < Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((logarithmicCellIndex δ n : ℝ)+1)*δ := by
  have h := Int.ceil_eq_iff.mp (rfl : ⌈Real.log (n : ℝ)/δ⌉ = ⌈Real.log (n : ℝ)/δ⌉)
  constructor
  · apply (lt_div_iff₀ hδ).mp
    simpa only [logarithmicCellIndex, Int.cast_sub, Int.cast_one] using h.1
  · apply (div_le_iff₀ hδ).mp
    simpa only [logarithmicCellIndex, Int.cast_sub, Int.cast_one, sub_add_cancel] using h.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_logarithmic_cell_iff {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    n ∈ logarithmicCellSet δ k ↔ logarithmicCellIndex δ n = k := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : Real.exp δ*logarithmicCellBase δ k = Real.exp (((k : ℝ)+1)*δ) := by
    dsimp [logarithmicCellBase]
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [logarithmicCellSet, mem_Ioc, Nat.floor_lt (logarithmic_cell_base_pos δ k).le,
    Nat.le_floor_iff (mul_nonneg (Real.exp_pos δ).le (logarithmic_cell_base_pos δ k).le)]
  rw [he]
  change Real.exp ((k : ℝ)*δ) < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp (((k : ℝ)+1)*δ) ↔ _
  nth_rw 1 [← Real.exp_log hnR]
  nth_rw 2 [← Real.exp_log hnR]
  rw [Real.exp_lt_exp, Real.exp_le_exp]
  rw [logarithmicCellIndex, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right]
  rw [lt_div_iff₀ hδ, div_le_iff₀ hδ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_pos {δ : ℝ} {k : ℤ} {n : ℕ}
    (hn : n ∈ logarithmicCellSet δ k) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_interval_fiber {δ : ℝ} (hδ : 0 < δ) (m n : ℕ) (k : ℤ) :
    (Ioc m n).filter (fun i => logarithmicCellIndex δ i = k) =
      Ioc (max m ⌊logarithmicCellBase δ k⌋₊)
        (min n ⌊Real.exp δ*logarithmicCellBase δ k⌋₊) := by
  ext i
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hmi, hin⟩, hik⟩
    have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hmi
    have hc := (mem_Ioc.mp ((mem_logarithmic_cell_iff hδ hi0 k).mpr hik))
    exact ⟨⟨hmi, hc.1⟩, hin, hc.2⟩
  · rintro ⟨⟨hmi, hki⟩, hin, hik⟩
    have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) hmi
    exact ⟨⟨hmi, hin⟩, (mem_logarithmic_cell_iff hδ hi0 k).mp (mem_Ioc.mpr ⟨hki, hik⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_logarithmic_cell_fibers {M : Type*} [AddCommMonoid M]
    (δ : ℝ) (F : Finset ℕ) (f : ℕ → M) :
    (∑ k ∈ logarithmicCellIndices δ F, ∑ n ∈ F.filter (fun n => logarithmicCellIndex δ n = k), f n) =
      ∑ n ∈ F, f n := by
  classical
  exact sum_fiberwise_of_maps_to (fun n hn => mem_image.mpr ⟨n, hn, rfl⟩) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_logarithmic_proxy_eq_on_cell {L S : ℝ} (hL : 0 < L) {k : ℤ} {n : ℕ}
    (hn : n ∈ logarithmicCellSet (L^(-S)) k) :
    primeLogarithmicProxy L S n = primeCellProxy L S (logarithmicCellBase (L^(-S)) k) n := by
  unfold primeLogarithmicProxy
  rw [(mem_logarithmic_cell_iff (by positivity) (logarithmic_cell_pos hn) k).mp hn]
end Bounty
end
section
open Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
section Ghost
variable (j : J) (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)))
end Ghost
section Edge
variable (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩)))
end Edge
end Full
end Bounty
end
section
namespace Bounty
end Bounty
end
section
namespace Bounty
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s) (u : Fin steps.length)
    [Fintype (FullMixedEventBirthCoordinate n S B A Δ D (steps.get u)
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).1
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).2)]
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Path
end Bounty
end
section
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P Z : Fin N → Type*} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (j : J)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (htag : steps.get u = some (.inl j))
    (s : ProductBoundedOrderedState P Z M B) (sk : CoupledGhostSkeleton M B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedGhostOwnerSampleEmbedding :
    CoupledGhostSampleIndex M B s sk ↪ Fin (Fintype.card (FullMixedBirthAddress S B steps)) :=
  (coupledGhostLocalSampleEmbedding S B j s sk).trans
    (fullMixedTaggedOccurrenceEmbedding S B steps u (some (.inl j)) htag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_owner_sample_owner (i : CoupledGhostSampleIndex M B s sk) :
    fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps
      (fullMixedGhostOwnerSampleEmbedding S B j steps u htag s sk i)) = u :=
  full_mixed_tagged_occurrence_owner S B steps u (some (.inl j)) htag _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_owner_sample_group (i : CoupledGhostSampleIndex M B s sk) :
    (fullMixedBirthOrder S B steps
      (fullMixedGhostOwnerSampleEmbedding S B j steps u htag s sk i)).2.1 = i.1 :=
  full_mixed_tagged_occurrence_group S B steps u (some (.inl j)) htag _
end Ghost
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (k : K)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (htag : steps.get u = some (.inr k))
    (A : SharedActiveLabels P (S k) → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n (S k) B A Δ D s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedEdgeOwnerSampleEmbedding :
    FullActiveEdgeSampleIndex n (S k) B A Δ D s sk ↪ Fin (Fintype.card (FullMixedBirthAddress S B steps)) :=
  (fullEdgeLocalSampleEmbedding (J := J) S B n k A Δ D s sk).trans
    (fullMixedTaggedOccurrenceEmbedding S B steps u (some (.inr k)) htag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_owner_sample_owner (i : FullActiveEdgeSampleIndex n (S k) B A Δ D s sk) :
    fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps
      (fullMixedEdgeOwnerSampleEmbedding n S B k steps u htag A Δ D s sk i)) = u :=
  full_mixed_tagged_occurrence_owner S B steps u (some (.inr k)) htag _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_owner_sample_group (i : FullActiveEdgeSampleIndex n (S k) B A Δ D s sk) :
    (fullMixedBirthOrder S B steps
      (fullMixedEdgeOwnerSampleEmbedding n S B k steps u htag A Δ D s sk i)).2.1 = i.1 :=
  full_mixed_tagged_occurrence_group S B steps u (some (.inr k)) htag _
end Edge
end Bounty
end
section
open Classical
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
end History
end Bounty
end
section
open scoped Classical
namespace Bounty
section Reindex
variable {G H I : Type*} (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
  (patterns : Finset I) (C : I → G → Finset (Fin J))
  [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_labeled_group_reindex
    (V : G → ℝ) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    physicalMemoryLabeledScalar (fun h => V (e.symm h)) patterns (fun i h => C i (e.symm h)) ζ
      (fun i => physicalGroupReindexedCoefficient e (C i) (K i))
      (physicalEdgeGroupReindex e P J ell patterns C a)
      (physicalMarkGroupReindex e P J ell L) (physicalMarkGroupReindex e P J ell R) =
      physicalMemoryLabeledScalar V patterns C ζ K a L R := by
  unfold physicalMemoryLabeledScalar
  change (Fintype.card (PhysicalPermutations H J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations H J ell) : ℂ)⁻¹ *
    (if physicalListAdmissible (fun h => C a.2.2.1.val (e.symm h))
      (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2)
      (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.1)
        (physicalMarkGroupReindex e P J ell L))
      (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.2.1)
        (physicalMarkGroupReindex e P J ell R)) then
      (physicalAuxMass (fun h => V (e.symm h)) (fun h => C a.2.2.1.val (e.symm h))
        (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2) : ℂ) *
      physicalGroupReindexedCoefficient e (C a.2.2.1.val) (K a.2.2.1.val)
        (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.1)
          (physicalMarkGroupReindex e P J ell L))
        (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.2.1)
          (physicalMarkGroupReindex e P J ell R))
        (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2) *
      physicalPhase (ζ a.2.2.1.val)
        (physicalD (fun h => C a.2.2.1.val (e.symm h))
          (physicalPermuteLabels (physicalPermutationGroupReindex e J ell a.1)
            (physicalMarkGroupReindex e P J ell L))
          (physicalAuxGroupReindex e P J (C a.2.2.1.val) a.2.2.2)) else 0) = _
  simp only [← physical_permute_group_reindex, physical_list_admissible_group_reindex,
    physical_aux_mass_group_reindex, physical_D_group_reindex,
    physical_group_reindexed_coefficient_apply]
  have hc := physical_permutation_group_reindex_card (J := J) (ell := ell) e
  simp only [← Nat.card_eq_fintype_card] at hc ⊢
  rw [hc]
end Reindex
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ownerSampleSupport {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (owner : Fin N → Fin L) (u : Fin L)
    (history : Fin N → Option α) (i : Fin N) : Prop :=
  if owner i = u then i ∈ Set.range embed else (history i).isSome = true
section
variable
  {N m L : ℕ}
  {α : Type*}
  (embed : Fin m → Fin N)
include N m L α embed
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_sample_support_cover  (owner : Fin N → Fin L) (u : Fin L)
    (history : Fin N → Option α) :
    ∀ i, ownerSampleSupport embed owner u history i → owner i = u → i ∈ Set.range embed := by
  intro i hi hu
  simpa only [ownerSampleSupport, if_pos hu] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_sample_support_presence  (owner : Fin N → Fin L) (u : Fin L)
    (values history : Fin N → Option α)
    (hcover : ∀ i, (values i).isSome = true ∧ owner i = u ↔ i ∈ Set.range embed)
    (hother : ∀ i, owner i ≠ u → values i = history i) :
    ∀ i, ownerSampleSupport embed owner u history i ↔ (values i).isSome = true := by
  intro i
  by_cases hi : owner i = u
  · simp only [ownerSampleSupport, if_pos hi]
    exact ⟨fun h => ((hcover i).mpr h).1, fun h => (hcover i).mp ⟨h, hi⟩⟩
  · simp only [ownerSampleSupport, if_neg hi, hother i hi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_sample_support_anchors_valid  (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (history : Fin N → Option α) (code : BirthForestCode N)
    (hs : birthForestStageSupport owner u (ownerSampleSupport embed owner u history) code) :
    ∀ j, restrictedBirthAnchors embed code history j ≠ some none := by
  intro j
  cases hc : code (embed j) with
  | none => simp [restrictedBirthAnchors, hc]
  | some p =>
    by_cases he : ∃ k : Fin j.val,
      embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p
    · simp [restrictedBirthAnchors, hc, he]
    · have hp := (hs (embed j) (howner j) p hc).1
      have hlt := restricted_birth_aimeBeyond_parent_owner_lt embed hstrict owner hmono u howner
        (ownerSampleSupport embed owner u history) (owner_sample_support_cover embed owner u history)
        j p hp he
      have hv : (history (birthForestParentEmbedding (embed j) p)).isSome = true := by
        simpa only [ownerSampleSupport, if_neg (ne_of_lt hlt)] using hp
      have hn : history (birthForestParentEmbedding (embed j) p) ≠ none := by
        intro h
        rw [h] at hv
        cases hv
      simpa only [restrictedBirthAnchors, hc, if_neg he, ne_eq, Option.some.injEq] using hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_sample_stage_iff  (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (code : BirthForestCode N)
    (values history : Fin N → Option α) (localValues : Fin m → α)
    (hcover : ∀ i, (values i).isSome = true ∧ owner i = u ↔ i ∈ Set.range embed)
    (hother : ∀ i, owner i ≠ u → values i = history i)
    (hlocal : ∀ j, values (embed j) = some (localValues j)) :
    birthForestStageCondition owner u values code ↔
      birthForestStageSupport owner u (ownerSampleSupport embed owner u history) code ∧
        birthForestEqualValues (restrictedBirthCode embed code) localValues ∧
          birthLabelsAnchored (fun j => (restrictedBirthAnchors embed code history j).join) localValues :=
  owner_stage_support_forest_iff embed hstrict owner hmono u howner
    (ownerSampleSupport embed owner u history) (owner_sample_support_cover embed owner u history)
    code values history localValues (owner_sample_support_presence embed owner u values history hcover hother)
    hlocal (fun i hi => hother i (ne_of_lt hi))
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_promotion_average_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G Q : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G] [Fintype Q]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
      (Δ D : Q → PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
      (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
      (kbig : Q → SharedActiveLabels P shared → ℤ)
      (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (_aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
        (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ (π : Q → ℝ), (∀ a, 0 ≤ π a) → (∑ a, π a ≤ 1) →
      ∀ (σ : Q → PhysicalPermutations S J ell)
        (good : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → Prop)
        (Φ : ∀ a, ∀ s : PhysicalSmallBigState Ps J ell
          (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
          PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B (Δ a) (D a)) s → ℂ)
        (H : ℝ), 0 ≤ H → (∀ a s e, ‖Φ a s e‖ ≤ H) →
      ∀ (δ : ℝ), 0 ≤ δ →
      (∀ s, good s → (∑ a, if physicalSmallBigEligible n shared B (Δ a) (D a)
        (physicalSmallBigPermutation (σ a) s) then π a else 0) ≤ δ) →
      ∀ (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (fun s => ∑ a, (π a : ℂ) * (if good s then
          physicalSmallBigFullPhasedAction n shared B (Δ a) (D a) μ ρ V (kbig a) Vs q
            (fun y e => if ∃ g, (e.2.2 g).2.1.Nonempty then Φ a y e else 0) F
            (physicalSmallBigPermutation (σ a) s) else 0)) ≤
        δ * (H ^ 2 * (A ^ (2 * Fintype.card S) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G)) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_phased_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G Q _ dS _ dG _
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B Δ D μ ρ V kbig Vs hVs aux
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht π hπ hπmass σ good Φ H hH hΦ
    δ hδ hrare F hF
  refine physical_small_big_sparse_permutation_energy_le Vs (fun s => hvs.trans_le (hVs s))
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) π hπ hπmass σ good
    (fun a => physicalSmallBigEligible n shared B (Δ a) (D a)) _ ?_ hδ ?_ hrare F ?_
  · intro a s hno
    exact physical_small_big_promoting_zero n shared B (Δ a) (D a) μ ρ V (kbig a) Vs q
      (Φ a) F s hno
  · exact mul_nonneg (sq_nonneg H) (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _)
      (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _))
  · intro a
    apply hbound S G Ps P n J M shared B (Δ a) (D a) μ ρ V (kbig a) Vs hVs aux
      v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht _ H hH _ F hF
    intro s e
    split_ifs
    · exact hΦ a s e
    · simpa only [norm_zero] using hH
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_eligible_permute_iff
    {S G : Type*} [Fintype S] {Ps : S → Finset ℕ} {P : G → Type*}
    (n : ∀ g, P g → ℕ) {J ell B : ℕ} {M : G → ℕ}
    (shared : ∀ g, Finset (Fin (M g))) (D_B : SharedActiveLabels P shared → ℕ) (k : ℤ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (σ : PhysicalPermutations S J ell) :
    physicalSmallBigEligible n shared B
      (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
      (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) (physicalSmallBigPermutation σ s) ↔
    ∃ g, (unrestrictedResidueEligible (n g)
      (-(k * (smallSourcePermutationDilation s.1.2
        (D_B (productActiveMemorySplit shared B s.2).1) σ : ℤ)))
      (smallSourcePermutationDilation s.1.2
        (D_B (productActiveMemorySplit shared B s.2).1) σ) (s.2 g).2.2).Nonempty := by
  rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_reverse_prefix_energy_le
    {S G : Type*} [Fintype S] [dS : DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (shared g)ᶜ.card ≤ T)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B (fun d c g => -Δ d c g) D)
        (physicalSmallBigFullTarget n shared B (fun d c g => -Δ d c g) D)
        (physicalSmallBigFullCoefficient n shared B (fun d c g => -Δ d c g) D μ ρ V
          (physicalSmallBigReversePhase n shared B Δ D V))
        (fun x => -kbig (productActiveMemorySplit shared B x).1) (physicalSmallBigCondition Vs q F)) ≤
      unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        physicalSmallBigConditionEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (physicalSmallBigCondition Vs q F) := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  unfold physicalSmallBigConditionEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  simp_rw [physical_small_big_reverse_prefix_eq]
  exact full_active_reverse_promotion_aimeBeyond_energy_le n shared B
    (fun c (_ : Unit) => Δ d c) (fun c (_ : Unit) => D d c) (fun _ _ => 1) μ ρ V
    (fun c _ => physicalResidueTranslationEquiv (P := Ps) (kbig c * (physicalSharedProduct d : ℕ)))
    (by intros; exact zero_le_one) (by intro c; simp only [Fintype.sum_unique, le_refl])
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (physicalSmallBigCondition Vs q F d)
    (fun r => physical_small_big_condition_memory_symmetric Vs q F hF d r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_reverse_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
      (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
      (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
      (kbig : SharedActiveLabels P shared → ℤ)
      (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
        (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigReverseAction n shared B Δ D μ ρ V kbig Vs q aux F) ≤
        A ^ (2 * Fintype.card S) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B Δ D μ ρ V kbig Vs hVs aux
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht F hF
  have h := hbound S
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    Ps J Vs hVs 0 (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) aux (fun _ => 1)
    (PhysicalSmallBigFullEvent n shared B (fun d c g => -Δ d c g) D)
    (physicalSmallBigFullTarget n shared B (fun d c g => -Δ d c g) D)
    (physicalSmallBigFullCoefficient n shared B (fun d c g => -Δ d c g) D μ ρ V
      (physicalSmallBigReversePhase n shared B Δ D V))
    (fun x => -kbig (productActiveMemorySplit shared B x).1)
    1 (unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) zero_le_one
    (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _) (by intro d; simp) F
    (physical_small_big_reverse_prefix_energy_le n shared B Δ D μ ρ V kbig Vs q
      hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht F hF)
  simp only [one_pow, mul_one] at h
  convert h using 1 <;> congr 2
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_reverse_zero
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (hno : ¬ ∃ g, (unrestrictedResidueEligible (n g)
      (-Δ (physicalSharedPrefix s.1.2) (productActiveMemorySplit shared B s.2).1 g)
      (D (physicalSharedPrefix s.1.2) (productActiveMemorySplit shared B s.2).1 g)
      (s.2 g).2.2).Nonempty) :
    physicalSmallBigReverseAction n shared B Δ D μ ρ V kbig Vs q aux F s = 0 := by
  unfold physicalSmallBigReverseAction physicalSmallBigAction
  apply sum_eq_zero
  rintro ⟨L, e⟩ he
  have hp : ¬ ((∀ g, (e.2 g).1 = ∅) ∧ (∃ g, (e.2 g).2.1 ≠ ∅)) := by
    rintro ⟨_, g, hg⟩
    apply hno
    refine ⟨g, ?_⟩
    exact unrestricted_promoting_event_eligible (n g) _ _ (shared g)ᶜ.card B
      ((productActiveMemorySplit shared B s.2).2 g) (e.2 g) hg
  simp only [physicalSmallBigEventWeight, physicalSmallBigFullCoefficient,
    physicalSmallBigReversePhase, if_neg hp, mul_zero, zero_mul]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigCompletion
    {S X : Type*} [Fintype S] {P : S → Finset ℕ} {J ell : ℕ}
    (q : ℝ) (F : PhysicalSmallBigState P J ell X → ℂ)
    (d : PhysicalSharedLists P J) (x : X) (r : PhysicalResidues P) : ℂ :=
  ∑ L : PhysicalMarkLists P J ell, if physicalSharedPrefix L = d then
    (physicalResidueVertexWeight L (Real.sqrt q) r : ℂ) * F ((r, L), x) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_action_completion
    {S X : Type*} [Fintype S] [DecidableEq S]
    {P : S → Finset ℕ} {J ell : ℕ}
    (V : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
    (target : ∀ d x, E d x → X)
    (a : PhysicalResidues P → ∀ d x, E d x → ℂ) (k : X → ℤ)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) (x : X) :
    physicalSmallBigAction V q 0 aux (fun _ => 1) E target a k F ((r,L),x) =
      ((physicalCompletionMass V (fun _ => (∅ : Finset (Fin J))) ell *
        physicalResidueVertexWeight L (Real.sqrt q) r : ℝ) : ℂ) *
      physicalSmallBigPrefixAction E target a k (physicalSmallBigCompletion q F)
        (physicalSharedPrefix L) x r := by
  unfold physicalSmallBigAction physicalSmallBigEventWeight physicalSmallBigTarget
    physicalSmallBigPrefixAction physicalSmallBigCompletion
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro R hR
  rw [physical_bare_empty_prefix V 0 aux (fun _ => 1) L R]
  have hz : physicalPhase 0 (physicalSharedProduct (physicalSharedPrefix L)) = 1 := by
    simp [physicalPhase]
  by_cases hh : physicalSharedPrefix L = physicalSharedPrefix R
  · simp only [if_pos hh, if_pos hh.symm, hz, mul_one, Complex.ofReal_mul]
    ring
  · have hh' : physicalSharedPrefix R ≠ physicalSharedPrefix L := Ne.symm hh
    simp only [if_neg hh, if_neg hh', zero_mul, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_completion_memory_symmetric
    {S G : Type*} [Fintype S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (q : ℝ)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x)))
    (d : PhysicalSharedLists Ps J) (r : PhysicalResidues Ps) :
    ProductMemorySymmetric (fun x => physicalSmallBigCompletion q F d x r) := by
  intro x g τ
  unfold physicalSmallBigCompletion
  apply sum_congr rfl
  intro L hL
  split_ifs
  · exact congrArg (fun z : ℂ => (physicalResidueVertexWeight L (Real.sqrt q) r : ℂ) * z)
      (hF (r,L) x g τ)
  · rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
  (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_storage_eq_phased
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalSmallBigStorageAction n shared B Δ D μ ρ V kbig Vs q aux F =
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun _ e => if (∀ g, (e.2.2 g).2.1 = ∅) ∧ (∃ g, (e.2.2 g).1.Nonempty)
        then 1 else 0) F := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalSmallBigStorageAction physicalSmallBigFullCoefficient
  have h := physical_small_big_action_eq_phased Vs q 0 aux (fun _ => 1)
    (PhysicalSmallBigFullEvent n shared B Δ D) (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
    (fun r d x e => physicalSmallBigStoragePhase n shared B Δ D d x r e)
    (fun x => kbig (productActiveMemorySplit shared B x).1) F
  simp only [physicalSmallBigFullWeight, physicalSmallBigFullPhasedAction,
    physicalSmallBigStoragePhase, physicalPhase, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, one_mul, Finset.nonempty_iff_ne_empty] at h ⊢
  convert h using 1 <;> funext s
  all_goals
    simp only [physicalSmallBigAction, physicalSmallBigPhasedAction, physicalSmallBigEventWeight]
    apply sum_congr rfl
    intro e _
    dsimp only
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_dirty_norm_le_positive
    (hVs : ∀ s, 0 < Vs s) (hμ : ∀ g p, 0 ≤ μ g p)
    (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g)
    (Φ : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
    (hΦ : ∀ s e, ‖Φ s e‖ ≤ 1)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    ‖physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Φ y e else 0) F s‖ ≤
    (physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun _ e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then 1 else 0)
      (complexNormEnvelope F) s).re := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have h := physical_small_big_masked_norm_le_positive Vs q
    (PhysicalSmallBigFullEvent n shared B Δ D) (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
    (fun x => kbig (productActiveMemorySplit shared B x).1)
    hVs (physical_small_big_full_weight_nonneg n shared B Δ D μ ρ V hμ hρ hV)
    (fun _ e => ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅)) Φ hΦ F s
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction at h ⊢
  convert h using 1 <;> congr 1 <;> apply sum_congr rfl <;> intro e _ <;>
    dsimp only <;> split_ifs <;> rfl
variable [DecidableEq S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_averaged_dirty_domination
    (hVs : ∀ s, 0 < Vs s) (hμ : ∀ g p, 0 ≤ μ g p)
    (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g)
    (Φ : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
    (hΦ : ∀ s e, ‖Φ s e‖ ≤ 1)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    ‖physicalSmallBigAverage (physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Φ y e else 0) F) s‖ ≤
    ‖physicalSmallBigAverage (physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
        (fun _ e => if ∃ g, (e.2.2 g).2.1.Nonempty then 1 else 0) (complexNormEnvelope F)) s +
      physicalSmallBigAverage (physicalSmallBigStorageAction n shared B Δ D μ ρ V kbig Vs q aux
        (complexNormEnvelope F)) s‖ := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have h := physical_small_big_average_norm_domination _ _
    (physical_small_big_full_dirty_norm_le_positive n shared B Δ D μ ρ V kbig Vs q
      hVs hμ hρ hV Φ hΦ F) s
  rw [physical_small_big_full_dirty_positive_split,
    ← physical_small_big_storage_eq_phased n shared B Δ D μ ρ V kbig Vs q aux,
    physical_small_big_average_add] at h
  exact h.trans (Complex.re_le_norm _)
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TypeIIShiftConditions (E N : Finset ℕ) (y : TypeIIShiftIndex) : Prop :=
  0 < y.2.1.1 ∧ y.1.1 ≠ 0 ∧ y.1.2 = y.2.2.1 * y.2.1.2 ∧
  (y.1.2 : ℤ) + y.1.1 = (y.2.1.1 : ℤ) * y.2.2.2 ∧
  Int.ModEq (2 * |y.1.1|) (y.2.1.1 : ℤ) (y.2.2.1 : ℤ) ∧
  0 < typeIIRecoveredE y ∧ 0 < typeIIRecoveredN y ∧
  (typeIIRecoveredE y).toNat ∈ E ∧ (typeIIRecoveredN y).toNat ∈ N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIDeterminantDomain (E N M H : Finset ℕ)
    (K : Finset ℤ) (Z : Finset ℕ) : Finset TypeIIShiftIndex := by
  classical
  exact ((K ×ˢ Z) ×ˢ ((M ×ˢ H) ×ˢ (M ×ˢ H))).filter (TypeIIShiftConditions E N)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_map_conditions {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    TypeIIShiftConditions E N (typeIIShiftMap x) := by
  obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
  have hp := typeII_off_support_positive hx
  obtain ⟨k, hk, _⟩ := typeII_determinant_unique_nat hfirst hsecond hne
  obtain ⟨hEq, hNq⟩ := typeII_recovered_quotients hx
  refine ⟨hp.2.2.1, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (x.2.1.1 : ℤ) * x.2.2.2 - (x.2.2.1 : ℤ) * x.2.1.2 ≠ 0
    rw [hk.2.2.2]
    exact hk.1
  · change ((x.2.2.1 * x.2.1.2 : ℕ) : ℤ) +
      ((x.2.1.1 : ℤ) * x.2.2.2 - (x.2.2.1 : ℤ) * x.2.1.2) =
        (x.2.1.1 : ℤ) * x.2.2.2
    push_cast
    ring
  · change Int.ModEq (2 * |(x.2.1.1 : ℤ) * x.2.2.2 - (x.2.2.1 : ℤ) * x.2.1.2|)
      (x.2.1.1 : ℤ) (x.2.2.1 : ℤ)
    rw [hk.2.2.2]
    exact typeII_determinant_congruence hk.2.1
  · rw [hEq]
    exact_mod_cast hp.1
  · rw [hNq]
    exact_mod_cast hp.2.1
  · simpa only [hEq, Int.toNat_natCast] using he
  · simpa only [hNq, Int.toNat_natCast] using hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_conditions_reconstruction {E N M H : Finset ℕ}
    {y : TypeIIShiftIndex} {W : ℝ}
    (hv : y.2.1 ∈ M ×ˢ H) (hw : y.2.2 ∈ M ×ˢ H)
    (hconditions : TypeIIShiftConditions E N y)
    (hrough : ∀ p ∈ y.2.1.1.primeFactors, W < (p : ℝ))
    (hsmall : |(y.1.1 : ℝ)| ≤ W) :
    typeIIRecoveredIndex y ∈ typeIIOffDiagonalSupport E N M H ∧
      typeIIShiftMap (typeIIRecoveredIndex y) = y := by
  obtain ⟨hm, hk, hz, hcross, hmod, hepos, hnpos, heE, hnN⟩ := hconditions
  have hc := typeII_rough_coprime_determinant hm hk hrough hsmall
  have hd : (y.2.1.1 : ℤ) * y.2.2.2 - (y.2.2.1 : ℤ) * y.2.1.2 = y.1.1 := by
    rw [hz, Nat.cast_mul] at hcross
    linarith
  obtain ⟨en, hen, _⟩ := typeII_determinant_from_congruence
    (by exact_mod_cast hm) (by positivity : (0 : ℤ) ≤ y.2.1.2) hk hc hd hmod hepos
  have hEq : typeIIRecoveredE y = en.1 := typeII_determinant_e_quotient hk hen.2.2.2.2.1
  have hNq : typeIIRecoveredN y = en.2 := by
    unfold typeIIRecoveredN
    rw [hEq]
    exact typeII_determinant_n_quotient (by exact_mod_cast hm.ne') hen.2.2.1
  have hEc : ((typeIIRecoveredE y).toNat : ℤ) = en.1 := by
    rw [hEq]
    exact Int.toNat_of_nonneg hen.1.le
  have hNc : ((typeIIRecoveredN y).toNat : ℤ) = en.2 := by
    rw [hNq]
    exact Int.toNat_of_nonneg hen.2.1.le
  have hfirst : y.2.1.1 * (typeIIRecoveredN y).toNat =
      2 * (typeIIRecoveredE y).toNat * y.2.1.2 + 1 := by
    exact_mod_cast (show (y.2.1.1 : ℤ) * ((typeIIRecoveredN y).toNat : ℤ) =
      2 * ((typeIIRecoveredE y).toNat : ℤ) * y.2.1.2 + 1 by rw [hEc, hNc]; exact hen.2.2.1)
  have hsecond : y.2.2.1 * (typeIIRecoveredN y).toNat =
      2 * (typeIIRecoveredE y).toNat * y.2.2.2 + 1 := by
    exact_mod_cast (show (y.2.2.1 : ℤ) * ((typeIIRecoveredN y).toNat : ℤ) =
      2 * ((typeIIRecoveredE y).toNat : ℤ) * y.2.2.2 + 1 by rw [hEc, hNc]; exact hen.2.2.2.1)
  have hne : y.2.1.1 ≠ y.2.2.1 := by
    intro heq
    have hzE : typeIIRecoveredE y = 0 := by unfold typeIIRecoveredE; rw [heq]; simp
    rw [hzE] at hepos
    exact (lt_irrefl 0) hepos
  constructor
  · apply mem_typeII_off_diagonal_support.mpr
    exact ⟨heE, hnN, (mem_product.mp hv).1, (mem_product.mp hv).2,
      (mem_product.mp hw).1, (mem_product.mp hw).2, hne, hfirst, hsecond⟩
  · apply Prod.ext
    · apply Prod.ext
      · exact hd
      · exact hz.symm
    · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_image_eq_determinant_domain (E N M H : Finset ℕ)
    (K : Finset ℤ) (Z : Finset ℕ) {W : ℝ}
    (hrough : ∀ m ∈ M, ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hsmall : ∀ k ∈ K, |(k : ℝ)| ≤ W)
    (hK : ∀ x ∈ typeIIOffDiagonalSupport E N M H, (typeIIShiftMap x).1.1 ∈ K)
    (hZ : ∀ x ∈ typeIIOffDiagonalSupport E N M H, (typeIIShiftMap x).1.2 ∈ Z) :
    (typeIIOffDiagonalSupport E N M H).image typeIIShiftMap =
      typeIIDeterminantDomain E N M H K Z := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
    apply mem_filter.mpr
    refine ⟨?_, typeII_shift_map_conditions hx⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨hK x hx, hZ x hx⟩,
      mem_product.mpr ⟨mem_product.mpr ⟨hm, hh⟩, mem_product.mpr ⟨hm', hh'⟩⟩⟩
  · intro hy
    obtain ⟨hrange, hconditions⟩ := mem_filter.mp hy
    obtain ⟨hkz, hvw⟩ := mem_product.mp hrange
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hr := typeII_shift_conditions_reconstruction hv hw hconditions
      (hrough _ (mem_product.mp hv).1) (hsmall _ (mem_product.mp hkz).1)
    exact mem_image.mpr ⟨typeIIRecoveredIndex y, hr.1, hr.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_eq_determinant_sum (E N M H : Finset ℕ)
    (K : Finset ℤ) (Z : Finset ℕ) {W : ℝ}
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    (hrough : ∀ m ∈ M, ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hsmall : ∀ k ∈ K, |(k : ℝ)| ≤ W)
    (hK : ∀ x ∈ typeIIOffDiagonalSupport E N M H, (typeIIShiftMap x).1.1 ∈ K)
    (hZ : ∀ x ∈ typeIIOffDiagonalSupport E N M H, (typeIIShiftMap x).1.2 ∈ Z) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      ∑ y ∈ typeIIDeterminantDomain E N M H K Z, typeIIShiftWeight η α aH y := by
  rw [typeII_off_diagonal_energy_eq_shift_image,
    typeII_shift_image_eq_determinant_domain E N M H K Z hrough hsmall hK hZ]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G : Type} [Fintype S] [Fintype G]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPathPositiveWeight (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalSmallBigPathEvent n shared B A Δ D tag s) : ℝ :=
  |physicalSmallBigPathEventWeight n shared B A Δ D kbig ω μ qghost ρ
    (match tag with | some (.inl _) => Vghost | _ => Vedge) Vs qsmall tag s e|
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPathPositiveAction (tag : Option (H ⊕ K))
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :=
  let _ : ∀ (tag : Option (H ⊕ K)) (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)),
      Fintype (PhysicalSmallBigPathEvent n shared B A Δ D tag s) :=
    physicalSmallBigPathEventFintype n shared B A Δ D
  finiteLocalEventAction (PhysicalSmallBigPathEvent n shared B A Δ D)
    (physicalSmallBigPathPositiveWeight n shared B A Δ D kbig ω μ qghost ρ Vedge Vghost Vs qsmall)
    (physicalSmallBigPathEventTarget n shared B A Δ D kbig) tag F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)] in
theorem physical_small_big_path_edge_weight_nonneg
    (hVs : ∀ s, 0 < Vs s) (hω : ∀ k a, 0 ≤ ω k a)
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ Vedge g)
    (k : K) (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalSmallBigPathEvent n shared B A Δ D (some (.inr k) : Option (H ⊕ K)) s) :
    0 ≤ physicalSmallBigPathEventWeight n shared B A Δ D kbig ω μ qghost ρ Vedge Vs qsmall
      (some (.inr k)) s e := by
  unfold physicalSmallBigPathEventWeight
  dsimp only
  apply mul_nonneg
  · split_ifs
    · exact mul_nonneg (physical_completion_mass_pos Vs _ ell hVs).le
        (mul_nonneg (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg qsmall) _)
          (physical_residue_vertex_weight_nonneg _ (Real.sqrt_nonneg qsmall) _))
    · exact le_rfl
  · exact fullActiveEdgeEventWeight_nonneg n (shared k) B (fun _ => A k) _ _ _ μ ρ Vedge
      (fun _ a => hω k a) hμ hρ hV s.2 e.2
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallBigPath (steps : List (Option (H ⊕ K)))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :=
  FiniteEventPath (PhysicalSmallBigPathEvent (H := H) (J := J) (ell := ell) n shared B A Δ D)
    (physicalSmallBigPathEventTarget n shared B A Δ D kbig) steps s
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
variable [Fintype S] [Fintype G]
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
end
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev ActiveAllocationIndex {N : ℕ} (active : Fin N → Bool) :=
  {i : Fin N // active i = true}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeAllocationFourierWeight {N : ℕ} (A : ℝ)
    (active take : Fin N → Bool) (ξ : ActiveAllocationIndex active → ℝ) : ℂ :=
  ∏ i, typeIICutoffFourier A (take i.val) (ξ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeAllocationFourierIntegrand {N : ℕ} (A R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool)
    (ξ : ActiveAllocationIndex active → ℝ) : ℂ :=
  ∏ i, typeIICutoffFourierIntegrand A (take i.val)
    ((allocationPrefixResidual v R take i.val - v i.val) / s i.val) (ξ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_allocation_active_product {N : ℕ} (A R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool)
    (hkeep : ∀ i, active i = false → take i = false) :
    compactAllocationWeight A N v s active R take =
      ∏ i : ActiveAllocationIndex active,
        typeIISmoothCutoff A (take i.val)
          ((allocationPrefixResidual v R take i.val - v i.val) / s i.val) := by
  classical
  unfold compactAllocationWeight
  calc
    _ = ∏ i, if active i = true then typeIISmoothCutoff A (take i)
        ((allocationPrefixResidual v R take i - v i) / s i) else 1 := by
      apply prod_congr rfl
      intro i hi
      cases ha : active i
      · simp [compactSlotTransition, hkeep i ha]
      · simp [compactSlotTransition]
    _ = ∏ i ∈ univ.filter (fun i => active i = true), typeIISmoothCutoff A (take i)
        ((allocationPrefixResidual v R take i - v i) / s i) := (prod_filter _ _).symm
    _ = _ := prod_subtype _ (by simp) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_fourier_l1_le {N : ℕ} (A C : ℝ)
    (hC1 : 1 ≤ C)
    (hC : ∀ take : Bool, (∫ ξ : ℝ, ‖typeIICutoffFourier A take ξ‖) ≤ C)
    (active take : Fin N → Bool) :
    (∫ ξ : ActiveAllocationIndex active → ℝ,
      ‖activeAllocationFourierWeight A active take ξ‖) ≤ C ^ N := by
  simp only [activeAllocationFourierWeight, norm_prod]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : ActiveAllocationIndex active) (ξ : ℝ) =>
      ‖typeIICutoffFourier A (take i.val) ξ‖)]
  calc
    _ ≤ ∏ _i : ActiveAllocationIndex active, C :=
      prod_le_prod₀ (fun _ _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun i _ => hC (take i.val))
    _ = C ^ Fintype.card (ActiveAllocationIndex active) := by simp
    _ ≤ C ^ N := by
      apply pow_le_pow_right₀ hC1
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => active i = true)
end Bounty
end
section
open Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_reciprocal_sum_le_card_div (T : Finset ℕ) {P : ℝ}
    (hP : 0 < P) (hT : ∀ p ∈ T, P ≤ (p : ℝ)) :
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ (T.card : ℝ) / P := by
  calc
    _ ≤ ∑ _p ∈ T, 1 / P :=
      sum_le_sum (fun p hp => one_div_le_one_div_of_le hP (hT p hp))
    _ = _ := by simp [div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_mul_exp_neg_rpow_le {a : ℝ} (ha : 0 < a) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, L ^ C * Real.exp (-(L ^ a)) ≤ L ^ (-D) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_log_add_le_rpow (a := 0) ha ha (show (0 : ℝ) < 1 by norm_num)
      (C + D) 0] with L hL hlog
  simp only [Real.rpow_zero, mul_one, add_zero, one_mul] at hlog
  simp only [Real.rpow_def_of_pos hL] at hlog ⊢
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith
end Bounty
end
section
open MeasureTheory
namespace Bounty
end Bounty
end
section
open MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRangeAllocationMass (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E : ℝ) : ℝ :=
  ∑ take : Fin ((candidateQIndices c L).card*r) → Bool,
    if E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E
    then candidateCompactAllocationWeight c L r jStar x (log E) take else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateCompactRangeQWeight (c L : ℝ) (r jStar : ℕ) (E : ℝ) (n : ℕ) : ℝ :=
  ∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
    if orderedSlotProduct (candidateQSlotChoices c L r jStar) x = n
    then candidateRangeAllocationMass c L r jStar x E /
      ((r.factorial : ℝ)^(candidateQIndices c L).card) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateCompactRangeCoefficient (c L q : ℝ) (r jStar : ℕ) (E : ℝ) (u : ℕ) : ℝ :=
  candidateCompactRangeQWeight c L r jStar E
    (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u) *
  markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
    (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (u : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_range_allocation_mass_bounds (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E : ℝ) :
    0 ≤ candidateRangeAllocationMass c L r jStar x E ∧
      candidateRangeAllocationMass c L r jStar x E ≤ 1 := by
  constructor
  · exact sum_nonneg (fun take _ => by
      split_ifs
      · exact (candidate_compact_allocation_bounds c L r jStar x (log E) take).1
      · exact le_rfl)
  · apply le_trans ?_ (candidate_compact_allocation_total_mass_le_one c L r jStar x (log E))
    apply sum_le_sum
    intro take _
    split_ifs
    · exact le_rfl
    · exact (candidate_compact_allocation_bounds c L r jStar x (log E) take).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_compact_range_Q_bounds (c L : ℝ) (r jStar : ℕ) (E : ℝ) (n : ℕ) :
    0 ≤ candidateCompactRangeQWeight c L r jStar E n ∧
      candidateCompactRangeQWeight c L r jStar E n ≤ candidateQWeight c L r jStar n := by
  classical
  have sum_compare {X : Type} (s t : Finset X) (f g : X → ℝ)
      (hst : s=t) (hfg : ∀ x ∈ s, f x ≤ g x) : (∑ x ∈ s, f x) ≤ ∑ x ∈ t, g x := by
    rw [← hst]
    exact sum_le_sum hfg
  have hnorm : 0 ≤ (r.factorial : ℝ)^(candidateQIndices c L).card := by positivity
  constructor
  · exact sum_nonneg (fun x _ => by
      split_ifs
      · exact div_nonneg (candidate_range_allocation_mass_bounds c L r jStar x E).1 hnorm
      · exact le_rfl)
  · unfold candidateCompactRangeQWeight candidateQWeight orderedSlotWeight
    apply sum_compare
    · ext x; simp only [mem_univ]
    · intro x hx
      split_ifs
      · exact div_le_div_of_nonneg_right (candidate_range_allocation_mass_bounds c L r jStar x E).2 hnorm
      · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_compact_range_coefficient_bounds (c L : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (r jStar : ℕ) (E : ℝ) (u : ℕ) :
    0 ≤ candidateCompactRangeCoefficient c L q r jStar E u ∧
      candidateCompactRangeCoefficient c L q r jStar E u ≤ candidateCoefficient c L q r jStar u := by
  have hw := marked_divisor_weight_nonneg (candidatePIndices c L) (candidatePBand (c*L)) hq
    (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1)
    (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (u : ℤ)
  have hb := candidate_compact_range_Q_bounds c L r jStar E
    (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u)
  exact ⟨mul_nonneg hb.1 hw, mul_le_mul_of_nonneg_right hb.2 hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_range_allocation_mass_eq_one (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E : ℝ)
    (hunit : (∑ take, candidateCompactAllocationWeight c L r jStar x (log E) take) = 1)
    (hrange : ∀ take, 0 < candidateCompactAllocationWeight c L r jStar x (log E) take →
      E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
        (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E) :
    candidateRangeAllocationMass c L r jStar x E = 1 := by
  rw [← hunit]
  apply sum_congr rfl
  intro take ht
  split_ifs with h
  · rfl
  · have hn := (candidate_compact_allocation_bounds c L r jStar x (log E) take).1
    have hp : ¬0 < candidateCompactAllocationWeight c L r jStar x (log E) take :=
      fun hp => h (hrange take hp)
    linarith
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_actual_window_smoothing_error_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (A D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ) (T : Finset ℕ) (F : ℕ → ℕ → ℂ),
      arithmeticProductWindow 1 (exp L) ⊆ T →
      (∀ u, ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
          (candidateCoefficient c L q r jStar u : ℂ) *
            (∑ m ∈ (2*u+1).divisors, F u m)) -
        (∑ u ∈ T, (candidateCoefficient c L q r jStar u : ℂ) *
            (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ) *
            (∑ m ∈ (2*u+1).divisors, F u m))‖ ≤ exp L * L^(-D) := by
  obtain ⟨B, hB, hbound⟩ := exists_candidate_sharp_smoothing_error_bound hc hr hq0 hq1 A D
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  intro jStar T F hT hF
  apply hL jStar T (fun u => typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L)) F hT
  · intro u hu
    exact typeII_window_smooth_bounds _ _
  · intro u hu hnot
    exact typeII_window_smooth_ratio_eq_off_boundary (exp_pos L)
      (rpow_pos_of_pos hL0 _) hnot
  · intro u hu m hm
    exact hF u m hm
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_log_mellin_energy_constant {j : ℕ} (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ), (∀ n ∈ S, 0 < n) →
      ∀ h Y : ℝ, 0 < h → 0 < Y →
      (∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a (h*Y) v‖^2) ≤
        3*Y*h^2*C * ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2 := by
  obtain ⟨C, hC, hop⟩ := exists_local_mellin_transform_energy_constant hj
  refine ⟨C, hC, ?_⟩
  intro S a hS h Y hh hY
  let g := centeredLocalMellinPolynomial S a Y
  have hg : Continuous g := centered_local_mellin_polynomial_continuous S a Y
  have hgM : ∃ M : ℝ, ∀ t, ‖g t‖ ≤ M := by
    refine ⟨∑ n ∈ S, ‖a n‖, ?_⟩
    intro t
    rw [centered_local_mellin_polynomial_norm]
    exact local_mellin_polynomial_norm_le S a t
  obtain ⟨hloc, hbound⟩ := hop h hh g hg hgM
  have heI : (fun u : ℝ => ‖localMellinTransform h g u‖^2) =ᵐ[
      volume.restrict (Set.Icc (Real.log (1/2:ℝ)) (Real.log 3))]
      (fun u : ℝ => ‖(typeIISmoothRho 2 u : ℂ)*localMellinTransform h g u‖^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [local_mellin_rho_one_on_log_dyad hu, Complex.ofReal_one, one_mul]
  have hTi : IntegrableOn (fun u : ℝ => ‖localMellinTransform h g u‖^2)
      (Set.Icc (Real.log (1/2:ℝ)) (Real.log 3)) := hloc.integrableOn.congr heI.symm
  rw [logarithmic_dyad_integral_substitution hY]
  have hscale : (h/(2*Real.pi))^2 ≤ h^2 := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_self hh.le
    linarith [Real.two_le_pi]
  calc
    _ ≤ ∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3),
        (3*Y*h^2) * ‖localMellinTransform h g u‖^2 := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with u
        exact mul_nonneg (mul_nonneg hY.le (Real.exp_pos u).le) (sq_nonneg _)
      · exact hTi.const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        rw [local_log_convolution_mellin_coordinates S a hS hh hY u,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
        have hu3 : Real.exp u ≤ 3 := by
          simpa only [Real.exp_log (by norm_num : (0:ℝ)<3)] using Real.exp_le_exp.mpr hu.2
        have hc : Y*Real.exp u*(h/(2*Real.pi))^2 ≤ 3*Y*h^2 := by
          calc
            _ ≤ Y*3*h^2 := mul_le_mul
              (mul_le_mul_of_nonneg_left hu3 hY.le) hscale (sq_nonneg _)
              (mul_nonneg hY.le (by norm_num))
            _ = _ := by ring
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc
          (sq_nonneg ‖localMellinTransform h g u‖)
    _ = (3*Y*h^2) * ∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3),
        ‖localMellinTransform h g u‖^2 := integral_const_mul _ _
    _ ≤ (3*Y*h^2) * (C * ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖g t‖^2) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by
      simp only [g, centered_local_mellin_polynomial_norm]
      ring
end Bounty
end
section
open Classical
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonAddressWrite (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : FullMixedCommonBirthAddress M B steps → Option (Sigma P)) :
    FullMixedCommonBirthAddress M B steps → Option (Sigma P)
  | .inl a => history (.inl a)
  | .inr a => if h : a.1 = u then
      fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) s e
        (cast (congrArg (fun v : Fin steps.length => FullMixedCommonLocalAddress M B (steps.get v)) h) a.2)
    else history (.inr a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonHistoryWrite (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Option (Sigma P) :=
  fullMixedCommonAddressWrite n S B A Δ D steps u s e
    (fun a => history ((fullMixedCommonBirthOrder M B steps).symm a)) (fullMixedCommonBirthOrder M B steps i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonHistorySeed
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Option (Sigma P) :=
  match fullMixedCommonBirthOrder M B steps i with
  | .inl a => some (fullMixedCommonInitialPrime s a)
  | .inr _ => history i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_write_here (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (a : FullMixedCommonLocalAddress M B (steps.get u)) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u s e history
      ((fullMixedCommonBirthOrder M B steps).symm (.inr ⟨u, a⟩)) =
      fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) s e a := by
  unfold fullMixedCommonHistoryWrite
  rw [Equiv.apply_symm_apply]
  simp [fullMixedCommonAddressWrite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_history_write_other (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hi : fullMixedCommonOwner M B steps (fullMixedCommonBirthOrder M B steps i) ≠ some u) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u s e history i = history i := by
  obtain ⟨a, rfl⟩ := (fullMixedCommonBirthOrder M B steps).symm.surjective i
  cases a with
  | inl a => simp [fullMixedCommonHistoryWrite, fullMixedCommonAddressWrite]
  | inr a =>
    have hv : a.1 ≠ u := by
      simpa only [Equiv.apply_symm_apply, fullMixedCommonOwner, ne_eq, Option.some.injEq] using hi
    simp [fullMixedCommonHistoryWrite, fullMixedCommonAddressWrite, hv]
end History
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_logarithmic_first_derivative (a b : ℕ) (U t : ℝ)
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2*U)
    (ht : t ≠ 0) (htmax : |t| ≤ U) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      12*Real.pi*U/|t| := by
  have hcast : ∀ n : ℤ, ((n : ℤ) : ℝ) = (n : ℝ) := fun _ => rfl
  have he := nat_sum_eq_integer_interval_sum
    (fun n : ℤ => Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)) a b
  simp only [Int.cast_natCast] at he
  rw [he]
  have ha' : 0 < ((a : ℤ) : ℝ) := by exact_mod_cast (by linarith : 0 < (a : ℝ))
  have hav : ((a : ℤ) : ℝ) ≤ 3*U := by
    simp only [Int.cast_natCast]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have hbV : ((b : ℤ) : ℝ)+1 ≤ 3*U := by simp only [Int.cast_natCast]; linarith
  have htpi : |t| ≤ Real.pi*((a : ℤ) : ℝ) := by
    simp only [Int.cast_natCast]
    have hp := Real.pi_gt_three
    nlinarith
  have hh := logarithmic_first_derivative_signed (a : ℤ) (b : ℤ) (3*U) t ha' hav hbV ht htpi
  convert hh using 1 <;> ring
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_exceptional_bounded_coefficients_subpower
    {a beta c A B d ε : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ B) →
      ((primeExceptionalIntervals s coeff (L ^ (-A)) R).card : ℝ) ≤ Y ^ ε := by
  have hA' : 0 ≤ A + 1 := by linarith
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  filter_upwards [eventually_prime_exceptional_intervals_subpower ha ha1 hbeta hc hA' hd hε,
    eventually_ge_atTop B] with L hsub hBL
  intro s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY hband hcoeff
  have hcard := Finset.card_le_card
    (prime_exceptional_intervals_normalize_subset s coeff A R hB0 hBL)
  have hcardR : ((primeExceptionalIntervals s coeff (L ^ (-A)) R).card : ℝ) ≤
      ((primeExceptionalIntervals s (fun p => coeff p / (B : ℂ))
        (L ^ (-(A + 1))) R).card : ℝ) := by exact_mod_cast hcard
  exact hcardR.trans (hsub s hs (fun p => coeff p / (B : ℂ)) Y P R
    hY hloglo hloghi hPlo hPhi hR hRY hband
    (prime_normalized_coefficient_norm_le_one s coeff hB0 hcoeff))
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_mixed_terminal_power_saving (k : ℕ) (C : ℝ) (hk : 2 ≤ k) (hC : 1 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N eps : ℝ) (hs : List ℝ) (q a u : ℝ) (l r : ℤ),
      1 ≤ N → 0 ≤ eps → hs.length = k-2 →
      (∀ h ∈ hs, 1 ≤ h ∧ h ≤ (⌊N^(eps/(2*(k : ℝ)))⌋₊ : ℝ)) →
      N^((k : ℝ)-2+eps) ≤ |u| → |u| ≤ N^((k : ℝ)-eps) →
      0 < q → l ≤ r →
      (∀ x ∈ Set.Icc (l : ℝ) ((r : ℝ)+1),
        N ≤ x+a/q ∧ x+a/q+hs.sum ≤ C*N) →
      ‖∑ n ∈ Icc l r, Complex.exp
        ((mixedForwardDifference hs (fun y => u*Real.log (q*y+a)) (n : ℝ) : ℂ)*Complex.I)‖ ≤
        B*N*N^(-eps/4) := by
  let K := ((k-1).factorial : ℝ)/(2*Real.pi*C^k)
  have hC0 : 0 < C := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨6*(C^k*C*Real.sqrt K+2/Real.sqrt K),by positivity,?_⟩
  intro N eps hs q a u l r hN heps hlen hhs hu0 hu1 hq hlr hbox
  have hN0 : 0 < N := by linarith
  have hu : u ≠ 0 := abs_pos.mp ((Real.rpow_pos_of_pos hN0 _).trans_le hu0)
  have hhspos : ∀ h ∈ hs, 0 < h := fun h hh => lt_of_lt_of_le (by norm_num) (hhs h hh).1
  have hhs0 : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hhspos h hh).le
  have hdepth : hs.length+2 = k := by omega
  have hfac : hs.length+1 = k-1 := by omega
  have hNC : N ≤ C*N := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hN0.le
  have h := integer_mixed_logarithmic_exp_sum_bound hs q a u N (C*N) l r
    hq hu hlr hhspos hN0 hNC hbox
  dsimp only at h
  rw [hdepth,hfac] at h
  have hratio : C*N/N = C := by field_simp
  rw [hratio] at h
  have hlam : hs.prod*|u/(2*Real.pi)| *((k-1).factorial : ℝ)/(C*N)^k =
      K*hs.prod*|u|/N^k := by
    dsimp [K]
    rw [abs_div,abs_of_pos (show 0 < 2*Real.pi by positivity),mul_pow]
    field_simp
  rw [hlam] at h
  obtain ⟨hp0,hp1⟩ := terminal_shift_product_bounds hs hN heps hk hlen hhs
  obtain ⟨hcurv0,hcurv1⟩ := scaled_curvature_power_bounds hN hK.le hp0 hp1 hu0 hu1
  have hlrR : (l : ℝ) ≤ r := by exact_mod_cast hlr
  have hleft := (hbox l ⟨le_rfl,by linarith⟩).1
  have hright := (hbox ((r : ℝ)+1) ⟨by linarith,le_rfl⟩).2
  have hsum : 0 ≤ hs.sum := List.sum_nonneg hhs0
  have hlength : (r : ℝ)-l+1 ≤ C*N := by linarith
  have hM : 0 ≤ (r : ℝ)-l+1 := by linarith
  exact h.trans (curvature_test_power_saving hN heps hK hK.le
    (pow_nonneg hC0.le _) hC0.le hM hlength hcurv0 hcurv1)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_support_weighted_sum (S : Finset ℕ) (a F : ℕ → ℂ) :
    (∑ n ∈ S, (if n ∈ S then a n else 0)*F n) = ∑ n ∈ S, a n*F n := by
  apply sum_congr rfl
  intro n hn
  rw [if_pos hn]
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_unit_convolution (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (if d = 1 then (1 : ℂ) else 0)*f (n/d)) = f n := by
  classical
  rw [sum_eq_single 1]
  · simp only [ite_true, Nat.div_one, one_mul]
  · intro b _ hb
    rw [if_neg hb,zero_mul]
  · intro hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_unit_left (α β γ : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    endpointFourConvolution (fun d => if d = 1 then 1 else 0) α β γ n =
      endpointTripleConvolution α β γ n := by
  exact divisor_unit_convolution _ hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_unit_left (β γ : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    endpointTripleConvolution (fun d => if d = 1 then 1 else 0) β γ n =
      ∑ d ∈ n.divisors, β d*γ (n/d) := by
  classical
  unfold endpointTripleConvolution
  rw [sum_eq_single 1]
  · simp only [ite_true, Nat.div_one, one_mul]
  · intro b _ hb
    simp only [if_neg hb,zero_mul,sum_const_zero]
  · intro hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨one_dvd n,hn⟩))
end Bounty
end
section
open Finset Classical
namespace Bounty
section Decode
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
variable (n : (g : Fin N) → P g → ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
end Decode
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalCompatibleMarkPair {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :=
  {x : PhysicalMarkLists P J ell × PhysicalMarkLists P J ell // physicalSharedCompatible C x.1 x.2}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalJointCutData {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :=
  Σ s : PhysicalCutSharedEmbedding P C, PhysicalCutCompletion P C ell s × PhysicalCutCompletion P C ell s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutPairEquiv {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :
    PhysicalCompatibleMarkPair P C ell ≃ PhysicalJointCutData P C ell :=
  (Equiv.subtypeEquiv
    (Equiv.prodCongr (physicalCutListSigmaEquiv P C ell) (physicalCutListSigmaEquiv P C ell))
    (fun x => physical_cut_shared_compatible_iff C x.1 x.2)).trans sigmaSameBasePairEquiv
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (d : PhysicalJointCutData P C ell)
include G P J ell C d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_pair_inverse_left  :
    ((physicalCutPairEquiv P C ell).symm d).val.1 = physicalCutGlue C d.1 d.2.1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_pair_inverse_right  :
    ((physicalCutPairEquiv P C ell).symm d).val.2 = physicalCutGlue C d.1 d.2.2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_pair_inverse_shared_aux  :
    physicalSharedAux C ((physicalCutPairEquiv P C ell).symm d).val.1 = fun g j => d.1 g j := by
  rw [physical_cut_pair_inverse_left]
  have h := physical_cut_glue_shared C d.1 d.2.1
  exact congrArg (fun s : PhysicalCutSharedEmbedding P C => fun g => (s g : ↥(univ \ C g) → ↥(P g))) h
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_subtype_card {G : Type*} (P : G → Finset ℕ) (g : G) (n : ℤ) :
    ((univ : Finset (P g)).filter (fun p => (p.val : ℤ) ∣ n)).card = physicalOmega P g n := by
  have he : (((univ : Finset (P g)).filter (fun p => (p.val : ℤ) ∣ n)).image Subtype.val) =
      (P g).filter (fun p : ℕ => (p : ℤ) ∣ n) := by
    ext p
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, han, rfl⟩
      exact ⟨ha, han⟩
    · rintro ⟨hp, hpn⟩
      exact ⟨p, hp, hpn, rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective, he]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def groupMarkedVertexWeight {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (t : G → ℕ) (n : ℤ) (L : GroupMarkedLists P t) : ℝ :=
  if ∀ g i, ((L g i).val : ℤ) ∣ n then ∏ g, q ^ (physicalOmega P g n - t g) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_vertex_eq_group_weight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ℝ) (n : ℤ) :
    physicalUnsharedVertex C L q n =
      groupMarkedVertexWeight P q (fun g => ell + (C g).card) n (physicalGroupUnsharedEmbedding C L) := by
  have he : physicalUnsharedVertex C L q n =
      ∏ g, finiteMarkedVertex (univ.image (physicalGroupUnsharedEmbedding C L g))
        (fun p : P g => (p.val : ℤ) ∣ n) q := by
    unfold physicalUnsharedVertex finiteMarkedVertex
    rw [Fintype.prod_sigma]
    apply prod_congr rfl
    intro g _
    apply prod_congr rfl
    intro p _
    simp only [physical_unshared_tagged_mem]
  rw [he]
  trans ∏ g, if ∀ i, ((physicalGroupUnsharedEmbedding C L g i).val : ℤ) ∣ n
    then q ^ (physicalOmega P g n - (ell + (C g).card)) else 0
  · apply prod_congr rfl
    intro g _
    have hf := finite_marked_embedding_indicator (physicalGroupUnsharedEmbedding C L g)
      (fun p : P g => (p.val : ℤ) ∣ n) q
    simp only [Fintype.card_fin] at hf
    convert hf using 2
    congr 2
    rw [← physical_divisor_subtype_card P g n]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
  · unfold groupMarkedVertexWeight
    by_cases h : ∀ g i, ((physicalGroupUnsharedEmbedding C L g i).val : ℤ) ∣ n
    · rw [if_pos h]
      apply prod_congr rfl
      intro g _
      rw [if_pos (h g)]
    · rw [if_neg h]
      push Not at h
      obtain ⟨g, i, hi⟩ := h
      apply prod_eq_zero (mem_univ g)
      exact if_neg (fun hh => hi (hh i))
end Bounty
end
end
