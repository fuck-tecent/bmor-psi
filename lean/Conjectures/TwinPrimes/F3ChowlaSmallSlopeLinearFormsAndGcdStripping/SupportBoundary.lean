import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportResidues
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress

/- BoundTop -/
namespace Chowla02
open Polynomial

variable {Q Q' V V' F : R3} {n m f : ℕ}

/-- The cross difference has no term of degree deg(Q Q') - 1 or higher. -/
theorem res3_eq_of_cross_degree (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hd : (V*Q' - V'*Q).natDegree + 1 < (Q*Q').natDegree) :
    res3 Q V = res3 Q' V' := by
  rw [← res3_scale hQ hQ' V, ← res3_scale hQ' hQ V', mul_comm Q' Q,
    ← sub_eq_zero, ← res3_sub, mul_comm Q' V, mul_comm Q V']
  exact res3_zero_of_degree hd

/-- Agreement of the top coefficients of the numerator and denominator
suffices to identify the residue. The moduli need not be coprime. -/
theorem res3_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m)
    (hV : (V - V').natDegree + 1 < n)
    (hD : (Q - Q').natDegree + m + 1 < 2*n) :
    res3 Q V = res3 Q' V' := by
  apply res3_eq_of_cross_degree hQ hQ'
  rw [natDegree_mul hQ.ne_zero hQ'.ne_zero, hn, hn',
    show V*Q' - V'*Q = (V - V')*Q' - V'*(Q - Q') by ring]
  have hmax := max_le hv hv'
  have hu := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (le_refl (V - V').natDegree) hn'.le)
    (natDegree_mul_le_of_le ((le_max_right _ _).trans hmax) (le_refl (Q - Q').natDegree))
  omega

/-- Allow a common multiplier of degree at most f in both numerators. -/
theorem res3_mul_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m) (hf : F.natDegree ≤ f)
    (hV : (V - V').natDegree + f + 1 < n)
    (hD : (Q - Q').natDegree + m + f + 1 < 2*n) :
    res3 Q (V*F) = res3 Q' (V'*F) := by
  apply res3_eq_of_top hQ hQ' hn hn' (natDegree_mul_le_of_le hv hf)
    (natDegree_mul_le_of_le hv' hf)
  · rw [← sub_mul]
    exact (Nat.add_le_add_right (natDegree_mul_le_of_le le_rfl hf) 1).trans_lt hV
  · omega

end Chowla02

/- BoundRecip -/
namespace Chowla02
open Polynomial

variable {Q H R Q' R' U F T T' V V' : R3}

/-- With V = R B the lift R T at the second modulus absorbs the factor R. -/
theorem boundRecip_mul (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (B : R3) :
    res3 Q (B*U) = res3 (Q*H*R) ((R*B)*F) - res3 H ((R*B)*T) := by
  rw [mul_assoc Q R T] at hT
  rw [res3_reciprocity hQ hH B U F (R*T) hU hT hc, res3_extend hQ hH hR,
    mul_left_comm B R T, ← mul_assoc R B T]

theorem boundRecip (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (hV : R ∣ V) :
    res3 Q ((V /ₘ R)*U) = res3 (Q*H*R) (V*F) - res3 H (V*T) := by
  obtain ⟨B, rfl⟩ := hV
  rw [mul_divByMonic_cancel_left B hR]
  exact boundRecip_mul hQ hH hR hc hU hT B

/-- The lift depends on Q R modulo H and on F, independently of V. -/
theorem boundRecip_exists (hc : IsCoprime H (Q*R)) (F : R3) :
    ∃ T : R3, H ∣ Q*R*T-F := by
  obtain ⟨u,v,h⟩ := hc
  refine ⟨v*F, -u*F, ?_⟩
  calc
    _ = Q*R*(v*F) - 1*F := by rw [one_mul]
    _ = _ := by rw [← h]; ring

theorem boundRecip_exists_short (hH : H.Monic) (hc : IsCoprime H (Q*R)) (F : R3) :
    ∃ T : R3, T.degree < H.degree ∧ H ∣ Q*R*T-F := by
  obtain ⟨T, ht⟩ := boundRecip_exists hc F
  refine ⟨T %ₘ H, degree_modByMonic_lt T hH, ?_⟩
  have hd := dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub T H) (Q*R)) ht
  rwa [mul_sub, sub_add_sub_cancel] at hd

/-- Congruent denominators give congruent lifted numerators. -/
theorem boundRecip_lift_congr (hc : IsCoprime H (Q*R))
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    H ∣ T-T' := by
  apply hc.dvd_of_dvd_mul_left
  have hd := dvd_sub (dvd_sub hT hT') (dvd_mul_of_dvd_left hD T')
  convert hd using 1
  ring

theorem boundRecip_congr (hH : H.Monic) (hc : IsCoprime H (Q*R)) (hV : H ∣ V-V')
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    res3 H (V*T) = res3 H (V'*T') := by
  apply res3_congr hH
  have ht := boundRecip_lift_congr hc hD hT hT'
  rw [show V*T - V'*T' = (V-V')*T + V'*(T-T') by ring]
  exact dvd_add (dvd_mul_of_dvd_left hV T) (dvd_mul_of_dvd_right ht V')

end Chowla02

/- BoundStable -/
namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' F : R3} {n j N : ℕ}

structure BoundaryEq (H D D' V V' : R3) (n j N : ℕ) : Prop where
  size : D.natDegree = n
  size' : D'.natDegree = n
  low : H ∣ V - V'
  lowD : H ∣ D - D'
  high : (V-V').natDegree + N + 1 < n
  highD : (D-D').natDegree + N < n + j
  hv : V.natDegree + j < n
  hv' : V'.natDegree + j < n

theorem boundStable (hQ : Q.Monic) (hQ' : Q'.Monic) (hH : H.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime H (Q*R)) (hc' : IsCoprime H (Q'*R'))
    (hU : Q ∣ H*U-F) (hU' : Q' ∣ H*U'-F)
    (hV : R ∣ V) (hV' : R' ∣ V') (hf : F.natDegree ≤ N + H.natDegree)
    (h : BoundaryEq H (Q*R) (Q'*R') V V' n j N) :
    res3 Q ((V /ₘ R)*U) = res3 Q' ((V' /ₘ R')*U') := by
  obtain ⟨T,hT⟩ := boundRecip_exists hc F
  obtain ⟨T',hT'⟩ := boundRecip_exists hc' F
  rw [boundRecip hQ hH hR hc.of_mul_right_left.symm hU hT hV,
    boundRecip hQ' hH hR' hc'.of_mul_right_left.symm hU' hT' hV',
    boundRecip_congr hH hc h.low h.lowD hT hT', mul_right_comm Q H R, mul_right_comm Q' H R']
  congr 1
  have hn : (Q*R*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ.mul hR).ne_zero hH.ne_zero, h.size]
  have hn' : (Q'*R'*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ'.mul hR').ne_zero hH.ne_zero, h.size']
  have hv := h.hv
  have hv' := h.hv'
  refine res3_mul_eq_of_top ((hQ.mul hR).mul hH) ((hQ'.mul hR').mul hH) hn hn'
    (m := n-j-1) (by omega) (by omega) hf ?_ ?_
  · have := h.high
    omega
  · have := h.highD
    rw [← sub_mul]
    have hd : ((Q*R-Q'*R')*H).natDegree ≤
        (Q*R-Q'*R').natDegree + H.natDegree := natDegree_mul_le
    omega

theorem boundTest {q : R3} (hQ : Q.Monic) (hQ' : Q'.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (q^3) (Q^2*R)) (hc' : IsCoprime (q^3) (Q'^2*R'))
    (hV : R ∣ V) (hV' : R' ∣ V')
    (h : BoundaryEq (q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (V3 N) ℂ) :
    resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ := by
  have lift {P : R3} (hp : IsCoprime (q^3) (P^2)) (x : R3) :
      ∃ u : R3, P^2 ∣ q^3*u-x := by
    obtain ⟨a,b,he⟩ := hp
    refine ⟨a*x, -b*x, ?_⟩
    calc
      _ = q^3*(a*x) - 1*x := by rw [one_mul]
      _ = _ := by rw [← he]; ring
  have he (x : V3 N) {u v : R3} (hu : Q^2 ∣ q^3*u - x.val)
      (hv : Q'^2 ∣ q^3*v - x.val) :
      res3 (Q^2) ((V /ₘ R)*u) = res3 (Q'^2) ((V' /ₘ R')*v) := by
    refine boundStable (hQ.pow 2) (hQ'.pow 2) (hq.pow 3) hR hR' hc hc' hu hv hV hV' ?_ h
    by_cases hx : x.val = 0
    · simp [hx]
    have hs := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    omega
  constructor
  · intro ht x v hv
    obtain ⟨u,hu⟩ := lift hc.of_mul_right_left x.val
    rw [← he x hu hv]
    exact ht x u hu
  · intro ht x u hu
    obtain ⟨v,hv⟩ := lift hc'.of_mul_right_left x.val
    rw [he x hu hv]
    exact ht x v hv

end Chowla02

/- BoundJoint -/
namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' M q a : R3} {n j N : ℕ}

theorem BoundaryEq.of_dvd {D D' H' : R3} (h : BoundaryEq H D D' V V' n j N) (hd : H' ∣ H) :
    BoundaryEq H' D D' V V' n j N :=
  ⟨h.size,h.size',hd.trans h.low,hd.trans h.lowD,h.high,h.highD,h.hv,h.hv'⟩

theorem boundary_joint (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : M.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (M*q^3) (Q^2*R)) (hc' : IsCoprime (M*q^3) (Q'^2*R'))
    (hU : Q^2 ∣ M*q^3*U - (M*X^N+a)) (hU' : Q'^2 ∣ M*q^3*U' - (M*X^N+a))
    (hV : R ∣ V) (hV' : R' ∣ V') (ha : a.natDegree ≤ N + M.natDegree)
    (h : BoundaryEq (M*q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (V3 N) ℂ) :
    res3 (Q^2) ((V /ₘ R)*U) = res3 (Q'^2) ((V' /ₘ R')*U') ∧
    (resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ) := by
  have hf : (M*X^N+a).natDegree ≤ N+(M*q^3).natDegree := by
    rw [natDegree_mul hM.ne_zero (hq.pow 3).ne_zero]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  exact ⟨boundStable (hQ.pow 2) (hQ'.pow 2) (hM.mul (hq.pow 3)) hR hR' hc hc'
      hU hU' hV hV' hf h,
    boundTest hQ hQ' hq hR hR' hc.of_mul_left_right hc'.of_mul_left_right hV hV'
      (h.of_dvd (dvd_mul_left _ _)) χ⟩

end Chowla02

/- BoundHeight -/
namespace Chowla02
open Polynomial

variable {E F E' F' c d : R3} {l k a δ j n : ℕ}

/-- The Wronskian retains the common precision of the two columns. -/
theorem boundHeight_W (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (ha : a+1 = l+k) (hδ : δ ≤ a) :
    (W E F - W E' F').natDegree + δ ≤ a := by
  have he : W E F - W E' F' = W (E-E') F + W E' (F-F') := by
    simp only [W, map_sub]
    ring
  rw [he]
  have hcols := And.intro (max_le hE hE') (max_le hF hF')
  have hw₁ : (W (E-E') F).natDegree + δ ≤ a := by
    rcases hDE with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le (E-E') F
    omega
  have hw₂ : (W E' (F-F')).natDegree + δ ≤ a := by
    rcases hDF with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le E' (F-F')
    omega
  have := natDegree_add_le (W (E-E') F) (W E' (F-F'))
  omega

private theorem boundHeight_term {P : R3} (hp : P = 0 ∨ P.natDegree + δ ≤ l)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n) :
    (c^3 * P).natDegree + δ + j < n := by
  rcases hp with rfl | hp
  · simpa using hn
  rcases hc with rfl | hc
  · simpa using hn
  · have hpow : (c^3).natDegree ≤ 3*c.natDegree := natDegree_pow_le
    have hprod := natDegree_mul_le_of_le hpow (le_refl P.natDegree)
    omega

/-- The same pair of cubic coefficients gives two bounded polynomials,
and the difference gains δ degrees, even for zero coefficients. -/
theorem boundHeight_cube (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n)
    (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    ((c^3*E+d^3*F)-(c^3*E'+d^3*F')).natDegree + δ + j < n ∧
      (c^3*E+d^3*F).natDegree + j < n ∧ (c^3*E'+d^3*F').natDegree + j < n := by
  have hsum {P R : R3} {t : ℕ} (hp : P = 0 ∨ P.natDegree + t ≤ l)
      (hr : R = 0 ∨ R.natDegree + t ≤ k) (ht : t+j < n) :
      (c^3*P + d^3*R).natDegree + t + j < n := by
    have hu := boundHeight_term hp ht hc
    have hv := boundHeight_term hr ht hd
    have hs := natDegree_add_le (c^3*P) (d^3*R)
    omega
  rw [show (c^3*E+d^3*F)-(c^3*E'+d^3*F') = c^3*(E-E')+d^3*(F-F') by ring]
  exact ⟨hsum hDE hDF hn, hsum (t := 0) (Or.inr hE) (Or.inr hF) (by omega),
    hsum (t := 0) (Or.inr hE') (Or.inr hF') (by omega)⟩

end Chowla02

/- BoundJet -/
namespace Chowla02
open Polynomial

variable {H E F E' F' : R3}

/-- Both entries of the Wronskian may be changed modulo H². -/
theorem boundJet_W (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') :
    H ∣ W E F - W E' F' := by
  have hd := dvd_sub (W_congr_sq E hF) (W_congr_sq F' hE)
  convert hd using 1
  unfold W
  ring

/-- Only the values modulo H enter the cubic linear combination. -/
theorem boundJet_value (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : R3) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  rw [show (c^3*E + d^3*F) - (c^3*E' + d^3*F') =
    c^3*(E-E') + d^3*(F-F') by ring]
  exact dvd_add (dvd_mul_of_dvd_right hE _) (dvd_mul_of_dvd_right hF _)

theorem boundJet_value_sq (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (c d : R3) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  have hh : H ∣ H^2 := by rw [sq]; exact dvd_mul_right _ _
  exact boundJet_value (hh.trans hE) (hh.trans hF) c d

theorem boundJet_denom (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (Y R : R3) :
    H ∣ (W E F*Y)^2*R - (W E' F'*Y)^2*R := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (boundJet_W hE hF) Y) _) R

theorem boundJet_dvd_iff (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : R3) :
    H ∣ c^3*E + d^3*F ↔ H ∣ c^3*E' + d^3*F' :=
  dvd_iff_dvd_of_dvd_sub (boundJet_value hE hF c d)

end Chowla02

/- BoundFiber -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {R F G : R3} {m δ : ℕ}

/-- Fixing the top coefficients is a strict bound on the difference. -/
theorem boundFiber_coeff (m δ : ℕ) (F G : R3) :
    (G-F).degree < ↑(m-δ) ↔ ∀ i : ℕ, m-δ ≤ i → G.coeff i = F.coeff i := by
  simp only [degree_lt_iff_coeff_zero, coeff_sub, sub_eq_zero]

theorem boundFiber_mul (hR : R ≠ 0) (m δ : ℕ) (t : V3 (m-δ-R.natDegree)) :
    (R*t.val).degree < ↑(m-δ) := by
  by_cases hz : t.val = 0
  · simp [hz]
  have ht : t.val.natDegree < m-δ-R.natDegree :=
    (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp t.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz]
  omega

/-- The affine description holds even when the free length truncates to zero. -/
theorem boundFiber_iff (hR : R ≠ 0) (m δ : ℕ) (F G : R3) :
    (R ∣ G-F ∧ (G-F).degree < ↑(m-δ)) ↔
      ∃! t : V3 (m-δ-R.natDegree), G = F + R*t.val := by
  constructor
  · rintro ⟨⟨u, hu⟩, hd⟩
    have hm : u ∈ V3 (m-δ-R.natDegree) := by
      by_cases hz : u = 0
      · rw [hz]; exact Submodule.zero_mem _
      rw [hu, ← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz] at hd
      rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
      omega
    have he : G = F + R*u := by rw [← hu, add_sub_cancel]
    refine ⟨⟨u,hm⟩, he, ?_⟩
    intro t ht
    exact Subtype.ext (mul_left_cancel₀ hR (add_left_cancel (ht.symm.trans he)))
  · rintro ⟨t, rfl, _⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩

theorem boundFiber_mem_box (hF : F ∈ V3 m) (hd : (G-F).degree < ↑(m-δ)) : G ∈ V3 m := by
  have hg : G-F ∈ V3 m :=
    mem_degreeLT.mpr (hd.trans_le (Nat.cast_le.mpr (Nat.sub_le m δ)))
  simpa only [sub_add_cancel] using (V3 m).add_mem hg hF

noncomputable def boundFiber (R : R3) (m δ : ℕ) (F : R3) : Finset R3 :=
  let _ := boxFintype (m-δ-R.natDegree)
  univ.image (fun t : V3 (m-δ-R.natDegree) => F + R*t.val)

theorem boundFiber_mem (hR : R ≠ 0) (m δ : ℕ) (F G : R3) :
    G ∈ boundFiber R m δ F ↔ R ∣ G-F ∧ (G-F).degree < ↑(m-δ) := by
  let _ := boxFintype (m-δ-R.natDegree)
  rw [boundFiber, mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩
  · intro h
    obtain ⟨t, ht, _⟩ := (boundFiber_iff hR m δ F G).mp h
    exact ⟨t, mem_univ _, ht.symm⟩

theorem boundFiber_inj (hR : R ≠ 0) (m δ : ℕ) (F : R3) :
    Function.Injective (fun t : V3 (m-δ-R.natDegree) => F + R*t.val) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀ hR (add_left_cancel he))

theorem boundFiber_card (hR : R ≠ 0) (m δ : ℕ) (F : R3) :
    (boundFiber R m δ F).card = 3^(m-δ-R.natDegree) := by
  let _ := boxFintype (m-δ-R.natDegree)
  rw [boundFiber, card_image_of_injective _ (boundFiber_inj hR m δ F), card_univ,
    degreeLT_card_three]

theorem boundFiber_sum {A : Type*} [AddCommMonoid A] (hR : R ≠ 0) (m δ : ℕ)
    [Fintype (V3 (m-δ-R.natDegree))] (F : R3) (f : R3 → A) :
    ∑ G ∈ boundFiber R m δ F, f G = ∑ t : V3 (m-δ-R.natDegree), f (F + R*t.val) := by
  rw [boundFiber, sum_image (boundFiber_inj hR m δ F).injOn]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem boundFiber_filter_card [Fintype (V3 m)] (hR : R ≠ 0) (δ : ℕ) (F : V3 m) :
    (univ.filter fun G : V3 m => R ∣ G.val-F.val ∧
      (G.val-F.val).degree < ↑(m-δ)).card = 3^(m-δ-R.natDegree) := by
  let S := univ.filter fun G : V3 m => R ∣ G.val-F.val ∧ (G.val-F.val).degree < ↑(m-δ)
  have he : S.image (fun G => G.val) = boundFiber R m δ F.val := by
    ext G
    rw [boundFiber_mem hR, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mem_filter.mp ht).2
    · intro h
      exact ⟨⟨G, boundFiber_mem_box F.property h.2⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective, boundFiber_card hR] at hc
  exact hc

end Chowla02

/- BoundWindow -/
namespace Chowla02

/-- A budget for two columns, allowing a common loss C in each column.
Truncated subtraction also permits a shorter first column. -/
theorem basis_column_budget {a v r C l k' : ℕ}
    (hb : 6*v + 2*C + 200*r ≤ a) (hs : l+k' = a+1) (hl : l ≤ k') :
    3*v + 100*r ≤ k'+1-C ∧ 6*v + 200*r ≤ (l+1-C)+(k'+1-C) := by
  omega

namespace Window

variable {n d e r k g l k' : ℕ}

def boundDelta (n d e r k : ℕ) : ℕ :=
  (n-d-e) - resLength r (m n d e r) k + 1

def boundCost (n d e r k g : ℕ) : ℕ :=
  boundDelta n d e r k + 2*(r+e+3*g)

theorem boundWindow_delta (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    boundDelta n d e r k ≤ 18*k+4 ∧ boundDelta n d e r k ≤ r := by
  have hm := H.rounding.2.2.1
  unfold boundDelta resLength
  omega

/-- The window allows even a loss of 30r top coefficients per column. -/
theorem boundWindow_thirty (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*(30*r+2*(r+e+3*g)) + 200*r ≤ a n d e r := by
  have hb := H.budget
  rw [min_eq_right he] at hb
  unfold a s m v Δ
  omega

theorem boundWindow_budget (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*boundCost n d e r k g + 200*r ≤ a n d e r := by
  have hδ := (H.boundWindow_delta hr hk).2
  have hb := H.boundWindow_thirty he hr hk hq
  unfold boundCost
  omega

theorem boundWindow_columns (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) (hs : l+k' = a n d e r+1) (hl : l ≤ k') :
    3*v d e r+100*r ≤ k'+1-boundCost n d e r k g ∧
    6*v d e r+200*r ≤ (l+1-boundCost n d e r k g)+(k'+1-boundCost n d e r k g) :=
  basis_column_budget (H.boundWindow_budget he hr hk hq) hs hl

end Window
end Chowla02

/- BoundColumns -/
namespace Chowla02
open Polynomial

variable {E E' F F' c d Y R H Z Z' : R3} {l k a δ n j N : ℕ}

theorem boundHeight_denom (hZ : Z.natDegree = a) (hZ' : Z'.natDegree = a)
    (hd : (Z-Z').natDegree + δ ≤ a)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) :
    ((Z*Y)^2*R - (Z'*Y)^2*R).natDegree + δ ≤ n := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  have h₁ := natDegree_mul_le_of_le hZ.le (le_refl Y.natDegree)
  have h₂ := natDegree_mul_le_of_le hZ'.le (le_refl Y.natDegree)
  have h₃ := natDegree_mul_le_of_le (le_refl (Z-Z').natDegree) (le_refl Y.natDegree)
  have h₄ := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_add_le_of_le h₁ h₂) h₃)
    (le_refl R.natDegree)
  omega

theorem boundHeight_part {G G' : R3} {m : ℕ}
    (h : (G-G').degree < ↑(m+1-δ)) :
    G-G' = 0 ∨ (G-G').natDegree + δ ≤ m := by
  by_cases he : G-G' = 0
  · exact Or.inl he
  have := (natDegree_lt_iff_degree_lt he).mpr h
  exact Or.inr (by omega)

theorem boundary_columns (hY : Y.Monic) (hR : R.Monic)
    (hz : (W E F).Monic) (hz' : (W E' F').Monic)
    (hl : (W E F).natDegree = a) (hl' : (W E' F').natDegree = a)
    (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : (E-E').degree < ↑(l+1-δ)) (hDF : (F-F').degree < ↑(k+1-δ))
    (hmE : H^2 ∣ E-E') (hmF : H^2 ∣ F-F')
    (ha : a+1 = l+k) (hδ : δ ≤ a) (hN : N < δ+j)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) (hs : δ+j < n)
    (hc : c = 0 ∨ 3*c.natDegree+l+j < n) (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    BoundaryEq H ((W E F*Y)^2*R) ((W E' F'*Y)^2*R)
      (c^3*E+d^3*F) (c^3*E'+d^3*F') n j N := by
  have h₁ := boundHeight_part hDE
  have h₂ := boundHeight_part hDF
  have hw := boundHeight_W hE hF hE' hF' h₁ h₂ ha hδ
  have hD := boundHeight_denom hl hl' hw hn
  obtain ⟨hV,hv,hv'⟩ := boundHeight_cube hE hF hE' hF' h₁ h₂ hs hc hd
  refine ⟨?_,?_,boundJet_value_sq hmE hmF c d,boundJet_denom hmE hmF Y R,
    by omega,by omega,hv,hv'⟩
  · rw [natDegree_mul ((hz.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz.ne_zero hY.ne_zero, hl, hn]
  · rw [natDegree_mul ((hz'.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz'.ne_zero hY.ne_zero, hl', hn]

end Chowla02

/- BoundAverage -/
namespace Chowla02
open Finset Polynomial

theorem bound_average_shift {G T : Type*} [AddCommGroup G] [Fintype G]
    [Fintype T] [Nonempty T] (f : G → ℂ) (shift : T → G) (C : ℝ)
    (h : ∀ x : G, ‖∑ t : T, f (x + shift t)‖ ≤ Fintype.card T * C) :
    ‖∑ x : G, f x‖ ≤ Fintype.card G * C := by
  have hT : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have he : (∑ x : G, ∑ t : T, f (x + shift t)) =
      (Fintype.card T : ℂ) * ∑ x : G, f x := by
    rw [sum_comm]
    have htr (t : T) : (∑ x : G, f (x + shift t)) = ∑ x : G, f x :=
      Equiv.sum_comp (Equiv.addRight (shift t)) f
    simp only [htr, sum_const, card_univ, nsmul_eq_mul]
  have hu := (norm_sum_le univ (fun x : G => ∑ t : T, f (x + shift t))).trans
    (sum_le_sum (fun x _ => h x))
  rw [he, norm_mul, Complex.norm_natCast, sum_const, card_univ, nsmul_eq_mul,
    mul_left_comm (Fintype.card G : ℝ)] at hu
  exact le_of_mul_le_mul_left hu hT

noncomputable def boundShift {R : R3} (hr : R ≠ 0) (m δ : ℕ)
    (t : V3 (m-δ-R.natDegree)) : V3 m :=
  ⟨R*t.val, mem_degreeLT.mpr ((boundFiber_mul hr m δ t).trans_le
    (Nat.cast_le.mpr (Nat.sub_le m δ)))⟩

/-- Average over an affine box inside each original column. The outer
estimate pays only the bound on a normalized inner average. -/
theorem bound_average_columns {R : R3} (hr : R ≠ 0) (m k δ : ℕ)
    [Fintype (V3 m)] [Fintype (V3 k)]
    [Fintype (V3 (m-δ-R.natDegree))] [Fintype (V3 (k-δ-R.natDegree))]
    (f : R3 → R3 → ℂ) (C : ℝ)
    (h : ∀ (x : V3 m) (y : V3 k),
      ‖∑ a ∈ boundFiber R m δ x.val, ∑ b ∈ boundFiber R k δ y.val, f a b‖ ≤
        (3:ℝ)^((m-δ-R.natDegree)+(k-δ-R.natDegree))*C) :
    ‖∑ x : V3 m, ∑ y : V3 k, f x.val y.val‖ ≤ (3:ℝ)^(m+k)*C := by
  let T := V3 (m-δ-R.natDegree) × V3 (k-δ-R.natDegree)
  have hu := bound_average_shift
    (fun x : V3 m × V3 k => f x.1.val x.2.val)
    (fun t : T => (boundShift hr m δ t.1, boundShift hr k δ t.2)) C
  have hinner (x : V3 m × V3 k) := h x.1 x.2
  simp only [T, Fintype.sum_prod_type, Fintype.card_prod, degreeLT_card_three,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hu
  apply hu
  intro x
  have hs := hinner x
  simp_rw [boundFiber_sum hr] at hs
  exact hs

end Chowla02

/- Local source credit: Chowla02, Task02Boundary.lean. The proof text is included here. -/
