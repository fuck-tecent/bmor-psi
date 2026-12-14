import Conjectures.Goldbach.FctCube15.CDPadic

namespace FctCube15.CD

open Polynomial

noncomputable section

private theorem primScale (s : Finset ℚ[X]) (hn : ∃ p ∈ s, p ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (∀ p ∈ s, PD 0 (C a * p)) ∧ ∃ p ∈ s, ¬ PD 1 (C a * p) := by
  let t := s.biUnion (fun p => p.support.image p.coeff)
  have inT (p : ℚ[X]) (hp : p ∈ s) (k : ℕ) (hk : p.coeff k ≠ 0) : p.coeff k ∈ t :=
    Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨k,mem_support_iff.mpr hk,rfl⟩⟩
  have ht : t.Nonempty := by
    obtain ⟨p,hp,hp'⟩ := hn
    exact ⟨_, inT p hp p.natDegree (leadingCoeff_ne_zero.mpr hp')⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image t (padicValRat 2) ht
  obtain ⟨p,hp,hz'⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hz'
  have z0 : z ≠ 0 := hj' ▸ mem_support_iff.mp hj
  refine ⟨z⁻¹, inv_ne_zero z0, ?_, p, hp, ?_⟩
  · intro q hq k
    rw [coeff_C_mul]
    by_cases hk : q.coeff k = 0
    · rw [hk,mul_zero]; exact Div2.zero _
    right
    rw [padicValRat.mul (inv_ne_zero z0) hk, padicValRat.inv]
    have := hmin _ (inT q hq k hk)
    omega
  · intro h
    have := h j
    rw [coeff_C_mul,hj',inv_mul_cancel₀ z0] at this
    simp [Div2] at this

private theorem quotientIntegral {U Q : ℚ[X]} (hu : PD 1 (U-X^2)) (h : PD 0 (U*Q)) :
    PD 0 Q := by
  by_cases hq : Q = 0
  · rw [hq]; exact PD.zero _
  obtain ⟨a,ha,ho,p,hp,hp'⟩ := primScale {Q} ⟨Q,by simp,hq⟩
  have ho' := ho Q (by simp)
  rw [Finset.mem_singleton.mp hp] at hp'
  by_cases h0 : Div2 0 a⁻¹
  · simpa [← mul_assoc, ← map_mul, ha] using (PD.const h0).left ho'
  exfalso
  have h1 : Div2 1 a := by
    right
    simp [Div2, ha, padicValRat.inv] at h0
    omega
  have h2 : PD 1 (X^2*(C a * Q)) := by
    rw [show X^2*(C a * Q) = C a * (U*Q) - (U-X^2)*(C a*Q) by ring]
    exact ((PD.const h1).left h).sub (hu.left ho')
  apply hp'
  intro i
  simpa only [coeff_X_pow_mul] using h2 (i+2)

private structure Data (U V L G H : ℚ[X]) : Prop where
  ld : L.natDegree ≤ 3
  gd : G.natDegree ≤ 1
  hd : H.natDegree ≤ 2
  atZero : L.coeff 0 = 125 * G.coeff 0
  atU : U ∣ L + V*G
  eqn : L^2 - A*L*G - X^5*G^2 = -X*U*H^2

private theorem Data.scale {U V L G H : ℚ[X]} (h : Data U V L G H)
    {a : ℚ} (ha : a ≠ 0) : Data U V (C a*L) (C a*G) (C a*H) := by
  refine ⟨by rw [natDegree_C_mul ha]; exact h.ld, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul ha]; exact h.gd
  · rw [natDegree_C_mul ha]; exact h.hd
  · rw [coeff_C_mul, coeff_C_mul, h.atZero]; ring
  · rw [show C a*L + V*(C a*G) = C a * (L + V*G) by ring]
    exact dvd_mul_of_dvd_right h.atU _
  · linear_combination (C a)^2 * h.eqn

private theorem scaled {U V : ℚ[X]} (h : PolyHalf U V) :
    ∃ L G H, Data U V L G H ∧ PD 0 L ∧ PD 0 G ∧ PD 0 H ∧
      ¬ (PD 1 L ∧ PD 1 G ∧ PD 1 H) := by
  obtain ⟨L,G,H,hn,hl,hg,hh,h₀,h₁,h₂⟩ := h
  have he : ∃ p ∈ ({L,G,H} : Finset ℚ[X]), p ≠ 0 := by
    rcases hn with he|he|he
    · exact ⟨L,by simp,he⟩
    · exact ⟨G,by simp,he⟩
    · exact ⟨H,by simp,he⟩
  obtain ⟨a,ha,ho,p,hp,hp'⟩ := primScale _ he
  have hd : Data U V L G H := ⟨hl,hg,hh,h₀,h₁,h₂⟩
  refine ⟨_,_,_,hd.scale ha,ho L (by simp),ho G (by simp),ho H (by simp),?_⟩
  rintro ⟨hL,hG,hH⟩
  apply hp'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> assumption


private theorem pdA : PD 1 (A-1) := by
  have ev (n : ℕ) : PD 1 (C (2*(n:ℚ))) := PD.const (Div2.two.left (Div2.nat n))
  have e : A-1 = C (2*(62:ℚ)) + C (2*(25:ℚ))*X + C (2*(5:ℚ))*X^2 := by
    unfold A; norm_num [map_ofNat]; ring
  rw [e]
  exact ((ev 62).add ((ev 25).left PD.var)).add ((ev 5).left (PD.xp 2))

private theorem squareEven {x : ℚ} (h : Div2 1 (x*x)) : Div2 1 x := by
  by_cases h0 : x = 0
  · exact .inl h0
  right
  have hx := Or.resolve_left h (mul_ne_zero h0 h0)
  rw [padicValRat.mul h0 h0] at hx
  omega

private theorem firstSq {P : ℚ[X]} (hp : PD 0 P) : Div2 1 ((P^2).coeff 1) := by
  rw [show (P^2).coeff 1 = 2*P.coeff 0*P.coeff 1 by
    norm_num [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]; ring]
  exact (Div2.two.left (hp _)).left (hp _)

private theorem thirdSq {P : ℚ[X]} (hp : PD 0 P) : Div2 1 ((P^2).coeff 3) := by
  rw [show (P^2).coeff 3 = 2*(P.coeff 0*P.coeff 3 + P.coeff 1*P.coeff 2) by
    norm_num [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]; ring]
  exact Div2.two.left (((hp _).left (hp _)).add ((hp _).left (hp _)))

private theorem allL {U V L G H : ℚ[X]} (hu : Good U V) (h : Data U V L G H)
    (hl : PD 0 L) (hg : PD 0 G) (hh : PD 0 H) : PD 1 L := by
  have hL := h.ld
  have hG := h.gd
  have hH := h.hd
  have ev : PD 1 (L^2-L*G-X^5*G^2+X^3*H^2) := by
    rw [show L^2-L*G-X^5*G^2+X^3*H^2 =
        (A-1)*L*G - (U-X^2)*X*H^2 by linear_combination h.eqn]
    exact ((pdA.left hl).left hg).sub ((hu.2.2.1.left PD.var).left (by rw [sq]; exact hh.left hh))
  have h3 : Div2 1 (L.coeff 3) := by
    apply squareEven
    have e := ev 6
    rw [coeff_add,coeff_sub,coeff_sub,
        coeff_eq_zero_of_natDegree_lt (show (L*G).natDegree < 6 by compute_degree!; omega),
        sub_zero, coeff_X_pow_mul', coeff_X_pow_mul',
        show (L^2).coeff 6 = L.coeff 3 ^ 2 from coeff_pow_of_natDegree_le hL] at e
    norm_num at e
    simpa [sq] using (e.sub (thirdSq hh)).add (firstSq hg)
  have h2 : Div2 1 (L.coeff 2) := by
    apply squareEven
    have e := ev 4
    rw [coeff_add,coeff_sub,coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul'] at e
    norm_num at e
    have eg : (L*G).coeff 4 = L.coeff 3*G.coeff 1 := by
      norm_num [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (show L.natDegree < 4 by omega),
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < 2 by omega),
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < 3 by omega),
        coeff_eq_zero_of_natDegree_lt (show G.natDegree < 4 by omega)]
    have el : (L^2).coeff 4 = L.coeff 2*L.coeff 2 + 2*L.coeff 1*L.coeff 3 := by
      norm_num [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, coeff_eq_zero_of_natDegree_lt (show L.natDegree < 4 by omega)]
      ring
    rw [eg,el] at e
    simpa using ((e.sub (firstSq hh)).add (h3.left (hg 1))).sub
      ((Div2.two.left (hl 1)).left (hl 3))
  obtain ⟨q,eq⟩ := h.atU
  have hq := quotientIntegral hu.2.2.1 (show PD 0 (U*q) by rw [← eq]; exact hl.add (hu.2.2.2.integral.left hg))
  have hlow : PD 1 (L-X^2*q) := by
    rw [show L-X^2*q = (U-X^2)*q - V*G by linear_combination eq]
    exact (hu.2.2.1.left hq).sub (hu.2.2.2.left hg)
  intro i
  by_cases hi : 3 < i
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < i)]
    exact Div2.zero _
  by_cases hi' : 2 ≤ i
  · rcases (show i=2 ∨ i=3 by omega) with rfl|rfl <;> assumption
  simpa [coeff_X_pow_mul',hi'] using hlow i


private theorem topCoeffs {U V L G H : ℚ[X]} (hu : Good U V) (h : Data U V L G H) :
    H.coeff 2 = G.coeff 1 ∨ H.coeff 2 = - G.coeff 1 := by
  have hud : (U-X^2).natDegree ≤ 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub, coeff_X_pow]
    by_cases he : i=2
    · subst i
      simpa [hu.2.1] using sub_eq_zero.mpr hu.1.coeff_natDegree
    rw [ite_eq_right he,coeff_eq_zero_of_natDegree_lt (by rw [hu.2.1]; omega : U.natDegree < i),sub_zero]
  have ha : A.natDegree ≤ 2 := by unfold A; compute_degree!
  have hl := h.ld
  have hg := h.gd
  have hh := h.hd
  have hz : (X*(U-X^2)*H^2 + L^2-A*L*G).natDegree < 7 := by
    generalize U-X^2 = q at hud ⊢
    compute_degree!
    omega
  have he : X^5*G^2-X^3*H^2 = X*(U-X^2)*H^2 + L^2-A*L*G := by
    linear_combination -h.eqn
  have h7 := congrArg (fun p : ℚ[X] => p.coeff 7) he
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hz, coeff_X_pow_mul', coeff_X_pow_mul'] at h7
  norm_num at h7
  have h1 : (G^2).coeff 2 = G.coeff 1 ^ 2 := coeff_pow_of_natDegree_le hg
  have h2 : (H^2).coeff 4 = H.coeff 2 ^ 2 := coeff_pow_of_natDegree_le hh
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  linarith

private theorem lowerCoeffs {U V L G H : ℚ[X]} (hu : Good U V) (h : Data U V L G H)
    (hl : PD 1 L) (hg : PD 0 G) (hh : PD 0 H) :
    Div2 1 (G.coeff 0) ∧ Div2 1 (H.coeff 0) ∧ Div2 1 (H.coeff 1) := by
  have a : PD 0 A := by simpa using pdA.integral.add PD.one
  have eg : Div2 1 (G.coeff 0) := by
    have hl' := hl 0
    rw [h.atZero] at hl'
    have h124 : Div2 1 124 := by convert Div2.two.left (Div2.nat 62) using 1; norm_num
    convert hl'.sub (h124.left (hg 0)) using 1
    ring
  have ev : PD 1 (X^3*H^2-X^5*G^2) := by
    rw [show X^3*H^2-X^5*G^2 = A*L*G-L*L - (U-X^2)*X*(H*H) by
      linear_combination h.eqn]
    exact (((a.right hl).left hg).sub (hl.left hl.integral)).sub
      ((hu.2.2.1.left PD.var).left (hh.left hh))
  have h0 : Div2 1 (H.coeff 0) := by
    apply squareEven
    simpa [coeff_X_pow_mul',sq,coeff_zero_eq_eval_zero] using ev 3
  refine ⟨eg,h0,?_⟩
  apply squareEven
  have e := ev 5
  rw [coeff_sub,coeff_X_pow_mul',coeff_X_pow_mul'] at e
  norm_num [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at e
  convert ((e.add (eg.left (hg 0))).sub (h0.left (hh 2))).sub ((hh 2).right h0) using 1
  ring

private theorem normalizeLeading {U V L G H : ℚ[X]} (hu : Good U V) (h : Data U V L G H)
    (hl : PD 1 L) (hg : PD 0 G) (hh : PD 0 H) (hn : ¬ (PD 1 L ∧ PD 1 G ∧ PD 1 H)) :
    G.coeff 1 ≠ 0 ∧ Div2 0 (G.coeff 1)⁻¹ := by
  obtain ⟨eg,e0,e1⟩ := lowerCoeffs hu h hl hg hh
  have he : ¬ Div2 1 (G.coeff 1) := by
    intro e
    have h2 : Div2 1 (H.coeff 2) := by
      rcases topCoeffs hu h with eq|eq
      · rw [eq]; exact e
      · rw [eq]; exact e.neg
    apply hn
    refine ⟨hl,?_,?_⟩
    · intro i
      by_cases h' : i ≤ 1
      · interval_cases i <;> assumption
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.gd (by omega))]
      exact Div2.zero _
    · intro i
      by_cases h' : i ≤ 2
      · interval_cases i <;> assumption
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.hd (by omega))]
      exact Div2.zero _
  refine ⟨fun e => he (.inl e), .inr ?_⟩
  rw [padicValRat.inv]
  simp [Div2] at he
  omega


private theorem stepOfTop {U V L G H : ℚ[X]} (hu : Good U V) (h : Data U V L G H)
    (hl : PD 1 L) (hg : PD 0 G) (hh : PD 0 H)
    (h1 : G.coeff 1=1) (h2 : H.coeff 2=1) :
    ∃ L G H D, Step U L G H D := by
  obtain ⟨eg,e0,e1⟩ := lowerCoeffs hu h hl hg hh
  have pg : PD 1 (G-X) := by
    intro i
    rw [coeff_sub, coeff_X]
    by_cases hi : i ≤ 1
    · interval_cases i
      · simpa using eg
      · simp [h1]; exact Div2.zero _
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.gd (by omega))]
    simp [show 1 ≠ i by omega,Div2]
  have ph : PD 1 (H-X^2) := by
    intro i
    rw [coeff_sub, coeff_X_pow]
    by_cases hi : i ≤ 2
    · interval_cases i
      · simpa using e0
      · simpa using e1
      · simp [h2]; exact Div2.zero _
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.hd (by omega))]
    simp [show i ≠ 2 by omega,Div2]
  have hx : X ∣ (A*G-L) := by
    rw [X_dvd_iff,coeff_sub,h.atZero,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    simp [A]
  obtain ⟨D,hd⟩ := hx
  have dd : D.natDegree ≤ 2 := by
    by_cases hD : D = 0
    · simp [hD]
    have ha : A.natDegree ≤ 2 := by unfold A; compute_degree!
    have hl' := h.ld
    have hg' := h.gd
    have hn : (A*G-L).natDegree ≤ 3 := by compute_degree!; omega
    rw [hd,natDegree_X_mul hD] at hn
    omega
  have pd : PD 1 (D-1) := by
    have h' : PD 1 (X*(D-1)) := by
      rw [show X*(D-1) = (A-1)*G+(G-X)-L by linear_combination -hd]
      exact ((pdA.left hg).add pg).sub hl
    intro k
    simpa only [coeff_X_mul] using h' (k+1)
  refine ⟨L,G,H,D,monic_of_natDegree_le_of_coeff_eq_one 2 h.hd h2,
    natDegree_eq_of_le_of_coeff_ne_zero h.hd (by rw [h2]; exact one_ne_zero),
    ph,h.ld,hl,h.gd,pg,h1,h.atZero,dd,pd,hd.symm,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  linear_combination h.eqn + L * hd

theorem normalize {U V : ℚ[X]} (hu : Good U V) (hp : PolyHalf U V) :
    ∃ L G H D, Step U L G H D := by
  obtain ⟨L,G,H,h,hL,hG,hH,hn⟩ := scaled hp
  have hl := allL hu h hL hG hH
  obtain ⟨ha,hi⟩ := normalizeLeading hu h hl hG hH hn
  have ht := h.scale (inv_ne_zero ha)
  have hl' := (PD.const hi).right hl
  have hg' := (PD.const hi).left hG
  have hh' := (PD.const hi).left hH
  have e : (C (G.coeff 1)⁻¹*G).coeff 1 = 1 := by rw [coeff_C_mul, inv_mul_cancel₀ ha]
  rcases topCoeffs hu ht with eq|eq
  · exact stepOfTop hu ht hl' hg' hh' e (eq.trans e)
  have h' : Data U V (C (G.coeff 1)⁻¹*L) (C (G.coeff 1)⁻¹*G) (-(C (G.coeff 1)⁻¹*H)) :=
    ⟨ht.ld,ht.gd,by rw [natDegree_neg]; exact ht.hd,ht.atZero,ht.atU,by rw [neg_sq]; exact ht.eqn⟩
  exact stepOfTop hu h' hl' hg' hh'.neg e (by rw [coeff_neg,eq,e,neg_neg])

end
end FctCube15.CD
