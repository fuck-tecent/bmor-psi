import Conjectures.PlanarJacobian.DegreeWindowReduction
import Conjectures.PlanarJacobian.QuadraticComponent
import Conjectures.PlanarJacobian.DegreeLoweringShear

noncomputable section
namespace BlueWindowClass

open MvPolynomial DegreeWindow

variable {k : Type*} [Field k]

structure StandardPQ (P Q : MvPolynomial (Fin 2) k) (p q a b : ℕ) : Prop where
  p_ge : 2 ≤ p
  pq_lt : p < q
  coprime : Nat.Coprime p q
  positive : 0 < a
  order : a < b
  jacobian : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q)
  bad : ¬ DegreeWindow.invertiblePair P Q
  left : ∀ e ∈ P.support, e 0 ≤ p * a ∧ e 1 ≤ p * b
  right : ∀ e ∈ Q.support, e 0 ≤ q * a ∧ e 1 ≤ q * b
  leftTop : ∃ e ∈ P.support, e 0 = p * a ∧ e 1 = p * b
  rightTop : ∃ e ∈ Q.support, e 0 = q * a ∧ e 1 = q * b
  vertical : ∀ e ∈ P.support, e 0 = p * a → e 0 < e 1

theorem StandardPQ.toStandard {P Q : MvPolynomial (Fin 2) k} {a b : ℕ}
    (s : StandardPQ P Q 2 3 a b) : DegreeWindow.Standard P Q a b where
  positive := s.positive
  order := s.order
  jacobian := s.jacobian
  bad := s.bad
  left := s.left
  right := s.right
  leftTop := s.leftTop
  rightTop := s.rightTop
  vertical := s.vertical

private theorem box_scale_pq {u v w z r s p q g : ℕ}
    (hp : 0 < p) (hcop : Nat.Coprime p q) (hg : 0 < g)
    (par : u * z = v * w) (dp : u * r + v * s = p * g) (dq : w * r + z * s = q * g) :
    ∃ a b : ℕ, u = p * a ∧ v = p * b ∧ w = q * a ∧ z = q * b ∧ a * r + b * s = g := by
  have hx : u * (q * g) = w * (p * g) := by
    calc
      u * (q * g) = u * (w * r + z * s) := by rw [dq]
      _ = w * (u * r + v * s) := by rw [Nat.mul_add, ← Nat.mul_assoc u z, par]; ring
      _ = w * (p * g) := by rw [dp]
  have hy : v * (q * g) = z * (p * g) := by
    calc
      v * (q * g) = v * (w * r + z * s) := by rw [dq]
      _ = z * (u * r + v * s) := by rw [Nat.mul_add, ← Nat.mul_assoc v w, ← par]; ring
      _ = z * (p * g) := by rw [dp]
  have huw : u * q = w * p := Nat.eq_of_mul_eq_mul_right hg (by linear_combination hx)
  have hvz : v * q = z * p := Nat.eq_of_mul_eq_mul_right hg (by linear_combination hy)
  have hpu : p ∣ u := hcop.dvd_of_dvd_mul_right ⟨w, by rw [huw, Nat.mul_comm]⟩
  have hpv : p ∣ v := hcop.dvd_of_dvd_mul_right ⟨z, by rw [hvz, Nat.mul_comm]⟩
  obtain ⟨a, ha⟩ := hpu
  obtain ⟨b, hb⟩ := hpv
  have hw : w = q * a := Nat.eq_of_mul_eq_mul_right hp (by rw [← huw, ha]; ring)
  have hz : z = q * b := Nat.eq_of_mul_eq_mul_right hp (by rw [← hvz, hb]; ring)
  have hsum : a * r + b * s = g := Nat.eq_of_mul_eq_mul_left hp (by
    rw [← dp, ha, hb]; ring)
  exact ⟨a, b, ha, hb, hw, hz, hsum⟩

private theorem totalDegree_le_of_box {P : MvPolynomial (Fin 2) k} {u v : ℕ}
    (h : ∀ e ∈ P.support, e 0 ≤ u ∧ e 1 ≤ v) : P.totalDegree ≤ u + v := by
  classical
  rw [totalDegree]
  apply Finset.sup_le
  intro e he
  have hle := h e he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  omega

private theorem swap_bad {P Q : MvPolynomial (Fin 2) k}
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (hbad : ¬ DegreeWindow.invertiblePair P Q) :
    IsUnit (pderiv 0 Q * pderiv 1 P - pderiv 1 Q * pderiv 0 P) ∧
      ¬ DegreeWindow.invertiblePair Q P := by
  have hjeq : pderiv 0 Q * pderiv 1 P - pderiv 1 Q * pderiv 0 P =
      -(pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q) := by ring
  refine ⟨hjeq ▸ hJ.neg, ?_⟩
  rintro ⟨G, hL, hR⟩
  apply hbad
  let S : Fin 2 → MvPolynomial (Fin 2) k := ![X 1, X 0]
  have hS : (fun i => bind₁ (![P, Q] : Fin 2 → MvPolynomial (Fin 2) k) (S i)) = ![Q, P] := by
    funext i; fin_cases i <;> simp [S]
  refine ⟨fun i => bind₁ S (G i), ?_, ?_⟩
  · funext i
    change bind₁ _ (bind₁ S (G i)) = X i
    rw [bind₁_bind₁, hS]
    exact congrFun hL i
  · have h0 : bind₁ G Q = X 0 := congrFun hR 0
    have h1 : bind₁ G P = X 1 := congrFun hR 1
    funext i
    change bind₁ (fun j => bind₁ S (G j)) (![P, Q] i) = X i
    rw [← bind₁_bind₁]
    fin_cases i <;> simp [S, h0, h1]

theorem exists_standardPQ_below_125 [CharZero k] [IsAlgClosed k]
    {U₀ V₀ : MvPolynomial (Fin 2) k}
    (hJ₀ : IsUnit (pderiv 0 U₀ * pderiv 1 V₀ - pderiv 1 U₀ * pderiv 0 V₀))
    (hmax₀ : max U₀.totalDegree V₀.totalDegree < 125)
    (hbad₀ : ¬ DegreeWindow.invertiblePair U₀ V₀) :
    ∃ (P Q : MvPolynomial (Fin 2) k) (p q a b : ℕ),
      StandardPQ P Q p q a b ∧ q * (a + b) < 125 := by
  classical
  let BadW : MvPolynomial (Fin 2) k → MvPolynomial (Fin 2) k → Prop := fun U V =>
    IsUnit (pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V) ∧
    max U.totalDegree V.totalDegree < 125 ∧
    ¬ DegreeWindow.invertiblePair U V
  let pred : ℕ → Prop := fun n => ∃ U V, BadW U V ∧ U.totalDegree + V.totalDegree = n
  have hex : ∃ n, pred n := ⟨_, U₀, V₀, ⟨hJ₀, hmax₀, hbad₀⟩, rfl⟩
  obtain ⟨U₁, V₁, hb₁, hmin₁⟩ := Nat.find_spec hex
  have hord : ∃ U V, BadW U V ∧ U.totalDegree ≤ V.totalDegree ∧
      U.totalDegree + V.totalDegree = Nat.find hex := by
    by_cases h : U₁.totalDegree ≤ V₁.totalDegree
    · exact ⟨U₁, V₁, hb₁, h, hmin₁⟩
    · have hsw := swap_bad hb₁.1 hb₁.2.2
      exact ⟨V₁, U₁, ⟨hsw.1, by rw [max_comm]; exact hb₁.2.1, hsw.2⟩, by omega, by omega⟩
  obtain ⟨U, V, hbad, hle, hsum_min⟩ := hord
  have hmin : ∀ A B, BadW A B → U.totalDegree + V.totalDegree ≤ A.totalDegree + B.totalDegree := by
    intro A B hAB
    rw [hsum_min]
    exact Nat.find_min' hex ⟨A, B, hAB, rfl⟩
  have hU3 : 3 ≤ U.totalDegree := by
    by_contra! hlt
    exact hbad.2.2 (Conjectures.PlanarJacobian.QuadraticComponent k U V (by omega) hbad.1)
  have hndvd : ¬ U.totalDegree ∣ V.totalDegree := by
    intro hdvd
    obtain ⟨c, _, hdeg', hJ', hinv'⟩ :=
      Conjectures.PlanarJacobian.DegreeLoweringShear k U V (by omega) hle (by omega) hdvd hbad.1
    let V' := V - C c * U ^ (V.totalDegree / U.totalDegree)
    have hmax' : max U.totalDegree V'.totalDegree < 125 := by
      have := hbad.2.1
      have : V'.totalDegree < V.totalDegree := hdeg'
      omega
    have hbad' : BadW U V' := ⟨by dsimp only at hJ'; exact hJ'.symm ▸ hbad.1, hmax', fun h => hbad.2.2 (hinv'.mp h)⟩
    have hm := hmin U V' hbad'
    have : V'.totalDegree < V.totalDegree := hdeg'
    omega
  have hlt : U.totalDegree < V.totalDegree := by
    by_contra! hge
    have heq : U.totalDegree = V.totalDegree := le_antisymm hle hge
    exact hndvd (heq ▸ dvd_refl _)
  let g := Nat.gcd U.totalDegree V.totalDegree
  let p := U.totalDegree / g
  let q := V.totalDegree / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hUeq : U.totalDegree = p * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hVeq : V.totalDegree = q * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hp_ge : 2 ≤ p := by
    by_contra! hp1
    have hp_pos : 0 < p := Nat.div_pos (Nat.gcd_le_left _ (by omega)) hg_pos
    have hp_eq : p = 1 := by omega
    rw [hp_eq, one_mul] at hUeq
    exact hndvd ⟨q, by rw [hVeq, hUeq, mul_comm]⟩
  have hpq : p < q := by
    by_contra! hqp
    have : q * g ≤ p * g := Nat.mul_le_mul_right g hqp
    rw [← hUeq, ← hVeq] at this
    omega
  obtain ⟨G, F, gmut, mpair, _⟩ := DegreeWindow.minimal_representative hbad.1 hbad.2.2
  obtain ⟨H, J, u, v, hmut, hdegP, _, tpair, huv, hsum_uv, hsole, hvert⟩ := mpair.total_corner
  have peak : DegreeWindow.Peak (bind₁ H (bind₁ G U)) u v :=
    ⟨hdegP.trans hsum_uv.symm, hvert, by rw [hdegP]; exact hsole⟩
  obtain ⟨pbox, hu_pos, _⟩ := peak.box tpair
  obtain ⟨w, z, qpeak⟩ := tpair.second_peak peak (by rw [peak.degree]; omega)
  obtain ⟨qbox, hw_pos, _⟩ := qpeak.box tpair.swap
  have par := pbox.parallel qbox hu_pos hw_pos tpair.jacobian
  let mcomp := hmut.comp gmut
  let Finv : Fin 2 → MvPolynomial (Fin 2) k := fun i => bind₁ F (J i)
  have hF0 : 0 < (Finv 0).totalDegree := mcomp.inverse_positive 0
  have hF1 : 0 < (Finv 1).totalDegree := mcomp.inverse_positive 1
  have hFP : bind₁ Finv (bind₁ H (bind₁ G U)) = U := by
    dsimp only [Finv]
    rw [← bind₁_bind₁, hmut.symm.restore, gmut.symm.restore]
  have hFQ : bind₁ Finv (bind₁ H (bind₁ G V)) = V := by
    dsimp only [Finv]
    rw [← bind₁_bind₁, hmut.symm.restore, gmut.symm.restore]
  have hdp : u * (Finv 0).totalDegree + v * (Finv 1).totalDegree = p * g := by
    rw [← rectangle_degree _ u v pbox.bound pbox.corner Finv hF0 hF1, hFP, hUeq]
  have hdq : w * (Finv 0).totalDegree + z * (Finv 1).totalDegree = q * g := by
    rw [← rectangle_degree _ w z qbox.bound qbox.corner Finv hF0 hF1, hFQ, hVeq]
  obtain ⟨a, b, rfl, rfl, rfl, rfl, hab_sum⟩ :=
    box_scale_pq (by omega) hcop hg_pos par hdp hdq
  obtain ⟨horder_uv, x0, hlarge⟩ := pbox.large_column_root hu_pos huv tpair.jacobian
  have htr := translateY_mutual x0
  let P := bind₁ (translateY x0) (bind₁ H (bind₁ G U))
  let Q := bind₁ (translateY x0) (bind₁ H (bind₁ G V))
  have pbox' := pbox.translate x0
  have qbox' := qbox.translate x0
  have ha_pos : 0 < a := by
    by_contra! ha0
    have : a = 0 := by omega
    rw [this, mul_zero] at hu_pos; omega
  have hab : a < b := Nat.lt_of_mul_lt_mul_left horder_uv
  have hstd : StandardPQ P Q p q a b :=
    ⟨hp_ge, hpq, hcop, ha_pos, hab,
      unit_after_substitution htr.1 tpair.jacobian,
      htr.bad tpair.bad,
      pbox'.bound, qbox'.bound, pbox'.corner, qbox'.corner,
      translateY_vertical hlarge⟩
  have hab_le_g : a + b ≤ g := by
    have h1 : a ≤ a * (Finv 0).totalDegree := Nat.le_mul_of_pos_right a hF0
    have h2 : b ≤ b * (Finv 1).totalDegree := Nat.le_mul_of_pos_right b hF1
    omega
  have hP_le : P.totalDegree ≤ p * (a + b) := by
    simpa [Nat.mul_add] using totalDegree_le_of_box pbox'.bound
  have hQ_le : Q.totalDegree ≤ q * (a + b) := by
    simpa [Nat.mul_add] using totalDegree_le_of_box qbox'.bound
  have hqab_lt : q * (a + b) < 125 := by
    have h1 : q * (a + b) ≤ q * g := Nat.mul_le_mul_left q hab_le_g
    have h2 : V.totalDegree < 125 := lt_of_le_of_lt (le_max_right _ _) hbad.2.1
    omega
  exact ⟨P, Q, p, q, a, b, hstd, hqab_lt⟩

end BlueWindowClass
