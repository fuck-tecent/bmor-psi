import Mathlib

open MvPolynomial Finset

namespace SingleLine

variable {k : Type*} [Field k]

private theorem partial_degree (U : MvPolynomial (Fin 2) k) (i : Fin 2) :
    (pderiv i U).totalDegree ≤ U.totalDegree - 1 := by
  classical
  conv_lhs => rw [U.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  apply (totalDegree_monomial_le _ _).trans
  change (d - Finsupp.single i 1).degree ≤ _
  have hp : d.degree ≤ U.totalDegree := le_totalDegree hd
  have he : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  have hf := congrArg (Finsupp.degree (σ := Fin 2) (R := ℕ)) (tsub_add_cancel_of_le he)
  rw [map_add, Finsupp.degree_single] at hf
  omega

private noncomputable def br (U F : MvPolynomial (Fin 2) k) :=
  pderiv 0 U * pderiv 1 F - pderiv 1 U * pderiv 0 F

private theorem bracket_degree (U F : MvPolynomial (Fin 2) k) :
    (br U F).totalDegree ≤ (U.totalDegree-1) + (F.totalDegree-1) := by
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add
    (partial_degree U 0) (partial_degree F 1)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (partial_degree U 1) (partial_degree F 0)))

private theorem bracket_constant (U F : MvPolynomial (Fin 2) k) (h : F.totalDegree = 0) :
    br U F = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.mp h]
  simp [br]

private theorem scalar_degree (a : k) (F : MvPolynomial (Fin 2) k) :
    (C a * F).totalDegree ≤ F.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add])

private theorem step (L R F : MvPolynomial (Fin 2) k) (c : k) (i n : ℕ) :
    br (C c * L^(n+3) + R) (L^i * F) =
      L^(i+(n+2)) * (C (c*((n+3 : ℕ) : k)) * br L F) +
      L^i * br R F + L^(i-1) * (C (i:k) * (br R L * F)) := by
  have cm (a : k) (j : Fin 2) (G : MvPolynomial (Fin 2) k) :
      pderiv j (C a * G) = C a * pderiv j G := pderiv_C_mul
  rw [pow_add L i (n+2)]
  simp only [br, map_add, cm, pderiv_pow, pderiv_mul, map_mul, map_natCast,
    show n+3-1 = n+2 by omega]
  ring

private theorem iterate_add (P F G : MvPolynomial (Fin 2) k) (s : ℕ) :
    ((br P)^[s]) (F+G) = ((br P)^[s]) F + ((br P)^[s]) G := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ s F,
        Function.iterate_succ_apply' _ s G]
    unfold br
    rw [map_add, map_add]
    ring

private theorem iterate_zero (P : MvPolynomial (Fin 2) k) (s : ℕ) :
    ((br P)^[s]) 0 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [br]

private theorem sum_weight {F G : MvPolynomial (Fin 2) k} {a b : ℕ}
    (hF : a * F.totalDegree ≤ b) (hG : a * G.totalDegree ≤ b) :
    a * (F+G).totalDegree ≤ b := by
  apply (Nat.mul_le_mul_left _ (totalDegree_add _ _)).trans
  rcases le_total F.totalDegree G.totalDegree with h|h
  · rw [max_eq_right h]; exact hG
  · rw [max_eq_left h]; exact hF

-- Assign cost n+2 to a factor L and n+3 to an unrestricted linear factor.
-- The top homogeneous summand preserves L, so its extra powers are cheaper.
set_option maxHeartbeats 1200000 in
private theorem weighted (L R : MvPolynomial (Fin 2) k) (c : k) (n : ℕ)
    (hl : L.totalDegree ≤ 1) (hr : R.totalDegree < n+3) (s i : ℕ)
    (F : MvPolynomial (Fin 2) k) :
    (n+2) * (((br (C c * L^(n+3) + R))^[s]) (L^i * F)).totalDegree ≤
      (n+2)*i + (n+3)*F.totalDegree + s*(n^2+3*n+1) := by
  induction s generalizing i F with
  | zero =>
    change (n+2) * (L^i * F).totalDegree ≤ _
    have h0 : (L^i).totalDegree ≤ i := (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left i hl).trans_eq (mul_one i))
    apply (Nat.mul_le_mul_left _ ((totalDegree_mul _ _).trans
      (Nat.add_le_add_right h0 F.totalDegree))).trans
    nlinarith
  | succ s ih =>
    rw [Function.iterate_succ_apply, step, iterate_add, iterate_add]
    apply sum_weight
    · apply sum_weight
      · by_cases h : F.totalDegree = 0
        · rw [bracket_constant L F h, mul_zero, mul_zero, iterate_zero, totalDegree_zero,
            mul_zero]
          exact Nat.zero_le _
        have h1 := (scalar_degree (c*((n+3 : ℕ) : k)) (br L F)).trans
          (bracket_degree L F)
        have h2 : (C (c*((n+3 : ℕ) : k)) * br L F).totalDegree + 1 ≤ F.totalDegree := by
          omega
        apply (ih _ _).trans
        nlinarith only [Nat.mul_le_mul_left (n+3) h2]
      · have h1 : (br R F).totalDegree ≤ n + F.totalDegree := by
          by_cases h : F.totalDegree = 0
          · rw [bracket_constant R F h, totalDegree_zero]; exact Nat.zero_le _
          have ht := bracket_degree R F
          omega
        apply (ih _ _).trans
        nlinarith only [Nat.mul_le_mul_left (n+3) h1]
    · by_cases h : i = 0
      · rw [h, Nat.cast_zero, map_zero, zero_mul, mul_zero, iterate_zero, totalDegree_zero,
          mul_zero]
        exact Nat.zero_le _
      have h1 := (scalar_degree (i:k) (br R L * F)).trans (totalDegree_mul _ _)
      have h2 := bracket_degree R L
      have h3 : (C (i:k) * (br R L * F)).totalDegree ≤ n+1+F.totalDegree := by omega
      apply (ih _ _).trans
      nlinarith only [Nat.mul_le_mul_left (n+3) h3,
        congrArg (fun q : ℕ => (n+2)*q) (show i-1+1=i by omega)]

private theorem weight_x (m : ℕ) (P L R : MvPolynomial (Fin 2) k) (c : k)
    (hm : 3 ≤ m) (hl : L.totalDegree ≤ 1) (hr : R.totalDegree < m)
    (hp : P = C c * L^m + R) (s : ℕ) :
    (m-1) * (((br P)^[s]) (X 0)).totalDegree ≤ m + s*((m-1)*(m-2)-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  rw [hp]
  have he := weighted L R c n hl hr s 0 (X 0)
  rw [pow_zero, one_mul, totalDegree_X,mul_zero,zero_add,mul_one] at he
  have hk : (n+2)*(n+1)-1 = n^2+3*n+1 := Nat.sub_eq_of_eq_add (by ring)
  rw [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, hk]
  exact he

private theorem round_bound {m N S d : ℕ} (hm : 3 ≤ m) (hs : N ≤ S)
    (hd : (m-1)*d ≤ N*m + S*((m-1)*(m-2)-1)) :
    d ≤ N + S*(m-2) - ((S-N)+(m-2))/(m-1) := by
  have h1 : 1 ≤ (m-1)*(m-2) := Nat.mul_pos (show 0 < m-1 by omega) (show 0 < m-2 by omega)
  have he : (m-1)*d + (S-N) ≤ (m-1)*(N+S*(m-2)) := by
    nlinarith only [hd, Nat.sub_add_cancel hs, congrArg (fun a : ℕ => S*a)
        (Nat.sub_add_cancel h1), congrArg (fun a : ℕ => N*a) (show m-1+1=m by omega)]
  have ht : (m-1)*(d+((S-N)+(m-2))/(m-1)) < (m-1)*(N+S*(m-2)+1) := by
    nlinarith only [he, Nat.div_mul_le_self (S-N+(m-2)) (m-1), show m-2 < m-1 by omega]
  have hf := Nat.lt_of_mul_lt_mul_left ht
  omega

private theorem index_sum (m : ℕ) (σ : Equiv.Perm (Fin (m+1))) :
    (∑ i, ((σ i).val+i.val+1)) = (m+1)^2 := by
  have h (l : ℕ) : (∑ i : Fin l, i.val)*2+l = l^2 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      nlinarith
  rw [sum_add_distrib,sum_add_distrib, Equiv.sum_comp σ (fun i => i.val),
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul,mul_one,← two_mul,mul_comm 2]
  exact h _

private theorem det_degree (m : ℕ) (hm : 3 ≤ m)
    (W : Matrix (Fin (m+1)) (Fin (m+1)) (MvPolynomial (Fin 2) k))
    (h : ∀ i j, (m-1) * (W i j).totalDegree ≤
        m + (i.val+j.val+1)*((m-1)*(m-2)-1)) :
    W.det.totalDegree ≤ (m+1)+(m+1)^2*(m-2) - (m*(m+1)+(m-2))/(m-1) := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetProd _ _).trans
  have he := sum_le_sum (s := univ) (fun i _ => h (σ i) i)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← sum_mul, index_sum] at he
  have hz := round_bound hm (by nlinarith : m+1 ≤ (m+1)^2) he
  rw [show (m+1)^2-(m+1) = m*(m+1) from Nat.sub_eq_of_eq_add (by ring)] at hz
  exact hz

open scoped Classical in
private theorem grid (P : MvPolynomial (Fin 2) k) {B : ℕ} (hp : P ≠ 0)
    (hb : P.totalDegree ≤ B) (S : Finset k) (hs : B < S.card) :
    (S.card-B)*S.card ≤ ((S ×ˢ S).filter fun z : k × k => eval ![z.1,z.2] P ≠ 0).card := by
  classical
  let T := (Fintype.piFinset (fun _ : Fin 2 => S)).filter fun f => eval f P = 0
  have ht : ((S ×ˢ S).filter fun z : k × k => eval ![z.1,z.2] P = 0).card ≤ T.card := by
    apply card_le_card_of_injOn (fun z : k × k => ![z.1,z.2])
    · intro z hz
      obtain ⟨hm,he⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp hm
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,he⟩
      intro i
      fin_cases i
      · exact hu
      · exact hv
    · intro u _ v _ e
      exact Prod.ext (congrFun e 0) (congrFun e 1)
  have hpos : 0 < S.card := by omega
  have hq : 0 < (S.card : ℚ≥0) := by exact_mod_cast hpos
  have hi := (div_le_div_iff₀ (pow_pos hq 2) hq).mp (schwartz_zippel_totalDegree hp S)
  have hc : T.card * S.card ≤ P.totalDegree * S.card^2 := by exact_mod_cast hi
  rw [pow_two,← mul_assoc] at hc
  have hz := ht.trans ((Nat.le_of_mul_le_mul_right hc hpos).trans (Nat.mul_le_mul_right _ hb))
  have hu := card_filter_add_card_filter_not (s := S ×ˢ S) (fun z : k × k => eval ![z.1,z.2] P = 0)
  rw [card_product] at hu
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add, add_comm]
  exact hu.symm.le.trans (Nat.add_le_add_right hz _)

end SingleLine

open SingleLine

set_option maxHeartbeats 1200000 in
theorem Conjectures.PlanarJacobian.SingleLineHankelDegreeSaving : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P : A,
    let m := P.totalDegree
    3 ≤ m →
    let D : A → A := J P
    let W : Matrix (Fin (m+1)) (Fin (m+1)) A :=
      fun i j => (D^[i.val+j.val+1]) (X 0)

    ∀ a b c : k, (a ≠ 0 ∨ b ≠ 0) → c ≠ 0 →
    ∀ R : A, R.totalDegree < m →
    P = MvPolynomial.C c * (MvPolynomial.C a * X 0 + MvPolynomial.C b * X 1)^m + R →
    let B := (m+1)+(m+1)^2*(m-2) - (m*(m+1)+(m-2))/(m-1)
    (∀ s : ℕ, 1 ≤ s → ((D^[s]) (X 0)).totalDegree ≤
      1+s*(m-2) - (s-1+(m-2))/(m-1)) ∧
    W.det.totalDegree ≤ B ∧
    (W.det ≠ 0 → ∀ S : Finset k, B < S.card →
      (S.card-B)*S.card ≤ ((S ×ˢ S).filter fun z =>
        MvPolynomial.eval ![z.1,z.2] W.det ≠ 0).card)) := by
  classical
  intro k _ _ A X J P m hm D W a b c _ _ R hr hp B
  let L : A := C a * X 0 + C b * X 1
  have hl : L.totalDegree ≤ 1 := by
    exact (totalDegree_add _ _).trans (max_le
      ((scalar_degree a (X 0)).trans_eq (totalDegree_X _))
      ((scalar_degree b (X 1)).trans_eq (totalDegree_X _)))
  have hw (s : ℕ) : (m-1)*((D^[s]) (X 0)).totalDegree ≤ m + s*((m-1)*(m-2)-1) :=
    weight_x m P L R c hm hl hr hp s
  have hd : W.det.totalDegree ≤ B := det_degree m hm W (fun i j => hw _)
  refine ⟨?_,hd,fun h => grid W.det h hd⟩
  intro s hs
  apply round_bound hm hs
  rw [one_mul]
  exact hw s
