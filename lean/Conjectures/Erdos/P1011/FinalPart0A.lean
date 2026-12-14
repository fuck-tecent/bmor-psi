import Mathlib
import Conjectures.Erdos.P1011.VendorShearer
import Conjectures.Erdos.P1011.VendorMolloy

namespace ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
section ProofMeshHelpers
section PM1011FinalPart0

open scoped BigOperators

theorem pm1011_small_exp_drop (x : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1/100) :
    (99/100:ℝ) * x ≤ 1 - Real.exp (-x) := by
  have hd : 0 < 1+x := by linarith
  have he : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hd (by
      simpa [add_comm] using Real.add_one_le_exp x)
  have hb : (99/100:ℝ)*(1+x) ≤ 1 := by linarith
  have ht : (99/100:ℝ)*x ≤ x/(1+x) := by
    apply (le_div_iff₀ hd).2
    calc
      _ = x*((99/100:ℝ)*(1+x)) := by ring
      _ ≤ x*1 := mul_le_mul_of_nonneg_left hb hx
      _ = _ := mul_one _
  have hh : x/(1+x) = 1-1/(1+x) := by field_simp [hd.ne']; ring
  linarith

theorem pm1011_finite_expectation_select {A : Type*} (U : Finset A)
    (p score : A → ℝ) (hp : ∀ a ∈ U, 0 ≤ p a) (hm : (∑ a ∈ U, p a) = 1)
    (z : ℝ) (hz : z ≤ ∑ a ∈ U, p a * score a) :
    ∃ a ∈ U, z ≤ score a := by
  classical
  by_contra! h
  have hex : ∃ a ∈ U, 0 < p a := by
    by_contra! hno
    have hzero : (∑ a ∈ U, p a) ≤ 0 := by simpa using Finset.sum_nonpos hno
    linarith
  have hall : ∀ a ∈ U, p a * score a ≤ p a*z :=
    fun a ha => mul_le_mul_of_nonneg_left (h a ha).le (hp a ha)
  obtain ⟨a, ha, hpa⟩ := hex
  have hs : (∑ b ∈ U, p b * score b) < ∑ b ∈ U, p b*z :=
    Finset.sum_lt_sum hall ⟨a,ha,mul_lt_mul_of_pos_left (h a ha) hpa⟩
  rw [← Finset.sum_mul, hm, one_mul] at hs
  exact (not_lt_of_ge hz) hs

theorem pm1011_potential_geometric (P : ℕ → ℝ) (r : ℝ)
      (hpos : ∀ t, 0 ≤ P t)
    (hstep : ∀ t, P (t+1) ≤ (1-r) * P t) :
    ∀ t, P t ≤ Real.exp (-(r*(t:ℝ))) * P 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hExp : 1-r ≤ Real.exp (-r) := by
      simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-r)
    calc
      P (t+1) ≤ (1-r)*P t := hstep _
      _ ≤ Real.exp (-r)*P t := mul_le_mul_of_nonneg_right hExp (hpos _)
      _ ≤ Real.exp (-r)*(Real.exp (-(r*(t:ℝ))) * P 0) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by push_cast; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem pm1011_potential_high_count {V : Type*} (U : Finset V)
    (d : V → ℝ) (D s q : ℝ) (hD : 0 < D) (hs : 0 ≤ s) :
    (by classical exact ((U.filter (fun w => q ≤ d w)).card : ℝ) * Real.exp (s*(q/D-1)) ≤
        ∑ w ∈ U, Real.exp (s*(d w/D-1))) := by
  classical
  let S := U.filter (fun w => q ≤ d w)
  change (S.card : ℝ)*Real.exp (s*(q/D-1)) ≤ ∑ w ∈ U, Real.exp (s*(d w/D-1))
  calc
    _ = ∑ _w ∈ S, Real.exp (s*(q/D-1)) := by simp [nsmul_eq_mul]
    _ ≤ ∑ w ∈ S, Real.exp (s*(d w/D-1)) := by
      apply Finset.sum_le_sum
      intro w hw
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((div_le_div_iff_of_pos_right hD).2 (Finset.mem_filter.mp hw).2) 1) hs)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)

noncomputable def pm1011_potential_weight {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U : Finset V) (D s : ℝ) (v : V) : ℝ :=
  Real.exp (s * (((N v ∩ U).card : ℝ)/D-1))

noncomputable def pm1011_potential {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U : Finset V) (D s : ℝ) : ℝ :=
  ∑ v ∈ U, pm1011_potential_weight N U D s v

theorem pm1011_potential_delete_exact {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U J : Finset V) (hJU : J ⊆ U) (D s : ℝ) :
    pm1011_potential N U D s - pm1011_potential N (U \ J) D s =
    ∑ v ∈ U, pm1011_potential_weight N U D s v *
       (if v ∈ J then 1 else 1 - Real.exp (-s * (((N v ∩ J).card : ℝ)/D))) := by
  classical
  have hfilter : U.filter (fun v => v ∉ J) = U \ J := by ext v; simp
  unfold pm1011_potential
  rw [← hfilter]
  conv_lhs => arg 2; rw [Finset.sum_filter]
  simp only [hfilter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hj : v ∈ J
  · simp [hj]
  · simp only [hj, not_false_eq_true, if_true, if_false]
    have hsub : N v ∩ J ⊆ N v ∩ U := by
      intro x hx
      obtain ⟨hxN,hxJ⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hxN,hJU hxJ⟩
    have hdiff : (N v ∩ U) \ (N v ∩ J) = N v ∩ (U \ J) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hNat := Finset.card_sdiff_add_card_eq_card hsub
    rw [hdiff] at hNat
    have hR : ((N v ∩ (U \ J)).card : ℝ) + ((N v ∩ J).card : ℝ) = ((N v ∩ U).card : ℝ) := by
      exact_mod_cast hNat
    have he : s*(((N v ∩ (U \ J)).card : ℝ)/D-1) =
        s*(((N v ∩ U).card : ℝ)/D-1) + (-s*(((N v ∩ J).card : ℝ)/D)) := by
      rw [← hR, add_div]; ring
    unfold pm1011_potential_weight
    rw [he, Real.exp_add]
    ring

theorem pm1011_potential_delete_lower {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U J : Finset V) (hJU : J ⊆ U)
    (D s B : ℝ) (hD : 0 < D) (hs : 0 ≤ s) (hB : 0 ≤ B) (hsmall : s*B ≤ 1/100) :
    (99/100:ℝ) * (s/D) *
      (∑ v ∈ U, pm1011_potential_weight N U D s v * min ((N v ∩ J).card : ℝ) (B*D)) ≤
    pm1011_potential N U D s - pm1011_potential N (U \ J) D s := by
  classical
  rw [pm1011_potential_delete_exact N U J hJU D s, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  let X := min ((N v ∩ J).card : ℝ) (B*D)
  have hX0 : 0 ≤ X := le_min (Nat.cast_nonneg _) (mul_nonneg hB hD.le)
  have hXB : X ≤ B*D := min_le_right _ _
  have hxB : X/D ≤ B := (div_le_iff₀ hD).2 hXB
  have hsX : s*(X/D) ≤ 1/100 := (mul_le_mul_of_nonneg_left hxB hs).trans hsmall
  have hExp := pm1011_small_exp_drop (s*(X/D)) (mul_nonneg hs (div_nonneg hX0 hD.le)) hsX
  have hweight : 0 ≤ pm1011_potential_weight N U D s v := (Real.exp_pos _).le
  calc
    _ = pm1011_potential_weight N U D s v * ((99/100:ℝ) * (s*(X/D))) := by
      dsimp [X]; ring
    _ ≤ pm1011_potential_weight N U D s v *
          (if v ∈ J then 1 else 1 - Real.exp (-s*(((N v ∩ J).card : ℝ)/D))) := by
      apply mul_le_mul_of_nonneg_left _ hweight
      by_cases hj : v ∈ J
      · rw [if_pos hj]
        linarith only [hsX]
      · rw [if_neg hj]
        exact hExp.trans (sub_le_sub_left (Real.exp_le_exp.mpr (by
          rw [neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_left
            ((div_le_div_iff_of_pos_right hD).2 (min_le_left _ _)) hs))) 1)

theorem pm1011_union_independent_extension {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R N : Finset V) (q : ℕ)
    (hc : (G.induce (R : Set V)).Colorable q)
    (hN : ∀ u ∈ N, ∀ v ∈ N, ¬G.Adj u v) :
    (G.induce ((R ∪ N : Finset V) : Set V)).Colorable (q+1) := by
  classical
  obtain ⟨c⟩ := hc
  let f (v : {v : V // v ∈ (R ∪ N : Finset V)}) : Fin q ⊕ Fin 1 :=
    if h : v.val∈R then Sum.inl (c ⟨v.val,h⟩) else Sum.inr 0
  refine ⟨SimpleGraph.Coloring.mk (fun v => finSumFinEquiv (f v)) ?_⟩
  intro u v huv he
  have hEq := finSumFinEquiv.injective he
  by_cases hu : u.val∈R <;> by_cases hv : v.val∈R
  · exact c.valid (v := ⟨u.val,hu⟩) (w := ⟨v.val,hv⟩) huv (by simpa [f,hu,hv] using hEq)
  · simp [f,hu,hv] at hEq
  · simp [f,hu,hv] at hEq
  · exact hN u.val ((Finset.mem_union.mp u.property).resolve_left hu) v.val
      ((Finset.mem_union.mp v.property).resolve_left hv) huv

theorem pm1011_potential_coloring_run {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V → Finset V) (U : Finset V) (D s r cap : ℝ) (T : ℕ)
    (hstep : ∀ t < T, ∀ R : Finset V, R ⊆ U → (G.induce (R : Set V)).Colorable t →
      cap < pm1011_potential N (U \ R) D s →
      ∃ J : Finset V, J ⊆ U \ R ∧ (∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) ∧
        pm1011_potential N ((U \ R) \ J) D s ≤ (1-r)*pm1011_potential N (U \ R) D s) :
    ∀ t ≤ T, ∃ R : Finset V, R ⊆ U ∧ (G.induce (R : Set V)).Colorable t ∧
      pm1011_potential N (U \ R) D s ≤ max cap
        (Real.exp (-(r*(t:ℝ))) * pm1011_potential N U D s) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun v => ?_) ?_⟩
      · exact False.elim (Finset.notMem_empty v.val v.property)
      · intro u v huv he
        exact False.elim (Finset.notMem_empty u.val u.property)
    · simpa using (le_max_right cap (pm1011_potential N U D s))
  | succ t ih =>
    intro ht
    have ht' : t < T := lt_of_lt_of_le (Nat.lt_succ_self _) ht
    obtain ⟨R,hRU,hC,hP⟩ := ih ht'.le
    by_cases hCold : pm1011_potential N (U \ R) D s ≤ cap
    · refine ⟨R,hRU,?_,hCold.trans (le_max_left _ _)⟩
      have hext := pm1011_union_independent_extension G R ∅ t hC (by simp)
      rw [show (R ∪ (∅ : Finset V)) = R from Finset.union_empty R] at hext
      exact hext
    · have hhot := lt_of_not_ge hCold
      obtain ⟨J,hJU,hind,hJ⟩ := hstep t ht' R hRU hC hhot
      have hprev : pm1011_potential N (U \ R) D s ≤
          Real.exp (-(r*(t:ℝ))) * pm1011_potential N U D s :=
        (le_max_iff.mp hP).resolve_left hCold
      have hRpos : 0 ≤ pm1011_potential N (U \ R) D s := by
        unfold pm1011_potential
        exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
      have he : 1-r ≤ Real.exp (-r) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-r)
      have hrem : U \ (R ∪ J) = (U \ R) \ J := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      refine ⟨R ∪ J, Finset.union_subset hRU (hJU.trans Finset.sdiff_subset),
        pm1011_union_independent_extension G R J t hC hind, ?_⟩
      rw [hrem]
      refine le_max_of_le_right ?_
      calc
        _ ≤ (1-r)*pm1011_potential N (U \ R) D s := hJ
        _ ≤ Real.exp (-r)*pm1011_potential N (U \ R) D s := mul_le_mul_of_nonneg_right he hRpos
        _ ≤ Real.exp (-r)*(Real.exp (-(r*(t:ℝ)))*pm1011_potential N U D s) :=
          mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ = _ := by push_cast; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

theorem pm1011_potential_delete_mass {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U J : Finset V) (hJU : J ⊆ U) (D s : ℝ)
    (hD : 0 < D) (hs : 0 ≤ s) :
    (∑ v ∈ J, pm1011_potential_weight N U D s v) ≤
      pm1011_potential N U D s - pm1011_potential N (U \ J) D s := by
  classical
  rw [pm1011_potential_delete_exact N U J hJU D s]
  have heq : U.filter (fun v => v ∈ J) = J := by
    ext v
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hJU h,h⟩⟩
  rw [← heq]
  conv_lhs => rw [Finset.sum_filter]
  simp only [heq]
  apply Finset.sum_le_sum
  intro v hv
  by_cases hj : v ∈ J
  · simp [hj]
  · simp only [if_neg hj]
    apply mul_nonneg (Real.exp_pos _).le
    have he : Real.exp (-s * (((N v ∩ J).card : ℝ)/D)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (div_nonneg (Nat.cast_nonneg _) hD.le)
    linarith

theorem pm1011_potential_step_from_high_weight {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V → Finset V) (U S : Finset V) (hSU : S ⊆ U)
    (D s B ε α ξ r : ℝ) (hD : 0 < D) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (hsmall : s*B ≤ 1/100)
    (hgain1 : r ≤ (1-ε)*α) (hgain2 : r ≤ (1-ε)*((99/100:ℝ)*s*ξ))
    (hpos : 0 < ∑ v ∈ S, pm1011_potential_weight N U D s v)
    (hhigh : (1-ε)*pm1011_potential N U D s ≤ ∑ v ∈ S, pm1011_potential_weight N U D s v)
    (hdisj : ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) → (∀ v ∉ S, lam v = 0) →
      (∑ v ∈ U, lam v) = 1 →
      (∃ J : Finset V, J ⊆ U ∧ (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧ α ≤ ∑ v ∈ J, lam v) ∨
      (∃ J : Finset V, J ⊆ U ∧ (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧
        ξ*D ≤ ∑ v ∈ U, lam v * min ((N v ∩ J).card : ℝ) (B*D))) :
    ∃ J : Finset V, J ⊆ U ∧ (∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) ∧
      pm1011_potential N (U \ J) D s ≤ (1-r)*pm1011_potential N U D s := by
  classical
  let w := pm1011_potential_weight N U D s
  let W := ∑ v ∈ S, w v
  let P := pm1011_potential N U D s
  let lam := fun v => if v∈S then w v/W else 0
  have hW : 0 < W := hpos
  have hP : 0 ≤ P := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hw (v : V) : 0 ≤ w v := (Real.exp_pos _).le
  have hlam0 (v : V) : 0 ≤ lam v := by
    by_cases hv : v∈S
    · simpa [lam,hv] using div_nonneg (hw v) hW.le
    · simp [lam,hv]
  have hlamoff (v : V) (hv : v∉S) : lam v = 0 := by simp [lam,hv]
  have hscale (v : V) : W*lam v ≤ w v := by
    by_cases hv : v∈S
    · simp only [lam,if_pos hv]
      exact le_of_eq (by field_simp [hW.ne'])
    · simpa [lam,hv] using hw v
  have hnormal : ∑ v ∈ U, lam v = 1 := by
    rw [← Finset.sum_eq_of_subset hSU lam (fun v _ hv => hlamoff v hv)]
    have he : (∑ v ∈ S, lam v) = ∑ v ∈ S, w v/W :=
      Finset.sum_congr rfl (fun v hv => by simp [lam,hv])
    rw [he, ← Finset.sum_div]
    change W/W=1
    exact div_self hW.ne'
  rcases hdisj lam hlam0 hlamoff hnormal with ⟨J,hJU,hind,hgain⟩ | ⟨J,hJU,hind,hgain⟩
  · refine ⟨J,hJU,hind,?_⟩
    have hwt : W*α ≤ ∑ v ∈ J, w v := by
      calc
        _ ≤ W * (∑ v ∈ J, lam v) := mul_le_mul_of_nonneg_left hgain hW.le
        _ = ∑ v ∈ J, W*lam v := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum (fun v _ => hscale v)
    have hgoal : r*P ≤ P-pm1011_potential N (U \ J) D s := by
      calc
        _ ≤ ((1-ε)*α)*P := mul_le_mul_of_nonneg_right hgain1 hP
        _ = ((1-ε)*P)*α := by ring
        _ ≤ W*α := mul_le_mul_of_nonneg_right hhigh hα
        _ ≤ ∑ v ∈ J,w v := hwt
        _ ≤ _ := pm1011_potential_delete_mass N U J hJU D s hD hs
    change _ ≤ (1-r)*P
    nlinarith only [hgoal]
  · refine ⟨J,hJU,hind,?_⟩
    let X := fun v => min ((N v ∩ J).card : ℝ) (B*D)
    have hX (v : V) : 0 ≤ X v := le_min (Nat.cast_nonneg _) (mul_nonneg hB hD.le)
    have hwt : W*(ξ*D) ≤ ∑ v ∈ U, w v * X v := by
      calc
        _ ≤ W*(∑ v ∈ U, lam v*X v) := mul_le_mul_of_nonneg_left hgain hW.le
        _ = ∑ v ∈ U, (W*lam v)*X v := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          ring
        _ ≤ _ := Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hscale v) (hX v))
    have hc : 0 ≤ (99/100:ℝ)*(s/D) := mul_nonneg (by norm_num) (div_nonneg hs hD.le)
    have hgoal : r*P ≤ P-pm1011_potential N (U \ J) D s := by
      calc
        _ ≤ ((1-ε)*((99/100:ℝ)*s*ξ))*P := mul_le_mul_of_nonneg_right hgain2 hP
        _ = ((1-ε)*P)*((99/100:ℝ)*s*ξ) := by ring
        _ ≤ W*((99/100:ℝ)*s*ξ) := mul_le_mul_of_nonneg_right hhigh (by positivity)
        _ = ((99/100:ℝ)*(s/D))*(W*(ξ*D)) := by field_simp [hD.ne']
        _ ≤ ((99/100:ℝ)*(s/D))*(∑ v ∈ U,w v*X v) := mul_le_mul_of_nonneg_left hwt hc
        _ ≤ _ := pm1011_potential_delete_lower N U J hJU D s B hD hs hB hsmall
    change _ ≤ (1-r)*P
    nlinarith only [hgoal]

theorem pm1011_high_weight_from_cutoff {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U : Finset V) (D s q ε : ℝ) (hD : 0 < D) (hs : 0 ≤ s)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hP : (U.card : ℝ) * Real.exp (s*(q/D-1)) / ε < pm1011_potential N U D s) :
    let S := U.filter (fun v => q ≤ ((N v ∩ U).card:ℝ))
    0 < (∑ v ∈ S, pm1011_potential_weight N U D s v) ∧
      (1-ε)*pm1011_potential N U D s ≤ (∑ v ∈ S, pm1011_potential_weight N U D s v) := by
  classical
  let high := fun v : V => q ≤ ((N v ∩ U).card:ℝ)
  let H := U.filter high
  let L := U.filter (fun v => ¬ high v)
  let w := pm1011_potential_weight N U D s
  let P := pm1011_potential N U D s
  let M := Real.exp (s*(q/D-1))
  change 0 < (∑ v ∈ H, w v) ∧ (1-ε)*P ≤ (∑ v ∈ H,w v)
  change (U.card : ℝ)*M/ε < P at hP
  have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hP
  have hsplit : (∑ v ∈ H,w v) + (∑ v ∈ L,w v) = P :=
    Finset.sum_filter_add_sum_filter_not U high w
  have hL : (∑ v ∈ L,w v) ≤ (U.card : ℝ)*M := by
    calc
      _ ≤ ∑ _v ∈ L,M := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : ((N v ∩ U).card:ℝ) < q := lt_of_not_ge (Finset.mem_filter.mp hv).2
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (sub_le_sub_right ((div_le_div_iff_of_pos_right hD).2 hv'.le) 1) hs)
      _ = (L.card:ℝ)*M := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
        (Real.exp_pos _).le
  have hbelow : (U.card : ℝ)*M < P*ε := (div_lt_iff₀ hε).1 hP
  constructor
  · have hpε : P*ε < P := by nlinarith only [hP0,hε1]
    linarith
  · nlinarith only [hsplit,hL,hbelow]

theorem pm1011_union_palettes {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (q r : ℕ)
    (hA : (G.induce (A : Set V)).Colorable q) (hB : (G.induce (B : Set V)).Colorable r) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Colorable (q+r) := by
  classical
  obtain ⟨a⟩ := hA
  obtain ⟨b⟩ := hB
  let f (v : {v : V // v ∈ (A ∪ B : Finset V)}) : Fin q ⊕ Fin r :=
    if h : v.val∈A then Sum.inl (a ⟨v.val,h⟩)
    else Sum.inr (b ⟨v.val,(Finset.mem_union.mp v.property).resolve_left h⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun v => finSumFinEquiv (f v)) ?_⟩
  intro u v huv he
  have heq := finSumFinEquiv.injective he
  by_cases hu : u.val∈A <;> by_cases hv : v.val∈A
  · exact a.valid (v := ⟨u.val,hu⟩) (w := ⟨v.val,hv⟩) huv (by simpa [f,hu,hv] using heq)
  · simp [f,hu,hv] at heq
  · simp [f,hu,hv] at heq
  · exact b.valid
      (v := ⟨u.val,(Finset.mem_union.mp u.property).resolve_left hu⟩)
      (w := ⟨v.val,(Finset.mem_union.mp v.property).resolve_left hv⟩) huv
      (by simpa [f,hu,hv] using heq)

theorem pm1011_potential_palette_cleanup {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V → Finset V) (U R : Finset V) (hRU : R ⊆ U)
    (t b g : ℕ) (D s q nmax : ℝ) (hD : 0 < D) (hs : 0 ≤ s)
    (hR : (G.induce (R : Set V)).Colorable t)
    (hP : pm1011_potential N (U \ R) D s ≤ nmax*Real.exp (s*(q/D-1)))
    (hBad : ∀ W : Finset V, W ⊆ U → (W.card:ℝ) ≤ nmax → (G.induce (W : Set V)).Colorable b)
    (hGood : ∀ W : Finset V, W ⊆ U → (∀ v ∈ W, ((N v ∩ W).card:ℝ) ≤ q) →
      (G.induce (W : Set V)).Colorable g) :
    (G.induce (U : Set V)).Colorable (t+b+g) := by
  classical
  let L := U \ R
  let W := L.filter (fun v => q ≤ ((N v ∩ L).card:ℝ))
  let X := L \ W
  have hLU : L ⊆ U := Finset.sdiff_subset
  have hWL : W ⊆ L := Finset.filter_subset _ _
  have hXL : X ⊆ L := Finset.sdiff_subset
  have hWbound : (W.card:ℝ) ≤ nmax := by
    by_contra! h
    have hle := (pm1011_potential_high_count L (fun v => ((N v ∩ L).card:ℝ)) D s q hD hs).trans hP
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right h (Real.exp_pos _))
  have hXd (v : V) (hv : v∈X) : ((N v ∩ X).card:ℝ) ≤ q := by
    have hvL := (Finset.mem_sdiff.mp hv).1
    have hvW := (Finset.mem_sdiff.mp hv).2
    have hvq : ¬q ≤ ((N v ∩ L).card:ℝ) := fun h => hvW (Finset.mem_filter.mpr ⟨hvL,h⟩)
    have hsub : N v ∩ X ⊆ N v ∩ L := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr ⟨hz1,hXL hz2⟩
    have hc : ((N v ∩ X).card:ℝ) ≤ ((N v ∩ L).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (lt_of_not_ge hvq).le
  have hup : R ∪ W ∪ X = U := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hRU h
        · exact hLU (hWL h)
      · exact hLU (hXL h)
    · intro hv
      by_cases hr : v∈R
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hr)
      · have hl : v∈L := Finset.mem_sdiff.mpr ⟨hv,hr⟩
        by_cases hw : v∈W
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl,hw⟩)
  have hRW := pm1011_union_palettes G R W t b hR (hBad W (hWL.trans hLU) hWbound)
  have hAll := pm1011_union_palettes G (R∪W) X (t+b) g hRW (hGood X (hXL.trans hLU) hXd)
  rw [hup] at hAll
  exact hAll

def pm1011_weighted_actions {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V → Finset V) (U S : Finset V) (D B α ξ : ℝ) : Prop :=
  ∀ lam : V → ℝ, (∀ v, 0 ≤ lam v) → (∀ v ∉ S, lam v = 0) → (∑ v ∈ U, lam v) = 1 →
    (∃ J : Finset V, J ⊆ U ∧ (∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) ∧ α ≤ ∑ v ∈ J, lam v) ∨
    (∃ J : Finset V, J ⊆ U ∧ (∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) ∧
      ξ*D ≤ ∑ v ∈ U, lam v * min ((N v ∩ J).card : ℝ) (B*D))

theorem pm1011_conditional_potential_assembly {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : V → Finset V) (U : Finset V) (T b g : ℕ)
    (D s B ε α ξ r q₀ q₁ nmax : ℝ) (hD : 0 < D) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hsmall : s*B ≤ 1/100) (hgain1 : r ≤ (1-ε)*α) (hgain2 : r ≤ (1-ε)*((99/100:ℝ)*s*ξ))
    (hActions : ∀ t < T, ∀ R : Finset V, R ⊆ U → (G.induce (R : Set V)).Colorable t →
       (by
          classical
          exact pm1011_weighted_actions G N (U \ R)
            ((U \ R).filter (fun v => q₀ ≤ ((N v ∩ (U \ R)).card:ℝ))) D B α ξ))
    (hFinal :
      max ((U.card : ℝ) * Real.exp (s*(q₀/D-1)) / ε)
        (Real.exp (-(r*(T:ℝ))) * pm1011_potential N U D s) ≤ nmax*Real.exp (s*(q₁/D-1)))
    (hBad : ∀ W : Finset V, W ⊆ U → (W.card:ℝ) ≤ nmax → (G.induce (W : Set V)).Colorable b)
    (hGood : ∀ W : Finset V, W ⊆ U → (∀ v ∈ W, ((N v ∩ W).card:ℝ) ≤ q₁) →
      (G.induce (W : Set V)).Colorable g) :
    (G.induce (U : Set V)).Colorable (T+b+g) := by
  classical
  let cap := (U.card : ℝ)*Real.exp (s*(q₀/D-1))/ε
  have step (t : ℕ) (ht : t<T) (R : Finset V) (hRU : R⊆U) (hR : (G.induce (R : Set V)).Colorable t)
      (hHot : cap < pm1011_potential N (U \ R) D s) :
      ∃ J : Finset V, J ⊆ U \ R ∧ (∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) ∧
        pm1011_potential N ((U \ R) \ J) D s ≤ (1-r)*pm1011_potential N (U \ R) D s := by
    let H := U \ R
    let S := H.filter (fun v => q₀ ≤ ((N v ∩ H).card:ℝ))
    have hS : S ⊆ H := Finset.filter_subset _ _
    have hHC : (H.card:ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card (show H⊆U from Finset.sdiff_subset)
    have hHot' : (H.card:ℝ)*Real.exp (s*(q₀/D-1))/ε < pm1011_potential N H D s :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hHC (Real.exp_pos _).le) hε.le) hHot
    have hweights := pm1011_high_weight_from_cutoff N H D s q₀ ε hD hs hε hε1 hHot'
    exact pm1011_potential_step_from_high_weight G N H S hS D s B ε α ξ r hD hs hB
      hα hξ hsmall hgain1 hgain2 hweights.1 hweights.2 (hActions t ht R hRU hR)
  obtain ⟨R,hRU,hR,hRP⟩ := pm1011_potential_coloring_run G N U D s r cap T step T le_rfl
  exact pm1011_potential_palette_cleanup G N U R hRU T b g D s q₁ nmax hD hs hR (hRP.trans hFinal) hBad hGood

theorem pm1011_weak_order_from_degree_cap {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (N : V → Finset V) (lower : ℕ→ℝ) (k base : ℕ)
    (hInd : ∀ v : V, ∀ u∈N v, ∀ w∈N v, ¬G.Adj u w)
    (hmax : ∀ j≥base, ∀ H : Finset V, H⊆U → ¬(G.induce (H : Set V)).Colorable j →
      ∃ v, lower j ≤ ((N v ∩ H).card:ℝ))
    (hUncol : ¬(G.induce (U : Set V)).Colorable k) :
    ∀ t≤k-base, (∑ i ∈ Finset.range t, lower (k-i)) ≤ (U.card:ℝ) := by
  classical
  have hGrow : ∀ t≤k-base, ∃ R : Finset V, R⊆U ∧ (G.induce (R : Set V)).Colorable t ∧
      (∑ i ∈ Finset.range t, lower (k-i)) ≤ (R.card:ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨∅,Finset.empty_subset _,?_, by simp⟩
      refine ⟨SimpleGraph.Coloring.mk (fun v => ?_) ?_⟩
      · exact False.elim (Finset.notMem_empty v.val v.property)
      · intro u v huv he
        exact False.elim (Finset.notMem_empty u.val u.property)
    | succ t ih =>
      intro ht
      have ht' : t ≤ k-base := by omega
      obtain ⟨R,hRU,hR,hcount⟩ := ih ht'
      let H := U \ R
      have hHU : H⊆U := Finset.sdiff_subset
      have hUnH : ¬(G.induce (H : Set V)).Colorable (k-t) := by
        intro hc
        have hsum := pm1011_union_palettes G R H t (k-t) hR hc
        have hcover : R ∪ H = U := by
          ext x
          constructor
          · intro hx; exact (Finset.mem_union.mp hx).elim (fun h => hRU h) (fun h => hHU h)
          · intro hx
            by_cases hr : x∈R
            · exact Finset.mem_union_left _ hr
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hr⟩)
        rw [hcover, show t+(k-t)=k by omega] at hsum
        exact hUncol hsum
      obtain ⟨v,hv⟩ := hmax (k-t) (by omega) H hHU hUnH
      let J := N v ∩ H
      have hJH : J ⊆ H := fun _ hx => (Finset.mem_inter.mp hx).2
      have hind (a : V) (ha : a∈J) (b : V) (hb : b∈J) : ¬G.Adj a b :=
        hInd v a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
      have hdis : Disjoint R J := by
        apply Finset.disjoint_left.mpr
        intro x hr hj
        exact (Finset.mem_sdiff.mp (hJH hj)).2 hr
      refine ⟨R ∪ J, Finset.union_subset hRU (hJH.trans hHU), pm1011_union_independent_extension G R J t hR hind,?_⟩
      rw [Finset.sum_range_succ,Finset.card_union_of_disjoint hdis,Nat.cast_add]
      exact add_le_add hcount hv
  intro t ht
  obtain ⟨R,hR,_,hcr⟩ := hGrow t ht
  exact hcr.trans (by exact_mod_cast Finset.card_le_card hR)

theorem pm1011_sum_of_descending {k t : ℕ} (ht : t≤k) :
    (∑ i ∈ Finset.range t, ((k-i:ℕ):ℝ)) =
      (t:ℝ)*(k:ℝ) - (t:ℝ)*((t:ℝ)-1)/2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.cast_sub (show t≤k by omega)]
    push_cast
    ring

theorem pm1011_point44_from_point9 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) (N : V → Finset V) (k base : ℕ)
    (hInd : ∀ v : V, ∀ u∈N v, ∀ w∈N v, ¬G.Adj u w)
    (hmax : ∀ j≥base, ∀ H : Finset V, H⊆U → ¬(G.induce (H : Set V)).Colorable j →
      ∃ v, (9/10:ℝ)*(j:ℝ)*Real.log (j:ℝ) ≤ ((N v ∩ H).card:ℝ))
    (hUncol : ¬(G.induce (U : Set V)).Colorable k)
    (hk : 10≤k) (hbase : base ≤ k/10)
    (hlog : (999/1000:ℝ)*Real.log (k:ℝ) ≤ Real.log ((k:ℝ)/10)) :
    (44/100:ℝ)*(k:ℝ)^2 * Real.log (k:ℝ) ≤ (U.card:ℝ) := by
  classical
  let t := k-k/10
  have ht : t≤k := Nat.sub_le _ _
  have htbase : t≤k-base := Nat.sub_le_sub_left hbase k
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hlog0 : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤k by omega))
  have hlogA : 0 ≤ Real.log ((k:ℝ)/10) := Real.log_nonneg (by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).2
    exact_mod_cast hk)
  have htail : (495/1000:ℝ)*(k:ℝ)^2 ≤ ∑ i ∈ Finset.range t, ((k-i:ℕ):ℝ) := by
    rw [pm1011_sum_of_descending ht]
    have hj : ((k/10:ℕ):ℝ) ≤ (k:ℝ)/10 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).2
      exact_mod_cast Nat.div_mul_le_self k 10
    have hcast : (t:ℝ) = (k:ℝ)-((k/10:ℕ):ℝ) := by
      exact Nat.cast_sub (Nat.div_le_self _ _)
    have hsq : (((k/10:ℕ):ℝ))^2 ≤ ((k:ℝ)/10)^2 := by
      have hnon : (0:ℝ) ≤ ((k/10:ℕ):ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (add_nonneg hnon (div_nonneg hkR.le (by norm_num : (0:ℝ) ≤ 10)))]
    have ht0 : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
    have he : (t:ℝ)*(k:ℝ)-(t:ℝ)*((t:ℝ)-1)/2 =
        ((k:ℝ)^2-((k/10:ℕ):ℝ)^2+(t:ℝ))/2 := by rw [hcast]; ring
    rw [he]
    nlinarith only [hsq,ht0]
  have hsum := pm1011_weak_order_from_degree_cap G U N
    (fun j => (9/10:ℝ)*(j:ℝ)*Real.log (j:ℝ)) k base hInd hmax hUncol t htbase
  have hper (i : ℕ) (hi : i ∈ Finset.range t) :
      (9/10:ℝ)*Real.log ((k:ℝ)/10)*((k-i:ℕ):ℝ) ≤
        (9/10:ℝ)*((k-i:ℕ):ℝ)*Real.log ((k-i:ℕ):ℝ) := by
    have hi' := Finset.mem_range.mp hi
    have hnat : k < (k-i)*10 := by
      have hmod : Nat.mod k 10<10 := Nat.mod_lt _ (by norm_num)
      have hmodEq : Nat.mod k 10 + 10*(k/10)=k := Nat.mod_add_div _ _
      omega
    have hfrac : (k:ℝ)/10 ≤ ((k-i:ℕ):ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<10)).2
      exact_mod_cast hnat.le
    have hlogup := Real.log_le_log (div_pos hkR (by norm_num)) hfrac
    calc
      _ = ((9/10:ℝ)*((k-i:ℕ):ℝ))*Real.log ((k:ℝ)/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogup (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  calc
    _ ≤ (9/10:ℝ)*Real.log ((k:ℝ)/10)*((495/1000:ℝ)*(k:ℝ)^2) := by
      have hcoef : (44/100:ℝ)*Real.log (k:ℝ) ≤ (9/10:ℝ)*(495/1000:ℝ)*Real.log ((k:ℝ)/10) := by
        linarith [hlog,hlog0]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (k:ℝ))]
    _ ≤ (9/10:ℝ)*Real.log ((k:ℝ)/10)*(∑ i∈Finset.range t, ((k-i:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num) hlogA)
    _ = ∑ i∈Finset.range t, (9/10:ℝ)*Real.log ((k:ℝ)/10)*((k-i:ℕ):ℝ) := Finset.mul_sum _ _ _
    _ ≤ ∑ i∈Finset.range t, (9/10:ℝ)*((k-i:ℕ):ℝ)*Real.log ((k-i:ℕ):ℝ) :=
      Finset.sum_le_sum hper
    _ ≤ _ := hsum

theorem pm1011_cliqueFree_neighborhood {V : Type*} (G : SimpleGraph V)
    (hG : G.CliqueFree 3) (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) : ¬G.Adj u w := by
  have hOn : G.CliqueFreeOn Set.univ 3 := (SimpleGraph.cliqueFreeOn_univ G).2 hG
  have hTwo : G.CliqueFreeOn (Set.univ ∩ G.neighborSet v) 2 :=
    SimpleGraph.CliqueFreeOn.of_succ G hOn (Set.mem_univ v)
  have hPair := (SimpleGraph.cliqueFreeOn_two G).mp hTwo
  intro hadj
  have hbad : ¬G.Adj u w := hPair (show u∈Set.univ ∩ G.neighborSet v from ⟨by trivial,hu⟩)
    (show w∈Set.univ ∩ G.neighborSet v from ⟨by trivial,hw⟩) hadj.ne
  exact hbad hadj

theorem pm1011_induced_degree_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (G.neighborFinset v.val ∩ S).card := by
  classical
  unfold SimpleGraph.degree
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_inter.mpr ⟨by simpa [SimpleGraph.mem_neighborFinset] using hz,z.property⟩
  · intro x hx y hy hxy
    exact Subtype.ext hxy
  · intro y hy
    obtain ⟨hy₁,hy₂⟩ := Finset.mem_inter.mp hy
    exact ⟨⟨y,hy₂⟩,by simpa [SimpleGraph.mem_neighborFinset] using hy₁,rfl⟩

open scoped BigOperators

noncomputable def pm1011_labelRows {V : Type*} (X : Finset V)
    (Y : V → Finset V) : Finset (V × V) := by
  classical
  exact X.biUnion fun x => (Y x).image fun y => (x,y)

theorem pm1011_mem_labelRows {V : Type*} (X : Finset V)
    (Y : V → Finset V) (p : V × V) :
    p ∈ pm1011_labelRows X Y ↔ p.1 ∈ X ∧ p.2 ∈ Y p.1 := by
  classical
  rcases p with ⟨x,y⟩
  simp [pm1011_labelRows]

theorem pm1011_card_labelRows {V : Type*} (X : Finset V)
    (Y : V → Finset V) :
    (pm1011_labelRows X Y).card = ∑ x ∈ X, (Y x).card := by
  classical
  rw [pm1011_labelRows, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    exact Finset.card_image_of_injective _ (fun y z h => congrArg Prod.snd h)
  · intro x hx z hz hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst (ey.trans ev.symm))

theorem pm1011_minwise_labels {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (D : ℕ)
    (hsym : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (htriangle : ∀ u v, v ∈ N u → Disjoint (N u) (N v))
    (hcap : ∀ u, (N u).card ≤ D) :
    let O := fun w => pm1011_labelRows Finset.univ (fun x => N w ∩ N x)
    let F := fun u => pm1011_labelRows (N u) N
    (∀ w, (O w).card ≤ D^2 ∧ (F w).card ≤ D^2 ∧ Disjoint (O w) (F w)) ∧
    (∀ w u, u ∈ N w → Disjoint (O w) (O u) ∧ Disjoint (F w) (F u)) ∧
    (∀ w, (∑ u ∈ N w, ((O w) ∩ (F u)).card) =
      ∑ x : V, ((N w ∩ N x).card)^2) := by
  classical
  let O := fun w => pm1011_labelRows Finset.univ (fun x => N w ∩ N x)
  let F := fun u => pm1011_labelRows (N u) N
  have hO (w : V) (p : V × V) : p ∈ O w ↔ p.2 ∈ N w ∧ p.2 ∈ N p.1 := by
    simp [O, pm1011_mem_labelRows]
  have hF (u : V) (p : V × V) : p ∈ F u ↔ p.1 ∈ N u ∧ p.2 ∈ N p.1 :=
    pm1011_mem_labelRows _ _ _
  have hOr (w : V) : O w = (pm1011_labelRows (N w) N).map (Equiv.prodComm V V).toEmbedding := by
    ext p
    simp only [hO, Finset.mem_map, pm1011_mem_labelRows]
    constructor
    · rintro ⟨hy,hx⟩
      exact ⟨p.swap, ⟨hy, (hsym _ _).mp hx⟩, by cases p; rfl⟩
    · rintro ⟨q,⟨hy,hx⟩,rfl⟩
      exact ⟨hy, (hsym _ _).mp hx⟩
  have hFcap (w : V) : (F w).card ≤ D^2 := by
    change (pm1011_labelRows (N w) N).card ≤ D^2
    rw [pm1011_card_labelRows]
    calc
      _ ≤ ∑ _x ∈ N w, D := Finset.sum_le_sum (fun x _ => hcap x)
      _ = (N w).card * D := by simp [nsmul_eq_mul]
      _ ≤ D^2 := by simpa [pow_two] using Nat.mul_le_mul_right D (hcap w)
  refine ⟨?_, ?_, ?_⟩
  · intro w
    refine ⟨?_, hFcap w, ?_⟩
    · change (O w).card ≤ D^2
      rw [hOr, Finset.card_map]
      exact hFcap w
    · refine Finset.disjoint_left.mpr ?_
      intro p hp hq
      obtain ⟨hy,hxy⟩ := (hO w p).mp hp
      obtain ⟨hx,_⟩ := (hF w p).mp hq
      exact Finset.disjoint_left.mp (htriangle w p.1 hx) hy hxy
  · intro w u hu
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
    · intro p hp hq
      exact Finset.disjoint_left.mp (htriangle w u hu) ((hO w p).mp hp).1 ((hO u p).mp hq).1
    · intro p hp hq
      exact Finset.disjoint_left.mp (htriangle w u hu) ((hF w p).mp hp).1 ((hF u p).mp hq).1
  · intro w
    have hInt (u : V) : O w ∩ F u = pm1011_labelRows (N u) (fun x => N w ∩ N x) := by
      ext p
      simp only [Finset.mem_inter, hO, hF, pm1011_mem_labelRows]
      tauto
    change (∑ u ∈ N w, (O w ∩ F u).card) = _
    simp only [hInt, pm1011_card_labelRows]
    let c := fun x => (N w ∩ N x).card
    change (∑ u ∈ N w, ∑ x ∈ N u, c x) = ∑ x : V, c x ^ 2
    have eqrow (u : V) : (∑ x ∈ N u, c x) = ∑ x : V, if x ∈ N u then c x else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    simp only [eqrow]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pow_two]
    have hset : (N w).filter (fun u => x ∈ N u) = N w ∩ N x := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_inter, hsym u x]
    rw [hset]
    rfl

theorem pm1011_sum_label_rows {V : Type*} (X : Finset V)
    (Y : V→Finset V) (f : V×V→ℝ) :
    (∑ p∈pm1011_labelRows X Y,f p) = ∑ x∈X,∑ y∈Y x,f (x,y) := by
  classical
  unfold pm1011_labelRows
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.sum_image]
    intro y hy z hz heq
    exact congrArg Prod.snd heq
  · intro x hx z hz hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst (ey.trans ev.symm))

theorem pm1011_weighted_priority_geometry {V : Type*} [Fintype V] [DecidableEq V]
    (N : V→Finset V) (lam : V→ℝ) (D H B : ℝ)
    (hsym : ∀ u v, v∈N u ↔ u∈N v) (hlam : ∀ u, 0≤lam u)
    (hD : 0≤D) (hdeg : ∀ u, (N u).card ≤ D)
    (hLocal : ∀ u, (∑ x∈N u,lam x)≤H) :
    let O := fun v => pm1011_labelRows Finset.univ (fun x => N v ∩ N x)
    let F := fun u => pm1011_labelRows (N u) N
    (∀ w, (∑ p∈O w,lam p.1) ≤ D*H ∧ (∑ p∈F w,lam p.1) ≤ D*H) ∧
    (∀ u v, B*D*(∑ x ∈ (N u).filter (fun x => B*D ≤ ((N v∩N x).card:ℝ)),lam x) ≤
      ∑ p∈O v∩F u,lam p.1) := by
  classical
  let O := fun v => pm1011_labelRows Finset.univ (fun x => N v ∩ N x)
  let F := fun u => pm1011_labelRows (N u) N
  have hO (v : V) (p : V×V) : p ∈ O v ↔ p.2 ∈ N v ∧ p.2 ∈ N p.1 := by
    simp [O,pm1011_mem_labelRows]
  have hF (u : V) (p : V×V) : p ∈ F u ↔ p.1 ∈ N u ∧ p.2 ∈ N p.1 :=
    pm1011_mem_labelRows _ _ _
  have hOr (v : V) : O v = (pm1011_labelRows (N v) N).map (Equiv.prodComm V V).toEmbedding := by
    ext p
    simp only [hO, Finset.mem_map, pm1011_mem_labelRows]
    constructor
    · rintro ⟨hy,hx⟩
      exact ⟨p.swap, ⟨hy, (hsym _ _).mp hx⟩, by cases p; rfl⟩
    · rintro ⟨q,⟨hy,hx⟩,rfl⟩
      exact ⟨hy, (hsym _ _).mp hx⟩
  refine ⟨?_,?_⟩
  · intro v
    change (∑ p∈O v,lam p.1) ≤ D*H ∧ (∑ p∈F v,lam p.1) ≤ D*H
    constructor
    · rw [hOr,Finset.sum_map]
      change (∑ p∈pm1011_labelRows (N v) N,lam p.2) ≤ D*H
      rw [pm1011_sum_label_rows]
      calc
        _ ≤ ∑ _y∈N v,H := Finset.sum_le_sum (fun y _ => hLocal y)
        _ = (N v).card*H := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hdeg v)
          ((Finset.sum_nonneg (fun x hx => hlam x)).trans (hLocal v))
    · change (∑ p∈pm1011_labelRows (N v) N,lam p.1) ≤ D*H
      rw [pm1011_sum_label_rows]
      calc
        _ = ∑ x∈N v, (D*lam x - (D - ((N x).card:ℝ))*lam x) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.sum_const,nsmul_eq_mul]
          ring
        _ ≤ ∑ x∈N v, D*lam x := by
          apply Finset.sum_le_sum
          intro x hx
          exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hdeg x)) (hlam x))
        _ = D*(∑ x∈N v,lam x) := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLocal v) hD
  · intro u v
    change B*D*(∑ x ∈ (N u).filter (fun x => B*D ≤ ((N v∩N x).card:ℝ)),lam x) ≤
      ∑ p∈O v∩F u,lam p.1
    have he : O v∩F u = pm1011_labelRows (N u) (fun x=>N v∩N x) := by
      ext p
      simp only [Finset.mem_inter,hO,hF,pm1011_mem_labelRows]
      tauto
    rw [he,pm1011_sum_label_rows,Finset.mul_sum]
    let T := (N u).filter (fun x => B*D ≤ ((N v∩N x).card:ℝ))
    change (∑ x∈T, B*D*lam x) ≤ ∑ x∈N u,∑ y∈N v∩N x,lam x
    calc
      _ ≤ ∑ x∈T, ∑ y∈N v∩N x,lam x := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hx).2 (hlam x)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => Finset.sum_nonneg (fun y _ => hlam x))

noncomputable def pm1011_bit_active_label {L : Type*} (S : Finset L)
    (x : L→Bool) : Option L := by
  classical
  exact if h : (S.filter (fun r=>x r=true)).Nonempty then some h.choose else none

theorem pm1011_bit_active_label_mem {L : Type*} (S : Finset L)
    (x : L→Bool) (l : L) (h : pm1011_bit_active_label S x = some l) : l∈S := by
  classical
  unfold pm1011_bit_active_label at h
  by_cases hn : (S.filter (fun r=>x r=true)).Nonempty
  · rw [dif_pos hn] at h
    have hc : hn.choose=l := Option.some.inj h
    rw [←hc]
    exact (Finset.mem_filter.mp hn.choose_spec).1
  · rw [dif_neg hn] at h
    contradiction

theorem pm1011_bit_active_label_unique {L : Type*} (S : Finset L)
    (x : L→Bool) (l : L) (hl : l∈S) (ht : x l=true)
    (huniq : ∀ r∈S, x r=true → r=l) : pm1011_bit_active_label S x = some l := by
  classical
  unfold pm1011_bit_active_label
  have hn : (S.filter (fun r=>x r=true)).Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,ht⟩⟩
  rw [dif_pos hn]
  exact congrArg some (huniq _ (Finset.mem_filter.mp hn.choose_spec).1 (Finset.mem_filter.mp hn.choose_spec).2)

noncomputable def pm1011_cert_labels {V L : Type*} (S : V→Bool→Finset L) (v : V)
    (side : Bool) (bits : L→Bool) : L ⊕ (V×Bool) :=
  match pm1011_bit_active_label (S v side) bits with
  | some l => Sum.inl l
  | none => Sum.inr (v,side)

theorem pm1011_cert_labels_distinct {V L : Type*} [DecidableEq L]
    (S : V→Bool→Finset L) (u v : V) (a b : Bool) (bits : L→Bool)
    (hUV : (u,a) ≠ (v,b)) (hDisj : Disjoint (S u a) (S v b)) :
    pm1011_cert_labels S u a bits ≠ pm1011_cert_labels S v b bits := by
  classical
  unfold pm1011_cert_labels
  cases hu : pm1011_bit_active_label (S u a) bits <;>
  cases hv : pm1011_bit_active_label (S v b) bits
  · intro he
    exact hUV (Sum.inr.inj he)
  · simp
  · simp
  · intro he
    have hel := Sum.inl.inj he
    exact Finset.disjoint_left.mp hDisj (pm1011_bit_active_label_mem _ _ _ hu)
      (by rw [hel]; exact pm1011_bit_active_label_mem _ _ _ hv)

theorem pm1011_sum_union_priority_cap {L : Type*} [DecidableEq L]
    (A B : Finset L) (p : L→ℝ) (q : ℝ) (hp : ∀ l,0≤p l)
    (hA : ∑ l∈A,p l≤q) (hB : ∑ l∈B,p l≤q) :
    ∑ l∈A∪B,p l≤2*q := by
  classical
  have hsplit : A∪B=A∪(B\A) := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hd : Disjoint A (B\A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  rw [hsplit,Finset.sum_union hd]
  have hB' : (∑ l∈B\A,p l)≤q :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun l _ _=>hp l)).trans hB
  linarith

theorem pm1011_unique_activation_roles {V L : Type*} [DecidableEq L]
    (S : V→Bool→Finset L) (u v : V) (a b : Bool) (bits : L→Bool) (l : L)
    (hl : l∈S u a∩S v b)
    (hIso : ∀ r∈S u a∪S v b, bits r=decide (r=l)) :
    pm1011_cert_labels S u a bits = pm1011_cert_labels S v b bits := by
  classical
  obtain ⟨hlu,hlv⟩ := Finset.mem_inter.mp hl
  have ht : bits l=true := by simpa using hIso l (Finset.mem_union_left _ hlu)
  have huniq (r : L) (hr : r∈S u a∪S v b) (hb : bits r=true) : r=l := by
    have hr' := hIso r hr
    rw [hb] at hr'
    exact of_decide_eq_true hr'.symm
  have hu := pm1011_bit_active_label_unique (S u a) bits l hlu ht
    (fun r hr => huniq r (Finset.mem_union_left _ hr))
  have hv := pm1011_bit_active_label_unique (S v b) bits l hlv ht
    (fun r hr => huniq r (Finset.mem_union_right _ hr))
  simp [pm1011_cert_labels,hu,hv]

open scoped BigOperators

theorem pm1011_finite_coordinate_restriction {L A : Type*} [Fintype L] [Fintype A] [DecidableEq L] [DecidableEq L]
    (f : L → A → ℝ) (ok : L → A → Prop) :
    (by classical exact
      (∑ x : L → A, @ite ℝ (∀ l, ok l (x l)) (Classical.propDecidable _) (∏ l, f l (x l)) 0) =
        ∏ l : L, ∑ a : A, @ite ℝ (ok l a) (Classical.propDecidable _) (f l a) 0) := by
  classical
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : ∀ l, ok l (x l)
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun l _ => (if_pos (h l)).symm)
  · rw [if_neg h]
    push_neg at h
    obtain ⟨l, hl⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

noncomputable def pm1011_bernoulli_factor (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1-p

theorem pm1011_bernoulli_restriction {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → ℝ) (S : Finset L) (val : L → Bool) :
    (by classical exact
      (∑ x : L → Bool, if ∀ l∈S, x l = val l then ∏ l, pm1011_bernoulli_factor (p l) (x l) else 0) =
        ∏ l ∈ S, pm1011_bernoulli_factor (p l) (val l)) := by
  classical
  let F := fun l b => if l∈S → b=val l then pm1011_bernoulli_factor (p l) b else 0
  have hLeft :
      (∑ x : L → Bool, if ∀ l∈S, x l=val l then ∏ l, pm1011_bernoulli_factor (p l) (x l) else 0) =
        ∑ x : L → Bool, ∏ l : L, F l (x l) := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : ∀ l∈S, x l=val l
    · rw [if_pos h]
      exact Finset.prod_congr rfl (fun l _ => (if_pos (h l)).symm)
    · rw [if_neg h]
      have hh : ∃ l∈S, x l≠val l := by push_neg at h; exact h
      obtain ⟨l,hl,hl'⟩ := hh
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg (fun hm => hl' (hm hl)))
  calc
    _ = ∑ x : L → Bool, ∏ l : L, F l (x l) := hLeft
    _ = ∏ l : L, ∑ b : Bool, F l b := (Fintype.prod_sum F).symm
    _ = _ := ?_
  have hf (l : L) : (∑ b : Bool, F l b) =
      if l∈S then pm1011_bernoulli_factor (p l) (val l) else 1 := by
    by_cases hl : l∈S
    · cases hv : val l <;> simp [F, Fintype.univ_bool, hl,hv,pm1011_bernoulli_factor]
    · simp [F, Fintype.univ_bool, hl,pm1011_bernoulli_factor]
  have hS : Finset.univ.filter (fun l : L => l∈S) = S := by ext l; simp
  have he : (∏ l ∈ S, pm1011_bernoulli_factor (p l) (val l)) =
      ∏ l : L, if l∈S then pm1011_bernoulli_factor (p l) (val l) else 1 := by
    conv_lhs => rw [← hS, Finset.prod_filter]
  rw [he]
  exact Finset.prod_congr rfl (fun l _ => hf l)

theorem pm1011_bernoulli_product_lower {L : Type*} (p : L → ℝ) (S : Finset L)
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) :
    1 - ∑ l ∈ S, p l ≤ ∏ l ∈ S, (1-p l) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert l S hl ih =>
    rw [Finset.sum_insert hl,Finset.prod_insert hl]
    have hnon : 0 ≤ ∑ r ∈ S,p r := Finset.sum_nonneg (fun r _ => hp0 r)
    calc
      _ ≤ (1-p l)*(1-∑ r ∈ S,p r) := by
        nlinarith only [mul_nonneg (hp0 l) hnon]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp1 l))

theorem pm1011_disjoint_event_mass {L Ω : Type*} [Fintype Ω]
    (I : Finset L) (p : Ω → ℝ) (E : L → Ω → Prop) (H : Ω → Prop)
    [∀ l x, Decidable (E l x)] [∀ x, Decidable (H x)]
    (hp : ∀ x, 0 ≤ p x) (hsub : ∀ x l, l∈I → E l x → H x)
    (huniq : ∀ x l r, l∈I → r∈I → E l x → E r x → l=r) :
    (∑ l ∈ I, ∑ x : Ω, if E l x then p x else 0) ≤ ∑ x : Ω, if H x then p x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : ∃ l ∈ I, E l x
  · obtain ⟨l,hl,hE⟩ := h
    rw [Finset.sum_eq_single_of_mem l hl]
    · simp [hE,hsub x l hl hE]
    · intro r hr hne
      have hr' : ¬E r x := fun hh => hne (huniq x r l hr hl hh hE)
      simp [hr']
  · have hz : (∑ l ∈ I, if E l x then p x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      simp [show ¬E l x from fun he => h ⟨l,hl,he⟩]
    rw [hz]
    by_cases hH : H x
    · simpa [hH] using hp x
    · simp [hH]

noncomputable def pm1011_independent_bits_weight {L : Type*} [Fintype L]
    (p : L → ℝ) (x : L → Bool) : ℝ :=
  ∏ l : L, pm1011_bernoulli_factor (p l) (x l)

def pm1011_bit_isolated {L : Type*} [DecidableEq L] (U : Finset L)
    (l : L) (x : L → Bool) : Prop :=
  ∀ r∈U, x r = decide (r=l)

theorem pm1011_isolated_one_weight {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → ℝ) (U : Finset L) (l : L) (hl : l∈U) :
    (by
      classical
      exact (∑ x : L → Bool, if pm1011_bit_isolated U l x then pm1011_independent_bits_weight p x else 0) =
        p l * (∏ r ∈ U.erase l, (1-p r))) := by
  classical
  unfold pm1011_bit_isolated pm1011_independent_bits_weight
  calc
    _ = ∑ x : L → Bool, if ∀ r∈U, x r=decide (r=l) then ∏ r, pm1011_bernoulli_factor (p r) (x r) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : ∀ r∈U,x r=decide (r=l) <;> simp [h]
    _ = ∏ r∈U, pm1011_bernoulli_factor (p r) (decide (r=l)) := pm1011_bernoulli_restriction p U (fun r => decide (r=l))
    _ = ∏ r ∈ insert l (U.erase l), pm1011_bernoulli_factor (p r) (decide (r=l)) := by rw [Finset.insert_erase hl]
    _ = p l * (∏ r ∈ U.erase l, pm1011_bernoulli_factor (p r) (decide (r=l))) := by
      rw [Finset.prod_insert (Finset.notMem_erase _ _)]
      simp [pm1011_bernoulli_factor]
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      simp [pm1011_bernoulli_factor, (Finset.mem_erase.mp hr).1]

theorem pm1011_weighted_isolation_lower {L : Type*} [Fintype L] [DecidableEq L]
    (p : L → ℝ) (U I : Finset L) (hIU : I ⊆ U)
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) (hcap : (∑ l∈U,p l) ≤ 1/2) :
    (by classical exact
      (1/2:ℝ)*(∑ l∈I,p l) ≤ ∑ x : L→Bool,
        if ∃ l∈I, pm1011_bit_isolated U l x then pm1011_independent_bits_weight p x else 0) := by
  classical
  have hhalf (l : L) : (1/2:ℝ) ≤ ∏ r ∈ U.erase l, (1-p r) := by
    have he := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l U)
      (fun r _ _ => hp0 r)
    exact (by linarith only [he,hcap] : (1/2:ℝ) ≤ 1-∑ r ∈ U.erase l,p r).trans
      (pm1011_bernoulli_product_lower p (U.erase l) hp0 hp1)
  calc
    _ = ∑ l ∈ I,(1/2:ℝ)*p l := Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ I, ∑ x : L→Bool,
      if pm1011_bit_isolated U l x then pm1011_independent_bits_weight p x else 0 := by
      apply Finset.sum_le_sum
      intro l hl
      rw [pm1011_isolated_one_weight p U l (hIU hl),mul_comm (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_left (hhalf l) (hp0 l)
    _ ≤ _ := by
      apply pm1011_disjoint_event_mass I (pm1011_independent_bits_weight p) (pm1011_bit_isolated U) (fun x => ∃ l∈I, pm1011_bit_isolated U l x)
      · intro x
        apply Finset.prod_nonneg
        intro l hl
        cases hx : x l <;> simp [pm1011_bernoulli_factor,hx,hp0,hp1]
      · exact fun x l hl he => ⟨l,hl,he⟩
      · intro x l r hl hr hl' hr'
        by_contra hne
        have hh : x l = true := by simpa using hl' l (hIU hl)
        have hh' : x l = false := by simpa [hne] using hr' l (hIU hl)
        simp [hh] at hh'

theorem pm1011_decreasing_records (b : ℕ → ℝ)
    (hb : ∀ x : ℝ, ∃ n : ℕ, b n < x) :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ b k < 0 ∧ b k ≤ b (k-1) := by
  classical
  intro N
  let Q := max N 1
  let t := -1 - ∑ j ∈ Finset.range Q, |b j|
  have ht0 : t < 0 := by
    have hnon : 0 ≤ ∑ j ∈ Finset.range Q, |b j| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [t]
    linarith
  have hbelow {j : ℕ} (hj : j<Q) : t < b j := by
    have ha : |b j| ≤ ∑ i ∈ Finset.range Q, |b i| :=
      Finset.single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hj)
    have hneg : -|b j| ≤ b j := neg_abs_le _
    dsimp [t]
    linarith
  have hex : ∃ k : ℕ, b k < t := hb t
  let k := Nat.find hex
  have hk : b k < t := Nat.find_spec hex
  have hkQ : Q ≤ k := le_of_not_gt (fun h => not_lt_of_ge (hbelow h).le hk)
  have hk1 : 1 ≤ k := (le_max_right N 1).trans hkQ
  refine ⟨k,(le_max_left N 1).trans hkQ,hk1,hk.trans ht0,?_⟩
  have hpred : k-1 < k := Nat.sub_lt (by omega) (by norm_num)
  have hbpred : ¬b (k-1)<t := Nat.find_min hex hpred
  exact hk.le.trans (le_of_not_gt hbpred)

theorem pm1011_record_f_difference (k : ℕ) (hk : 2 ≤ k) :
    (k:ℝ)^2*Real.log (k:ℝ) - ((k-1:ℕ):ℝ)^2*Real.log ((k-1:ℕ):ℝ) ≤
      2*(k:ℝ)*Real.log (k:ℝ) + (k:ℝ) := by
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hj : (0:ℝ) < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0<k-1 by omega)
  have hcast : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by exact Nat.cast_sub (show 1≤k by omega)
  have hlog : Real.log ((k:ℝ)/((k-1:ℕ):ℝ)) ≤ 1/((k-1:ℕ):ℝ) := by
    have he : (k:ℝ)/((k-1:ℕ):ℝ)-1=1/((k-1:ℕ):ℝ) := by
      have eq : (k:ℝ) = ((k-1:ℕ):ℝ)+1 := by linarith
      nth_rw 1 [eq]
      rw [add_div,div_self hj.ne']
      ring
    rw [← he]
    exact Real.log_le_sub_one_of_pos (div_pos hk0 hj)
  rw [Real.log_div hk0.ne' hj.ne'] at hlog
  calc
    _ = ((k:ℝ)^2-((k-1:ℕ):ℝ)^2)*Real.log (k:ℝ) +
        ((k-1:ℕ):ℝ)^2*(Real.log (k:ℝ)-Real.log ((k-1:ℕ):ℝ)) := by ring
    _ ≤ 2*(k:ℝ)*Real.log (k:ℝ) + ((k-1:ℕ):ℝ)^2*(1/((k-1:ℕ):ℝ)) := by
      apply add_le_add
      · have he : (k:ℝ)^2-((k-1:ℕ):ℝ)^2 = 2*(k:ℝ)-1 := by rw [hcast]; ring
        rw [he]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (Real.log_nonneg hk1)
      · exact mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ ≤ _ := by
      have he : ((k-1:ℕ):ℝ)^2*(1/((k-1:ℕ):ℝ))=((k-1:ℕ):ℝ) := by field_simp [hj.ne']
      rw [he,hcast]
      linarith

theorem pm1011_neighborhood_sum_indicator {V : Type*} [DecidableEq V]
    (U S : Finset V) (hSU : S⊆U) (f : V→ℝ) :
    (∑ v ∈ S, f v) = ∑ v ∈ U, if v∈S then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  have he : U.filter (fun v => v∈S) = S := by
    ext v
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hSU h,h⟩⟩
  rw [he]

theorem pm1011_weighted_common_incidence {V : Type*} [DecidableEq V]
    (U : Finset V) (N : V → Finset V) (Nsub : ∀ u, N u⊆U)
    (hsym : ∀ u v, v∈N u ↔ u∈N v) (f : V → V → ℝ) :
    (∑ u ∈ U, ∑ v ∈ N u, ∑ w ∈ N u, f w v) =
       ∑ v ∈ U, ∑ w ∈ U, ((N w ∩ N v).card:ℝ)*f w v := by
  classical
  let a := fun u v w => if v∈N u ∧ w∈N u then f w v else 0
  have hrow (u : V) : (∑ v ∈ N u, ∑ w ∈ N u, f w v) =
      ∑ v ∈ U, ∑ w ∈ U, a u v w := by
    rw [pm1011_neighborhood_sum_indicator U (N u) (Nsub u)]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases he : v∈N u
    · simp only [he,if_pos,true_and,a]
      exact pm1011_neighborhood_sum_indicator U (N u) (Nsub u) (fun w => f w v)
    · simp [a,he]
  have hcol (v w : V) : (∑ u ∈ U, a u v w) = ((N w ∩ N v).card:ℝ)*f w v := by
    have hsub : N w ∩ N v ⊆ U := fun x hx => Nsub w (Finset.mem_inter.mp hx).1
    calc
      _ = ∑ u ∈ U, if u∈N w∩N v then f w v else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        simp only [a,Finset.mem_inter,hsym u v,hsym u w,and_comm]
      _ = ∑ _u ∈ N w∩N v, f w v := (pm1011_neighborhood_sum_indicator U _ hsub _).symm
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = ∑ u ∈ U, ∑ v ∈ U, ∑ w ∈ U, a u v w :=
      Finset.sum_congr rfl (fun u _ => hrow u)
    _ = ∑ v ∈ U, ∑ u ∈ U, ∑ w ∈ U, a u v w := Finset.sum_comm
    _ = ∑ v ∈ U, ∑ w ∈ U, ∑ u ∈ U, a u v w :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => hcol v w))

theorem pm1011_weighted_count_with_cutoff {V : Type*} (U : Finset V) (N : V → Finset V)
    (a : V → ℝ) (μ r : V → V → ℝ) (D k m τ M : ℝ) (hk : 0 < k) (hτ : 0 ≤ τ)
    (hD : 0 ≤ D) (hcap : (U.card:ℝ) ≤ m) (hdeg : ∀ u∈U, (N u).card ≤ D)
    (ha : ∀ u, 0 ≤ a u) (hμ : ∀ u v, μ u v ≤ a u) (hr : ∀ u v, 0 ≤ r u v)
    (hgood : ∀ u v, τ/k ≤ μ u v → (1/2:ℝ) ≤ r u v)
    (hM : M ≤ ∑ u ∈ U, ∑ v ∈ N u, μ u v) :
    (1/2:ℝ)*(M-m*D*(τ/k)) ≤ ∑ u ∈ U, a u * ∑ v ∈ N u, r u v := by
  classical
  have hτ' : 0 ≤ τ/k := div_nonneg hτ hk.le
  have hpair (u v : V) : (1/2:ℝ)*(μ u v-τ/k) ≤ a u*r u v := by
    by_cases hv : τ/k ≤ μ u v
    · calc
        _ ≤ (1/2:ℝ)*μ u v := by nlinarith only [hτ']
        _ ≤ (1/2:ℝ)*a u := mul_le_mul_of_nonneg_left (hμ u v) (by norm_num)
        _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgood u v hv) (ha u)
    · have hle : μ u v ≤ τ/k := le_of_lt (lt_of_not_ge hv)
      exact le_trans (by linarith) (mul_nonneg (ha u) (hr u v))
  have hcard : (∑ u ∈ U,(N u).card : ℝ) ≤ m*D := by
    calc
      _ ≤ ∑ u ∈ U,D := Finset.sum_le_sum hdeg
      _ = (U.card:ℝ)*D := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcap hD
  have hdiscard : (∑ u ∈ U, ∑ _v ∈ N u, τ/k) ≤ m*D*(τ/k) := by
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hcard hτ'
  have hmass : M-m*D*(τ/k)≤∑ u ∈ U,∑ v ∈ N u,(μ u v-τ/k) := by
    simp only [Finset.sum_sub_distrib]
    linarith
  calc
    _ ≤ (1/2:ℝ)*(∑ u ∈ U, ∑ v ∈ N u, (μ u v-τ/k)) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = ∑ u ∈ U, ∑ v ∈ N u, (1/2:ℝ)*(μ u v-τ/k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      exact Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u hu
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v hv => hpair u v)

noncomputable def pm1011_event_mass {Ω : Type*} [Fintype Ω]
    (p : Ω→ℝ) (E : Ω→Prop) : ℝ :=
  ∑ x : Ω, @ite ℝ (E x) (Classical.propDecidable _) (p x) 0

theorem pm1011_event_mass_congr {Ω : Type*} [Fintype Ω]
    (p : Ω→ℝ) (E F : Ω→Prop) (h : ∀ x,E x ↔ F x) :
    pm1011_event_mass p E = pm1011_event_mass p F := by
  classical
  unfold pm1011_event_mass
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : E x
  · simp [he,(h x).1 he]
  · have hf : ¬F x := fun ht => he ((h x).2 ht)
    simp [he,hf]

theorem pm1011_mass_restrict_bits {L : Type*} [Fintype L] [DecidableEq L]
    (p : L→ℝ) (S : Finset L) (val : L→Bool) :
    pm1011_event_mass (pm1011_independent_bits_weight p) (fun x => ∀ l∈S,x l=val l) =
      ∏ l ∈ S, pm1011_bernoulli_factor (p l) (val l) := by
  classical
  unfold pm1011_event_mass pm1011_independent_bits_weight
  calc
    _ = ∑ x : L→Bool, if ∀ l∈S,x l=val l then ∏ l, pm1011_bernoulli_factor (p l) (x l) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : ∀ l∈S,x l=val l <;> simp [h]
    _ = _ := pm1011_bernoulli_restriction p S val

theorem pm1011_fair_bit_pattern {L : Type*} [Fintype L] [DecidableEq L]
    (S : Finset L) (val : L→Bool) :
    pm1011_event_mass (pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ)))
       (fun x => ∀ l∈S,x l=val l) = (1/2:ℝ)^S.card := by
  rw [pm1011_mass_restrict_bits]
  calc
    _ = ∏ l∈S, (1/2:ℝ) := by
      apply Finset.prod_congr rfl
      intro l hl
      cases val l <;> norm_num [pm1011_bernoulli_factor]
    _ = _ := Finset.prod_const _

def pm1011_bit_select {L : Type*} (o f : L) (x : L→Bool) : Prop :=
  x o = true ∧ x f = false

theorem pm1011_single_prefixed_mask {L : Type*} [Fintype L] [DecidableEq L]
    (o f : L) (h : o≠f) :
    pm1011_event_mass (pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ)))
      (pm1011_bit_select o f) = 1/4 := by
  classical
  let P := pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ))
  calc
    _ = pm1011_event_mass P (fun x => ∀ l ∈ ({o,f}:Finset L), x l=decide (l=o)) := by
      apply pm1011_event_mass_congr
      intro x
      simp [pm1011_bit_select,h,h.symm]
    _ = _ := by
      rw [pm1011_fair_bit_pattern]
      norm_num [h]

theorem pm1011_pair_prefixed_mask {L : Type*} [Fintype L] [DecidableEq L]
    (o₁ f₁ o₂ f₂ : L) (h₁ : o₁≠f₁) (h₂ : o₂≠f₂) (hoo : o₁≠o₂) (hff : f₁≠f₂) :
    pm1011_event_mass (pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ)))
      (fun x => pm1011_bit_select o₁ f₁ x ∧ pm1011_bit_select o₂ f₂ x) =
        (if o₁=f₂ ∨ o₂=f₁ then 0 else 1/16) := by
  classical
  let P := pm1011_independent_bits_weight (fun _ : L => (1/2:ℝ))
  by_cases h : o₁=f₂ ∨ o₂=f₁
  · rw [if_pos h]
    have he : ∀ x : L→Bool, (pm1011_bit_select o₁ f₁ x ∧ pm1011_bit_select o₂ f₂ x) ↔ False := by
      intro x
      constructor
      · intro hx
        rcases h with he | he
        · have ht : x f₂=true := he ▸ hx.1.1
          rw [hx.2.2] at ht
          contradiction
        · have ht : x f₁=true := he ▸ hx.2.1
          rw [hx.1.2] at ht
          contradiction
      · exact False.elim
    rw [pm1011_event_mass_congr P _ _ he]
    simp [pm1011_event_mass]
  · rw [if_neg h]
    obtain ⟨h₁₂,h₂₁⟩ := not_or.mp h
    have h₂₁' : f₁ ≠ o₂ := fun he => h₂₁ he.symm
    have h₁₂' : f₂ ≠ o₁ := fun he => h₁₂ he.symm
    let S : Finset L := {o₁,f₁,o₂,f₂}
    let val := fun l => decide (l=o₁ ∨ l=o₂)
    have he : ∀ x : L→Bool, (pm1011_bit_select o₁ f₁ x ∧ pm1011_bit_select o₂ f₂ x) ↔
        (∀ l∈S,x l=val l) := by
      intro x
      simp [pm1011_bit_select,S,val,h₁.symm,h₂.symm,h₂₁',h₁₂',and_assoc]
    calc
      _ = pm1011_event_mass P (fun x => ∀ l∈S, x l=val l) := pm1011_event_mass_congr P _ _ he
      _ = (1/2:ℝ)^S.card := pm1011_fair_bit_pattern S val
      _ = _ := by norm_num [S,h₁,h₂,hoo,hff,h₁₂,h₂₁',Finset.card_insert_of_notMem]

theorem pm1011_repeat_mask_event {Ω : Type*} [Fintype Ω]
    (p : Ω→ℝ) (E : Ω→Prop) (R : ℕ) :
    pm1011_event_mass (fun x : Fin R→Ω => ∏ i : Fin R,p (x i))
      (fun x => ∀ i : Fin R, E (x i)) = (pm1011_event_mass p E)^R := by
  classical
  unfold pm1011_event_mass
  exact (pm1011_finite_coordinate_restriction (fun _ : Fin R => p) (fun _ : Fin R => E)).trans (by simp)

theorem pm1011_affine_weighted_marginal {Ω : Type*} [Fintype Ω]
    (p : Ω→ℝ) (E : Ω→Prop) (x f : Ω→ℝ) (A h e mass : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hh : 0 ≤ h)
    (hLocal : ∀ ω, E ω → A+h*(e-x ω) ≤ f ω)
    (hMass : pm1011_event_mass p E = mass)
    (hMean : pm1011_event_mass (fun ω => p ω*x ω) E ≤ e*mass) :
    A*mass ≤ pm1011_event_mass (fun ω => p ω*f ω) E := by
  classical
  have ht : (A+h*e)*pm1011_event_mass p E -
        h*pm1011_event_mass (fun ω => p ω*x ω) E ≤
      pm1011_event_mass (fun ω => p ω*f ω) E := by
    unfold pm1011_event_mass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro ω hω
    by_cases hE : E ω
    · simp only [if_pos hE]
      calc
        _ = p ω*(A+h*(e-x ω)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLocal ω hE) (hp ω)
    · simp [hE]
  rw [hMass] at ht
  have hb := mul_le_mul_of_nonneg_left hMean hh
  linarith

theorem pm1011_codegree_rows {V : Type*} [DecidableEq V]
    (U : Finset V) (N : V→Finset V) (hSub : ∀ v, N v⊆U)
    (hSym : ∀ v u, u∈N v ↔ v∈N u) (w : V) :
    (∑ x ∈ U, ((N w∩N x).card:ℝ)) = ∑ u ∈ N w, ((N u).card:ℝ) := by
  classical
  have hR (x : V) : ((N w∩N x).card:ℝ) = ∑ u∈N w, if u∈N x then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    have he : (N w).filter (fun u => u∈N x) = N w∩N x := by ext u; simp
    rw [he]
    simp
  simp only [hR]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp_rw [hSym _ u]
  rw [← pm1011_neighborhood_sum_indicator U (N u) (hSub u) (fun _ => (1:ℝ))]
  simp

theorem pm1011_uniform_or_macro {V : Type*}
    (U : Finset V) (lam : V→ℝ) (c : V→V→ℝ) (cut req M : ℝ) (hcut : 0 ≤ cut)
    (hlam : ∀ w∈U, 0 ≤ lam w)
    (hFull : req*(U.card:ℝ)+M ≤ ∑ w∈U, lam w * ∑ x∈U,c w x) :
    (∃ x∈U, req ≤ ∑ w∈U, lam w * min (c w x) cut) ∨
      M ≤ ∑ w∈U, lam w * ∑ x∈U, if cut ≤ c w x then c w x else 0 := by
  classical
  by_cases h : ∃ x∈U, req ≤ ∑ w∈U, lam w * min (c w x) cut
  · exact Or.inl h
  · right
    have hpoint (w x : V) : c w x ≤ min (c w x) cut + (if cut ≤ c w x then c w x else 0) := by
      by_cases hc : cut ≤ c w x
      · rw [if_pos hc,min_eq_right hc]
        linarith
      · rw [if_neg hc,min_eq_left (le_of_lt (lt_of_not_ge hc)),add_zero]
    have hclip : (∑ w∈U, ∑ x∈U, lam w * min (c w x) cut) ≤ req*(U.card:ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _x∈U,req := Finset.sum_le_sum (fun x hx => (lt_of_not_ge (fun he => h ⟨x,hx,he⟩)).le)
        _ = _ := by simp [mul_comm]
    have hf : (∑ w∈U,lam w * ∑ x∈U,c w x) ≤
        (∑ w∈U, ∑ x∈U,lam w*min (c w x) cut) +
          (∑ w∈U,lam w * ∑ x∈U, if cut ≤ c w x then c w x else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w hw
      apply Finset.sum_le_sum
      intro x hx
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hpoint w x) (hlam w hw)
    linarith

theorem pm1011_event_mass_product {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (p : Ω→ℝ) (q : Ω'→ℝ) (E : Ω→Ω'→Prop) :
    pm1011_event_mass (fun x : Ω×Ω' => p x.1*q x.2) (fun x => E x.1 x.2) =
      ∑ x : Ω,p x * pm1011_event_mass q (E x) := by
  classical
  unfold pm1011_event_mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h : E x y <;> simp [h]

theorem pm1011_event_mass_complement {Ω : Type*} [Fintype Ω]
    (p : Ω→ℝ) (E : Ω→Prop) :
    pm1011_event_mass p (fun x=>¬E x) = (∑ x,p x)-pm1011_event_mass p E := by
  classical
  unfold pm1011_event_mass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : E x <;> simp [h]

end PM1011FinalPart0
end ProofMeshHelpers
end ProofMesh.Node_p1011_pm_high_rich_walk_slack_20261209_v1
