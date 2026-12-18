import Mathlib

namespace MidpointProof

lemma sum_ite_one_eq_card {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ i : α, if P i then (1 : ZMod 3) else 0) =
      ((Finset.univ.filter P).card : ZMod 3) := by
  classical
  rw [← Finset.sum_filter]
  simp [Finset.sum_const]

lemma zmod3_ne_zero_pm_one (x : ZMod 3) (hx : x ≠ 0) : x = 1 ∨ x = -1 := by
  fin_cases x
  · exact absurd rfl hx
  · left; rfl
  · right; change (2 : ZMod 3) = -1; decide

lemma zmod3_add_three_eq_zero {a b c : ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b + c = 0) :
    a = b ∧ b = c := by
  rcases zmod3_ne_zero_pm_one a ha with ha1 | ha1 <;>
  rcases zmod3_ne_zero_pm_one b hb with hb1 | hb1 <;>
  rcases zmod3_ne_zero_pm_one c hc with hc1 | hc1
  all_goals
    rw [ha1, hb1, hc1] at h ⊢
  all_goals first
    | (exfalso; revert h; decide)
    | (constructor <;> decide)

end MidpointProof

theorem Conjectures.PerfectFactorsSixtyFour.MidpointBalanceCertificates : (
by
    classical
    exact ∀ (I V : Type) [Fintype I] [Fintype V]
      (E : I → Bool → Finset V) (b : I → Bool),
      let M := fun (v : V) (i : I) =>
        if v ∈ E i false then (1 : ZMod 3)
        else if v ∈ E i true then -1 else 0
      let h := fun i : I => if b i then (-1 : ZMod 3) else 1
      let balanced := ∀ v : V, (Finset.univ.filter (fun i : I => v ∈ E i (b i))).card = 2
      let r := fun (w : V → ZMod 3) (i : I) => ∑ v : V, w v * M v i
      let supp := fun w : V → ZMod 3 => Finset.univ.filter (fun i : I => r w i ≠ 0)
      (∀ i a, (E i a).card = 2) →
      (∀ i, Disjoint (E i false) (E i true)) →
      (∀ v : V, (Finset.univ.filter
        (fun i : I => v ∈ E i false ∪ E i true)).card = 4) →
        (balanced ↔ ∀ v, (∑ i : I, M v i * h i) = 0) ∧
        (balanced → ∀ w : V → ZMod 3,
          (∀ i : I, supp w ≠ {i}) ∧
          (∀ i j : I, i ≠ j → supp w = {i,j} →
            r w i * h i = -(r w j * h j)) ∧
          ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → supp w = {i,j,k} →
            r w i * h i = r w j * h j ∧ r w j * h j = r w k * h k)
) := by
  classical
  intro I V _ _ E b
  dsimp only
  intro hcard hdisj hdeg
  let M : V → I → ZMod 3 := fun v i =>
    if v ∈ E i false then (1 : ZMod 3)
    else if v ∈ E i true then -1 else 0
  let h : I → ZMod 3 := fun i => if b i then (-1 : ZMod 3) else 1
  let bal : Prop := ∀ v : V,
    (Finset.univ.filter (fun i : I => v ∈ E i (b i))).card = 2
  let r : (V → ZMod 3) → I → ZMod 3 := fun w i => ∑ v : V, w v * M v i
  let supp : (V → ZMod 3) → Finset I := fun w =>
    Finset.univ.filter (fun i : I => r w i ≠ 0)
  change (bal ↔ ∀ v : V, (∑ i : I, M v i * h i) = 0) ∧
    (bal → ∀ w : V → ZMod 3,
      (∀ i : I, supp w ≠ {i}) ∧
      (∀ i j : I, i ≠ j → supp w = {i, j} →
        r w i * h i = -(r w j * h j)) ∧
      ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → supp w = {i, j, k} →
        r w i * h i = r w j * h j ∧ r w j * h j = r w k * h k)

  have hterm : ∀ (v : V) (i : I),
      M v i * h i =
        (if v ∈ E i (b i) then (1 : ZMod 3) else 0) -
          (if v ∈ E i (Bool.not (b i)) then (1 : ZMod 3) else 0) := by
    intro v i
    have hdis := hdisj i
    cases hb : b i
    · simp only [h, hb, Bool.not_false, M]
      by_cases hf : v ∈ E i false
      · have ht : v ∉ E i true := by
          intro ht
          exact Finset.disjoint_left.mp hdis hf ht
        simp [hf, ht]
      · by_cases ht : v ∈ E i true
        · simp [hf, ht]
        · simp [hf, ht]
    · simp only [h, hb, Bool.not_true, M]
      by_cases hf : v ∈ E i false
      · have ht : v ∉ E i true := by
          intro ht
          exact Finset.disjoint_left.mp hdis hf ht
        simp [hf, ht]
      · by_cases ht : v ∈ E i true
        · simp [hf, ht]
        · simp [hf, ht]

  have hpart : ∀ v : V,
      (Finset.univ.filter (fun i : I => v ∈ E i (b i))).card +
      (Finset.univ.filter (fun i : I => v ∈ E i (Bool.not (b i)))).card = 4 := by
    intro v
    let Ssel : Finset I := Finset.univ.filter (fun i => v ∈ E i (b i))
    let Sun : Finset I := Finset.univ.filter (fun i => v ∈ E i (Bool.not (b i)))
    let Stot : Finset I := Finset.univ.filter (fun i => v ∈ E i false ∪ E i true)
    have hunion : Ssel ∪ Sun = Stot := by
      ext i
      simp only [Ssel, Sun, Stot, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases hb : b i <;> simp [hb, or_comm]
    have hdisj_filters : Disjoint Ssel Sun := by
      rw [Finset.disjoint_left]
      intro i hi hj
      have hi' : v ∈ E i (b i) := by simpa [Ssel] using hi
      have hj' : v ∈ E i (Bool.not (b i)) := by simpa [Sun] using hj
      cases hb : b i
      · simp [hb] at hi' hj'
        exact Finset.disjoint_left.mp (hdisj i) hi' hj'
      · simp [hb] at hi' hj'
        exact Finset.disjoint_left.mp (hdisj i) hj' hi'
    have hcard_union := Finset.card_union_of_disjoint hdisj_filters
    rw [hunion] at hcard_union
    have htot : Stot.card = 4 := by simpa [Stot] using hdeg v
    have hcard_sum : Ssel.card + Sun.card = 4 := by
      rw [← hcard_union]
      exact htot
    simpa [Ssel, Sun] using hcard_sum

  have hsum_identity : ∀ v : V,
      (∑ i : I, M v i * h i) =
        ((Finset.univ.filter (fun i : I => v ∈ E i (b i))).card : ZMod 3) -
        ((Finset.univ.filter (fun i : I => v ∈ E i (Bool.not (b i)))).card : ZMod 3) := by
    intro v
    calc (∑ i : I, M v i * h i)
        = ∑ i : I, ((if v ∈ E i (b i) then (1 : ZMod 3) else 0) -
            (if v ∈ E i (Bool.not (b i)) then (1 : ZMod 3) else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterm v i
      _ = (∑ i : I, if v ∈ E i (b i) then (1 : ZMod 3) else 0) -
          (∑ i : I, if v ∈ E i (Bool.not (b i)) then (1 : ZMod 3) else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = _ := by
          rw [MidpointProof.sum_ite_one_eq_card, MidpointProof.sum_ite_one_eq_card]

  have hfirst : bal ↔ ∀ v : V, (∑ i : I, M v i * h i) = 0 := by
    constructor
    · intro hb v
      rw [hsum_identity v]
      have hsv : (Finset.univ.filter (fun i : I => v ∈ E i (b i))).card = 2 := hb v
      have hsun : (Finset.univ.filter (fun i : I => v ∈ E i (Bool.not (b i)))).card = 2 := by
        have := hpart v
        omega
      rw [hsv, hsun]
      decide
    · intro hsum v
      have hv := hsum v
      rw [hsum_identity v] at hv
      set S := (Finset.univ.filter (fun i : I => v ∈ E i (b i))).card
      set T := (Finset.univ.filter (fun i : I => v ∈ E i (Bool.not (b i)))).card
      change (S : ZMod 3) - (T : ZMod 3) = 0 at hv
      have hST : S + T = 4 := by simpa [S, T] using hpart v
      have hSle : S ≤ 4 := by omega
      have hT : T = 4 - S := by omega
      rw [hT] at hv
      have hS : S = 2 := by
        interval_cases S
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
        · rfl
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
      simpa [S] using hS

  have hsecond : bal → ∀ w : V → ZMod 3,
      (∀ i : I, supp w ≠ {i}) ∧
      (∀ i j : I, i ≠ j → supp w = {i, j} →
        r w i * h i = -(r w j * h j)) ∧
      ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → supp w = {i, j, k} →
        r w i * h i = r w j * h j ∧ r w j * h j = r w k * h k := by
    intro hb w
    have hbal_sum : ∀ v : V, (∑ i : I, M v i * h i) = 0 := hfirst.mp hb
    have hsum_zero : (∑ i : I, r w i * h i) = 0 := by
      calc (∑ i : I, r w i * h i)
          = ∑ i : I, ∑ v : V, w v * M v i * h i := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp [r]
            rw [Finset.sum_mul]
        _ = ∑ v : V, ∑ i : I, w v * M v i * h i := Finset.sum_comm
        _ = ∑ v : V, w v * (∑ i : I, M v i * h i) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro v _
            rw [hbal_sum v, mul_zero]

    have hsum_to_supp : (∑ k : I, r w k * h k) =
        ∑ k ∈ supp w, r w k * h k := by
      dsimp [supp]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : r w k = 0 <;> simp [hk]

    have hhi : ∀ i : I, h i ≠ 0 := by
      intro i
      cases hb' : b i <;> simp [h, hb']

    have hno_single : ∀ i : I, supp w ≠ {i} := by
      intro i hi
      have hsum_i : (∑ j : I, r w j * h j) = r w i * h i := by
        exact Finset.sum_eq_single i
          (fun j _ hji => by
            have hjnot : j ∉ supp w := by rw [hi]; simp [hji]
            have hzero : r w j = 0 := by
              by_contra hne
              exact hjnot (by dsimp [supp]; simp [hne])
            rw [hzero, zero_mul])
          (fun hnot => absurd (Finset.mem_univ i) hnot)
      rw [hsum_i] at hsum_zero
      have hrwi : r w i = 0 :=
        (mul_eq_zero.mp hsum_zero).resolve_right (hhi i)
      have himem : i ∈ supp w := by
        rw [hi]; simp
      have hne : r w i ≠ 0 := by
        have := himem
        dsimp [supp] at this
        simpa using this
      exact hne hrwi

    have hpairs : ∀ i j : I, i ≠ j → supp w = {i, j} →
        r w i * h i = -(r w j * h j) := by
      intro i j hij hsij
      have hsum_pair : (∑ k : I, r w k * h k) =
          r w i * h i + r w j * h j := by
        rw [hsum_to_supp, hsij, Finset.sum_pair hij]
      have hsum := hsum_zero
      rw [hsum_pair] at hsum
      calc r w i * h i
          = (r w i * h i + r w j * h j) - r w j * h j := by abel
        _ = 0 - r w j * h j := by rw [hsum]
        _ = -(r w j * h j) := by abel

    have htriples : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
        supp w = {i, j, k} →
        r w i * h i = r w j * h j ∧ r w j * h j = r w k * h k := by
      intro i j k hij hik hjk hsijk
      have hsum_triple : (∑ l : I, r w l * h l) =
          r w i * h i + r w j * h j + r w k * h k := by
        rw [hsum_to_supp, hsijk]
        rw [show ({i, j, k} : Finset I) = insert i (insert j {k}) from rfl]
        rw [Finset.sum_insert (by simp [hij, hik]),
            Finset.sum_insert (by simp [hjk]),
            Finset.sum_singleton]
        abel
      have hsum3 := hsum_zero
      rw [hsum_triple] at hsum3
      have hri : r w i ≠ 0 := by
        have him : i ∈ supp w := by rw [hsijk]; simp
        have := him
        dsimp [supp] at this
        simpa using this
      have hrj : r w j ≠ 0 := by
        have him : j ∈ supp w := by rw [hsijk]; simp
        have := him
        dsimp [supp] at this
        simpa using this
      have hrk : r w k ≠ 0 := by
        have him : k ∈ supp w := by rw [hsijk]; simp
        have := him
        dsimp [supp] at this
        simpa using this
      have hAi : r w i * h i ≠ 0 := mul_ne_zero hri (hhi i)
      have hAj : r w j * h j ≠ 0 := mul_ne_zero hrj (hhi j)
      have hAk : r w k * h k ≠ 0 := mul_ne_zero hrk (hhi k)
      exact MidpointProof.zmod3_add_three_eq_zero hAi hAj hAk hsum3

    exact ⟨hno_single, hpairs, htriples⟩

  exact ⟨hfirst, hsecond⟩
