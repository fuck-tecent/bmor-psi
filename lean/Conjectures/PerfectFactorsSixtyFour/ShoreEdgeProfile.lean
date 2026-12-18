import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

namespace PF64Shore

abbrev X := Fin 32 × Bool

def flip : Equiv.Perm X where
  toFun := fun z => (z.1, !z.2)
  invFun := fun z => (z.1, !z.2)
  left_inv := by
    intro z
    rcases z with ⟨x, b⟩
    cases b <;> simp
  right_inv := by
    intro z
    rcases z with ⟨x, b⟩
    cases b <;> simp

def joined (f g : X → X) : Prop :=
  ∀ c : X → Bool, (∀ x, c (f x) = c x) → (∀ x, c (g x) = c x) →
    ∀ x y, c x = c y

lemma invariant_perm_isCycle {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (p : Equiv.Perm α)
    (h : ∀ c : α → Bool, (∀ x, c (p x) = c x) → ∀ x y, c x = c y) :
    p.IsCycle ∧ ∀ x, p x ≠ x := by
  have hno : ∀ x, p x ≠ x := by
    intro x hx
    obtain ⟨y, hy⟩ := exists_ne x
    let c : α → Bool := fun z => decide (z = x)
    have hc : ∀ z, c (p z) = c z := by
      intro z
      by_cases hz : z = x
      · subst z
        simp [c, hx]
      · have hpz : p z ≠ x := by
          intro hp
          apply hz
          apply p.injective
          rw [hp, hx]
        simp [c, hz, hpz]
    have := h c hc y x
    simp [c, hy] at this
  obtain ⟨x0, _⟩ := exists_pair_ne α
  have hsame : ∀ y, p.SameCycle x0 y := by
    intro y
    by_contra hy
    let c : α → Bool := fun z => decide (p.SameCycle x0 z)
    have hc : ∀ z, c (p z) = c z := by
      intro z
      simp [c, Equiv.Perm.sameCycle_apply_right]
    have := h c hc x0 y
    simp [c, hy, Equiv.Perm.SameCycle.rfl] at this
  refine ⟨⟨x0, hno x0, ?_⟩, hno⟩
  intro y _
  exact hsame y



noncomputable def permLeft (mi : Equiv.Perm X)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true) : Equiv.Perm (Fin 32) :=
  Equiv.ofBijective (fun x : Fin 32 => (mi (x, false)).1) <| by
    have hinj : Function.Injective (fun x : Fin 32 => (mi (x, false)).1) := by
      intro x y hxy
      have hpair : mi (x, false) = mi (y, false) := by
        apply Prod.ext
        · exact hxy
        · rw [hL x, hL y]
      exact congrArg Prod.fst (mi.injective hpair)
    exact Finite.injective_iff_bijective.mp hinj

lemma permLeft_apply (mi : Equiv.Perm X)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true) (x : Fin 32) :
    permLeft mi hL x = (mi (x, false)).1 := rfl

lemma mi_left_eq (mi : Equiv.Perm X)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true) (x : Fin 32) :
    mi (x, false) = (permLeft mi hL x, true) := by
  apply Prod.ext
  · rfl
  · exact hL x

lemma mi_right_eq (mi : Equiv.Perm X) (hmi : Function.Involutive mi)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true) (x : Fin 32) :
    mi (x, true) = ((permLeft mi hL).symm x, false) := by
  have h1 : mi ((permLeft mi hL).symm x, false) = (x, true) := by
    apply Prod.ext
    · rw [← permLeft_apply mi hL ((permLeft mi hL).symm x)]
      exact Equiv.apply_symm_apply (permLeft mi hL) x
    · exact hL ((permLeft mi hL).symm x)
  have h2 := hmi ((permLeft mi hL).symm x, false)
  rw [h1] at h2
  exact h2

lemma invariant_of_joined_flip (mi : Equiv.Perm X) (hmi : Function.Involutive mi)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true)
    (hj : joined flip mi) :
    ∀ c : Fin 32 → Bool,
      (∀ x, c (permLeft mi hL x) = c x) → ∀ x y, c x = c y := by
  intro c hc x y
  let cX : X → Bool := fun z => c z.1
  have hflip : ∀ z, cX (flip z) = cX z := by
    intro z
    rfl
  have hm : ∀ z, cX (mi z) = cX z := by
    intro z
    rcases z with ⟨z, b⟩
    cases b with
    | false =>
        have h := mi_left_eq mi hL z
        simpa [cX, h] using hc z
    | true =>
        have h := mi_right_eq mi hmi hL z
        simpa [cX, h] using (hc ((permLeft mi hL).symm z)).symm
  exact hj cX hflip hm (x, false) (y, false)

lemma invariant_of_joined_two (mi mj : Equiv.Perm X)
    (hmi : Function.Involutive mi) (hmj : Function.Involutive mj)
    (hLi : ∀ x : Fin 32, (mi (x, false)).2 = true)
    (hLj : ∀ x : Fin 32, (mj (x, false)).2 = true)
    (hjoin : joined mi mj) :
    ∀ c : Fin 32 → Bool,
      (∀ x, c ((permLeft mj hLj).symm (permLeft mi hLi x)) = c x) →
        ∀ x y, c x = c y := by
  intro c hc x y
  let pi := permLeft mi hLi
  let pj := permLeft mj hLj
  let q : Equiv.Perm (Fin 32) := pj.symm * pi
  have hq : ∀ z, c (q z) = c z := hc
  let cX : X → Bool := fun z => if z.2 then c (pi.symm z.1) else c z.1
  have hmi_inv : ∀ z, cX (mi z) = cX z := by
    intro z
    rcases z with ⟨z, b⟩
    cases b with
    | false =>
        have h := mi_left_eq mi hLi z
        simp [cX, h, pi]
    | true =>
        have h := mi_right_eq mi hmi hLi z
        simp [cX, h, pi]
  have hmj_inv : ∀ z, cX (mj z) = cX z := by
    intro z
    rcases z with ⟨z, b⟩
    cases b with
    | false =>
        have h := mi_left_eq mj hLj z
        have hqinv : c (q.symm z) = c z := by
          simpa using (hq (q.symm z)).symm
        have hsymm : q.symm z = pi.symm (pj z) := by
          change ((pj.symm * pi)⁻¹) z = _
          rw [mul_inv_rev]
          simp [Equiv.Perm.mul_apply]
        simpa [cX, h, hsymm] using hqinv
    | true =>
        have h := mi_right_eq mj hmj hLj z
        have hqpi : q (pi.symm z) = pj.symm z := by
          simp [q]
        have hqrel : c (pj.symm z) = c (pi.symm z) := by
          rw [← hqpi]
          exact hq (pi.symm z)
        simp [cX, h]
        exact hqrel
  exact hjoin cX hmi_inv hmj_inv (x, false) (y, false)

lemma left_to_right_of_count_zero (m : X → X) (k : ℕ)
    (hc : (Finset.univ.filter (fun x : Fin 32 => (m (x, false)).2 = false)).card = 2 * k)
    (hk : k = 0) : ∀ x : Fin 32, (m (x, false)).2 = true := by
  have hzero : (Finset.univ.filter (fun x : Fin 32 => (m (x, false)).2 = false)).card = 0 := by
    rw [hc, hk, Nat.mul_zero]
  have hempty : (Finset.univ.filter (fun x : Fin 32 => (m (x, false)).2 = false)) = ∅ :=
    Finset.card_eq_zero.mp hzero
  intro x
  have hx : x ∉ Finset.univ.filter (fun y : Fin 32 => (m (y, false)).2 = false) := by
    rw [hempty]
    simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  cases h : (m (x, false)).2 <;> simp_all

lemma sign_eq_neg_one_of_invariant (p : Equiv.Perm (Fin 32))
    (h : ∀ c : Fin 32 → Bool, (∀ x, c (p x) = c x) → ∀ x y, c x = c y) :
    Equiv.Perm.sign p = -1 := by
  obtain ⟨hcyc, hfix⟩ := invariant_perm_isCycle p h
  have hsupp : p.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hfix x]
  have hcard : p.support.card = 32 := by
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
  rw [Equiv.Perm.IsCycle.sign hcyc, hcard]
  norm_num

lemma sign_permLeft_of_zero (mi : Equiv.Perm X) (hmi : Function.Involutive mi)
    (hL : ∀ x : Fin 32, (mi (x, false)).2 = true)
    (hjoinD : joined flip mi) : Equiv.Perm.sign (permLeft mi hL) = -1 := by
  apply sign_eq_neg_one_of_invariant
  exact invariant_of_joined_flip mi hmi hL hjoinD

lemma sign_relative_of_zero_two (mi mj : Equiv.Perm X)
    (hmi : Function.Involutive mi) (hmj : Function.Involutive mj)
    (hLi : ∀ x : Fin 32, (mi (x, false)).2 = true)
    (hLj : ∀ x : Fin 32, (mj (x, false)).2 = true)
    (hjoin : joined mi mj) :
    Equiv.Perm.sign ((permLeft mj hLj).symm * permLeft mi hLi) = -1 := by
  apply sign_eq_neg_one_of_invariant
  exact invariant_of_joined_two mi mj hmi hmj hLi hLj hjoin

lemma at_most_one_zero (m : Fin 31 → X → X) (k : Fin 31 → ℕ)
    (hm_inv : ∀ i, Function.Involutive (m i))
    (hcnt : ∀ i : Fin 31,
      (Finset.univ.filter (fun x : Fin 32 => (m i (x, false)).2 = false)).card = 2 * k i)
    (hD : ∀ i, joined flip (m i))
    (hM : ∀ i j, i ≠ j → joined (m i) (m j)) :
    ∀ i j, i ≠ j → ¬ (k i = 0 ∧ k j = 0) := by
  intro i j hij hzeros
  have hLi_raw := left_to_right_of_count_zero (m i) (k i) (hcnt i) hzeros.1
  have hLj_raw := left_to_right_of_count_zero (m j) (k j) (hcnt j) hzeros.2
  let mi : Equiv.Perm X := (hm_inv i).toPerm (m i)
  let mj : Equiv.Perm X := (hm_inv j).toPerm (m j)
  have hmi_inv : Function.Involutive mi := by
    intro x
    simpa [mi, Function.Involutive.coe_toPerm] using hm_inv i x
  have hmj_inv : Function.Involutive mj := by
    intro x
    simpa [mj, Function.Involutive.coe_toPerm] using hm_inv j x
  have hLi : ∀ x : Fin 32, (mi (x, false)).2 = true := by
    intro x
    simpa [mi, Function.Involutive.coe_toPerm] using hLi_raw x
  have hLj : ∀ x : Fin 32, (mj (x, false)).2 = true := by
    intro x
    simpa [mj, Function.Involutive.coe_toPerm] using hLj_raw x
  have hjoinD_i : joined flip mi := by
    simpa [mi, Function.Involutive.coe_toPerm] using hD i
  have hjoinD_j : joined flip mj := by
    simpa [mj, Function.Involutive.coe_toPerm] using hD j
  have hjoin_ij : joined mi mj := by
    simpa [mi, mj, Function.Involutive.coe_toPerm] using hM i j hij
  have hsi := sign_permLeft_of_zero mi hmi_inv hLi hjoinD_i
  have hsj := sign_permLeft_of_zero mj hmj_inv hLj hjoinD_j
  have hsq := sign_relative_of_zero_two mi mj hmi_inv hmj_inv hLi hLj hjoin_ij
  have hcalc : Equiv.Perm.sign ((permLeft mj hLj).symm * permLeft mi hLi) = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, hsj, hsi]
    norm_num
  rw [hsq] at hcalc
  norm_num at hcalc

lemma sum_eq_one_unique {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ)
    (h : (∑ i, f i) = 1) :
    ∃ v, f v = 1 ∧ ∀ i, i ≠ v → f i = 0 := by
  classical
  have hex : ∃ v, f v ≠ 0 := by
    by_contra hnone
    have hall : ∀ i, f i = 0 := by
      intro i
      by_contra hi
      exact hnone ⟨i, hi⟩
    simp [hall] at h
  obtain ⟨v, hvne⟩ := hex
  have hvle : f v ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hv1 : f v = 1 := by omega
  have hrest : (∑ i ∈ Finset.univ.erase v, f i) = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
    rw [hv1, h] at hsplit
    omega
  refine ⟨v, hv1, ?_⟩
  intro i hi
  have hmem : i ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest i hmem

lemma all_one_of_sum_eq_card {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ)
    (hpos : ∀ i, 1 ≤ f i)
    (hsum : (∑ i, f i) = Fintype.card α) :
    ∀ i, f i = 1 := by
  let e : α → ℕ := fun i => f i - 1
  have hfe : ∀ i, f i = e i + 1 := by
    intro i
    have := hpos i
    dsimp [e]
    omega
  have hsum_e : (∑ i, e i) = 0 := by
    have h1 : (∑ i, f i) = (∑ i, e i) + Fintype.card α := by
      calc
        (∑ i, f i) = ∑ i : α, (e i + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hfe i
        _ = (∑ i, e i) + ∑ i : α, (1 : ℕ) := by rw [Finset.sum_add_distrib]
        _ = (∑ i, e i) + Fintype.card α := by simp
    omega
  intro i
  have hei : e i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum_e i (Finset.mem_univ _)
  have := hpos i
  dsimp [e] at hei
  omega

lemma sum_distribution_fin31 (k : Fin 31 → ℕ)
    (hsum : (∑ i, k i) = 31)
    (hzero : ∀ i j, i ≠ j → ¬ (k i = 0 ∧ k j = 0)) :
    (∀ i, k i = 1) ∨
      ∃ u v, u ≠ v ∧ k u = 0 ∧ k v = 2 ∧
        ∀ i, i ≠ u → i ≠ v → k i = 1 := by
  classical
  let Z : Finset (Fin 31) := Finset.univ.filter (fun i => k i = 0)
  have hZle : Z.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra huv
    exact hzero u v huv ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  have hZcases : Z.card = 0 ∨ Z.card = 1 := by omega
  rcases hZcases with hZ0 | hZ1
  · left
    apply all_one_of_sum_eq_card k
    · intro i
      by_contra hlt
      have hk0 : k i = 0 := by omega
      have hiZ : i ∈ Z := by simp [Z, hk0]
      have hZempty : Z = ∅ := Finset.card_eq_zero.mp hZ0
      rw [hZempty] at hiZ
      simp at hiZ
    · have hcard : Fintype.card (Fin 31) = 31 := by simp
      rw [hcard]
      exact hsum
  · right
    obtain ⟨u, hZeq⟩ := Finset.card_eq_one.mp hZ1
    have hku : k u = 0 := by
      have huZ : u ∈ Z := by
        rw [hZeq]
        simp
      exact (Finset.mem_filter.mp huZ).2
    have hpos_ne : ∀ i, i ≠ u → 1 ≤ k i := by
      intro i hiu
      by_contra hlt
      have hk0 : k i = 0 := by omega
      have hiZ : i ∈ Z := by simp [Z, hk0]
      rw [hZeq] at hiZ
      simp at hiZ
      exact hiu hiZ
    let S : Finset (Fin 31) := Finset.univ.erase u
    have hkS : (∑ i ∈ S, k i) = 31 := by
      have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ u)
      rw [hku] at hsplit
      have hkS' : (∑ i ∈ S, k i) = ∑ i, k i := by simpa using hsplit
      rw [hsum] at hkS'
      exact hkS'
    have hcardS : S.card = 30 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    have hsumS : (∑ i ∈ S, (k i - 1)) = 1 := by
      have hre : (∑ i ∈ S, k i) = (∑ i ∈ S, (k i - 1)) + S.card := by
        rw [show S.card = ∑ i ∈ S, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
        have := hpos_ne i hiu
        omega
      omega
    let e : Fin 31 → ℕ := fun i => if i = u then 0 else k i - 1
    have hsum_e : (∑ i, e i) = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u)
      have heu : e u = 0 := by simp [e]
      rw [heu, zero_add] at hsplit
      rw [← hsplit]
      calc
        (∑ i ∈ S, e i) = ∑ i ∈ S, (k i - 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
          simp [e, hiu]
        _ = 1 := hsumS
    obtain ⟨v, hev1, hev0⟩ := sum_eq_one_unique e hsum_e
    have hvu : v ≠ u := by
      intro h
      subst v
      have : e u = 0 := by simp [e]
      omega
    have hkv : k v = 2 := by
      have hvne : v ≠ u := hvu
      have hev : k v - 1 = 1 := by simpa [e, hvne] using hev1
      have := hpos_ne v hvne
      omega
    refine ⟨u, v, hvu.symm, hku, hkv, ?_⟩
    intro i hiu hiv
    have hie0 : e i = 0 := hev0 i hiv
    have heq : k i - 1 = 0 := by simpa [e, hiu] using hie0
    have := hpos_ne i hiu
    omega

end PF64Shore

theorem Conjectures.PerfectFactorsSixtyFour.ShoreEdgeProfile : (by
    classical
    exact ∀ (m : Fin 31 → Fin 32 × Bool → Fin 32 × Bool) (k : Fin 31 → ℕ),
      let D := fun x : Fin 32 × Bool => (x.1, Bool.not x.2)
      let joined := fun f g : Fin 32 × Bool → Fin 32 × Bool =>
        ∀ c : Fin 32 × Bool → Bool,
          (∀ x, c (f x) = c x) → (∀ x, c (g x) = c x) → ∀ x y, c x = c y
      (∀ i, Function.Involutive (m i) ∧ ∀ x, m i x ≠ x) →
      (∀ i, joined D (m i)) →
      (∀ i j, i ≠ j → joined (m i) (m j)) →
      (∀ i, (Finset.univ.filter (fun x : Fin 32 => (m i (x, false)).2 = false)).card =
        2 * k i) →
      (∑ i, k i) = 31 →
        ((∀ i, k i = 1) ∨
          ∃ u v, u ≠ v ∧ k u = 0 ∧ k v = 2 ∧
            ∀ i, i ≠ u → i ≠ v → k i = 1) ∧
        ∀ j, (∀ i, k i ≤ k j) → ∀ i, i ≠ j → k i ≤ 1) := by
  intro m k
  dsimp only
  intro hm hD hM hcnt hsum
  have hm_inv : ∀ i, Function.Involutive (m i) := fun i => (hm i).1
  have hD' : ∀ i, PF64Shore.joined PF64Shore.flip (m i) := by
    intro i
    simpa [PF64Shore.joined, PF64Shore.flip] using hD i
  have hM' : ∀ i j, i ≠ j → PF64Shore.joined (m i) (m j) := by
    intro i j hij
    simpa [PF64Shore.joined] using hM i j hij
  have hzero : ∀ i j, i ≠ j → ¬ (k i = 0 ∧ k j = 0) :=
    PF64Shore.at_most_one_zero m k hm_inv hcnt hD' hM'
  have hdist := PF64Shore.sum_distribution_fin31 k hsum hzero
  constructor
  · exact hdist
  · intro j hmax i hij
    rcases hdist with hall | ⟨u, v, huv, hku, hkv, hrest⟩
    · rw [hall i]
    · have hmaxv : k v ≤ k j := hmax v
      rw [hkv] at hmaxv
      have hju : j ≠ u := by
        intro h
        subst j
        rw [hku] at hmaxv
        omega
      have hjv : j = v := by
        by_contra hjv
        have hkj1 : k j = 1 := hrest j hju hjv
        omega
      subst j
      by_cases hiu : i = u
      · subst i
        rw [hku]
        omega
      · rw [hrest i hiu hij]
