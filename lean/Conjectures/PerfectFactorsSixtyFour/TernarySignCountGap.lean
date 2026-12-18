import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma zmod3_ne_zero_iff (x : ZMod 3) : x ≠ 0 ↔ x = 1 ∨ x = -1 := by
  revert x
  decide

private lemma zmod3_one_ne_neg_one : (1 : ZMod 3) ≠ -1 := by
  decide

private lemma zmod3_mul_ne_zero {x y : ZMod 3} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  revert x y hx hy
  decide

private lemma zmod3_exists_zero_pair (c1 c2 r : ZMod 3) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    ∃ x : ZMod 3, ∃ y : ZMod 3, x ≠ 0 ∧ y ≠ 0 ∧ c1 * x + c2 * y + r = 0 := by
  revert c1 c2 r h1 h2
  decide

theorem Conjectures.PerfectFactorsSixtyFour.TernarySignCountGap : (by
    classical
    exact ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty J]
      (o : I) (s : J → I) (L : I → J → ZMod 3),
      let out := fun (a : J → ZMod 3) (i : I) => ∑ j : J, L i j * a j
      let N := (Finset.univ.filter (fun a : J → ZMod 3 =>
        out a o = 1 ∧ ∀ i, out a i ≠ 0)).card
      let single := ∀ i : I, (Finset.univ.filter (fun j : J => L i j ≠ 0)).card = 1
      Function.Injective s →
      (∀ j k : J, L (s j) k = if j = k then 1 else 0) →
        2 * N ≤ 2 ^ Fintype.card J ∧
        (2 * N = 2 ^ Fintype.card J ↔ single) ∧
        (¬ single → 8 * N ≤ 3 * 2 ^ Fintype.card J)) := by
  classical
  intro I J _ _ _ o s L
  dsimp only
  intro _hs hL
  set out : (J → ZMod 3) → I → ZMod 3 := fun a i => ∑ j : J, L i j * a j
  set A1 : Finset (J → ZMod 3) :=
    Finset.univ.filter (fun a : J → ZMod 3 => out a o = 1 ∧ ∀ i, out a i ≠ 0)
  set A2 : Finset (J → ZMod 3) :=
    Finset.univ.filter (fun a : J → ZMod 3 => out a o = -1 ∧ ∀ i, out a i ≠ 0)
  set A : Finset (J → ZMod 3) :=
    Finset.univ.filter (fun a : J → ZMod 3 => ∀ i, out a i ≠ 0)
  set S : Finset (J → ZMod 3) :=
    Finset.univ.filter (fun a : J → ZMod 3 => ∀ j, a j ≠ 0)
  have hout_neg : ∀ (a : J → ZMod 3) (i : I), out (fun j => -a j) i = -out a i := by
    intro a i
    simp only [out, mul_neg, Finset.sum_neg_distrib]
  have hout_s : ∀ (a : J → ZMod 3) (j : J), out a (s j) = a j := by
    intro a j
    simp only [out, hL, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hA_eq : A = A1 ∪ A2 := by
    ext a
    simp only [A, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      rcases (zmod3_ne_zero_iff (out a o)).mp (ha o) with h1 | h2
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr ⟨h2, ha⟩
    · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha
  have hA12_disj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact zmod3_one_ne_neg_one (h1.1.symm.trans h2.1)
  have hA12_card : A1.card = A2.card := by
    refine Finset.card_bij (fun a _ => fun j => -a j) ?_ ?_ ?_
    · intro a ha
      simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨?_, ?_⟩
      · rw [hout_neg, ha.1]
      · intro i
        rw [hout_neg]
        exact neg_ne_zero.mpr (ha.2 i)
    · intro a1 _ a2 _ h
      funext j
      exact neg_inj.mp (congrFun h j)
    · intro b hb
      refine ⟨fun j => -b j, ?_, ?_⟩
      · simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨?_, ?_⟩
        · rw [hout_neg, hb.1, neg_neg]
        · intro i
          rw [hout_neg]
          exact neg_ne_zero.mpr (hb.2 i)
      · funext j
        exact neg_neg (b j)
  have hA_card : A.card = 2 * A1.card := by
    rw [hA_eq, Finset.card_union_of_disjoint hA12_disj, ← hA12_card]
    omega
  have hA_sub_S : A ⊆ S := by
    intro a ha
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro j
    rw [← hout_s a j]
    exact ha (s j)
  have hS_card : S.card = 2 ^ Fintype.card J := by
    have hbij : (Finset.univ : Finset (J → Bool)).card = S.card := by
      refine Finset.card_bij (fun f _ => fun j => if f j then (1 : ZMod 3) else -1) ?_ ?_ ?_
      · intro f _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        cases f j <;> decide
      · intro f1 _ f2 _ h
        funext j
        have hj := congrFun h j
        cases h1 : f1 j <;> cases h2 : f2 j <;> simp [h1, h2] at hj ⊢
        · exact False.elim (zmod3_one_ne_neg_one hj.symm)
        · exact False.elim (zmod3_one_ne_neg_one hj)
      · intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨fun j => decide (a j = 1), Finset.mem_univ _, ?_⟩
        funext j
        rcases (zmod3_ne_zero_iff (a j)).mp (ha j) with h1 | h2
        · simp [h1]
        · have hne : a j ≠ 1 := by
            rw [h2]
            exact zmod3_one_ne_neg_one.symm
          rw [if_neg (by simp [hne]), h2]
    rw [← hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have h_le : 2 * A1.card ≤ 2 ^ Fintype.card J := by
    rw [← hA_card, ← hS_card]
    exact Finset.card_le_card hA_sub_S
  have h_gap :
      (¬ ∀ i : I, (Finset.univ.filter (fun j : J => L i j ≠ 0)).card = 1) →
      8 * A1.card ≤ 3 * 2 ^ Fintype.card J := by
    intro hns
    have hex : ∃ i : I, (Finset.univ.filter (fun j : J => L i j ≠ 0)).card ≠ 1 := by
      by_contra hall
      apply hns
      intro i
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i0, hi0⟩
    set supp : Finset J := Finset.univ.filter (fun j : J => L i0 j ≠ 0)
    by_cases h0 : supp.card = 0
    · have hzero : ∀ j : J, L i0 j = 0 := by
        intro j
        by_contra hne
        have hmem : j ∈ supp := by simp [supp, hne]
        have hpos : 0 < supp.card := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      have hA_empty : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h0out : out a i0 = 0 := by
          simp [out, hzero]
        exact ha i0 h0out
      have hA1_zero : A1.card = 0 := by
        have : A.card = 0 := by rw [hA_empty, Finset.card_empty]
        omega
      rw [hA1_zero]
      omega
    · have h2 : 1 < supp.card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨j1, hj1, j2, hj2, hj12⟩
      have hc1 : L i0 j1 ≠ 0 := (Finset.mem_filter.mp hj1).2
      have hc2 : L i0 j2 ≠ 0 := (Finset.mem_filter.mp hj2).2
      set rest : Finset J := (Finset.univ.erase j1).erase j2
      have hsum_split : ∀ a : J → ZMod 3,
          out a i0 = L i0 j1 * a j1 + L i0 j2 * a j2 + ∑ j ∈ rest, L i0 j * a j := by
        intro a
        have h1mem : j1 ∈ (Finset.univ : Finset J) := Finset.mem_univ j1
        have h2mem : j2 ∈ (Finset.univ : Finset J).erase j1 :=
          Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j2⟩
        change ∑ j ∈ Finset.univ, L i0 j * a j = _
        rw [← Finset.add_sum_erase _ _ h1mem]
        rw [← Finset.add_sum_erase _ _ h2mem]
        ring
      let pick : ZMod 3 → ZMod 3 × ZMod 3 := fun r =>
        let hx := zmod3_exists_zero_pair (L i0 j1) (L i0 j2) r hc1 hc2
        let x := Classical.choose hx
        let hy := Classical.choose_spec hx
        let y := Classical.choose hy
        (x, y)
      have hpick : ∀ r : ZMod 3,
          (pick r).1 ≠ 0 ∧ (pick r).2 ≠ 0 ∧
          L i0 j1 * (pick r).1 + L i0 j2 * (pick r).2 + r = 0 := by
        intro r
        dsimp only [pick]
        exact Classical.choose_spec (Classical.choose_spec (zmod3_exists_zero_pair (L i0 j1) (L i0 j2) r hc1 hc2))
      let kill : (J → ZMod 3) → (J → ZMod 3) := fun a =>
        let r := ∑ j ∈ rest, L i0 j * a j
        fun j => if j = j1 then (pick r).1 else if j = j2 then (pick r).2 else a j
      have hkill_maps : ∀ a ∈ S, kill a ∈ S \ A := by
        intro a ha
        simp only [S, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        set r := ∑ j ∈ rest, L i0 j * a j
        have hp := hpick r
        refine ⟨?_, ?_⟩
        · intro j
          dsimp only [kill]
          split_ifs
          · exact hp.1
          · exact hp.2.1
          · exact ha j
        · intro hall
          apply hall i0
          rw [hsum_split (kill a)]
          have hk1 : kill a j1 = (pick r).1 := by simp [kill, r]
          have hk2 : kill a j2 = (pick r).2 := by simp [kill, hj12.symm, r]
          have hkrest : ∑ j ∈ rest, L i0 j * kill a j = r := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hne2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
            have hne1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [kill, hne1, hne2]
          rw [hk1, hk2, hkrest]
          exact hp.2.2
      have hfiber_le : ∀ b ∈ S \ A, (S.filter (fun a => kill a = b)).card ≤ 4 := by
        intro b _
        have hcard4 : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
        rw [← hcard4]
        refine Finset.card_le_card_of_injOn
          (fun a => (decide (a j1 = 1), decide (a j2 = 1)))
          (fun _ _ => Finset.mem_univ _) ?_
        intro a1 ha1 a2 ha2 hpair
        simp only [Finset.mem_coe, Finset.mem_filter] at ha1 ha2
        have h1S : ∀ j, a1 j ≠ 0 := (Finset.mem_filter.mp ha1.1).2
        have h2S : ∀ j, a2 j ≠ 0 := (Finset.mem_filter.mp ha2.1).2
        have hkeq : kill a1 = kill a2 := ha1.2.trans ha2.2.symm
        have hp1 : decide (a1 j1 = 1) = decide (a2 j1 = 1) := congrArg Prod.fst hpair
        have hp2 : decide (a1 j2 = 1) = decide (a2 j2 = 1) := congrArg Prod.snd hpair
        funext j
        by_cases hj1eq : j = j1
        · subst hj1eq
          rcases (zmod3_ne_zero_iff (a1 j)).mp (h1S j) with h1a | h1a <;>
          rcases (zmod3_ne_zero_iff (a2 j)).mp (h2S j) with h2a | h2a
          · rw [h1a, h2a]
          · simp [h1a, h2a, zmod3_one_ne_neg_one.symm] at hp1
          · simp [h1a, h2a, zmod3_one_ne_neg_one.symm] at hp1
          · rw [h1a, h2a]
        · by_cases hj2eq : j = j2
          · subst hj2eq
            rcases (zmod3_ne_zero_iff (a1 j)).mp (h1S j) with h1a | h1a <;>
            rcases (zmod3_ne_zero_iff (a2 j)).mp (h2S j) with h2a | h2a
            · rw [h1a, h2a]
            · simp [h1a, h2a, zmod3_one_ne_neg_one.symm] at hp2
            · simp [h1a, h2a, zmod3_one_ne_neg_one.symm] at hp2
            · rw [h1a, h2a]
          · have hkj := congrFun hkeq j
            simp [kill, hj1eq, hj2eq] at hkj
            exact hkj
      have hS_le : S.card ≤ 4 * (S \ A).card := by
        calc S.card
            = ∑ b ∈ S \ A, (S.filter (fun a => kill a = b)).card := by
                rw [Finset.card_eq_sum_card_fiberwise hkill_maps]
          _ ≤ ∑ _b ∈ S \ A, 4 := Finset.sum_le_sum hfiber_le
          _ = (S \ A).card * 4 := by simp
          _ = 4 * (S \ A).card := Nat.mul_comm _ _
      have hsdiff : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hA_sub_S
      rw [hA_card] at hsdiff
      rw [hS_card] at hS_le hsdiff
      omega
  refine ⟨h_le, ?_, h_gap⟩
  constructor
  · intro heq
    by_contra hns
    have h8 := h_gap hns
    have hpow : 0 < 2 ^ Fintype.card J := by positivity
    omega
  · intro hsing
    have hS_sub_A : S ⊆ A := by
      intro a ha
      simp only [S, A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      intro i
      rcases Finset.card_eq_one.mp (hsing i) with ⟨j0, hj0⟩
      have hmem : j0 ∈ Finset.univ.filter (fun j : J => L i j ≠ 0) := by
        rw [hj0]
        exact Finset.mem_singleton_self j0
      have hLj0 : L i j0 ≠ 0 := (Finset.mem_filter.mp hmem).2
      have hsum : out a i = L i j0 * a j0 := by
        dsimp only [out]
        refine Finset.sum_eq_single j0 ?_ (fun h => False.elim (h (Finset.mem_univ j0)))
        intro j _ hne
        have hnot : j ∉ Finset.univ.filter (fun k : J => L i k ≠ 0) := by
          rw [hj0]
          simp [hne]
        have h0 : L i j = 0 := by
          by_contra hnz
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
        simp [h0]
      rw [hsum]
      exact zmod3_mul_ne_zero hLj0 (ha j0)
    have hAS : A = S := Finset.Subset.antisymm hA_sub_S hS_sub_A
    rw [← hA_card, hAS, hS_card]
