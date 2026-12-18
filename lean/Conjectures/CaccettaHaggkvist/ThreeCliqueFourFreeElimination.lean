import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

namespace ThreeCliqueFF
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {A : V → V → Prop}

private def Cyc (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def FF (A : V → V → Prop) : Prop :=
  (∀ i, ¬ A i i) ∧ ¬ Cyc A 2 ∧ ¬ Cyc A 3 ∧ ¬ Cyc A 4

private def Clique (A : V → V → Prop) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u

private lemma no2 (h : FF A) {a b : V} (hab : A a b) (hba : A b a) : False := by
  have hne : a ≠ b := fun he => h.1 a (he ▸ hab)
  refine h.2.1 ⟨fun i : Fin 2 => if i.val = 0 then a else b, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp_all <;> omega
  · intro i
    by_cases hi : i.val = 0
    · have h1 : (i.val + 1) % 2 = 1 := by omega
      simp [hi, h1, hab]
    · have hi1 : i.val = 1 := by omega
      have h0 : (i.val + 1) % 2 = 0 := by omega
      simp [hi1, h0, hba]

private lemma no3 (h : FF A) {a b c : V} (hab : A a b) (hbc : A b c) (hca : A c a) : False := by
  have hne1 : a ≠ b := fun he => h.1 a (he ▸ hab)
  have hne2 : b ≠ c := fun he => h.1 b (he ▸ hbc)
  have hne3 : a ≠ c := fun he => no2 h hab (he ▸ hbc)
  refine h.2.2.1 ⟨fun i : Fin 3 => if i.val = 0 then a else if i.val = 1 then b else c, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
      simp_all <;> omega
  · intro i
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have h1 : (i.val + 1) % 3 = 1 := by omega
      simp [hi0, h1, hab]
    · by_cases hi1 : i.val = 1
      · have h2 : (i.val + 1) % 3 = 2 := by omega
        simp [hi1, h2, hbc]
      · have hi2 : i.val = 2 := by omega
        have h0 : (i.val + 1) % 3 = 0 := by omega
        simp [hi2, h0, hca]

private lemma no4 (h : FF A) {a b c d : V}
    (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a) : False := by
  have hab_ne : a ≠ b := fun he => h.1 a (he ▸ hab)
  have hbc_ne : b ≠ c := fun he => h.1 b (he ▸ hbc)
  have hcd_ne : c ≠ d := fun he => h.1 c (he ▸ hcd)
  have hda_ne : d ≠ a := fun he => h.1 d (he ▸ hda)
  have hac_ne : a ≠ c := fun he => no2 h hab (he ▸ hbc)
  have hbd_ne : b ≠ d := fun he => no2 h hbc (he ▸ hcd)
  refine h.2.2.2 ⟨fun i : Fin 4 =>
      if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
    by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;> by_cases hj2 : j.val = 2 <;>
      simp_all <;> omega
  · intro i
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have h1 : (i.val + 1) % 4 = 1 := by omega
      simp [hi0, h1, hab]
    · by_cases hi1 : i.val = 1
      · have h2 : (i.val + 1) % 4 = 2 := by omega
        simp [hi1, h2, hbc]
      · by_cases hi2 : i.val = 2
        · have h3 : (i.val + 1) % 4 = 3 := by omega
          simp [hi2, h3, hcd]
        · have hi3 : i.val = 3 := by omega
          have h0 : (i.val + 1) % 4 = 0 := by omega
          simp [hi3, h0, hda]

private lemma clique_sink (h : FF A) {S : Finset V} (hK : Clique A S) (hne : S.Nonempty) :
    ∃ s ∈ S, (∀ x ∈ S, ¬ A s x) ∧ (∀ x ∈ S, x ≠ s → A x s) := by
  obtain ⟨s, hs, hmin⟩ := S.exists_min_image (fun x => (S.filter (A x)).card) hne
  have hno : ∀ x ∈ S, ¬ A s x := by
    intro x hx hsx
    have hlt : (S.filter (A x)).card < (S.filter (A s)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro y hy
        obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
        have hsy : s ≠ y := fun he => no2 h hsx (he ▸ hxy)
        refine Finset.mem_filter.mpr ⟨hyS, (hK s hs y hyS hsy).resolve_right (fun hys => no3 h hsx hxy hys)⟩
      · intro heq
        have hxmem : x ∈ S.filter (A s) := Finset.mem_filter.mpr ⟨hx, hsx⟩
        rw [← heq] at hxmem
        exact h.1 x (Finset.mem_filter.mp hxmem).2
    exact not_lt_of_ge (hmin x hx) hlt
  refine ⟨s, hs, hno, ?_⟩
  intro x hx hne'
  exact (hK x hx s hs hne').resolve_right (hno x hx)

private lemma no_mutual_sinks (h : FF A) {C D : Finset V}
    (hC : Clique A C) (hD : Clique A D)
    {sC sD : V} (hsC : sC ∈ C) (hsD : sD ∈ D)
    (hCmax : ∀ x ∈ C, x ≠ sC → A x sC) (hDmax : ∀ y ∈ D, y ≠ sD → A y sD)
    {y : V} (hyD : y ∈ D) (h1 : A sC y)
    {x : V} (hxC : x ∈ C) (h2 : A sD x) : False := by
  by_cases hy : y = sD <;> by_cases hx : x = sC
  · subst hy; subst hx; exact no2 h h1 h2
  · subst hy; exact no3 h h1 h2 (hCmax x hxC hx)
  · subst hx; exact no3 h h1 (hDmax y hyD hy) h2
  · exact no4 h h1 (hDmax y hyD hy) h2 (hCmax x hxC hx)

private lemma cyclic_bound (h : FF A) {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ x : V, r ≤ (Finset.univ.filter (A x)).card)
    (C : Fin 3 → Finset V)
    (hcov : ∀ v : V, v ∈ C 0 ∨ v ∈ C 1 ∨ v ∈ C 2)
    (hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (C i) (C j))
    (hK : ∀ i : Fin 3, Clique A (C i))
    (s : Fin 3 → V)
    (hs : ∀ i : Fin 3, s i ∈ C i)
    (hs_no : ∀ i : Fin 3, ∀ x ∈ C i, ¬ A (s i) x)
    (hs_max : ∀ i : Fin 3, ∀ x ∈ C i, x ≠ s i → A x (s i))
    (hstep : ∀ i : Fin 3, Finset.univ.filter (A (s i)) ⊆ C ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) :
    9 * r ≤ 2 * ((C 0).card + (C 1).card + (C 2).card) := by
  let nxt : Fin 3 → Fin 3 := fun i => ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let prv : Fin 3 → Fin 3 := fun i => ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
  have hnp : ∀ i : Fin 3, nxt (prv i) = i := by
    intro i; fin_cases i <;> decide
  have hpn : ∀ i : Fin 3, prv (nxt i) = i := by
    intro i; fin_cases i <;> decide
  have hnn : ∀ i : Fin 3, nxt (nxt i) = prv i := by
    intro i; fin_cases i <;> decide
  have hne_nxt : ∀ i : Fin 3, i ≠ nxt i := by
    intro i; fin_cases i <;> decide
  have hne_prv : ∀ i : Fin 3, i ≠ prv i := by
    intro i; fin_cases i <;> decide
  have htri : ∀ i : Fin 3, ∀ v : V, v ∈ C i ∨ v ∈ C (nxt i) ∨ v ∈ C (prv i) := by
    intro i v
    rcases hcov v with h0 | h1 | h2
    · fin_cases i <;> simp [nxt, prv, h0]
    · fin_cases i <;> simp [nxt, prv, h1]
    · fin_cases i <;> simp [nxt, prv, h2]
  have hstep_prv : ∀ i : Fin 3, Finset.univ.filter (A (s (prv i))) ⊆ C i := by
    intro i
    have hs' : Finset.univ.filter (A (s (prv i))) ⊆ C (nxt (prv i)) := hstep (prv i)
    rwa [hnp i] at hs'
  have hw_ex : ∀ i : Fin 3, ∃ w ∈ Finset.univ.filter (A (s (prv i))),
      (∀ x ∈ Finset.univ.filter (A (s (prv i))), ¬ A w x) ∧
      (∀ x ∈ Finset.univ.filter (A (s (prv i))), x ≠ w → A x w) := by
    intro i
    have hsub : Finset.univ.filter (A (s (prv i))) ⊆ C i := hstep_prv i
    have hcl : Clique A (Finset.univ.filter (A (s (prv i)))) :=
      fun u hu v hv => hK i u (hsub hu) v (hsub hv)
    have hne : (Finset.univ.filter (A (s (prv i)))).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg (s (prv i))))
    exact clique_sink h hcl hne
  choose w hw_mem hw_no hw_max using hw_ex
  have hw_inC : ∀ i : Fin 3, w i ∈ C i := fun i => hstep_prv i (hw_mem i)
  have hw_arc : ∀ i : Fin 3, A (s (prv i)) (w i) := fun i => (Finset.mem_filter.mp (hw_mem i)).2
  let T : Fin 3 → Finset V := fun i => (C i).filter (fun x => A (w i) x)
  let F : Fin 3 → Finset V := fun i => (C i).filter (fun z => ∀ u ∈ C (nxt i), ¬ A z u)
  -- Bound 1: r + |T i| <= |C i|
  have hB1 : ∀ i : Fin 3, r + (T i).card ≤ (C i).card := by
    intro i
    let O := Finset.univ.filter (A (s (prv i)))
    have hOsub : O ⊆ C i := hstep_prv i
    have hTsub : T i ⊆ C i := Finset.filter_subset _ _
    have hdis : Disjoint O (T i) := by
      refine Finset.disjoint_left.mpr fun x hxO hxT => ?_
      exact hw_no i x hxO (Finset.mem_filter.mp hxT).2
    have hle := Finset.card_le_card (Finset.union_subset hOsub hTsub)
    rw [Finset.card_union_of_disjoint hdis] at hle
    have hOcard : r ≤ O.card := hdeg (s (prv i))
    omega
  -- Bound 2: r + |F i| <= |C i|
  have hB2 : ∀ i : Fin 3, r + (F i).card ≤ (C i).card := by
    intro i
    by_cases hFe : (F i).Nonempty
    · have hFsub : F i ⊆ C i := Finset.filter_subset _ _
      have hFcl : Clique A (F i) := fun u hu v hv => hK i u (hFsub hu) v (hFsub hv)
      obtain ⟨m, hmF, hm_no, hm_max⟩ := clique_sink h hFcl hFe
      by_cases hback : ∃ u ∈ C (prv i), A m u
      · obtain ⟨u, huC, hmu⟩ := hback
        let O := Finset.univ.filter (A (s (prv i)))
        have hOsub : O ⊆ C i := hstep_prv i
        have hdis : Disjoint O (F i) := by
          refine Finset.disjoint_left.mpr fun x hxO hxF => ?_
          have hsx : A (s (prv i)) x := (Finset.mem_filter.mp hxO).2
          by_cases hxm : x = m
          · subst hxm
            by_cases hus : u = s (prv i)
            · subst hus; exact no2 h hsx hmu
            · exact no3 h hsx hmu (hs_max (prv i) u huC hus)
          · have hxmA : A x m := hm_max x hxF hxm
            by_cases hus : u = s (prv i)
            · subst hus; exact no3 h hsx hxmA hmu
            · exact no4 h hsx hxmA hmu (hs_max (prv i) u huC hus)
        have hle := Finset.card_le_card (Finset.union_subset hOsub hFsub)
        rw [Finset.card_union_of_disjoint hdis] at hle
        have hOcard : r ≤ O.card := hdeg (s (prv i))
        omega
      · have hback' : ∀ u ∈ C (prv i), ¬ A m u := fun u hu hmu => hback ⟨u, hu, hmu⟩
        have hm_fwd : ∀ u ∈ C (nxt i), ¬ A m u := (Finset.mem_filter.mp hmF).2
        have hm_out_sub : Finset.univ.filter (A m) ⊆ C i := by
          intro y hy
          have hmy : A m y := (Finset.mem_filter.mp hy).2
          rcases htri i y with h1 | h2 | h3
          · exact h1
          · exact False.elim (hm_fwd y h2 hmy)
          · exact False.elim (hback' y h3 hmy)
        have hdis : Disjoint (Finset.univ.filter (A m)) (F i) := by
          refine Finset.disjoint_left.mpr fun x hxO hxF => ?_
          exact hm_no x hxF (Finset.mem_filter.mp hxO).2
        have hle := Finset.card_le_card (Finset.union_subset hm_out_sub hFsub)
        rw [Finset.card_union_of_disjoint hdis] at hle
        have hmcard : r ≤ (Finset.univ.filter (A m)).card := hdeg m
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe, Finset.card_empty, add_zero]
      exact le_trans (hdeg (s (prv i))) (Finset.card_le_card (hstep_prv i))
  -- Bound 3: r <= |T i| + |F (nxt i)|
  have hB3 : ∀ i : Fin 3, r ≤ (T i).card + (F (nxt i)).card := by
    intro i
    have hsub : Finset.univ.filter (A (w i)) ⊆ T i ∪ F (nxt i) := by
      intro z hz
      have hwz : A (w i) z := (Finset.mem_filter.mp hz).2
      rcases htri i z with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hwz⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, ?_⟩)
        intro u hu hzu
        rw [hnn i] at hu
        by_cases hus : u = s (prv i)
        · subst hus; exact no3 h (hw_arc i) hwz hzu
        · exact no4 h (hw_arc i) hwz hzu (hs_max (prv i) u hu hus)
      · exfalso
        by_cases hzs : z = s (prv i)
        · subst hzs; exact no2 h (hw_arc i) hwz
        · exact no3 h (hw_arc i) hwz (hs_max (prv i) z h3 hzs)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (T i) (F (nxt i))
    have hwc : r ≤ (Finset.univ.filter (A (w i))).card := hdeg (w i)
    omega
  have a0 := hB1 0; have a1 := hB1 1; have a2 := hB1 2
  have b0 := hB2 0; have b1 := hB2 1; have b2 := hB2 2
  have c0 := hB3 0; have c1 := hB3 1; have c2 := hB3 2
  have hn0 : nxt 0 = 1 := by decide
  have hn1 : nxt 1 = 2 := by decide
  have hn2 : nxt 2 = 0 := by decide
  rw [hn0] at c0; rw [hn1] at c1; rw [hn2] at c2
  omega

end ThreeCliqueFF

theorem Conjectures.CaccettaHaggkvist.ThreeCliqueFourFreeElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let FourFree : Rel → Prop := fun A =>
      (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ ¬ Cycle A 4
    let IsClique : Rel → Finset V → Prop := fun A K =>
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
    let ThreeCliques : Rel → Prop := fun A =>
      ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
        ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
    ∀ A r, Prem A r → FourFree A → ThreeCliques A → 9 * r ≤ 2 * Fintype.card V) := by
  classical
  intro V _ _
  dsimp only
  intro A r prem hff ⟨K1, K2, K3, hK1, hK2, hK3, hcov⟩
  let C0 : Finset V := K1
  let C1 : Finset V := K2 \ K1
  let C2 : Finset V := K3 \ (K1 ∪ K2)
  have hcl0 : ThreeCliqueFF.Clique A C0 := hK1
  have hcl1 : ThreeCliqueFF.Clique A C1 := fun u hu v hv => hK2 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
  have hcl2 : ThreeCliqueFF.Clique A C2 := fun u hu v hv => hK3 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
  have hd01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun x hx0 hx1 => (Finset.mem_sdiff.mp hx1).2 hx0
  have hd02 : Disjoint C0 C2 := Finset.disjoint_left.mpr fun x hx0 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx0)
  have hd12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hx1).1)
  have hcovC : ∀ v : V, v ∈ C0 ∨ v ∈ C1 ∨ v ∈ C2 := by
    intro v
    by_cases h1 : v ∈ K1
    · exact Or.inl h1
    · by_cases h2 : v ∈ K2
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h2, h1⟩))
      · rcases hcov v with a | b | c
        · exact False.elim (h1 a)
        · exact False.elim (h2 b)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨c, by simp [h1, h2]⟩))
  have hcard_eq : C0.card + C1.card + C2.card = Fintype.card V := by
    have huniv : (C0 ∪ C1) ∪ C2 = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcovC v with a | b | c <;> tauto
    have hd012 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  -- Helper: two cliques cannot cover V
  have no_two : ∀ X Y : Finset V, ThreeCliqueFF.Clique A X → ThreeCliqueFF.Clique A Y →
      (∀ v : V, v ∈ X ∨ v ∈ Y) → False := by
    intro X Y hX hY hXY
    by_cases hXe : X.Nonempty
    · obtain ⟨sX, hsX, hsX_no, hsX_max⟩ := ThreeCliqueFF.clique_sink hff hX hXe
      have hOXne : (Finset.univ.filter (A sX)).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 sX))
      obtain ⟨y, hy⟩ := hOXne
      have hsy : A sX y := (Finset.mem_filter.mp hy).2
      have hyY : y ∈ Y := (hXY y).resolve_left (fun hyX => hsX_no y hyX hsy)
      obtain ⟨sY, hsY, hsY_no, hsY_max⟩ := ThreeCliqueFF.clique_sink hff hY ⟨y, hyY⟩
      have hOYne : (Finset.univ.filter (A sY)).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 sY))
      obtain ⟨x, hx⟩ := hOYne
      have hsx : A sY x := (Finset.mem_filter.mp hx).2
      have hxX : x ∈ X := (hXY x).resolve_right (fun hxY => hsY_no x hxY hsx)
      exact ThreeCliqueFF.no_mutual_sinks hff hX hY hsX hsY hsX_max hsY_max hyY hsy hxX hsx
    · have hXe' : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXe
      have hYall : ∀ v : V, v ∈ Y := fun v => (hXY v).resolve_left (by simp [hXe'])
      obtain ⟨v0⟩ := ‹Nonempty V›
      obtain ⟨sY, hsY, hsY_no, _⟩ := ThreeCliqueFF.clique_sink hff hY ⟨v0, hYall v0⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 sY))
      exact hsY_no x (hYall x) (Finset.mem_filter.mp hx).2
  have hne0 : C0.Nonempty := by
    by_contra h; exact no_two C1 C2 hcl1 hcl2 (fun v => (hcovC v).resolve_left (by simp [Finset.not_nonempty_iff_eq_empty.mp h]))
  have hne1 : C1.Nonempty := by
    by_contra h; exact no_two C0 C2 hcl0 hcl2 (fun v => by rcases hcovC v with a | b | c; exact Or.inl a; simp [Finset.not_nonempty_iff_eq_empty.mp h] at b; exact Or.inr c)
  have hne2 : C2.Nonempty := by
    by_contra h; exact no_two C0 C1 hcl0 hcl1 (fun v => by rcases hcovC v with a | b | c; exact Or.inl a; exact Or.inr b; simp [Finset.not_nonempty_iff_eq_empty.mp h] at c)
  obtain ⟨s0, hs0, hs0_no, hs0_max⟩ := ThreeCliqueFF.clique_sink hff hcl0 hne0
  obtain ⟨s1, hs1, hs1_no, hs1_max⟩ := ThreeCliqueFF.clique_sink hff hcl1 hne1
  obtain ⟨s2, hs2, hs2_no, hs2_max⟩ := ThreeCliqueFF.clique_sink hff hcl2 hne2
  -- Check where s0 points: either to C1 or to C2
  have h0_ex : (∃ y ∈ C1, A s0 y) ∨ (∃ y ∈ C2, A s0 y) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 s0))
    have hsy : A s0 y := (Finset.mem_filter.mp hy).2
    rcases hcovC y with a | b | c
    · exact False.elim (hs0_no y a hsy)
    · exact Or.inl ⟨y, b, hsy⟩
    · exact Or.inr ⟨y, c, hsy⟩
  have h1_ex : (∃ y ∈ C0, A s1 y) ∨ (∃ y ∈ C2, A s1 y) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 s1))
    have hsy : A s1 y := (Finset.mem_filter.mp hy).2
    rcases hcovC y with a | b | c
    · exact Or.inl ⟨y, a, hsy⟩
    · exact False.elim (hs1_no y b hsy)
    · exact Or.inr ⟨y, c, hsy⟩
  have h2_ex : (∃ y ∈ C0, A s2 y) ∨ (∃ y ∈ C1, A s2 y) := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le prem.1 (prem.2.2 s2))
    have hsy : A s2 y := (Finset.mem_filter.mp hy).2
    rcases hcovC y with a | b | c
    · exact Or.inl ⟨y, a, hsy⟩
    · exact Or.inr ⟨y, b, hsy⟩
    · exact False.elim (hs2_no y c hsy)
  rw [← hcard_eq]
  rcases h0_ex with ⟨y01, hy01C, h01⟩ | ⟨y02, hy02C, h02⟩
  · -- s0 -> C1, so s1 cannot hit C0, hence s1 -> C2, so s2 cannot hit C1, hence s2 -> C0, so s0 cannot hit C2!
    have h1_not0 : ∀ x ∈ C0, ¬ A s1 x := fun x hx h10 =>
      ThreeCliqueFF.no_mutual_sinks hff hcl0 hcl1 hs0 hs1 hs0_max hs1_max hy01C h01 hx h10
    obtain ⟨y12, hy12C, h12⟩ := h1_ex.resolve_left (fun ⟨x, hx, h10⟩ => h1_not0 x hx h10)
    have h2_not1 : ∀ x ∈ C1, ¬ A s2 x := fun x hx h21 =>
      ThreeCliqueFF.no_mutual_sinks hff hcl1 hcl2 hs1 hs2 hs1_max hs2_max hy12C h12 hx h21
    obtain ⟨y20, hy20C, h20⟩ := h2_ex.resolve_right (fun ⟨x, hx, h21⟩ => h2_not1 x hx h21)
    have h0_not2 : ∀ x ∈ C2, ¬ A s0 x := fun x hx h02' =>
      ThreeCliqueFF.no_mutual_sinks hff hcl2 hcl0 hs2 hs0 hs2_max hs0_max hy20C h20 hx h02'
    let C : Fin 3 → Finset V := fun i => if i.val = 0 then C0 else if i.val = 1 then C1 else C2
    let s : Fin 3 → V := fun i => if i.val = 0 then s0 else if i.val = 1 then s1 else s2
    have hres := ThreeCliqueFF.cyclic_bound hff prem.1 prem.2.2 C
      (fun v => by simpa [C] using hcovC v)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [C, hd01, hd02, hd12, hd01.symm, hd02.symm, hd12.symm])
      (fun i => by fin_cases i <;> simpa [C] using ‹_›)
      s
      (fun i => by fin_cases i <;> simp [C, s, hs0, hs1, hs2])
      (fun i => by fin_cases i; exact hs0_no; exact hs1_no; exact hs2_no)
      (fun i => by fin_cases i; exact hs0_max; exact hs1_max; exact hs2_max)
      (fun i => by
        fin_cases i
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact False.elim (hs0_no x a hxA)
          · exact b
          · exact False.elim (h0_not2 x c hxA)
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact False.elim (h1_not0 x a hxA)
          · exact False.elim (hs1_no x b hxA)
          · exact c
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact a
          · exact False.elim (h2_not1 x b hxA)
          · exact False.elim (hs2_no x c hxA))
    simpa [C] using hres
  · -- s0 -> C2, so s2 cannot hit C0, hence s2 -> C1, so s1 cannot hit C2, hence s1 -> C0, so s0 cannot hit C1!
    have h2_not0 : ∀ x ∈ C0, ¬ A s2 x := fun x hx h20 =>
      ThreeCliqueFF.no_mutual_sinks hff hcl0 hcl2 hs0 hs2 hs0_max hs2_max hy02C h02 hx h20
    obtain ⟨y21, hy21C, h21⟩ := h2_ex.resolve_left (fun ⟨x, hx, h20⟩ => h2_not0 x hx h20)
    have h1_not2 : ∀ x ∈ C2, ¬ A s1 x := fun x hx h12 =>
      ThreeCliqueFF.no_mutual_sinks hff hcl2 hcl1 hs2 hs1 hs2_max hs1_max hy21C h21 hx h12
    obtain ⟨y10, hy10C, h10⟩ := h1_ex.resolve_right (fun ⟨x, hx, h12⟩ => h1_not2 x hx h12)
    have h0_not1 : ∀ x ∈ C1, ¬ A s0 x := fun x hx h01' =>
      ThreeCliqueFF.no_mutual_sinks hff hcl1 hcl0 hs1 hs0 hs1_max hs0_max hy10C h10 hx h01'
    let C : Fin 3 → Finset V := fun i => if i.val = 0 then C0 else if i.val = 1 then C2 else C1
    let s : Fin 3 → V := fun i => if i.val = 0 then s0 else if i.val = 1 then s2 else s1
    have hres := ThreeCliqueFF.cyclic_bound hff prem.1 prem.2.2 C
      (fun v => by rcases hcovC v with a | b | c; exact Or.inl a; exact Or.inr (Or.inr b); exact Or.inr (Or.inl c))
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [C, hd01, hd02, hd12, hd01.symm, hd02.symm, hd12.symm])
      (fun i => by fin_cases i <;> simpa [C] using ‹_›)
      s
      (fun i => by fin_cases i <;> simp [C, s, hs0, hs1, hs2])
      (fun i => by fin_cases i; exact hs0_no; exact hs2_no; exact hs1_no)
      (fun i => by fin_cases i; exact hs0_max; exact hs2_max; exact hs1_max)
      (fun i => by
        fin_cases i
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact False.elim (hs0_no x a hxA)
          · exact False.elim (h0_not1 x b hxA)
          · exact c
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact False.elim (h2_not0 x a hxA)
          · exact b
          · exact False.elim (hs2_no x c hxA)
        · intro x hx; have hxA := (Finset.mem_filter.mp hx).2
          rcases hcovC x with a | b | c
          · exact a
          · exact False.elim (hs1_no x b hxA)
          · exact False.elim (h1_not2 x c hxA))
    simp [C] at hres
    omega
