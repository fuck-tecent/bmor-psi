import Mathlib

namespace OmittedEdgeOwnersAux

private lemma even_card_of_fpf_involution {X : Type} [DecidableEq X]
    (h : X → X) (hinv : Function.Involutive h) :
    ∀ n : ℕ, ∀ S : Finset X, S.card = n →
      (∀ x ∈ S, h x ∈ S) → (∀ x ∈ S, h x ≠ x) → Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hclosed hfpf
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hhx : h x ∈ S := hclosed x hx
      have hne_x : h x ≠ x := hfpf x hx
      let S' : Finset X := (S.erase x).erase (h x)
      have hhx_in : h x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hhx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hhx_in
        omega
      have hlt : S'.card < n := by omega
      have hclosed' : ∀ y ∈ S', h y ∈ S' := by
        intro y hy
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hy2.2⟩⟩
        · intro heq; exact hy2.1 (hinv.injective heq)
        · intro heq
          have : y = h x := by rw [← hinv y, heq]
          exact hy1.1 this
      have hfpf' : ∀ y ∈ S', h y ≠ y := fun y hy =>
        hfpf y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨k, hk⟩ := ih S'.card hlt S' rfl hclosed' hfpf'
      refine ⟨k + 1, ?_⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

private lemma involution_two_fix_parity {X : Type} [Fintype X] [DecidableEq X]
    (h : X → X) (u : Bool → X) (c : X → Bool)
    (hinv : Function.Involutive h) (hinj : Function.Injective u)
    (hfix : ∀ x : X, h x = x ↔ (x = u false ∨ x = u true))
    (hc : ∀ x : X, c (h x) = c x) :
    Even ((Finset.univ.filter (fun x => c x = true)).card) ↔ c (u false) = c (u true) := by
  let S := Finset.univ.filter (fun x => c x = true)
  let S_fix := S.filter (fun x => h x = x)
  let S_mov := S.filter (fun x => h x ≠ x)
  have hsplit : S.card = S_fix.card + S_mov.card := by
    have hdisj : Disjoint S_fix S_mov := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
    have hunion : S_fix ∪ S_mov = S := by
      ext x; simp only [S_fix, S_mov, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hmov_even : Even S_mov.card := by
    apply even_card_of_fpf_involution h hinv S_mov.card S_mov rfl
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hxS := Finset.mem_filter.mp hx'.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hc x]; exact hxS.2
      · rw [hinv x]; exact fun heq => hx'.2 heq.symm
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  have hne_u : u false ≠ u true := fun heq => Bool.false_ne_true (hinj heq)
  have hSfix_eq : S_fix = ({u false, u true} : Finset X).filter (fun x => c x = true) := by
    ext x
    simp only [S_fix, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hfix]
    tauto
  have hfix_card : Even S_fix.card ↔ c (u false) = c (u true) := by
    rw [hSfix_eq]
    cases h0 : c (u false) <;> cases h1 : c (u true)
    · have hemp : ({u false, u true} : Finset X).filter (fun x => c x = true) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp [h0, h1]
      rw [hemp, Finset.card_empty]; simp
    · have hsing : ({u false, u true} : Finset X).filter (fun x => c x = true) = {u true} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hct⟩
          · simp [h0] at hct
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h1⟩
      rw [hsing, Finset.card_singleton]; simp
    · have hsing : ({u false, u true} : Finset X).filter (fun x => c x = true) = {u false} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hct⟩
          · rfl
          · simp [h1] at hct
        · rintro rfl; exact ⟨Or.inl rfl, h0⟩
      rw [hsing, Finset.card_singleton]; simp
    · have hpair : ({u false, u true} : Finset X).filter (fun x => c x = true) = {u false, u true} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> assumption
      rw [hpair, Finset.card_pair hne_u]; simp
  rw [hsplit, Nat.even_add, iff_true_intro hmov_even, iff_true]
  exact hfix_card

private lemma port_parity {X : Type} [Fintype X] [DecidableEq X]
    (f g : X → X) (p q : Bool → X) (c : X → Bool)
    (hf : Function.Involutive f ∧ Function.Injective p ∧
      ∀ x : X, f x = x ↔ (x = p false ∨ x = p true))
    (hg : Function.Involutive g ∧ Function.Injective q ∧
      ∀ x : X, g x = x ↔ (x = q false ∨ x = q true))
    (hc : (∀ x : X, c (f x) = c x) ∧ (∀ x : X, c (g x) = c x)) :
    c (p false) = c (p true) ↔ c (q false) = c (q true) := by
  have hp := involution_two_fix_parity f p c hf.1 hf.2.1 hf.2.2 hc.1
  have hq := involution_two_fix_parity g q c hg.1 hg.2.1 hg.2.2 hc.2
  exact hp.symm.trans hq

end OmittedEdgeOwnersAux

theorem Conjectures.PerfectFactorsSixtyFour.OmittedEdgeOwners : (by
    classical
    exact ∀ (n : ℕ) (A : Fin n → Fin n)
        (f : Fin n → Fin n → Fin n) (p : Fin n → Bool → Fin n),
      let shape : Prop :=
        ∀ i : Fin n, Function.Involutive (f i) ∧ Function.Injective (p i) ∧
          (∀ x : Fin n, f i x = x ↔ (x = p i false ∨ x = p i true))
      let row := fun (i : Fin n) (b : Bool) (c : (Fin n ⊕ Bool) → Bool) =>
        (∀ x : Fin n, c (.inl (f i x)) = c (.inl x)) ∧
        (∀ t : Bool, c (.inr t) = c (.inl (p i (if b = true then Bool.not t else t))))
      let joined := fun (i : Fin n) (b : Bool) (j : Fin n) (e : Bool) =>
        ∀ c : (Fin n ⊕ Bool) → Bool, row i b c → row j e c → ∀ u v, c u = c v
      let D := fun (i j : Fin n) (d : Bool) => joined i false j d
      let paths : Prop :=
        ∀ (i : Fin n) (c : Fin n → Bool),
          (∀ x, c (A x) = c x) → (∀ x, c (f i x) = c x) → ∀ a b, c a = c b
      6 ≤ n → Function.Involutive A → (∀ x, A x ≠ x) → shape → paths →
      (∀ i j : Fin n, i ≠ j → ∃ d : Bool, D i j d) →
        (∃ h : Fin n → Fin n, ∀ i : Fin n,
          h i ≠ i ∧ f (h i) (p i false) = p i true ∧
          (∀ j : Fin n, f j (p i false) = p i true → j = h i) ∧
          h (h i) ≠ i ∧ (∀ d : Bool, D i (h i) d)) ∧
        2 * n ≤ (Finset.univ.filter (fun v : Fin n × Fin n =>
          v.1 ≠ v.2 ∧ D v.1 v.2 false ∧ D v.1 v.2 true)).card) := by
  classical
  intro n A f p shape row joined D paths hn hA_inv hA_fpf hshape hpaths hconn
  have hpi_ne : ∀ i : Fin n, p i false ≠ p i true :=
    fun i heq => Bool.false_ne_true ((hshape i).2.1 heq)
  -- Helper: any subset of Fin n of card < n has an element outside it
  have hex_outside : ∀ T : Finset (Fin n), T.card < n → ∃ w : Fin n, w ∉ T := by
    intro T hT
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ T := fun x _ => hall x
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  -- 1. No edge shared between A and any f i
  have h_no_A_f : ∀ i x : Fin n, A x ≠ f i x := by
    intro i x heq
    let y : Fin n := A x
    let T : Finset (Fin n) := {x, y}
    have hT_card : T.card < n := by
      have h1 : T.card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw⟩ := hex_outside T hT_card
    let c : Fin n → Bool := fun z => decide (z ∈ T)
    have hAy : A y = x := hA_inv x
    have hfx : f i x = y := heq.symm
    have hfy : f i y = x := by rw [← hfx, (hshape i).1 x]
    have hcA : ∀ z : Fin n, c (A z) = c z := by
      intro z
      dsimp only [c, T]
      by_cases hz : z ∈ ({x, y} : Finset (Fin n))
      · have hAz : A z ∈ ({x, y} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl hAy
        simp [hz, hAz]
      · have hAz : A z ∉ ({x, y} : Finset (Fin n)) := by
          intro hmem
          apply hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h1
          · exact Or.inr (hA_inv.injective (h1.trans hAy.symm))
          · exact Or.inl (hA_inv.injective h1)
        simp [hz, hAz]
    have hcf : ∀ z : Fin n, c (f i z) = c z := by
      intro z
      dsimp only [c, T]
      by_cases hz : z ∈ ({x, y} : Finset (Fin n))
      · have hfz : f i z ∈ ({x, y} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact Or.inr hfx
          · exact Or.inl hfy
        simp [hz, hfz]
      · have hfz : f i z ∉ ({x, y} : Finset (Fin n)) := by
          intro hmem
          apply hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h1
          · exact Or.inr ((hshape i).1.injective (h1.trans hfy.symm))
          · exact Or.inl ((hshape i).1.injective (h1.trans hfx.symm))
        simp [hz, hfz]
    have hconst := hpaths i c hcA hcf x w
    have hcx : c x = true := by simp [c, T]
    have hcw : c w = false := by simp [c, hw]
    rw [hcx, hcw] at hconst
    simp at hconst
  -- 2. No edge shared between distinct f i and f j
  have h_no_f_f : ∀ i j x : Fin n, i ≠ j → f i x ≠ x → f i x ≠ f j x := by
    intro i j x hij hfix heq
    let y : Fin n := f i x
    let T : Finset (Fin n) := {x, y}
    have hfx : f i x = y := rfl
    have hfy : f i y = x := (hshape i).1 x
    have hgx : f j x = y := heq.symm
    have hgy : f j y = x := by rw [← hgx, (hshape j).1 x]
    have hxy : x ≠ y := hfix.symm
    have hnot_p : ∀ (k : Fin n) (t : Bool), (f k x = y ∧ f k y = x) → p k t ∉ T := by
      intro k t hk hmem
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hfixk : f k (p k t) = p k t := by
        rw [(hshape k).2.2]
        cases t
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hmem with h1 | h1
      · rw [h1, hk.1] at hfixk; exact hxy hfixk.symm
      · rw [h1, hk.2] at hfixk; exact hxy hfixk
    let c : (Fin n ⊕ Bool) → Bool := Sum.elim (fun z => decide (z ∈ T)) (fun _ => false)
    have hrow_of : ∀ (k : Fin n) (b : Bool), (f k x = y ∧ f k y = x) → row k b c := by
      intro k b hk
      constructor
      · intro z
        dsimp only [c, Sum.elim_inl]
        by_cases hz : z ∈ T
        · have hkz : f k z ∈ T := by
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inr hk.1
            · exact Or.inl hk.2
          simp [hz, hkz]
        · have hkz : f k z ∉ T := by
            intro hmem
            apply hz
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            rcases hmem with h1 | h1
            · exact Or.inr ((hshape k).1.injective (h1.trans hk.2.symm))
            · exact Or.inl ((hshape k).1.injective (h1.trans hk.1.symm))
          simp [hz, hkz]
      · intro t
        dsimp only [c, Sum.elim_inr, Sum.elim_inl]
        have hnp := hnot_p k (if b = true then !t else t) hk
        simp [hnp]
    obtain ⟨d, hd⟩ := hconn i j hij
    have heqc := hd c (hrow_of i false ⟨hfx, hfy⟩) (hrow_of j d ⟨hgx, hgy⟩) (.inl x) (.inr false)
    simp [c, T] at heqc
  -- 3. Exhaustion of all n*(n-1) ordered distinct pairs by A and f_0, ..., f_{n-1}
  have h_cover : ∀ u v : Fin n, u ≠ v → A u = v ∨ ∃ j : Fin n, f j u = v := by
    let E_all : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 ≠ q.2)
    let E_A : Finset (Fin n × Fin n) := Finset.univ.image (fun x : Fin n => (x, A x))
    let E_f : Fin n → Finset (Fin n × Fin n) := fun j =>
      (Finset.univ.filter (fun x : Fin n => f j x ≠ x)).image (fun x => (x, f j x))
    let E_F : Finset (Fin n × Fin n) := Finset.univ.biUnion E_f
    let E_cov : Finset (Fin n × Fin n) := E_A ∪ E_F
    have hsub : E_cov ⊆ E_all := by
      intro q hq
      simp only [E_cov, E_A, E_F, E_f, E_all, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rcases hq with ⟨x, rfl⟩ | ⟨j, x, hx, rfl⟩
      · exact (hA_fpf x).symm
      · exact hx.symm
    have hdisj_AF : Disjoint E_A E_F := by
      rw [Finset.disjoint_left]
      intro q hqA hqF
      simp only [E_A, Finset.mem_image, Finset.mem_univ, true_and] at hqA
      simp only [E_F, E_f, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hqF
      obtain ⟨x, rfl⟩ := hqA
      obtain ⟨j, y, _, hy⟩ := hqF
      have hxy : y = x := congrArg Prod.fst hy
      have hval : f j y = A x := congrArg Prod.snd hy
      rw [hxy] at hval
      exact h_no_A_f j x hval.symm
    have hdisj_FF : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) E_f := by
      intro i _ j _ hij
      change Disjoint (E_f i) (E_f j)
      rw [Finset.disjoint_left]
      intro q hqi hqj
      simp only [E_f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hqi hqj
      obtain ⟨x, hfx, rfl⟩ := hqi
      obtain ⟨y, _, hy⟩ := hqj
      have hxy : y = x := congrArg Prod.fst hy
      have hval : f j y = f i x := congrArg Prod.snd hy
      rw [hxy] at hval
      exact h_no_f_f i j x hij hfx hval.symm
    have hcard_EA : E_A.card = n := by
      dsimp only [E_A]
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
      simp
    have hcard_Ef : ∀ j : Fin n, (E_f j).card = n - 2 := by
      intro j
      dsimp only [E_f]
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
      let Sfix := Finset.univ.filter (fun x : Fin n => f j x = x)
      let Smov := Finset.univ.filter (fun x : Fin n => f j x ≠ x)
      have hdisj : Disjoint Sfix Smov := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
      have hunion : Sfix ∪ Smov = Finset.univ := by
        ext x; simp only [Sfix, Smov, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (f j x = x))
      have hSfix_eq : Sfix = {p j false, p j true} := by
        ext x; simp only [Sfix, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact (hshape j).2.2 x
      have hcard_fix : Sfix.card = 2 := by
        rw [hSfix_eq, Finset.card_pair (hpi_ne j)]
      have htot : Sfix.card + Smov.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      change Smov.card = n - 2
      omega
    have hcard_EF : E_F.card = n * (n - 2) := by
      dsimp only [E_F]
      rw [Finset.card_biUnion hdisj_FF]
      simp [hcard_Ef]
    have hcard_cov : E_cov.card = n * (n - 1) := by
      dsimp only [E_cov]
      rw [Finset.card_union_of_disjoint hdisj_AF, hcard_EA, hcard_EF]
      have hsub1 : n - 1 = (n - 2) + 1 := by omega
      rw [hsub1, mul_add, mul_one, add_comm]
    have hcard_all : E_all.card = n * (n - 1) := by
      let E_diag : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q.1 = q.2)
      have hdisj : Disjoint E_diag E_all := by
        rw [Finset.disjoint_filter]; intro q _ h1 h2; exact h2 h1
      have hunion : E_diag ∪ E_all = Finset.univ := by
        ext q; simp only [E_diag, E_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (q.1 = q.2))
      have hdiag_eq : E_diag = Finset.univ.image (fun x : Fin n => (x, x)) := by
        ext ⟨a, b⟩
        simp only [E_diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨a, rfl, h⟩
        · rintro ⟨x, rfl, rfl⟩; rfl
      have hcard_diag : E_diag.card = n := by
        rw [hdiag_eq, Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
        simp
      have htot : E_diag.card + E_all.card = n * n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hmul : n + n * (n - 1) = n * n := by
        have : n = (n - 1) + 1 := by omega
        calc n + n * (n - 1) = n * ((n - 1) + 1) := by ring
          _ = n * n := by rw [← this]
      omega
    have heq_all : E_cov = E_all := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_cov, hcard_all])
    intro u v huv
    have hmem : (u, v) ∈ E_cov := by
      rw [heq_all]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    simp only [E_cov, E_A, E_F, E_f, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hmem
    rcases hmem with ⟨x, rfl, hAx⟩ | ⟨j, x, _, rfl, hfx⟩
    · exact Or.inl hAx
    · exact Or.inr ⟨j, hfx⟩
  -- 4. A cannot pair p i false with p i true
  have hA_not_omitted : ∀ i : Fin n, A (p i false) ≠ p i true := by
    intro i heq
    let T : Finset (Fin n) := {p i false, p i true}
    have hT_card : T.card < n := by
      have : T.card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨w, hw⟩ := hex_outside T hT_card
    let c : Fin n → Bool := fun z => decide (z ∈ T)
    have hA1 : A (p i true) = p i false := by rw [← heq, hA_inv]
    have hcA : ∀ z : Fin n, c (A z) = c z := by
      intro z
      dsimp only [c, T]
      by_cases hz : z ∈ ({p i false, p i true} : Finset (Fin n))
      · have hAz : A z ∈ ({p i false, p i true} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact Or.inr heq
          · exact Or.inl hA1
        simp [hz, hAz]
      · have hAz : A z ∉ ({p i false, p i true} : Finset (Fin n)) := by
          intro hmem
          apply hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h1
          · exact Or.inr (hA_inv.injective (h1.trans hA1.symm))
          · exact Or.inl (hA_inv.injective (h1.trans heq.symm))
        simp [hz, hAz]
    have hcf : ∀ z : Fin n, c (f i z) = c z := by
      intro z
      dsimp only [c, T]
      by_cases hz : z ∈ ({p i false, p i true} : Finset (Fin n))
      · have hfixz : f i z = z := by
          rw [(hshape i).2.2]
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
        rw [hfixz]
      · have hfz : f i z ∉ ({p i false, p i true} : Finset (Fin n)) := by
          intro hmem
          have hfixfz : f i (f i z) = f i z := by
            rw [(hshape i).2.2]
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
          rw [(hshape i).1 z] at hfixfz
          exact hz (hfixfz.symm ▸ hmem)
        simp [hz, hfz]
    have hconst := hpaths i c hcA hcf (p i false) w
    have hc0 : c (p i false) = true := by simp [c, T]
    have hcw : c w = false := by simp [c, hw]
    rw [hc0, hcw] at hconst
    simp at hconst
  -- 5. Existence and uniqueness of owner h i
  have hex_owner : ∀ i : Fin n, ∃ j : Fin n, f j (p i false) = p i true := by
    intro i
    rcases h_cover (p i false) (p i true) (hpi_ne i) with hA | hj
    · exact False.elim (hA_not_omitted i hA)
    · exact hj
  let h : Fin n → Fin n := fun i => Classical.choose (hex_owner i)
  have hh_spec : ∀ i : Fin n, f (h i) (p i false) = p i true :=
    fun i => Classical.choose_spec (hex_owner i)
  have hh_ne : ∀ i : Fin n, h i ≠ i := by
    intro i heq
    have h1 := hh_spec i
    rw [heq] at h1
    have hfix : f i (p i false) = p i false := ((hshape i).2.2 _).mpr (Or.inl rfl)
    rw [hfix] at h1
    exact hpi_ne i h1
  have hh_uniq : ∀ i j : Fin n, f j (p i false) = p i true → j = h i := by
    intro i j hj
    by_contra hne
    have hfix : f j (p i false) ≠ p i false := by rw [hj]; exact (hpi_ne i).symm
    exact h_no_f_f j (h i) (p i false) hne hfix (hj.trans (hh_spec i).symm)
  -- 6. No mutual ownership: h (h i) ≠ i
  have hh_no_two : ∀ i : Fin n, h (h i) ≠ i := by
    intro i heq
    let j : Fin n := h i
    have hij : i ≠ j := (hh_ne i).symm
    have hfj0 : f j (p i false) = p i true := hh_spec i
    have hfj1 : f j (p i true) = p i false := by rw [← hfj0, (hshape j).1]
    have hfi0 : f i (p j false) = p j true := by have := hh_spec j; dsimp only [j] at this ⊢; rwa [heq] at this
    have hfi1 : f i (p j true) = p j false := by rw [← hfi0, (hshape i).1]
    let T : Finset (Fin n) := {p i false, p i true, p j false, p j true}
    have hT_card : T.card < n := by
      have h1 : T.card ≤ 4 := by
        calc T.card ≤ ({p i true, p j false, p j true} : Finset (Fin n)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ({p j false, p j true} : Finset (Fin n)).card + 1 + 1 := by
              have := Finset.card_insert_le (p i true) ({p j false, p j true} : Finset (Fin n)); omega
          _ ≤ 2 + 1 + 1 := by have := Finset.card_le_two (a := p j false) (b := p j true); omega
      omega
    obtain ⟨w, hw⟩ := hex_outside T hT_card
    let c : (Fin n ⊕ Bool) → Bool := Sum.elim (fun z => decide (z ∈ T)) (fun _ => true)
    have hclosed_T : ∀ k : Fin n, (∀ z ∈ T, f k z ∈ T) → ∀ z : Fin n, c (.inl (f k z)) = c (.inl z) := by
      intro k hk z
      dsimp only [c, Sum.elim_inl]
      by_cases hz : z ∈ T
      · simp [hz, hk z hz]
      · have hfz : f k z ∉ T := by
          intro hmem
          have := hk (f k z) hmem
          rw [(hshape k).1 z] at this
          exact hz this
        simp [hz, hfz]
    have hclosed_i : ∀ z ∈ T, f i z ∈ T := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inl (((hshape i).2.2 _).mpr (Or.inl rfl))
      · exact Or.inr (Or.inl (((hshape i).2.2 _).mpr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr hfi0))
      · exact Or.inr (Or.inr (Or.inl hfi1))
    have hclosed_j : ∀ z ∈ T, f j z ∈ T := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl hfj0)
      · exact Or.inl hfj1
      · exact Or.inr (Or.inr (Or.inl (((hshape j).2.2 _).mpr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (((hshape j).2.2 _).mpr (Or.inr rfl))))
    have hrow_i : row i false c := by
      refine ⟨hclosed_T i hclosed_i, fun t => ?_⟩
      dsimp only [c, Sum.elim_inr, Sum.elim_inl]
      cases t <;> simp [T]
    have hrow_j : ∀ d : Bool, row j d c := by
      intro d
      refine ⟨hclosed_T j hclosed_j, fun t => ?_⟩
      dsimp only [c, Sum.elim_inr, Sum.elim_inl]
      cases d <;> cases t <;> simp [T]
    obtain ⟨d, hd⟩ := hconn i j hij
    have heqc := hd c hrow_i (hrow_j d) (.inl w) (.inr false)
    simp [c, hw] at heqc
  -- 7. Both orders work for (i, h i)
  have hh_free : ∀ i : Fin n, ∀ d : Bool, D i (h i) d := by
    intro i d c hri hrj u v
    obtain ⟨d0, hd0⟩ := hconn i (h i) (hh_ne i).symm
    have hc_pi : c (.inl (p i false)) = c (.inl (p i true)) := by
      have h1 := hrj.1 (p i false)
      rw [hh_spec i] at h1
      exact h1.symm
    have hpar := OmittedEdgeOwnersAux.port_parity (f i) (f (h i)) (p i) (p (h i))
      (fun x => c (.inl x)) (hshape i) (hshape (h i)) ⟨hri.1, hrj.1⟩
    have hc_pj : c (.inl (p (h i) false)) = c (.inl (p (h i) true)) := hpar.mp hc_pi
    have hrj0 : row (h i) d0 c := by
      refine ⟨hrj.1, fun t => ?_⟩
      rw [hrj.2 t]
      cases d <;> cases d0 <;> cases t <;> simp [hc_pj]
    exact hd0 c hri hrj0 u v
  -- Symmetry of free pairs
  have hD_symm : ∀ i j : Fin n, D i j false → D i j true → D j i false ∧ D j i true := by
    intro i j hDf hDt
    have hswap : ∀ d : Bool, D i j d → D j i d := by
      intro d hDij c hrj hri u v
      let c' : (Fin n ⊕ Bool) → Bool :=
        Sum.elim (fun x => c (.inl x)) (fun t => c (.inr (if d = true then Bool.not t else t)))
      have hri' : row i false c' := by
        refine ⟨hri.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have h1 := hri.2 (if d = true then Bool.not t else t)
        cases d <;> cases t <;> simpa using h1
      have hrj' : row j d c' := by
        refine ⟨hrj.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have h1 := hrj.2 (if d = true then Bool.not t else t)
        cases d <;> cases t <;> simpa using h1
      have hconst := hDij c' hri' hrj'
      have hto : ∀ z : Fin n ⊕ Bool, c z = c' (.inl (p i false)) := by
        rintro (x | t)
        · exact hconst (.inl x) (.inl (p i false))
        · have h1 := hconst (.inr (if d = true then Bool.not t else t)) (.inl (p i false))
          dsimp only [c', Sum.elim_inr, Sum.elim_inl] at h1
          cases d <;> cases t <;> simpa [c'] using h1
      rw [hto u, hto v]
    exact ⟨hswap false hDf, hswap true hDt⟩
  refine ⟨⟨h, fun i => ⟨hh_ne i, hh_spec i, hh_uniq i, hh_no_two i, hh_free i⟩⟩, ?_⟩
  -- Count 2n ordered free pairs: (i, h i) and (h i, i)
  let F := Finset.univ.filter (fun v : Fin n × Fin n => v.1 ≠ v.2 ∧ D v.1 v.2 false ∧ D v.1 v.2 true)
  let S1 : Finset (Fin n × Fin n) := Finset.univ.image (fun i : Fin n => (i, h i))
  let S2 : Finset (Fin n × Fin n) := Finset.univ.image (fun i : Fin n => (h i, i))
  have hS1_sub : S1 ⊆ F := by
    intro v hv
    simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hh_ne i).symm, hh_free i false, hh_free i true⟩
  have hS2_sub : S2 ⊆ F := by
    intro v hv
    simp only [S2, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    have hsym := hD_symm i (h i) (hh_free i false) (hh_free i true)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_ne i, hsym.1, hsym.2⟩
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at hv1
    simp only [S2, Finset.mem_image, Finset.mem_univ, true_and] at hv2
    obtain ⟨i, rfl⟩ := hv1
    obtain ⟨j, hj⟩ := hv2
    have h1 : h j = i := congrArg Prod.fst hj
    have h2 : j = h i := congrArg Prod.snd hj
    have h3 : h (h j) = j := by rw [h1, h2]
    exact hh_no_two j h3
  have hcard1 : S1.card = n := by
    dsimp only [S1]
    rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.fst hab)]
    simp
  have hcard2 : S2.card = n := by
    dsimp only [S2]
    rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab)]
    simp
  have hunion_sub : S1 ∪ S2 ⊆ F := Finset.union_subset hS1_sub hS2_sub
  have hle := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hle
  change 2 * n ≤ F.card
  omega
