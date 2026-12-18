import Mathlib

namespace CappedRowRestorationAux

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

-- Alternating walk starting from p false:
-- w 0 = p false, w (k + 1) = if Even k then g (w k) else f (w k)
private def altWalk {X : Type} (f g : X → X) (x0 : X) : ℕ → X
  | 0 => x0
  | k + 1 => if Even k then g (altWalk f g x0 k) else f (altWalk f g x0 k)

private lemma altWalk_path_dichotomy {X : Type} [Fintype X] [DecidableEq X]
    (f g : X → X) (p q : Bool → X)
    (hf : Function.Involutive f ∧ Function.Injective p ∧
      ∀ x : X, f x = x ↔ (x = p false ∨ x = p true))
    (hg : Function.Involutive g ∧ Function.Injective q ∧
      ∀ x : X, g x = x ↔ (x = q false ∨ x = q true)) :
    ∃ P : Finset X,
      (∀ x : X, f x ∈ P ↔ x ∈ P) ∧
      (∀ x : X, g x ∈ P ↔ x ∈ P) ∧
      p false ∈ P ∧
      (∀ c : X → Bool, (∀ x, c (f x) = c x) → (∀ x, c (g x) = c x) →
        ∀ x ∈ P, c x = c (p false)) ∧
      ((p true ∈ P ∧ q false ∉ P ∧ q true ∉ P) ∨
        (∃ d0 : Bool, p true ∉ P ∧ q d0 ∈ P ∧ q (!d0) ∉ P)) := by
  let w : ℕ → X := altWalk f g (p false)
  have hw0 : w 0 = p false := rfl
  have hw_step : ∀ k : ℕ, w (k + 1) = if Even k then g (w k) else f (w k) := fun _ => rfl
  have hf_p0 : f (p false) = p false := (hf.2.2 _).mpr (Or.inl rfl)
  have hne_p : p false ≠ p true := fun h => Bool.false_ne_true (hf.2.1 h)
  have hne_q : q false ≠ q true := fun h => Bool.false_ne_true (hg.2.1 h)
  -- Since X is finite, w is not injective, so there is a first repeat b
  have hex_rep : ∃ b : ℕ, ∃ a < b, w a = w b := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective w := by
      intro a b hab
      rcases lt_trichotomy a b with h1 | rfl | h2
      · exact False.elim (hno b a h1 hab)
      · rfl
      · exact False.elim (hno a b h2 hab.symm)
    exact not_injective_infinite_finite w hinj
  let b : ℕ := Nat.find hex_rep
  have hb_spec : ∃ a < b, w a = w b := Nat.find_spec hex_rep
  have hb_min : ∀ b' < b, ∀ a' < b', w a' ≠ w b' := by
    intro b' hb' a' ha' heq
    exact Nat.find_min hex_rep hb' ⟨a', ha', heq⟩
  obtain ⟨a, hab, hawb⟩ := hb_spec
  -- Show b = a + 1!
  have hba : b = a + 1 := by
    by_contra hne
    have hgt : a + 1 < b := by omega
    by_cases hpar : Even a ↔ Even b
    · -- Same parity
      cases a with
      | zero =>
        have hbeven : Even b := hpar.mp ⟨0, rfl⟩
        have hb1_odd : ¬ Even (b - 1) := by
          obtain ⟨r, hr⟩ := hbeven
          intro ⟨s, hs⟩; omega
        have hstep : w b = f (w (b - 1)) := by
          have hb_eq : b = (b - 1) + 1 := by omega
          conv_lhs => rw [hb_eq, hw_step]
          simp [hb1_odd]
        have hwb1 : w (b - 1) = w 0 := by
          have : f (w (b - 1)) = f (w 0) := by rw [← hstep, ← hawb, hw0, hf_p0]
          exact hf.1.injective this
        exact hb_min (b - 1) (by omega) 0 (by omega) hwb1.symm
      | succ a' =>
        have ha_eq : a' + 1 = a' + 1 := rfl
        have hb_eq : b = (b - 1) + 1 := by omega
        have hpar' : Even a' ↔ Even (b - 1) := by
          simp only [Nat.even_add_one] at hpar
          have : Even b ↔ ¬ Even (b - 1) := by
            conv_lhs => rw [hb_eq]
            exact Nat.even_add_one
          tauto
        by_cases he : Even a'
        · have he' : Even (b - 1) := hpar'.mp he
          have h1 : w (a' + 1) = g (w a') := by rw [hw_step]; simp [he]
          have h2 : w b = g (w (b - 1)) := by conv_lhs => rw [hb_eq, hw_step]; simp [he']
          have : w a' = w (b - 1) := hg.1.injective (by rw [← h1, ← h2, hawb])
          exact hb_min (b - 1) (by omega) a' (by omega) this
        · have he' : ¬ Even (b - 1) := fun h => he (hpar'.mpr h)
          have h1 : w (a' + 1) = f (w a') := by rw [hw_step]; simp [he]
          have h2 : w b = f (w (b - 1)) := by conv_lhs => rw [hb_eq, hw_step]; simp [he']
          have : w a' = w (b - 1) := hf.1.injective (by rw [← h1, ← h2, hawb])
          exact hb_min (b - 1) (by omega) a' (by omega) this
    · -- Opposite parity: b - a is odd and >= 3, so a + 1 < b - 1 < b
      have hgt2 : a + 1 < b - 1 := by
        by_contra hle
        have hbe : b = a + 2 := by omega
        rw [hbe] at hpar
        exact hpar (by simp [Nat.even_add_one])
      have hb_eq : b = (b - 1) + 1 := by omega
      have hpar_prev : Even a ↔ Even (b - 1) := by
        have : Even b ↔ ¬ Even (b - 1) := by
          conv_lhs => rw [hb_eq]
          exact Nat.even_add_one
        tauto
      by_cases he : Even a
      · have he' : Even (b - 1) := hpar_prev.mp he
        have h1 : w (a + 1) = g (w a) := by rw [hw_step]; simp [he]
        have h2 : w b = g (w (b - 1)) := by conv_lhs => rw [hb_eq, hw_step]; simp [he']
        have h3 : w (a + 1) = w (b - 1) := by rw [h1, hawb, h2, hg.1]
        exact hb_min (b - 1) (by omega) (a + 1) hgt2 h3
      · have he' : ¬ Even (b - 1) := fun h => he (hpar_prev.mpr h)
        have h1 : w (a + 1) = f (w a) := by rw [hw_step]; simp [he]
        have h2 : w b = f (w (b - 1)) := by conv_lhs => rw [hb_eq, hw_step]; simp [he']
        have h3 : w (a + 1) = w (b - 1) := by rw [h1, hawb, h2, hf.1]
        exact hb_min (b - 1) (by omega) (a + 1) hgt2 h3
  -- So a is the length L! w 0, ..., w a are all distinct and w (a + 1) = w a.
  have hwa_fix : w (a + 1) = w a := by rw [← hba]; exact hawb.symm
  have hdistinct : ∀ r s : ℕ, r ≤ a → s ≤ a → w r = w s → r = s := by
    intro r s hr hs hrs
    rcases lt_trichotomy r s with h1 | rfl | h2
    · exact False.elim (hb_min s (by omega) r h1 hrs)
    · rfl
    · exact False.elim (hb_min r (by omega) s h2 hrs.symm)
  let P : Finset X := (Finset.range (a + 1)).image w
  have hf_img : ∀ k ≤ a, f (w k) ∈ P := by
    intro k hk
    by_cases hk0 : k = 0
    · rw [hk0, hw0, hf_p0]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hw0⟩
    · by_cases he : Even k
      · have hk1 : ¬ Even (k - 1) := by
          obtain ⟨r, hr⟩ := he; intro ⟨s, hs⟩; omega
        have hstep : w k = f (w (k - 1)) := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this, hw_step]; simp [hk1]
        have hfw : f (w k) = w (k - 1) := by rw [hstep, hf.1]
        rw [hfw]
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · by_cases hka : k = a
        · have hstep : w (a + 1) = f (w a) := by rw [hw_step]; simp [hka ▸ he]
          rw [hka, ← hstep, hwa_fix]
          exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
        · have hstep : w (k + 1) = f (w k) := by rw [hw_step]; simp [he]
          rw [← hstep]
          exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hg_img : ∀ k ≤ a, g (w k) ∈ P := by
    intro k hk
    by_cases he : Even k
    · by_cases hka : k = a
      · have hstep : w (a + 1) = g (w a) := by rw [hw_step]; simp [hka ▸ he]
        rw [hka, ← hstep, hwa_fix]
        exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
      · have hstep : w (k + 1) = g (w k) := by rw [hw_step]; simp [he]
        rw [← hstep]
        exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hk0 : k ≠ 0 := fun h => he (h ▸ ⟨0, rfl⟩)
      have hk1 : Even (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.even_add_one] at he
        exact not_not.mp he
      have hstep : w k = g (w (k - 1)) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, hw_step]; simp [hk1]
      have hgw : g (w k) = w (k - 1) := by rw [hstep, hg.1]
      rw [hgw]
      exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hf_P : ∀ x : X, f x ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro hfx
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hfx
      have := hf_img k (by have := Finset.mem_range.mp hk; omega)
      rwa [hwk, hf.1] at this
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hf_img k (by have := Finset.mem_range.mp hk; omega)
  have hg_P : ∀ x : X, g x ∈ P ↔ x ∈ P := by
    intro x
    constructor
    · intro hgx
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hgx
      have := hg_img k (by have := Finset.mem_range.mp hk; omega)
      rwa [hwk, hg.1] at this
    · intro hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact hg_img k (by have := Finset.mem_range.mp hk; omega)
  have hp0_P : p false ∈ P :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hw0⟩
  have hconst_P : ∀ c : X → Bool, (∀ x, c (f x) = c x) → (∀ x, c (g x) = c x) →
      ∀ x ∈ P, c x = c (p false) := by
    intro c hcf hcg x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    clear hx
    have hwk : ∀ n : ℕ, c (w n) = c (p false) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [hw_step]
        by_cases he : Even n
        · simp only [he, ↓reduceIte, hcg, ih]
        · simp only [he, ↓reduceIte, hcf, ih]
    exact hwk k
  -- Helper: no interior step is fixed by f or g
  have hnot_fix_f : ∀ k ≤ a, k ≠ 0 → (k ≠ a ∨ Even a) → f (w k) ≠ w k := by
    intro k hk hk0 hk_end hfix
    by_cases he : Even k
    · have hk1 : ¬ Even (k - 1) := by obtain ⟨r, hr⟩ := he; intro ⟨s, hs⟩; omega
      have hstep : w k = f (w (k - 1)) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, hw_step]; simp [hk1]
      have hprev : w (k - 1) = w k := by rw [← hf.1 (w (k - 1)), ← hstep, hfix]
      have := hdistinct (k - 1) k (by omega) hk hprev
      omega
    · have hka : k ≠ a := by
        rintro rfl
        rcases hk_end with h | h
        · exact h rfl
        · exact he h
      have hstep : w (k + 1) = f (w k) := by rw [hw_step]; simp [he]
      have hnext : w (k + 1) = w k := hstep.trans hfix
      have := hdistinct (k + 1) k (by omega) hk hnext
      omega
  have hnot_fix_g : ∀ k ≤ a, (k ≠ a ∨ ¬ Even a) → g (w k) ≠ w k := by
    intro k hk hk_end hfix
    by_cases he : Even k
    · have hka : k ≠ a := by
        rintro rfl
        rcases hk_end with h | h
        · exact h rfl
        · exact h he
      have hstep : w (k + 1) = g (w k) := by rw [hw_step]; simp [he]
      have hnext : w (k + 1) = w k := hstep.trans hfix
      have := hdistinct (k + 1) k (by omega) hk hnext
      omega
    · have hk0 : k ≠ 0 := fun h => he (h ▸ ⟨0, rfl⟩)
      have hk1 : Even (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.even_add_one] at he
        exact not_not.mp he
      have hstep : w k = g (w (k - 1)) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, hw_step]; simp [hk1]
      have hprev : w (k - 1) = w k := by rw [← hg.1 (w (k - 1)), ← hstep, hfix]
      have := hdistinct (k - 1) k (by omega) hk hprev
      omega
  refine ⟨P, hf_P, hg_P, hp0_P, hconst_P, ?_⟩
  by_cases ha_even : Even a
  · -- Even a: w a is fixed by g, so w a = q d0, and p true ∉ P, q (!d0) ∉ P
    right
    have hwa_g : g (w a) = w a := by
      have hstep : w (a + 1) = g (w a) := by rw [hw_step]; simp [ha_even]
      rw [← hstep, hwa_fix]
    have hwa_q : w a = q false ∨ w a = q true := (hg.2.2 (w a)).mp hwa_g
    obtain ⟨d0, hd0⟩ : ∃ d0 : Bool, w a = q d0 := by
      rcases hwa_q with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    refine ⟨d0, ?_, ?_, ?_⟩
    · intro hp1
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hp1
      have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
      have hfix : f (w k) = w k := by rw [hwk]; exact (hf.2.2 _).mpr (Or.inr rfl)
      have hk0 : k ≠ 0 := by rintro rfl; exact hne_p (hw0.symm.trans hwk)
      exact hnot_fix_f k hka hk0 (Or.inr ha_even) hfix
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), hd0⟩
    · intro hq1
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hq1
      have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
      have hfix : g (w k) = w k := by
        rw [hwk, hg.2.2]; cases d0 <;> simp
      have hkne : k ≠ a := by
        rintro rfl
        rw [hd0] at hwk
        cases d0 <;> simp [hne_q, hne_q.symm] at hwk
      exact hnot_fix_g k hka (Or.inl hkne) hfix
  · -- Odd a: w a is fixed by f and a ≠ 0, so w a = p true, and q false ∉ P, q true ∉ P
    left
    have ha0 : a ≠ 0 := fun h => ha_even (h ▸ ⟨0, rfl⟩)
    have hwa_f : f (w a) = w a := by
      have hstep : w (a + 1) = f (w a) := by rw [hw_step]; simp [ha_even]
      rw [← hstep, hwa_fix]
    have hwa_p1 : w a = p true := by
      rcases (hf.2.2 (w a)).mp hwa_f with h0 | h1
      · have := hdistinct a 0 le_rfl (Nat.zero_le a) (h0.trans hw0.symm)
        exact False.elim (ha0 this)
      · exact h1
    refine ⟨Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), hwa_p1⟩, ?_, ?_⟩
    · intro hq0
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hq0
      have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
      have hfix : g (w k) = w k := by rw [hwk]; exact (hg.2.2 _).mpr (Or.inl rfl)
      exact hnot_fix_g k hka (Or.inr ha_even) hfix
    · intro hq1
      obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hq1
      have hka : k ≤ a := by have := Finset.mem_range.mp hk; omega
      have hfix : g (w k) = w k := by rw [hwk]; exact (hg.2.2 _).mpr (Or.inr rfl)
      exact hnot_fix_g k hka (Or.inr ha_even) hfix

end CappedRowRestorationAux

set_option maxHeartbeats 800000 in
theorem Conjectures.PerfectFactorsSixtyFour.CappedRowRestorationCount : (by
    classical
    exact ∀ (m : ℕ) (X : Type) [Fintype X]
        (f : Fin m → X → X) (p : Fin m → Bool → X),
      let shape : Prop :=
        ∀ i : Fin m, Function.Involutive (f i) ∧ Function.Injective (p i) ∧
          (∀ x : X, f i x = x ↔ (x = p i false ∨ x = p i true))
      let row := fun (i : Fin m) (b : Bool) (c : (X ⊕ Bool) → Bool) =>
        (∀ x : X, c (.inl (f i x)) = c (.inl x)) ∧
        (∀ t : Bool, c (.inr t) = c (.inl (p i (if b = true then Bool.not t else t))))
      let joined := fun (i : Fin m) (b : Bool) (j : Fin m) (e : Bool) =>
        ∀ c : (X ⊕ Bool) → Bool, row i b c → row j e c → ∀ u v, c u = c v
      let D := fun (i j : Fin m) (d : Bool) => joined i false j d
      let cap := fun (i : Fin m) (x : X) =>
        if x = p i false then p i true else if x = p i true then p i false else f i x
      let G := fun i j : Fin m =>
        i ≠ j ∧ (∀ c : X → Bool,
          (∀ x, c (cap i x) = c x) → (∀ x, c (cap j x) = c x) → ∀ a b, c a = c b)
      let step := fun u v : Fin m × Bool =>
        G u.1 v.1 ∧ joined u.1 u.2 v.1 v.2
      let blocked : Prop :=
        ∃ i : Fin m, Relation.ReflTransGen step (i, false) (i, true)
      let S := Finset.univ.filter (fun b : Fin m → Bool =>
        ∀ i j : Fin m, i ≠ j → joined i (b i) j (b j))
      let K := Finset.univ.filter (fun b : Fin m → Bool =>
        ∀ i j : Fin m, G i j → b i = b j)
      let contacts : Prop :=
        (∀ x : X, (Finset.univ.filter (fun i : Fin m =>
          x = p i false ∨ x = p i true)).card = 2) ∧
        (∀ i j : Fin m, i ≠ j → ∀ a b c d : Bool,
          p i a = p j b → p i c = p j d → a = c)
      shape → (∀ i j : Fin m, i ≠ j → ∃ d : Bool, D i j d) →
        (∀ i j : Fin m, i ≠ j → (G i j ↔ (∃! d : Bool, D i j d))) ∧
        S.card = (if blocked then 0 else K.card) ∧
        (contacts → S.card ≤ 2 ^ (m / 3))) := by
  classical
  intro m X _ f p shape row joined D cap G step blocked S K contacts hshape hconn
  -- Basic helpers
  have hpi_ne : ∀ i : Fin m, p i false ≠ p i true :=
    fun i h => Bool.false_ne_true ((hshape i).2.1 h)
  have hcap_iff : ∀ (i : Fin m) (c : X → Bool),
      (∀ x : X, c (cap i x) = c x) ↔
        ((∀ x : X, c (f i x) = c x) ∧ c (p i false) = c (p i true)) := by
    intro i c
    constructor
    · intro hcap
      have hpp : c (p i false) = c (p i true) := by
        have := hcap (p i false)
        simp only [cap, ↓reduceIte] at this
        exact this.symm
      refine ⟨fun x => ?_, hpp⟩
      by_cases h0 : x = p i false
      · rw [h0, ((hshape i).2.2 _).mpr (Or.inl rfl)]
      · by_cases h1 : x = p i true
        · rw [h1, ((hshape i).2.2 _).mpr (Or.inr rfl)]
        · have := hcap x
          simp only [cap, h0, h1, ↓reduceIte] at this
          exact this
    · rintro ⟨hcf, hpp⟩ x
      dsimp only [cap]
      split_ifs with h0 h1
      · rw [h0]; exact hpp.symm
      · rw [h1]; exact hpp
      · exact hcf x
  -- Two-port color test reduction for D i j d
  have hD_iff : ∀ (i j : Fin m) (d : Bool),
      D i j d ↔ (∀ c : X → Bool, (∀ x, c (f i x) = c x) → (∀ x, c (f j x) = c x) →
        c (p i false) = c (p j d) → ∀ a b, c a = c b) := by
    intro i j d
    constructor
    · intro hD c hci hcj heq a b
      let c' : (X ⊕ Bool) → Bool := Sum.elim c (fun t => c (p i t))
      have hpar := CappedRowRestorationAux.port_parity (f i) (f j) (p i) (p j) c
        (hshape i) (hshape j) ⟨hci, hcj⟩
      have hri : row i false c' := ⟨hci, fun _ => rfl⟩
      have hrj : row j d c' := by
        refine ⟨hcj, fun t => ?_⟩
        cases d <;> cases t
        · simpa [c'] using heq
        · simp only [c', Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          revert heq hpar
          generalize c (p i false) = a0; generalize c (p i true) = a1
          generalize c (p j false) = b0; generalize c (p j true) = b1
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
        · simpa [c'] using heq
        · simp only [c', Sum.elim_inr, Sum.elim_inl, ↓reduceIte, Bool.not_true]
          revert heq hpar
          generalize c (p i false) = a0; generalize c (p i true) = a1
          generalize c (p j false) = b0; generalize c (p j true) = b1
          cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
      exact hD c' hri hrj (.inl a) (.inl b)
    · intro hall c hri hrj u v
      have h0 : c (.inl (p i false)) = c (.inl (p j d)) := by
        have h1 := hri.2 false
        have h2 := hrj.2 false
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; exact h1.symm.trans h2
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2; exact h1.symm.trans h2
      have hconstX := hall (fun x => c (.inl x)) hri.1 hrj.1 h0
      have hto : ∀ z : X ⊕ Bool, c z = c (.inl (p i false)) := by
        rintro (x | t)
        · exact hconstX x (p i false)
        · rw [hri.2 t]; exact hconstX (p i (if false = true then !t else t)) (p i false)
      rw [hto u, hto v]
  -- joined i b j e ↔ D i j (xor b e)
  have hjoined_iff : ∀ (i j : Fin m) (b e : Bool),
      joined i b j e ↔ D i j (Bool.xor b e) := by
    intro i j b e
    constructor
    · intro hj c hri hrj u v
      let c' : (X ⊕ Bool) → Bool :=
        Sum.elim (fun x => c (.inl x)) (fun t => c (.inr (if b = true then Bool.not t else t)))
      have hri' : row i b c' := by
        refine ⟨hri.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have := hri.2 (if b = true then Bool.not t else t)
        cases b <;> cases t <;> simpa using this
      have hrj' : row j e c' := by
        refine ⟨hrj.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have := hrj.2 (if b = true then Bool.not t else t)
        cases b <;> cases e <;> cases t <;> simpa using this
      have hconst := hj c' hri' hrj'
      have hto : ∀ z : X ⊕ Bool, c z = c' (.inl (p i false)) := by
        rintro (x | t)
        · exact hconst (.inl x) (.inl (p i false))
        · have := hconst (.inr (if b = true then Bool.not t else t)) (.inl (p i false))
          cases b <;> cases t <;> simpa [c'] using this
      rw [hto u, hto v]
    · intro hD c hri hrj u v
      let c' : (X ⊕ Bool) → Bool :=
        Sum.elim (fun x => c (.inl x)) (fun t => c (.inr (if b = true then Bool.not t else t)))
      have hri' : row i false c' := by
        refine ⟨hri.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have := hri.2 (if b = true then Bool.not t else t)
        cases b <;> cases t <;> simpa using this
      have hrj' : row j (Bool.xor b e) c' := by
        refine ⟨hrj.1, fun t => ?_⟩
        dsimp only [c', Sum.elim_inr, Sum.elim_inl]
        have := hrj.2 (if b = true then Bool.not t else t)
        cases b <;> cases e <;> cases t <;> simpa using this
      have hconst := hD c' hri' hrj'
      have hto : ∀ z : X ⊕ Bool, c z = c' (.inl (p i false)) := by
        rintro (x | t)
        · exact hconst (.inl x) (.inl (p i false))
        · have := hconst (.inr (if b = true then Bool.not t else t)) (.inl (p i false))
          cases b <;> cases t <;> simpa [c'] using this
      rw [hto u, hto v]
  -- PART 1: G i j ↔ ∃! d, D i j d (for i ≠ j)
  have hpart1 : ∀ i j : Fin m, i ≠ j → (G i j ↔ (∃! d : Bool, D i j d)) := by
    intro i j hij
    obtain ⟨d_ex, hd_ex⟩ := hconn i j hij
    obtain ⟨P, hfP, hgP, hp0P, hconstP, hdich⟩ :=
      CappedRowRestorationAux.altWalk_path_dichotomy (f i) (f j) (p i) (p j) (hshape i) (hshape j)
    let cP : X → Bool := fun x => decide (x ∈ P)
    have hcP_i : ∀ x, cP (f i x) = cP x := fun x => by dsimp only [cP]; simp [hfP x]
    have hcP_j : ∀ x, cP (f j x) = cP x := fun x => by dsimp only [cP]; simp [hgP x]
    rcases hdich with ⟨hp1P, hq0P, hq1P⟩ | ⟨d0, hp1P, hqd0P, hqd1P⟩
    · -- Case 1: P contains p i false, p i true, and neither p j false nor p j true.
      -- Then ¬ G i j AND BOTH D i j false, D i j true hold (so ¬ ∃! d, D i j d).
      have hnotG : ¬ G i j := by
        intro hG
        have hci : ∀ x, cP (cap i x) = cP x :=
          (hcap_iff i cP).mpr ⟨hcP_i, by simp [cP, hp0P, hp1P]⟩
        have hcj : ∀ x, cP (cap j x) = cP x :=
          (hcap_iff j cP).mpr ⟨hcP_j, by simp [cP, hq0P, hq1P]⟩
        have heq := hG.2 cP hci hcj (p i false) (p j false)
        simp [cP, hp0P, hq0P] at heq
      have hbothD : ∀ d : Bool, D i j d := by
        intro d
        rw [hD_iff]
        intro c hci hcj heq a b
        have hpp : c (p i false) = c (p i true) := (hconstP c hci hcj (p i true) hp1P).symm
        have hpar := CappedRowRestorationAux.port_parity (f i) (f j) (p i) (p j) c
          (hshape i) (hshape j) ⟨hci, hcj⟩
        have hqq : c (p j false) = c (p j true) := hpar.mp hpp
        have heq_ex : c (p i false) = c (p j d_ex) := by
          cases d <;> cases d_ex
          · exact heq
          · exact heq.trans hqq
          · exact heq.trans hqq.symm
          · exact heq
        exact (hD_iff i j d_ex).mp hd_ex c hci hcj heq_ex a b
      have hnot_uniq : ¬ (∃! d : Bool, D i j d) := by
        rintro ⟨d, _, hd_uniq⟩
        have h1 := hd_uniq false (hbothD false)
        have h2 := hd_uniq true (hbothD true)
        exact Bool.false_ne_true (h1.trans h2.symm)
      exact ⟨fun h => False.elim (hnotG h), fun h => False.elim (hnot_uniq h)⟩
    · -- Case 2: P contains p i false and p j d0, and omits p i true and p j (!d0).
      -- Then ¬ D i j d0, so D i j (!d0) is unique, AND G i j holds!
      have hnotD0 : ¬ D i j d0 := by
        intro hD0
        have heq := (hD_iff i j d0).mp hD0 cP hcP_i hcP_j
          (by simp [cP, hp0P, hqd0P]) (p i false) (p i true)
        simp [cP, hp0P, hp1P] at heq
      have hD1 : D i j (!d0) := by
        by_cases heq : d_ex = d0
        · rw [heq] at hd_ex
          exact False.elim (hnotD0 hd_ex)
        · have heq' : d_ex = !d0 := by revert heq; cases d_ex <;> cases d0 <;> decide
          rwa [← heq']
      have huniq : ∃! d : Bool, D i j d := by
        refine ⟨!d0, hD1, fun d hd => ?_⟩
        by_contra hne
        have heq : d = d0 := by revert hne; cases d <;> cases d0 <;> decide
        rw [heq] at hd
        exact hnotD0 hd
      have hG : G i j := by
        refine ⟨hij, fun c hci hcj a b => ?_⟩
        have hci' := (hcap_iff i c).mp hci
        have hcj' := (hcap_iff j c).mp hcj
        have h1 : c (p i false) = c (p j d0) := (hconstP c hci'.1 hcj'.1 (p j d0) hqd0P).symm
        have h2 : c (p j d0) = c (p j (!d0)) := by
          cases d0
          · exact hcj'.2
          · exact hcj'.2.symm
        exact (hD_iff i j (!d0)).mp hD1 c hci'.1 hcj'.1 (h1.trans h2) a b
      exact ⟨fun _ => huniq, fun _ => hG⟩
  -- Symmetry & equivariance properties of G, joined, step
  have hG_symm : ∀ i j : Fin m, G i j → G j i :=
    fun i j ⟨hij, h⟩ => ⟨hij.symm, fun c hcj hci a b => h c hci hcj a b⟩
  have hjoined_symm : ∀ i j b e, joined i b j e → joined j e i b :=
    fun i j b e h c hrj hri u v => h c hri hrj u v
  have hjoined_flip : ∀ i j b e, joined i (!b) j (!e) ↔ joined i b j e := by
    intro i j b e
    rw [hjoined_iff, hjoined_iff]
    cases b <;> cases e <;> simp
  have hstep_symm : ∀ u v, step u v → step v u :=
    fun u v ⟨hG, hj⟩ => ⟨hG_symm u.1 v.1 hG, hjoined_symm u.1 v.1 u.2 v.2 hj⟩
  have hrt_symm : ∀ u v, Relation.ReflTransGen step u v → Relation.ReflTransGen step v u := by
    intro u v huv
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hstep_symm _ _ hstep)).trans ih
  have hstep_flip : ∀ i j b e, step (i, b) (j, e) → step (i, !b) (j, !e) :=
    fun i j b e ⟨hG, hj⟩ => ⟨hG, (hjoined_flip i j b e).mpr hj⟩
  have hrt_flip : ∀ i j b e, Relation.ReflTransGen step (i, b) (j, e) →
      Relation.ReflTransGen step (i, !b) (j, !e) := by
    have hgen : ∀ u v : Fin m × Bool, Relation.ReflTransGen step u v →
        Relation.ReflTransGen step (u.1, !u.2) (v.1, !v.2) := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail w v _ hstep ih => exact ih.tail (hstep_flip w.1 v.1 w.2 v.2 hstep)
    exact fun i j b e h => hgen (i, b) (j, e) h
  have hG_uniq_step : ∀ i j b e1 e2, G i j → joined i b j e1 → joined i b j e2 → e1 = e2 := by
    intro i j b e1 e2 hG h1 h2
    obtain ⟨d, _, hd_uniq⟩ := (hpart1 i j hG.1).mp hG
    have hx1 := hd_uniq (Bool.xor b e1) ((hjoined_iff i j b e1).mp h1)
    have hx2 := hd_uniq (Bool.xor b e2) ((hjoined_iff i j b e2).mp h2)
    have hxeq : Bool.xor b e1 = Bool.xor b e2 := hx1.trans hx2.symm
    revert hxeq; cases b <;> cases e1 <;> cases e2 <;> decide
  have hG_ex_step : ∀ i j b, G i j → ∃ e : Bool, step (i, b) (j, e) := by
    intro i j b hG
    obtain ⟨d, hd⟩ := hconn i j hG.1
    refine ⟨Bool.xor b d, hG, (hjoined_iff i j b (Bool.xor b d)).mpr ?_⟩
    cases b <;> cases d <;> simpa using hd
  -- Propagation of b ∈ S along step*
  have hS_prop : ∀ (b : Fin m → Bool), b ∈ S →
      ∀ (i j : Fin m) (bi ej : Bool), Relation.ReflTransGen step (i, bi) (j, ej) →
        bi = b i → ej = b j := by
    intro b hb
    have hbS : ∀ u v : Fin m, u ≠ v → joined u (b u) v (b v) := (Finset.mem_filter.mp hb).2
    have hgen : ∀ u v : Fin m × Bool, Relation.ReflTransGen step u v → u.2 = b u.1 → v.2 = b v.1 := by
      intro u v hrt
      induction hrt with
      | refl => intro hu; exact hu
      | @tail w v _ hstep ih =>
        intro hu
        have hw : w.2 = b w.1 := ih hu
        have hj1 : joined w.1 (b w.1) v.1 v.2 := hw ▸ hstep.2
        have hj2 : joined w.1 (b w.1) v.1 (b v.1) := hbS w.1 v.1 hstep.1.1
        exact hG_uniq_step w.1 v.1 (b w.1) v.2 (b v.1) hstep.1 hj1 hj2
    exact fun i j bi ej hrt hbi => hgen (i, bi) (j, ej) hrt hbi
  -- PART 2: S.card = if blocked then 0 else K.card
  have hpart2 : S.card = (if blocked then 0 else K.card) := by
    by_cases hblk : blocked
    · simp only [hblk, ↓reduceIte]
      have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        obtain ⟨i, hrt⟩ := hblk
        cases hbi : b i
        · have := hS_prop b hb i i false true hrt hbi.symm
          rw [hbi] at this; exact Bool.false_ne_true this.symm
        · have hrt' := hrt_flip i i false true hrt
          simp only [Bool.not_false, Bool.not_true] at hrt'
          have := hS_prop b hb i i true false hrt' hbi.symm
          rw [hbi] at this; exact Bool.false_ne_true this
      rw [hemp, Finset.card_empty]
    · simp only [hblk, ↓reduceIte]
      -- Construct one valid assignment b0 ∈ S using canonical component representatives
      let RG : Fin m → Fin m → Prop := Relation.ReflTransGen G
      have hRG_symm : ∀ i j, RG i j → RG j i := by
        intro i j h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hG ih => exact (Relation.ReflTransGen.single (hG_symm _ _ hG)).trans ih
      have hRG_lift : ∀ i j b, RG i j → ∃ e : Bool, Relation.ReflTransGen step (i, b) (j, e) := by
        intro i j b h
        induction h with
        | refl => exact ⟨b, Relation.ReflTransGen.refl⟩
        | @tail k l _ hG ih =>
          obtain ⟨ek, hek⟩ := ih
          obtain ⟨el, hel⟩ := hG_ex_step k l ek hG
          exact ⟨el, hek.tail hel⟩
      let comp : Fin m → Finset (Fin m) := fun i => Finset.univ.filter (fun j => RG i j)
      have hcomp_ne : ∀ i, (comp i).Nonempty := fun i =>
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      let rep : Fin m → Fin m := fun i => (comp i).min' (hcomp_ne i)
      have hrep_eq : ∀ i j, RG i j → rep i = rep j := by
        intro i j hij
        have hceq : comp i = comp j := by
          ext k
          simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hik => (hRG_symm i j hij).trans hik, fun hjk => hij.trans hjk⟩
        dsimp only [rep]
        congr 1
      have hrep_RG : ∀ i, RG (rep i) i := fun i =>
        hRG_symm i (rep i) (Finset.mem_filter.mp (Finset.min'_mem (comp i) (hcomp_ne i))).2
      let b0 : Fin m → Bool := fun i =>
        decide (Relation.ReflTransGen step (rep i, false) (i, true))
      have hb0_reach : ∀ i, Relation.ReflTransGen step (rep i, false) (i, b0 i) := by
        intro i
        by_cases ht : Relation.ReflTransGen step (rep i, false) (i, true)
        · simp [b0, ht]
        · simp only [b0, ht, decide_false]
          obtain ⟨e, he⟩ := hRG_lift (rep i) i false (hrep_RG i)
          cases e
          · exact he
          · exact False.elim (ht he)
      have hb0_S : b0 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
        by_cases hGij : G i j
        · have hri : rep i = rep j := hrep_eq i j (Relation.ReflTransGen.single hGij)
          obtain ⟨e, he⟩ := hG_ex_step i j (b0 i) hGij
          have hreach_e : Relation.ReflTransGen step (rep j, false) (j, e) := by
            rw [← hri]; exact (hb0_reach i).tail he
          have hreach_bj : Relation.ReflTransGen step (rep j, false) (j, b0 j) := hb0_reach j
          have he_eq : e = b0 j := by
            by_contra hne
            have hloop : Relation.ReflTransGen step (j, b0 j) (j, e) :=
              (hrt_symm _ _ hreach_bj).trans hreach_e
            cases hbj : b0 j <;> cases hec : e
            · exact hne (hec.trans hbj.symm)
            · rw [hbj, hec] at hloop; exact hblk ⟨j, hloop⟩
            · rw [hbj, hec] at hloop
              have hf := hrt_flip j j true false hloop
              simp only [Bool.not_true, Bool.not_false] at hf
              exact hblk ⟨j, hf⟩
            · exact hne (hec.trans hbj.symm)
          rw [← he_eq]
          exact he.2
        · -- ¬ G i j and i ≠ j ⇒ both D i j false and D i j true hold!
          obtain ⟨d0, hd0⟩ := hconn i j hij
          have hnot_uniq : ¬ (∃! d : Bool, D i j d) := fun h => hGij ((hpart1 i j hij).mpr h)
          have hD_both : ∀ d : Bool, D i j d := by
            intro d
            by_cases hdd : d = d0
            · rwa [hdd]
            · by_contra hnd
              apply hnot_uniq
              refine ⟨d0, hd0, fun d' hd' => ?_⟩
              by_contra hne'
              have : d' = d := by revert hdd hne'; cases d <;> cases d0 <;> cases d' <;> decide
              rw [this] at hd'
              exact hnd hd'
          rw [hjoined_iff]
          exact hD_both _
      -- Bijection between K and S via k ↦ fun i => xor (b0 i) (k i)
      have hb0_prop : ∀ i j : Fin m, i ≠ j → joined i (b0 i) j (b0 j) := (Finset.mem_filter.mp hb0_S).2
      apply Finset.card_bij (fun (b : Fin m → Bool) _ => fun i => Bool.xor (b0 i) (b i))
      · intro b hb
        have hb_prop : ∀ i j : Fin m, i ≠ j → joined i (b i) j (b j) := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hGij => ?_⟩
        obtain ⟨d, _, hd_uniq⟩ := (hpart1 i j hGij.1).mp hGij
        have h1 := hd_uniq (Bool.xor (b0 i) (b0 j)) ((hjoined_iff i j (b0 i) (b0 j)).mp (hb0_prop i j hGij.1))
        have h2 := hd_uniq (Bool.xor (b i) (b j)) ((hjoined_iff i j (b i) (b j)).mp (hb_prop i j hGij.1))
        have hx : Bool.xor (b0 i) (b0 j) = Bool.xor (b i) (b j) := h1.trans h2.symm
        dsimp only
        revert hx
        generalize b0 i = x; generalize b0 j = y; generalize b i = u; generalize b j = v
        cases x <;> cases y <;> cases u <;> cases v <;> decide
      · intro b1 _ b2 _ heq
        funext i
        have h1 := congrFun heq i
        revert h1
        generalize b0 i = x; generalize b1 i = u; generalize b2 i = v
        cases x <;> cases u <;> cases v <;> decide
      · intro k hk
        have hk_prop : ∀ i j : Fin m, G i j → k i = k j := (Finset.mem_filter.mp hk).2
        refine ⟨fun i => Bool.xor (b0 i) (k i), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
          by_cases hGij : G i j
          · have hkeq := hk_prop i j hGij
            rw [hjoined_iff]
            have h1 := (hjoined_iff i j (b0 i) (b0 j)).mp (hb0_prop i j hij)
            have hx : Bool.xor (Bool.xor (b0 i) (k i)) (Bool.xor (b0 j) (k j)) =
                Bool.xor (b0 i) (b0 j) := by
              rw [hkeq]; cases b0 i <;> cases b0 j <;> cases k j <;> rfl
            rwa [hx]
          · obtain ⟨d0, hd0⟩ := hconn i j hij
            have hnot_uniq : ¬ (∃! d : Bool, D i j d) := fun h => hGij ((hpart1 i j hij).mpr h)
            have hD_both : ∀ d : Bool, D i j d := by
              intro d
              by_cases hdd : d = d0
              · rwa [hdd]
              · by_contra hnd
                apply hnot_uniq
                refine ⟨d0, hd0, fun d' hd' => ?_⟩
                by_contra hne'
                have : d' = d := by revert hdd hne'; cases d <;> cases d0 <;> cases d' <;> decide
                rw [this] at hd'; exact hnd hd'
            rw [hjoined_iff]
            exact hD_both _
        · funext i
          dsimp only
          cases b0 i <;> cases k i <;> rfl
  -- PART 3: contacts → S.card ≤ 2 ^ (m / 3)
  have hpart3 : contacts → S.card ≤ 2 ^ (m / 3) := by
    rintro ⟨hdeg2, hshare1⟩
    rw [hpart2]
    by_cases hblk : blocked
    · simp [hblk]
    · simp only [hblk, ↓reduceIte]
      -- Shared omission forces a G-edge
      have hshared_G : ∀ (i j : Fin m) (a b : Bool), i ≠ j → p i a = p j b → G i j := by
        intro i j a b hij hpab
        let x : X := p i a
        have hfix_i : f i x = x := ((hshape i).2.2 x).mpr (by cases a <;> simp [x])
        have hfix_j : f j x = x := ((hshape j).2.2 x).mpr (by dsimp only [x]; rw [hpab]; cases b <;> simp)
        let d_bad : Bool := Bool.xor a b
        let c : (X ⊕ Bool) → Bool := Sum.elim (fun z => decide (z = x)) (fun t => decide (t = a))
        have hri : row i false c := by
          refine ⟨fun z => ?_, fun t => ?_⟩
          · dsimp only [c, Sum.elim_inl]
            by_cases hz : z = x
            · rw [hz, hfix_i]
            · have hfz : f i z ≠ x := fun h => hz ((hshape i).1.injective (h.trans hfix_i.symm))
              simp [hz, hfz]
          · dsimp only [c, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte, x]
            by_cases ht : t = a
            · simp [ht]
            · have hne : p i t ≠ p i a := fun h => ht ((hshape i).2.1 h)
              simp [ht, hne]
        have hrj : row j d_bad c := by
          refine ⟨fun z => ?_, fun t => ?_⟩
          · dsimp only [c, Sum.elim_inl]
            by_cases hz : z = x
            · rw [hz, hfix_j]
            · have hfz : f j z ≠ x := fun h => hz ((hshape j).1.injective (h.trans hfix_j.symm))
              simp [hz, hfz]
          · dsimp only [c, Sum.elim_inr, Sum.elim_inl, d_bad, x]
            simp only [hpab]
            cases a <;> cases b <;> cases t <;> simp [hpi_ne j, (hpi_ne j).symm]
        have hnotD : ¬ D i j d_bad := by
          intro hD
          have heq := hD c hri hrj (.inr a) (.inr (!a))
          cases a <;> simp [c] at heq
        obtain ⟨d0, hd0⟩ := hconn i j hij
        rw [hpart1 i j hij]
        refine ⟨d0, hd0, fun d hd => ?_⟩
        by_contra hne
        have hdb : d = d_bad := by
          have hd0_ne : d0 ≠ d_bad := fun h => hnotD (h ▸ hd0)
          revert hne hd0_ne; cases d <;> cases d0 <;> cases d_bad <;> decide
        exact hnotD (hdb ▸ hd)
      -- Every row i has two distinct G-neighbors
      have htwo_nbrs : ∀ i : Fin m, ∃ j0 j1 : Fin m, j0 ≠ i ∧ j1 ≠ i ∧ j0 ≠ j1 ∧ G i j0 ∧ G i j1 := by
        intro i
        have hfind : ∀ a : Bool, ∃ j : Fin m, j ≠ i ∧ ∃ b : Bool, p i a = p j b := by
          intro a
          let T := Finset.univ.filter (fun k : Fin m => p i a = p k false ∨ p i a = p k true)
          have hcard2 : T.card = 2 := hdeg2 (p i a)
          have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases a <;> simp⟩
          have hne_er : (T.erase i).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have h1 := Finset.card_erase_add_one hiT
            rw [hemp, Finset.card_empty] at h1
            omega
          obtain ⟨j, hj⟩ := hne_er
          have hj' := Finset.mem_erase.mp hj
          have hjT := (Finset.mem_filter.mp hj'.2).2
          refine ⟨j, hj'.1, ?_⟩
          rcases hjT with h0 | h1
          · exact ⟨false, h0⟩
          · exact ⟨true, h1⟩
        obtain ⟨j0, hj0_ne, b0, hp0⟩ := hfind false
        obtain ⟨j1, hj1_ne, b1, hp1⟩ := hfind true
        have hj01 : j0 ≠ j1 := by
          rintro rfl
          have := hshare1 i j0 hj0_ne.symm false b0 true b1 hp0 hp1
          exact Bool.false_ne_true this
        exact ⟨j0, j1, hj0_ne, hj1_ne, hj01,
          hshared_G i j0 false b0 hj0_ne.symm hp0,
          hshared_G i j1 true b1 hj1_ne.symm hp1⟩
      -- Count G-connected components C: each has size >= 3, so 3 * C.card <= m, and K.card <= 2 ^ C.card
      let RG : Fin m → Fin m → Prop := Relation.ReflTransGen G
      have hRG_symm : ∀ i j, RG i j → RG j i := by
        intro i j h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hG ih => exact (Relation.ReflTransGen.single (hG_symm _ _ hG)).trans ih
      let comp : Fin m → Finset (Fin m) := fun i => Finset.univ.filter (fun j => RG i j)
      let C : Finset (Finset (Fin m)) := Finset.univ.image comp
      have hcomp_eq : ∀ i j, RG i j → comp i = comp j := by
        intro i j hij
        ext k
        simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik => (hRG_symm i j hij).trans hik, fun hjk => hij.trans hjk⟩
      have hcomp_ge3 : ∀ U ∈ C, 3 ≤ U.card := by
        intro U hU
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨j0, j1, hj0, hj1, hj01, hG0, hG1⟩ := htwo_nbrs i
        have hsub : ({i, j0, j1} : Finset (Fin m)) ⊆ comp i := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hk with rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single hG0
          · exact Relation.ReflTransGen.single hG1
        have hcard3 : ({i, j0, j1} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hj01]
          simp [hj0.symm, hj1.symm]
        exact hcard3 ▸ Finset.card_le_card hsub
      have hdisj_C : Set.PairwiseDisjoint (↑C : Set (Finset (Fin m))) id := by
        intro U hU V hV hUV
        change Disjoint U V
        rw [Finset.disjoint_left]
        intro x hxU hxV
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hV
        have hix : RG i x := (Finset.mem_filter.mp hxU).2
        have hjx : RG j x := (Finset.mem_filter.mp hxV).2
        exact hUV (hcomp_eq i j (hix.trans (hRG_symm j x hjx)))
      have hbiUnion_sub : C.biUnion id ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le : C.sum Finset.card ≤ m := by
        have h1 := Finset.card_le_card hbiUnion_sub
        rw [Finset.card_biUnion hdisj_C, Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have h3C : 3 * C.card ≤ m := by
        have h1 : C.sum (fun _ => 3) ≤ C.sum Finset.card := Finset.sum_le_sum hcomp_ge3
        simp only [Finset.sum_const, smul_eq_mul, mul_comm] at h1
        omega
      have hC_le : C.card ≤ m / 3 := by omega
      -- Injection from K into (C → Bool), so K.card ≤ 2 ^ C.card
      have hK_const : ∀ b ∈ K, ∀ i j : Fin m, RG i j → b i = b j := by
        intro b hb i j hij
        have hbK := (Finset.mem_filter.mp hb).2
        induction hij with
        | refl => rfl
        | tail _ hG ih => exact ih.trans (hbK _ _ hG)
      let toFun : (Fin m → Bool) → ({U // U ∈ C} → Bool) := fun b U =>
        b (U.1.min' (by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp U.2
          exact ⟨i, hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩))
      have hinj_toFun : Set.InjOn toFun (↑K : Set (Fin m → Bool)) := by
        intro b1 hb1 b2 hb2 heq
        funext i
        have hiC : comp i ∈ C := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        let U : {U // U ∈ C} := ⟨comp i, hiC⟩
        let r : Fin m := U.1.min' (by
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp U.2
          exact ⟨k, hk ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩)
        have hr_mem : r ∈ comp i := Finset.min'_mem (comp i) _
        have hir : RG i r := (Finset.mem_filter.mp hr_mem).2
        have hval : b1 r = b2 r := congrFun heq U
        rw [hK_const b1 hb1 i r hir, hK_const b2 hb2 i r hir, hval]
      have hK_le : K.card ≤ 2 ^ C.card := by
        have h1 : K.card ≤ (Finset.univ : Finset ({U // U ∈ C} → Bool)).card := by
          calc K.card = (K.image toFun).card := (Finset.card_image_of_injOn hinj_toFun).symm
            _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
        exact h1
      exact hK_le.trans (Nat.pow_le_pow_right (by norm_num) hC_le)
  exact ⟨hpart1, hpart2, hpart3⟩
