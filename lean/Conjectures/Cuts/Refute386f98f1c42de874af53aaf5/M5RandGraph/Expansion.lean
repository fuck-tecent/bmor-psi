import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph.Prescriptions

/-!
# Expansion and Diameter Bound Under Girth Conditioning

Helper module for `M5RandGraph`:
- Elementary binomial bound `choose a b ≤ (e * a / b) ^ b` and `k ^ 6 ≤ 2 ^ k` for `k ≥ 30`
- Forest lemma: in a graph of girth `≥ L`, any subset `U'` of size `< L` spans `< |U'|` edges
- Deterministic expansion `|∂U| ≥ |U| / 4` implies component diameter `≤ d0 * L`
- Probabilistic union bound proving `diameter_wop_aux`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ElementaryBounds

lemma choose_le_exp_pow (a b : ℕ) (hb : 1 ≤ b) :
    (Nat.choose a b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos b
  have hdesc : (Nat.choose a b : ℝ) * (b.factorial : ℝ) ≤ (a : ℝ) ^ b := by
    have h1 : a.choose b * b.factorial = a.descFactorial b := by
      rw [mul_comm]
      exact (Nat.descFactorial_eq_factorial_mul_choose a b).symm
    have h2 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
    have h3 : a.choose b * b.factorial ≤ a ^ b := h1 ▸ h2
    exact_mod_cast h3
  have hexp_term : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp (b : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) (b + 1)
    have hsingle : (b : ℝ) ^ b / (b.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (b + 1), (b : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (b : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
    exact le_trans hsingle hsum
  have hexp_eq : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hexp_term
  have h1 : (Nat.choose a b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr hdesc
  have h2 : (1 : ℝ) / (b.factorial : ℝ) ≤ (Real.exp 1) ^ b / (b : ℝ) ^ b := by
    rw [div_le_div_iff₀ hfac_pos (pow_pos hb_pos b), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp_term
  have h3 : (a : ℝ) ^ b / (b.factorial : ℝ) ≤ (a : ℝ) ^ b * ((Real.exp 1) ^ b / (b : ℝ) ^ b) := by
    calc (a : ℝ) ^ b / (b.factorial : ℝ)
        = (a : ℝ) ^ b * (1 / (b.factorial : ℝ)) := by ring
      _ ≤ (a : ℝ) ^ b * ((Real.exp 1) ^ b / (b : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg a) b)
  have h4 : (a : ℝ) ^ b * ((Real.exp 1) ^ b / (b : ℝ) ^ b) =
      (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
    rw [div_pow, mul_pow]
    ring
  linarith

lemma pow_six_le_two_pow (k : ℕ) (hk : 30 ≤ k) : k ^ 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h1 : 1 ≤ m := by omega
      have h2 : 15 * m ^ 4 ≤ m ^ 5 := by
        calc 15 * m ^ 4 ≤ m * m ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = m ^ 5 := by ring
      have h3 : 20 * m ^ 3 ≤ m ^ 5 := by
        calc 20 * m ^ 3 ≤ (m * m) * m ^ 3 := Nat.mul_le_mul_right _ (by nlinarith)
          _ = m ^ 5 := by ring
      have h4 : 15 * m ^ 2 ≤ m ^ 5 := by
        calc 15 * m ^ 2 ≤ (m * m * m) * m ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
          _ = m ^ 5 := by ring
      have h5 : 6 * m + 1 ≤ m ^ 5 := by
        have : m ≤ m ^ 4 := by nlinarith
        nlinarith
      have h6 : 10 * m ^ 5 ≤ m ^ 6 := by
        calc 10 * m ^ 5 ≤ m * m ^ 5 := Nat.mul_le_mul_right _ (by omega)
          _ = m ^ 6 := by ring
      have hexp : (m + 1) ^ 6 =
          m ^ 6 + 6 * m ^ 5 + 15 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + (6 * m + 1) := by ring
      omega
    calc (m + 1) ^ 6 ≤ 2 * m ^ 6 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

end ElementaryBounds

section PrescriptionEndpointsAndForest

/-- Generator of a prescription. -/
def prescGen {D : TwoPartDesign} {r : ℕ} : Prescription D r → D.S
  | .inA s _ _ => s
  | .inB s _ _ => s

/-- Positive-direction source vertex of a prescription. -/
def prescSrc {D : TwoPartDesign} {r : ℕ} : Prescription D r → (D.VA r ⊕ D.VB r)
  | .inA _ x _ => Sum.inl x.1
  | .inB _ x _ => Sum.inr x.1

/-- Positive-direction destination vertex of a prescription. -/
def prescDst {D : TwoPartDesign} {r : ℕ} : Prescription D r → (D.VA r ⊕ D.VB r)
  | .inA _ _ y => Sum.inl y.1
  | .inB _ _ y => Sum.inr y.1

lemma presc_ext_gen_endpoints {D : TwoPartDesign} {r : ℕ}
    {e₁ e₂ : Prescription D r}
    (hg : prescGen e₁ = prescGen e₂) (hs : prescSrc e₁ = prescSrc e₂)
    (hd : prescDst e₁ = prescDst e₂) :
    e₁ = e₂ := by
  cases e₁ with
  | inA s₁ x₁ y₁ =>
    cases e₂ with
    | inA s₂ x₂ y₂ =>
      simp only [prescGen, prescSrc, prescDst] at hg hs hd
      subst hg
      have hx : x₁ = x₂ := Subtype.ext (Sum.inl.inj hs)
      have hy : y₁ = y₂ := Subtype.ext (Sum.inl.inj hd)
      subst hx; subst hy; rfl
    | inB s₂ x₂ y₂ =>
      simp only [prescSrc] at hs
      cases hs
  | inB s₁ x₁ y₁ =>
    cases e₂ with
    | inA s₂ x₂ y₂ =>
      simp only [prescSrc] at hs
      cases hs
    | inB s₂ x₂ y₂ =>
      simp only [prescGen, prescSrc, prescDst] at hg hs hd
      subst hg
      have hx : x₁ = x₂ := Subtype.ext (Sum.inr.inj hs)
      have hy : y₁ = y₂ := Subtype.ext (Sum.inr.inj hd)
      subst hx; subst hy; rfl

/-- The positive oriented edge corresponding to a holding prescription. -/
def prescPosEdge {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (e : Prescription D r) (he : e.holds Φ) : OrientedEdge (configGraph D r Φ) :=
  match e, he with
  | .inA s x y, h => ⟨Sum.inl x.1, (s, true), Sum.inl y.1, by
      have h' : Φ.matchA s x = y := h
      simp [configGraph, configStep_inl_true, x.2, h']⟩
  | .inB s x y, h => ⟨Sum.inr x.1, (s, true), Sum.inr y.1, by
      have h' : Φ.matchB s x = y := h
      simp [configGraph, configStep_inr_true, x.2, h']⟩

lemma prescPosEdge_src {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (e : Prescription D r) (he : e.holds Φ) :
    (prescPosEdge Φ e he).src = prescSrc e := by
  cases e <;> rfl

lemma prescPosEdge_dst {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (e : Prescription D r) (he : e.holds Φ) :
    (prescPosEdge Φ e he).dst = prescDst e := by
  cases e <;> rfl

lemma prescPosEdge_letter {D : TwoPartDesign} {r : ℕ} (Φ : ConfigSpace D r)
    (e : Prescription D r) (he : e.holds Φ) :
    (prescPosEdge Φ e he).letter = (prescGen e, true) := by
  cases e <;> rfl

/-- All prescriptions with both endpoints in `U'`. -/
noncomputable def prescIn (D : TwoPartDesign) (r : ℕ)
    (U' : Finset (D.VA r ⊕ D.VB r)) : Finset (Prescription D r) := by
  classical
  exact ((Finset.univ : Finset D.S) ×ˢ (U' ×ˢ U')).biUnion (fun t =>
    (edgePresc D r t.2.1 t.2.2 (t.1, true)).toFinset)

lemma mem_prescIn_iff (D : TwoPartDesign) (r : ℕ) (U' : Finset (D.VA r ⊕ D.VB r))
    (e : Prescription D r) :
    e ∈ prescIn D r U' ↔ prescSrc e ∈ U' ∧ prescDst e ∈ U' := by
  classical
  simp only [prescIn, Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, u, v⟩, ⟨hu, hv⟩, he⟩
    cases u <;> cases v <;> simp only [edgePresc] at he
    · split_ifs at he with hmem
      · rw [Option.toFinset_some, Finset.mem_singleton] at he
        subst he
        exact ⟨hu, hv⟩
      · simp at he
    · simp at he
    · simp at he
    · split_ifs at he with hmem
      · rw [Option.toFinset_some, Finset.mem_singleton] at he
        subst he
        exact ⟨hu, hv⟩
      · simp at he
  · rintro ⟨hsrc, hdst⟩
    cases e with
    | inA s x y =>
      refine ⟨(s, Sum.inl x.1, Sum.inl y.1), ⟨hsrc, hdst⟩, ?_⟩
      simp [edgePresc, x.2, y.2]
    | inB s x y =>
      refine ⟨(s, Sum.inr x.1, Sum.inr y.1), ⟨hsrc, hdst⟩, ?_⟩
      simp [edgePresc, x.2, y.2]

lemma card_prescIn_le (D : TwoPartDesign) (r : ℕ) (U' : Finset (D.VA r ⊕ D.VB r)) :
    (prescIn D r U').card ≤ Fintype.card D.S * U'.card ^ 2 := by
  classical
  have h1 : (prescIn D r U').card ≤
      ∑ t ∈ (Finset.univ : Finset D.S) ×ˢ (U' ×ˢ U'),
        (edgePresc D r t.2.1 t.2.2 (t.1, true)).toFinset.card :=
    Finset.card_biUnion_le
  have h2 : ∑ t ∈ (Finset.univ : Finset D.S) ×ˢ (U' ×ˢ U'),
      (edgePresc D r t.2.1 t.2.2 (t.1, true)).toFinset.card ≤
      ∑ _t ∈ (Finset.univ : Finset D.S) ×ˢ (U' ×ˢ U'), 1 := by
    apply Finset.sum_le_sum
    intro t _
    cases edgePresc D r t.2.1 t.2.2 (t.1, true) <;> simp
  calc (prescIn D r U').card
      ≤ ((Finset.univ : Finset D.S) ×ˢ (U' ×ˢ U')).card := le_trans h1 (by simpa using h2)
    _ = Fintype.card D.S * U'.card ^ 2 := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, sq]

/-- Forest lemma: in a configuration graph of girth `≥ L ≥ 2`, any nonempty vertex subset `U'`
    of size `< L` spans strictly fewer than `|U'|` holding prescriptions. -/
theorem card_prescriptions_lt_card_of_girthGe (D : TwoPartDesign) (r L : ℕ)
    (hL2 : 2 ≤ L) (Φ : ConfigSpace D r) (hg : GirthGe (configGraph D r Φ) L) :
    ∀ (U' : Finset (D.VA r ⊕ D.VB r)) (E' : Finset (Prescription D r)),
      U'.Nonempty → U'.card < L →
      (∀ e ∈ E', e.holds Φ ∧ prescSrc e ∈ U' ∧ prescDst e ∈ U') →
      E'.card < U'.card := by
  classical
  let Γ := configGraph D r Φ
  have hnoLoop : ∀ v l, Γ.step v l ≠ some v :=
    girthGe_two_no_loops (girthGe_mono hL2 hg)
  have hmain : ∀ m : ℕ, ∀ (U' : Finset (D.VA r ⊕ D.VB r)) (E' : Finset (Prescription D r)),
      U'.card = m → U'.Nonempty → U'.card < L →
      (∀ e ∈ E', e.holds Φ ∧ prescSrc e ∈ U' ∧ prescDst e ∈ U') →
      E'.card < U'.card := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro U' E' hm hne hU_lt hE'
      by_contra hge
      push Not at hge
      let inc : (D.VA r ⊕ D.VB r) → Finset (Prescription D r) :=
        fun v => E'.filter (fun e => prescSrc e = v ∨ prescDst e = v)
      by_cases hlow : ∃ v ∈ U', (inc v).card ≤ 1
      · rcases hlow with ⟨v, hvU, hvdeg⟩
        by_cases hcard1 : U'.card = 1
        · have hU_eq : U' = {v} := Finset.card_eq_one.mp hcard1 |> fun ⟨w, hw⟩ => by
            have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hvU)
            subst hvw; exact hw
          have hE_ne : E'.Nonempty := Finset.card_pos.mp (by omega)
          rcases hE_ne with ⟨e, he⟩
          rcases hE' e he with ⟨hholds, hsrc, hdst⟩
          rw [hU_eq, Finset.mem_singleton] at hsrc hdst
          have hstep := (prescPosEdge Φ e hholds).hstep
          rw [prescPosEdge_src Φ e hholds, prescPosEdge_dst Φ e hholds, hsrc, hdst] at hstep
          exact hnoLoop v _ hstep
        · let U'' := U'.erase v
          let E'' := E' \ inc v
          have hU'_pos : 1 ≤ U'.card := Finset.card_pos.mpr hne
          have hU''_card : U''.card = U'.card - 1 := Finset.card_erase_of_mem hvU
          have hU''_ne : U''.Nonempty := Finset.card_pos.mp (by omega)
          have hE''_spec : ∀ e ∈ E'', e.holds Φ ∧ prescSrc e ∈ U'' ∧ prescDst e ∈ U'' := by
            intro e he
            rw [Finset.mem_sdiff] at he
            rcases hE' e he.1 with ⟨hholds, hsrc, hdst⟩
            have hnot_inc : ¬ (prescSrc e = v ∨ prescDst e = v) := by
              intro hor
              exact he.2 (Finset.mem_filter.mpr ⟨he.1, hor⟩)
            rw [not_or] at hnot_inc
            exact ⟨hholds, Finset.mem_erase.mpr ⟨hnot_inc.1, hsrc⟩,
              Finset.mem_erase.mpr ⟨hnot_inc.2, hdst⟩⟩
          have hih := ih U''.card (by omega) U'' E'' rfl hU''_ne (by omega) hE''_spec
          have hE''_card : E'.card - (inc v).card ≤ E''.card := by
            have hsub : inc v ⊆ E' := Finset.filter_subset _ E'
            rw [Finset.card_sdiff_of_subset hsub]
          omega
      · push Not at hlow
        -- Every vertex in U' has at least 2 incident prescriptions in E'.
        have hex_next : ∀ v ∈ U', ∀ opt : Option (SignedLetter D.S),
            ∃ e : OrientedEdge Γ, e.src = v ∧ e.dst ∈ U' ∧
              (∀ l₀, opt = some l₀ → e.letter ≠ l₀) := by
          intro v hvU opt
          have h2 : 2 ≤ (inc v).card := by
            have := hlow v hvU
            omega
          -- Define oriented edge starting at v for each e ∈ inc v
          have hdir : ∀ e ∈ inc v, ∃ oe : OrientedEdge Γ,
              oe.src = v ∧ oe.dst ∈ U' ∧
              ((oe.letter = (prescGen e, true) ∧ prescSrc e = v ∧ prescDst e = oe.dst) ∨
               (oe.letter = (prescGen e, false) ∧ prescDst e = v ∧ prescSrc e = oe.dst)) := by
            intro e he
            have heE : e ∈ E' := (Finset.mem_filter.mp he).1
            have hinc : prescSrc e = v ∨ prescDst e = v := (Finset.mem_filter.mp he).2
            rcases hE' e heE with ⟨hholds, hsrc, hdst⟩
            rcases hinc with hs | hd
            · refine ⟨prescPosEdge Φ e hholds, ?_, ?_,
                Or.inl ⟨prescPosEdge_letter Φ e hholds, hs, ?_⟩⟩
              · rw [prescPosEdge_src Φ e hholds, hs]
              · rw [prescPosEdge_dst Φ e hholds]; exact hdst
              · rw [prescPosEdge_dst Φ e hholds]
            · refine ⟨(prescPosEdge Φ e hholds).rev, ?_, ?_, Or.inr ⟨?_, hd, ?_⟩⟩
              · simp [OrientedEdge.rev, prescPosEdge_dst Φ e hholds, hd]
              · simp [OrientedEdge.rev, prescPosEdge_src Φ e hholds]; exact hsrc
              · simp [OrientedEdge.rev, prescPosEdge_letter Φ e hholds, invLetter]
              · simp [OrientedEdge.rev, prescPosEdge_src Φ e hholds]
          -- Pick two distinct prescriptions e₁ ≠ e₂ in inc v
          rcases Finset.one_lt_card.mp (by omega : 1 < (inc v).card) with ⟨e₁, he₁, e₂, he₂, hne12⟩
          rcases hdir e₁ he₁ with ⟨oe₁, hsrc₁, hdst₁, hcase₁⟩
          rcases hdir e₂ he₂ with ⟨oe₂, hsrc₂, hdst₂, hcase₂⟩
          -- Show oe₁.letter ≠ oe₂.letter
          have hlet_ne : oe₁.letter ≠ oe₂.letter := by
            intro hleq
            have hoe_eq : oe₁ = oe₂ := OrientedEdge.ext (hsrc₁.trans hsrc₂.symm) hleq
            have hdst_eq : oe₁.dst = oe₂.dst := congrArg OrientedEdge.dst hoe_eq
            apply hne12
            rcases hcase₁ with ⟨hl1, hs1, hd1⟩ | ⟨hl1, hd1, hs1⟩ <;>
              rcases hcase₂ with ⟨hl2, hs2, hd2⟩ | ⟨hl2, hd2, hs2⟩
            · have hg_eq : prescGen e₁ = prescGen e₂ := by
                have := hl1.symm.trans (hleq.trans hl2)
                exact congrArg Prod.fst this
              exact presc_ext_gen_endpoints hg_eq (hs1.trans hs2.symm)
                (hd1.trans (hdst_eq.trans hd2.symm))
            · have := hl1.symm.trans (hleq.trans hl2)
              have hb : true = false := congrArg Prod.snd this
              cases hb
            · have := hl1.symm.trans (hleq.trans hl2)
              have hb : false = true := congrArg Prod.snd this
              cases hb
            · have hg_eq : prescGen e₁ = prescGen e₂ := by
                have := hl1.symm.trans (hleq.trans hl2)
                exact congrArg Prod.fst this
              exact presc_ext_gen_endpoints hg_eq
                (hs1.trans (hdst_eq.trans hs2.symm)) (hd1.trans hd2.symm)
          cases opt with
          | none => exact ⟨oe₁, hsrc₁, hdst₁, fun _ h => by cases h⟩
          | some l₀ =>
            by_cases h1 : oe₁.letter = l₀
            · refine ⟨oe₂, hsrc₂, hdst₂, fun l h => ?_⟩
              have hl : l = l₀ := Option.some.inj h.symm
              subst hl
              exact fun h2 => hlet_ne (h1.trans h2.symm)
            · refine ⟨oe₁, hsrc₁, hdst₁, fun l h => ?_⟩
              have hl : l = l₀ := Option.some.inj h.symm
              subst hl
              exact h1
        -- Build an immersed path in U' of length U'.card + 1 by induction on length
        have hex_walk : ∀ n : ℕ, ∃ w : List (OrientedEdge Γ),
            IsImmersedPath Γ w ∧ w.length = n + 1 ∧
            (∀ e ∈ w, e.src ∈ U' ∧ e.dst ∈ U') := by
          intro n
          induction n with
          | zero =>
            rcases hne with ⟨v₀, hv₀⟩
            rcases hex_next v₀ hv₀ none with ⟨e₀, hsrc₀, hdst₀, _⟩
            refine ⟨[e₀], ⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, rfl, ?_⟩
            · intro i hi; simp at hi
            · intro i hi; simp at hi
            · intro e he
              rw [List.mem_singleton] at he
              subst he
              exact ⟨hsrc₀ ▸ hv₀, hdst₀⟩
          | succ n ihn =>
            rcases ihn with ⟨w, hw, hwlen, hwU⟩
            have hwpos : 0 < w.length := by omega
            let lastE := w[w.length - 1]'(Nat.sub_lt hwpos Nat.zero_lt_one)
            have hlast_mem : lastE ∈ w := List.getElem_mem _
            have hlast_dst : lastE.dst ∈ U' := (hwU lastE hlast_mem).2
            rcases hex_next lastE.dst hlast_dst (some (invLetter lastE.letter)) with
              ⟨eNext, hesrc, hedst, helet⟩
            have hne_inv : eNext.letter ≠ invLetter lastE.letter := helet _ rfl
            refine ⟨w ++ [eNext], ⟨⟨?_, ?_⟩, ?_⟩, by simp [hwlen], ?_⟩
            · intro hnil
              have := congrArg List.length hnil
              simp [hwlen] at this
            · intro i hi
              by_cases hilt : i + 1 < w.length
              · rw [List.getElem_append_left hilt, List.getElem_append_left (Nat.lt_of_succ_lt hilt)]
                exact hw.1.2 i hilt
              · have hi_eq : i = w.length - 1 := by
                  simp only [List.length_append, List.length_singleton] at hi
                  omega
                have h1 : (w ++ [eNext])[i + 1]'hi = eNext := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hi_eq]
                have h2 : (w ++ [eNext])[i]'(Nat.lt_of_succ_lt hi) = lastE := by
                  rw [List.getElem_append_left (by omega)]
                  simp only [lastE, hi_eq]
                rw [h1, h2]
                exact hesrc
            · intro i hi
              by_cases hilt : i + 1 < w.length
              · rw [List.getElem_append_left hilt, List.getElem_append_left (Nat.lt_of_succ_lt hilt)]
                exact hw.2 i hilt
              · have hi_eq : i = w.length - 1 := by
                  simp only [List.length_append, List.length_singleton] at hi
                  omega
                have h1 : (w ++ [eNext])[i + 1]'hi = eNext := by
                  rw [List.getElem_append_right (by omega)]
                  simp [hi_eq]
                have h2 : (w ++ [eNext])[i]'(Nat.lt_of_succ_lt hi) = lastE := by
                  rw [List.getElem_append_left (by omega)]
                  simp only [lastE, hi_eq]
                rw [h1, h2]
                exact hne_inv
            · intro e he
              rw [List.mem_append, List.mem_singleton] at he
              rcases he with hew | rfl
              · exact hwU e hew
              · exact ⟨hesrc ▸ hlast_dst, hedst⟩
        rcases hex_walk U'.card with ⟨w, hw, hwlen, hwU⟩
        -- Pigeonhole on the U'.card + 1 vertices w[i].src ∈ U'
        let fV : Fin (U'.card + 1) → { v : D.VA r ⊕ D.VB r // v ∈ U' } := fun i =>
          ⟨(w[i.1]'(by omega)).src, (hwU _ (List.getElem_mem _)).1⟩
        have hcard_lt : Fintype.card { v : D.VA r ⊕ D.VB r // v ∈ U' } <
            Fintype.card (Fin (U'.card + 1)) := by
          rw [Fintype.card_coe, Fintype.card_fin]
          omega
        rcases Fintype.exists_ne_map_eq_of_card_lt fV hcard_lt with ⟨i, j, hne_ij, hfeq⟩
        have hsrc_eq : (w[i.1]'(by omega)).src = (w[j.1]'(by omega)).src :=
          congrArg Subtype.val hfeq
        have hord : ∃ a b : ℕ, ∃ (hab : a < b) (hblt : b < w.length),
            (w[a]'(Nat.lt_trans hab hblt)).src = (w[b]'hblt).src := by
          have hne' : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact ⟨i.1, j.1, hlt, by omega, hsrc_eq⟩
          · exact ⟨j.1, i.1, hgt, by omega, hsrc_eq.symm⟩
        rcases hord with ⟨a, b, hab, hblt, hab_src⟩
        have hslice := isImmersedPath_sublist_slice Γ w hw a (b - a) (by omega) (by omega)
        let s := (w.drop a).take (b - a)
        have hslen : s.length = b - a := hslice.2.1
        have hsget : ∀ (k : ℕ) (hk : k < s.length), s[k]'hk = w[a + k]'(by omega) := hslice.2.2
        have hscl : ∀ hpos : 0 < s.length,
            (s[0]'hpos).src = (s[s.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).dst := by
          intro hpos
          rw [hsget 0 hpos, hsget (s.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)]
          have hstep := hw.1.2 (b - 1) (by omega)
          have h1 : b - 1 + 1 = b := by omega
          have h2 : a + (s.length - 1) = b - 1 := by omega
          have h3 : (w[a + (s.length - 1)]'(by omega)).dst = (w[b - 1]'(by omega)).dst := by
            simp only [h2]
          have h4 : (w[b]'hblt).src = (w[b - 1]'(by omega)).dst := by
            simpa [h1] using hstep
          rw [h3, ← h4]
          simpa using hab_src
        rcases strip_immersed_closed_path Γ s hslice.1 hscl with ⟨q, hq, hqlen⟩
        have hq_ge : L ≤ q.length := hg q hq
        omega
  exact fun U' E' hne hU_lt hE' => hmain U'.card U' E' rfl hne hU_lt hE'

end PrescriptionEndpointsAndForest

section ExpansionToDiameter

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Vertex boundary of a finset `U` in `Γ`. -/
noncomputable def vertexBdry (Γ : LabeledGraph S V) (U : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ U ∧ ∃ u ∈ U, ∃ l : SignedLetter S, Γ.step u l = some v)

/-- Vertex expansion property on sets of size `≤ |V| / C_exp`. -/
def Expands (Γ : LabeledGraph S V) (C_exp : ℝ) : Prop :=
  ∀ U : Finset V, 1 ≤ U.card → (U.card : ℝ) ≤ (Fintype.card V : ℝ) / C_exp →
    (U.card : ℝ) / 4 ≤ ((vertexBdry Γ U).card : ℝ)

lemma ball_card_gt_of_expands (Γ : LabeledGraph S V) (C_exp : ℝ)
    (hC : 2 ≤ C_exp) (hV : 1 ≤ Fintype.card V) (hexp : Expands Γ C_exp) (u : V) :
    let R := Nat.ceil (Real.log (Fintype.card V : ℝ) / Real.log (5 / 4))
    (Fintype.card V : ℝ) / C_exp < ((graphBall Γ R u).card : ℝ) := by
  intro R
  have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hstep : ∀ j : ℕ, ((graphBall Γ j u).card : ℝ) ≤ (Fintype.card V : ℝ) / C_exp →
      (5 / 4 : ℝ) * ((graphBall Γ j u).card : ℝ) ≤ ((graphBall Γ (j + 1) u).card : ℝ) := by
    intro j hj
    have hne : 1 ≤ (graphBall Γ j u).card := by
      have hmem : u ∈ graphBall Γ j u := (mem_graphBall Γ j u u).mpr (reachableIn_refl Γ j u)
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    have hbdry := hexp (graphBall Γ j u) hne hj
    have hdisj : Disjoint (graphBall Γ j u) (vertexBdry Γ (graphBall Γ j u)) := by
      rw [Finset.disjoint_left]
      intro v hv hvb
      simp only [vertexBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
      exact hvb.1 hv
    have hsub : graphBall Γ j u ∪ vertexBdry Γ (graphBall Γ j u) ⊆ graphBall Γ (j + 1) u := by
      intro v hv
      rw [Finset.mem_union] at hv
      rw [mem_graphBall]
      rcases hv with h1 | h2
      · exact reachableIn_mono Γ (Nat.le_succ j) ((mem_graphBall Γ j u v).mp h1)
      · simp only [vertexBdry, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rcases h2.2 with ⟨w, hw, l, hst⟩
        exact reachableIn_trans Γ ((mem_graphBall Γ j u w).mp hw) (reachableIn_step Γ hst)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hcard' : ((graphBall Γ j u).card : ℝ) +
        ((vertexBdry Γ (graphBall Γ j u)).card : ℝ) ≤ ((graphBall Γ (j + 1) u).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hgrow : ∀ j : ℕ,
      (Fintype.card V : ℝ) / C_exp < ((graphBall Γ j u).card : ℝ) ∨
      (5 / 4 : ℝ) ^ j ≤ ((graphBall Γ j u).card : ℝ) := by
    intro j
    induction j with
    | zero =>
      right
      rw [graphBall_zero]
      simp
    | succ j ih =>
      rcases ih with hbig | hpow
      · left
        have hsub : graphBall Γ j u ⊆ graphBall Γ (j + 1) u := fun v hv =>
          (mem_graphBall Γ (j + 1) u v).mpr
            (reachableIn_mono Γ (Nat.le_succ j) ((mem_graphBall Γ j u v).mp hv))
        have hle : ((graphBall Γ j u).card : ℝ) ≤ ((graphBall Γ (j + 1) u).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        linarith
      · by_cases hle : ((graphBall Γ j u).card : ℝ) ≤ (Fintype.card V : ℝ) / C_exp
        · right
          have hs := hstep j hle
          have hmul : (5 / 4 : ℝ) ^ (j + 1) ≤ (5 / 4 : ℝ) * ((graphBall Γ j u).card : ℝ) := by
            rw [pow_succ, mul_comm]
            exact mul_le_mul_of_nonneg_left hpow (by norm_num)
          linarith
        · left
          have hsub : graphBall Γ j u ⊆ graphBall Γ (j + 1) u := fun v hv =>
            (mem_graphBall Γ (j + 1) u v).mpr
              (reachableIn_mono Γ (Nat.le_succ j) ((mem_graphBall Γ j u v).mp hv))
          have hle' : ((graphBall Γ j u).card : ℝ) ≤ ((graphBall Γ (j + 1) u).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          linarith
  rcases hgrow R with hbig | hpow
  · exact hbig
  · have hR_ge : Real.log (Fintype.card V : ℝ) / Real.log (5 / 4) ≤ (R : ℝ) := Nat.le_ceil _
    have hlog_le : Real.log (Fintype.card V : ℝ) ≤ (R : ℝ) * Real.log (5 / 4) := by
      have := mul_le_mul_of_nonneg_right hR_ge (le_of_lt hlog54)
      rwa [div_mul_cancel₀ _ (ne_of_gt hlog54)] at this
    have hexp_le : (Fintype.card V : ℝ) ≤ (5 / 4 : ℝ) ^ R := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hVpos] at h1
      have h2 : Real.exp ((R : ℝ) * Real.log (5 / 4)) = (5 / 4 : ℝ) ^ R := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
        congr 1
        ring
      rwa [h2] at h1
    have hlt : (Fintype.card V : ℝ) / C_exp < (Fintype.card V : ℝ) := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < C_exp)]
      nlinarith
    linarith

lemma follow_append_eq_some (Γ : LabeledGraph S V) (x y : V)
    (w₁ w₂ : List (SignedLetter S)) (h : Γ.follow x (w₁ ++ w₂) = some y) :
    ∃ z : V, Γ.follow x w₁ = some z ∧ Γ.follow z w₂ = some y := by
  rw [Γ.follow_append] at h
  cases hf : Γ.follow x w₁ with
  | none => simp [hf] at h
  | some z =>
    simp only [hf, Option.bind_some] at h
    exact ⟨z, rfl, h⟩

/-- Expansion implies diameter bound `≤ d0 * L`. -/
theorem diameterLe_of_expands (Γ : LabeledGraph S V) (C_exp c : ℝ) (L : ℕ)
    (hC : 2 ≤ C_exp) (hc0 : 0 < c) (hV : 1 ≤ Fintype.card V) (hL : 1 ≤ L)
    (hlog : Real.log (Fintype.card V : ℝ) ≤ (2 / c) * (L : ℝ))
    (hexp : Expands Γ C_exp) :
    let d0 := max 1 (Nat.ceil ((4 / (c * Real.log (5 / 4)) + 3) * C_exp))
    DiameterLe Γ (d0 * L) := by
  classical
  intro d0 x y hsame
  let R := Nat.ceil (Real.log (Fintype.card V : ℝ) / Real.log (5 / 4))
  let d := Nat.find hsame
  have hd_reach : ReachableIn Γ d x y := Nat.find_spec hsame
  have hd_min : ∀ k < d, ¬ ReachableIn Γ k x y := fun k hk => Nat.find_min hsame hk
  rcases hd_reach with ⟨w, hwlen_le, hwfol⟩
  have hwlen : w.length = d := by
    by_contra hne
    have hlt : w.length < d := lt_of_le_of_ne hwlen_le hne
    exact hd_min w.length hlt ⟨w, le_rfl, hwfol⟩
  -- Define vertices u i along the geodesic w
  have hu_ex : ∀ i : ℕ, ∃ z : V, Γ.follow x (w.take i) = some z ∧ Γ.follow z (w.drop i) = some y := by
    intro i
    have hsplit : w.take i ++ w.drop i = w := List.take_append_drop i w
    exact follow_append_eq_some Γ x y (w.take i) (w.drop i) (hsplit.symm ▸ hwfol)
  let u : ℕ → V := fun i => (hu_ex i).choose
  have hu_take : ∀ i, Γ.follow x (w.take i) = some (u i) := fun i => (hu_ex i).choose_spec.1
  have hu_drop : ∀ i, Γ.follow (u i) (w.drop i) = some y := fun i => (hu_ex i).choose_spec.2
  -- Geodesic property: distance between u i and u j (i ≤ j ≤ d) is at least j - i
  have hgeo : ∀ i j t : ℕ, i ≤ j → j ≤ d → ReachableIn Γ t (u i) (u j) → j - i ≤ t := by
    intro i j t hij hjd hrt
    by_contra hlt
    push Not at hlt
    rcases hrt with ⟨w', hw'len, hw'fol⟩
    let w_short := w.take i ++ w' ++ w.drop j
    have hfol_short : Γ.follow x w_short = some y := by
      simp only [w_short, List.append_assoc, Γ.follow_append, hu_take i, Option.bind_some]
      rw [hw'fol, Option.bind_some]
      exact hu_drop j
    have hlen_short : w_short.length < d := by
      simp only [w_short, List.length_append, List.length_take, List.length_drop, hwlen]
      omega
    exact hd_min w_short.length hlen_short ⟨w_short, le_rfl, hfol_short⟩
  -- Disjoint balls of radius R around u (m * (2 * R + 1)) for m < t
  let step : ℕ := 2 * R + 1
  let t : ℕ := d / step + 1
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range t))
      (fun m : ℕ => graphBall Γ R (u (m * step))) := by
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hr1 : ReachableIn Γ R (u (m₁ * step)) z := (mem_graphBall Γ R _ z).mp hz₁
    have hr2 : ReachableIn Γ R z (u (m₂ * step)) :=
      reachableIn_symm Γ ((mem_graphBall Γ R _ z).mp hz₂)
    have hr12 : ReachableIn Γ (R + R) (u (m₁ * step)) (u (m₂ * step)) :=
      reachableIn_trans Γ hr1 hr2
    have hm1_lt : m₁ < t := Finset.mem_range.mp hm₁
    have hm2_lt : m₂ < t := Finset.mem_range.mp hm₂
    have h1_le : m₁ * step ≤ d := by
      have : m₁ ≤ d / step := by omega
      exact le_trans (Nat.mul_le_mul_right step this) (Nat.div_mul_le_self d step)
    have h2_le : m₂ * step ≤ d := by
      have : m₂ ≤ d / step := by omega
      exact le_trans (Nat.mul_le_mul_right step this) (Nat.div_mul_le_self d step)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdist := hgeo (m₁ * step) (m₂ * step) (R + R)
        (Nat.mul_le_mul_right step (le_of_lt hlt)) h2_le hr12
      have hdiff : step ≤ m₂ * step - m₁ * step := by
        rw [← Nat.sub_mul]
        exact Nat.le_mul_of_pos_left step (by omega)
      have hstep_eq : step = 2 * R + 1 := rfl
      omega
    · have hdist := hgeo (m₂ * step) (m₁ * step) (R + R)
        (Nat.mul_le_mul_right step (le_of_lt hgt)) h1_le (reachableIn_symm Γ hr12)
      have hdiff : step ≤ m₁ * step - m₂ * step := by
        rw [← Nat.sub_mul]
        exact Nat.le_mul_of_pos_left step (by omega)
      have hstep_eq : step = 2 * R + 1 := rfl
      omega
  have hsum_le : ∑ m ∈ Finset.range t, ((graphBall Γ R (u (m * step))).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
    have hnat : ∑ m ∈ Finset.range t, (graphBall Γ R (u (m * step))).card ≤ Fintype.card V := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hsum_gt : (t : ℝ) * ((Fintype.card V : ℝ) / C_exp) <
      ∑ m ∈ Finset.range t, ((graphBall Γ R (u (m * step))).card : ℝ) := by
    have ht_ne : (Finset.range t).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
    calc (t : ℝ) * ((Fintype.card V : ℝ) / C_exp)
        = ∑ _m ∈ Finset.range t, ((Fintype.card V : ℝ) / C_exp) := by simp
      _ < ∑ m ∈ Finset.range t, ((graphBall Γ R (u (m * step))).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ht_ne
            (fun m _ => ball_card_gt_of_expands Γ C_exp hC hV hexp (u (m * step)))
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have ht_lt : (t : ℝ) < C_exp := by
    have h1 : (t : ℝ) * ((Fintype.card V : ℝ) / C_exp) < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le hsum_gt hsum_le
    have hrew : (t : ℝ) / C_exp * (Fintype.card V : ℝ) =
        (t : ℝ) * ((Fintype.card V : ℝ) / C_exp) := by ring
    have h2 : (t : ℝ) / C_exp < 1 := by nlinarith
    exact (div_lt_one (by linarith : (0 : ℝ) < C_exp)).mp h2
  have hd_lt : (d : ℝ) < (step : ℝ) * C_exp := by
    have hdiv : d < t * step := by
      dsimp only [t]
      have hrem : d % step < step := Nat.mod_lt d (by dsimp only [step]; omega)
      have heq := Nat.div_add_mod d step
      have hmul : (d / step + 1) * step = step * (d / step) + step := by ring
      omega
    have hdiv' : (d : ℝ) < (t : ℝ) * (step : ℝ) := by exact_mod_cast hdiv
    have hstep_pos : (0 : ℝ) < (step : ℝ) := by
      dsimp only [step]
      exact_mod_cast (by omega : 0 < 2 * R + 1)
    nlinarith
  have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hR_le : (R : ℝ) ≤ Real.log (Fintype.card V : ℝ) / Real.log (5 / 4) + 1 := by
    have hnn : 0 ≤ Real.log (Fintype.card V : ℝ) / Real.log (5 / 4) := by
      apply div_nonneg (Real.log_nonneg (by exact_mod_cast hV)) (le_of_lt hlog54)
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hstep_le : (step : ℝ) ≤ (4 / (c * Real.log (5 / 4)) + 3) * (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hdiv_le : Real.log (Fintype.card V : ℝ) / Real.log (5 / 4) ≤
        (2 / (c * Real.log (5 / 4))) * (L : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hlog (le_of_lt hlog54)
      have h2 : 2 / c * (L : ℝ) / Real.log (5 / 4) = 2 / (c * Real.log (5 / 4)) * (L : ℝ) := by
        field_simp
      linarith
    have hstep_cast : (step : ℝ) = 2 * (R : ℝ) + 1 := by
      dsimp only [step]
      push_cast
      ring
    have h4 : 2 * (2 / (c * Real.log (5 / 4)) * (L : ℝ)) =
        4 / (c * Real.log (5 / 4)) * (L : ℝ) := by ring
    nlinarith
  have hd_le_real : (d : ℝ) ≤ (d0 : ℝ) * (L : ℝ) := by
    have hd0_ge : (4 / (c * Real.log (5 / 4)) + 3) * C_exp ≤ (d0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have h1 : (step : ℝ) * C_exp ≤ (4 / (c * Real.log (5 / 4)) + 3) * C_exp * (L : ℝ) := by
      have := mul_le_mul_of_nonneg_right hstep_le (by linarith : (0 : ℝ) ≤ C_exp)
      linarith
    have h2 : (4 / (c * Real.log (5 / 4)) + 3) * C_exp * (L : ℝ) ≤ (d0 : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hd0_ge (Nat.cast_nonneg L)
    linarith
  have hd_le_nat : d ≤ d0 * L := by exact_mod_cast hd_le_real
  exact reachableIn_mono Γ hd_le_nat ⟨w, hwlen_le, hwfol⟩

end ExpansionToDiameter

section ProbabilisticExpansion

/-- Constant `M = 16 * e * |S| / (3 * pMin)` in the expansion union bound. -/
noncomputable def expMConst (D : TwoPartDesign) : ℝ :=
  16 * Real.exp 1 * (Fintype.card D.S : ℝ) / (3 * D.pMin)

/-- Constant `B = e^5 * M^6` in the 4th-power expansion union bound. -/
noncomputable def expBConst (D : TwoPartDesign) : ℝ :=
  (Real.exp 1) ^ 5 * (expMConst D) ^ 6

/-- Expansion threshold constant `C_exp` depending only on `D`. -/
noncomputable def expCConst (D : TwoPartDesign) : ℝ :=
  max (max 2 (8 / D.pMin)) (max (expMConst D) (16 * expBConst D))

lemma expCConst_ge_two (D : TwoPartDesign) : 2 ≤ expCConst D :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma expCConst_ge_eight_div_pMin (D : TwoPartDesign) : 8 / D.pMin ≤ expCConst D :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma expCConst_ge_M (D : TwoPartDesign) : expMConst D ≤ expCConst D :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma expCConst_ge_sixteen_B (D : TwoPartDesign) : 16 * expBConst D ≤ expCConst D :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- Witness extraction: if `Φ ∈ GirthConfigs D r L` (`L ≥ 61`) fails expansion, there exist
    `k ≥ 48`, `k ≤ n_r / C_exp`, a vertex set `U'` of size `⌈5k/4⌉`, and `⌈3k/2⌉` holding
    prescriptions with both endpoints in `U'`. -/
lemma exists_dense_witness_of_not_expands (D : TwoPartDesign) (r L : ℕ)
    (hL61 : 61 ≤ L) (Φ : ConfigSpace D r) (hg : GirthGe (configGraph D r Φ) L)
    (hfail : ¬ Expands (configGraph D r Φ) (expCConst D)) :
    ∃ k ∈ Finset.Icc 48 (D.n r),
      (k : ℝ) ≤ (D.n r : ℝ) / expCConst D ∧
      ∃ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard ((5 * k + 3) / 4),
      ∃ S ∈ (prescIn D r U').powersetCard ((3 * k + 1) / 2),
      ∀ e ∈ S, e.holds Φ := by
  classical
  dsimp only [Expands] at hfail
  push Not at hfail
  rcases hfail with ⟨U, hU1, hUle, hbdry_lt⟩
  let Γ := configGraph D r Φ
  let k := U.card
  have hk_pos : 1 ≤ k := hU1
  have hC2 : 2 ≤ expCConst D := expCConst_ge_two D
  have hUle' : (k : ℝ) ≤ (D.n r : ℝ) / expCConst D := by
    rw [configGraph_card_V] at hUle
    exact hUle
  have hk_le_n : k ≤ D.n r := by
    have h1 : (D.n r : ℝ) / expCConst D ≤ (D.n r : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (by linarith)
    exact_mod_cast le_trans hUle' h1
  let u := (5 * k + 3) / 4
  let q := (3 * k + 1) / 2
  have hu_le_2k : u ≤ 2 * k := by dsimp only [u]; omega
  have hu_le_n : u ≤ D.n r := by
    have h2k : (2 * k : ℝ) ≤ (D.n r : ℝ) := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < expCConst D)).mp hUle'
      nlinarith
    have hu_r : (u : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hu_le_2k
    exact_mod_cast le_trans hu_r h2k
  have hdisj : Disjoint U (vertexBdry Γ U) := by
    rw [Finset.disjoint_left]
    intro v hv hvb
    simp only [vertexBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
    exact hvb.1 hv
  have hUb_le : (U ∪ vertexBdry Γ U).card ≤ u := by
    rw [Finset.card_union_of_disjoint hdisj]
    have h4b : 4 * (vertexBdry Γ U).card < k := by
      have : ((4 * (vertexBdry Γ U).card : ℕ) : ℝ) < (k : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    dsimp only [u]
    omega
  -- Extend U ∪ vertexBdry Γ U to U' of cardinality u
  have hu_le_card : u ≤ Fintype.card (D.VA r ⊕ D.VB r) := by
    rw [configGraph_card_V]
    exact hu_le_n
  rcases Finset.exists_superset_card_eq hUb_le hu_le_card with ⟨U', hU'_sup, hU'_card⟩
  -- Collect all holding prescriptions in prescIn D r U'
  let E_all : Finset (Prescription D r) := (prescIn D r U').filter (fun e => e.holds Φ)
  -- Double count incidences (x, l) with x ∈ U and l ∈ Γ.outLabels x
  let incPairs : Finset ((D.VA r ⊕ D.VB r) × SignedLetter D.S) :=
    U.sigma (fun x => Γ.outLabels x) |>.map
      ⟨fun p => (p.1, p.2), fun a b h => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases h; rfl⟩
  have hinc_card : 5 * k ≤ incPairs.card := by
    rw [Finset.card_map, Finset.card_sigma]
    calc 5 * k = ∑ _x ∈ U, 5 := by simp [k, mul_comm]
      _ ≤ ∑ x ∈ U, (Γ.outLabels x).card := by
          apply Finset.sum_le_sum
          intro x _
          exact le_trans D.hdMin (configGraph_deg_bounds D r Φ x).1
  -- Map each pair (x, l) ∈ incPairs to (e, l.2) ∈ E_all ×ˢ {true, false}
  have hpair_to_presc : ∀ p ∈ incPairs, ∃ e ∈ E_all,
      (p.2.2 = true ∧ prescSrc e = p.1 ∧ prescGen e = p.2.1) ∨
      (p.2.2 = false ∧ prescDst e = p.1 ∧ prescGen e = p.2.1) := by
    intro p hp
    simp only [incPairs, Finset.mem_map, Finset.mem_sigma, LabeledGraph.outLabels,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨x, l⟩, ⟨hxU, hl_some⟩, rfl⟩
    cases hs : Γ.step x l with
    | none => simp [hs] at hl_some
    | some y =>
      have hyU' : y ∈ U' := by
        apply hU'_sup
        by_cases hyU : y ∈ U
        · exact Finset.mem_union_left _ hyU
        · apply Finset.mem_union_right
          simp only [vertexBdry, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hyU, x, hxU, l, hs⟩
      have hxU' : x ∈ U' := hU'_sup (Finset.mem_union_left _ hxU)
      rcases edgePresc_of_step D r Φ x y l hs with ⟨e, he_eq, he_holds⟩
      have he_end : (l.2 = true ∧ prescSrc e = x ∧ prescDst e = y ∧ prescGen e = l.1) ∨
          (l.2 = false ∧ prescDst e = x ∧ prescSrc e = y ∧ prescGen e = l.1) := by
        cases x <;> cases y <;> cases l with
        | mk s b =>
          cases b <;> simp only [edgePresc] at he_eq
          all_goals try (cases he_eq)
          all_goals split_ifs at he_eq with hm
          all_goals cases he_eq
          all_goals simp [prescSrc, prescDst, prescGen]
      have he_mem : e ∈ E_all := by
        rw [Finset.mem_filter, mem_prescIn_iff]
        refine ⟨?_, he_holds⟩
        rcases he_end with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩
        · exact ⟨h1 ▸ hxU', h2 ▸ hyU'⟩
        · exact ⟨h2 ▸ hyU', h1 ▸ hxU'⟩
      refine ⟨e, he_mem, ?_⟩
      rcases he_end with ⟨hb, h1, _, h3⟩ | ⟨hb, h1, _, h3⟩
      · exact Or.inl ⟨hb, h1, h3⟩
      · exact Or.inr ⟨hb, h1, h3⟩
  have h2E : incPairs.card ≤ 2 * E_all.card := by
    let mapP : ((D.VA r ⊕ D.VB r) × SignedLetter D.S) → Prescription D r × Bool := fun p =>
      if hp : p ∈ incPairs then ((hpair_to_presc p hp).choose, p.2.2)
      else (Prescription.inA (Classical.arbitrary D.S)
          (Classical.choice (Fintype.card_pos_iff.mp (by
            have h1 := pMin_mul_n_le_card_VA_at D r (Classical.arbitrary D.S, true)
            have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by exact_mod_cast (by omega : 0 < D.n r)
            have hp_pos := D.hpMin_pos
            have hpos : (0 : ℝ) < (Fintype.card (VA_at D r (Classical.arbitrary D.S, true)) : ℝ) := by
              nlinarith
            exact_mod_cast hpos)))
          (Classical.choice (Fintype.card_pos_iff.mp (by
            have h1 := pMin_mul_n_le_card_VA_at D r (Classical.arbitrary D.S, false)
            have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by exact_mod_cast (by omega : 0 < D.n r)
            have hp_pos := D.hpMin_pos
            have hpos : (0 : ℝ) < (Fintype.card (VA_at D r (Classical.arbitrary D.S, false)) : ℝ) := by
              nlinarith
            exact_mod_cast hpos))), false)
    have hle : incPairs.card ≤ (E_all ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn mapP ?_ ?_
      · intro p hp
        have hp' : p ∈ incPairs := hp
        simp only [Finset.mem_coe, mapP, hp', ↓reduceDIte, Finset.mem_product, Finset.mem_univ,
          and_true]
        exact (hpair_to_presc p hp').choose_spec.1
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁ ∈ incPairs := hp₁
        have hp₂' : p₂ ∈ incPairs := hp₂
        simp only [mapP, hp₁', hp₂', ↓reduceDIte] at heq
        have he_eq : (hpair_to_presc p₁ hp₁').choose = (hpair_to_presc p₂ hp₂').choose :=
          congrArg Prod.fst heq
        have hb_eq : p₁.2.2 = p₂.2.2 := congrArg (fun x : Prescription D r × Bool => x.2) heq
        have hsp1 := (hpair_to_presc p₁ hp₁').choose_spec.2
        have hsp2 := (hpair_to_presc p₂ hp₂').choose_spec.2
        rw [he_eq] at hsp1
        rcases hsp1 with ⟨hb1, h1, hg1⟩ | ⟨hb1, h1, hg1⟩ <;>
          rcases hsp2 with ⟨hb2, h2, hg2⟩ | ⟨hb2, h2, hg2⟩
        · exact Prod.ext (h1.symm.trans h2) (Prod.ext (hg1.symm.trans hg2) hb_eq)
        · rw [hb1, hb2] at hb_eq; cases hb_eq
        · rw [hb1, hb2] at hb_eq; cases hb_eq
        · exact Prod.ext (h1.symm.trans h2) (Prod.ext (hg1.symm.trans hg2) hb_eq)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm] at hle
    exact hle
  have hq_le_E : q ≤ E_all.card := by
    dsimp only [q]
    omega
  -- Forest lemma forces u ≥ L, hence k ≥ 48
  have hu_ge_L : L ≤ u := by
    by_contra hlt
    push Not at hlt
    have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by rw [hU'_card]; dsimp only [u]; omega)
    have hforest := card_prescriptions_lt_card_of_girthGe D r L (by omega) Φ hg U' E_all
      hU'_ne (by rw [hU'_card]; exact hlt) (fun e he => by
        rw [Finset.mem_filter, mem_prescIn_iff] at he
        exact ⟨he.2, he.1.1, he.1.2⟩)
    rw [hU'_card] at hforest
    have hu_le_q : u ≤ q := by dsimp only [u, q]; omega
    omega
  have hk48 : 48 ≤ k := by dsimp only [u] at hu_ge_L; omega
  -- Pick a subset S of E_all of cardinality q
  rcases Finset.exists_subset_card_eq hq_le_E with ⟨S, hS_sub, hS_card⟩
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk48, hk_le_n⟩, hUle', U',
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U', hU'_card⟩, S,
    Finset.mem_powersetCard.mpr ⟨le_trans hS_sub (Finset.filter_subset _ _), hS_card⟩, ?_⟩
  intro e he
  exact (Finset.mem_filter.mp (hS_sub he)).2

/-- Per-size-`k` arithmetic bound: `C(n, u) * C(m * u^2, q) * (2 / (pMin * n))^q ≤ e / n^2`. -/
lemma expansion_term_le (D : TwoPartDesign) (n k : ℕ)
    (hk48 : 48 ≤ k) (hn_ge : max 12 ((expBConst D) ^ 4) ≤ (n : ℝ))
    (hk_le : (k : ℝ) ≤ (n : ℝ) / expCConst D) :
    let u := (5 * k + 3) / 4
    let q := (3 * k + 1) / 2
    (Nat.choose n u : ℝ) * (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
      (2 / (D.pMin * (n : ℝ))) ^ q ≤ Real.exp 1 / (n : ℝ) ^ 2 := by
  intro u q
  have hC2 : 2 ≤ expCConst D := expCConst_ge_two D
  have hCM : expMConst D ≤ expCConst D := expCConst_ge_M D
  have hCB : 16 * expBConst D ≤ expCConst D := expCConst_ge_sixteen_B D
  have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he1_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn_ge12 : (12 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_geB4 : (expBConst D) ^ 4 ≤ (n : ℝ) := le_trans (le_max_right _ _) hn_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hu_ge_k : k ≤ u := by dsimp only [u]; omega
  have hu_le_2k : u ≤ 2 * k := by dsimp only [u]; omega
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; omega
  have hu_ge1 : 1 ≤ u := by omega
  have h2q_ge : 3 * k ≤ 2 * q := by dsimp only [q]; omega
  have h4u_le : 4 * u ≤ 5 * k + 4 := by dsimp only [u]; omega
  have h6k_le : 6 * k ≤ 4 * q := by dsimp only [q]; omega
  have hp_pos : 0 < D.pMin := D.hpMin_pos
  have hM_nn : 0 ≤ expMConst D := by dsimp only [expMConst]; positivity
  have hB_nn : 0 ≤ expBConst D := by dsimp only [expBConst]; positivity
  -- Bound the two binomial factors using choose_le_exp_pow
  have hch1 : (Nat.choose n u : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ u := by
    have h1 := choose_le_exp_pow n u hu_ge1
    have h2 : Real.exp 1 * (n : ℝ) / (u : ℝ) ≤ Real.exp 1 * (n : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hk_pos (by exact_mod_cast hu_ge_k)
    exact le_trans h1 (pow_le_pow_left₀ (by positivity) h2 u)
  have hch2 : (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) * (2 / (D.pMin * (n : ℝ))) ^ q ≤
      (expMConst D * ((k : ℝ) / (n : ℝ))) ^ q := by
    have h1 := choose_le_exp_pow (Fintype.card D.S * u ^ 2) q hq_ge1
    have h2 : (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) * (2 / (D.pMin * (n : ℝ))) ^ q ≤
        (Real.exp 1 * ((Fintype.card D.S * u ^ 2 : ℕ) : ℝ) / (q : ℝ) *
          (2 / (D.pMin * (n : ℝ)))) ^ q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hbase : Real.exp 1 * ((Fintype.card D.S * u ^ 2 : ℕ) : ℝ) / (q : ℝ) *
        (2 / (D.pMin * (n : ℝ))) ≤ expMConst D * ((k : ℝ) / (n : ℝ)) := by
      have hu2_le : ((u : ℝ)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
        have : (u : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hu_le_2k
        nlinarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have h2q_r : 3 * (k : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast h2q_ge
      have hratio : (u : ℝ) ^ 2 / (q : ℝ) ≤ 8 * (k : ℝ) / 3 := by
        rw [div_le_div_iff₀ hq_pos (by norm_num)]
        nlinarith
      push_cast
      dsimp only [expMConst]
      have hrew1 : Real.exp 1 * ((Fintype.card D.S : ℝ) * (u : ℝ) ^ 2) / (q : ℝ) *
          (2 / (D.pMin * (n : ℝ))) =
          (2 * Real.exp 1 * (Fintype.card D.S : ℝ) / (D.pMin * (n : ℝ))) *
            ((u : ℝ) ^ 2 / (q : ℝ)) := by ring
      have hrew2 : 16 * Real.exp 1 * (Fintype.card D.S : ℝ) / (3 * D.pMin) * ((k : ℝ) / (n : ℝ)) =
          (2 * Real.exp 1 * (Fintype.card D.S : ℝ) / (D.pMin * (n : ℝ))) *
            (8 * (k : ℝ) / 3) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    exact le_trans h2 (pow_le_pow_left₀ (by positivity) hbase q)
  let P : ℝ := (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ u * (expMConst D * ((k : ℝ) / (n : ℝ))) ^ q
  have hP_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hLHS_le_P : (Nat.choose n u : ℝ) * (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
      (2 / (D.pMin * (n : ℝ))) ^ q ≤ P := by
    dsimp only [P]
    rw [mul_assoc]
    exact mul_le_mul hch1 hch2 (by positivity) (by positivity)
  -- Raise P to the 4th power to eliminate fractional exponents!
  have hA_ge1 : 1 ≤ Real.exp 1 * (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hkn : (k : ℝ) ≤ (n : ℝ) := by
      have := div_le_self (le_of_lt hn_pos) (by linarith : (1 : ℝ) ≤ expCConst D)
      linarith
    nlinarith
  have hB_le1 : expMConst D * ((k : ℝ) / (n : ℝ)) ≤ 1 := by
    have hkn : (k : ℝ) / (n : ℝ) ≤ 1 / expCConst D := by
      rw [div_le_div_iff₀ hn_pos (by linarith : (0 : ℝ) < expCConst D)]
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < expCConst D)).mp hk_le
      linarith
    have h1 : expMConst D * ((k : ℝ) / (n : ℝ)) ≤ expMConst D * (1 / expCConst D) :=
      mul_le_mul_of_nonneg_left hkn hM_nn
    have h2 : expMConst D * (1 / expCConst D) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith : (0 : ℝ) < expCConst D)]
      exact hCM
    linarith
  have hP4 : P ^ 4 ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
      (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k := by
    have h1 : ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ u) ^ 4 ≤
        (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ (5 * k + 4) := by
      rw [← pow_mul, mul_comm u 4]
      exact pow_le_pow_right₀ hA_ge1 h4u_le
    have h2 : ((expMConst D * ((k : ℝ) / (n : ℝ))) ^ q) ^ 4 ≤
        (expMConst D * ((k : ℝ) / (n : ℝ))) ^ (6 * k) := by
      rw [← pow_mul, mul_comm q 4]
      exact pow_le_pow_of_le_one (by positivity) hB_le1 h6k_le
    have hmul : P ^ 4 ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ (5 * k + 4) *
        (expMConst D * ((k : ℝ) / (n : ℝ))) ^ (6 * k) := by
      dsimp only [P]
      rw [mul_pow]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hid : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ (5 * k + 4) *
        (expMConst D * ((k : ℝ) / (n : ℝ))) ^ (6 * k) =
        (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 * (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k := by
      rw [pow_add, pow_mul, pow_mul]
      have hbase : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 5 * (expMConst D * ((k : ℝ) / (n : ℝ))) ^ 6 =
          expBConst D * ((k : ℝ) / (n : ℝ)) := by
        dsimp only [expBConst]
        field_simp
      calc ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 5) ^ k * (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
            ((expMConst D * ((k : ℝ) / (n : ℝ))) ^ 6) ^ k
          = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
            ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 5 * (expMConst D * ((k : ℝ) / (n : ℝ))) ^ 6) ^ k := by
              rw [mul_pow]; ring
        _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 * (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k := by
              rw [hbase]
    linarith
  -- Split into Case 1 (k^2 ≤ n) and Case 2 (n < k^2)
  have hP_le : P ≤ Real.exp 1 / (n : ℝ) ^ 2 := by
    by_cases hcase : k ^ 2 ≤ n
    · -- Case 1: raise to 4th power again (P^16)
      have hP16 : P ^ 16 ≤ (Real.exp 1 / (n : ℝ) ^ 2) ^ 16 := by
        have hstep1 : P ^ 16 ≤ ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
            (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k) ^ 4 := by
          have : P ^ 16 = (P ^ 4) ^ 4 := by ring
          rw [this]
          exact pow_le_pow_left₀ (pow_nonneg hP_nn 4) hP4 4
        have hbase1 : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 * (n : ℝ) :=
          div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k))
        have hbase2 : (expBConst D * ((k : ℝ) / (n : ℝ))) ^ 4 ≤ 1 / (n : ℝ) := by
          have hk2_r : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hcase
          have hk4_r : (k : ℝ) ^ 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          have h1 : (expBConst D * ((k : ℝ) / (n : ℝ))) ^ 4 =
              (expBConst D) ^ 4 * (k : ℝ) ^ 4 / (n : ℝ) ^ 4 := by
            rw [mul_pow, div_pow]; ring
          rw [h1, div_le_div_iff₀ (pow_pos hn_pos 4) hn_pos, one_mul]
          have h2 : (expBConst D) ^ 4 * (k : ℝ) ^ 4 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul hn_geB4 hk4_r (by positivity) (le_of_lt hn_pos)
          nlinarith
        have hpow_le : ((expBConst D * ((k : ℝ) / (n : ℝ))) ^ 4) ^ k ≤ (1 / (n : ℝ)) ^ 48 := by
          calc ((expBConst D * ((k : ℝ) / (n : ℝ))) ^ 4) ^ k
              ≤ (1 / (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hbase2 k
            _ ≤ (1 / (n : ℝ)) ^ 48 :=
                pow_le_pow_of_le_one (by positivity)
                  (by rw [div_le_one hn_pos]; linarith) hk48
        have hcomb : ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
            (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k) ^ 4 ≤
            (Real.exp 1 * (n : ℝ)) ^ 16 * (1 / (n : ℝ)) ^ 48 := by
          rw [mul_pow]
          have hleft : ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4) ^ 4 ≤ (Real.exp 1 * (n : ℝ)) ^ 16 := by
            rw [← pow_mul]
            exact pow_le_pow_left₀ (by positivity) hbase1 16
          have hright : ((expBConst D * ((k : ℝ) / (n : ℝ))) ^ k) ^ 4 ≤ (1 / (n : ℝ)) ^ 48 := by
            rw [← pow_mul, mul_comm k 4, pow_mul]
            exact hpow_le
          exact mul_le_mul hleft hright (by positivity) (by positivity)
        have hsimp : (Real.exp 1 * (n : ℝ)) ^ 16 * (1 / (n : ℝ)) ^ 48 =
            (Real.exp 1 / (n : ℝ) ^ 2) ^ 16 := by
          field_simp
        linarith
      exact (pow_le_pow_iff_left₀ hP_nn (by positivity) (by norm_num : 16 ≠ 0)).mp hP16
    · -- Case 2: n < k^2
      push Not at hcase
      have hBk_le : expBConst D * ((k : ℝ) / (n : ℝ)) ≤ 1 / 16 := by
        have hkn : (k : ℝ) / (n : ℝ) ≤ 1 / expCConst D := by
          rw [div_le_div_iff₀ hn_pos (by linarith : (0 : ℝ) < expCConst D)]
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < expCConst D)).mp hk_le
          linarith
        have h1 : expBConst D * ((k : ℝ) / (n : ℝ)) ≤ expBConst D * (1 / expCConst D) :=
          mul_le_mul_of_nonneg_left hkn hB_nn
        have h2 : expBConst D * (1 / expCConst D) ≤ 1 / 16 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < expCConst D) (by norm_num)]
          linarith
        linarith
      have hP4_le : P ^ 4 ≤ (Real.exp 1 * (n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 4 := by
        have hbase1 : Real.exp 1 * (n : ℝ) / (k : ℝ) ≤ Real.exp 1 * (n : ℝ) :=
          div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k))
        have h1 : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 ≤ (Real.exp 1 * (n : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hbase1 4
        have h2 : (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k ≤ ((1 / 2 : ℝ) ^ k) ^ 4 := by
          have h16 : ((1 / 2 : ℝ) ^ k) ^ 4 = (1 / 16 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm k 4, pow_mul]
            norm_num
          rw [h16]
          exact pow_le_pow_left₀ (by positivity) hBk_le k
        calc P ^ 4 ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ 4 *
              (expBConst D * ((k : ℝ) / (n : ℝ))) ^ k := hP4
          _ ≤ (Real.exp 1 * (n : ℝ)) ^ 4 * ((1 / 2 : ℝ) ^ k) ^ 4 :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (Real.exp 1 * (n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 4 := (mul_pow _ _ 4).symm
      have hP_le1 : P ≤ Real.exp 1 * (n : ℝ) * (1 / 2 : ℝ) ^ k :=
        (pow_le_pow_iff_left₀ hP_nn (by positivity) (by norm_num : 4 ≠ 0)).mp hP4_le
      have hn3_le_2k : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := by
        have h1 : n ^ 3 ≤ k ^ 6 := by
          have hnle : n ≤ k ^ 2 := le_of_lt hcase
          calc n ^ 3 ≤ (k ^ 2) ^ 3 := Nat.pow_le_pow_left hnle 3
            _ = k ^ 6 := by ring
        have h2 : k ^ 6 ≤ 2 ^ k := pow_six_le_two_pow k (by omega)
        exact_mod_cast le_trans h1 h2
      have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 / (n : ℝ) ^ 3 := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (pow_pos hn_pos 3)]
        exact hn3_le_2k
      calc P ≤ Real.exp 1 * (n : ℝ) * (1 / 2 : ℝ) ^ k := hP_le1
        _ ≤ Real.exp 1 * (n : ℝ) * (1 / (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        _ = Real.exp 1 / (n : ℝ) ^ 2 := by field_simp
  exact le_trans hLHS_le_P hP_le

/-- Expansion holds with overwhelming probability on `GirthConfigs D r L`, yielding `diameter_wop`. -/
theorem diameter_wop_aux (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ R : ℕ, ∀ r ≥ R,
      let L := girthScale D r c
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ¬ DiameterLe (configGraph D r Φ) (d0 * L))
      (((GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card : ℝ) <
        (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) := by
  let C_exp := expCConst D
  let d0 := max 1 (Nat.ceil ((4 / (c * Real.log (5 / 4)) + 3) * C_exp))
  refine ⟨d0, le_max_left 1 _, ?_⟩
  have hp_pos : 0 < D.pMin := D.hpMin_pos
  rcases girth_configs_nonempty_aux D c hc0 hc1 with ⟨R1, hR1⟩
  rcases exists_girthScale_ge D c hc0 61 with ⟨R2, hR2⟩
  rcases exists_log_le_two_mul_girthScale D c hc0 with ⟨R3, hR3⟩
  rcases exists_switchBadBound_lt D c hc0 hc1 (D.pMin / 4) (by positivity) with ⟨R4, hR4⟩
  rcases exists_large_n D (max 12 ((expBConst D) ^ 4)) with ⟨R5, hR5⟩
  refine ⟨max R1 (max R2 (max R3 (max R4 R5))), fun r hr => ?_⟩
  have hr1 : R1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : R2 ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hr
  have hr3 : R3 ≤ r :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hr
  have hr4 : R4 ≤ r :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hr
  have hr5 : R5 ≤ r :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hr
  intro L
  let _ : DecidableEq (ConfigSpace D r) := Classical.decEq _
  let _ : DecidableEq (Prescription D r) := Classical.decEq _
  let _ : DecidablePred (fun Φ : ConfigSpace D r => ¬ DiameterLe (configGraph D r Φ) (d0 * L)) :=
    Classical.decPred _
  let _ : DecidablePred (fun Φ : ConfigSpace D r => ¬ Expands (configGraph D r Φ) C_exp) :=
    Classical.decPred _
  have hΩ_ne : (GirthConfigs D r L).Nonempty := hR1 r hr1
  have hL61 : 61 ≤ L := hR2 r hr2
  have hlog := hR3 r hr3
  have hbad := hR4 r hr4
  have hn_ge := hR5 r hr5
  have hn_ge12 : (12 : ℝ) ≤ (D.n r : ℝ) := le_trans (le_max_left _ _) hn_ge
  have hn_pos : (0 : ℝ) < (D.n r : ℝ) := by linarith
  have hn_ge1 : 1 ≤ D.n r := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (D.n r : ℝ))
  -- Failure of diameter implies failure of expansion
  have hsub_fail : (GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L)) ⊆
      (GirthConfigs D r L).filter (fun Φ => ¬ Expands (configGraph D r Φ) C_exp) := by
    intro Φ hΦ
    rw [Finset.mem_filter] at hΦ ⊢
    refine ⟨hΦ.1, fun hexp => hΦ.2 ?_⟩
    have hV1 : 1 ≤ Fintype.card (D.VA r ⊕ D.VB r) := by
      rw [configGraph_card_V]; exact hn_ge1
    have hlogV : Real.log (Fintype.card (D.VA r ⊕ D.VB r) : ℝ) ≤ (2 / c) * (L : ℝ) := by
      rw [configGraph_card_V]; exact hlog.2
    exact diameterLe_of_expands (configGraph D r Φ) C_exp c L (expCConst_ge_two D) hc0
      hV1 hlog.1 hlogV hexp
  -- Union bound on failure of expansion over k ∈ Icc 48 (D.n r) with k ≤ n / C_exp
  let Ks : Finset ℕ :=
    let _ := Classical.decPred (fun k : ℕ => (k : ℝ) ≤ (D.n r : ℝ) / C_exp)
    (Finset.Icc 48 (D.n r)).filter (fun k => (k : ℝ) ≤ (D.n r : ℝ) / C_exp)
  let badK : ℕ → Finset (ConfigSpace D r) := fun k =>
    let u := (5 * k + 3) / 4
    let q := (3 * k + 1) / 2
    ((Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u).biUnion (fun U' =>
      ((prescIn D r U').powersetCard q).biUnion (fun S =>
        let _ := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
        (GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)))
  have hcover : (GirthConfigs D r L).filter (fun Φ => ¬ Expands (configGraph D r Φ) C_exp) ⊆
      Ks.biUnion badK := by
    intro Φ hΦ
    rw [Finset.mem_filter] at hΦ
    have hg : GirthGe (configGraph D r Φ) L := by
      have hmem := hΦ.1
      simp only [GirthConfigs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    rcases exists_dense_witness_of_not_expands D r L hL61 Φ hg hΦ.2 with
      ⟨k, hkIcc, hk_le, U', hU', S, hS, hholds⟩
    rw [Finset.mem_biUnion]
    refine ⟨k, ?_, ?_⟩
    · simp only [Ks, Finset.mem_filter]
      exact ⟨hkIcc, hk_le⟩
    · simp only [badK, Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨U', hU', S, hS, hΦ.1, hholds⟩
  have hbadK_le : ∀ k ∈ Ks,
      ((badK k).card : ℝ) ≤ ((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ) ^ 2) := by
    intro k hk
    simp only [Ks, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk48, _⟩, hk_le⟩
    let u := (5 * k + 3) / 4
    let q := (3 * k + 1) / 2
    have hq_le_2k : q ≤ 2 * k := by dsimp only [q]; omega
    have hq_bad : (q : ℝ) + (switchBadBound D L : ℝ) ≤ D.pMin * (D.n r : ℝ) / 2 := by
      have hC8 : 8 / D.pMin ≤ C_exp := expCConst_ge_eight_div_pMin D
      have h2k_le : (2 * k : ℝ) ≤ D.pMin * (D.n r : ℝ) / 4 := by
        have h1 : (k : ℝ) * C_exp ≤ (D.n r : ℝ) :=
          (le_div_iff₀ (by linarith [expCConst_ge_two D] : (0 : ℝ) < C_exp)).mp hk_le
        have h2 : (k : ℝ) * (8 / D.pMin) ≤ (D.n r : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hC8 (Nat.cast_nonneg k)) h1
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hp_pos)
        have h4 : (k : ℝ) * (8 / D.pMin) * D.pMin = 8 * (k : ℝ) := by field_simp
        linarith
      have hq_r : (q : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hq_le_2k
      linarith
    have hcard_bi : ((badK k).card : ℝ) ≤
        ∑ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
          ∑ S ∈ (prescIn D r U').powersetCard q,
            ((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q := by
      have h1 : (badK k).card ≤
          ∑ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
            (((prescIn D r U').powersetCard q).biUnion (fun S =>
              let _ := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
              (GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ))).card :=
        Finset.card_biUnion_le
      have h2 : ∀ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
          ((((prescIn D r U').powersetCard q).biUnion (fun S =>
            let _ := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
            (GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ))).card : ℝ) ≤
          ∑ S ∈ (prescIn D r U').powersetCard q,
            ((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q := by
        intro U' _
        let filtS : Finset (Prescription D r) → Finset (ConfigSpace D r) := fun S =>
          let _ := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
          (GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)
        have ha : ((((prescIn D r U').powersetCard q).biUnion filtS).card : ℝ) ≤
            ∑ S ∈ (prescIn D r U').powersetCard q, ((filtS S).card : ℝ) := by
          have hnat : (((prescIn D r U').powersetCard q).biUnion filtS).card ≤
              ∑ S ∈ (prescIn D r U').powersetCard q, (filtS S).card :=
            Finset.card_biUnion_le
          have hcast : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hnat
          simpa [Nat.cast_sum] using hcast
        refine le_trans ha (Finset.sum_le_sum (fun S hS => ?_))
        have hScard : S.card = q := (Finset.mem_powersetCard.mp hS).2
        let _ : DecidablePred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ) :=
          Classical.decPred _
        have hpresc := card_girth_filter_prescriptions_le_pow D r L hn_ge1 S (by rw [hScard]; exact hq_bad)
        rw [hScard] at hpresc
        exact hpresc
      have h1r : ((badK k).card : ℝ) ≤
          ∑ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
            ((((prescIn D r U').powersetCard q).biUnion (fun S =>
              let _ := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
              (GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ))).card : ℝ) := by
        have hcast : (_ : ℝ) ≤ _ := Nat.cast_le.mpr h1
        simpa [Nat.cast_sum] using hcast
      exact le_trans h1r (Finset.sum_le_sum h2)
    have hsum_eval :
        (∑ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
          ∑ _S ∈ (prescIn D r U').powersetCard q,
            ((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q) ≤
        ((GirthConfigs D r L).card : ℝ) *
          ((Nat.choose (D.n r) u : ℝ) * (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
            (2 / (D.pMin * (D.n r : ℝ))) ^ q) := by
      have hinner : ∀ U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
          (∑ _S ∈ (prescIn D r U').powersetCard q,
            ((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q) ≤
          (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
            (((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q) := by
        intro U' hU'
        have hU'card : U'.card = u := (Finset.mem_powersetCard.mp hU').2
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Finset.card_powersetCard]
        have hle := card_prescIn_le D r U'
        rw [hU'card] at hle
        exact_mod_cast Nat.choose_le_choose q hle
      calc _ ≤ ∑ _U' ∈ (Finset.univ : Finset (D.VA r ⊕ D.VB r)).powersetCard u,
              (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
                (((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q) :=
            Finset.sum_le_sum hinner
        _ = (Nat.choose (D.n r) u : ℝ) *
              ((Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
                (((GirthConfigs D r L).card : ℝ) * (2 / (D.pMin * (D.n r : ℝ))) ^ q)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              configGraph_card_V]
        _ = ((GirthConfigs D r L).card : ℝ) *
              ((Nat.choose (D.n r) u : ℝ) * (Nat.choose (Fintype.card D.S * u ^ 2) q : ℝ) *
                (2 / (D.pMin * (D.n r : ℝ))) ^ q) := by ring
    have hterm := expansion_term_le D (D.n r) k hk48 hn_ge hk_le
    exact le_trans (le_trans hcard_bi hsum_eval)
      (mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _))
  -- Sum over k ∈ Ks (card ≤ D.n r)
  have hfail_le :
      (((GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card : ℝ) ≤
      ((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ)) := by
    have h1 : ((GirthConfigs D r L).filter
        (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card ≤
        ∑ k ∈ Ks, (badK k).card :=
      le_trans (Finset.card_le_card (le_trans hsub_fail hcover)) Finset.card_biUnion_le
    have h1r : (((GirthConfigs D r L).filter
        (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card : ℝ) ≤
        ∑ k ∈ Ks, ((badK k).card : ℝ) := by
      have hcast : (_ : ℝ) ≤ _ := Nat.cast_le.mpr h1
      simpa [Nat.cast_sum] using hcast
    have hKs_card : (Ks.card : ℝ) ≤ (D.n r : ℝ) := by
      have hsub : Ks ⊆ Finset.Icc 48 (D.n r) := Finset.filter_subset _ _
      have hle : Ks.card ≤ (Finset.Icc 48 (D.n r)).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      have hle2 : Ks.card ≤ D.n r := by omega
      exact_mod_cast hle2
    calc _ ≤ ∑ k ∈ Ks, ((badK k).card : ℝ) := h1r
      _ ≤ ∑ _k ∈ Ks, ((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ) ^ 2) :=
          Finset.sum_le_sum hbadK_le
      _ = (Ks.card : ℝ) * (((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ) ^ 2)) := by
          simp
      _ ≤ (D.n r : ℝ) * (((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hKs_card (by positivity)
      _ = ((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ)) := by
          field_simp
  have hΩ_pos : (0 : ℝ) < ((GirthConfigs D r L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hΩ_ne
  have he_div_lt : Real.exp 1 / (D.n r : ℝ) < 1 / 4 := by
    have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hstrict : ((GirthConfigs D r L).card : ℝ) * (Real.exp 1 / (D.n r : ℝ)) <
      (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) := by
    nlinarith
  exact lt_of_le_of_lt hfail_le hstrict

end ProbabilisticExpansion

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
