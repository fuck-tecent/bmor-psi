import Mathlib

namespace BoundaryFlowSpanProof

private abbrev K := ZMod 5

private def BI {V E : Type} [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))

private def Aterm {V : Type} [DecidableEq V] {k : ℕ} (att : Fin k → V) (a : Fin k → K) (v : V) : K :=
  ∑ i : Fin k, if att i = v then a i else (0 : K)

private def validSet {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) {k : ℕ} (att : Fin k → V) (a : Fin k → K) : Finset (E → K) :=
  (Finset.univ : Finset (E → K)).filter (fun f : E → K =>
    (∀ e : E, f e ≠ (0 : K)) ∧
    ∀ v : V, BI t h f v + Aterm att a v = (0 : K))

private def Npole {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) {k : ℕ} (att : Fin k → V) (a : Fin k → K) : ℕ :=
  (validSet t h att a).card

private def IsPart2 {k : ℕ} (P : Finset (Finset (Fin k))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i : Fin k, ∃ B ∈ P, i ∈ B)

private def PartInd {k : ℕ} (P : Finset (Finset (Fin k))) (a : Fin k → K) : ℤ :=
  if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)

private lemma BI_split {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (e₀ : E) (f : E → K) (v : V) :
    BI t h f v =
      ((if t e₀ = v then f e₀ else (0 : K)) - (if h e₀ = v then f e₀ else (0 : K))) +
      BI (fun e : { e : E // e ≠ e₀ } => t e.1) (fun e : { e : E // e ≠ e₀ } => h e.1)
        (fun e => f e.1) v := by
  classical
  unfold BI
  have h1 :
      ∑ e : E, ((if t e = v then f e else (0 : K)) - (if h e = v then f e else (0 : K))) =
      ((if t e₀ = v then f e₀ else (0 : K)) - (if h e₀ = v then f e₀ else (0 : K))) +
      ∑ e ∈ Finset.univ.erase e₀,
        ((if t e = v then f e else (0 : K)) - (if h e = v then f e else (0 : K))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
  rw [h1]
  congr 1
  refine (Finset.sum_bij (fun (e : { e : E // e ≠ e₀ }) _ => e.1) ?_ ?_ ?_ ?_).symm
  · intro e _
    exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩
  · intro e₁ _ e₂ _ hEq
    exact Subtype.ext hEq
  · intro e he
    exact ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩
  · intro e _
    rfl

private lemma base_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (hE : Fintype.card E = 0) (t h : E → V) (k : ℕ) (att : Fin k → V) :
    ∃ c : Finset (Finset (Fin k)) → ℤ,
      (∀ P : Finset (Finset (Fin k)), c P ≠ (0 : ℤ) → IsPart2 P) ∧
      ∀ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) → (∑ i : Fin k, a i) = (0 : K) →
        (Npole t h att a : ℤ) = ∑ P : Finset (Finset (Fin k)), c P * PartInd P a := by
  classical
  have : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
  let fib : V → Finset (Fin k) := fun v => Finset.univ.filter (fun i : Fin k => att i = v)
  let P₀ : Finset (Finset (Fin k)) := (Finset.univ.image fib).filter (fun B => B.Nonempty)
  have hAterm : ∀ (a : Fin k → K) (v : V), Aterm att a v = ∑ i ∈ fib v, a i := by
    intro a v
    simp [Aterm, fib, Finset.sum_filter]
  have hBI : ∀ (f : E → K) (v : V), BI t h f v = 0 := by
    intro f v
    simp [BI]
  by_cases h2 : ∀ B ∈ P₀, 2 ≤ B.card
  · have hP₀ : IsPart2 P₀ := by
      refine ⟨h2, ?_, ?_⟩
      · intro B hB C hC hBC
        rw [Finset.disjoint_left]
        intro i hiB hiC
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
        have hv : att i = v := (Finset.mem_filter.mp hiB).2
        have hw : att i = w := (Finset.mem_filter.mp hiC).2
        apply hBC
        rw [← hv, hw]
      · intro i
        refine ⟨fib (att i), ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨att i, Finset.mem_univ _, rfl⟩,
             ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine ⟨fun P => if P = P₀ then (1 : ℤ) else (0 : ℤ), ?_, ?_⟩
    · intro P hP
      by_cases hEq : P = P₀
      · rwa [hEq]
      · simp [hEq] at hP
    · intro a _ _
      have hsum : ∑ P : Finset (Finset (Fin k)),
          (if P = P₀ then (1 : ℤ) else (0 : ℤ)) * PartInd P a = PartInd P₀ a := by
        simp [Finset.sum_ite_eq']
      rw [hsum]
      have hiff : (∀ v : V, Aterm att a v = 0) ↔ (∀ B ∈ P₀, ∑ i ∈ B, a i = 0) := by
        constructor
        · intro hv B hB
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
          rw [← hAterm]
          exact hv v
        · intro hB v
          rw [hAterm]
          by_cases hne : (fib v).Nonempty
          · exact hB (fib v) (Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hne⟩)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
            simp
      unfold Npole validSet PartInd
      have hcard1 : (Finset.univ : Finset (E → K)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_fun, hE, pow_zero]
      by_cases hcond : ∀ B ∈ P₀, ∑ i ∈ B, a i = (0 : K)
      · rw [ite_eq_left hcond]
        have hall : (Finset.univ : Finset (E → K)).filter (fun f : E → K =>
            (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI t h f v + Aterm att a v = (0 : K)) =
            Finset.univ := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨fun e => isEmptyElim e, fun v => ?_⟩
          rw [hBI, zero_add]
          exact hiff.mpr hcond v
        rw [hall, hcard1]
        rfl
      · rw [ite_eq_right hcond]
        have hemp : (Finset.univ : Finset (E → K)).filter (fun f : E → K =>
            (∀ e : E, f e ≠ (0 : K)) ∧ ∀ v : V, BI t h f v + Aterm att a v = (0 : K)) = ∅ := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hf
          apply hcond
          apply hiff.mp
          intro v
          have hfv := hf.2 v
          rw [hBI, zero_add] at hfv
          exact hfv
        rw [hemp]
        simp
  · push Not at h2
    obtain ⟨B, hBP, hBcard⟩ := h2
    have hBne : B.Nonempty := (Finset.mem_filter.mp hBP).2
    have hB1 : B.card = 1 := by
      have : 1 ≤ B.card := Finset.card_pos.mpr hBne
      omega
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hB1
    obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hBP).1
    refine ⟨fun _ => (0 : ℤ), by intro P hP; exact absurd rfl hP, ?_⟩
    intro a ha _
    simp only [zero_mul, Finset.sum_const_zero]
    have hemp : validSet t h att a = ∅ := by
      ext f
      simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hf
      have hfv := hf.2 v₀
      rw [hBI, zero_add, hAterm, hv₀, Finset.sum_singleton] at hfv
      exact ha i₀ hfv
    unfold Npole
    rw [hemp]
    simp

private lemma loop_step {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (e₀ : E) (hloop : t e₀ = h e₀) (k : ℕ) (att : Fin k → V) (a : Fin k → K) :
    Npole t h att a =
      4 * Npole (fun e : { e : E // e ≠ e₀ } => t e.1)
        (fun e : { e : E // e ≠ e₀ } => h e.1) att a := by
  classical
  let E' := { e : E // e ≠ e₀ }
  let t' : E' → V := fun e => t e.1
  let h' : E' → V := fun e => h e.1
  let NZ : Finset K := (Finset.univ : Finset K).filter (fun x : K => x ≠ (0 : K))
  have hNZ : NZ.card = 4 := by decide
  change (validSet t h att a).card = 4 * (validSet t' h' att a).card
  rw [← hNZ, ← Finset.card_product]
  refine Finset.card_bij (fun f _ => (f e₀, fun e : E' => f e.1)) ?_ ?_ ?_
  · intro f hf
    simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1 e₀⟩, ?_⟩
    simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun e => hf.1 e.1, fun v => ?_⟩
    have hfv := hf.2 v
    rw [BI_split t h e₀ f v, hloop, sub_self, zero_add] at hfv
    exact hfv
  · intro f₁ _ f₂ _ hEq
    have h1 : f₁ e₀ = f₂ e₀ := congrArg Prod.fst hEq
    have h2 : (fun e : E' => f₁ e.1) = (fun e : E' => f₂ e.1) := congrArg Prod.snd hEq
    funext e
    by_cases he : e = e₀
    · rwa [he]
    · exact congrFun h2 ⟨e, he⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hx : p.1 ≠ (0 : K) := (Finset.mem_filter.mp hp1).2
    simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
    refine ⟨fun e => if he : e = e₀ then p.1 else p.2 ⟨e, he⟩, ?_, ?_⟩
    · simp only [validSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun e => ?_, fun v => ?_⟩
      · by_cases he : e = e₀
        · simp [he, hx]
        · simp [he, hp2.1 ⟨e, he⟩]
      · rw [BI_split t h e₀ _ v, hloop, sub_self, zero_add]
        have hfun : (fun e : E' => if he : e.1 = e₀ then p.1 else p.2 ⟨e.1, he⟩) = p.2 := by
          funext e
          simp [e.2]
        rw [hfun]
        exact hp2.2 v
    · apply Prod.ext
      · simp
      · funext e
        simp [e.2]

private lemma nonloop_step {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (e₀ : E) (hne : t e₀ ≠ h e₀) (k : ℕ) (att : Fin k → V) (a : Fin k → K) :
    let E' := { e : E // e ≠ e₀ }
    let q : V → V := fun v => if v = h e₀ then t e₀ else v
    Npole t h att a +
      Npole (fun e : E' => t e.1) (fun e : E' => h e.1) att a =
      Npole (fun e : E' => q (t e.1)) (fun e : E' => q (h e.1)) (fun i => q (att i)) a := by
  classical
  intro E' q
  let t' : E' → V := fun e => t e.1
  let h' : E' → V := fun e => h e.1
  let tc : E' → V := fun e => q (t e.1)
  let hc : E' → V := fun e => q (h e.1)
  let attc : Fin k → V := fun i => q (att i)
  have hq_ne : ∀ x : V, q x ≠ h e₀ := by
    intro x
    dsimp [q]
    split_ifs with hx
    · exact hne
    · exact hx
  have hq_t : ∀ x : V, q x = t e₀ ↔ x = t e₀ ∨ x = h e₀ := by
    intro x
    dsimp [q]
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  have hq_other : ∀ {v : V}, v ≠ t e₀ → v ≠ h e₀ → ∀ x : V, q x = v ↔ x = v := by
    intro v hvt hvh x
    dsimp [q]
    split_ifs with hx
    · constructor
      · intro h1; exact absurd h1.symm hvt
      · intro h1; exact absurd (hx.symm.trans h1) hvh.symm
    · rfl
  have hBI_con_h : ∀ g : E' → K, BI tc hc g (h e₀) = 0 := by
    intro g
    unfold BI
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [tc, hc, hq_ne]
  have hA_con_h : Aterm attc a (h e₀) = 0 := by
    unfold Aterm
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [attc, hq_ne]
  have hBI_con_t : ∀ g : E' → K, BI tc hc g (t e₀) = BI t' h' g (t e₀) + BI t' h' g (h e₀) := by
    intro g
    unfold BI
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [tc, hc, t', h']
    have hsplit_ite : ∀ (x : V) (v : K),
        (if q x = t e₀ then v else (0 : K)) =
        (if x = t e₀ then v else (0 : K)) + (if x = h e₀ then v else (0 : K)) := by
      intro x v
      by_cases h1 : x = t e₀
      · simp [hq_t, h1, hne]
      · by_cases h2 : x = h e₀
        · simp [hq_t, h2, hne.symm]
        · simp [hq_t, h1, h2]
    rw [hsplit_ite (t e.1) (g e), hsplit_ite (h e.1) (g e)]
    ring
  have hA_con_t : Aterm attc a (t e₀) = Aterm att a (t e₀) + Aterm att a (h e₀) := by
    unfold Aterm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [attc]
    by_cases h1 : att i = t e₀
    · simp [hq_t, h1, hne]
    · by_cases h2 : att i = h e₀
      · simp [hq_t, h2, hne.symm]
      · simp [hq_t, h1, h2]
  have hBI_con_other : ∀ {v : V}, v ≠ t e₀ → v ≠ h e₀ → ∀ g : E' → K, BI tc hc g v = BI t' h' g v := by
    intro v hvt hvh g
    unfold BI
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [tc, hc, t', h', hq_other hvt hvh]
  have hA_con_other : ∀ {v : V}, v ≠ t e₀ → v ≠ h e₀ → Aterm attc a v = Aterm att a v := by
    intro v hvt hvh
    unfold Aterm
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [attc, hq_other hvt hvh]
  let Sall : Finset (E → K) :=
    (Finset.univ : Finset (E → K)).filter (fun f : E → K =>
      (∀ e : E, e ≠ e₀ → f e ≠ (0 : K)) ∧
      ∀ v : V, BI t h f v + Aterm att a v = (0 : K))
  let Snz : Finset (E → K) := Sall.filter (fun f => f e₀ ≠ (0 : K))
  let Sz : Finset (E → K) := Sall.filter (fun f => f e₀ = (0 : K))
  have hsplit : Snz.card + Sz.card = Sall.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext f
      simp only [Snz, Sz, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro f hf1 hf2
      exact (Finset.mem_filter.mp hf1).2 (Finset.mem_filter.mp hf2).2
  have hSnz : Snz.card = Npole t h att a := by
    unfold Npole validSet
    congr 1
    ext f
    simp only [Snz, Sall, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h0⟩
      refine ⟨fun e => ?_, h2⟩
      by_cases he : e = e₀
      · rwa [he]
      · exact h1 e he
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e _ => h1 e, h2⟩, h1 e₀⟩
  have hSz : Sz.card = Npole t' h' att a := by
    unfold Npole validSet
    refine Finset.card_bij (fun f _ => fun e : E' => f e.1) ?_ ?_ ?_
    · intro f hf
      simp only [Sz, Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun e => hf.1.1 e.1 e.2, fun v => ?_⟩
      have hfv := hf.1.2 v
      rw [BI_split t h e₀ f v, hf.2] at hfv
      simpa [t', h'] using hfv
    · intro f₁ hf₁ f₂ hf₂ hEq
      have h01 : f₁ e₀ = 0 := (Finset.mem_filter.mp hf₁).2
      have h02 : f₂ e₀ = 0 := (Finset.mem_filter.mp hf₂).2
      funext e
      by_cases he : e = e₀
      · rw [he, h01, h02]
      · exact congrFun hEq ⟨e, he⟩
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun e => if he : e = e₀ then (0 : K) else g ⟨e, he⟩, ?_, ?_⟩
      · simp only [Sz, Sall, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨fun e he => by simp [he, hg.1 ⟨e, he⟩], fun v => ?_⟩, by simp⟩
        rw [BI_split t h e₀ _ v]
        have hfun : (fun e : E' => if he : e.1 = e₀ then (0 : K) else g ⟨e.1, he⟩) = g := by
          funext e; simp [e.2]
        simp only [↓reduceDIte, ite_self, sub_self, zero_add]
        rw [hfun]
        exact hg.2 v
      · funext e
        simp [e.2]
  have hSall : Sall.card = Npole tc hc attc a := by
    unfold Npole validSet
    refine Finset.card_bij (fun f _ => fun e : E' => f e.1) ?_ ?_ ?_
    · intro f hf
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun e => hf.1 e.1 e.2, fun v => ?_⟩
      by_cases hvh : v = h e₀
      · rw [hvh, hBI_con_h, hA_con_h, add_zero]
      · by_cases hvt : v = t e₀
        · rw [hvt, hBI_con_t, hA_con_t]
          have h1 := hf.2 (t e₀)
          have h2 := hf.2 (h e₀)
          rw [BI_split t h e₀ f (t e₀), ite_eq_left rfl, ite_eq_right hne.symm, sub_zero] at h1
          rw [BI_split t h e₀ f (h e₀), ite_eq_right hne, ite_eq_left rfl, zero_sub] at h2
          linear_combination h1 + h2
        · rw [hBI_con_other hvt hvh, hA_con_other hvt hvh]
          have h1 := hf.2 v
          rw [BI_split t h e₀ f v, ite_eq_right (Ne.symm hvt), ite_eq_right (Ne.symm hvh), sub_self,
            zero_add] at h1
          exact h1
    · intro f₁ hf₁ f₂ hf₂ hEq
      simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      have ht1 := hf₁.2 (t e₀)
      have ht2 := hf₂.2 (t e₀)
      rw [BI_split t h e₀ f₁ (t e₀), ite_eq_left rfl, ite_eq_right hne.symm, sub_zero] at ht1
      rw [BI_split t h e₀ f₂ (t e₀), ite_eq_left rfl, ite_eq_right hne.symm, sub_zero] at ht2
      have h0 : f₁ e₀ = f₂ e₀ := by
        have hbi : BI t' h' (fun e : E' => f₁ e.1) (t e₀) =
            BI t' h' (fun e : E' => f₂ e.1) (t e₀) := by rw [hEq]
        linear_combination ht1 - ht2 - hbi
      funext e
      by_cases he : e = e₀
      · rwa [he]
      · exact congrFun hEq ⟨e, he⟩
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      let c₀ : K := -(BI t' h' g (t e₀) + Aterm att a (t e₀))
      refine ⟨fun e => if he : e = e₀ then c₀ else g ⟨e, he⟩, ?_, ?_⟩
      · simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfun : (fun e : E' => if he : e.1 = e₀ then c₀ else g ⟨e.1, he⟩) = g := by
          funext e; simp [e.2]
        refine ⟨fun e he => by simp [he, hg.1 ⟨e, he⟩], fun v => ?_⟩
        rw [BI_split t h e₀ _ v]
        simp only [↓reduceDIte]
        rw [hfun]
        by_cases hvt : v = t e₀
        · rw [hvt, ite_eq_left rfl, ite_eq_right hne.symm, sub_zero]
          dsimp [c₀, t', h']
          ring
        · by_cases hvh : v = h e₀
          · rw [hvh, ite_eq_right hne, ite_eq_left rfl, zero_sub]
            have hgt := hg.2 (t e₀)
            rw [hBI_con_t, hA_con_t] at hgt
            dsimp [c₀, t', h'] at hgt ⊢
            linear_combination hgt
          · rw [ite_eq_right (Ne.symm hvt), ite_eq_right (Ne.symm hvh), sub_self, zero_add]
            have hgv := hg.2 v
            rw [hBI_con_other hvt hvh, hA_con_other hvt hvh] at hgv
            exact hgv
      · funext e
        simp [e.2]
  rw [← hSnz, ← hSz, ← hSall, hsplit]

private lemma main_ind (k : ℕ) : ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E], Fintype.card E = n →
    ∀ (t h : E → V) (att : Fin k → V),
    ∃ c : Finset (Finset (Fin k)) → ℤ,
      (∀ P : Finset (Finset (Fin k)), c P ≠ (0 : ℤ) → IsPart2 P) ∧
      ∀ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) → (∑ i : Fin k, a i) = (0 : K) →
        (Npole t h att a : ℤ) = ∑ P : Finset (Finset (Fin k)), c P * PartInd P a := by
  intro n
  induction n with
  | zero =>
    intro V E _ _ _ _ hcard t h att
    exact base_case hcard t h k att
  | succ n ih =>
    intro V E _ _ _ _ hcard t h att
    classical
    have hpos : 0 < Fintype.card E := by omega
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hpos
    let E' := { e : E // e ≠ e₀ }
    have hcard' : Fintype.card E' = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    by_cases hloop : t e₀ = h e₀
    · obtain ⟨c_del, hc_del1, hc_del2⟩ :=
        ih V E' hcard' (fun e : E' => t e.1) (fun e : E' => h e.1) att
      refine ⟨fun P => 4 * c_del P, ?_, ?_⟩
      · intro P hP
        apply hc_del1
        intro h0
        apply hP
        simp [h0]
      · intro a ha hsum
        rw [loop_step t h e₀ hloop k att a, Nat.cast_mul, Nat.cast_ofNat, hc_del2 a ha hsum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => by ring
    · let q : V → V := fun v => if v = h e₀ then t e₀ else v
      obtain ⟨c_del, hc_del1, hc_del2⟩ :=
        ih V E' hcard' (fun e : E' => t e.1) (fun e : E' => h e.1) att
      obtain ⟨c_con, hc_con1, hc_con2⟩ :=
        ih V E' hcard' (fun e : E' => q (t e.1)) (fun e : E' => q (h e.1)) (fun i => q (att i))
      refine ⟨fun P => c_con P - c_del P, ?_, ?_⟩
      · intro P hP
        by_cases h1 : c_con P ≠ 0
        · exact hc_con1 P h1
        · push Not at h1
          apply hc_del1 P
          intro h2
          apply hP
          simp [h1, h2]
      · intro a ha hsum
        have hstep := nonloop_step t h e₀ hloop k att a
        have hstepZ : (Npole t h att a : ℤ) +
            (Npole (fun e : E' => t e.1) (fun e : E' => h e.1) att a : ℤ) =
            (Npole (fun e : E' => q (t e.1)) (fun e : E' => q (h e.1))
              (fun i => q (att i)) a : ℤ) := by
          exact_mod_cast hstep
        have heq : (Npole t h att a : ℤ) =
            (Npole (fun e : E' => q (t e.1)) (fun e : E' => q (h e.1))
              (fun i => q (att i)) a : ℤ) -
            (Npole (fun e : E' => t e.1) (fun e : E' => h e.1) att a : ℤ) := by
          linarith
        rw [heq, hc_con2 a ha hsum, hc_del2 a ha hsum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun P _ => by ring

end BoundaryFlowSpanProof

theorem Conjectures.FiveFlow.BoundaryFlowSpan : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (k : ℕ) (att : Fin k → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Npole : (Fin k → K) → ℕ := fun a =>
      ((Finset.univ : Finset (E → K)).filter (fun f : E → K =>
        (∀ e : E, f e ≠ (0 : K)) ∧
        ∀ v : V, BI f v + (∑ i : Fin k, if att i = v then a i else (0 : K)) = (0 : K))).card
    let IsPart2 : Finset (Finset (Fin k)) → Prop := fun P =>
      (∀ B ∈ P, 2 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ i : Fin k, ∃ B ∈ P, i ∈ B)
    let PartInd : Finset (Finset (Fin k)) → (Fin k → K) → ℤ := fun P a =>
      if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
    ∃ c : Finset (Finset (Fin k)) → ℤ,
      (∀ P : Finset (Finset (Fin k)), c P ≠ (0 : ℤ) → IsPart2 P) ∧
      ∀ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) → (∑ i : Fin k, a i) = (0 : K) →
        (Npole a : ℤ) = ∑ P : Finset (Finset (Fin k)), c P * PartInd P a) := by
  classical
  intro V E _ _ _ _ t h k att
  exact BoundaryFlowSpanProof.main_ind k (Fintype.card E) V E rfl t h att
