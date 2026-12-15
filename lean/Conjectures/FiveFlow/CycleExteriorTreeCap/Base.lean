import Mathlib

namespace Conjectures.FiveFlow.CycleExteriorTreeCapProof

abbrev K := ZMod 5

def BI' {V E : Type*} [Fintype E] [DecidableEq V] (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))

def Full' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∃ f : E → K, (∀ v : V, BI' t h f v = 0) ∧ ∀ e : E, f e ≠ 0

def Cut' {V E : Type*} [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))

def Closed' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ S : Finset V, (Cut' t h S).card ≠ 1

def Deg' {V E : Type*} [Fintype E] [DecidableEq V] (t h : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : E => t e = v)).card +
  (Finset.univ.filter (fun e : E => h e = v)).card

def Cubic' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
  ∀ v : V, Deg' t h v = 3

def Circ2' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (g : E → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : E, ((if t e = v then g e else 0) + (if h e = v then g e else 0))) = 0

def HasCycle' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Prop :=
  ∃ g : E → ZMod 2, (∃ e : E, g e ≠ 0) ∧ (∀ e : E, g e ≠ 0 → t e ∈ S ∧ h e ∈ S) ∧ Circ2' t h g

def CycConn' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
  ∀ S : Finset V, HasCycle' t h S → HasCycle' t h (Finset.univ \ S) → r ≤ (Cut' t h S).card

def GirthGe' {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (r : ℕ) (t h : E → V) : Prop :=
  ∀ g : E → ZMod 2, Circ2' t h g → (∃ e : E, g e ≠ 0) →
    r ≤ (Finset.univ.filter (fun e : E => g e ≠ 0)).card

def Npole {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) {k : ℕ} (att : Fin k → V) (a : Fin k → K) : ℕ :=
  (Finset.univ.filter (fun f : E → K =>
    (∀ e : E, f e ≠ 0) ∧
    ∀ v : V, BI' t h f v + (∑ i : Fin k, if att i = v then a i else 0) = 0)).card

def Prev' (k : ℕ) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

def CycleExt' (k : ℕ) (a : Fin k → K) : Prop :=
  ∃ f : Fin k → K, (∀ i : Fin k, f i ≠ 0) ∧ ∀ i : Fin k, f i - f (Prev' k i) + a i = 0

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

lemma mem_cut' {V E : Type*} [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) (e : E) :
    e ∈ Cut' t h S ↔ ¬ (t e ∈ S ↔ h e ∈ S) := by
  simp only [Cut', Finset.mem_filter, Finset.mem_univ, true_and]

lemma cut_compl {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) : Cut' t h (Finset.univ \ S) = Cut' t h S := by
  ext e
  simp only [Cut', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

lemma full_of_equiv {V₁ E₁ V₂ E₂ : Type*}
    [Fintype V₁] [Fintype E₁] [DecidableEq V₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂]
    (t₁ h₁ : E₁ → V₁) (t₂ h₂ : E₂ → V₂)
    (eV : V₁ ≃ V₂) (eE : E₁ ≃ E₂)
    (ht : ∀ e, eV (t₁ e) = t₂ (eE e)) (hh : ∀ e, eV (h₁ e) = h₂ (eE e))
    (hf : Full' t₁ h₁) : Full' t₂ h₂ := by
  rcases hf with ⟨f, hbal, hnz⟩
  refine ⟨fun e => f (eE.symm e), fun v => ?_, fun e => hnz _⟩
  unfold BI'
  have h0 := hbal (eV.symm v)
  unfold BI' at h0
  trans (∑ e : E₁, ((if t₁ e = eV.symm v then f e else (0 : K)) - (if h₁ e = eV.symm v then f e else (0 : K))))
  · refine (Finset.sum_bij (fun (e : E₁) _ => eE e) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eE.injective h) (fun e _ => ⟨eE.symm e, Finset.mem_univ _, by simp⟩)
      fun e _ => ?_).symm
    have hte : t₁ e = eV.symm v ↔ t₂ (eE e) = v := by
      rw [← ht e]; exact ⟨fun h => by rw [h, eV.apply_symm_apply], fun h => eV.injective (by simpa using h)⟩
    have hhe : h₁ e = eV.symm v ↔ h₂ (eE e) = v := by
      rw [← hh e]; exact ⟨fun h => by rw [h, eV.apply_symm_apply], fun h => eV.injective (by simpa using h)⟩
    simp only [hte, hhe, Equiv.symm_apply_apply]
  · exact h0

lemma sum_deg_eq_cut_add_two_internal {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) :
    ∑ v ∈ S, Deg' t h v =
      (Cut' t h S).card + 2 * (Finset.univ.filter (fun e : E => t e ∈ S ∧ h e ∈ S)).card := by
  have hL : ∑ v ∈ S, Deg' t h v =
      ∑ e : E, ((if t e ∈ S then 1 else 0) + (if h e ∈ S then 1 else 0)) := by
    simp only [Deg', Finset.sum_add_distrib]
    have ht : (∑ v ∈ S, (Finset.univ.filter (fun e : E => t e = v)).card) =
        ∑ e : E, if t e ∈ S then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hte : t e ∈ S
      · simp [hte]
      · simp [hte, Finset.sum_eq_zero]
    have hh : (∑ v ∈ S, (Finset.univ.filter (fun e : E => h e = v)).card) =
        ∑ e : E, if h e ∈ S then 1 else 0 := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hhe : h e ∈ S
      · simp [hhe]
      · simp [hhe, Finset.sum_eq_zero]
    rw [ht, hh, ← Finset.sum_add_distrib]
  have hR : (Cut' t h S).card + 2 * (Finset.univ.filter (fun e : E => t e ∈ S ∧ h e ∈ S)).card =
      ∑ e : E, ((if ¬ (t e ∈ S ↔ h e ∈ S) then 1 else 0) +
        2 * (if t e ∈ S ∧ h e ∈ S then 1 else 0)) := by
    simp only [Cut', Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hte : t e ∈ S <;> by_cases hhe : h e ∈ S <;> simp [hte, hhe]

lemma hasCycle_of_le_card_edges {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (S : Finset V) (hSne : S.Nonempty)
    (hle : S.card ≤ (Finset.univ.filter (fun e : E => t e ∈ S ∧ h e ∈ S)).card) :
    HasCycle' t h S := by
  let ES := {e : E // t e ∈ S ∧ h e ∈ S}
  rcases hSne with ⟨v0, hv0⟩
  let V' := {v : ↥S // v.1 ≠ v0}
  let L : (ES → ZMod 2) →ₗ[ZMod 2] (V' → ZMod 2) :=
    { toFun := fun g v => ∑ e : ES,
        ((if t e.1 = v.1.1 then g e else 0) + (if h e.1 = v.1.1 then g e else 0))
      map_add' := fun g1 g2 => by
        ext v; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ht : t e.1 = v.1.1 <;> by_cases hh : h e.1 = v.1.1 <;> simp [ht, hh] <;> ring
      map_smul' := fun c g => by
        ext v; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ht : t e.1 = v.1.1 <;> by_cases hh : h e.1 = v.1.1 <;> simp [ht, hh] <;> ring }
  have hfr_dom : Module.finrank (ZMod 2) (ES → ZMod 2) = Fintype.card ES := Module.finrank_pi (ZMod 2)
  have hfr_cod : Module.finrank (ZMod 2) (V' → ZMod 2) = Fintype.card V' := Module.finrank_pi (ZMod 2)
  have hcard_V' : Fintype.card V' < Fintype.card ES := by
    have hV'_eq : Fintype.card V' = S.card - 1 := by
      have hc1 : Fintype.card {v : ↥S // v = ⟨v0, hv0⟩} = 1 := Fintype.card_unique
      have hV'c : Fintype.card V' = Fintype.card {v : ↥S // v ≠ ⟨v0, hv0⟩} := by
        apply Fintype.card_congr
        exact ⟨fun x => ⟨x.1, fun h => x.2 (congrArg Subtype.val h)⟩,
          fun x => ⟨x.1, fun h => x.2 (Subtype.ext h)⟩, fun _ => rfl, fun _ => rfl⟩
      rw [hV'c, Fintype.card_subtype_compl, hc1, Fintype.card_coe]
    have hES_eq : Fintype.card ES = (Finset.univ.filter (fun e : E => t e ∈ S ∧ h e ∈ S)).card := by
      simp [ES, Fintype.card_subtype]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv0⟩
    omega
  have hne_bot : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by omega)
  obtain ⟨g0, hg0_ker, hg0_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [LinearMap.mem_ker] at hg0_ker
  have hex_e : ∃ e : ES, g0 e ≠ 0 := by
    by_contra hall; push Not at hall; exact hg0_nz (funext hall)
  rcases hex_e with ⟨e0, he0⟩
  let g : E → ZMod 2 := fun e => if he : t e ∈ S ∧ h e ∈ S then g0 ⟨e, he⟩ else 0
  refine ⟨g, ⟨e0.1, by simp [g, e0.2, he0]⟩, fun e he => ?_, fun v => ?_⟩
  · by_contra hne; simp [g, hne] at he
  have hother_inS : ∀ w ∈ S, w ≠ v0 →
      (∑ e : E, ((if t e = w then g e else 0) + (if h e = w then g e else 0))) = 0 := by
    intro w hwS hwv0
    have hL := congrFun hg0_ker ⟨⟨w, hwS⟩, hwv0⟩
    dsimp only [L] at hL
    have hg_eq : (∑ e : E, ((if t e = w then g e else 0) + (if h e = w then g e else 0))) =
        ∑ e : ES, ((if t e.1 = w then g0 e else 0) + (if h e.1 = w then g0 e else 0)) := by
      change (∑ e ∈ (Finset.univ : Finset E), _) = _
      rw [← Finset.sum_subset
        (f := fun e : E => (if t e = w then g e else 0) + (if h e = w then g e else 0))
        (Finset.subset_univ (Finset.univ.filter fun e : E => t e ∈ S ∧ h e ∈ S))
        fun e _ he => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he; simp [g, he]]
      refine Finset.sum_bij (fun (e : E) he => (⟨e, (Finset.mem_filter.mp he).2⟩ : ES))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => congrArg Subtype.val heq)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, Subtype.ext rfl⟩)
        (fun e he => by
          have hmem : t e ∈ S ∧ h e ∈ S := (Finset.mem_filter.mp he).2
          dsimp only [g]; rw [dif_pos hmem])
    exact hg_eq.trans hL
  · by_cases hvS : v ∈ S
    · by_cases hvv0 : v = v0
      · subst hvv0
        have hsum_all : (∑ w : V, ∑ e : E,
            ((if t e = w then g e else 0) + (if h e = w then g e else 0))) = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun e _ => ?_
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rcases zmod2_eq_zero_or_one (g e) with hg | hg <;> simp [hg] <;> decide
        have hother_v : ∀ w : V, w ≠ v →
            (∑ e : E, ((if t e = w then g e else 0) + (if h e = w then g e else 0))) = 0 := by
          intro w hwv
          by_cases hwS : w ∈ S
          · exact hother_inS w hwS hwv
          · refine Finset.sum_eq_zero fun e _ => ?_
            dsimp only [g]
            by_cases he : t e ∈ S ∧ h e ∈ S
            · have htne : t e ≠ w := fun ht => hwS (ht ▸ he.1)
              have hhne : h e ≠ w := fun hh => hwS (hh ▸ he.2)
              simp [he, htne, hhne]
            · simp [he]
        rw [Finset.sum_eq_single v (fun w _ hw => hother_v w hw) (by simp)] at hsum_all
        exact hsum_all
      · exact hother_inS v hvS hvv0
    · refine Finset.sum_eq_zero fun e _ => ?_
      dsimp only [g]
      by_cases he : t e ∈ S ∧ h e ∈ S
      · have htne : t e ≠ v := fun ht => hvS (ht ▸ he.1)
        have hhne : h e ≠ v := fun hh => hvS (hh ▸ he.2)
        simp [he, htne, hhne]
      · simp [he]

lemma no_loop_of_girth {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) {k : ℕ} (hk : 2 ≤ k) (hgirth : GirthGe' k t h) :
    ∀ e : E, t e ≠ h e := by
  intro e heq
  let g : E → ZMod 2 := fun e' => if e' = e then 1 else 0
  have hcirc : Circ2' t h g := fun v => by
    have h1 : ∀ e' ≠ e, ((if t e' = v then g e' else 0) + (if h e' = v then g e' else 0)) = 0 := by
      intro e' hne; simp [g, hne]
    rw [Finset.sum_eq_single e (fun e' _ hne => h1 e' hne) (by simp)]
    by_cases hv : h e = v <;> simp [g, heq, hv]; decide
  have hge := hgirth g hcirc ⟨e, by simp [g]⟩
  have hsub : (Finset.univ.filter fun e' : E => g e' ≠ 0) ⊆ {e} := by
    intro e' he'; simp only [Finset.mem_filter, g] at he'
    by_cases heq' : e' = e <;> simp [heq'] at he' ⊢
  have hcard1 := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hcard1
  omega

lemma no_parallel_of_girth {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) {k : ℕ} (hk : 3 ≤ k) (hgirth : GirthGe' k t h) :
    ∀ e1 e2 : E, e1 ≠ e2 → ¬ ((t e1 = t e2 ∧ h e1 = h e2) ∨ (t e1 = h e2 ∧ h e1 = t e2)) := by
  intro e1 e2 he12 hpar
  let g : E → ZMod 2 := fun e => if e = e1 ∨ e = e2 then 1 else 0
  have hcirc : Circ2' t h g := fun v => by
    have hsub : (Finset.univ.filter fun e : E => e = e1 ∨ e = e2) = {e1, e2} := by
      ext e; simp
    rw [← Finset.sum_subset (f := fun e : E => (if t e = v then g e else 0) + (if h e = v then g e else 0))
      (Finset.subset_univ {e1, e2}) fun e _ he => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he; simp [g, he.1, he.2]]
    rw [Finset.sum_pair he12]
    have hg1 : g e1 = 1 := by simp [g]
    have hg2 : g e2 = 1 := by simp [g]
    rw [hg1, hg2]
    rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rw [ht, hh] <;>
      by_cases h1 : t e2 = v <;> by_cases h2 : h e2 = v <;> simp [h1, h2] <;> decide
  have hge := hgirth g hcirc ⟨e1, by simp [g]⟩
  have hsub : (Finset.univ.filter fun e : E => g e ≠ 0) ⊆ {e1, e2} := by
    intro e he; simp only [Finset.mem_filter, g] at he
    by_cases h1 : e = e1 <;> by_cases h2 : e = e2 <;> simp [h1, h2] at he ⊢
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_pair he12] at hcard2
  omega

end Conjectures.FiveFlow.CycleExteriorTreeCapProof
