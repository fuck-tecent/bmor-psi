import Conjectures.MathEncyclopedia.BerkovichOuterOrder.CentralizerBase

/-!
# Section 3 (Part 2): Free Action and Centralizer Structure

Original formalization of Propositions 3.2 (`free`) and 3.4 (`structure`)
of M. Yaşır Kızmaz, *Berkovich's conjecture on noninner automorphisms of order p*
(arXiv:2611.29482).
-/

namespace BerkovichOuterOrder

open scoped BigOperators
open scoped Pointwise

namespace MaxElemAbelian

variable {p : ℕ} {P : Type} [Group P] (S : MaxElemAbelian p P)

/-! ### Proposition 3.2 (`free`) -/

/-- Normalized section `P/E → P` sending `1 ↦ 1`. -/
noncomputable def extSec (q : P ⧸ S.E) : P :=
  letI := Classical.decEq (P ⧸ S.E)
  if q = 1 then 1 else qOut S.E q

lemma extSec_one : S.extSec 1 = 1 := by simp [extSec]

lemma extSec_mk (q : P ⧸ S.E) : (S.extSec q : P ⧸ S.E) = q := by
  unfold extSec
  split_ifs with hq
  · rw [hq]; rfl
  · exact qOut_mk S.E q

/-- Extract a normalized 2-cocycle from the extension `E → P → P/E`. -/
noncomputable def extCocycle [Fact p.Prime] :
    (P ⧸ S.E) → (P ⧸ S.E) → EMod S :=
  fun g h => S.toE ⟨(S.extSec (g * h))⁻¹ * (S.extSec g * S.extSec h), by
    have hq : (S.extSec (g * h) : P ⧸ S.E) = ((S.extSec g * S.extSec h : P) : P ⧸ S.E) := by
      rw [QuotientGroup.mk_mul, S.extSec_mk, S.extSec_mk, S.extSec_mk]
    exact QuotientGroup.eq.mp hq⟩

lemma extCocycle_isTwoCocycle [Fact p.Prime] :
    IsTwoCocycle S.conjRep S.extCocycle := by
  refine ⟨fun g => ?_, fun g => ?_, fun g h k => ?_⟩
  · change S.toE ⟨(S.extSec (1 * g))⁻¹ * (S.extSec 1 * S.extSec g), _⟩ = 0
    rw [← S.toE_one]; apply congrArg S.toE; ext
    simp [S.extSec_one]
  · change S.toE ⟨(S.extSec (g * 1))⁻¹ * (S.extSec g * S.extSec 1), _⟩ = 0
    rw [← S.toE_one]; apply congrArg S.toE; ext
    simp [S.extSec_one]
  · have hact : S.conjRep.act k (S.extCocycle g h) =
        S.toE ⟨(S.extSec k)⁻¹ * ((S.extSec (g * h))⁻¹ * (S.extSec g * S.extSec h)) * S.extSec k, by
          have hmem : (S.extSec (g * h))⁻¹ * (S.extSec g * S.extSec h) ∈ S.E :=
            (S.ofE (S.extCocycle g h)).2
          have := S.hnorm.conj_mem _ hmem (S.extSec k)⁻¹
          simpa [mul_assoc] using this⟩ := by
      conv_lhs => rw [← S.extSec_mk k]
      rw [S.conjRep_act_mk]; rfl
    rw [add_comm (S.conjRep.act k _), hact]
    change S.toE _ + S.toE _ = S.toE _ + S.toE _
    rw [← S.toE_mul, ← S.toE_mul]
    congr 1; ext
    simp only [Subgroup.coe_mul]
    group

/-- If `S.extCocycle` is a coboundary on `P/E` (via `ψ`), then `P` splits over `E`! -/
lemma split_of_extCocycle_coboundary [Fact p.Prime]
    {ψ : (P ⧸ S.E) → EMod S}
    (hψ : ∀ g h : P ⧸ S.E, S.extCocycle g h = S.conjRep.act h (ψ g) + ψ h - ψ (g * h)) :
    ∃ σ : (P ⧸ S.E) →* P, ∀ q : P ⧸ S.E, (σ q : P ⧸ S.E) = q := by
  have hψ1 : ψ 1 = 0 := by
    have h := hψ 1 1
    have hc1 : S.extCocycle 1 1 = 0 := S.extCocycle_isTwoCocycle.1 1
    rw [hc1, mul_one, RightRep.act_one_apply, add_sub_cancel_right] at h
    exact h.symm
  let σ : (P ⧸ S.E) →* P :=
    { toFun := fun q => S.extSec q * (S.ofE (ψ q)).1⁻¹
      map_one' := by
        rw [S.extSec_one, hψ1, ofE_zero, Subgroup.coe_one, inv_one, mul_one]
      map_mul' := fun g h => by
        have hact : S.conjRep.act h (ψ g) =
            S.toE ⟨(S.extSec h)⁻¹ * (S.ofE (ψ g)).1 * S.extSec h, by
              have := S.hnorm.conj_mem _ (S.ofE (ψ g)).2 (S.extSec h)⁻¹
              simpa [mul_assoc] using this⟩ := by
          conv_lhs => rw [← S.extSec_mk h]
          rw [S.conjRep_act_mk]
        have h1 : S.extCocycle g h + (-(S.conjRep.act h (ψ g)) + -(ψ h)) = -(ψ (g * h)) := by
          rw [hψ g h]; abel
        rw [hact] at h1
        have h2 := congrArg (fun u => (S.ofE u).1) h1
        simp only [ofE_add, ofE_neg, ofE_toE, Subgroup.coe_mul, Subgroup.coe_inv] at h2
        change (S.extSec (g * h))⁻¹ * (S.extSec g * S.extSec h) *
            (((S.extSec h)⁻¹ * (S.ofE (ψ g)).1 * S.extSec h)⁻¹ * (S.ofE (ψ h)).1⁻¹) =
            (S.ofE (ψ (g * h))).1⁻¹ at h2
        calc S.extSec (g * h) * (S.ofE (ψ (g * h))).1⁻¹
            = S.extSec (g * h) * ((S.extSec (g * h))⁻¹ * (S.extSec g * S.extSec h) *
                (((S.extSec h)⁻¹ * (S.ofE (ψ g)).1 * S.extSec h)⁻¹ * (S.ofE (ψ h)).1⁻¹)) := by
              rw [← h2]
          _ = (S.extSec g * (S.ofE (ψ g)).1⁻¹) * (S.extSec h * (S.ofE (ψ h)).1⁻¹) := by group }
  exact ⟨σ, fun q => by
    change ((S.extSec q * (S.ofE (ψ q)).1⁻¹ : P) : P ⧸ S.E) = q
    rw [QuotientGroup.mk_mul, S.extSec_mk,
      (QuotientGroup.eq_one_iff _).mpr (S.E.inv_mem (S.ofE _).2), mul_one]⟩

/-- Proposition 3.2: Saturation with `Y = E ⊔ Z` (in particular, saturation with `D = E`)
    gives `h_G(E) = 0`, `D = E`, `P` splits over `E`, `V ≤ [E, P]`, and any linear `s : E → V`
    vanishing on `[E, P]` lifts to a homomorphism `χ : P → V` with `g ↦ g * χ(g)` an automorphism
    restricting to `1 + s` on `E` and inducing id on `P/[E, P]`. -/
lemma prop_free [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (hsat : S.IsSaturated) (hYEZ : S.Y = S.E ⊔ S.Z) :
    hVal S.conjRep = 0 ∧
    S.D = S.E ∧
    (∃ σ : (P ⧸ S.E) →* P, ∀ q : P ⧸ S.E, (σ q : P ⧸ S.E) = q) ∧
    (S.E < ⊤ → S.conjRep.fixed ≤ S.conjRep.commSub) ∧
    (∀ s : EMod S →ₗ[ZMod p] EMod S,
      (∀ x, s x ∈ S.conjRep.fixed) →
      (∀ x ∈ S.conjRep.commSub, s x = 0) →
      (∀ x, s (s x) = 0) →
      ∃ χ : P →* P, (∀ g : P, χ g ∈ S.V) ∧
        (∀ e : S.E, χ e.1 = (S.ofE (s (S.toE e))).1) ∧
        ∃ α : MulAut P, ∀ g : P, α g = g * χ g) := by
  have hp : p.Prime := Fact.out
  have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
  have hcard := S.isSaturated_iff_card.mp hsat
  rw [hYEZ] at hcard
  have hpow1 : p ^ hVal S.conjRep = 1 := by
    have hpos : 0 < Nat.card (S.E ⊔ S.Z : Subgroup P) := Nat.card_pos
    have : p ^ hVal S.conjRep * Nat.card (S.E ⊔ S.Z : Subgroup P) =
        1 * Nat.card (S.E ⊔ S.Z : Subgroup P) := by rw [one_mul]; exact hcard
    exact mul_right_cancel₀ hpos.ne' this
  have hh0 : hVal S.conjRep = 0 := by
    by_contra hne
    have : p ≤ p ^ hVal S.conjRep := le_self_pow₀ hp.one_lt.le hne
    have := hp.one_lt
    omega
  obtain ⟨eFree⟩ := (hVal_eq_zero_iff_free hG_p S.conjRep).mp hh0
  have hDE : S.D = S.E := by
    apply le_antisymm _ S.E_le_D
    intro d hd
    by_cases hntE : Nontrivial (EMod S)
    · obtain ⟨v, hv0, hvfix⟩ := RightRep.exists_ne_zero_fixed hG_p S.conjRep
      let f : (P ⧸ S.E) → S.conjRep.fixed :=
        letI := Classical.decEq (P ⧸ S.E)
        fun x => if x = 1 then ⟨v, hvfix⟩ else 0
      let m : EMod S := eFree.equiv.symm f
      have hact : S.conjRep.act (d : P ⧸ S.E) m = m := by
        rw [S.conjRep_act_mk]
        apply congrArg S.toE; ext
        have hc : (S.ofE m).1 * d = d * (S.ofE m).1 := hd (S.ofE m).1 (S.ofE m).2
        calc d⁻¹ * (S.ofE m).1 * d = d⁻¹ * (d * (S.ofE m).1) := by rw [mul_assoc, hc]
          _ = (S.ofE m).1 := by group
      have h1 := congrArg (fun u => (eFree.equiv u) 1) hact
      rw [eFree.map_act, eFree.equiv.apply_symm_apply] at h1
      change f ((d : P ⧸ S.E) * 1) = f 1 at h1
      rw [mul_one] at h1
      by_contra hdE
      have hdq : (d : P ⧸ S.E) ≠ 1 := fun h => hdE ((QuotientGroup.eq_one_iff d).mp h)
      simp only [f, hdq, ↓reduceIte] at h1
      exact hv0 (congrArg Subtype.val h1.symm)
    · rw [not_nontrivial_iff_subsingleton] at hntE
      have hEbot : S.E = ⊥ := by
        rw [eq_bot_iff]; intro e he
        have : S.toE ⟨e, he⟩ = S.toE 1 := Subsingleton.elim _ _
        exact congrArg (fun u => (S.ofE u).1) this
      by_contra hdE
      have hntP : Nontrivial P := ⟨⟨d, 1, fun h => hdE (h ▸ S.E.one_mem)⟩⟩
      obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
      have hzE : z ∈ S.E := S.mem_E_of_mem_center_pow_eq_one hzZ (hzord ▸ pow_orderOf_eq_one z)
      rw [hEbot, Subgroup.mem_bot] at hzE
      rw [hzE, orderOf_one] at hzord
      exact hp.ne_one hzord.symm
  obtain ⟨ψ, hψ⟩ := split_cocycle_of_hVal_zero hG_p S.conjRep hh0 S.extCocycle S.extCocycle_isTwoCocycle
  obtain ⟨σ, hσ⟩ := S.split_of_extCocycle_coboundary hψ
  have hVW : S.E < ⊤ → S.conjRep.fixed ≤ S.conjRep.commSub := by
    intro hElt v hv
    have : Fintype (P ⧸ S.E) := Fintype.ofFinite _
    have : DecidableEq (P ⧸ S.E) := Classical.decEq _
    have hG_nt : Nontrivial (P ⧸ S.E) := by
      obtain ⟨x, hx⟩ : ∃ x : P, x ∉ S.E := by
        by_contra hall; push_neg at hall
        exact hElt.ne (eq_top_iff.mpr fun x _ => hall x)
      exact ⟨⟨(x : P ⧸ S.E), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
    have hp_dvd_G : p ∣ Fintype.card (P ⧸ S.E) := by
      obtain ⟨k, hk⟩ := hG_p.exists_card_eq
      have hk0 : k ≠ 0 := by
        intro h0; rw [h0, pow_zero, Nat.card_eq_fintype_card] at hk
        exact not_subsingleton (P ⧸ S.E) (Fintype.card_le_one_iff_subsingleton.mp hk.le)
      rw [← Nat.card_eq_fintype_card, hk]
      exact dvd_pow_self p hk0
    let f1 : (P ⧸ S.E) → S.conjRep.fixed := fun x => if x = 1 then ⟨v, hv⟩ else 0
    have hev : eFree.equiv v = fun _ => (eFree.equiv v) 1 := by
      ext g
      have hact := eFree.map_act g v
      rw [hv g] at hact
      have h1 := congrFun hact 1
      simpa [freeRep] using h1.symm
    let w : S.conjRep.fixed := (eFree.equiv v) 1
    let fw : (P ⧸ S.E) → S.conjRep.fixed := fun x => if x = 1 then w else 0
    have hsum : ∑ g : P ⧸ S.E, ((freeRep p (P ⧸ S.E) S.conjRep.fixed).act g fw - fw) =
        eFree.equiv v := by
      ext x
      rw [hev]
      simp only [Finset.sum_apply, Pi.sub_apply, freeRep, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
      have h1 : ∑ g : P ⧸ S.E, fw (g * x) = w := by
        have hsing : ∀ g : P ⧸ S.E, fw (g * x) = if g = x⁻¹ then w else 0 := by
          intro g; simp only [fw]
          by_cases hg : g = x⁻¹
          · subst hg; simp
          · have hne : g * x ≠ 1 := fun h => hg (eq_inv_of_mul_eq_one_left h)
            simp [hg, hne]
        simp [hsing]
      have h2 : Fintype.card (P ⧸ S.E) • fw x = 0 := by
        obtain ⟨t, ht⟩ := hp_dvd_G
        rw [ht, mul_nsmul]
        have hp0 : p • fw x = 0 := by
          ext; exact Subtype.ext (S.hexp _ (S.ofE (fw x).1).2)
        rw [hp0, smul_zero]
      rw [h1, h2, sub_zero]
    -- Apply eFree.equiv.symm to hsum!
    have hv_eq : v = ∑ g : P ⧸ S.E, (S.conjRep.act g (eFree.equiv.symm fw) - eFree.equiv.symm fw) := by
      apply eFree.equiv.injective
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_sub, eFree.map_act, eFree.equiv.apply_symm_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.subset_span ⟨eFree.equiv.symm fw, g, rfl⟩
  -- Lift s : E → V vanishing on W to χ : P →* V trivial on σ(G)
  have hlift : ∀ s : EMod S →ₗ[ZMod p] EMod S,
      (∀ x, s x ∈ S.conjRep.fixed) →
      (∀ x ∈ S.conjRep.commSub, s x = 0) →
      (∀ x, s (s x) = 0) →
      ∃ χ : P →* P, (∀ g : P, χ g ∈ S.V) ∧
        (∀ e : S.E, χ e.1 = (S.ofE (s (S.toE e))).1) ∧
        ∃ α : MulAut P, ∀ g : P, α g = g * χ g := by
    intro s hsV hsW hs2
    -- Every g ∈ P decomposes uniquely as σ(gE) * e_g with e_g = (σ(gE))⁻¹ * g ∈ E!
    have heg_mem : ∀ g : P, (σ (g : P ⧸ S.E))⁻¹ * g ∈ S.E := by
      intro g
      exact QuotientGroup.eq.mp (hσ (g : P ⧸ S.E))
    have hs_inv : ∀ (g : P) (x : EMod S), s (S.conjRep.act (g : P ⧸ S.E) x) = s x := by
      intro g x
      have hsub : S.conjRep.act (g : P ⧸ S.E) x - x ∈ S.conjRep.commSub :=
        Submodule.subset_span ⟨x, (g : P ⧸ S.E), rfl⟩
      have h0 := hsW _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let χ : P →* P :=
      { toFun := fun g => (S.ofE (s (S.toE ⟨(σ (g : P ⧸ S.E))⁻¹ * g, heg_mem g⟩))).1
        map_one' := by
          have h1 : (⟨(σ (1 : P ⧸ S.E))⁻¹ * 1, heg_mem 1⟩ : S.E) = 1 := by ext; simp
          change (S.ofE (s (S.toE ⟨(σ (1 : P ⧸ S.E))⁻¹ * 1, heg_mem 1⟩))).1 = 1
          rw [h1]; simp
        map_mul' := fun g₁ g₂ => by
          have hdecomp : (⟨(σ ((g₁ * g₂ : P) : P ⧸ S.E))⁻¹ * (g₁ * g₂), heg_mem (g₁ * g₂)⟩ : S.E) =
              S.ofE (S.conjRep.act (σ (g₂ : P ⧸ S.E) : P ⧸ S.E)
                (S.toE ⟨(σ (g₁ : P ⧸ S.E))⁻¹ * g₁, heg_mem g₁⟩) +
                S.toE ⟨(σ (g₂ : P ⧸ S.E))⁻¹ * g₂, heg_mem g₂⟩) := by
            rw [S.conjRep_act_mk]
            ext; simp only [ofE_add, Subgroup.coe_mul, ofE_toE, QuotientGroup.mk_mul, map_mul]
            group
          change (S.ofE (s (S.toE ⟨(σ ((g₁ * g₂ : P) : P ⧸ S.E))⁻¹ * (g₁ * g₂), heg_mem (g₁ * g₂)⟩))).1 = _
          rw [hdecomp, S.toE_ofE, map_add, hs_inv, ofE_add]
          rfl }
    have hχV : ∀ g : P, χ g ∈ S.V := fun g =>
      ⟨(S.mem_fixed_conjRep_iff _).mp (hsV _), (S.ofE _).2⟩
    have hχE : ∀ e : S.E, χ e.1 = (S.ofE (s (S.toE e))).1 := by
      intro e
      have he1 : (e.1 : P ⧸ S.E) = 1 := (QuotientGroup.eq_one_iff e.1).mpr e.2
      have h1 : (⟨(σ (e.1 : P ⧸ S.E))⁻¹ * e.1, heg_mem e.1⟩ : S.E) = e := by
        ext; simp [he1]
      change (S.ofE (s (S.toE ⟨(σ (e.1 : P ⧸ S.E))⁻¹ * e.1, heg_mem e.1⟩))).1 = _
      rw [h1]
    have hχχ : ∀ g : P, χ (χ g) = 1 := by
      intro g
      have hmem := (hχV g).2
      have h1 := hχE ⟨χ g, hmem⟩
      have h3 : (⟨χ g, hmem⟩ : S.E) = S.ofE (s (S.toE ⟨(σ (g : P ⧸ S.E))⁻¹ * g, heg_mem g⟩)) :=
        Subtype.ext rfl
      rw [h1, h3, S.toE_ofE, hs2, ofE_zero, Subgroup.coe_one]
    have hα_mul : ∀ a b : P, (a * χ a) * (b * χ b) = (a * b) * χ (a * b) := by
      intro a b
      have hca : b * χ a = χ a * b := Subgroup.mem_center_iff.mp (hχV a).1 b
      rw [map_mul]
      calc (a * χ a) * (b * χ b) = a * (χ a * b) * χ b := by group
        _ = a * (b * χ a) * χ b := by rw [← hca]
        _ = (a * b) * (χ a * χ b) := by group
    let α : MulAut P :=
      { toFun := fun g => g * χ g
        invFun := fun g => g * (χ g)⁻¹
        left_inv := fun g => by
          change (g * χ g) * (χ (g * χ g))⁻¹ = g
          rw [map_mul, hχχ g, mul_one]; group
        right_inv := fun g => by
          change (g * (χ g)⁻¹) * χ (g * (χ g)⁻¹) = g
          rw [map_mul, map_inv, hχχ g, inv_one, mul_one]; group
        map_mul' := fun a b => (hα_mul a b).symm }
    exact ⟨χ, hχV, hχE, α, fun _ => rfl⟩
  exact ⟨hh0, hDE, ⟨σ, hσ⟩, hVW, hlift⟩

lemma prop_free_of_D_eq_E [Fact p.Prime] [Finite P]
    (_hP : IsPGroup p P) (_hsat : S.IsSaturated) (hDE : S.D = S.E) :
    S.Y = S.E ⊔ S.Z := by
  apply le_antisymm
  · intro y hy; exact Subgroup.mem_sup_left (hDE ▸ hy.1)
  · exact sup_le S.E_le_Y S.Z_le_Y

/-! ### Proposition 3.4 (`structure`) -/

/-- Proposition 3.4: Saturated `E`, `D > E`, `b_G(E) ≤ 0`. -/
lemma prop_structure [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) (hsat : S.IsSaturated)
    (hD_gt : S.E < S.D) (hb_le : bVal S.conjRep ≤ 0) :
    let Ssub : Subgroup (P ⧸ S.E) := S.D.map (QuotientGroup.mk' S.E)
    IsCyclic Ssub ∧
    (∀ a ∈ S.D, ∀ b ∈ S.D, a * b = b * a) ∧
    bVal S.conjRep = 0 ∧
    (∀ z ∈ S.Z, ∃ y ∈ S.Y, y ^ p = z) ∧
    IsCyclic S.Z ∧
    Module.finrank (ZMod p) S.conjRep.fixed = 1 ∧
    ¬ IsCyclic (P ⧸ S.E) ∧
    (∃ U : Subgroup (P ⧸ S.E), U ≤ Ssub ∧ U ≤ Subgroup.center (P ⧸ S.E) ∧
      Nat.card U = p ∧ bVal (S.conjRep.restrict U) = 0 ∧
      U.comap (QuotientGroup.mk' S.E) ≤ S.Y ∧
      (∀ a ∈ U.comap (QuotientGroup.mk' S.E), a ^ p ∈ S.V) ∧
      (∀ x : P ⧸ S.E, orderOf x = p → x ∉ Ssub →
        hVal (S.conjRep.restrict (Subgroup.zpowers x)) = 0)) := by
  classical
  have hp : p.Prime := Fact.out
  have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
  let Ssub : Subgroup (P ⧸ S.E) := S.D.map (QuotientGroup.mk' S.E)
  have hSsub_p : IsPGroup p Ssub := hG_p.to_subgroup Ssub
  have hSsub_nt : Nontrivial Ssub := by
    obtain ⟨d, hdD, hdE⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hD_gt)
    refine ⟨⟨⟨(d : P ⧸ S.E), ⟨d, hdD, rfl⟩⟩, 1, fun h => hdE ((QuotientGroup.eq_one_iff d).mp (congrArg Subtype.val h))⟩⟩
  -- Ssub acts trivially on EMod S!
  have hSsub_triv : S.conjRep.restrict Ssub = RightRep.trivial p Ssub (EMod S) := by
    have hact : ∀ s : Ssub, (S.conjRep.restrict Ssub).act s = LinearMap.id := by
      rintro ⟨q, ⟨d, hdD, rfl⟩⟩
      ext x
      change S.conjRep.act (d : P ⧸ S.E) x = x
      rw [S.conjRep_act_mk]
      apply congrArg S.toE; ext
      have hc : (S.ofE x).1 * d = d * (S.ofE x).1 := hdD (S.ofE x).1 (S.ofE x).2
      calc d⁻¹ * (S.ofE x).1 * d = d⁻¹ * (d * (S.ofE x).1) := by rw [mul_assoc, hc]
        _ = (S.ofE x).1 := by group
    cases h : S.conjRep.restrict Ssub with
    | mk act h1 hm =>
      have : act = fun _ => LinearMap.id := funext fun s => by
        have := hact s; rw [h] at this; exact this
      subst this; rfl
  -- Note E is nontrivial since P is nontrivial (as E < D ≤ P)!
  have hE_nt : Nontrivial (EMod S) := by
    have hP_nt : Nontrivial P := by
      obtain ⟨d, _, hdE⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hD_gt)
      exact ⟨⟨d, 1, fun h => hdE (h ▸ S.E.one_mem)⟩⟩
    obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
    have hzE : z ∈ S.E := S.mem_E_of_mem_center_pow_eq_one hzZ (hzord ▸ pow_orderOf_eq_one z)
    exact ⟨⟨S.toE ⟨z, hzE⟩, 0, fun h => by
      have hz1 : z = 1 := congrArg (fun u => (S.ofE u).1) h
      rw [hz1, orderOf_one] at hzord; exact hp.ne_one hzord.symm⟩⟩
  have hdimE_pos : 0 < Module.finrank (ZMod p) (EMod S) := Module.finrank_pos
  -- Step 1: 0 ≤ (d(Ssub) - 1) * dim E = b_Ssub(E) ≤ [G:Ssub] * b_G(E) ≤ 0
  have hb_Ssub : bVal (S.conjRep.restrict Ssub) =
      ((dRank p Ssub : ℤ) - 1) * (Module.finrank (ZMod p) (EMod S) : ℤ) := by
    rw [hSsub_triv]; exact bVal_trivial
  have hd_ge1 : 1 ≤ dRank p Ssub := one_le_dRank_of_nontrivial hSsub_p
  have hbd := restriction_bound hG_p S.conjRep Ssub
  rw [hb_Ssub] at hbd
  have hidx_pos : (0 : ℤ) < (Nat.card ((P ⧸ S.E) ⧸ Ssub) : ℤ) := by
    exact_mod_cast (Nat.card_pos (α := (P ⧸ S.E) ⧸ Ssub))
  have hb0 : bVal S.conjRep = 0 := by nlinarith
  have hd_eq1 : dRank p Ssub = 1 := by
    have : ((dRank p Ssub : ℤ) - 1) * (Module.finrank (ZMod p) (EMod S) : ℤ) ≤ 0 := by
      rw [hb0, mul_zero] at hbd; exact hbd
    have : (dRank p Ssub : ℤ) ≤ 1 := by nlinarith
    omega
  have hSsub_cyc : IsCyclic Ssub := isCyclic_of_dRank_le_one hSsub_p (by omega)
  -- Step 2: D is abelian (D/E = Ssub is cyclic and E ≤ Z(D))
  have hD_ab : ∀ a ∈ S.D, ∀ b ∈ S.D, a * b = b * a := by
    obtain ⟨⟨g0, hg0⟩, hgen⟩ := hSsub_cyc
    rcases hg0 with ⟨d0, hd0D, rfl⟩
    have hD_rep : ∀ a ∈ S.D, ∃ k : ℤ, ∃ e ∈ S.E, a = d0 ^ k * e := by
      intro a haD
      obtain ⟨k, hk⟩ := hgen ⟨(a : P ⧸ S.E), ⟨a, haD, rfl⟩⟩
      have hq : ((d0 ^ k : P) : P ⧸ S.E) = (a : P ⧸ S.E) := by
        have := congrArg Subtype.val hk
        simpa [QuotientGroup.mk_zpow] using this
      have he : (d0 ^ k)⁻¹ * a ∈ S.E := QuotientGroup.eq.mp hq
      exact ⟨k, (d0 ^ k)⁻¹ * a, he, by group⟩
    intro a ha b hb
    rcases hD_rep a ha with ⟨k₁, e₁, he₁, rfl⟩
    rcases hD_rep b hb with ⟨k₂, e₂, he₂, rfl⟩
    have hc1 : ∀ e ∈ S.E, e * d0 ^ k₁ = d0 ^ k₁ * e := fun e he =>
      Commute.zpow_right (hd0D e he) k₁
    have hc2 : ∀ e ∈ S.E, e * d0 ^ k₂ = d0 ^ k₂ * e := fun e he =>
      Commute.zpow_right (hd0D e he) k₂
    calc (d0 ^ k₁ * e₁) * (d0 ^ k₂ * e₂) = d0 ^ k₁ * (e₁ * d0 ^ k₂) * e₂ := by group
      _ = d0 ^ k₁ * (d0 ^ k₂ * e₁) * e₂ := by rw [hc2 e₁ he₁]
      _ = (d0 ^ k₁ * d0 ^ k₂) * (e₁ * e₂) := by group
      _ = (d0 ^ k₂ * d0 ^ k₁) * (e₂ * e₁) := by
          rw [← zpow_add, add_comm, zpow_add, S.hcomm e₁ he₁ e₂ he₂]
      _ = d0 ^ k₂ * (d0 ^ k₁ * e₂) * e₁ := by group
      _ = d0 ^ k₂ * (e₂ * d0 ^ k₁) * e₁ := by rw [← hc1 e₂ he₂]
      _ = (d0 ^ k₂ * e₂) * (d0 ^ k₁ * e₁) := by group
  -- Step 3: Since D is abelian, Y ≤ D is abelian, so pow_hom_on_Y applies for ALL primes p!
  obtain ⟨fY, hfY_val, hfY_ker, hfY_sat⟩ := S.pow_hom_on_Y (Or.inr fun a ha b hb => hD_ab a ha.1 b hb.1)
  have hfY_surj : Function.Surjective fY := (hfY_sat hsat).2.mp hb0
  have hYpZ : ∀ z ∈ S.Z, ∃ y ∈ S.Y, y ^ p = z := fun z hz => by
    obtain ⟨⟨y, hy⟩, hyz⟩ := hfY_surj ⟨z, hz⟩
    exact ⟨y, hy, (hfY_val ⟨y, hy⟩).symm.trans (congrArg Subtype.val hyz)⟩
  have hZ_cyc : IsCyclic S.Z := by
    let incl : S.Y →* Ssub :=
      { toFun := fun y => ⟨(y.1 : P ⧸ S.E), ⟨y.1, y.2.1, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have : IsCyclic Ssub := hSsub_cyc
    have hincl_cyc : IsCyclic incl.range := inferInstance
    obtain ⟨⟨q0, ⟨y0, rfl⟩⟩, hgenY⟩ := hincl_cyc
    refine ⟨⟨fY y0, fun z => ?_⟩⟩
    obtain ⟨y, rfl⟩ := hfY_surj z
    obtain ⟨k, hk⟩ := hgenY ⟨incl y, ⟨y, rfl⟩⟩
    have hq : ((y0.1 ^ k : P) : P ⧸ S.E) = (y.1 : P ⧸ S.E) := by
      have h1 := congrArg (fun u : incl.range => u.1.1) hk
      change ((y0 ^ k : S.Y).1 : P ⧸ S.E) = (y.1 : P ⧸ S.E) at h1
      simpa using h1
    have he : (y0 ^ k)⁻¹ * y ∈ fY.ker := by
      rw [MonoidHom.mem_ker, hfY_ker]
      exact QuotientGroup.eq.mp hq
    refine ⟨k, ?_⟩
    change (fY y0) ^ k = fY y
    rw [← map_zpow]
    have h1 : fY ((y0 ^ k)⁻¹ * y) = 1 := he
    rw [map_mul, map_inv] at h1
    exact eq_of_inv_mul_eq_one h1
  have hdimV1 : Module.finrank (ZMod p) S.conjRep.fixed = 1 := by
    have hP_nt : Nontrivial P := by
      obtain ⟨d, _, hdE⟩ := SetLike.not_le_iff_exists.mp (not_le_of_gt hD_gt)
      exact ⟨⟨d, 1, fun h => hdE (h ▸ S.E.one_mem)⟩⟩
    have hV_nt : Nontrivial S.conjRep.fixed := by
      obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
      have hzE : z ∈ S.E := S.mem_E_of_mem_center_pow_eq_one hzZ (hzord ▸ pow_orderOf_eq_one z)
      exact ⟨⟨⟨S.toE ⟨z, hzE⟩, (S.mem_fixed_conjRep_iff _).mpr hzZ⟩, 0, fun h => by
        have hz1 : z = 1 := congrArg (fun u : S.conjRep.fixed => (S.ofE u.1).1) h
        rw [hz1, orderOf_one] at hzord; exact hp.ne_one hzord.symm⟩⟩
    have hge1 : 1 ≤ Module.finrank (ZMod p) S.conjRep.fixed := Module.finrank_pos
    obtain ⟨z0, hz0_gen⟩ := hZ_cyc
    have hle_p : Nat.card S.V ≤ p := by
      have hcardZ : 0 < orderOf z0 := orderOf_pos z0
      have hcard_le : ∀ (v : S.V), ∃ k : Fin p, v.1 = (z0.1 ^ (orderOf z0 / p)) ^ k.1 := by
        intro v
        obtain ⟨m, hm⟩ := hz0_gen ⟨v.1, v.2.1⟩
        have hm' : z0 ^ m = ⟨v.1, v.2.1⟩ := hm
        have hpow : z0 ^ ((p : ℤ) * m) = 1 := by
          rw [mul_comm, zpow_mul, hm', zpow_natCast]
          exact Subtype.ext (S.hexp v.1 v.2.2)
        have hdvd : (orderOf z0 : ℤ) ∣ (p : ℤ) * m := orderOf_dvd_of_zpow_eq_one' hpow
        have hp_dvd_z0 : p ∣ orderOf z0 := by
          obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : S.conjRep.fixed)
          have huZ : (S.ofE u).1 ∈ S.Z := (S.mem_fixed_conjRep_iff u).mp hu
          have huord : orderOf (⟨(S.ofE u).1, huZ⟩ : S.Z) = p := by
            have hd := orderOf_dvd_of_pow_eq_one (Subtype.ext (S.hexp _ (S.ofE u).2) :
              (⟨(S.ofE u).1, huZ⟩ : S.Z) ^ p = 1)
            rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
            · exfalso; apply hu0; ext
              have : (S.ofE u).1 = 1 := congrArg Subtype.val (orderOf_eq_one_iff.mp h1)
              exact congrArg S.toE (Subtype.ext this)
            · exact hp'
          obtain ⟨r, hr⟩ := hz0_gen ⟨(S.ofE u).1, huZ⟩
          have hr' : z0 ^ r = ⟨(S.ofE u).1, huZ⟩ := hr
          have hdvd_ord : orderOf (⟨(S.ofE u).1, huZ⟩ : S.Z) ∣ orderOf z0 := by
            rw [← hr']; exact orderOf_zpow_dvd' z0 r
          rw [huord] at hdvd_ord
          exact hdvd_ord
        obtain ⟨q, hq⟩ := hp_dvd_z0
        have hq_pos : 0 < q := by nlinarith
        have hqm : (q : ℤ) ∣ m := by
          rw [hq, Nat.cast_mul] at hdvd
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp hdvd
        obtain ⟨t, rfl⟩ := hqm
        have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        refine ⟨⟨(t % (p : ℤ)).toNat, by
          have := Int.emod_lt_of_pos t hpZ_pos
          have := Int.emod_nonneg t hpZ_pos.ne'
          omega⟩, ?_⟩
        have hdiv_eq : orderOf z0 / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        rw [hdiv_eq]
        have hz0_ord : z0 ^ (p * q) = 1 := by rw [← hq]; exact pow_orderOf_eq_one z0
        have ht_eq : z0 ^ ((q : ℤ) * t) = z0 ^ (q * (t % (p : ℤ)).toNat) := by
          have hdiv_t := Int.mul_ediv_add_emod t (p : ℤ)
          have hnonneg := Int.emod_nonneg t hpZ_pos.ne'
          have hcast : ((t % (p : ℤ)).toNat : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hnonneg
          conv_lhs =>
            rw [← hdiv_t, mul_add, zpow_add, ← mul_assoc, mul_comm (q : ℤ) (p : ℤ),
              zpow_mul, ← Nat.cast_mul, zpow_natCast, hz0_ord, one_zpow, one_mul, ← hcast,
              ← Nat.cast_mul, zpow_natCast]
        have hval := congrArg Subtype.val (hm'.symm.trans ht_eq)
        simpa [pow_mul] using hval
      let gV : S.V → Fin p := fun v => Classical.choose (hcard_le v)
      have hgV_inj : Function.Injective gV := by
        intro v₁ v₂ h
        have h1 : v₁.1 = (z0.1 ^ (orderOf z0 / p)) ^ (gV v₁).1 := Classical.choose_spec (hcard_le v₁)
        have h2 : v₂.1 = (z0.1 ^ (orderOf z0 / p)) ^ (gV v₂).1 := Classical.choose_spec (hcard_le v₂)
        ext; rw [h1, h2, h]
      have : Fintype S.V := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective gV hgV_inj
    rw [S.card_V_eq_pow] at hle_p
    have hle1 : Module.finrank (ZMod p) S.conjRep.fixed ≤ 1 := by
      have : p ^ Module.finrank (ZMod p) S.conjRep.fixed ≤ p ^ 1 := by simpa using hle_p
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp this
    omega
  -- Step 4: G = P/E is noncyclic!
  have hG_nc : ¬ IsCyclic (P ⧸ S.E) := by
    intro hGcyc
    obtain ⟨q0, hq0⟩ := hGcyc
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q0
    -- Let m be the smallest positive power of t in D (so t^m ∈ D and t^m commutes with t, hence t^m ∈ Z!)
    have htm_Z : ∀ d ∈ S.D, ∃ e ∈ S.E, ∃ z ∈ S.Z, d = e * z := by
      intro d hdD
      obtain ⟨k, hk⟩ := hq0 (d : P ⧸ S.E)
      have he : (t ^ k)⁻¹ * d ∈ S.E := QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_zpow] using hk)
      have htkD : t ^ k ∈ S.D := by
        have h1 : t ^ k = d * ((t ^ k)⁻¹ * d)⁻¹ := by group
        rw [h1]
        exact S.D.mul_mem hdD (S.E_le_D (S.E.inv_mem he))
      have htkZ : t ^ k ∈ S.Z := by
        rw [Z, Subgroup.mem_center_iff]
        intro g
        obtain ⟨j, hj⟩ := hq0 (g : P ⧸ S.E)
        have hge : (t ^ j)⁻¹ * g ∈ S.E := QuotientGroup.eq.mp (by simpa [QuotientGroup.mk_zpow] using hj)
        have hg_eq : g = t ^ j * ((t ^ j)⁻¹ * g) := by group
        rw [hg_eq]
        have hcomm_e : ((t ^ j)⁻¹ * g) * t ^ k = t ^ k * ((t ^ j)⁻¹ * g) := htkD _ hge
        have hcomm_t : t ^ j * t ^ k = t ^ k * t ^ j := by rw [← zpow_add, add_comm, zpow_add]
        calc t ^ j * ((t ^ j)⁻¹ * g) * t ^ k = t ^ j * (t ^ k * ((t ^ j)⁻¹ * g)) := by
              rw [mul_assoc, hcomm_e]
          _ = (t ^ j * t ^ k) * ((t ^ j)⁻¹ * g) := by group
          _ = (t ^ k * t ^ j) * ((t ^ j)⁻¹ * g) := by rw [hcomm_t]
          _ = t ^ k * (t ^ j * ((t ^ j)⁻¹ * g)) := by group
      refine ⟨(t ^ k)⁻¹ * d, he, t ^ k, htkZ, ?_⟩
      have hc := Subgroup.mem_center_iff.mp htkZ ((t ^ k)⁻¹ * d)
      calc d = t ^ k * ((t ^ k)⁻¹ * d) := by group
        _ = (t ^ k)⁻¹ * d * t ^ k := hc.symm
    -- Then Y ≤ D ≤ E ⊔ Z, so Y = E ⊔ Z, contradicting Y^p = Z (since Z ≠ ⊥ so Z^p < Z)!
    have hYEZ : S.Y = S.E ⊔ S.Z := by
      apply le_antisymm _ (sup_le S.E_le_Y S.Z_le_Y)
      intro y hy
      rcases htm_Z y hy.1 with ⟨e, he, z, hz, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left he) (Subgroup.mem_sup_right hz)
    have hh0 : hVal S.conjRep = 0 := (S.prop_free hP hsat hYEZ).1
    have hcoe := hVal_coe S.conjRep
    omega
  -- Step 5: Unique subgroup U ≤ Ssub of order p, central in G, b_U(E) = 0, N ≤ Y, a^p ∈ V
  obtain ⟨u0, hu0_mem, hu0_ord⟩ := exists_central_order_p hSsub_p
  let U : Subgroup (P ⧸ S.E) := Subgroup.zpowers u0.1
  have hU_le_Ssub : U ≤ Ssub := by
    rw [Subgroup.zpowers_le]; exact u0.2
  have hu0_ord' : orderOf u0.1 = p := by
    rw [Subgroup.orderOf_coe]; exact hu0_ord
  have hU_card : Nat.card U = p := by
    rw [Nat.card_zpowers, hu0_ord']
  -- U is characteristic in Ssub ⊴ G, hence normal of order p in G, hence central in G!
  have hU_unique : ∀ s : Ssub, orderOf s.1 = p → s.1 ∈ U := by
    -- In cyclic group Ssub, every element of order p is in U (unique subgroup of order p)
    obtain ⟨g0, hg0⟩ := hSsub_cyc
    intro s hs_ord
    have hpow_u : u0.1 ^ p = 1 := pow_eq_one_of_orderOf_eq hu0_ord'
    have hpow_s : s.1 ^ p = 1 := pow_eq_one_of_orderOf_eq hs_ord
    obtain ⟨m1, hm1⟩ := hg0 u0
    obtain ⟨m2, hm2⟩ := hg0 s
    have hord_g0_dvd : p ∣ orderOf g0 := by
      have hm1' : g0 ^ m1 = u0 := hm1
      have : orderOf u0 ∣ orderOf g0 := hm1' ▸ orderOf_zpow_dvd' g0 m1
      rw [hu0_ord] at this; exact this
    obtain ⟨q, hq⟩ := hord_g0_dvd
    have hdiv1 : (q : ℤ) ∣ m1 := by
      have hm1' : g0 ^ m1 = u0 := hm1
      have h1 : (orderOf g0 : ℤ) ∣ (p : ℤ) * m1 :=
        orderOf_dvd_of_zpow_eq_one' (by rw [mul_comm, zpow_mul, hm1', zpow_natCast]; exact Subtype.ext hpow_u)
      rw [hq, Nat.cast_mul] at h1
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp h1
    have hdiv2 : (q : ℤ) ∣ m2 := by
      have hm2' : g0 ^ m2 = s := hm2
      have h2 : (orderOf g0 : ℤ) ∣ (p : ℤ) * m2 :=
        orderOf_dvd_of_zpow_eq_one' (by rw [mul_comm, zpow_mul, hm2', zpow_natCast]; exact Subtype.ext hpow_s)
      rw [hq, Nat.cast_mul] at h2
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp h2
    obtain ⟨t1, rfl⟩ := hdiv1
    obtain ⟨t2, rfl⟩ := hdiv2
    have hnotdvd : ¬ (p : ℤ) ∣ t1 := by
      intro ⟨r, hr⟩
      have hm1' : g0 ^ ((q : ℤ) * t1) = u0 := hm1
      have : u0 = 1 := by
        rw [← hm1', hr, ← mul_assoc, mul_comm (q : ℤ) p, zpow_mul, ← Nat.cast_mul, ← hq,
          zpow_natCast, pow_orderOf_eq_one, one_zpow]
      rw [this, orderOf_one] at hu0_ord
      exact hp.ne_one hu0_ord.symm
    have hcop : IsCoprime (t1 : ℤ) (p : ℤ) := by
      have h1 : Nat.Coprime (Int.natAbs t1) p :=
        ((hp.coprime_iff_not_dvd).mpr (fun hd => hnotdvd (Int.natCast_dvd.mpr hd))).symm
      have h2 := h1.isCoprime
      rcases Int.natAbs_eq t1 with heq | heq
      · rwa [← heq] at h2
      · rw [heq]; exact h2.neg_left
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨t2 * a, ?_⟩
    have hs_eq : s = u0 ^ (t2 * a) := by
      have hm1' : g0 ^ ((q : ℤ) * t1) = u0 := hm1
      have hm2' : g0 ^ ((q : ℤ) * t2) = s := hm2
      rw [← hm1', ← hm2', ← zpow_mul]
      have hdiff : (q : ℤ) * t2 = (q : ℤ) * t1 * (t2 * a) + ((p * q : ℕ) : ℤ) * (t2 * b) := by
        push_cast; linear_combination (q : ℤ) * t2 * hab.symm
      have hgpq : g0 ^ ((p * q : ℕ) : ℤ) = 1 := by rw [zpow_natCast, ← hq, pow_orderOf_eq_one]
      have hgpq2 : g0 ^ (((p * q : ℕ) : ℤ) * (t2 * b)) = 1 := by rw [zpow_mul, hgpq, one_zpow]
      rw [hdiff, zpow_add, hgpq2, mul_one]
    exact congrArg Subtype.val hs_eq.symm
  have hSsub_norm : Ssub.Normal := by
    constructor
    rintro _ ⟨d, hdD, rfl⟩ q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g * d * g⁻¹, S.D_normal.conj_mem d hdD g, by simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩
  have hU_norm : U.Normal := by
    constructor
    intro x hx g
    rcases hx with ⟨k, rfl⟩
    have hconj_mem : g * u0.1 * g⁻¹ ∈ Ssub := hSsub_norm.conj_mem u0.1 u0.2 g
    have hconj_ord : orderOf (g * u0.1 * g⁻¹) = p := by
      have h1 : orderOf ((MulAut.conj g) u0.1) = orderOf u0.1 := (MulAut.conj g).orderOf_eq u0.1
      simpa [hu0_ord'] using h1
    have hmem : g * u0.1 * g⁻¹ ∈ U := hU_unique ⟨g * u0.1 * g⁻¹, hconj_mem⟩ hconj_ord
    have hcz : g * u0.1 ^ k * g⁻¹ = (g * u0.1 * g⁻¹) ^ k := by
      simpa using (conj_zpow_eq g⁻¹ u0.1 k).symm
    rw [hcz]; exact U.zpow_mem hmem k
  have hU_cent : U ≤ Subgroup.center (P ⧸ S.E) := by
    letI : MulAction (P ⧸ S.E) U :=
      { smul := fun g x => ⟨g * x.1 * g⁻¹, hU_norm.conj_mem x.1 x.2 g⟩
        one_smul := fun x => by ext; change 1 * x.1 * 1⁻¹ = x.1; group
        mul_smul := fun g h x => by ext; change (g * h) * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹; group }
    have hmod := hG_p.card_modEq_card_fixedPoints U
    rw [hU_card] at hmod
    have h1fix : (1 : U) ∈ MulAction.fixedPoints (P ⧸ S.E) U := fun g => by
      ext; change g * 1 * g⁻¹ = 1; group
    have hpos_fix : 0 < Nat.card (MulAction.fixedPoints (P ⧸ S.E) U) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, h1fix⟩⟩, inferInstance⟩
    have hdvd_fix : p ∣ Nat.card (MulAction.fixedPoints (P ⧸ S.E) U) :=
      (Nat.ModEq.dvd_iff hmod dvd_rfl).mp dvd_rfl
    have hle_fix : p ≤ Nat.card (MulAction.fixedPoints (P ⧸ S.E) U) :=
      Nat.le_of_dvd hpos_fix hdvd_fix
    have hfix_ge : Nat.card U ≤ Nat.card (MulAction.fixedPoints (P ⧸ S.E) U) := by
      rw [hU_card]; exact hle_fix
    have hall_fix : ∀ x : U, x ∈ MulAction.fixedPoints (P ⧸ S.E) U := by
      classical
      have : Fintype U := Fintype.ofFinite _
      intro x
      by_contra hx
      have hlt : Fintype.card (MulAction.fixedPoints (P ⧸ S.E) U) < Fintype.card U := by
        have hss : (MulAction.fixedPoints (P ⧸ S.E) U : Set U) ⊂ Set.univ :=
          Set.ssubset_univ_iff.mpr (fun heq => hx (heq ▸ Set.mem_univ x))
        simpa using Set.card_lt_card hss
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hfix_ge
      omega
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := congrArg Subtype.val (hall_fix ⟨x, hx⟩ g)
    change g * x * g⁻¹ = x at hg
    calc g * x = (g * x * g⁻¹) * g := by group
      _ = x * g := by rw [hg]
  have hU_triv : S.conjRep.restrict U = RightRep.trivial p U (EMod S) := by
    have hact : ∀ u : U, (S.conjRep.restrict U).act u = LinearMap.id := fun u => by
      have huS : u.1 ∈ Ssub := hU_le_Ssub u.2
      have h1 := congrArg (fun ρ : RightRep p Ssub (EMod S) => ρ.act ⟨u.1, huS⟩) hSsub_triv
      exact h1
    cases h : S.conjRep.restrict U with
    | mk act h1 hm =>
      have : act = fun _ => LinearMap.id := funext fun u => by
        have := hact u; rw [h] at this; exact this
      subst this; rfl
  have hbU : bVal (S.conjRep.restrict U) = 0 := by
    have hU_p : IsPGroup p U := hG_p.to_subgroup U
    have hU_nt : Nontrivial U :=
      (Finite.one_lt_card_iff_nontrivial).mp (by rw [hU_card]; exact hp.one_lt)
    have hU_cyc : IsCyclic U :=
      ⟨⟨⟨u0.1, Subgroup.mem_zpowers u0.1⟩, fun x => by
        rcases x.2 with ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩⟩⟩
    rw [hU_triv, bVal_trivial, dRank_eq_one_of_isCyclic hU_p hU_cyc]
    simp
  have hN_le_Y : U.comap (QuotientGroup.mk' S.E) ≤ S.Y := by
    intro a ha
    have haS : (a : P ⧸ S.E) ∈ Ssub := hU_le_Ssub ha
    rcases haS with ⟨d, hdD, hda⟩
    have haD : a ∈ S.D := by
      have he : d⁻¹ * a ∈ S.E := QuotientGroup.eq.mp hda
      have : a = d * (d⁻¹ * a) := by group
      rw [this]; exact S.D.mul_mem hdD (S.E_le_D he)
    exact ⟨haD, hU_cent ha⟩
  have hN_pow : ∀ a ∈ U.comap (QuotientGroup.mk' S.E), a ^ p ∈ S.V := by
    intro a ha
    have haY : a ∈ S.Y := hN_le_Y ha
    refine ⟨S.prop_power_basic.2.1 a haY, ?_⟩
    have haU : (a : P ⧸ S.E) ∈ U := ha
    rcases haU with ⟨k, hk⟩
    have hap : ((a ^ p : P) : P ⧸ S.E) = 1 := by
      have hu0p : u0.1 ^ p = 1 := pow_eq_one_of_orderOf_eq hu0_ord'
      rw [QuotientGroup.mk_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hu0p, one_zpow]
    exact (QuotientGroup.eq_one_iff _).mp hap
  -- Step 6: For x ∈ G \ Ssub of order p, E is free over 𝔽_p⟨x⟩!
  have hfree_x : ∀ x : P ⧸ S.E, orderOf x = p → x ∉ Ssub →
      hVal (S.conjRep.restrict (Subgroup.zpowers x)) = 0 := by
    intro x hx_ord hx_notS
    let X : Subgroup (P ⧸ S.E) := Subgroup.zpowers x
    let UX : Subgroup (P ⧸ S.E) := U ⊔ X
    have hbUX : bVal (S.conjRep.restrict UX) ≤ 0 := by
      have hbd' := restriction_bound hG_p S.conjRep UX
      rw [hb0, mul_zero] at hbd'
      exact hbd'
    -- Show bVal (conjRep.restrict UX) = hVal (conjRep.restrict X)!
    -- Every element of UX is u0^i * x^j uniquely for i, j : Fin p!
    have hux_comm : u0.1 * x = x * u0.1 :=
      (Subgroup.mem_center_iff.mp (hU_cent (Subgroup.mem_zpowers u0.1)) x).symm
    have hUX_el : ∀ g : UX, ∃! ij : Fin p × Fin p, g.1 = u0.1 ^ ij.1.1 * x ^ ij.2.1 := by
      have : U.Normal := hU_norm
      intro ⟨g, hg⟩
      rcases (mem_sup_normal U X).mp hg with ⟨u, hu, v, hv, rfl⟩
      rcases hu with ⟨k1, rfl⟩
      rcases hv with ⟨k2, rfl⟩
      have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have hzpow_fin : ∀ (a : P ⧸ S.E), orderOf a = p → ∀ k : ℤ,
          ∃ i : Fin p, a ^ k = a ^ i.1 := by
        intro a ha k
        refine ⟨⟨(k % (p : ℤ)).toNat, by
          have := Int.emod_lt_of_pos k hpZ_pos
          have := Int.emod_nonneg k hpZ_pos.ne'
          omega⟩, ?_⟩
        have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
        have hnn := Int.emod_nonneg k hpZ_pos.ne'
        have hcast : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
        have hap : a ^ p = 1 := pow_eq_one_of_orderOf_eq ha
        have hapz : a ^ (p : ℤ) = 1 := by rw [zpow_natCast]; exact hap
        conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hapz, one_zpow, one_mul, ← hcast, zpow_natCast]
      obtain ⟨i, hi⟩ := hzpow_fin u0.1 hu0_ord' k1
      obtain ⟨j, hj⟩ := hzpow_fin x hx_ord k2
      refine ⟨(i, j), ?_, ?_⟩
      · change u0.1 ^ k1 * x ^ k2 = u0.1 ^ i.1 * x ^ j.1
        rw [hi, hj]
      rintro ⟨i', j'⟩ hij'
      change u0.1 ^ k1 * x ^ k2 = u0.1 ^ i'.1 * x ^ j'.1 at hij'
      have heq : u0.1 ^ i.1 * x ^ j.1 = u0.1 ^ i'.1 * x ^ j'.1 := by rw [← hi, ← hj, hij']
      -- Check j = j': otherwise x^(j - j') ∈ U ≤ Ssub, so x ∈ Ssub!
      have hj_eq : j = j' := by
        by_contra hjne
        have hmemU : x ^ ((j.1 : ℤ) - (j'.1 : ℤ)) ∈ U := by
          have h1 : x ^ ((j.1 : ℤ) - (j'.1 : ℤ)) = u0.1 ^ ((i'.1 : ℤ) - (i.1 : ℤ)) := by
            have h2 : (u0.1 ^ i.1)⁻¹ * (u0.1 ^ i'.1) = x ^ j.1 * (x ^ j'.1)⁻¹ := by
              calc (u0.1 ^ i.1)⁻¹ * (u0.1 ^ i'.1)
                  = (u0.1 ^ i.1)⁻¹ * (u0.1 ^ i'.1 * x ^ j'.1) * (x ^ j'.1)⁻¹ := by group
                _ = (u0.1 ^ i.1)⁻¹ * (u0.1 ^ i.1 * x ^ j.1) * (x ^ j'.1)⁻¹ := by rw [← heq]
                _ = x ^ j.1 * (x ^ j'.1)⁻¹ := by group
            rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
            calc x ^ j.1 * (x ^ j'.1)⁻¹ = (u0.1 ^ i.1)⁻¹ * u0.1 ^ i'.1 := h2.symm
              _ = u0.1 ^ i'.1 * (u0.1 ^ i.1)⁻¹ := by
                  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, add_comm, zpow_add]
          rw [h1]; exact Subgroup.zpow_mem U (Subgroup.mem_zpowers u0.1) _
        have hnotdvd : ¬ (p : ℤ) ∣ ((j.1 : ℤ) - (j'.1 : ℤ)) := by
          intro hd
          have hlt : Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ)) < p := by omega
          have hd' : p ∣ Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ)) := Int.natCast_dvd.mp hd
          have h0 : Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hd' hlt
          exact hjne (Fin.ext (by omega))
        have hcop : IsCoprime ((j.1 : ℤ) - (j'.1 : ℤ)) (p : ℤ) := by
          have h1 : Nat.Coprime (Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ))) p :=
            ((hp.coprime_iff_not_dvd).mpr (fun hd => hnotdvd (Int.natCast_dvd.mpr hd))).symm
          rcases Int.natAbs_eq ((j.1 : ℤ) - (j'.1 : ℤ)) with h' | h'
          · exact h' ▸ h1.isCoprime
          · rw [h']; exact h1.isCoprime.neg_left
        obtain ⟨a, b, hab⟩ := hcop
        have hxU : x ∈ U := by
          have : x = (x ^ ((j.1 : ℤ) - (j'.1 : ℤ))) ^ a := by
            have hxp : x ^ (p : ℤ) = 1 := by
              rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq hx_ord
            have h1 : (x ^ ((j.1 : ℤ) - (j'.1 : ℤ))) ^ a * (x ^ (p : ℤ)) ^ b = x ^ (1 : ℤ) := by
              rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ a, mul_comm _ b, hab]
            rw [hxp, one_zpow, mul_one, zpow_one] at h1
            exact h1.symm
          rw [this]; exact U.zpow_mem hmemU a
        exact hx_notS (hU_le_Ssub hxU)
      subst hj_eq
      have hu_eq : u0.1 ^ i.1 = u0.1 ^ i'.1 := mul_right_cancel heq
      have hi_eq : i = i' := by
        clear hi hj heq hij'
        wlog hle : i.1 ≤ i'.1 generalizing i i'
        · exact (this i' i hu_eq.symm (by omega)).symm
        have hsub : u0.1 ^ (i'.1 - i.1) = 1 := by
          have : u0.1 ^ i.1 * u0.1 ^ (i'.1 - i.1) = u0.1 ^ i.1 * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hu_eq.symm
          exact mul_left_cancel this
        have hdvd : p ∣ i'.1 - i.1 := by
          have h1 : orderOf u0.1 ∣ i'.1 - i.1 := orderOf_dvd_of_pow_eq_one hsub
          rwa [hu0_ord'] at h1
        have h0 : i'.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        exact Fin.ext (by omega)
      exact Prod.ext hi_eq.symm rfl
    -- Equivalence Der(UX, E) ≃ₗ Der(X, E) × E^X!
    have hu0_act : S.conjRep.act u0.1 = LinearMap.id := by
      have h1 := congrArg (fun ρ : RightRep p U (EMod S) => ρ.act ⟨u0.1, Subgroup.mem_zpowers u0.1⟩) hU_triv
      exact h1
    let eDer : Der (S.conjRep.restrict UX) ≃ₗ[ZMod p]
        (Der (S.conjRep.restrict X) × (S.conjRep.restrict X).fixed) :=
      { toFun := fun d =>
          (⟨fun v => d.1 ⟨v.1, Subgroup.mem_sup_right v.2⟩,
            fun a b => d.2 ⟨a.1, Subgroup.mem_sup_right a.2⟩ ⟨b.1, Subgroup.mem_sup_right b.2⟩⟩,
           ⟨d.1 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩, fun v => by
              have hcv : u0.1 * v.1 = v.1 * u0.1 :=
                (Subgroup.mem_center_iff.mp (hU_cent (Subgroup.mem_zpowers u0.1)) v.1).symm
              have h1 := d.2 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩
                ⟨v.1, Subgroup.mem_sup_right v.2⟩
              have h2 := d.2 ⟨v.1, Subgroup.mem_sup_right v.2⟩
                ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩
              have heq : (⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ : UX) *
                  ⟨v.1, Subgroup.mem_sup_right v.2⟩ =
                  ⟨v.1, Subgroup.mem_sup_right v.2⟩ *
                  ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ :=
                Subtype.ext hcv
              rw [heq] at h1
              have hcomb := h1.symm.trans h2
              change S.conjRep.act v.1 (d.1 ⟨u0.1, _⟩) + d.1 ⟨v.1, _⟩ =
                S.conjRep.act u0.1 (d.1 ⟨v.1, _⟩) + d.1 ⟨u0.1, _⟩ at hcomb
              rw [hu0_act, LinearMap.id_apply, add_comm (d.1 ⟨v.1, _⟩)] at hcomb
              exact add_right_cancel hcomb⟩)
        invFun := fun ⟨dX, w⟩ =>
          ⟨fun g =>
            let ij := Classical.choose (hUX_el g).exists
            (ij.1.1 : ZMod p) • w.1 + dX.1 ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩, by
            intro g₁ g₂
            set ij₁ := Classical.choose (hUX_el g₁).exists
            set ij₂ := Classical.choose (hUX_el g₂).exists
            set ij₁₂ := Classical.choose (hUX_el (g₁ * g₂)).exists
            have hg₁ : g₁.1 = u0.1 ^ ij₁.1.1 * x ^ ij₁.2.1 := Classical.choose_spec (hUX_el g₁).exists
            have hg₂ : g₂.1 = u0.1 ^ ij₂.1.1 * x ^ ij₂.2.1 := Classical.choose_spec (hUX_el g₂).exists
            have hmul_val : (g₁ * g₂).1 =
                u0.1 ^ ((ij₁.1.1 + ij₂.1.1) % p) * x ^ ((ij₁.2.1 + ij₂.2.1) % p) := by
              change g₁.1 * g₂.1 = _
              rw [hg₁, hg₂]
              have hc : x ^ ij₁.2.1 * u0.1 ^ ij₂.1.1 = u0.1 ^ ij₂.1.1 * x ^ ij₁.2.1 :=
                (Commute.pow_right (Commute.pow_left hux_comm.symm _) _)
              have hmod : ∀ (a : P ⧸ S.E), orderOf a = p → ∀ n : ℕ, a ^ n = a ^ (n % p) := by
                intro a ha n
                have hap : a ^ p = 1 := pow_eq_one_of_orderOf_eq ha
                conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hap, one_pow, one_mul]
              calc (u0.1 ^ ij₁.1.1 * x ^ ij₁.2.1) * (u0.1 ^ ij₂.1.1 * x ^ ij₂.2.1)
                  = u0.1 ^ ij₁.1.1 * (x ^ ij₁.2.1 * u0.1 ^ ij₂.1.1) * x ^ ij₂.2.1 := by group
                _ = u0.1 ^ ij₁.1.1 * (u0.1 ^ ij₂.1.1 * x ^ ij₁.2.1) * x ^ ij₂.2.1 := by rw [hc]
                _ = u0.1 ^ (ij₁.1.1 + ij₂.1.1) * x ^ (ij₁.2.1 + ij₂.2.1) := by rw [pow_add, pow_add]; group
                _ = u0.1 ^ ((ij₁.1.1 + ij₂.1.1) % p) * x ^ ((ij₁.2.1 + ij₂.2.1) % p) := by
                    rw [hmod u0.1 hu0_ord', hmod x hx_ord]
            have hij_eq : ij₁₂ = (⟨(ij₁.1.1 + ij₂.1.1) % p, Nat.mod_lt _ hp.pos⟩,
                ⟨(ij₁.2.1 + ij₂.2.1) % p, Nat.mod_lt _ hp.pos⟩) :=
              (hUX_el (g₁ * g₂)).unique (Classical.choose_spec (hUX_el (g₁ * g₂)).exists) hmul_val
            have hij1 : ij₁₂.1.1 = (ij₁.1.1 + ij₂.1.1) % p := congrArg (fun t => t.1.1) hij_eq
            have hij2 : ij₁₂.2.1 = (ij₁.2.1 + ij₂.2.1) % p := congrArg (fun t => t.2.1) hij_eq
            change (ij₁₂.1.1 : ZMod p) • w.1 + dX.1 ⟨x ^ ij₁₂.2.1, _⟩ =
              S.conjRep.act g₂.1 ((ij₁.1.1 : ZMod p) • w.1 + dX.1 ⟨x ^ ij₁.2.1, _⟩) +
                ((ij₂.1.1 : ZMod p) • w.1 + dX.1 ⟨x ^ ij₂.2.1, _⟩)
            have hact_g₂ : S.conjRep.act g₂.1 = S.conjRep.act (x ^ ij₂.2.1) := by
              rw [hg₂, S.conjRep.act_mul]
              have hu_pow : ∀ k : ℕ, S.conjRep.act (u0.1 ^ k) = LinearMap.id := by
                intro k; induction k with
                | zero => simp [S.conjRep.act_one]
                | succ k ih => rw [pow_succ, S.conjRep.act_mul, ih, hu0_act]; rfl
              rw [hu_pow]; rfl
            rw [hact_g₂, map_add, map_smul]
            have hw_fix : S.conjRep.act (x ^ ij₂.2.1) w.1 = w.1 :=
              w.2 ⟨x ^ ij₂.2.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩
            rw [hw_fix]
            have hmod_zmod : (ij₁₂.1.1 : ZMod p) = (ij₁.1.1 : ZMod p) + (ij₂.1.1 : ZMod p) := by
              rw [hij1, ZMod.natCast_mod, Nat.cast_add]
            rw [hmod_zmod, add_smul]
            have hx_eq : (⟨x ^ ij₁₂.2.1,
                Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩ : X) =
                ⟨x ^ ij₁.2.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩ *
                ⟨x ^ ij₂.2.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _⟩ := by
              ext; change x ^ ij₁₂.2.1 = x ^ ij₁.2.1 * x ^ ij₂.2.1
              rw [hij2, ← pow_add]
              have hxp : x ^ p = 1 := pow_eq_one_of_orderOf_eq hx_ord
              conv_rhs => rw [← Nat.div_add_mod (ij₁.2.1 + ij₂.2.1) p, pow_add, pow_mul,
                hxp, one_pow, one_mul]
            rw [hx_eq, dX.2]
            change ((ij₁.1.1 : ZMod p) • w.1 + (ij₂.1.1 : ZMod p) • w.1) +
              (S.conjRep.act (x ^ ij₂.2.1) (dX.1 ⟨x ^ ij₁.2.1, _⟩) + dX.1 ⟨x ^ ij₂.2.1, _⟩) =
              ((ij₁.1.1 : ZMod p) • w.1 + S.conjRep.act (x ^ ij₂.2.1) (dX.1 ⟨x ^ ij₁.2.1, _⟩)) +
              ((ij₂.1.1 : ZMod p) • w.1 + dX.1 ⟨x ^ ij₂.2.1, _⟩)
            abel⟩
        left_inv := fun d => by
          ext g
          set ij := Classical.choose (hUX_el g).exists
          have hg : g.1 = u0.1 ^ ij.1.1 * x ^ ij.2.1 := Classical.choose_spec (hUX_el g).exists
          have hpow_u : ∀ k : ℕ, d.1 ⟨u0.1 ^ k, Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)) k⟩ =
              (k : ZMod p) • d.1 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ := by
            intro k
            induction k with
            | zero =>
              have h0 : (⟨u0.1 ^ 0, Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)) 0⟩ : UX) = 1 := by
                ext; simp
              rw [h0, der_one _ d.2]; simp
            | succ k ih =>
              have h1 : (⟨u0.1 ^ (k + 1), Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)) (k + 1)⟩ : UX) =
                  ⟨u0.1 ^ k, Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)) k⟩ *
                  ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ := by ext; exact pow_succ u0.1 k
              rw [h1, d.2]
              change S.conjRep.act u0.1 (d.1 _) + d.1 _ = _
              rw [hu0_act, LinearMap.id_apply, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          have hg_eq : g = ⟨u0.1 ^ ij.1.1, Subgroup.pow_mem _ (Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)) _⟩ *
              ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _⟩ :=
            Subtype.ext hg
          dsimp only
          conv_rhs => rw [hg_eq, d.2]
          change _ = S.conjRep.act (x ^ ij.2.1) (d.1 _) + d.1 _
          rw [hpow_u, map_smul]
          have hx_fix : S.conjRep.act (x ^ ij.2.1) (d.1 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩) =
              d.1 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ := by
            have hcv : u0.1 * x ^ ij.2.1 = x ^ ij.2.1 * u0.1 :=
              (Subgroup.mem_center_iff.mp (hU_cent (Subgroup.mem_zpowers u0.1)) _).symm
            have h1 := d.2 ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩
              ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _⟩
            have h2 := d.2 ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _⟩
              ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩
            have heq : (⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ : UX) *
                ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _⟩ =
                ⟨x ^ ij.2.1, Subgroup.pow_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) _⟩ *
                ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩ := Subtype.ext hcv
            rw [heq] at h1
            have hcomb := h1.symm.trans h2
            change S.conjRep.act (x ^ ij.2.1) _ + _ = S.conjRep.act u0.1 _ + _ at hcomb
            rw [hu0_act, LinearMap.id_apply, add_comm (d.1 ⟨x ^ ij.2.1, _⟩)] at hcomb
            exact add_right_cancel hcomb
          rw [hx_fix]
        right_inv := fun ⟨dX, w⟩ => by
          apply Prod.ext
          · ext ⟨v, hv⟩
            have hpZ_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
            have hv' : ∃ j : Fin p, v = x ^ j.1 := by
              rcases hv with ⟨k, rfl⟩
              refine ⟨⟨(k % (p : ℤ)).toNat, by
                have := Int.emod_lt_of_pos k hpZ_pos
                have := Int.emod_nonneg k hpZ_pos.ne'; omega⟩, ?_⟩
              have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
              have hnn := Int.emod_nonneg k hpZ_pos.ne'
              have hcast : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hnn
              have hxp : x ^ (p : ℤ) = 1 := by
                rw [zpow_natCast]; exact pow_eq_one_of_orderOf_eq hx_ord
              change x ^ k = x ^ (k % (p : ℤ)).toNat
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, hxp, one_zpow, one_mul, ← hcast, zpow_natCast]
            obtain ⟨j, rfl⟩ := hv'
            have hij : Classical.choose (hUX_el ⟨x ^ j.1, Subgroup.mem_sup_right hv⟩).exists =
                (⟨0, hp.pos⟩, j) :=
              (hUX_el ⟨x ^ j.1, Subgroup.mem_sup_right hv⟩).unique
                (Classical.choose_spec (hUX_el ⟨x ^ j.1, Subgroup.mem_sup_right hv⟩).exists)
                (by simp)
            dsimp only
            rw [hij]
            simp
          · ext
            have hij : Classical.choose (hUX_el ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩).exists =
                (⟨1, hp.one_lt⟩, ⟨0, hp.pos⟩) :=
              (hUX_el ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩).unique
                (Classical.choose_spec (hUX_el ⟨u0.1, Subgroup.mem_sup_left (Subgroup.mem_zpowers u0.1)⟩).exists)
                (by simp)
            dsimp only
            rw [hij]
            have h1 : (⟨x ^ 0, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) 0⟩ : X) = 1 := by
              ext; simp
            rw [h1, der_one _ dX.2]
            simp
        map_add' := fun a b => by ext <;> rfl
        map_smul' := fun c a => by ext <;> rfl }
    have hdim_UX : Module.finrank (ZMod p) (Der (S.conjRep.restrict UX)) =
        Module.finrank (ZMod p) (Der (S.conjRep.restrict X)) +
        Module.finrank (ZMod p) (S.conjRep.restrict X).fixed := by
      rw [eDer.finrank_eq, Module.finrank_prod]
    have hUX_eq_hX : bVal (S.conjRep.restrict UX) = (hVal (S.conjRep.restrict X) : ℤ) := by
      rw [hVal_coe]
      unfold bVal
      rw [hdim_UX]
      push_cast; ring
    have : (hVal (S.conjRep.restrict X) : ℤ) ≤ 0 := hUX_eq_hX ▸ hbUX
    change hVal (S.conjRep.restrict X) = 0
    omega
  exact ⟨hSsub_cyc, hD_ab, hb0, hYpZ, hZ_cyc, hdimV1, hG_nc,
    ⟨U, hU_le_Ssub, hU_cent, hU_card, hbU, hN_le_Y, hN_pow, hfree_x⟩⟩

end MaxElemAbelian


end BerkovichOuterOrder
