import Conjectures.MathEncyclopedia.BerkovichOuterOrder.Lifting

/-!
# Berkovich's Conjecture for Odd Primes

Original formalization of Berkovich's conjecture for odd primes `p`,
following M. Yaşır Kızmaz, *Berkovich's conjecture on noninner automorphisms of order p*
(arXiv:2611.29482), Sections 4–5.

For odd `p` and a saturated maximal normal elementary abelian subgroup `E`, we have
`V ≤ W = [E, P] < E`. Any nonzero linear map `s : E → V` vanishing on `W` lifts via
Lemma 4.2 (`lift_transvection`) to an automorphism `α` inducing the identity on `P/E`
and `1 + s` on `E`. By Lemma 2.5 (`iterate_aut_pow_prime`) `α` has order `p`, and by
Lemma 4.1 (`inner_lift`) `α` is noninner.
-/

namespace BerkovichOuterOrder

/-- Theorem A (Berkovich's conjecture for odd primes): Every finite nonabelian `p`-group
    for an odd prime `p` has a noninner automorphism of order `p`. -/
theorem berkovich_odd {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (hnonab : ¬ ∀ a b : P, a * b = b * a) :
    ∃ f : MulAut P, f ∉ (MulAut.conj (G := P)).range ∧ orderOf f = p := by
  have hp : p.Prime := Fact.out
  obtain ⟨S⟩ := exists_max_elem_abelian p P
  by_cases hsat : S.IsSaturated
  · have hG_p : IsPGroup p (P ⧸ S.E) := hP.to_quotient S.E
    have hE_lt : S.E < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hnonab fun a b => S.hcomm a (htop ▸ Subgroup.mem_top a) b (htop ▸ Subgroup.mem_top b)
    have hP_nt : Nontrivial P := by
      by_contra htriv
      rw [not_nontrivial_iff_subsingleton] at htriv
      exact hnonab fun a b => Subsingleton.elim (a * b) (b * a)
    have hE_nt : Nontrivial (MaxElemAbelian.EMod S) := by
      obtain ⟨z, hzZ, hzord⟩ := exists_central_order_p hP
      have hzE := S.mem_E_of_mem_center_pow_eq_one hzZ (pow_eq_one_of_orderOf_eq hzord)
      exact ⟨⟨S.toE ⟨z, hzE⟩, 0, fun h => by
        have hz1 : z = 1 := congrArg (fun u => (S.ofE u).1) h
        rw [hz1, orderOf_one] at hzord; exact hp.ne_one hzord.symm⟩⟩
    obtain ⟨_, _, _, hsat_imp⟩ := S.pow_hom_on_Y (Or.inl hodd)
    have hb_le : bVal S.conjRep ≤ 0 := (hsat_imp hsat).1
    have hVW : S.conjRep.fixed ≤ S.conjRep.commSub := by
      by_cases hDE : S.D = S.E
      · exact (S.prop_free hP hsat (S.prop_free_of_D_eq_E hP hsat hDE)).2.2.2.1 hE_lt
      · have hD_gt : S.E < S.D := lt_of_le_of_ne S.E_le_D (Ne.symm hDE)
        obtain ⟨_, _, _, _, _, _, _, ⟨U, hU_S, hU_cent, hU_card, hbU, _, _, _⟩⟩ :=
          S.prop_structure hP hsat hD_gt hb_le
        exact (S.transfer_lemmas hP hsat hD_gt hb_le U hU_S hU_cent hU_card hbU).1
    have hW_lt : S.conjRep.commSub < ⊤ := S.conjRep.commSub_lt_top hG_p
    obtain ⟨v, hv0, hv_fix⟩ := RightRep.exists_ne_zero_fixed hG_p S.conjRep
    -- Construct a nonzero linear map s : EMod S → V vanishing on W!
    have hQ_nt : Nontrivial (MaxElemAbelian.EMod S ⧸ S.conjRep.commSub) :=
      Submodule.Quotient.nontrivial_iff.mpr hW_lt.ne
    obtain ⟨q0, hq0_ne⟩ := exists_ne (0 : MaxElemAbelian.EMod S ⧸ S.conjRep.commSub)
    let B := Module.finBasis (ZMod p) (MaxElemAbelian.EMod S ⧸ S.conjRep.commSub)
    have hex_i : ∃ i, B.repr q0 i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hq0_ne
      apply B.repr.injective
      ext i
      simpa using hall i
    obtain ⟨i0, hi0⟩ := hex_i
    let φ : (MaxElemAbelian.EMod S ⧸ S.conjRep.commSub) →ₗ[ZMod p] ZMod p := B.coord i0
    let s : MaxElemAbelian.EMod S →ₗ[ZMod p] MaxElemAbelian.EMod S :=
      (φ.comp S.conjRep.commSub.mkQ).smulRight v
    have hsV : ∀ x, s x ∈ S.conjRep.fixed := fun x =>
      S.conjRep.fixed.smul_mem (φ (S.conjRep.commSub.mkQ x)) hv_fix
    have hsequiv : ∀ (g : P ⧸ S.E) (x : MaxElemAbelian.EMod S),
        s (S.conjRep.act g x) = s x := by
      intro g x
      change φ (S.conjRep.commSub.mkQ (S.conjRep.act g x)) • v = φ (S.conjRep.commSub.mkQ x) • v
      have hmk : S.conjRep.commSub.mkQ (S.conjRep.act g x) = S.conjRep.commSub.mkQ x := by
        change Submodule.Quotient.mk (p := S.conjRep.commSub) (S.conjRep.act g x) =
          Submodule.Quotient.mk (p := S.conjRep.commSub) x
        rw [Submodule.Quotient.eq]
        exact Submodule.subset_span ⟨x, g, rfl⟩
      rw [hmk]
    have hs_kerV : ∀ w ∈ S.conjRep.fixed, s w = 0 := by
      intro w hw
      change φ (S.conjRep.commSub.mkQ w) • v = 0
      have hmk0 : S.conjRep.commSub.mkQ w = 0 :=
        (Submodule.Quotient.mk_eq_zero S.conjRep.commSub).mpr (hVW hw)
      rw [hmk0, map_zero, zero_smul]
    obtain ⟨x0, hx0_mk⟩ := Submodule.Quotient.mk_surjective S.conjRep.commSub q0
    have hsx0 : s x0 ≠ 0 := by
      change φ (S.conjRep.commSub.mkQ x0) • v ≠ 0
      have hmk : S.conjRep.commSub.mkQ x0 = q0 := hx0_mk
      rw [hmk]
      exact smul_ne_zero hi0 hv0
    -- Lift 1 + s to an automorphism α : MulAut P via Lemma 4.2!
    obtain ⟨δ, _, hδE, α, hα⟩ := S.lift_transvection hP hsat hb_le s hsV hsequiv hs_kerV
    refine ⟨α, ?_, ?_⟩
    · -- α is noninner by Lemma 4.1 (`inner_lift`)!
      rintro ⟨w, hw⟩
      let y : P := w⁻¹
      have hα_conj : ∀ g : P, α g = y⁻¹ * g * y := fun g => by
        rw [← hw]; simp [y, MulAut.conj_apply]
      have hy_cent : (y : P ⧸ S.E) ∈ Subgroup.center (P ⧸ S.E) := by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hmem : g⁻¹ * (y⁻¹ * g * y) ∈ S.E := by
          rw [← hα_conj g, hα g, inv_mul_cancel_left]; exact (S.ofE _).2
        have hq : (g : P ⧸ S.E) = ((y⁻¹ * g * y : P) : P ⧸ S.E) := QuotientGroup.eq.mpr hmem
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
        calc (g : P ⧸ S.E) * (y : P ⧸ S.E)
            = (y : P ⧸ S.E) * ((y : P ⧸ S.E)⁻¹ * (g : P ⧸ S.E) * (y : P ⧸ S.E)) := by group
          _ = (y : P ⧸ S.E) * (g : P ⧸ S.E) := by rw [← hq]
      have hy_act : ∀ x : MaxElemAbelian.EMod S, S.conjRep.act (y : P ⧸ S.E) x = x + s x := by
        intro x
        rw [S.conjRep_act_mk]
        apply S.ofE_injective; ext
        change y⁻¹ * (S.ofE x).1 * y = (S.ofE x).1 * (S.ofE (s x)).1
        rw [← hα_conj, hα (S.ofE x).1, hδE (S.ofE x), S.toE_ofE]
      have hs2_y : ∀ x : MaxElemAbelian.EMod S,
          S.conjRep.act (y : P ⧸ S.E) (S.conjRep.act (y : P ⧸ S.E) x) -
            2 • S.conjRep.act (y : P ⧸ S.E) x + x = 0 := by
        intro x
        rw [hy_act, hy_act, map_add, hs_kerV (s x) (hsV x), add_zero, two_smul]
        abel
      have hyD : y ∈ S.D := S.inner_lift hodd hP hsat y hy_cent hs2_y
      have hfix : S.conjRep.act (y : P ⧸ S.E) x0 = x0 := by
        rw [S.conjRep_act_mk]
        apply S.ofE_injective; ext
        change y⁻¹ * (S.ofE x0).1 * y = (S.ofE x0).1
        have hc := hyD (S.ofE x0).1 (S.ofE x0).2
        calc y⁻¹ * (S.ofE x0).1 * y = y⁻¹ * (y * (S.ofE x0).1) := by rw [mul_assoc, hc]
          _ = (S.ofE x0).1 := by group
      rw [hy_act] at hfix
      have : s x0 = 0 := by
        have := congrArg (fun u => u - x0) hfix
        simpa using this
      exact hsx0 this
    · -- α has order p by Lemma 2.5 (`iterate_aut_pow_prime`)!
      have hE_inv : ∀ e ∈ S.E, α e ∈ S.E := fun e he => by
        rw [hα e]; exact S.E.mul_mem he (S.ofE _).2
      let sE : S.E →* S.E :=
        { toFun := fun e => S.ofE (s (S.toE e))
          map_one' := by simp
          map_mul' := fun a b => by rw [S.toE_mul, map_add, S.ofE_add] }
      have hs_eq : ∀ e : S.E, α e.1 = e.1 * (sE e).1 := fun e => by
        rw [hα e.1, hδE e]; rfl
      have hs2_eq : ∀ e : S.E, sE (sE e) = 1 := fun e => by
        change S.ofE (s (S.toE (S.ofE (s (S.toE e))))) = 1
        rw [S.toE_ofE, hs_kerV _ (hsV _)]; rfl
      have hquot : ∀ g : P, g⁻¹ * α g ∈ S.E := fun g => by
        rw [hα g, inv_mul_cancel_left]; exact (S.ofE _).2
      have hpow : α ^ p = 1 := iterate_aut_pow_prime hp hodd α S.E hE_inv S.hexp sE hs_eq hs2_eq hquot
      have hne1 : α ≠ 1 := by
        intro h1
        have h := congrArg (fun f : MulAut P => f (S.ofE x0).1) h1
        rw [hα (S.ofE x0).1, hδE (S.ofE x0), S.toE_ofE] at h
        change (S.ofE x0).1 * (S.ofE (s x0)).1 = (S.ofE x0).1 at h
        have h1' : (S.ofE (s x0)).1 = 1 := mul_left_cancel (h.trans (mul_one _).symm)
        exact hsx0 (S.ofE_injective (Subtype.ext h1'))
      rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1
      · exact hp'
  · exact S.exists_noninner_of_not_saturated hsat

end BerkovichOuterOrder
