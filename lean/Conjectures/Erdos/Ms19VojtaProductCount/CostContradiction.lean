import Conjectures.Erdos.Ms19VojtaProductCount.AsymptoticEstimates
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.Erdos.Ms19VojtaProductCount.IntegralStackSizes
import Conjectures.Erdos.Ms19VojtaProductCount.CongruenceCost
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Erdos.Ms19VojtaProductCount.DecoderTest
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part113FiniteObstruction

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Congruence Cost Bound

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)
variable {K : Type} [Field K]

private def shift (i : Helper P) (bit : Bool) : d.Index → d.Index :=
  fun ((a, x, (j, u, y, c), b), r) =>
    ((a, x, ((if bit then (if j = P.star then i.val else P.star) else j), u, y, c), b), r)

private lemma cheap (H : ColdPrice K) (m : ℕ) (i : Helper P) :
    H.val (wave d.layout P.σ.scene.M m)
        (markedTensor m ((Int.castRingHom K) ∘ d.U) ((Int.castRingHom K) ∘ (d.U ∘ d.shift i true))) ≤
      m • H.val d.layout ((Int.castRingHom K) ∘ d.U) := by
  refine markedTensor_pull H m _ _ (fun (bit, z) => d.shift i bit z)
    ?_ (fun _ => rfl) (fun _ => rfl)

  rintro s ⟨b, ⟨a, x, m₁, t⟩, r⟩ ⟨b', ⟨a', x', m₂, t'⟩, r'⟩
    ⟨hb, ⟨ha, hx, hm, ht⟩, hr⟩
  refine ⟨⟨ha, hx, fun e => ?_, ht⟩, hr⟩
  obtain rfl : b = b' := hb e
  obtain rfl : m₁ = m₂ := hm e
  rfl

private lemma congruent (i : Helper P) :
    ∀ z, modulus P T i ∣ d.B z - d.U (d.shift i true z) := by
  rintro ⟨⟨a, x, ⟨j, u, y, c⟩, b⟩, r⟩
  simp only [shift, ↓reduceIte, B, U, stack_apply]
  split
  · rw [spike, helpers]
    split
    · subst j
      rw [ite_eq_right i.2, modulus, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub, sub_eq_zero, Int.cast_mul, Int.cast_mul]
      congr 1
      · rw [coeff, coeff, Int.cast_prod, Int.cast_prod]
        exact Finset.prod_congr rfl fun j _ =>
          Matrix.ext_iff.mpr (d.sim_R _ i.2 j).symm (y j) (x j)
      · symm
        rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
        exact d.sim _ i.2 r c
    · simp
  · simp

variable {d} [NumberField K]

theorem markedTensor_bound (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ P.σ.mstar) :
    H.val (wave d.layout P.σ.scene.M m) (markedTensor m ((Int.castRingHom K) ∘ d.U) ((Int.castRingHom K) ∘ d.C)) ≤
      m • H.val d.layout ((Int.castRingHom K) ∘ d.U) + ↑(markingCost P.σ) := by
  let fee := (Flat.width P.σ.scene.sites + 1) * 300 / (2 * P.σ.zeta)
  have hh : 0 ≤ T * P.H := le_trans (by norm_num) ht.height
  have he : 0 ≤ 3 * helperHeight P T := by linarith only [ht.floor]
  have step {I : Type} [Fintype I] [Nonempty I] (ds : I → ℤ) :=
    transfer_markedTensor menu d.layout_supp P.σ.scene.M_mem
      P.σ.zeta_pos (zeta_small P) hh (ht.size m hm hm')
      d.U he (U_size ht) (helperHeight_small P T hm') ds

  have first : H.val (wave d.layout P.σ.scene.M m) (markedTensor m ((Int.castRingHom K) ∘ d.U) ((Int.castRingHom K) ∘ d.B)) ≤
      m • H.val d.layout ((Int.castRingHom K) ∘ d.U) + ↑fee := by
    have := helper_nonempty P
    refine step (modulus P T) (pairwise_modulus P T) d.B
      (fun i => d.U ∘ d.shift i true) (B_size ht) ?_ d.congruent (d.cheap H m)
    intro x
    refine (B_size ht x).trans (Real.exp_le_exp.mpr ?_)
    linarith only [ht.supply, mul_le_mul_of_nonneg_right P.σ.zeta_le_one hh, hh]

  obtain ⟨g, hgain, hcongr⟩ := d.C_gain
  refine (step (fun _ : Unit => g)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    d.C (fun _ => d.B) (C_size ht)
    (by rw [Fintype.prod_unique]; exact hgain)
    (fun _ => hcongr) (fun _ => first)).trans ?_

  rw [add_assoc, ← WithBot.coe_add]
  refine add_le_add_right (WithBot.coe_le_coe.mpr ?_) _
  unfold markingCost fee
  rw [mul_comm 2 P.σ.zeta, ← div_div, add_halves]
  exact le_add_of_nonneg_left zero_le_one

theorem U_val_ne_bot (ht : d.SizeEstimates) {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {c : ℝ} (hc : ↑c ≤ H.val d.layout ((Int.castRingHom K) ∘ d.C)) :
    H.val d.layout ((Int.castRingHom K) ∘ d.U) ≠ ⊥ := by
  intro hu
  have low := markedTensor_bound ht menu 1 le_rfl P.σ.mstar_pos
  rw [one_smul, hu, WithBot.bot_add, le_bot_iff, H.val_eq_bot] at low
  have : (Int.castRingHom K) ∘ d.C = 0 := by
    funext x
    simpa [markedTensor] using congrFun low (0, fun _ => x)
  rw [H.val_eq_bot.mpr this, le_bot_iff] at hc
  exact WithBot.coe_ne_bot hc

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

end
end

-- Cost Contradiction

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Filter

namespace Stage

variable {P : ProbeParameters} {T : ℕ} {d : Stage P T}

private theorem select_residue (hd : d.Decodable)
    {H : ColdPrice ℚ} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 ℚ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (red : 𝓞 ℚ →+* ZMod p) (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H red L F ∧
      Nat.card X * Nat.card (Fin P.σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx P.σ.n (Fin P.σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := P.σ.N * (Nat.card d.D ^ P.σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * P.σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  let red : 𝓞 ℚ →+* ZMod p := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨R, hR⟩ := recov red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    refine le_trans ?_ hr
    obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
    rw [← Matrix.rank_one (R := ZMod p), ← r.proj_minus a]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  refine ⟨p, hp, r, red, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb P.σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ P.σ.n * Nat.card r.V ^ P.σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^P.σ.n * (p ^ e)^P.σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

private lemma cast_comm {X k : Type} [CommRing k] (f : 𝓞 ℚ →+* k) (z : X → ℤ) :
    f ∘ ((Int.castRingHom (𝓞 ℚ)) ∘ z) = Int.castRingHom k ∘ z :=
  funext fun x => map_intCast f (z x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem impossible (ht : d.SizeEstimates) (hd : d.Decodable) : False := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price ℚ
  have recovery : Recovery H := recovery_of_productFormulaAt H pf

  have lower := d.C_lower H hd
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp (U_val_ne_bot ht menu lower)
  have upper := d.U_upper H
  rw [← hu, WithBot.coe_le_coe] at upper

  obtain ⟨p, hp, r, red, R, b, back, focalSize, tailSize⟩ :=
    select_residue hd recovery (max 2 (Flat.width P.σ.scene.sites))
      (focal d.layout P.σ.scene.M P.σ.scene.A P.σ.scene.T P.σ.mstar)
      (focus P.σ.mstar ((Int.castRingHom (𝓞 ℚ)) ∘ d.U) ((Int.castRingHom (𝓞 ℚ)) ∘ d.C))
  have aspect := r.aspect_multi
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at aspect

  refine (Final.mismatch P.σ upper aspect).not_ge ?_
  refine activation (L := d.layout) P.σ.mstar_gt_one
    P.σ.scene.A_mem P.σ.scene.M_mem P.σ.scene.T_mem P.σ.scene.bonus
    ⟨_, rfl⟩ d.layout_supp ?_ ?_ ?_ ?_
    back (le_max_right ..) focalSize ?_
  · rw [cast_comm, hu]
  · rw [cast_comm]
    exact lower
  · have := H.width_nonneg _ P.σ.scene.sites_nonempty
    have := P.σ.zeta_pos
    unfold markingCost
    positivity
  · intro m hm hm'
    rw [cast_comm, cast_comm, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul, hu]
    exact markedTensor_bound ht menu m hm hm'
  · rw [cast_comm, cast_comm]
    exact r.test R back.mid (le_max_left ..) tailSize

end Stage

theorem eventually_undecodable : EventuallyUndecodable := by
  intro P u v
  filter_upwards [eventually_sizeEstimates P u v] with T ht d hr hc hD
  exact Stage.impossible (ht d hr hc hD)

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

end
