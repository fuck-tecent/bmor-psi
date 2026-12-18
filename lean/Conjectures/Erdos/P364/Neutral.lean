import Conjectures.Erdos.P364.BaseState
import Conjectures.Erdos.P364.Coercivity
import Conjectures.Erdos.P364.Covering

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QAux.lean -/
section
namespace OAI.NumberTheory.Beal.QNeutralSubstitution
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open NeutralSubstitution (Row logBand)
open scoped Topology Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable (s : QInput K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

structure Aux (d : ℝ) (p : Nat.Primes) (m : ℕ) where
  D : Gal(K/ℚ) → Fin m → Band
  cover : ∀ σ, CoversPower p (Fintype.card Gal(K/ℚ)) (D σ)
  χ : Gal(K/ℚ) → Fin m → Module.Basis (Fin 2) K (Row K)
  admits : ∀ σ i j, Admits ⟨s,σ⟩ φ S d (D σ i) (χ σ i j)

theorem auxiliary (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0) :
    ∀ᶠ d in 𝓝[<] s.Δ, ∃ z : Gal(K/ℚ) → ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ a : Aux s φ S d p m,
          (∀ σ i, B ≤ (a.D σ i).lo) ∧ (∀ σ i, (a.D σ i).lo / (a.D σ i).hi = z σ) := by
  have h (σ : Gal(K/ℚ)) := hasBasis_often ⟨s,σ⟩ φ S hpnt hS
  filter_upwards [eventually_all.mpr h] with d hd
  choose g hg N f hf using hd
  obtain ⟨C,hC,h⟩ := covering_joint hpnt (Fintype.card_pos (α := Gal(K/ℚ))) f hg
    (fun σ t => HasBasis ⟨s,σ⟩ φ S d (logBand (hg σ) t)) hf
  refine ⟨fun σ => (exp (g σ))⁻¹,C,hC,fun R => ?_⟩
  obtain ⟨p,hp,m,hm,h'⟩ := h R
  refine ⟨p,hp,m,hm,fun B => ?_⟩
  obtain ⟨t,ht,hc⟩ := h' B
  choose χ hχ using (fun σ i => (ht σ i).2)
  refine ⟨⟨_,hc,χ,hχ⟩,fun σ i => (ht σ i).1.trans
    ((lt_add_one _).le.trans (add_one_le_exp _)),fun σ i => ?_⟩
  change exp _ / (exp (g σ) * exp (t σ i)) = _
  field_simp

end
end OAI.NumberTheory.Beal.QNeutralSubstitution
end

/- QStar.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone WindowPrice Spectral

open NeutralSubstitution (Row clearRow Cleared)

namespace Signals

variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) :
    Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ

lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : Fin 2), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, ?_⟩
  intro j σ χ τ hτ hχ
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  calc
    _ ≤ exp (-τ) * f (j, a, σ, v) := by
      apply (norm_sum_le _ _).trans
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)
    _ ≤ exp (-τ) * C :=
      mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (exp_pos _).le

variable {s : QInput K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ σ i k) ((a.D σ i).hi * d) (mul_nonneg (a.D σ i).hi_pos.le hd)

variable [Fintype J]

def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D σ i).scale κ hκ) (Y.t j)

lemma star_discount (hκ : 0 < κ) :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D σ i).scale κ hκ) (Y.t j - d) := by
  have h (σ : Gal(K/ℚ)) (i : Fin m) : κ * ((a.D σ i).hi * d / (κ * (a.D σ i).hi)) = d := by
    have := (a.D σ i).hi_pos
    field_simp
  simp [star, Test.win, auxWin, rowWin, h]

variable (s φ S p m)
open scoped Topology

lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : Gal(K/ℚ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s φ S d p m, (∀ σ i, B ≤ (a.D σ i).lo) →
      (∀ σ i, (a.D σ i).lo / (a.D σ i).hi = z σ) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  obtain ⟨L,hL⟩ := (Set.finite_range (fun σ => |WindowPrice.psi (z σ) + C|)).bddAbove
  have hL' (σ) : |WindowPrice.psi (z σ) + C| ≤ L := hL (Set.mem_range_self _)
  have hL0 := (abs_nonneg _).trans (hL' 1)
  let M := Y.cut.I.mass * L
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits σ i k).small)
  have hw : (a.D σ i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D σ i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D σ i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha σ i
  calc
    _ = (a.D σ i).width *
        (Y.cut.I.mass * (WindowPrice.psi (z σ) + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (((add_le_add_right hrms _).trans (le_abs_self _)).trans (hL' σ)) hmass) (a.D σ i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass hL0))
    _ = M / B := by ring

end Signals
end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end

/- QBalance.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone Spectral WindowPrice
open NeutralSubstitution (Plan cooling_plan denominators)

def Aux.flat {s : QInput K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
    {d : ℝ} {p : Nat.Primes} {m : ℕ} (a : Aux s φ S d p m)
    (i : Fin (Fintype.card (Gal(K/ℚ) × Fin m))) : Band :=
  Function.uncurry a.D ((Fintype.equivFin _).symm i)

lemma Aux.exists_flat {s : QInput K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
    {d : ℝ} {p : Nat.Primes} {m : ℕ} (a : Aux s φ S d p m) (σ : Gal(K/ℚ)) (i : Fin m) :
    ∃ k, a.flat k = a.D σ i := by
  refine ⟨Fintype.equivFin _ (σ,i),?_⟩
  simp [Aux.flat]

open scoped Topology

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)
  (s : QInput K) (φ : FinPlace K → Gal(K/ℚ)) (S : Finset (FinPlace K))

lemma selection (hpnt : PrimeEstimate.Result) (hS : ∀ v ∉ S, (s.flag v).w = 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] s.Δ,
      ∃ hd : 0 ≤ d, ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
        ∃ p : Nat.Primes, R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s φ S d p m),
            κ * (Y.star a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.band δ G a.flat (C * log p.val)) := by
  obtain ⟨c, hc, B, hB⟩ := cooling_plan hpnt s.band hδ hG
  filter_upwards [auxiliary s φ S hpnt hS,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds s.delta_pos)] with d h hd'
  have hd := (show 0 < d from hd').le
  obtain ⟨z, C, hC, h⟩ := h
  let e := (Fintype.card Gal(K/ℚ) : ℝ)
  have he : 0 < e := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hd, e * c * C, mul_pos (mul_pos he hc) hC, fun ε hε R => ?_⟩
  obtain ⟨p, hp, m, hm, ha⟩ := h R
  obtain ⟨B', hB'⟩ := Y.star_fee s φ S p m hd hκ z hε
  obtain ⟨a, hlo, hz⟩ := ha (max B B')
  obtain ⟨P⟩ := hB _ a.flat (fun i =>
    (le_max_left ..).trans (hlo _ _))
  refine ⟨p, hp, m, a, hB' a (fun σ i => (le_max_right ..).trans (hlo σ i)) hz,
    ⟨{ P with cost := fun V => (P.cost V).trans ?_ }⟩⟩
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  change e * (m:ℝ) * c ≤ _
  linear_combination (e*c) * hm

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end

/- QRowCost.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {c : Cut} {s : QInput K} {D : Band}

open NeutralSubstitution (Row tapped_conj RealizesRow denominators cooling cooling_pos
  prime_pos prime_log_pos cooling_budget denominators_band)
open BealWork.SplitPrimes

lemma realizes_flag {t : ℝ} {χ : Row K} {y : Fin 2 → W.Val (fun _ => 𝓞 K)}
    [L.WindowLaws] {F : QFlag K} (hk : 0 < κ) (σ : Gal(K/ℚ))
    (hy : ∀ i : Fin 2,
      W.HasTapMod c (t + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun j ω => ∑ k, (F.mat i k : 𝓞 K) * y k j ω))
    (h : (flagBox (F.conjugate σ) D).Contains v χ) :
    RealizesRow W c (D.scale κ hk) t χ (σ • y) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine RealizesRow.of_linearCombination _ a _ (fun i => (D.scale κ hk).window_up ..)
    (fun i => ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _) ?_ ?_
  · intro j ω
    simp [flagBox, QFlag.conjugate, Fin.sum_univ_two, smul_mul']
    ring!
  intro i hai r hr
  rw [(D.scale κ hk).up_of_mem _ _ hr]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..)
    ((D.scale κ hk).pos.le.trans hr.1))
  have hlog := mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (v.abv.pos hai)).mpr (ha i)) hk.le
  simp only [flagBox, flagRate,QFlag.conjugate] at hlog
  have hw := div_nonneg F.w_nonneg zero_le_two
  split
  · next hi =>
      rw [ite_eq_left hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show κ * D.lo ≤ r from hr.1) hw]
  · next hi =>
      rw [ite_eq_right hi] at hlog
      linarith [mul_le_mul_of_nonneg_right (show r ≤ κ * D.hi from hr.2.le) hw]


theorem allowed_frob [IsGalois ℚ K] (s : QInput K) (σ : Gal(K/ℚ))
    (ha : Allowed (Channel.choice ⟨s,σ⟩) v.resPrime) :
    σ⁻¹ * frob v ∈ s.B.subgroup := by
  obtain ⟨hl,hs⟩ := allowed_spec ha
  have he : frob v ∈ s.B.subgroup ↔ σ ∈ s.B.subgroup :=
    (split_iff_frob s.B v hl).symm.trans (hs.trans decide_eq_true_iff)
  have hm : frob v (s.B.root:K) = σ (s.B.root:K) := by
    by_cases hσ : σ ∈ s.B.subgroup
    · exact (show frob v (s.B.root:K) = s.B.root from he.mpr hσ).trans
        (show σ (s.B.root:K) = s.B.root from hσ).symm
    · exact ((s.B.polar (frob v)).resolve_left (mt he.mp hσ)).trans
        ((s.B.polar σ).resolve_left hσ).symm
  change σ.symm (frob v (s.B.root:K)) = s.B.root
  rw [hm, AlgEquiv.symm_apply_apply]

private lemma two_layer [IsGalois ℚ K] [JetAPI K]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {I : Band} (hp : v.resPrime ∈ denominators I D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling I δ v.resPrime)
    {τ : Gal(K/ℚ)} {x : W.Val (fun _ => 𝓞 K)}
    (hx : L.Feeds W c ⟨τ, I.scale κ hk⟩ (a*(t + δ)) x)
    (hb : W.HasTapMod c (a*t) 0 x) :
    L.RealizesProfile W c ((D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val)))
      (frob v • τ⁻¹ • x) := by
  have ha0 : 0 < a := ha ▸ cooling_pos hδ
  have ht0 := mul_nonneg ha0.le ht
  have hp0 := prime_pos v.resPrime
  have hlow := mul_pos hk (mul_pos zero_lt_two (prime_log_pos v.resPrime))
  refine JetAPI.feeds_frob hk hu ((D.scale κ hk).window_lid ..) ht0
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) ha0.le) ?_ ?_ hx hb
  · intro r hr
    by_cases h : r ∈ D.scale κ hk
    · rw [Band.lid_of_mem _ _ _ _ h, max_eq_right (add_nonneg ht0 (div_nonneg hlow.le hr.le)),
        (add_sub_cancel_left), mul_div_cancel₀ _ hr.ne']
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr ht0)).trans hlow.le
  · intro r hr
    change _ ≤ (I.scale κ hk).up _ _ _
    by_cases h : (v.resPrime.val : ℝ) * r ∈ D.scale κ hk
    · have hm := (Band.mem_scale ..).mp h
      have hm' : r ∈ I.scale κ hk := by
        rw [Band.mem_scale, ← Band.mul_mem_scale _ _ hp0]
        exact denominators_band hp (by rwa [← mul_div_assoc])
      rw [Band.lid_of_mem _ _ _ _ h, Band.up_of_mem _ _ _ hm', mul_add]
      refine max_le_max ht0 (add_le_add le_rfl ?_)
      rw [ha]
      exact le_trans (by field_simp; exact le_rfl) (cooling_budget hδ hp hm)
    · rw [Band.lid_of_notMem _ _ _ _ h]
      exact ht0.trans (((I.scale κ hk).window_up ..).le hr)

lemma realizes_loose [IsGalois ℚ K] [JetAPI K] [L.WindowLaws]
    (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hp : v.resPrime ∈ denominators s.band D)
    {a t δ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (ha : a = cooling s.band δ v.resPrime)
    (σ : Gal(K/ℚ)) {y : Fin 2 → W.Val (fun _ => 𝓞 K)}
    (hy : ∀ k, W.HasTapMod c (a*t) 0 (y k))
    (hx : ∀ τ : s.B.H, L.Feeds W c ⟨τ.val, s.band.scale κ hk⟩ (a*(t + δ))
      (fun j ω => ∑ i, s.L (s.slot τ) i * y i j ω))
    (hal : Allowed (Channel.choice ⟨s,σ⟩) v.resPrime)
    {χ : Row K} (h : Loose ⟨s,σ⟩ frob v χ) :
    RealizesRow W c (D.scale κ hk) (a*t) χ (σ • y) := by
  let x : W.Val (fun _ => 𝓞 K) :=
    fun j ω => ∑ i, Channel.entry ⟨s,σ⟩ (frob v) i * (σ • y) i j ω
  let g := (D.scale κ hk).lid 0 (a*t) (κ * (2 * log v.resPrime.val))
  have hwin : L.RealizesProfile W c g x := by
    let τ : s.B.H := ⟨σ⁻¹ * frob v, allowed_frob s σ hal⟩
    have e : frob v * τ.val⁻¹ = σ := by simp [τ]
    have el (i) : σ • s.L (s.slot τ) i = Channel.entry ⟨s,σ⟩ (frob v) i := by
      apply RingOfIntegers.ext
      change σ (s.L (s.slot τ) i) = _
      rw [s.slot_eq, Channel.entry_eq]
      simp [τ,Channel.x]
    have hgot := two_layer hk hu hp hδ ht ha (hx τ)
      (World.hasTapMod_pointwise_sum (fun i _ => (hy i).mul_left _))
    rw [← mul_smul, e] at hgot
    exact hgot.congr (.of_forall (fun j => funext (fun ω => by simp [x, el])))
  obtain ⟨b, e, hb, he, heq⟩ := h
  refine RealizesRow.of_linearCombination (ι := Option (Fin 2))
    (fun i => i.elim x (σ • y)) (fun i => i.elim b e)
    (fun i => i.elim g (fun _ => (D.scale κ hk).up 0 (a*t))) ?_ ?_ ?_ ?_
  · rintro (_ | i)
    · exact Band.window_lid ..
    · exact Band.window_up ..
  · rintro (_ | i)
    · exact hwin
    · exact ScaledModel.RealizesProfile.up_of_exact (tapped_conj σ (hy i)) _
  · intro j ω
    rw [Fintype.sum_option]
    simp [x, heq]
    ring!
  · rintro (_ | i) hi r hr
    · change _ + κ * log (v.abv b) ≤ g r * r
      have hr0 := (D.scale κ hk).pos.trans_le hr.1
      dsimp [g]
      rw [Band.lid_of_mem _ _ _ _ hr]
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr0.le)
      rw [add_mul, div_mul_cancel₀ _ hr0.ne']
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_iff_le_exp (v.abv.pos hi)).mpr hb) hk.le)
    · simp only [Option.elim, Band.up_of_mem _ _ _ hr]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le
        (log_nonpos (v.abv.nonneg _) (he i)))).trans
        (by gcongr; exact (D.scale κ hk).pos.le.trans hr.1; exact le_max_right ..)

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end

/- QTransmission.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
open NeutralSubstitution (RealizesRow realizesProfile_of_basis denominators cooling cooling_pos)

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : QInput K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

def signal (x : W.Val (fun _ => X)) (j : J) (k : Fin 2) : W.Val (fun _ => 𝓞 K) :=
  fun n ω => Y.y j (x n ω) k

private lemma sees_taps (ha : W.Assigns (fun _ => A) x) (d : ℝ) :
    W.Sees ((Y.taps d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.t j - d) 0 (signal Y x j k) := by
  simp only [Signals.taps, Test.read_sum, World.sees_finset_sup, Test.read_tap, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_taps_scale (ha : W.Assigns (fun _ => A) x) (r : ℝ) :
    W.Sees (((Y.taps 0).scale r).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (r * Y.t j) 0 (signal Y x j k) := by
  simp only [Signals.taps, map_sum, Test.tap, Test.scale_run, sub_zero, Test.read_sum,
    World.sees_finset_sup, Test.read_run, Cmd.read, Tap.sees_read,
    ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_flag (ha : W.Assigns (fun _ => A) x) (F : QFlag K) :
    W.Sees ((Y.flagTaps F).read L) x ↔
      ∀ j (i : Fin 2), W.HasTapMod Y.cut (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2)) 0
        (fun n ω => ∑ k, (F.mat i k : 𝓞 K) * signal Y x j k n ω) := by
  simp only [Signals.flagTaps, Test.read_sum, World.sees_finset_sup, Test.read_tap,
    Tap.sees_read, ha, true_and, Finset.mem_univ, forall_true_left]
  rfl

private lemma sees_aux (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((∑ i, ∑ k, ∑ j, ∑ σ, Test.win (Y.auxWin a hd i k j σ)
      ((a.D σ i).scale κ hk) (t j)).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D σ i).scale κ hk) (t j) (a.χ σ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) := by
  simp only [Test.read_sum, World.sees_finset_sup, Test.read_win, Win.sees_read, ha,
    true_and, Finset.mem_univ, forall_true_left]
  rfl

lemma sees_star (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((Y.star a hd hk).read L) x ↔
      ∀ i k j σ, RealizesRow W Y.cut ((a.D σ i).scale κ hk) (Y.t j) (a.χ σ i k)
        ((σ : Gal(K/ℚ)) • signal Y x j) :=
  sees_aux Y a hd hk ha _

end

lemma extract {L : ScaledModel v 0} [L.WindowLaws] {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star a hd hk).read L) x)
    (i : Fin m) (j : J) (σ : Gal(K/ℚ)) (k : Fin 2) :
    L.RealizesProfile W Y.cut (((a.D σ i).scale κ hk).up 0 (Y.t j)) (σ • signal Y x j k) :=
  realizesProfile_of_basis rfl (a.χ σ i) (fun l => (sees_star Y a hd hk hx.assigns).mp hx i l j σ) k

variable [Profiles] (P : PriceSystem K) (T : Test K A)

lemma discount (hT : T.Pure) :
    P.C.cost ((T + Y.star a hd hk).discount κ) ≤ P.C.cost (T + Y.taps d) := by
  rw [map_add, hT.discount, Y.star_discount]
  refine P.C_transfer.cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_aux Y a hd hk hx.assigns (fun j => Y.t j - d)).mpr fun _ _ j σ =>
    RealizesRow.of_taps σ ((sees_taps Y hx.assigns d).mp hx j) (.inl rfl)

lemma flagged (hv : v ∈ S) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.flagTaps (s.flag v)) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    realizes_flag (F := s.flag v) hk σ ((sees_flag Y hx.assigns _).mp hx j) (((a.admits σ i k).fin v).flag hv)

lemma plain (hv : v ∉ S) (hi : ∀ σ i, v.resPrime ∉ denominators s.band (a.D σ i)) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ (P.W v κ).cost (T + Y.taps 0) := by
  refine (P.W_transfer v hk).cost_le fun L => ?_
  rw [Test.read_add, Test.read_add]
  refine sup_le_sup le_rfl (Read.le_iff.mpr fun W x hx => ?_)
  have hy := (sees_taps Y hx.assigns 0).mp hx
  simp only [sub_zero] at hy
  exact (sees_star Y a hd hk hx.assigns).mpr fun i k j σ =>
    RealizesRow.of_taps σ (hy j) (.inr (((a.admits σ i k).fin v).integral hv (fun h => hi σ i (Finset.mem_filter.mp h).1)))

lemma cooled [IsGalois ℚ K] [JetAPI K]
    (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ σ i, v.resPrime ∈ denominators s.band (a.D σ i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have hp : ((T + Y.taps 0).scale r).Pure := by
    rw [Test.Pure, Test.all_scale, Test.all_add]
    exact ⟨hT, (Y.only_taps 0).pure⟩
  apply le_trans _ (P.dom v hk hp)
  refine (P.W_transfer v hk).cost_le fun L => Read.le_iff.mpr fun W x hx => ?_
  have h := hx
  rw [map_add, Test.read_add, World.sees_sup] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [map_add, Test.read_add]
  refine World.sees_sup.mpr ⟨h₁, ?_⟩
  simp only [Signals.star, map_sum, Test.win, Test.scale_run]
  refine (sees_aux Y a hd hk hx.assigns (fun j => r * Y.t j)).mpr fun i k j σ => ?_
  have hy := (sees_taps_scale Y hx.assigns r).mp h₂ j
  have hfin := (a.admits σ i k).fin v
  by_cases hi : v.resPrime ∈ dens (Channel.choice ⟨s,σ⟩) s.band (a.D σ i)
  · obtain ⟨⟨hu, hsupp⟩, he⟩ := hs σ i (Finset.mem_filter.mp hi).1
    exact realizes_loose hk hu (Finset.mem_filter.mp hi).1 hδ (ht j) he σ hy
      (hsupp r (he ▸ cooling_pos hδ) hr.2 L W x hx j) (Finset.mem_filter.mp hi).2 (hfin.loose hv)
  exact RealizesRow.of_taps σ hy (.inr (hfin.integral hv hi))

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end

/- QNeutral.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
open NeutralSubstitution (balance charge_pos prime_log_pos)

variable {K : Type} [Field K] [NumberField K]

lemma discr_unit : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
  Place.eventually_iff_fin.mp (Place.eventually_one (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma good_place :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val →
      ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨b, hb⟩ := ((eventually_cofinite.mp (discr_unit (K := K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨b+1, fun p hp => ?_⟩
  obtain ⟨_ | v, he⟩ := Place.base_surjective (K := K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj he
  exact ⟨v, rfl, of_not_not fun hv => (lt_add_one b).not_ge (hp.trans (hb ⟨v, hv, rfl⟩))⟩

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : QInput K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

omit [Finite X] [Nonempty X] in
private lemma tap_induction (Q : Test K A → Prop) (h0 : Q 0)
    (ht : ∀ j k, Q (Test.tap (Y.arg j k) (Y.t j)))
    (ha : ∀ x y, Q x → Q y → Q (x+y)) : Q (Y.taps 0) := by
  simp only [Signals.taps, sub_zero]
  exact Finset.sum_induction _ _ ha h0 fun j _ => Finset.sum_induction _ _ ha h0 fun k _ => ht j k

variable [Profiles] [IsGalois ℚ K] [JetAPI K]
  (s S) (P : PriceSystem K)

private lemma total (ht : ∀ j, 0 ≤ Y.t j) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + Y.taps 0) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val := by
  refine tap_induction Y (fun t =>
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val →
      ∀ {m} (a : Aux s frob S d p m) (T : Test K A),
      P.C.cost (T + Y.star a hd hk + t) ≤
        P.C.cost (T + Y.star a hd hk) + ε / log p.val) ?_ ?_ ?_
  · intro ε hε
    exact ⟨0, fun p _ _ a T => by
      rw [add_zero]; exact le_add_of_nonneg_right (div_nonneg hε.le (prime_log_pos p).le)⟩
  · intro j k ε hε
    obtain ⟨R, hR⟩ := increment Y.cut P (Y.arg j k).typed (ht j) hε
    obtain ⟨B, hB⟩ := good_place (K := K)
    refine ⟨max R B, fun p hp m a T => ?_⟩
    obtain ⟨v, rfl, hu⟩ := hB p (le_trans (le_max_right ..) hp)
    refine hR hu (le_trans (le_max_left ..) hp) (D := fun σ i => (a.D σ i).scale κ hk) (fun σ => (a.cover σ).scale hk) (T + Y.star a hd hk) ?_
    intro L W x hx σ i
    rw [Test.read_add, World.sees_sup] at hx
    exact extract Y a hd hk hx.2 i j σ k
  · intro x y hx hy ε hε
    obtain ⟨R, hx⟩ := hx _ (half_pos hε)
    obtain ⟨R', hy⟩ := hy _ (half_pos hε)
    refine ⟨max R R', fun p hp m a T => ?_⟩
    have h₁ := hx p (le_trans (le_max_left ..) hp) a T
    have h₂ := hy p (le_trans (le_max_right ..) hp) a (T+x)
    rw [add_right_comm T x] at h₂
    rw [← add_assoc]
    linear_combination h₁ + h₂

lemma gap (T : Test K A) (ht : ∀ j, 0 ≤ Y.t j) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ (p : Nat.Primes), R ≤ log p.val → ∀ {m} (a : Aux s frob S d p m),
      (P.C.cost (T + Y.taps 0) - P.C.cost (T + Y.star a hd hk)) * log p.val ≤ ε := by
  obtain ⟨R, hR⟩ := total Y s S hd hk P ht ε hε
  refine ⟨R, fun p hp m a => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR p hp a T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical
open NeutralSubstitution (balance charge_pos prime_log_pos)

variable {K : Type} [Field K] [NumberField K]

open scoped Topology

private lemma covered {X : Type} {A : Env X} (T : Test K A) :
    ∀ᶠ V : Finset (FinPlace K) in atTop, T.Covered V := by
  induction T using Test.induct2 with
  | zero => simp [Test.Covered]
  | tap => simp [Test.Covered]
  | win w =>
    have h : ∀ᶠ v : FinPlace K in cofinite, v.abv w.d = 1 :=
      Place.eventually_iff_fin.mp (Place.eventually_one (by exact_mod_cast w.ne))
    filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with V hV
    simp only [Test.Covered, Test.all_win]
    exact fun v hv => of_not_not fun hn =>
      hv (hV ((eventually_cofinite.mp h).mem_toFinset.mpr hn))
  | add x y hx hy =>
    filter_upwards [hx, hy] with V h k
    exact (Test.all_add ..).mpr ⟨h, k⟩

private lemma remove_error (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)

theorem rule [IsGalois ℚ K] [Profiles] [JetAPI K]
    (hpnt : PrimeEstimate.Result) (P : PriceSystem K) (s : QInput K) : Rule P s := by
  intro X J _ _ _ A Y T hY hT κ hk δ hδ hs S H hS hSH
  have ht (j) := (s.delta_pos.trans_le (hY.1 j)).le

  have hc : Continuous (fun d => P.C.cost (T + Y.taps d)) :=
    P.C_transfer.continuous_cost fun x y t _ =>
      (Test.Mix.refl T t).add (Test.Mix.sum fun _ _ => Test.Mix.sum fun _ _ =>
        .run (le_of_eq (by ring)))
  have htt := hc.continuousWithinAt (x := s.Δ) (s := Set.Iio s.Δ)
  apply ge_of_tendsto ((htt.tendsto.sub_const _).add_const _)
  have hgood := (discr_unit.and hs).and
    (show ∀ᶠ v in cofinite, v ∉ H by simp [eventually_cofinite])
  filter_upwards [selection Y s frob S hpnt (fun v hv => of_not_not fun h => hv (hS v h))
    hk hδ hgood] with d sel
  obtain ⟨hd, C, hC, choose⟩ := sel
  let n (v : FinPlace K) := v.place.weight
  have hn : ∀ v, 0 ≤ n v := fun v => v.place.weight_pos.le
  refine remove_error _ (charge_pos n hn S H hC.le) fun ε hε => ?_

  obtain ⟨R, hR⟩ := gap Y s S hd hk P T ht hε
  obtain ⟨p, hp, m, a, fee, ⟨r⟩⟩ := choose ε hε (max R 1)
  obtain ⟨hpr, hp1⟩ := max_le_iff.mp hp
  obtain ⟨V, hV, hSV, hHV⟩ := ((covered (T + Y.star a hd hk)).and
    ((eventually_ge_atTop S).and (eventually_ge_atTop H))).exists

  refine balance n hn hSH hSV hHV (w := fun v => (P.W v κ).cost (T + Y.star a hd hk))
    (wf := fun v => (P.W v κ).cost (T + Y.flagTaps (s.flag v)))
    (w0 := fun v => (P.W v κ).cost (T + Y.taps 0))
    hε hp1 (hR p hpr a) ?_ ?_ ?_ (fun v => (r.range v).1) r.cost ?_
  · apply (P.pf hk hV).trans
    rw [map_add Test.fee, mul_add, ← add_assoc]
    exact add_le_add (add_le_add (sub_le_sub (discount Y a hd hk P T hT) le_rfl) le_rfl) fee
  · exact fun v hv => flagged Y a hd hk P T hv
  · exact fun v hv => plain Y a hd hk P T (fun h => Finset.disjoint_left.mp hSH h hv)
      (fun σ i hi => by
        obtain ⟨n,hn⟩ := a.exists_flat σ i
        rw [← hn] at hi
        exact (r.hits v n hi).1.2 hv)
  · exact fun v hv _ => cooled Y a hd hk P T hv ht hT hδ (r.range v)
      (fun σ i hi => by
        obtain ⟨n,hn⟩ := a.exists_flat σ i
        rw [← hn] at hi
        exact ⟨(r.hits v n hi).1.1, (r.hits v n hi).2⟩)

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end
