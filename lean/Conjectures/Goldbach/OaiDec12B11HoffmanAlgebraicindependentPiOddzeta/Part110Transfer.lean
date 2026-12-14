import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part047Crossing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part107Steps
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part108Good

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Transfer
section

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

/-- Markov thinning. -/
private lemma thin {P : Emb qbar → Prop} {δ c M : ℝ}
    {k : Emb qbar → ℝ}
    (lk : light k) (mk : c * δ ≤ mean qbar k) (nk : ∀ v, 0 ≤ k v)
    (hk : ∀ v, 0 < k v → k v = c ∧ P v)
    {d : Emb qbar → ℝ} (ld : light d) (nd : ∀ v, 0 ≤ d v)
    (md : mean qbar d ≤ M * δ / 2) (hc : 0 ≤ c) (hm : 0 < M) :
    ∃ j : Emb qbar → ℝ, light j ∧ c * δ / 2 ≤ mean qbar j ∧ (∀ v, 0 ≤ j v) ∧
      ∀ v, 0 < j v → d v ≤ M ∧ j v = c ∧ P v := by
  let j := {v | d v ≤ M}.indicator k
  have lj : light j := lk.indicator _
  have nj (v) : 0 ≤ j v := Set.indicator_nonneg (fun v _ => nk v) _
  refine ⟨j, lj, ?_, nj, ?_⟩
  · have aux (v) : M * (k v - j v) ≤ c * d v := by
      by_cases h : d v ≤ M
      · simpa [j,h] using mul_nonneg hc (nd v)
      · have hk' : k v ≤ c :=
          (le_or_gt (k v) 0).elim (fun h => h.trans hc) (fun h => (hk v h).1.le)
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (show _ ≤ c by linarith [nj v]) hm.le |>.trans
          (mul_le_mul_of_nonneg_right (not_le.mp h).le hc)
    have := mean_mono ((lk.sub lj).const_mul M) (ld.const_mul c) aux
    rw [mean_const_mul, mean_sub, mean_const_mul] at this
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_left md hc, mul_le_mul_of_nonneg_left mk hm.le]
  · intro v hv
    by_cases h : d v ≤ M
    · have e : j v = k v := by simp [j,h]
      rw [e] at hv ⊢
      exact ⟨h, hk v hv⟩
    · simp [j,h] at hv

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

def Apt {K : Type} [NormedField K] (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* K) (d : ℝ) : Prop :=
  ∀ x, UnitBound x → (family w z σ x).Small (e.ℓ * d) (w.H * d)

variable [Big e]

lemma apt_weights (hw : w.Valid) (hz : z.Valid) :
    ∃ d : Emb qbar → ℝ, light d ∧ mean qbar d ≤ 3 ∧ (∀ v, v.arch 1 ≤ d v) ∧
      ∀ v, Apt w z v.cHom (d v) := by
  obtain ⟨h,lh,nh,mh,hh⟩ := hw.height
  obtain ⟨k,lk,nk,mk,hk⟩ := hz
  have hpos : 0 < w.H := e.quota_pos.trans_le (charge_floor hw)
  have epos := e.ell_pos
  let d (v : Emb qbar) := v.arch 1 + w.H⁻¹ * h v + e.ℓ⁻¹ * k v
  have bounds (v) : v.arch 1 ≤ d v ∧ h v ≤ w.H * d v ∧ k v ≤ e.ℓ * d v := by
    have hp := mul_nonneg (inv_nonneg.mpr hpos.le) (nh v)
    have kp := mul_nonneg (inv_nonneg.mpr epos.le) (nk v)
    have ap := v.arch_nonneg zero_le_one
    rw [← inv_mul_le_iff₀ hpos, ← inv_mul_le_iff₀ epos]
    unfold d
    constructor
    · linarith only [hp, kp]
    constructor <;> linarith only [ap, hp, kp]
  refine ⟨d, ((light_arch _).add (lh.const_mul _)).add (lk.const_mul _), ?_,
    fun v => (bounds v).1, ?_⟩
  · have bh : w.H⁻¹ * mean qbar h ≤ 1 := by rwa [inv_mul_le_iff₀ hpos, mul_one]
    have bk : e.ℓ⁻¹ * mean qbar k ≤ 1 := by rwa [inv_mul_le_iff₀ epos, mul_one]
    unfold d
    rw [mean_add, mean_add, mean_arch, mean_const_mul, mean_const_mul]
    linarith only [bh, bk]
  · intro v x hx
    obtain ⟨_,bh,bk⟩ := bounds v
    have hb := Real.one_le_exp ((nk v).trans bk)
    exact {
      eta i := VecSmall.mono (hk v (fun i => x (.sample i)) (fun _ => hx _) i) bk
      ctl := ⟨fun v i j => (hx (.speed v i j)).trans hb, fun i j => (hx (.pen i j)).trans hb⟩
      move p a := (hh v (fun i => x (.move i)) (fun _ => hx _) p a).mono bh
    }

lemma family_height (hw : w.Valid) {v : Emb qbar} {d : ℝ} (hb : v.arch 1 ≤ d)
    (hd : Apt w z v.cHom d) {x} (hx : UnitBound x) :
    MatSmall ((e.s:ℝ)^2*w.H*d) (family w z v.cHom x).full := by
  have h0 := (v.arch_nonneg zero_le_one).trans hb
  have hfee : Fee (completedAt v.base) (v.arch 1) := by
    unfold arch
    split
    · exact fee_one
    · rename_i h
      exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
  have hq := charge_floor hw
  have ht : e.toll (e.ℓ*d) (v.arch 1) ≤ w.H*d := by
    apply le_trans (b := e.toll e.ℓ 1 * d)
    · unfold toll
      simp only [mul_assoc, add_mul, one_mul]
      have := e.padding_nonneg
      gcongr
    · exact mul_le_mul_of_nonneg_right ((e.toll_to_quota e.ell_le_cap).trans hq) h0
  have h := (hd x hx).ops hfee (mul_nonneg e.ell_pos.le h0) ht le_rfl
  refine (h.full hfee).mono ?_
  change e.recipe.length * (_ + e.bits * _) ≤ _
  have hc : e.bits * v.arch 1 ≤ w.H*d := mul_le_mul (e.bits_le_quota.trans hq) hb
    (v.arch_nonneg zero_le_one) (e.quota_pos.le.trans hq)
  apply le_trans (b := e.recipe.length * (w.H*d + w.H*d))
  · gcongr
  rw [← two_mul, ← mul_assoc, mul_assoc _ w.H d, recipe_length]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (e.quota_pos.le.trans hq) h0)
  push_cast
  have hb : (Fintype.card e.B : ℝ) ≤ e.s := Nat.cast_le.mpr e.valid.b_le
  have hs := e.s_ge_mil
  nlinarith

lemma close_family {K : Type} [NormedField K] [CharZero K] {σ : qbar →+* K}
    (hw : w.Valid) {d : ℝ} (hb : d ≤ exp ((e.s:ℝ)^3)) (hd : Apt w z σ d)
    (h : LocalStep G w z t (r+4*e.chip) σ) {x} (hx : UnitBound x) :
    CloseDown G t r (e.stepPrec w.H/4) (family w z σ x).full := by
  have ha : e.ℓ*d ≤ e.k*e.ℓ := by
    rw [mul_comm (e.k : ℝ)]
    exact mul_le_mul_of_nonneg_left (hb.trans e.k_ge_exp_s3) e.ell_pos.le
  have hpos := e.quota_pos.trans_le (charge_floor hw)
  have hg : e.quota ≤ w.H * exp ((e.s:ℝ)^3) :=
    (charge_floor hw).trans (le_mul_of_one_le_right hpos.le (Real.one_le_exp (by positivity)))
  have hs := hd x hx
  have ht : Trail G t (r+4*e.chip) (4*e.dust) (e.stepPrec w.H/2) (family w z σ x) :=
    h (u := fun i => x (.move i)) (y := fun i => x (.sample i))
      (fun _ => hx _) (fun _ => hx _) (fun i => (hs.eta i).mono ha) (family w z σ x).ctl
  have hOp := (hs.mono (ha.trans (by
    unfold cap
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ e.one_le_k (by decide)) e.ell_pos.le))
    (mul_le_mul_of_nonneg_left hb hpos.le)).opBound hg
  refine ht.close hOp (e.quota_pos.le.trans hg) ?_ (by linarith only [prec_nonneg hw]) ?_
  · rw [chip, mul_left_comm]
  · have hgas := e.gas_le hg
    unfold Config.stepPrec
    have hs' := e.s_ge_mil
    have h1 : (e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3) ≤ exp ((e.s : ℝ) ^ 10) / 4 := by
      have hs2 : (e.s : ℝ) ^ 2 ≤ exp (2 * (e.s : ℝ)) := by
        calc (e.s : ℝ) ^ 2 ≤ (exp (e.s : ℝ)) ^ 2 :=
              pow_le_pow_left₀ e.s_pos.le (by linarith [Real.add_one_le_exp (e.s : ℝ)]) 2
          _ = exp (2 * (e.s : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : (4 : ℝ) ≤ exp 2 := by
        have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hprod : 4 * ((e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3)) ≤ exp (2 + 2 * (e.s : ℝ) + (e.s : ℝ) ^ 3) := by
        calc 4 * ((e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3))
            ≤ exp 2 * (exp (2 * (e.s : ℝ)) * exp ((e.s : ℝ) ^ 3)) := by gcongr
          _ = exp (2 + 2 * (e.s : ℝ) + (e.s : ℝ) ^ 3) := by simp only [← Real.exp_add]; congr 1; ring
      have hexp : 2 + 2 * (e.s : ℝ) + (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 10 := by
        have h4' : (e.s : ℝ) ^ 4 ≤ (e.s : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_s' (by decide)
        have h34 : 2 + 2 * (e.s : ℝ) + (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 4 := by
          have : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_s' (by decide)
          rw [pow_succ]; nlinarith [pow_nonneg e.s_pos.le 3]
        exact h34.trans h4'
      linarith [hprod.trans (Real.exp_le_exp.mpr hexp)]
    have hm := mul_le_mul_of_nonneg_right h1 hpos.le
    linarith [show (e.s : ℝ) ^ 2 * (w.H * exp ((e.s : ℝ) ^ 3)) = (e.s : ℝ) ^ 2 * exp ((e.s : ℝ) ^ 3) * w.H by ring,
              show exp ((e.s : ℝ) ^ 10) / 4 * w.H = exp ((e.s : ℝ) ^ 10) * w.H / 4 by ring]

def tick (e : Layout) := exp (-((e.s:ℝ)^3))

omit [Big e] in
lemma tick_nonneg (e : Layout) : 0 ≤ e.tick := Real.exp_nonneg _

private lemma pay (hw : w.Valid) {a b : ℝ} (ha : a ≤ 3)
    (hb : (e.stepPrec w.H/4) * e.mass / 2 ≤ b) :
    e.setup.cost * (e.setup.L + (e.s:ℝ)^2*w.H*a) ≤ e.tick * b := by
  change (((e.s:ℝ)^3)^10)^100 * (e.quota + _) ≤ _
  have hpos := e.quota_pos.le.trans (charge_floor hw)
  apply le_trans (b := (((e.s:ℝ)^3)^10)^100 * (w.H + (e.s:ℝ)^2*w.H*3))
  · gcongr
    exact charge_floor hw
  apply le_trans _ (mul_le_mul_of_nonneg_left hb e.tick_nonneg)
  unfold Config.stepPrec
  have base :
      (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
        e.tick * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
    unfold tick Config.mass
    have hs := e.s_ge_mil
    have h1 : (((e.s : ℝ) ^ 3) ^ 10) ^ 100 * (1 + (e.s : ℝ) ^ 2 * 3) * 8 ≤ exp (4000 * (e.s : ℝ)) := by
      have hpow : (((e.s : ℝ) ^ 3) ^ 10) ^ 100 = (e.s : ℝ) ^ 3000 := by rw [← pow_mul, ← pow_mul]
      rw [hpow]
      have h2 : (1 + (e.s : ℝ) ^ 2 * 3) * 8 ≤ (e.s : ℝ) ^ 3 := by
        nlinarith [sq_nonneg ((e.s : ℝ) - 100)]
      have h3 : (e.s : ℝ) ^ 3000 * ((1 + (e.s : ℝ) ^ 2 * 3) * 8) ≤ (e.s : ℝ) ^ 3003 := by
        have := mul_le_mul_of_nonneg_left h2 (pow_nonneg e.s_pos.le 3000)
        rwa [← pow_add] at this
      have h4 : (e.s : ℝ) ^ 3003 ≤ exp (3003 * (e.s : ℝ)) := by
        calc (e.s : ℝ) ^ 3003 ≤ (exp (e.s : ℝ)) ^ 3003 :=
              pow_le_pow_left₀ e.s_pos.le (by linarith [Real.add_one_le_exp (e.s : ℝ)]) _
          _ = exp (3003 * (e.s : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      have h5 : 3003 * (e.s : ℝ) ≤ 4000 * (e.s : ℝ) := by linarith
      linarith [h3.trans (h4.trans (Real.exp_le_exp.mpr h5))]
    have h2 : exp (4000 * (e.s : ℝ)) ≤ exp (-((e.s : ℝ) ^ 3)) * (exp ((e.s : ℝ) ^ 10) * exp (-((e.s : ℝ) ^ 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h4 : (e.s : ℝ) ^ 4 ≤ (e.s : ℝ) ^ 10 := pow_le_pow_right₀ e.one_le_s' (by decide)
      have h3 : (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 4 := pow_le_pow_right₀ e.one_le_s' (by decide)
      have h2' : (e.s : ℝ) ^ 2 ≤ (e.s : ℝ) ^ 3 := pow_le_pow_right₀ e.one_le_s' (by decide)
      have h34 : 4000 * (e.s : ℝ) + 2 * (e.s : ℝ) ^ 3 ≤ (e.s : ℝ) ^ 4 := by
        rw [pow_succ]; nlinarith [pow_nonneg e.s_pos.le 3]
      linarith
    have heq : exp (-((e.s : ℝ) ^ 3)) * (exp ((e.s : ℝ) ^ 10) / 4 * exp (-((e.s : ℝ) ^ 2)) / 2) =
        exp (-((e.s : ℝ) ^ 3)) * (exp ((e.s : ℝ) ^ 10) * exp (-((e.s : ℝ) ^ 2))) / 8 := by ring
    linarith
  convert mul_le_mul_of_nonneg_right base hpos using 1 <;> ring

omit [Big e] in
private lemma eval_family {K : Type} [Field K] (σ : qbar →+* K) (x : Param w z → K) :
    (formatted (polyMachine w z).full).map (MvPolynomial.eval₂Hom σ x) =
      formatted (family w z σ x).full := by
  rw [map_formatted, Machine.map_full, eval_polyMachine]

lemma paid (hw : w.Valid) (hz : z.Valid) (ht : 0 ≤ t) (ht' : t + e.tick ≤ 1)
    (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    (h : Often e.mass fun a =>
      LocalStep G w z (t + e.tick) (r + 4*e.chip) (κ.comp a.toRingHom)) :
    LostAll G w z t r := by
  obtain ⟨d,ld,md,bd,hd⟩ := apt_weights hw hz
  have nd (v : Emb qbar) := (v.arch_nonneg zero_le_one).trans (bd v)
  have hp : 0 ≤ e.stepPrec w.H/4 := by linarith only [prec_nonneg hw]
  obtain ⟨k,lk,mk,nk,hk⟩ := h.alloc p κ hp
  have bm : mean qbar d ≤ exp ((e.s:ℝ)^3) * e.mass / 2 :=
    md.trans (by
      unfold Config.mass
      rw [← Real.exp_add]
      have hs := e.s_ge_mil
      have h1 : (6 : ℝ) ≤ (e.s : ℝ) ^ 3 + -((e.s : ℝ) ^ 2) := by nlinarith
      have := Real.add_one_le_exp ((e.s : ℝ) ^ 3 + -((e.s : ℝ) ^ 2))
      linarith)
  obtain ⟨j,lj,mj,nj,hj⟩ := thin lk mk nk hk ld nd bm hp (Real.exp_pos _)
  intro K _ _ σ u y ctl
  rw [Down, ← family_pack, ← eval_family]
  refine G.toGame.step_poly _ _ j ht (le_add_of_nonneg_right e.tick_nonneg) ht'
    (ld.const_mul ((e.s:ℝ)^2 * w.H)) lj ?_ nj ?_ ?_ ?_ σ _
  · exact fun v => mul_nonneg (mul_nonneg (sq_nonneg _)
      (e.quota_pos.le.trans (charge_floor hw))) (nd v)
  · rw [mean_const_mul, add_sub_cancel_left]
    exact pay hw md mj
  · intro v x hx
    rw [eval_family]
    exact formatted_small (family_height hw (bd v) (hd v) hx)
  · intro v hv x hx
    obtain ⟨hb,he,a,ha,hv⟩ := hj v hv
    have hs : LocalStep G w z (t+e.tick) (r+4*e.chip) v.cHom := by
      subst v
      rw [cHom_galois]
      exact ha
    rw [he,eval_family]
    exact (close_family hw hb (hd v) hs hx).surface

lemma lost_on_collapse (G : Strategy e.setup)
    {d : ℕ} (h : Collapse w z d)
    (ht : 0 ≤ t)
    (htick : t + (d+1)*e.tick ≤ 1)
    (hchip : r + (d+1)*(4*e.chip) ≤ e.setup.budget) :
    w.Valid ∧ LostAll G w z t r := by
  induction d generalizing w z t r with
  | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul] at htick hchip
      rw [Collapse] at h
      obtain ⟨hw,hz,hl,ho⟩ := h
      refine ⟨hw, paid hw hz ht htick none refHom (ho.mono le_rfl ?_)⟩
      rintro _ ⟨_,hr,he⟩
      exact terminal_step hw hl hr he htick hchip
  | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((_+1)*_), ← add_assoc] at htick hchip
      have ht' : t + e.tick ≤ 1 := le_trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) e.tick_nonneg)) htick
      have go {w' z'} (h' : Collapse w' z' d) :
          LostAll G w' z' (t+e.tick) (r+4*e.chip) :=
        (ih h' (add_nonneg ht e.tick_nonneg) htick hchip).2
      rw [Collapse] at h
      obtain ⟨hw,hz,h⟩ := h
      refine ⟨hw, ?_⟩
      rcases h with ⟨hl,ho⟩ | ⟨p,hp,σ,ho⟩
      · refine paid hw hz ht ht' none refHom (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hr,he,hc⟩
        exact arch_step hw hl hr he (go hc)
      · refine paid hw hz ht ht' (some ⟨p,hp.out⟩) σ (ho.mono le_rfl ?_)
        rintro _ ⟨_,_,hb,hc⟩
        exact bridge_step hw hb (go hc)

/-! ## The mobile obstruction -/

private lemma obstruction [Compiler.Principle]
    (hv : ∀ G : Strategy e.setup, w.Valid → Victory G w z)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    ¬ Collapse w z d := by
  intro h
  obtain ⟨G⟩ := Compiler.Principle.strategy _ e.setup_valid
  have hc : 4*e.chip + (d+1)*(4*e.chip) ≤ e.setup.budget :=
    le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) e.chip_nonneg]) e.chips_fit
  have ht : 0 + (d+1)*e.tick ≤ 1 := by
    unfold tick Config.maxDepth at *
    have hs := e.s_ge_mil
    have h1 : (d : ℝ) + 1 ≤ exp (2 * (e.s : ℝ) ^ 2 + 1) := by
      have : (1 : ℝ) ≤ exp (2 * (e.s : ℝ) ^ 2) := Real.one_le_exp (by positivity)
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_add]
      nlinarith
    have h2 : exp (2 * (e.s : ℝ) ^ 2 + 1) * exp (-((e.s : ℝ) ^ 3)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-((e.s : ℝ) ^ 3)))]
  obtain ⟨hw,hlose⟩ := lost_on_collapse G h le_rfl ht hc
  obtain ⟨u,y,ctl,hwin⟩ := hv G hw
  exact hwin (hlose refHom u y ctl)

lemma no_collapse [Compiler.Principle]
    (hw : w.Good) (hz : z.Good (w.P false))
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory G h hw hz) hd

lemma no_collapse_amp [Compiler.Principle]
    {F U} (ha : e.ValidAmp F U) (hw : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory_amp G ha h hw hz) hd

end OAI.NumberTheory.Transcendence.Mobile.Layout

namespace OAI.NumberTheory.Transcendence.Mobile

theorem MobilePrinciple.assemblyStep [Compiler.Principle] : MobilePrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse (e := e) hw hz hd

theorem AmpPrinciple.assemblyStep [Compiler.Principle] : AmpPrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc F U ha J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse_amp (e := e) ha hw hz hd

end OAI.NumberTheory.Transcendence.Mobile

end
end
end
