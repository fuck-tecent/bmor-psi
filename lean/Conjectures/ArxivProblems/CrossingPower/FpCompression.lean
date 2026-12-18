import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpGrammarProject
import Conjectures.ArxivProblems.CrossingPower.FpGrammarExpandStep
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal7
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostVerify

noncomputable section
open scoped BigOperators Classical
open Filter
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar

namespace CharPTensorPrice

/-- Fixed-scale schedule parameters for `T` rounds of characteristic-`p`
compression, mirroring `Diagonal.Grammar.Params.Plan` without dyadic tails. -/
structure FpPlan (p : ℕ) [Fact p.Prime] (θ : Params)
    (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : θ.a = 2 ^ (m + 1)
  reserve : 4 * θ.a * θ.K ≤ s.B 1
  initial : s.B m * 2 ^ (s.B t) ≤ 2 ^ (s.B (t + 1))
  basic : 12 * θ.K ≤ s.B (t + 1)
  coeff_bound : max 8 (Nat.clog 2 p) ≤ s.B (t + 1)
  buffer : θ.K * θ.q ^ θ.K ≤ s.B (t + 50)
  quota_bound : θ.quota z s 0 ≤ s.D
  labels :
    overhead θ.K e (Params.area m s s.T) (θ.cap t s s.T) (Params.dim s.T) ≤
      2 ^ (s.B (t + 1))
  patch (w : ℕ) : s.B (t + 1) ≤ w → FpCanExpand p θ.K w
  dimensions : Params.dim s.T ≤ s.B 1
  final_width : (θ.K + 1) * Params.width t s s.T + 3 ≤ s.B (t + 100)
  final_cap : θ.cap t s s.T ≤ 2 ^ (s.B 1)

namespace FpPlan

variable {p : ℕ} [Fact p.Prime] {θ : Params} {m z t : ℕ} {s : Scale} {e : ℕ}
variable (π : FpPlan p θ m z t s e)
include π

theorem quota_drop {r : ℕ} (hr : r < s.T) :
    θ.quota z s (r + 1) < θ.quota z s r := by
  have ha : 1 < θ.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  rw [Params.quota_step θ z s hr]
  simpa using Nat.mul_lt_mul_of_pos_right ha (θ.quota_pos z s (r + 1))

theorem quota_start : Params.terminals z s * s.B m ≤ θ.quota z s 0 := by
  rw [Params.quota, Nat.sub_zero, π.shrink, ← pow_mul, ← s.B_eq, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← s.B_add]
  exact s.B_mono (by omega)

theorem terminals_le_quota (r : ℕ) :
    4 * θ.a * θ.K * Params.terminals z s ≤ θ.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos θ.apos))

theorem basic_width (r : ℕ) : 12 * θ.K ≤ Params.width t s r :=
  π.basic.trans (Params.start_width t s r)

theorem width_ge_four (r : ℕ) : 4 ≤ Params.width t s r := by
  have hk := θ.kpos
  have hw := π.basic_width r
  omega

theorem width_pos (r : ℕ) : 0 < Params.width t s r :=
  lt_of_lt_of_le (by decide) (π.width_ge_four r)

theorem coeff_width (r : ℕ) : max 8 (Nat.clog 2 p) ≤ Params.width t s r :=
  π.coeff_bound.trans (Params.start_width t s r)

theorem buffer_le_cap (r : ℕ) : θ.K * θ.q ^ θ.K ≤ θ.cap t s r := by
  have h : s.B (t + 50) ≤ θ.cap t s r := by
    simpa [Params.cap] using θ.cap_mono t s (Nat.zero_le r)
  exact π.buffer.trans h

theorem labels_ok {r d : ℕ} (hr : r ≤ s.T) (hd : d ≤ Params.dim r) :
    overhead θ.K e (Params.area m s r) (θ.cap t s r) d ≤
      2 ^ (Params.width t s r) :=
  (overhead_mono (Params.area_mono _ _ hr) (θ.cap_mono _ _ hr)
    (hd.trans (Params.dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (Params.start_width _ _ _)))

theorem quota_le_D (r : ℕ) : θ.quota z s r ≤ s.D :=
  (θ.quota_anti z s (Nat.zero_le r)).trans π.quota_bound

theorem patch_double (r : ℕ) : FpCanExpand p θ.K (2 * Params.width t s r) :=
  π.patch _ (by have := Params.start_width t s r; omega)

end FpPlan

section RoundIdentities

theorem width_succ (t : ℕ) (s : Scale) (r : ℕ) :
    2048 * (2 * Params.width t s r) = Params.width t s (r + 1) := by
  unfold Params.width
  rw [pow_succ']
  ring

theorem cap_succ (θ : Params) (t : ℕ) (s : Scale) (r : ℕ) :
    (θ.K + 2) * θ.cap t s r = θ.cap t s (r + 1) := by
  unfold Params.cap
  rw [pow_succ']
  ring

theorem area_succ (m : ℕ) (s : Scale) (r : ℕ) :
    12 * Params.area m s r = Params.area m s (r + 1) := by
  unfold Params.area
  rw [pow_succ']
  ring

theorem dim_succ (r : ℕ) : Params.dim r + 4 = Params.dim (r + 1) := by
  unfold Params.dim
  omega

end RoundIdentities

section AsymptoticSlack

theorem p_const_cost (p : ℕ) : Params.Cost 1 (fun _ => p) :=
  Params.Cost.const p

theorem clog_const_cost (p : ℕ) : Params.Cost 1 (fun _ => Nat.clog 2 p) :=
  Params.Cost.const (Nat.clog 2 p)

theorem buffer_const_cost (θ : Params) :
    Params.Cost 1 (fun _ => θ.K * θ.q ^ θ.K) :=
  Params.Cost.const (θ.K * θ.q ^ θ.K)

theorem quota_tail_cost (θ : Params) (z : ℕ) :
    Params.Cost 8 (fun s => θ.a ^ s.T * (s.B z * s.B 1)) :=
  ((Params.Cost.const θ.a).powT).mul ((Params.Cost.B z).mul (Params.Cost.B 1))

theorem quota_slack (θ : Params) (z : ℕ) :
    ∀ᶠ s in Params.large, θ.quota z s 0 ≤ s.D := by
  filter_upwards [(quota_tail_cost θ z).close (by decide)] with s h
  have hN : 2 ^ (s.B 1) ≤ s.N :=
    Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))
  rw [Params.quota, Params.terminals, Nat.sub_zero, Scale.D, pow_two]
  exact le_of_eq_of_le (by ac_rfl) (Nat.mul_le_mul_left s.N (h.trans hN))

theorem final_width_slack (θ : Params) (t : ℕ) :
    ∀ᶠ s in Params.large, (θ.K + 1) * Params.width t s s.T + 3 ≤ s.B (t + 100) := by
  filter_upwards [Params.width_slack t (θ.K + 1) 3] with s h
  rw [add_comm]
  exact h.trans (s.B_mono (by omega))

theorem final_cap_slack (θ : Params) (t : ℕ) :
    ∀ᶠ s in Params.large, θ.cap t s s.T ≤ 2 ^ (s.B 1) :=
  (Params.cap_cost θ t).close (by decide)

theorem dim_end_slack :
    ∀ᶠ s in Params.large, Params.dim s.T ≤ s.B 1 := by
  filter_upwards [Params.dim_bound] with s h
  exact h.trans (Params.Cost.below s (by decide)).le

theorem overhead_with_p_cost (p : ℕ) (θ : Params) (m t e : ℕ) :
    Params.Cost 103 (fun s =>
      p * overhead θ.K e (Params.area m s s.T) (θ.cap t s s.T) (Params.dim s.T)) := by
  have area := Params.area_cost m
  have cap := Params.cap_cost θ t
  have one := Params.Cost.const 1
  have two := Params.Cost.const 2
  have profile :=
    (area.add one).mul (two.mul
      ((Params.Cost.const (θ.K + 1)).mul (((two.mul cap).add one).pow_aux Params.dim_bound)))
  have cert :=
    (((area.add area).add two).pow 1000).mul ((area.add two).pow e)
  have label := profile.mul cert
  have overh := (((label.mul ((label.mul (Params.Cost.const 4)).pow 4)).add two).pow θ.K)
  simpa [overhead] using (p_const_cost p).mul overh

theorem overhead_with_p_close (p : ℕ) (θ : Params) (m t e : ℕ) :
    ∀ᶠ s in Params.large,
      p * overhead θ.K e (Params.area m s s.T) (θ.cap t s s.T) (Params.dim s.T) ≤
        2 ^ (s.B 1) :=
  (overhead_with_p_cost p θ m t e).close (by decide)

end AsymptoticSlack

/-- Extract a uniform `FpPlan` above an eventual scale threshold `T` from
`FpPatchRule p` and fixed separator exponent `e`. -/
theorem fp_plan {p : ℕ} [Fact p.Prime] (θ : Params) (m z t e : ℕ)
    (ha : θ.a = 2 ^ (m + 1)) (patch : FpPatchRule p) :
    ∃ T : ℕ, ∀ s : Scale, T ≤ s.T → FpPlan p θ m z t s e := by
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp (patch θ.K)
  let wEff := max w₀ (max 8 (Nat.clog 2 p))
  suffices h : ∀ᶠ s in Params.large, FpPlan p θ m z t s e by
    obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨T, fun s hs => hT s.T hs s rfl⟩
  filter_upwards
    [Params.large_B (4 * θ.a * θ.K),
      Params.initial_slack m t,
      Params.large_B (12 * θ.K),
      Params.large_B wEff,
      Params.large_B (θ.K * θ.q ^ θ.K),
      quota_slack θ z,
      Params.label_slack θ m t e,
      dim_end_slack,
      final_width_slack θ t,
      final_cap_slack θ t]
    with s hres hini hbasic hwEff hbuf hdep hl hdim hwidth hcap
  have hb1 : s.B 1 ≤ s.B (t + 1) := s.B_mono (by omega)
  have hb50 : s.B 1 ≤ s.B (t + 50) := s.B_mono (by omega)
  have hw_patch : w₀ ≤ s.B (t + 1) :=
    ((le_max_left w₀ _).trans hwEff).trans hb1
  have hcoeff : max 8 (Nat.clog 2 p) ≤ s.B (t + 1) :=
    ((le_max_right w₀ _).trans hwEff).trans hb1
  refine ⟨ha, hres, hini, hbasic.trans hb1, hcoeff, hbuf.trans hb50, hdep,
    hl.trans (Nat.pow_le_pow_right (by decide) hb1), ?_, hdim, hwidth, hcap⟩
  intro w hw
  exact hw₀ w (hw_patch.trans hw)

end CharPTensorPrice

open scoped BigOperators Classical
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Grammar

namespace CharPTensorPrice

/-- Zero-slope initial cost gate on `Unit` with dummy `τ = ()`. -/
def fpInitGate : CostGate Unit where
  slope := fun _ => 0
  limit := fun _ => 0
  τ := ()

theorem fp_init_bundleMod {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    {b : I → ℕ} {n u : ℕ} (S : ∀ i, Slab (b i))
    (hb : ∀ i, 0 < b i) (hs : ∀ i, (S i).Small n u)
    (x : ∀ i, Fin (b i) → Bool) :
    (∏ i, ((S i).value (x i) : ZMod p)) =
      bundleMod (p := p) (fun i => Init.kit (S i) (hb i) (hs i)) fpInitGate x := by
  have ha : ∀ c : ∀ i, (Init.kit (S i) (hb i) (hs i)).Cfg (x i),
      fpInitGate.Accept 0 (∑ i, (Init.kit (S i) (hb i) (hs i)).cost (c i).rows) := by
    intro c d
    simp [Init.cost, fpInitGate]
  unfold bundleMod
  simp_rw [ha, ite_true]
  simp_rw [fun i => Init.value (S i) (hb i) (hs i), Int.cast_sum]
  rw [Fintype.prod_sum]

theorem fp_init_budgeted {I : Type} [Fintype I]
    {b : I → ℕ} {n u q N : ℕ} (S : ∀ i, Slab (b i))
    (hb : ∀ i, 0 < b i) (hs : ∀ i, (S i).Small n u)
    (x : ∀ i, Fin (b i) → Bool) (h : (∑ i, b i) * n ≤ N) :
    Budgeted (fun i => Init.kit (S i) (hb i) (hs i)) fpInitGate x 0 q N (fun _ => True) := by
  intro c _
  refine ⟨le_trans ?_ h, trivial⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (Init.mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))

/-- Inductive round invariant over a family of slabs `S : ∀ a, Slab (b a)`.
`D`, `G`, and `U` depend only on the round `r` and slab library `S`, never on
any particular bundle `(I, a, x)`. -/
structure FpStage (p : ℕ) [Fact p.Prime] (θ : Params) (m z t : ℕ) (s : Scale)
    {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)) (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ Params.dim r
  G : CostGate D
  slope_zero : ∀ d, G.slope d = 0
  limit : ∀ d, |G.limit d| ≤ s.D
  tau_limit : G.limit G.τ = 0
  U : ∀ a, Kit (b a) D
  tau_zero : ∀ a row, (U a).charge row G.τ = 0
  well (a : A) :
    Well (U a) θ.K (Params.width t s r) (θ.cap t s r) (Params.area m s r)
  exact_value {I : Type} [Fintype I] (a : I → A)
      (ha : ∑ i, b (a i) ≤ Params.terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) :
    (∏ i, ((S (a i)).value (x i) : ZMod p)) =
      bundleMod (p := p) (fun i => U (a i)) G x
  budget {I : Type} [Fintype I] (a : I → A)
      (ha : ∑ i, b (a i) ≤ Params.terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) :
    Budgeted (fun i => U (a i)) G x 0 θ.q (θ.quota z s r) (fun _ => True)

instance instFiniteFpStageD {p : ℕ} [Fact p.Prime] {θ : Params} {m z t : ℕ} {s : Scale}
    {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)} {r : ℕ}
    (u : FpStage p θ m z t s S r) : Finite u.D := u.finite

theorem FpStage.gateOK {p : ℕ} [Fact p.Prime] {θ : Params} {m z t : ℕ} {s : Scale}
    {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)} {r : ℕ}
    (u : FpStage p θ m z t s S r) (a : A) :
    FpGateOK (u.U a) u.G (Params.dim r) s.D :=
  ⟨u.finite, u.dim_le, u.limit, u.slope_zero, u.tau_limit, u.tau_zero a⟩

namespace FpPlan

variable {p : ℕ} [Fact p.Prime] {θ : Params} {m z t : ℕ} {s : Scale} {e : ℕ}
variable {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)}
variable (π : FpPlan p θ m z t s e)
include π

theorem start (hb : ∀ a, 0 < b a) (hs : ∀ a, (S a).Small (s.B m) (s.B t)) :
    Nonempty (FpStage p θ m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [Params.dim]
    G := fpInitGate
    slope_zero := fun _ => rfl
    limit := fun _ => by simp [fpInitGate]
    tau_limit := rfl
    U := fun a => Init.kit (S a) (hb a) (hs a)
    tau_zero := fun _ _ => rfl
    well := fun a => ?_
    exact_value := fun a _ x =>
      fp_init_bundleMod (fun i => S (a i)) (fun i => hb (a i)) (fun i => hs (a i)) x
    budget := fun a ha x => ?_
  }⟩
  · simpa [Params.width, Params.area] using
      Init.well (K := θ.K) (Z := θ.cap t s 0) (S a) (hb a) (hs a) π.initial
  · exact fp_init_budgeted (fun i => S (a i)) (fun i => hb (a i)) (fun i => hs (a i)) x
      ((Nat.mul_le_mul_right _ ha).trans π.quota_start)

theorem advance [HasPanelCert] [HasOpenLift] [SparseGenus]
    {r : ℕ} (hr : r < s.T) (u : FpStage p θ m z t s S r)
    (hb : ∀ a, b a ≤ Params.area m s r)
    (sep : SepScheme (Params.area m s r) θ.rate θ.K)
    (hsep : Nat.card sep.alphabet ≤ (Params.area m s r + 2) ^ e) :
    Nonempty (FpStage p θ m z t s S (r + 1)) := by
  let := u.finite
  choose L ref ready using fun a =>
    reset (u.well a) (π.width_ge_four r) (hb a) sep hsep (π.labels_ok hr.le u.dim_le)
  let refines a := Classical.choice (ref a)
  choose cat hcat using fun a =>
    FpCatalog.catalog (p := p) θ (ready a) le_rfl (π.patch_double r)
  let G' := fpExtendGate u.G (θ.quota z s r)
  refine ⟨{
    D := u.D ⊕ Fin 4
    dim_le := ?_
    G := G'
    slope_zero := fun _ => rfl
    limit := ?_
    tau_limit := rfl
    U := fun a => (cat a).output.full
    tau_zero := fun a row => FpCatalog.output_tau_zero θ (hcat a) u.G (θ.quota z s r) row
    well := ?_
    exact_value := ?_
    budget := ?_
  }⟩
  · rw [Nat.card_sum, Nat.card_fin, ← dim_succ]
    exact Nat.add_le_add_right u.dim_le 4
  · rintro (d | i)
    · exact u.limit d
    · change |if i.val = 0 then (θ.quota z s r : ℤ) else 0| ≤ s.D
      split
      · have hq : (θ.quota z s r : ℤ) ≤ s.D := by exact_mod_cast π.quota_le_D r
        simpa using hq
      · simp
  · intro a
    have hw' := (hcat a).well (by have := π.width_pos r; omega)
      (by have := π.basic_width r; omega) (π.buffer_le_cap r)
    rwa [width_succ, cap_succ, area_succ] at hw'
  · intro I _ a ha x
    have hval := u.exact_value a ha x
    have href := project_bundleMod (p := p) (fun i => refines (a i)) u.G x
    have hbud := (u.budget a ha x).of_proj (fun i => (refines (a i)).toProj)
    have hcharge : ∀ i d j, (cat (a i)).charge d j = fpTariff d.cost (d.mass θ.q) :=
      fun i d j => (hcat (a i)).charge d j
    have hold : ∀ i row,
        ((L (a i)).rule row).Small (1000 * (θ.K + 1) * (2 * Params.width t s r)) :=
      fun i row => ((ready (a i)).small row).mono (by nlinarith)
    have hnew : ∀ i d j v,
        (((cat (a i)).alt d j).rule v).Small (1000 * (θ.K + 1) * (2 * Params.width t s r)) :=
      fun i d j v => ((hcat (a i)).alt d j).small v
    have hcons := FpStep.global_conservation (p := p) (θ := θ)
      (fun i => cat (a i)) hcharge (fun i => (hcat (a i)).exact) hold hnew
      u.G (θ.quota z s r) hbud
    exact hval.trans (href.symm.trans hcons)
  · intro I _ a ha x
    have hcharge : ∀ i d j, (cat (a i)).charge d j = fpTariff d.cost (d.mass θ.q) :=
      fun i d j => (hcat (a i)).charge d j
    have hshrink : ∀ i d j,
        4 * θ.a * ((cat (a i)).alt d j).mass θ.q ≤
          d.mass θ.q + 4 * θ.a * θ.K * d.terms + θ.rate * d.k :=
      fun i d j => ((hcat (a i)).alt d j).shrink
    have ht : 4 * θ.a * θ.K * ∑ i, b (a i) ≤ θ.quota z s r :=
      (Nat.mul_le_mul_left _ ha).trans (π.terminals_le_quota r)
    have hbud := FpStep.budgeted (θ := θ)
      (fun i => cat (a i)) hcharge hshrink u.G (θ.quota z s r) (θ.quota z s (r + 1))
      ht (θ.quota_step z s hr).le (x := x)
    intro c hc
    exact ⟨(hbud c hc).1, trivial⟩

theorem finish (u : FpStage p θ m z t s S s.T) :
    Nonempty (FpCompression p s z t S) := by
  let := u.finite
  refine ⟨{
    D := u.D
    dim := u.dim_le.trans π.dimensions
    gate := u.G
    slope_zero := u.slope_zero
    limit := u.limit
    tau_limit := u.tau_limit
    kit := fun a => (u.U a).trim
    tiny := fun a => (u.well a).tiny_trim π.final_width π.final_cap
    tau_zero := fun a row => refines_tau_zero (u.U a).trimRefines u.G.τ (u.tau_zero a) row
    exact_value := ?_
    bounds := ?_
  }⟩
  · intro I _ a ha x
    have hval := u.exact_value a ha x
    have href := project_bundleMod (p := p) (fun i => (u.U (a i)).trimRefines) u.G x
    exact hval.trans href.symm
  · intro I _ a ha x c hc
    have hb := (u.budget a ha x).of_proj (fun i => (u.U (a i)).trimRefines.toProj) c hc
    rw [θ.quota_end z s] at hb
    exact (size_le_volume θ.qpos c).trans hb.1

theorem compress [HasPanelCert] [HasOpenLift] [SparseGenus]
    (sep : ∀ n, ∃ s : SepScheme n θ.rate θ.K, Nat.card s.alphabet ≤ (n + 2) ^ e)
    (hb : ∀ a, 0 < b a) (hs : ∀ a, (S a).Small (s.B m) (s.B t)) :
    Nonempty (FpCompression p s z t S) := by
  suffices h : ∀ r ≤ s.T, Nonempty (FpStage p θ m z t s S r) from
    π.finish (Classical.choice (h s.T le_rfl))
  intro r hr
  induction r with
  | zero => exact π.start hb hs
  | succ r ih =>
    obtain ⟨u⟩ := ih (by omega)
    obtain ⟨sp, hsp⟩ := sep (Params.area m s r)
    refine π.advance hr u ?_ sp hsp
    intro a
    calc
      b a ≤ Nat.card (S a).V := by
        simpa using Nat.card_le_card_of_injective _ (S a).panel.root_injective
      _ ≤ s.B m := (hs a).size
      _ ≤ Params.area m s r := by
        simpa [Params.area] using Params.area_mono m s (Nat.zero_le r)

end FpPlan

/-- Parameterized Stage 3 compression theorem taking the baseline structural
typeclasses explicitly. -/
theorem patch_to_compression_with_inst {p : ℕ} [Fact p.Prime]
    [HasPanelCert] [HasOpenLift] [SparseGenus] [HasSeparator]
    (h : FpPatchRule p) :
    FpHasCompression p := by
  intro m z t _
  obtain ⟨K, e, hK, sep⟩ := HasSeparator.scheme (12 * 2 ^ (m + 1))
  let θ : Params := ⟨2 ^ (m + 1), K, 0, Nat.pow_pos (by decide), hK⟩
  obtain ⟨T, hT⟩ := fp_plan θ m z t e rfl h
  exact ⟨T, fun s hs _ _ _ hb hsmall => (hT s hs).compress sep hb hsmall⟩

/-- Complete proof of characteristic-p compression (`patch_to_compression_proved`), instantiating
the baseline structural assembly steps just like `Interfaces.plane_charZero`. -/
theorem patch_to_compression_proved {p : ℕ} [Fact p.Prime]
    (h : FpPatchRule p) :
    FpHasCompression p := by
  let : HasNames := HasNames.assemblyStep
  let : HasPanelCert := HasPanelCert.assemblyStep
  let : HasOpenLift := HasOpenLift.assemblyStep
  let : SparseGenus := SparseGenus.assemblyStep
  let : HasSeparator := HasSeparator.assemblyStep
  exact patch_to_compression_with_inst h

end CharPTensorPrice
