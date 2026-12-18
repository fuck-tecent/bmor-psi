import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part043

open IntermediateField
open MvPolynomial

namespace Port322
section Source418
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence Tensor
variable {F X Y X' Y' : Type} [Field F] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_matrix {S : Type} (a b : S)
    (A : Matrix X Y F) (B : Matrix X' Y' F)
    (L : Matrix X' X F) (M : Matrix Y Y' F) (h : L * A * M = B) :
    ((Layout.atom a X).prod (Layout.atom b Y)).Res (fun p => A p.1 p.2)
      ((Layout.atom a X').prod (Layout.atom b Y')) (fun p => B p.1 p.2) := by
  subst B
  rw [Layout.res_iff]
  refine ⟨fun p => L p.2.1 p.1.1 * M p.1.2 p.2.2, Layout.Pure.mul ?_ ?_, ?_⟩
  · refine Layout.At.pure (s := a) ?_
    intro p q h
    dsimp only
    rw [h.1.1 rfl, h.2.1 rfl]
  · refine Layout.At.pure (s := b) ?_
    intro p q h
    dsimp only
    rw [h.1.2 rfl, h.2.2 rfl]
  · intro p
    rw [Matrix.mul_assoc, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem one_wire (n : ℕ) :
    (fun p : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) F) p.1 p.2)
      = wire _ F := by
  ext p
  rw [Matrix.one_apply, wire]
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UpperPrice.matrix (R : UpperPrice F) (a b : Plane) (T : Matrix X Y F) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * Real.log T.rank) := by
  obtain ⟨L,M,he⟩ := MatrixApprox.factor_rank T
  have h := R.wire a b (Fin T.rank)
  rw [← one_wire, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.res (res_matrix a b 1 T L M (by rw [Matrix.mul_one, he]))
omit [Fintype X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_zero_of_rank_eq_zero {T : Matrix X Y F} (h : T.rank = 0) : T = 0 := by
  exact MatrixApprox.LowRank.eq_zero (by simp [MatrixApprox.LowRank, h])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UpperPrice.matrix_of_rank_le (R : UpperPrice F) (a b : Plane)
    {T : Matrix X Y F} {r : ℝ} (h : T.rank ≤ Real.exp r) :
    R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
      (fun p => T p.1 p.2) (dist a b * r) := by
  by_cases hz : T.rank = 0
  · rw [eq_zero_of_rank_eq_zero hz]
    exact R.zero ..
  refine (R.matrix a b T).mono (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cold_val_matrix (H : ColdPrice F) (a b : Plane)
    (T : Matrix X Y F) (h : T.rank ≠ 0) :
    H.val ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = ↑(dist a b * Real.log T.rank) := by
  apply le_antisymm ((UpperPrice.ofCold_cheap H).mp ((UpperPrice.ofCold H).matrix a b T))
  obtain ⟨L,M,he⟩ := MatrixApprox.op_to_rank T
  have : NeZero T.rank := ⟨h⟩
  have hle := H.val_le_of_res (res_matrix a b T 1 L M he)
  rw [one_wire] at hle
  have hw := price_val_wire H.toPrice a b (Fin T.rank)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hw
  rw [← hw]
  exact hle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cold_real_matrix (H : ColdPrice F) (a b : Plane) (T : Matrix X Y F) :
    H.real ((Layout.atom a X).prod (Layout.atom b Y)) (fun p => T p.1 p.2)
      = dist a b * Real.log T.rank := by
  by_cases h : T.rank = 0
  · rw [h, Nat.cast_zero, Real.log_zero, mul_zero, eq_zero_of_rank_eq_zero h]
    exact H.real_zero ..
  rw [FlexPrice.real, cold_val_matrix H a b T h]
  rfl
end OAI.NumberTheory.ABC.Cost
end Source418
section Source419
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.UpperPrice
open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open Real (exp log)
variable {A L M T F : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]
variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R : UpperPrice F)
include R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cheap_horizontal (x y : Plane) {Z : A × L × M × T → F} {h : ℝ}
    (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cheap_vertical (x y : Plane) {Z : A × L × M × T → F} {v : ℝ}
    (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cheap_mid (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem move {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, tmul_apply, OAI.NumberTheory.Transcendence.Tensor.wire]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cheap_rectangle (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + s.t * v + log 2 + (log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  simpa only [dist_comm s.L0 s.A, s.dist_AL0, s.dist_M0T, one_mul,
    Nat.card_eq_fintype_card] using move R s.A s.T hc
end OAI.NumberTheory.ABC.Cost.UpperPrice
end
end Source419
section Source420
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (log exp)
variable (σ : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def thresh := σ.beta * σ.n / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def labelCost := 1001 * σ.n * σ.B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]
variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    letI := d.finD
    letI := r.finV
    letI := r.finB
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  let _ := d.finD
  let _ := r.finV
  let _ := r.finB
  let _ := d.inhD
  let _ := r.inhB
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    letI := d.finD
    letI := r.finV
    letI := r.finB
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  let _ := d.finD
  let _ := r.finV
  let _ := r.finB
  let _ := d.finMinus
  let _ := d.finPlus
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem aspect420 :
    letI := r.finV
    letI := r.finB
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  let _ := r.finV
  let _ := r.finB
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tailSpec : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  let _ := d.finD
  let _ := r.finV
  let _ := r.finB
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect420 d r))
end OAI.NumberTheory.ABC.Cost
end
end Source420
end Port322
namespace Port322
section Source471
section
namespace OAI.NumberTheory.ABC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def radical (n : ℕ) : ℕ := n.primeFactors.prod id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)
end OAI.NumberTheory.ABC
end
end Source471
section Source472
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b
namespace Triple
variable (t : Triple)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def val : Fin 3 → ℕ := ![t.a, t.b, t.c]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def H : ℝ := Real.log t.c
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def R : ℝ := Real.log (radical (t.a * t.b * t.c))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bpos : 0 < t.b := t.apos.trans_le t.ab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cpos : 0 < t.c := t.bpos.trans t.bc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k
namespace Param
variable (P : Param)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rho : ℝ := 1 / (P.s : ℝ) ^ 3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E : ℕ := ⌈3 / P.eps⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H
end Param
end OAI.NumberTheory.ABC.Rational
end
end
end Source472
section Source473
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial Port322.MvPolynomial
variable {σ : Type} {E : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def powIdx (x : Fin E) : ℕ := x.val + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Form (σ : Type) (E : ℕ) where
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  n : Fin 3 → Fin E → ℕ
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J
namespace Form
variable (F : Form σ E) (ε : ℝ) (T J : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (Port322.MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (Port322.MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl
end Form
end OAI.NumberTheory.ABC.Rational
end
end
end Source473
section Source474
section
namespace OAI.NumberTheory.ABC.Rational
variable {Row Col : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)
end OAI.NumberTheory.ABC.Rational
end
end Source474
section Source475
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial Port322.MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
namespace Param
variable (P : Param)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row :
    let _fm := @Mon.monFintype
    Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col :
    let _fm := @Mon.monFintype
    Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect :
    let _fm := @Mon.monFintype
    Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
      (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)
end Param
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t
end OAI.NumberTheory.ABC.Rational
end
end
end Source475
section Source476
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
namespace Digits
open MvPolynomial Port322.MvPolynomial Real
variable {σ : Type*} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_le (b : σ) (d : Fin n → σ) :
    let _np := mvSemi (σ := σ) (R := ℤ)
    ‖poly b d‖ ≤ n := by
  intro _np
  let _on := mvNormOne (σ := σ) (R := ℤ)
  refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
  intro j _
  exact (norm_mul_le ..).trans (by
    rw [norm_X, one_mul]
    exact (norm_pow_le ..).trans (by simp [norm_X]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def base (h : ℝ) : ℕ := ⌈exp h⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_le (h : ℝ) : (base h : ℝ) ≤ exp h + 1 :=
  (Nat.ceil_lt_add_one (exp_pos h).le).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma write (b : σ) (d : Fin n → σ) {h : ℝ} {m : ℕ}
    (hm : m < exp (n * h)) :
    ∃ c : Fin n → Fin (base h), ∀ z : σ → ℤ,
      z b = base h → (∀ j, z (d j) = (c j).val) → eval z (poly b d) = m := by
  have hm' : m < base h ^ n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hm.trans_le ?_
    rw [exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos h).le (Nat.le_ceil _) _
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨m, hm'⟩ : Fin (base h ^ n))
  have hc' := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at hc'
  refine ⟨c, fun z hb hd => ?_⟩
  simp only [poly, map_sum, map_mul, map_pow, eval_X, hb, hd]
  exact_mod_cast hc'
end Digits
end OAI.NumberTheory.ABC.Rational.Probes
end
end
end Source476
section Source477
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
variable (P : Param)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small
end Param
end OAI.NumberTheory.ABC.Rational
end
end
end Source477
section Source478
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
variable (P : Param)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num
variable {P} (c : P.Code)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_g (ℓ) (x) :
    let _np := Port322.MvPolynomial.mvSemi (σ := P.Axis) (R := ℤ)
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
end OAI.NumberTheory.ABC.Rational.Probes
end
end
end Source478
section Source479
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial Port322.MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Real
variable {E : ℕ} {ε : ℝ} {T J : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma quota'_le (hε : 0 ≤ ε) (x : Fin E) :
    quota' ε T J x ≤ powIdx x * T := by
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul, mul_comm _ (T : ℝ)]
  gcongr
  have : 0 ≤ 2 * ε * powIdx x := by positivity
  linarith
variable {σ : Type} (F : Form σ E)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma k_le_mu (hε : 0 ≤ ε) (ℓ) : F.k ℓ ≤ F.mu ε ℓ := by
  have hk : (F.k ℓ : ℝ) ≤ F.K := Nat.cast_le.mpr (F.k_le ℓ)
  unfold Form.mu
  split
  · subst ℓ
    have := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 / 2 + ε by positivity)
    linarith
  · exact hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mu_le (hε : ε ≤ 1 / 2) (ℓ) : F.mu ε ℓ ≤ F.K := by
  unfold Form.mu
  split
  · exact sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.k_le 0))) (sub_nonneg.mpr hε))
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma budget (hε : 0 ≤ ε) (hT : 0 < T) (ℓ) :
    (F.degH ε T J ℓ : ℝ) + F.L ε T J ℓ ≤
      (F.mu ε ℓ + 2) * T := by
  have hd : F.degH ε T J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota'_le hε x)
  have hd' : (F.degH ε T J ℓ : ℝ) ≤ F.mu ε ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F hε _) (by positivity)
  unfold Form.L
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma degree_h (ℓ) :
    (F.h ε T J ℓ).totalDegree ≤ F.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (F.deg ℓ x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_h (ℓ) (hg : let _np := mvSemi (σ := σ) (R := ℤ); ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) :
    let _np := mvSemi (σ := σ) (R := ℤ)
    ‖F.h ε T J ℓ‖ ≤ exp (F.degH ε T J ℓ) := by
  intro _np
  let _on := mvNormOne (σ := σ) (R := ℤ)
  let _md := mvNormed (σ := σ) (R := ℤ)
  unfold Form.h Form.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le Finset.univ (fun x => F.g ℓ x ^ quota' ε T J x)).trans ?_
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro x _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma norm_translate {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : let _np := mvSemi (σ := σ) (R := ℤ); ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    let _np := mvSemi (σ := σ) (R := ℤ)
    ‖translate z P‖ ≤ exp ((w + 3) * d) := by
  intro _np
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_S_le (hε : 0 ≤ ε) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : let _np := mvSemi (σ := σ) (R := ℤ); ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(F.S ε T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu ε ℓ + 2)) * T) := by
  let _np := mvSemi (σ := σ) (R := ℤ)
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, Form.S_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := budget (J := J) F hε hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))
end OAI.NumberTheory.ABC.Rational.Probes
end
end
end Source479
section Source480
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    let _fm := @Mon.monFintype
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  intro _fm
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _
variable (P : Param)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma J_lo (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma J_hi (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma k_bound : 10 ≤ P.k := by exact_mod_cast ten_le_k P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma axis_margin : 1 + 3 * card P.Axis + 2 * card P.Axis ≤ P.k ^ 3 := by
  rw [pow_succ]
  have := k_bound P
  have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [sq, axis_le P, Nat.mul_le_mul_left (P.k ^ 2) (k_bound P)]
variable {P} (c : P.Code) {T : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma L_hi (hT : P.k ^ 2 ≤ T) (ℓ) :
    (digitForm c).L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (digitForm c) P.epos.le (T_pos P hT) ℓ
  calc
    _ ≤ ((digitForm c).mu P.eps ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast K_rough c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ratio (hT : P.k ^ 2 ≤ T) :
    let _fm := @Mon.monFintype
    card ((digitForm c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis (P.J T)) := by
  intro _fm
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo P T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma fits (hT : P.k ^ 2 ≤ T) : P.Fits (digitForm c) T := by
  let _fm := @Mon.monFintype
  let _im := @Mon.monInhabited
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis (P.J T)) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi P T]
  have rat := ratio c hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))
end OAI.NumberTheory.ABC.Rational.Probes
end
end
end Source480
end Port322
namespace Port322
section Source398
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open OAI.NumberTheory.Transcendence Tensor Arith
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProductFormulaAt.sample_nonempty {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) {t : ℝ} (ht : 0 < t) (v : FinPlace K) :
    Nonempty (H.Sample i t v) := by
  classical
  obtain ⟨P, _⟩ := h (Layout.atom 0 Unit) (T := fun _ => 1)
    (fun e => one_ne_zero (congrFun e ())) (fun _ => isIntegral_one) {v} ht
  exact ⟨P ⟨v, Finset.mem_singleton_self v⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end Source398
section Source399
section
noncomputable section
open NumberField Function Filter
namespace OAI.NumberTheory.Transcendence.Arith
universe uK uL
variable {K : Type uK} {L : Type uL} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev galAction [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    letI := galAction (K := K) (L := L)
    g • w = w.comap (g.symm : L →+* L) := rfl
end Place
namespace FinPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev galAction [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := by
    let _ := Place.galAction (K := K) (L := L)
    exact Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := by
    let _ := Place.galAction (K := K) (L := L)
    exact Place.fin.inj (mul_smul g k (Place.fin v))
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    letI := galAction (K := K) (L := L)
    g • w = w.comap (g.symm : L →+* L) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)
end FinPlace
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CompletionUnits (v : Place K) : Type uK :=
  letI := @Place.completionNormedField.{uK}
  v.Completionˣ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def algebraUnits (v : Place K) : Kˣ →* v.CompletionUnits :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionAlgebra.{uK}
  Units.map (algebraMap _ _).toMonoidHom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionAlgebra.{uK}
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl
variable {i : K →+* L} {v : Place K} {w : Place L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mapUnits (h : w.comap i = v) : v.CompletionUnits →* w.CompletionUnits :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  Units.map (map i h).toMonoidHom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def normMap (h : w.comap i = v) : w.CompletionUnits →* v.CompletionUnits :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ord (x : (fin v).CompletionUnits) : ℤ :=
  letI := @Place.completionNormedField.{uK}
  (-(v.norm_eq_step x.ne_zero).choose)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_eq (x : (fin v).CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  letI := @Place.completionNormedField.{uK}
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_eq_iff (x : (fin v).CompletionUnits) (n : ℤ) :
    letI := @Place.completionNormedField.{uK}
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  let _nK := @Place.completionNormedField.{uK}
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_one : v.ord 1 = 0 := by
  let _nK := @Place.completionNormedField.{uK}
  simp [ord_eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_mul (x y : (fin v).CompletionUnits) : v.ord (x * y) = v.ord x + v.ord y := by
  let _nK := @Place.completionNormedField.{uK}
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ordHom : (fin v).CompletionUnits →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_surjective : Surjective v.ord := by
  let _nK := @Place.completionNormedField.{uK}
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def uniformizer : (fin v).CompletionUnits := (v.ord_surjective 1).choose
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source399
section Source400
section
noncomputable section
open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
universe uK uL uM
variable {K : Type uK} {L : Type uL} {M : Type uM} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev aboveFintype (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aboveNonempty (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finrank_eq (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_eq (h : w.comap i = v) :
    w.deg = v.deg * w.relDeg i := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  rw [deg_eq_mul_finrank i h, finrank_eq h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_weight_above (i : K →+* L) (v : Place K) :
    letI := aboveFintype i v
    ∑ w : Above i v, w.val.weight = v.weight := by
  let _ := aboveFintype i v
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    letI := aboveFintype (algebraMap K L) v
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  let _ := aboveFintype (algebraMap K L) v
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma denseRange_algebraUnits (v : Place K) :
    letI := @Place.completionNormedField.{uK}
    DenseRange v.algebraUnits := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_mapUnits (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    Continuous (mapUnits h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  Units.continuous_map (continuous_map i h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_mapUnits (h : w.comap i = v) (x : v.CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    (mapUnits h x : w.Completion) = map i h x :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_mapUnits (h : w.comap i = v) (x : v.CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  norm_map i h x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_injective (h : w.comap i = v) :
    Injective (mapUnits h) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionAlgebra.{uK}
  letI := @Place.completionAlgebra.{uL}
  Units.ext (map_algebraMap i h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.CompletionUnits) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  letI := @Place.completionNormedField.{uM}
  Units.ext (map_comp_apply i j h h' x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_id (v : Place K) (x : v.CompletionUnits) :
    mapUnits v.comap_id x = x :=
  letI := @Place.completionNormedField.{uK}
  Units.ext (DFunLike.congr_fun (map_id v) x.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.CompletionUnits) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  Units.ext (map_symm_apply_apply e h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coe_normMap (h : w.comap i = v) (x : w.CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) :=
  letI := @Place.completionNormedField.{uK}
  letI := @Place.completionNormedField.{uL}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_mapUnits (h : w.comap i = v) (x : v.CompletionUnits) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    letI := @Place.completionNormedField.{uM}
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _nM := @Place.completionNormedField.{uM}
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.CompletionUnits) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _nM := @Place.completionNormedField.{uM}
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_id (v : Place K) (x : v.CompletionUnits) :
    normMap v.comap_id x = x := by simpa [mapUnits_id, relDeg_id] using normMap_mapUnits v.comap_id x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.CompletionUnits) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]
end Place
section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
omit [FiniteDimensional F E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh
end norm
namespace Place
variable {i : K →+* L} {v : Place K} {w : Place L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_normMap (h : w.comap i = v) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    Continuous (normMap h) := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _tK := @Place.completionNontriviallyNormedField.{uK}
  let _cK := @Place.completionCompleteSpace.{uK}
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_normMap (h : w.comap i = v) (x : w.CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    letI := @Place.completionNormedField.{uL}
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  let _tK := @Place.completionNontriviallyNormedField.{uK}
  let _cK := @Place.completionCompleteSpace.{uK}
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_inv (x : (fin v).CompletionUnits) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_pow (x : (fin v).CompletionUnits) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_zpow (x : (fin v).CompletionUnits) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_div (x y : (fin v).CompletionUnits) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_eq_zero_iff (x : (fin v).CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by
  let _nK := @Place.completionNormedField.{uK}
  simp [ord_eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_nonneg_iff (x : (fin v).CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  let _nK := @Place.completionNormedField.{uK}
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_pos_iff (x : (fin v).CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  let _nK := @Place.completionNormedField.{uK}
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_ord :
    letI := @Place.completionNormedField.{uK}
    Continuous v.ord := by
  let _nK := @Place.completionNormedField.{uK}
  let _uK := @Place.completionUltraFin.{uK}
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma continuous_ordHom :
    letI := @Place.completionNormedField.{uK}
    Continuous v.ordHom :=
  letI := @Place.completionNormedField.{uK}
  v.continuous_ord
open scoped nonZeroDivisors in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  let _nK := @Place.completionNormedField.{uK}
  let _aK := @Place.completionAlgebra.{uK}
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_pow_deg (x : (fin v).CompletionUnits) :
    letI := @Place.completionNormedField.{uK}
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  let _nK := @Place.completionNormedField.{uK}
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))
variable {v} {w : FinPlace L} {i : K →+* L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma overField (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩
omit [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (overField (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).CompletionUnits) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).CompletionUnits) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  let _nK := @Place.completionNormedField.{uK}
  let _nL := @Place.completionNormedField.{uL}
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
end FinPlace
namespace Place
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aboveSubsingletonEquiv (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aboveSubsingletonId (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  aboveSubsingletonEquiv (.refl K) v
variable [Algebra K L] (g : Gal(L/K)) (w : Place L)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_smul_self :
    letI := Place.galAction (K := K) (L := L)
    (g • w).comap (g : L →+* L) = w :=
  letI := Place.galAction (K := K) (L := L)
  show (g⁻¹ • g • w) = w from inv_smul_smul ..
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_eq_iff (z : Place L) :
    letI := Place.galAction (K := K) (L := L)
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  letI := Place.galAction (K := K) (L := L)
  (eq_comm.trans (inv_smul_eq_iff ..).symm)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma base_smul :
    letI := Place.galAction (K := K) (L := L)
    (g • w).base = w.base :=
  letI := Place.galAction (K := K) (L := L)
  base_comap ..
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deg_smul :
    letI := Place.galAction (K := K) (L := L)
    (g • w).deg = w.deg := by
  let _G := Place.galAction (K := K) (L := L)
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weight_smul :
    letI := Place.galAction (K := K) (L := L)
    (g • w).weight = w.weight := by
  let _G := Place.galAction (K := K) (L := L)
  simp [weight, deg_smul]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_smul (x : L) :
    letI := Place.galAction (K := K) (L := L)
    (g • w).abv x = w.abv (g.symm x) :=
  letI := Place.galAction (K := K) (L := L)
  abv_comap ..
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_smul_apply (x : L) :
    letI := Place.galAction (K := K) (L := L)
    (g • w).abv (g x) = w.abv x := by
  let _G := Place.galAction (K := K) (L := L)
  simp [abv_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_smul :
    letI := Place.galAction (K := K) (L := L)
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  letI := Place.galAction (K := K) (L := L)
  ext fun x => by simp [abv_comap, abv_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relDeg_smul :
    letI := Place.galAction (K := K) (L := L)
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by
  let _G := Place.galAction (K := K) (L := L)
  simp [relDeg, deg_smul, comap_smul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev aboveGalAction (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) :=
  letI := Place.galAction (K := K) (L := L)
  { smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
    one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
    mul_smul s t _ := Subtype.ext (mul_smul s t _) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    letI := Place.galAction (K := K) (L := L)
    letI := Place.aboveGalAction (K := K) (L := L) v
    (g • z).val = g • z.val :=
  letI := Place.galAction (K := K) (L := L)
  letI := Place.aboveGalAction (K := K) (L := L) v
  rfl
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_fin (z : FinPlace L) :
    letI := Place.galAction (K := K) (L := L)
    letI := FinPlace.galAction (K := K) (L := L)
    g • fin z = fin (g • z) :=
  letI := Place.galAction (K := K) (L := L)
  letI := FinPlace.galAction (K := K) (L := L)
  rfl
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma smul_inf (z : InfinitePlace L) :
    letI := Place.galAction (K := K) (L := L)
    g • inf z = inf (g • z) :=
  letI := Place.galAction (K := K) (L := L)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.CompletionUnits) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.CompletionUnits) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]
end Place
namespace FinPlace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}
open Place
variable (i : K →+* L) (v : FinPlace K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, overField w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev aboveFintype : Fintype (Above i v) :=
  letI := Place.aboveFintype i (fin v)
  Fintype.ofEquiv _ (aboveEquiv i v).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aboveNonempty : Nonempty (Above i v) :=
  ⟨(aboveEquiv i v).symm (Place.aboveNonempty i (fin v)).some⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finite_comap : {w | comap i w = v}.Finite :=
  letI := FinPlace.aboveFintype i v
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_surjective : Surjective (comap i) := fun a =>
  ⟨_, (FinPlace.aboveNonempty i a).some.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩
variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_smul_self :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).comap (g : L →+* L) = w :=
  letI := FinPlace.galAction (K := K) (L := L)
  Place.fin.inj (Place.comap_smul_self g (fin w))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma comap_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  letI := FinPlace.galAction (K := K) (L := L)
  Place.fin.inj (Place.comap_smul g (fin w))
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma resPrime_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).resPrime = w.resPrime :=
  letI := FinPlace.galAction (K := K) (L := L)
  resPrime_comap ..
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma e_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).e = w.e := by
  let _H := FinPlace.galAction (K := K) (L := L)
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relE_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  let _H := FinPlace.galAction (K := K) (L := L)
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma f_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).f = w.f := by
  let _H := FinPlace.galAction (K := K) (L := L)
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma relF_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  let _H := FinPlace.galAction (K := K) (L := L)
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma absNorm_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  let _H := FinPlace.galAction (K := K) (L := L)
  simp [absNorm_eq, resPrime_smul, f_smul]
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abv_smul (x : L) :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).abv x = w.abv (g.symm x) :=
  letI := FinPlace.galAction (K := K) (L := L)
  Place.abv_smul g (fin w) x
open scoped Pointwise in
omit [NumberField K] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma asIdeal_smul :
    letI := FinPlace.galAction (K := K) (L := L)
    (g • w).asIdeal = g • w.asIdeal :=
  letI := FinPlace.galAction (K := K) (L := L)
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source400
section Source401
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
namespace Price
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl
end Price
namespace ColdPrice
variable [Finite X] {A : Type} [Field A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    letI := FinPlace.aboveFintype i v
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  let _ := Place.aboveFintype i v.place
  let _ := FinPlace.aboveFintype i v
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  let _fin := @FinPlace.aboveFintype.{0,0}
  let _ne := @FinPlace.aboveNonempty.{0,0}
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField
variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
namespace Tower
variable {I : Type} {F : I → Type} [∀ i, Field (F i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e
variable {u : Ultrafilter I} {φ : ∀ i, A → F i}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩
variable {K : Type} [Field K] [NumberField K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)
variable [∀ i, NumberField (F i)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩
variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht
  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h
  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)
  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩
end Tower
namespace Tower
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Stage.ne : Nonempty Stage := by
  have := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Stage.order : Preorder Stage := Preorder.lift Stage.field
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  letI := s.fd
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Stage.directed : letI := Stage.order; IsDirectedOrder Stage :=
  letI := Stage.order
  letI := @Stage.fd
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0
omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma grows_project (σ : A →+* ℂ) :
    letI := Stage.ne
    letI := Stage.order
    letI := Stage.directed
    Grows (Ultrafilter.of (atTop : Filter Stage)) (project σ) := by
  let _ne := Stage.ne
  let _ord := Stage.order
  let _dir := Stage.directed
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dite_eq_left (h x)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Stage.nf (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd
end Tower
open Tower
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let _ne := Stage.ne
  let _ord := Stage.order
  let _dir := Stage.directed
  let _nf := @Stage.nf
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end Source401
end Port322
namespace Port322
section Source481
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.PolyAction NumberField Real Filter
open Fintype (card)
variable {σ α : Type} {u E : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem compare_L [Finite α] (g : Plan σ α) (hu : 0 < u) :
    ∃ k : ℕ, 0 < k ∧ ∀ (T : ℕ) (a : α),
      g.L T (J u T) a + 1 ≤ k * (J u T + 1) := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun a => g.K a / (2*u) + 2 * (g.q a).totalDegree + 4)
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  refine ⟨k, Nat.cast_pos.mp ((le_max_right ..).trans_lt hk), fun T a => ?_⟩
  have hK := g.K_nn a
  have ht : (T : ℝ) ≤ ((J u T : ℝ) + 1) / (2*u) :=
    (le_div_iff₀' (by positivity)).mpr (Nat.lt_floor_add_one _).le
  apply (Nat.cast_le (α := ℝ)).mp
  unfold Plan.L
  push_cast
  have hc := (Nat.ceil_lt_add_one (a := g.K a * T + 2 * J u T * (g.q a).totalDegree)
    (by positivity)).le
  have hm := (hM a).trans ((le_max_left ..).trans hk.le)
  linear_combination
    hc + (g.K a) * ht + ((J u T : ℝ)+1) * hm +
    3 * (Nat.cast_nonneg (α := ℝ) (J u T)) +
    2 * (Nat.cast_nonneg (α := ℝ) (g.q a).totalDegree)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rowNonempty [Nonempty α] (g : Plan σ α) (T j : ℕ) : Nonempty (g.Row T j) :=
  letI := @Mon.monInhabited.{0}
  ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩
variable [Fintype α] [Nontrivial α]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Fits [Fintype σ] (g : Plan σ α) (u : ℝ) (n : ℕ) : Prop :=
  let _fm := @Mon.monFintype.{0}
  ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop, 1 ≤ J u T ∧
    card (g.Row T (J u T)) ≤ T ^ growth ∧
    card (Mon σ (J u T)) ≤ T ^ growth ∧
    log (card (g.Row T (J u T))) ≤ n + log (card (Mon σ (J u T)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem fits [Fintype σ] (g : Plan σ α) (hu : 0 < u) (hu' : u ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, Fits g u n := by
  let _fm := @Mon.monFintype.{0}
  let _im := @Mon.monInhabited.{0}
  let _rn := @rowNonempty
  obtain ⟨k, hk, hL⟩ := compare_L g hu
  let C := card α * k ^ card σ
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop C] with n hn
  refine ⟨card σ + 1, ?_⟩
  filter_upwards [eventually_ge_atTop C,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(2*u)))] with T hT hTu
  have hj : 1 ≤ J u T := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (div_le_iff₀' (by positivity)).mp hTu)
  have ratio : card (g.Row T (J u T)) ≤ C * card (Mon σ (J u T)) := by
    unfold C
    rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => Rational.Probes.compare_card σ hk (hL T a)
  have col : card (Mon σ (J u T)) ≤ T ^ card σ := by
    have := three_J_le_nat hu.le hu' T
    exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ']
  refine ⟨hj, ratio.trans (Nat.mul_le_mul hT col),
    col.trans (Nat.le_mul_of_pos_left _ (hc.trans_le hT)), ?_⟩
  refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
  rw [Nat.cast_mul, log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact add_le_add ((log_le_self (by positivity)).trans (Nat.cast_le.mpr hn)) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem gives {b : Scale} (seed : Seed b) [NeZero seed.s]
    (hu : 0 < u) (hu' : u ≤ 1/100)
    (halt : card α ≤ b.S) (hzeta : b.zeta ≤ u)
    (hd : E + 3 ≤ b.Cstar) (hr : b.rho ≤ u)
    (g : Plan seed.Axis α) (fits : let _fa := seed.axisFin; Fits g u b.n)
    (pts : Set (seed.Axis → ℤ)) (covers : g.Covered seed.s E u pts)
    (r : Fin b.N → ℝ) (pt : ∀ i, g.Point u seed.k (seed.H i) (seed.z i) (r i))
    (mem : ∀ i, seed.z i ∈ pts) :
    seed.GivesProbes ℚ := by
  classical
  let _fa := seed.axisFin
  let _da := seed.axisDec
  let _na := seed.axisNe
  let _dm := @Mon.monDecidableEq.{0}
  let _ps := @OAI.NumberTheory.Transcendence.Arith.Gauge.placeSystem.{0}
  let _wr := @Witt.W.ringData.{0}
  let _fm := @Mon.monFintype.{0}
  let _im := @Mon.monInhabited.{0}
  let _rn := @rowNonempty
  let sel := Finset.univ.image seed.z
  have hs (i) : seed.z i ∈ sel := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub : (sel : Set (seed.Axis → ℤ)) ⊆ pts := by
    intro _ hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    exact mem i
  obtain ⟨growth, hg⟩ := fits
  refine ⟨growth, ((covers sel sub).and_eventually
    (hg.and (eventually_ge_atTop (card seed.Axis)))).mono ?_⟩
  rintro T ⟨freq, ⟨hj, hrow, hcol, aspect⟩, hT⟩
  have pos (i) : 0 < T * seed.H i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT))
      ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  let first : α := Classical.ofNonempty
  let d : ProbeData ℚ b :=
    { Row := g.Row T (J u T)
      Col := Mon seed.Axis (J u T)
      Alt := α
      first := first
      another := exists_ne _
      halt := halt
      h := fun i => T * seed.H i
      h_pos := pos
      h_sep := by
        intro i j hij
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
      probe := fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast
      upper := fun i a v l m => by
        simpa only [Matrix.map_apply, map_intCast] using (pt i).upper hu hu' T hj a v l m
      saving := fun i => by
        obtain ⟨f, hf, hm, h⟩ := (pt i).saving hu hu' T hj
        refine ⟨f, hf, hm.trans (mul_le_mul_of_nonneg_right
          (neg_le_neg hzeta) (pos i).le), ?_⟩
        simpa only [Matrix.map_apply, map_intCast] using h
      disjoint := by
        intro i a ha l m hn m'
        rw [Matrix.map_apply, Plan.S, Matrix.of_apply] at hn ⊢
        by_cases he : l.1 = first
        · rw [ite_eq_right (he ▸ ha.symm), Int.cast_zero]
        · rw [ite_eq_right he, Int.cast_zero] at hn
          contradiction
      aspect := aspect }
  refine ⟨d, fun _ => rfl, hrow, hcol, freq.mono ?_⟩
  rintro p ⟨hp, Ψ, hlow, reps⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i a => (d.probe i a).map red) =
      fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast := by
    funext i a l m
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  refine g.certificate hu.le hu' hT (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity)) Ψ (hlow _ (hs target)) ?_
  intro a
  obtain ⟨R, hM, hE, hz⟩ := reps a
  exact ⟨R, hM, hE, fun i => hz _ (hs i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem separated {P : ℝ → Prop} (h : ∃ᶠ x in atTop, P x) (a b : ℝ) :
    ∃ H : ℕ → ℝ, (∀ i, a ≤ H i ∧ P (H i)) ∧ ∀ i j, i < j → b * H i ≤ H j := by
  refine exists_seq_of_forall_finset_exists (fun x => a ≤ x ∧ P x) (fun x y => b*x ≤ y)
    (fun s _ => ?_)
  obtain ⟨c, hc⟩ := Finite.exists_le (fun x : s => b*x)
  obtain ⟨x, hx, hle⟩ := (h.and_eventually (eventually_ge_atTop (max a c))).exists
  obtain ⟨ha, hc'⟩ := max_le_iff.mp hle
  exact ⟨x, ⟨ha, hx⟩, fun y hy => (hc ⟨y, hy⟩).trans hc'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem obstruction (h : FiniteObstruction) : Obstruction := by
  intro α _ _ s hne E u hs _ hu hu'
  obtain ⟨S, hS, halt, hs', hE, hsize⟩ := ((eventually_ge_atTop ((10 : ℝ)^10)).and
    ((eventually_ge_atTop (card α : ℝ)).and ((eventually_ge_atTop (s : ℝ)).and
    ((eventually_ge_atTop (E+3)).and (eventually_ge_atTop (1/u)))))).exists
  have h1 : 1 ≤ S := le_trans (by norm_num) hS
  filter_upwards [eventually_ge_atTop (exp (S^225))] with k hk
  intro σ _ _ g pts covers
  classical
  let Q := 2 ^ card σ
  have hq : card σ < Q := Nat.lt_two_pow_self
  have h2 : 2 ≤ Q := Nat.succ_le_of_lt (lt_of_le_of_lt Fintype.card_pos hq)
  have hd : ∃ᶠ n in atTop, Q^2 ∣ n := frequently_atTop.mpr fun m =>
    ⟨Q^2 * m, Nat.le_mul_of_pos_left _ (by positivity), dvd_mul_right ..⟩
  obtain ⟨n, hmult, hn, fit⟩ :=
    (hd.and_eventually ((eventually_ge_atTop 1).and (fits g hu hu'))).exists
  let b : Scale := ⟨S, hS, n, hn⟩
  by_contra! freq
  obtain ⟨H, hH, hsep⟩ := separated freq (max (k^2) (k * log (card σ))) b.separation
  choose z mem r pt using fun i => (hH i).2
  let seed : Seed b :=
    { s := s
      s_lo := hs
      s_hi := hs'
      Axis := σ
      Q := Q
      two_le_Q := h2
      power_two := ⟨_, rfl⟩
      card_le_Q := hq.le
      n_mult := hmult
      k := k
      k_lo := hk
      z := fun i => z i
      H := fun i => H i
      H_ge_sq := fun i => (max_le_iff.mp (hH i).1).1
      H_ge_log := fun i => (max_le_iff.mp (hH i).1).2
      H_sep := fun i j hij => hsep i j hij
      small := fun i => (pt i).small }
  let : NeZero seed.s := hne
  apply h b seed ℚ
  refine gives seed hu hu' halt ?_ ?_ ?_ g fit pts covers (fun i => r i)
    (fun i => pt i) (fun i => mem i)
  · exact (one_div_le (a := S) (by positivity) hu).mpr hsize
  · exact hE.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))
  · exact (one_div_le (a := S ^ 3) (by positivity) hu).mpr
      (hsize.trans (le_self_pow₀ h1 (by decide)))
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end Source481
end Port322
namespace Port322
section Source407
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.StackBound
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
variable {K α D V δ R : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Shape (α D V δ R : Type) := (α × D × V × δ) × R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev layout (A L M T : Plane) (α D V δ R : Type) :
    Layout Plane (Shape α D V δ R) :=
  ((Layout.atom A α).prod
    ((.atom L D : Layout Plane D).prod
      ((Layout.atom M V).prod (.atom T δ)))).prod (.atom T R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fee (A L M T : Plane) (α D δ : Type) : ℝ :=
  dist A L * Real.log (Nat.card α) +
  dist L M * Real.log (Nat.card D) +
  dist M T * Real.log (Nat.card δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def benchmark (A L M T : Plane) (α D δ R : Type) : ℝ :=
  fee A L M T α D δ + dist M T * Real.log (Nat.card R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Copied [Zero K] (z : Shape α D V δ R → K) (mask : D → α) : Prop :=
  ∀ a x v b i, z ((a, x, v, b), i) ≠ 0 → a = mask x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Balanced (mask : D → α) : Prop :=
  ∃ (I : Type) (_ : Finite I) (_ : Nonempty I) (e : D ≃ α × I), ∀ x, (e x).1 = mask x
variable [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasLeftInv [Fintype R] (p : Matrix R D K) : Prop :=
  ∃ q : Matrix D R K, q * p = 1
variable {E C : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Block [Fintype E] [Fintype R]
    (z : Shape α D V δ R → K) (mask : D → α) (out : E → δ)
    (e : Matrix E D K) (p : Matrix R C K) (idx : E → C → V) : Prop where
  entry : ∀ a x y c b i, z ((a, x, idx y c, b), i) =
    if a = mask x ∧ b = out y then e y x * p i c else 0
  bal_in : Balanced mask
  bal_out : Balanced out
  card_eq : Nat.card D = Nat.card E
  full_transport : HasLeftInv e
  full_probe : HasLeftInv p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Mirror (A L M T L' M' L₀ M₀ : Plane) : Prop where
  al : dist A L' = dist A L
  lm : dist L' M' = dist L M
  mt : dist M' T = dist M T
  l_mid : L₀ = (1 / 2 : ℝ) • L + (1 / 2 : ℝ) • L'
  m_mid : M₀ = (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • M'
  path : dist A T = dist A L₀ + dist L₀ M₀ + dist M₀ T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Spec : Prop :=
  ∀ {K α D V δ R : Type} [Field K]
    [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R]
    (P : PlanePrice (trivAV K)) (A L M T : Plane)
    (z : Shape α D V δ R → K) (mask : D → α),
    Copied z mask →
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) ∧
    ∀ {E C : Type} [Fintype E] [Finite C] [Nonempty C]
      {out : E → δ} {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
      {L' M' L₀ M₀ : Plane},
      Mirror A L M T L' M' L₀ M₀ → Block z mask out e p idx →
      (↑(benchmark A L M T α D δ R -
        2 * (fee A L M T α D δ - fee A L₀ M₀ T α D δ +
          dist M T * (Real.log (Nat.card R) - Real.log (Nat.card C)))) : WithBot ℝ) ≤
      P.val (layout A L M T α D V δ R) z
end OAI.NumberTheory.ABC.Cost.StackBound
end
end
end Source407

end Port322
