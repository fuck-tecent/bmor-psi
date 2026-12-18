import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.ArxivProblems.CrossingPower.FpAlgebra
import Conjectures.ArxivProblems.CrossingPower.FpPatchCut
import Conjectures.ArxivProblems.CrossingPower.FpPatchDecoder
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal7

/- Stage 2a: Energy induction over ZMod p to straighten any bounded-load Polygon
   into a short ZMod p sum of zero-exponent narrow Pieces. -/
noncomputable section
open scoped BigOperators Classical
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Patch Diagonal.Crossing

namespace CharPTensorPrice

variable {p : ℕ} [Fact p.Prime]

section Separability

def FpSeparableAt {X : Space} (S : Slice) (g : X.el → ZMod p) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y

lemma separableAt_toZMod {X : Space} {S : Slice} {g : X.el → ℤ}
    (hg : SeparableAt S g) : FpSeparableAt (p := p) S (fun x => (g x : ZMod p)) :=
  fun x y => by dsimp; rw [← Int.cast_mul, ← Int.cast_mul, hg x y]

lemma fpSeparableAt_mask {X : Space} {S : Slice} {g : X.el → ZMod p}
    (hg : FpSeparableAt S g) (P : X.el → Prop) [DecidablePred P]
    (h : ∀ x y, P x → P y → P (X.mix S x y)) :
    FpSeparableAt S (fun x => if P x then g x else 0) := by
  intro x y
  have hiff : P (X.mix S x y) ∧ P (X.mix S y x) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨a, b⟩
      simpa [Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a)
    · rintro ⟨a, b⟩
      exact ⟨h _ _ a b, h _ _ b a⟩
  beta_reduce
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and, hg x y, hiff]

lemma fpSeparableAt_trace {X Y : Space} {S : Slice} {g : (X.prod Y).el → ZMod p}
    (hg : FpSeparableAt S g) :
    FpSeparableAt S (fun x : X.el => ∑ y : Y.el, g (x, y)) := by
  intro x x'
  let σ (q : Y.el × Y.el) := (Y.mix S q.1 q.2, Y.mix S q.2 q.1)
  have hs : Function.Involutive σ := fun ⟨_, _⟩ => by simp [σ, Space.mix_mix]
  beta_reduce
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (hs.toPerm σ) _ _ (fun q => (hg (x, q.1) (x', q.2)).symm)

end Separability

section ThinBase

lemma fp_interval_span {N w s C : ℕ} {P : Polygon N w s} (h : P.Small C)
    {a b k : ℕ} (hk : (N*N)*k ≤ w) (hall : Allowed (P.web.Fat k) a b) :
    FpSpanned (p := p) (fun x : Bdy w s => (P.eval x : ZMod p)) (100*w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let kernel (t : P.web.Tag S) z : ZMod p := if good t z then (P.g z : ZMod p) else 0
  let part (t : P.web.Tag S) (x : Bdy w s) : ZMod p := ∑ y : P.Ω.el, kernel t (x, y)
  have sep t : FpSeparableAt S (kernel t) :=
    fpSeparableAt_mask (separableAt_toZMod (P.sep S)) (good t) (fun _ _ => P.web.rect)
  have sp (x y : Bdy w s) :
      splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine fp_spanned_of_decomp part ?_ ?_ ?_
  · intro x
    unfold Polygon.eval part
    rw [Int.cast_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x, y)
    · simp only [hy, ite_true, kernel, good]
      rw [Finset.sum_eq_single (P.web.tag S (x, y))]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · intro ht
        exact absurd (Finset.mem_univ _) ht
    · simp [kernel, good, hy]
  · intro t x y
    rw [sp, sp]
    exact (fpSeparableAt_trace (sep t)) x y
  · rw [Web.card_tag]
    refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
    have ha := h.load a
    have hb := h.load b
    omega

lemma fp_thin_polygon {N w s C : ℕ} {P : Polygon N w s} (h : P.Small C)
    {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hplan : Noncrossing (P.web.Fat k)) :
    FpThin (p := p) (fun x : Bdy w s => (P.eval x : ZMod p)) (100*w) (List.ofFn id) := by
  refine fp_thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => fp_interval_span h hk ha)
  rintro _ _ ⟨e, rfl, rfl, _⟩
  exact e.lt

end ThinBase

section Straighten

/-- Exact ZMod p expansion of a Polygon by narrow zero-exponent disk Pieces. -/
def FpExact (p : ℕ) [Fact p.Prime] {N w s : ℕ} (P : Polygon N w s) (d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).e = 0) ∧
    (∀ i v, ((t i).rule v).Small (1000*w)) ∧
    ∀ x : Bdy w s, (P.eval x : ZMod p) = ∑ i, ((t i).eval (encode x) : ZMod p)

lemma fpExact_of_noncrossing {N w s C k d : ℕ} {P : Polygon N w s}
    (hP : P.Small C) (hs : 0 < s) (hsN : s ≤ N)
    (hw : max 8 (Nat.clog 2 p) ≤ w) (hkN : (N*N)*k ≤ w)
    (hplan : Noncrossing (P.web.Fat k)) :
    FpExact p P d := by
  obtain ⟨t, he, hsmall, heval⟩ :=
    decoder_disk_proved (p := p) hs hw (fun x => (P.eval x : ZMod p))
      (fp_thin_polygon hP hkN hs hsN hplan)
  refine ⟨Fin 1, inferInstance, fun _ => t, ?_, fun _ => he, fun _ v => hsmall v, fun x => ?_⟩
  · simpa using Nat.one_le_two_pow
  · simpa using (heval x).symm

lemma fpExact_combine {N w s r d d₁ d₂ : ℕ} {P : Polygon N w s}
    (Q : Fin r → Polygon N w s)
    (ha : ∀ i, FpExact p (Q i) d₂)
    (hp : ∀ x : Bdy w s, (P.eval x : ZMod p) = ∑ i, ((Q i).eval x : ZMod p))
    (hr : r ≤ 2^d₁) (hd : d₁ + d₂ ≤ d) :
    FpExact p P d := by
  choose I fin t hc he hsmall eq using ha
  refine ⟨Sigma I, inferInstance, fun q => t q.1 q.2, ?_, fun q => he q.1 q.2,
    fun q v => hsmall q.1 q.2 v, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    refine (Nat.mul_le_mul_right _ hr).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hd
  · rw [hp x, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => eq i x

omit [Fact p.Prime] in
lemma term_small_one_of_lt_p {k : ℕ} (t : Term k)
    (he : t.e = 0) (hk : Nat.clog 2 p ≤ k)
    (ht₁ : ∀ x a b, |t.t₁ x a b| < p)
    (ht₂ : ∀ x a b, |t.t₂ x a b| < p)
    (ht₃ : ∀ x a b, |t.t₃ x a b| < p)
    (ht₄ : ∀ x a b, |t.t₄ x a b| < p) :
    t.Small 1 := by
  have hp : (p : ℤ) ≤ 2 ^ (1 * k) := by
    have h1 : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by decide) p
    have h2 : 2 ^ Nat.clog 2 p ≤ 2 ^ (1 * k) :=
      Nat.pow_le_pow_right (by decide) (by simpa using hk)
    exact_mod_cast h1.trans h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [he]
  · intro x a b; exact (ht₁ x a b).le.trans hp
  · intro x a b; exact (ht₂ x a b).le.trans hp
  · intro x a b; exact (ht₃ x a b).le.trans hp
  · intro x a b; exact (ht₄ x a b).le.trans hp

lemma fpSpot_step {N w s k C r d d₁ d₂ : ℕ} {P : Polygon N w s}
    (spt : P.Spot k) (hP : P.Small C) (hk : k ≤ w)
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small 1)
    (hcross : ∀ x₁ x₂ x₃ x₄ : Label k,
      (if x₁ = x₃ ∧ x₂ = x₄ then (1 : ZMod p) else 0) =
        ∑ i, ((t i).contract x₁ x₂ x₃ x₄ : ZMod p))
    (ih : ∀ Q : Polygon N w s,
      Q.Small (C + 8) → Q.energy + k ≤ P.energy → FpExact p Q d₂)
    (hr : r ≤ 2^d₁) (hd : d₁ + d₂ ≤ d) :
    FpExact p P d := by
  choose Q hQ he eq using fun i => spt.child (t i) hk hP (ht i)
  refine fpExact_combine Q (fun i => ih (Q i) (by simpa using hQ i) (he i)) ?_ hr hd
  intro x
  rw [spt.eval_test x, Int.cast_sum]
  have htest (y : P.Ω.el) :
      (spt.test (x, y) : ZMod p) = ∑ i, (spt.resolved (t i) (x, y) : ZMod p) := by
    unfold Polygon.Spot.test Polygon.Spot.resolved
    by_cases hxy : spt.a (x, y) = spt.c (x, y) ∧ spt.b (x, y) = spt.d (x, y)
    · simpa [hxy] using hcross (spt.a (x, y)) (spt.b (x, y)) (spt.c (x, y)) (spt.d (x, y))
    · simpa [hxy] using hcross (spt.a (x, y)) (spt.b (x, y)) (spt.c (x, y)) (spt.d (x, y))
  calc
    (∑ y : P.Ω.el, ((spt.kernel (x, y) * spt.test (x, y) : ℤ) : ZMod p))
        = ∑ y : P.Ω.el, (spt.kernel (x, y) : ZMod p) * ∑ i, (spt.resolved (t i) (x, y) : ZMod p) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Int.cast_mul, htest y]
    _ = ∑ y : P.Ω.el, ∑ i, (spt.kernel (x, y) : ZMod p) * (spt.resolved (t i) (x, y) : ZMod p) := by
          refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ y : P.Ω.el, ((spt.kernel (x, y) * spt.resolved (t i) (x, y) : ℤ) : ZMod p) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Int.cast_mul]
    _ = ∑ i, ((Q i).eval x : ZMod p) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [eq i x, Int.cast_sum]

private theorem fp_depth_lemma (cross : FpCrossingRule p) (N J : ℕ)
    (hJ : 0 < J) (hN : N*N ≤ J) (depth : ℕ) :
    ∀ (C D : ℕ), 0 < D → ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → P.energy < depth * (w/J) →
        FpExact p P (w/D) := by
  induction depth with
  | zero =>
    intro C D _
    exact Eventually.of_forall fun _ _ _ _ _ _ hen => absurd hen (by simp)
  | succ depth ih =>
    intro C D hD
    have hcross := cross (D * 2) (by omega)
    have hchild := ih (C + 8) (D * 2) (by omega)
    filter_upwards [(tendsto_div_const J hJ).eventually hcross,
      hchild, eventually_ge_atTop (J * max 8 (Nat.clog 2 p))] with w hw child hge
    intro s hs hsN P hP hen
    let k := w / J
    have hk : k ≤ w := Nat.div_le_self w J
    have hm : max 8 (Nat.clog 2 p) ≤ k := (Nat.le_div_iff_mul_le hJ).mpr (by simpa [mul_comm] using hge)
    have hmw : max 8 (Nat.clog 2 p) ≤ w := hm.trans hk
    by_cases plan : Noncrossing (P.web.Fat k)
    · have hkN : (N * N) * k ≤ w :=
        (Nat.mul_le_mul_right k hN).trans (Nat.mul_div_le w J)
      exact fpExact_of_noncrossing hP hs hsN hmw hkN plan
    obtain ⟨spt⟩ := Polygon.spot plan
    obtain ⟨r, t, hr, he, ht₁, ht₂, ht₃, ht₄, htest⟩ := hw
    have htsmall : ∀ i, (t i).Small 1 := fun i =>
      term_small_one_of_lt_p (t i) (he i) ((le_max_right 8 (Nat.clog 2 p)).trans hm)
        (ht₁ i) (ht₂ i) (ht₃ i) (ht₄ i)
    have kd : k / (D * 2) ≤ w / (D * 2) := Nat.div_le_div_right hk
    refine fpSpot_step (d₂ := w / (D * 2)) spt hP hk t htsmall htest ?_ hr ?_
    · intro Q hQ drop
      rw [Nat.succ_mul] at hen
      exact child s hs hsN Q hQ (Nat.add_lt_add_iff_right.mp (drop.trans_lt hen))
    · change k / (D * 2) + w / (D * 2) ≤ w / D
      rw [← Nat.div_div_eq_div_mul w] at kd ⊢
      omega

/-- Main Stage 2a theorem: any bounded-load Polygon straightens over ZMod p
    into a short sum of narrow zero-exponent disk Pieces. -/
theorem fp_straighten (cross : FpCrossingRule p) (N C : ℕ) :
    ∀ᶠ w in atTop,
      ∀ s : ℕ, 0 < s → s ≤ N →
      ∀ P : Polygon N w s, P.Small C → FpExact p P w := by
  let J := N * N + 1
  have hJ : 0 < J := Nat.succ_pos _
  let cap := (N * N) * (32 * (N * N))
  filter_upwards [fp_depth_lemma cross N J hJ (Nat.le_succ _) (cap * (2 * J) + 1)
    C 1 (by decide), eventually_ge_atTop J] with w h hw
  intro s hs hsN P hP
  have he : P.energy < (cap * (2 * J) + 1) * (w / J) := calc
    _ ≤ (N * N) * (32 * w * (N * N)) := energy_le P.web hP.load
    _ = cap * w := by unfold cap; ring
    _ ≤ cap * (2 * J) * (w / J) := by
      rw [mul_assoc cap]
      exact Nat.mul_le_mul_left _ (div_lower w J hJ hw)
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.div_pos hw hJ)
  simpa using h s hs hsN P hP he

end Straighten

end CharPTensorPrice

/- Stage 2b: Apply the out-of-range boundary mask and prove CharPTensorPrice.crossing_to_patch
   completely. -/
open scoped BigOperators Classical
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open Diagonal Diagonal.Patch

namespace CharPTensorPrice

section BoundaryMask

/-- Any boundary assignment outside `[0, 2^w)^2` makes a `w`-small partition vanish. -/
theorem partition_vanishes_outside {V : Type} [Finite V] {s w : ℕ}
    (G : Map V) (r : V → LocalRule) (hr : ∀ v, (r v).Small w)
    (leg : Fin s → Dart V) (x : Fin s → ℕ × ℕ) (hx : ¬ Legal w x) :
    G.partition r leg x = 0 := by
  rw [← mask_id w r leg hr, partition_mask, ite_eq_right hx]

/-- Every masked output Piece vanishes identically outside `[0, 2^w)^2`. -/
theorem piece_masked_vanishes_outside {s w : ℕ} (t : Piece s)
    (x : Fin s → ℕ × ℕ) (hx : ¬ Legal w x) :
    (t.masked w).eval x = 0 := by
  simp only [Piece.masked, Piece.eval, partition_mask, ite_eq_right hx]

/-- Masking preserves `e = 0` and `LocalRule.Small (1000 * w)`. -/
theorem piece_masked_preserves {s w : ℕ} (t : Piece s)
    (he : t.e = 0) (hs : ∀ v, (t.rule v).Small (1000 * w)) :
    (t.masked w).e = 0 ∧ ∀ v, ((t.masked w).rule v).Small (1000 * w) :=
  ⟨he, fun v => mask_small w t.rule t.leg v (hs v)⟩

end BoundaryMask

/-- Proved replacement for `StageInterfaces.crossing_to_patch` completely. -/
theorem crossing_to_patch_proved {p : ℕ} [Fact p.Prime]
    (h : FpCrossingRule p) : FpPatchRule p := by
  classical
  intro K
  filter_upwards [fp_straighten h (4 * K) K] with w straighten
  intro V _ hK G r hr s hs leg hinj _
  have hsK : s ≤ 4 * K := leg_bound hK hinj
  obtain ⟨P, hp, pe⟩ := initial hK G r hr leg hinj
  obtain ⟨I, _, u, hc, he, hu, eq⟩ := straighten s hs hsK P hp
  let σ := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => (u (σ i)).masked w,
    hc.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun i => (piece_masked_preserves (u (σ i)) (he _) (hu _)).1,
    fun i v => (piece_masked_preserves (u (σ i)) (he _) (hu _)).2 v,
    fun x => ?_⟩
  by_cases hx : Legal w x
  · obtain ⟨y, rfl⟩ := to_bdy w x hx
    rw [← pe y, eq y, ← σ.sum_comp (fun i => ((u i).eval (encode y) : ZMod p))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Piece.masked, Piece.eval, partition_mask, ite_eq_left hx]
  · rw [partition_vanishes_outside G r hr leg x hx, Int.cast_zero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [piece_masked_vanishes_outside (u (σ i)) x hx, Int.cast_zero]

end CharPTensorPrice
