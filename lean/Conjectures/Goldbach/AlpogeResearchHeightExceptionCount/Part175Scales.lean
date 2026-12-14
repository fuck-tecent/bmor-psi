import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part062Shuttle
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part047RamificationMean
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part094Span
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part170ErrorBounds
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part173Extension

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.SignedSums
section

/-!
# Encoding signed combinations

We arrange `r` before the digit parameter, then take the input heights
sufficiently large relative to field costs.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open Encoding Real NumberField

private theorem signed_house {L Axis : Type} [Field L] [NumberField L] [Fintype Axis]
    {B : ℝ} {z : Axis → 𝓞 L} {α : Axis → ℤ}
    (hc : Fintype.card Axis ≤ B) (ha : ∀ x, |α x| = 1)
    (hz : ∀ x (v : InfinitePlace L), v (z x : L) ≤ exp (2 * B)) (v : InfinitePlace L) :
    v (((∑ x, (α x : 𝓞 L) * z x : 𝓞 L) : L)) ≤ exp (3 * B) := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ _x : Axis, exp (2 * B) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast, ← Int.cast_abs, ha,
        Int.cast_one, one_mul]
      exact (v.norm_embedding_eq _).le.trans (hz x v)
    _ = (Fintype.card Axis : ℝ) * exp (2 * B) := by simp
    _ ≤ exp B * exp (2 * B) :=
      mul_le_mul_of_nonneg_right (hc.trans (by linarith [add_one_le_exp B])) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private theorem bump {L : Type} [Field L] [NumberField L]
    {s r : ℕ} {y : 𝓞 L} {J A B : ℝ} (e : Encoded s r y J A) (h : A ≤ B) :
    Encoded s r y J B := by
  obtain ⟨D, hs, H, hl, hu, p, hd, hn, rest⟩ := e
  exact ⟨D, hs, H, hl, hu.trans h, p, hd, hn.trans (by gcongr), rest⟩

theorem light (h : Encoding.ConstantJetBound) {s : ℕ} (hs : 2 ≤ s) {u : ℝ} (hu : 0 < u) :
    ∃ r : ℕ, 0 < r ∧
    ∀ (k : ℝ), 0 < k → ∀ (Axis : Type) [Fintype Axis] [Nonempty Axis],
      ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
        (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L) (z : Axis → 𝓞 K) (H : ℝ),
        (∀ x, f (y x) = z x) →
        (∀ x (v : InfinitePlace L), v (y x : L) ≤ exp (2 * H / k)) →
        C * cost u L ≤ H →
        1 ≤ H / k ∧
          ∀ α : Axis → ℤ, (∀ x, |α x| = 1) →
            Encoded s r (∑ x, (α x : 𝓞 K) * z x) (3 * (H / k)) (H / k) := by
  obtain ⟨r, hr, A, hA, encode⟩ := h s hs u hu
  refine ⟨r, hr, ?_⟩
  intro k hk Axis _ _
  let n : ℝ := Fintype.card Axis
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := Axis)
  refine ⟨(A + n) * k, ?_⟩
  intro K L _ _ _ _ f y z H e house hh
  have cost₁ : 1 ≤ cost u L := one_le_cost L hu.le
  have hb : (A + n) * cost u L ≤ H / k := by
    rwa [le_div_iff₀ hk, mul_right_comm]
  have ha : A * cost u L ≤ H / k :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by linarith)) (by positivity)) hb
  have hc : n ≤ H / k :=
    (show n ≤ A + n by linarith).trans
      ((le_mul_of_one_le_right (by positivity) cost₁).trans hb)
  refine ⟨hn.trans hc, ?_⟩
  intro α hα
  simp_rw [← e, ← map_intCast f, ← map_mul, ← map_sum]
  apply encoded_map
  apply bump _ ha
  exact encode L _ _ (by linarith)
    (signed_house hc hα (by rwa [← mul_div_assoc]))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Synchronization
section

/-!
# Synchronization

Reduce connectivity to shuttle availability for the two individual
stages. Use product lengths as in Main.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero s] {K : Type} [Field K]

/-- Shuttle of polynomial length at all large `q`. -/
def Served (shape : Shape d s) (a : ℝ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → G d (𝓞 K)) (y : κ → G d (𝓞 K))
    (fee : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape a q →
    ∃ D ≤ q ^ e, Shuttle K P x y (fee q) ℓ D

/-- Connectivity from individually available shuttles. -/
theorem connect [NeZero d]
    {σ : Scale} {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K}
    {shape : Shape d s}
    {Minus Plus : Type} [Fintype Minus] [Fintype Plus] [Nonempty Minus] [Nonempty Plus]
    {start : Minus → G d (𝓞 K)} {hub : Plus → G d (𝓞 K)}
    {feeStart : ℕ → ℝ} {feeHub : Fin σ.N → ℕ → ℝ}
    (h₁ : Served shape σ.a start hub feeStart (exp (-σ.lam * σ.B)))
    (h₂ : ∀ i j, Served shape σ.a hub (fun x => hub x * central d (y i j))
      (feeHub i) (exp (-σ.kappa * σ.B)))
    (budget₁ : log (Fintype.card Minus) ≤ σ.B)
    (budget₂ : log (Fintype.card Plus) ≤ σ.cmask * σ.B)
    (budget : ∀ i q, feeHub i q + feeStart q ≤ σ.zeta * σ.gamma / 4 * q * H i) :
    Connected σ H y shape := by
  obtain ⟨e₀, h₁⟩ := h₁
  choose e he using fun ij : Fin σ.N × Fin σ.n => h₂ ij.1 ij.2
  refine ⟨e₀ + ∑ ij, e ij, ?_⟩
  filter_upwards [h₁, eventually_all.mpr he] with q h₁ he P hp
  obtain ⟨d₀, le₀, sh₀⟩ := h₁ P hp
  choose len le sh using fun ij => he ij P hp
  -- Synchronize on the product length.
  let D := d₀ * ∏ ij, len ij
  have hD : 0 < D := mul_pos sh₀.pos (Finset.prod_pos fun ij _ => (sh ij).pos)
  have : NeZero D := ⟨hD.ne'⟩
  have dv : d₀ ∣ Fintype.card (Fin D) := by rw [Fintype.card_fin]; exact dvd_mul_right ..
  have dl (ij) : len ij ∣ Fintype.card (Fin D) := by
    rw [Fintype.card_fin]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij)) _
  -- Extract transports.
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (sh₀.left.trans dv)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (sh₀.right.trans dv)
  obtain ⟨via, hv⟩ := (sh₀.ride dv hm hp).forward
  choose leg hl using fun i j => ((sh (i, j)).ride (dl (i, j)) hp hp).forward
  refine ⟨{
    D := Fin D
    Minus, Plus, minus, plus, start, hub, via, leg
    minus_even := hm
    plus_even := hp
    minus_log := budget₁
    plus_log := budget₂
    feeStart := feeStart q
    feeHub := fun i => feeHub i q
    via_good := hv
    leg_good := hl
    cheap := fun i => budget i q }, ?_⟩
  change Fintype.card (Fin D) ≤ _
  rw [Fintype.card_fin, pow_add, ← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul le₀ (Finset.prod_le_prod fun ij _ => le ij)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Scales
section

/-!
# Two scales

We capture in `Pair` the key sizes needed to build the two-stage
transport. Use scale X for the start box and scale Y for the hub box.
Both must be within the mask budgets from WJ and make leakage
sufficiently small. As in WJ, for a fixed packet group (`d` here) we can
meet these demands by choosing X, Y to have roughly appropriate powers
of the master scale parameter S. The estimates here abstract away from
the digit and polarization data of WJ's `ABC.Assembly.Plan`, and target
the leakage of Main `prop:central` at scale Y in place of the
expand–match–contract leakage.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC Real

/-- Choice of two box scales. -/
structure Pair (d : ℕ) (S X Y : ℝ) : Prop where
  pos : 0 < d
  plenty : 64 * d ≤ S
  start : X = S ^ 196
  grid : ∃ r : ℕ, Y = (1 + 1 / (8 * d : ℝ)) ^ r * X
  lo : S ^ 214 ≤ Y
  hi : Y ≤ S ^ 215

theorem exists_pair {d : ℕ} {S : ℝ} (hd : 0 < d) (h : 64 * d ≤ S) :
    ∃ X Y, Pair d S X Y := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hS : 1 ≤ S := by linarith
  set c := 1 + 1 / (8 * d : ℝ)
  have hc : 1 < c := lt_add_of_pos_right _ (by positivity)
  have hc' : c ≤ S := by
    have : 1 / (8 * d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    dsimp [c]
    linarith
  obtain ⟨r, hl, hu⟩ := exists_nat_pow_near (one_le_pow₀ (n := 18) hS) hc
  refine ⟨S ^ 196, c ^ (r+1) * S ^ 196, hd, h, rfl, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [show 214 = 18 + 196 from rfl, pow_add]
    gcongr
  · rw [show 215 = 18 + 1 + 196 from rfl, pow_add S (18+1) 196, pow_succ S 18, pow_succ c]
    gcongr

namespace Pair

variable {d : ℕ} {S X Y : ℝ} {σ : Scale}

theorem inScale (p : Pair d S X Y) : d ≤ S := by
  linarith [p.plenty]

theorem one_le (p : Pair d S X Y) : 1 ≤ S :=
  le_trans (by exact_mod_cast p.pos) p.inScale

theorem thresholdX (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ X := by
  rw [p.start, ← pow_mul]
  exact pow_le_pow_right₀ p.one_le (by decide)

theorem thresholdY (p : Pair d S X Y) : (S ^ 7) ^ 8 ≤ Y := by
  rw [← pow_mul]
  exact (pow_le_pow_right₀ p.one_le (by decide : 7*8 ≤ 214)).trans p.lo

theorem cardThreshold (p : Pair d S X Y) : (d : ℝ) ^ 4 ≤ (S ^ 7) ^ 8 := by
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) p.inScale _).trans
    (pow_le_pow_right₀ p.one_le (by decide))

theorem d_le (p : Pair d S X Y) : d ≤ S ^ 7 :=
  p.inScale.trans (le_self_pow₀ p.one_le (by decide))

theorem Y_nonneg (p : Pair d S X Y) : 0 ≤ Y :=
  le_trans (by have := p.one_le; positivity) p.lo

theorem budgetX (p : Pair d σ.S X Y) : 4 * d ^ 3 * X ≤ σ.B := by
  rw [Scale.B_eq]
  calc
    _ = 4 * ((d : ℝ) ^ 3 * σ.S ^ 196) := by rw [p.start, mul_assoc]
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 196) := by
      have := σ.S_pos
      gcongr
      exact p.inScale
    _ ≤ σ.S ^ 200 := by
      rw [← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)

theorem budgetY (p : Pair d σ.S X Y) : 4 * d ^ 3 * Y ≤ σ.cmask * σ.B := by
  rw [mul_assoc, Scale.cmask, Scale.B_eq]
  calc
    _ ≤ 4 * (σ.S ^ 3 * σ.S ^ 215) := by
      have := σ.S_pos
      have := p.Y_nonneg
      gcongr
      · exact p.inScale
      · exact p.hi
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact σ.mul_power_le (by norm_num) (by decide)

theorem leakageX (p : Pair d σ.S X Y) :
    exp (-X / (64 * d)) ≤ exp (-σ.lam * σ.B) := by
  rw [exp_le_exp, neg_div, neg_mul, neg_le_neg_iff]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), p.start]
  calc
    _ ≤ σ.lam * σ.B * σ.S :=
      mul_le_mul_of_nonneg_left p.plenty (mul_nonneg σ.lam_pos.le σ.B_pos.le)
    _ = _ := by
      rw [Scale.lam, Scale.B_eq]
      field_simp

theorem leakageY (p : Pair d σ.S X Y) :
    8 * exp (-Y / (64 * d)) ≤ exp (-σ.kappa * σ.B) := by
  have c : 8 ≤ exp 7 := by linarith [add_one_le_exp 7]
  apply (mul_le_mul_of_nonneg_right c (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, neg_div, neg_mul, ← sub_eq_add_neg,
    sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le]
  have := p.pos
  have := σ.S_pos
  rw [le_div_iff₀ (by positivity), Scale.kappa, Scale.B_eq, ← pow_add]
  apply le_trans _ p.lo
  calc
    _ ≤ 8 * σ.S ^ 211 * σ.S := by
      gcongr
      · change 7 + σ.S ^ 211 ≤ _
        linarith only [one_le_pow₀ (n := 211) p.one_le]
      · exact p.plenty
    _ ≤ σ.S ^ 214 := by
      rw [mul_assoc, ← pow_succ]
      exact σ.mul_power_le (by norm_num) (by decide)

end Pair

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

end
end
