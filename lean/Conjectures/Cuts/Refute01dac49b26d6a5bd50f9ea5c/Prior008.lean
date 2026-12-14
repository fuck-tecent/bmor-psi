import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Perfect
import Mathlib.Order.Filter.AtTopBot.Basic
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior005
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.Vanishing.Stability
section
namespace OAI.NumberTheory.ABC.Vanishing

open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count

noncomputable section

namespace Stability

variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]

section
variable [CharP R p]

lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩

lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

end

variable {σ : Type*}

lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rw [mem_support_iff]
    change MvPolynomial.coeff (Shear.move b r m) ((Shear.send b r) P) ≠ 0
    rw [Shear.coeff_move_send]
    exact mem_support_iff.mp hm
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]

omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]

omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f

variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}

lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h

inductive Var | g | z | δ | y
open Var

def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0

omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity

def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y

lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw

lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])

def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0

variable [CharP R p]

lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]

lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by

  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)

lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h

def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0

lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _

lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g

theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h

end Stability

theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])

end

end OAI.NumberTheory.ABC.Vanishing
end

-- OpenAI math · OAI.NumberTheory.ABC.Zero.Statement
section
section

namespace OAI.NumberTheory.ABC.Zero

open OAI.NumberTheory.ABC.Witt Filter

def jump (a : ℕ) := (a + 1) * a

def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a

def Projection : Prop :=
  ∀ (s : ℕ) [NeZero s] (σ : Type) [Fintype σ] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP σ s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ g : MvPolynomial σ K, g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z : σ → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0

def BadBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ (8 * A) ^ (2 ^ s) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S

end OAI.NumberTheory.ABC.Zero
end
end
