import Conjectures.Erdos.Oai14Beal.NumericsPart01
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CyclicPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Erdos.Oai14Beal.KleinPart03
import Conjectures.Erdos.Oai14Beal.Mordell
import Conjectures.Erdos.Oai14Beal.MordellExclusion
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
open OAI.NumberTheory.Beal.Numerics

/- OAI/NumberTheory/Beal/Mordell/Reduction.lean -/
section
namespace OAI.NumberTheory.Beal.Mordell

open UpperHalfPlane

private theorem hermite {v w : ℂ} {d : ℝ}
    (hw : w.im * v.re - w.re * v.im = d) (hd : 0 < d) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * (Complex.normSq (p.1 * v + p.2 * w)) ^ 2 ≤ 4 * d ^ 2 := by
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hw
    exact hd.ne hw
  have hi : (w / v).im = d / Complex.normSq v := by
    rw [Complex.div_im, ← sub_div, hw]
  let z : ℍ := ⟨w / v, hi.symm ▸ div_pos hd (Complex.normSq_pos.mpr hv)⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨(g 1 1, g 1 0), (g 0 1, g 0 0), ?_, ?_⟩
  · simpa only [det, Matrix.det_fin_two, mul_comm] using g.property
  · have hx := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    have hz : z.im = _ := hi
    rw [ModularGroup.im_smul_eq_div_normSq, hz, div_div, div_pow, ← mul_div_assoc,
      le_div_iff₀ (pow_pos (mul_pos (Complex.normSq_pos.mpr hv)
        (normSq_denom_pos _ z.im_ne_zero)) _), ← map_mul, ModularGroup.denom_apply] at hx
    rw [show v * (g 1 0 * (z : ℂ) + g 1 1) = g 1 1 * v + g 1 0 * w by
          change v * (_ * (w / v) + _) = _
          field_simp
          ring] at hx
    exact hx

namespace Cubic

private theorem real_root {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ r, f.F r = 0 ∧ 0 < f.H r := by
  let u (x : ℝ) := f.F (x, 1 - x ^ 2)
  have hc : Continuous u := by unfold u F; fun_prop
  have hv : 0 ∈ Set.uIcc (u (-1)) (u 1) := by
    rw [show u (-1) = -u 1 by unfold u F; ring, Set.mem_uIcc]
    grind
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn hv
  let r := (x, 1 - x ^ 2)
  change f.F r = 0 at hx
  refine ⟨r, hx, ?_⟩
  have hs := hf.syzygy r
  rw [hx, zero_pow (by decide), mul_zero, add_zero] at hs
  have hb := hf.bracket r (-1, x)
  rw [hx, show det r (-1, x) = 1 by unfold det r; ring] at hb
  apply (show Odd 3 by decide).pow_pos_iff.mp
  rw [← hs]
  exact sq_pos_of_ne_zero (by grind)

private theorem short_bounds {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) {r p : ℝ × ℝ}
    (hr : f.F r = 0) (hh : 0 < f.H r)
    (hq : 3 * (f.h r p ^ 2 + |f.disc| * det r p ^ 2) ^ 2 ≤ 4 * |f.disc| * f.H r ^ 2) :
    3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let u := f.h r p ^ 2
  let v := f.disc * det r p ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : |v| = |f.disc| * det r p ^ 2 := by rw [abs_mul, abs_sq]
  rw [← hv] at hq
  have hu' : u = f.H r * f.H p + v := f.dot_sq r p
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    apply le_trans _ hq
    rw [mul_assoc, ← mul_pow, mul_comm (f.H p), ← sub_eq_iff_eq_add.mpr hu']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sq_abs]
    gcongr
    simpa [abs_of_nonneg hu] using abs_sub u v
  have he : |f.disc| * f.F p ^ 2 * f.H r ^ 3 ≤ 2 * (u + |v|) ^ 3 := by
    calc
      _ = |v| * (3 * u + v) ^ 2 := by
        rw [hv, hu']
        have hb := hf.bracket r p
        have hs := hf.syzygy r
        rw [hr] at hb hs
        dsimp only [v]
        clear * - hb hs
        grobner
      _ ≤ |v| * (3 * u + |v|) ^ 2 := by
        rw [← sq_abs]
        gcongr
        simpa [abs_of_nonneg hu] using abs_add_le (3 * u) v
      _ ≤ _ := by
        have k : 0 ≤ (u - |v|) ^ 2 * (2 * u + |v|) := by positivity
        linear_combination k
  change 3 * (u + |v|) ^ 2 ≤ _ at hq
  apply le_of_mul_le_mul_right _ (show 0 < |f.disc| ^ 2 * f.H r ^ 6 by positivity)
  linear_combination 27 * (pow_le_pow_left₀ (by positivity) he 2) +
    4 * (pow_le_pow_left₀ (by positivity) hq 3)

private theorem short_real {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * f.H (p.1, p.2) ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F (p.1, p.2) ^ 4 ≤ 256 * |f.disc| := by
  obtain ⟨r, hr, hh⟩ := real_root hf hz
  let e (t : ℝ × ℝ) : ℂ := ⟨f.h r t, √|f.disc| * det r t⟩
  obtain ⟨p, q, hp, hq⟩ := hermite (v := e (1, 0)) (w := e (0, 1))
    (d := √|f.disc| * f.H r) (by dsimp [e, H, h, det]; grobner) (by positivity)
  refine ⟨p, q, hp, short_bounds hf hz hr hh ?_⟩
  have he : p.1 * e (1, 0) + p.2 * e (0, 1) = e (p.1, p.2) := by
    apply Complex.ext <;> simp [e, h, det] <;> grobner
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), he, Complex.normSq_apply] at hq
  simpa [e, ← pow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), mul_assoc] using hq

private theorem short {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ 0 ≤ f.F p ∧ 0 ≤ det p q ^ 3 * f.G p ∧
      3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let r : Cubic ℝ := ⟨f.a, f.b, f.c, f.d, f.B⟩
  have hv : r.Valid := by dsimp [r, Valid]; unfold Valid at hf; exact_mod_cast hf
  have hz' : r.disc = f.disc := by simp [r, disc, A, C]
  obtain ⟨p, q, hdet, hp⟩ := short_real hv (hz'.symm ▸ by exact_mod_cast hz)
  have hp' : 3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
    rw [hz'] at hp
    dsimp [r, H, h, F, A, C] at hp ⊢
    exact_mod_cast hp
  have aux (x : ℤ) : ∃ k : ℤ, k ^ 2 = 1 ∧ 0 ≤ k * x := by
    rcases le_total 0 x with h|h
    · exact ⟨1, by decide, by simpa⟩
    · exact ⟨-1, by decide, by simpa⟩
  obtain ⟨i, hi, hiF⟩ := aux (f.F p)
  let u := (i * p.1, i * p.2)
  obtain ⟨j, hj, hjG⟩ := aux (f.G u)
  let v := (i * j * q.1, i * j * q.2)
  have hd : det u v = j := by
    unfold det at *
    dsimp only [u, v]
    grobner
  have huF : f.F u = i * f.F p := by dsimp [F, u]; grobner
  have huH : f.H u = f.H p := by dsimp [H, h, u]; grobner
  refine ⟨u, v, ?_⟩
  rw [hd, show j ^ 3 = j by grobner, huF, huH, mul_pow,
    show i ^ 4 = 1 by grobner, one_mul]
  exact ⟨hj, hiF, hjG, hp'⟩

private theorem pos_b {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0)
    (ha : f.a = 0) (hg : 0 ≤ f.g) : 0 < f.b := by
  apply lt_of_le_of_ne
  · apply (show Odd 3 by decide).pow_nonneg_iff.mp
    rw [show f.b ^ 3 = f.g by unfold g A; grobner]
    exact hg
  · intro hb
    apply hz
    unfold Valid at hf
    rw [ha, ← hb, zero_mul, zero_mul] at hf
    simp [disc, A, ha, ← hb, show f.B = 0 by omega]

private theorem rem (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ k : ℤ, 0 ≤ x + k * y ∧ x + k * y < y := by
  refine ⟨-(x / y), ?_⟩
  rw [show x + -(x / y) * y = x % y by
        linear_combination -Int.emod_add_mul_ediv x y]
  exact ⟨Int.emod_nonneg _ hy.ne', Int.emod_lt_of_pos _ hy⟩

theorem Valid.reduce {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
  obtain ⟨p, q, hd, hF, hG, h1, h2⟩ := short hf hz
  refine ⟨p, ?_⟩
  have mk (k : ℤ) (hshear :
      let f' := f.trans p (combo p q (k, 1))
      (0 ≤ f'.b ∧ f'.b < f'.a) ∨ (f'.a = 0 ∧ 0 ≤ f'.c ∧ f'.c < 2 * f'.b)) :
      ∃ q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
    have he : det p (combo p q (k, 1)) = det p q := by unfold det combo; grobner
    refine ⟨combo p q (k, 1), he.symm ▸ hd, ⟨?_, ?_, ?_, hshear⟩⟩
    · simpa only [hf.trans_g, he] using hG
    · simpa only [hf.trans_A, hf.trans_disc, he, hd, one_pow, one_mul] using h1
    · simpa only [trans_a, hf.trans_disc, he, hd, one_pow, one_mul] using h2
  change 0 ≤ (f.trans p q).a at hF
  rcases hF.eq_or_lt with ha|ha
  · have hb : 0 < (f.trans p q).b := pos_b (hf.trans_valid p q)
      (by simpa [hf.trans_disc, hd]) ha.symm (by simpa only [hf.trans_g])
    obtain ⟨k, hk⟩ := rem (f.trans p q).c (mul_pos (by decide : (0:ℤ) < 2) hb)
    refine mk k (.inr ⟨ha.symm, ?_⟩)
    simpa [trans_shear_b, trans_shear_c, ← ha] using hk
  · obtain ⟨k, hk⟩ := rem (f.trans p q).b ha
    exact mk k (.inl (by simpa only [trans_shear_b, trans_a] using hk))

end Cubic

end OAI.NumberTheory.Beal.Mordell

end

/- OAI/NumberTheory/Beal/Cyclic/DegreeTwelve.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure DegreeTwelve : Prop where
  bound {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    60 ≤ logHt T N Q →
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3
  lt {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    max N Q ≤ 2*T →
    max T (max N Q) < 2^206
  sharp {T N Q : ℕ} : PrimitiveSum T N Q → Full 3 T → Full 4 N → Full 4 Q →
    256*N ≤ Q →
    max T (max N Q) < 2^191

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Mordell/Descent.lean -/
section
namespace OAI.NumberTheory.Beal.Mordell

open Cubic

private theorem lift {x y z T : ℤ} (hy : y ^ 2 = x ^ 3 + z * T ^ 2) (hcop : IsCoprime x (T ^ 2))
    (hT : T ≠ 0) :
    ∃ f : Cubic ℤ, f.Valid ∧ f.disc = z ∧ f.a = T ∧ f.A = x := by
  obtain ⟨s, u, hu⟩ := hcop
  let b := s * y
  let c' := s ^ 2 * z - u * x * (s * x + 1)
  let B' := -u * y
  let f : Cubic ℤ := ⟨T, b, c' * T, b * c' - 2 * B', B' * T⟩
  have hv : f.Valid := by dsimp [Valid, f]; grobner
  have hx : f.A = x := by dsimp [A, f, b, c']; grobner
  have hg : f.g = y := by rw [g, hx]; dsimp [f, b, B']; grobner
  refine ⟨f, hv, ?_, rfl, hx⟩
  have hs := hv.syzygy (1, 0)
  rw [F_one, H_one, G_one, hx, hg, hy] at hs
  exact mul_right_cancel₀ (pow_ne_zero 2 hT) (add_left_cancel hs.symm)

private theorem inverse {p q : ℤ × ℤ} (hd : det p q ^ 2 = 1) :
    ∃ t, IsCoprime t.1 t.2 ∧ combo p q t = (1, 0) := by
  refine ⟨(q.2 * det p q, -p.2 * det p q), ⟨p.1, q.1, ?_⟩, ?_⟩
  · unfold det at *
    grobner
  · unfold combo det at *
    apply Prod.ext <;> grobner

theorem descent (exclude : Exclusion) : Problem := by
  intro x y z m hz hm hzsmall hxsmall hcop hy
  have hz' : 0 < |z| := by omega
  have he : z ^ (2 * m) = (|z| ^ m) ^ 2 := by rw [← abs_pow, sq_abs, mul_comm, pow_mul]
  rw [pow_succ' z, he] at hy
  obtain ⟨f, hv, hdisc, ha, hx⟩ := lift hy (he ▸ hcop.pow_right) (pow_ne_zero _ hz'.ne')
  obtain ⟨p, q, hd, hn⟩ := hv.reduce (by rw [hdisc]; exact abs_pos.mp hz')
  obtain ⟨t, ht, hc⟩ := inverse hd
  have hz'' : (f.trans p q).disc = z := by rw [hv.trans_disc, hd, one_pow, one_mul, hdisc]
  have hx' : (f.trans p q).H t = x := by rw [hv.trans_H, hd, hc, H_one, one_mul, hx]
  apply exclude (f := f.trans p q) (m := m) (t := t)
  exact {
    valid := hv.trans_valid p q
    normal := hn
    two := hz''.symm ▸ hz
    five := hm
    small := hz''.symm ▸ hzsmall
    prim := ht
    value := by rw [hz'', trans_F, hc, F_one, ha]
    upper := hx'.symm ▸ hxsmall
    cop := by rw [hx', hz'']; exact hcop }

end OAI.NumberTheory.Beal.Mordell

end

/- OAI/NumberTheory/Beal/Cyclic/LocalBridge.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral

def freq (q : ℝ) (hq : 1 < q) : Band where
  lo := q⁻¹
  hi := 1
  pos := by exact inv_pos.mpr (zero_lt_one.trans hq)
  lt := inv_lt_one_of_one_lt₀ hq

structure Credible (F : Flag) (σ q : ℝ) (hq : 1 < q) (g : ℝ) : Prop where
  gain : (q - 1) * g ≤ F.psi (freq q hq) - F.w * σ
  nonneg (h : 0 < F.w) : 0 ≤ σ
  bound_w : F.w ≤ sqrt q * exp (-σ / 2) * F.c
  bound_g : (q - 1) * g ≤ 2 * (1 - 1 / sqrt q) * F.w

def Shape.penalty (s : Shape) (F : Flag) : ℝ :=
  let a : ℝ := F.α 0
  let b : ℝ := F.α 1
  (log (a^2 + s.e * a * b + b^2) + log 2 - s.delta) / 2

def Shape.corr (s : Shape) {p : ℕ} [Fact p.Prime] (w z : PadicAlgCl p) : ℝ :=
  log (max 1 ‖z‖) - log (max ‖s.row w z 0‖ ‖s.row w z 1‖)

def LocalBridge : Prop :=
  ∀ (s : Shape) (p : Nat.Primes) (q : ℝ) (hq : 1 < q) (w z t : PadicAlgCl p.val)
    (d : ℝ),
    s.Root w →
    z ^ s.n = t → t ≠ 0 → t ≠ 1 → t ≠ -1 →
    s.Local p q t d →
    s.corr w z ≤ s.vd p.val * log p.val ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (d * log p.val - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p.val ≠ s.n → ‖t - 1‖ = 1 → ‖t + 1‖ = 1 →
        d ≤ 0 ∧ (d = 0 → F.Null))

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Mordell/Signature34.lean -/
section
namespace OAI.NumberTheory.Beal.Mordell

open Cyclic Real

theorem finite : Problem :=
  descent exclusion

variable (rat : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)

private theorem to_bits {x k : ℕ} (h : log x ≤ k * log 2) : x ≤ 2 ^ k := by
  by_contra! hn
  rw [← log_pow] at h
  exact h.not_gt (Real.log_lt_log (by positivity) (by exact_mod_cast hn))

private theorem from_ratio {x y : ℕ} (hx : 0 < x) (n : ℕ) (h : x ≤ 2 ^ n * y) :
    log x ≤ n * log 2 + log y := by
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.trans_le h)
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

include rat d6 d12 in
private theorem bounds {C A J : ℕ} (h : PrimitiveSum C A J)
    (fc : Full 3 C) (fa : Full 4 A) (fj : Full 7 J) :
    max A (max J C) ≤ 2 ^ 191 ∧ (Full 11 J → J ≤ 2 ^ 167) := by
  by_cases big : max C A ≤ 2 * J
  · have := rat.c3_lt h.cab fj fc (fa.mono (by decide)) big
    exact ⟨by omega, fun _ => by omega⟩

  let M := max A (max J C)
  have hp : 0 < M := h.b_pos.trans_le (le_max_left ..)
  have ma : M ≤ 2 * A := by have := h.a_le; unfold M; omega
  have large : log M ≤ 1 * log 2 + log A := by simpa using from_ratio hp 1 (by simpa using ma)

  rcases le_total (log M / 3) 10 with low|high
  · have hlow : M ≤ 2 ^ 167 :=
      to_bits (by push_cast; linarith only [low, log_two_gt_d9])
    unfold M at hlow
    exact ⟨by omega, fun _ => by omega⟩

  have joint {n : ℕ} {r : ℝ} (full : Full n J) (rate : LongWeight n r) :
      0.22362 * log A + r * log J ≤ log M / 3 + 2.333 := by
    rw [← max_eq_left high]
    exact d6.bound h.bca .four rate fa full fc

  have coarse : M ≤ 2 ^ 191 := by
    by_cases tiny : 256 * J ≤ A
    · have := d12.sharp h.acb fc (fj.mono (by decide)) fa tiny
      unfold M; omega
    have mid := from_ratio hp (y := J) 9 (by omega)
    apply to_bits
    push_cast at mid ⊢
    linarith only [joint fj .seven, large, mid, log_two_gt_d9]

  refine ⟨coarse, fun fj' => to_bits ?_⟩
  have upper : log M ≤ (191:ℕ) * log 2 := by
    rw [← log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast coarse)
  push_cast at upper ⊢
  linarith only [joint fj' .eleven, large, upper, log_two_gt_d9]

private theorem signs {a b c k : ℕ} (h : PrimitiveSum (a ^ 3) (b ^ 4) (c ^ k)) (hk : Odd k) :
    ∃ v z : ℤ, v.natAbs = a ∧ z.natAbs = c ∧
      (b : ℤ) ^ 4 + v ^ 3 = z ^ k := by
  have three : Odd 3 := by decide
  rcases h.eqn with e|e|e
  · refine ⟨-a, -c, by simp, by simp, ?_⟩
    rw [three.neg_pow, hk.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · refine ⟨-a, c, by simp, rfl, ?_⟩
    rw [three.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · exact ⟨a, c, rfl, rfl, by simp only [← Int.natCast_pow]; omega⟩

private theorem root_pos {a k : ℕ} (h : 0 < a ^ k) (hk : k ≠ 0) : 0 < a :=
  Nat.pos_of_ne_zero (fun e => h.ne' (e.symm ▸ zero_pow hk))

include rat d6 d12 in
theorem exclude34 (klein : Klein.HeightExclusion) :
    ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k := by
  intro k prime hk a b c h
  have odd := prime.odd_of_ne_two (by omega)
  have ha := root_pos h.a_pos (by decide)
  have hb := root_pos h.b_pos (by decide)
  have hc := root_pos h.c_pos prime.ne_zero
  have full := Full.pow hc k
  obtain ⟨coarse, fine⟩ := bounds rat d6 d12 h (Full.pow ha _) (Full.pow hb _) (full.mono hk)
  obtain ⟨v, z, hv, hz, eq⟩ := signs h odd
  have da : a ∣ a ^ 3 := dvd_pow_self _ (by decide)

  by_cases small : k = 7 ∨ c = 1
  · have reduce : z ^ 7 = z ^ k := by
      rcases small with rfl|unit
      · rfl
      have : z = 1 ∨ z = -1 := by omega
      rcases this with rfl|rfl
      · simp
      · rw [odd.neg_one_pow]
        decide
    apply klein b v z (eq.trans reduce.symm) (by omega) (by omega) (by omega)
    · rw [Int.gcd, hv]
      exact h.ab.symm.of_dvd (dvd_pow_self _ (by decide)) da
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      omega
    · rw [Int.natAbs_pow, hv]
      omega
    · rw [reduce, Int.natAbs_pow, hz]
      omega

  have large : 11 ≤ k := by
    have : k ≠ 9 := by rintro rfl; revert prime; decide
    rcases odd with ⟨m, rfl⟩
    omega
  have zabs : |z| = (c:ℤ) := by simp [← hz]
  have cube : a < 2 ^ 64 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 3
    omega
  have cop : IsCoprime (-v) z := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_neg, hv, hz]
    exact h.ac.of_dvd da (dvd_pow_self _ prime.ne_zero)
  obtain ⟨m, rfl⟩ := odd
  apply finite (y := (b : ℤ) ^ 2) (m := m)
    (by rw [zabs]; omega) (by omega) _ (by omega) cop
  · grobner
  · rw [zabs]
    exact_mod_cast fine (full.mono large)

end OAI.NumberTheory.Beal.Mordell

end

/- OAI/NumberTheory/Beal/Cyclic/Gain.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral MeasureTheory Set

variable {q : ℝ}

theorem psi_freq (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ∫ t in -log q..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' (freq q hq) = Set.Ico (-log q) 0 := by
    ext t
    change (q⁻¹ ≤ exp t ∧ exp t < 1) ↔ -log q ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log q), ← exp_lt_exp (x := t),
      exp_neg, exp_log (zero_lt_one.trans hq), exp_zero]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [log_pos hq])]
  simp only [div_eq_mul_inv, exp_neg]

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)

theorem Credible.zero {F : Flag} (hq : 1 < q) (σ : ℝ)
    (hw : F.w = 0) (hd : F.d ≤ 0)
    {g : ℝ} (hg : g ≤ F.d) :
    Credible F σ q hq g := by
  have hc := F.c_nonneg
  constructor
  · rw [psi_freq, hw, zero_mul, sub_zero]
    have h (t : ℝ) : min 0 (min (2 * F.c * exp (-t) - 0) (F.d * exp (-t))) =
        F.d * exp (-t) := by
      have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos (-t)).le
      rw [sub_zero, min_eq_right (hn.trans (by positivity)), min_eq_right hn]
    simp_rw [h]
    rw [integral_exp_neg, neg_neg, exp_log (zero_lt_one.trans hq), neg_zero, exp_zero,
      mul_comm F.d]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  · intro h
    exact (ne_of_gt h hw).elim
  · rw [hw]
    positivity
  · rw [hw, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg.trans hd)

private theorem psi_split (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ((∫ t in -log q..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log q..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log q * F.w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t ↦ min F.w (x * exp (-t))) volume (-log q) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) (hi _),
    show log q * F.w = ∫ _t in -log q..0, F.w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [sub_mul]
  have h := mul_le_mul_of_nonneg_right F.d_le (exp_pos (-t)).le
  grind

def chosenW (q σ c d : ℝ) : ℝ :=
  exp (-σ / 2) * sqrt q * sqrt (d * (2*c-d))

theorem chosenW_nonneg (q σ c d : ℝ) : 0 ≤ chosenW q σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F : Flag} (hq : 1 < q) {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : F.w = chosenW q σ F.c F.d) (hd : 0 ≤ F.d)
    {g : ℝ} (hg : g ≤ Shape.score q σ F.c F.d) :
    Credible F σ q hq g := by
  have hq' : 0 < q := zero_lt_one.trans hq
  change g ≤ 2 * (chosenW q σ F.c F.d - F.c) / (q - 1) at hg
  rw [← hw, le_div_iff₀' (sub_pos.mpr hq)] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hw' : F.w = 0 := by simp [hw, chosenW, ← hd]
    exact Credible.zero hq σ hw' hd.ge (by nlinarith)
  have hd' : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hw' : 0 < F.w := by rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt q * exp (-σ / 2) * F.c := by
    rw [hw, chosenW, mul_comm (sqrt q)]
    gcongr
    rw [Real.sqrt_le_left hc]
    nlinarith [sq_nonneg (F.c - F.d)]
  constructor
  · apply hg.trans
    have hlog : log F.w =
        -σ / 2 + log q / 2 + (log F.d + log (2 * F.c - F.d)) / 2 := by
      rw [hw, chosenW, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp, log_sqrt hq'.le,
        log_sqrt (by positivity), log_mul hd.ne' hd'.ne']
    rw [psi_split]
    linear_combination integral_min (-log q) hd hw' + integral_min (-log q) hd' hw' +
      2 * F.w * hlog
  · exact fun _ ↦ hσ
  · exact hupper
  · apply hg.trans
    have hlow : (1 / sqrt q) * F.w ≤ F.c := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hupper.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by linarith))) hc)
    linear_combination 2 * hlow

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/DegreeTwelveLocal.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

variable {K : Type*} [Field K]

def A (i u v : K) := i * (u + v)
def B (u v : K) := u - v

def rot (i u : K) : Fin 4 → K := ![u, i*u, -u, -(i*u)]

theorem rot_pow (i u : K) (hi : square.Root i) (j : Fin 4) : rot i u j ^ 4 = u ^ 4 := by
  simp [Root, e] at hi
  have h : i^4 = 1 := by linear_combination (i^2 - 1)*hi
  fin_cases j <;> simp [rot, mul_pow, h, (show Even (4:ℕ) from ⟨2, rfl⟩).neg_pow]

def q : ℝ := 31/8
def e₂ (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def e₃ (p : Nat.Primes) : ℝ := if p.val = 3 then 1 else 0

def rate : ℝ := 0.2001
def fee (p : Nat.Primes) := e₂ p + e₃ p / 2
def cap (p : Nat.Primes) := (2/3) * e₂ p

theorem es (p : Nat.Primes) : 0 ≤ e₂ p ∧ 0 ≤ e₃ p ∧ e₂ p + e₃ p ≤ 1 := by
  unfold e₂ e₃
  split_ifs <;> try norm_num
  omega

theorem vd_hex (p : Nat.Primes) : hex.vd p.val = e₃ p / 2 := rfl
theorem wild_hex (p : Nat.Primes) : hex.wild p.val = e₃ p := rfl
theorem vd_square (p : Nat.Primes) : square.vd p.val = e₂ p := rfl

variable {p : Nat.Primes}

def Good (p : Nat.Primes) (a b : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p q (a / b) (g - hex.padMin a b) ∧ hex.padMin a b ≤ cap p

def Point (p : Nat.Primes) (i u v : PadicAlgCl p.val) := Good p (A i u v) (B u v)

def Packet (p : Nat.Primes) (i u v : PadicAlgCl p.val) (m : ℝ) : Prop :=
  ∃ g₀ g₁ g₂ g₃,
    Point p i u v g₀ ∧ Point p i (i*u) v g₁ ∧ Point p i (-u) v g₂ ∧ Point p i (-(i*u)) v g₃ ∧
    4 * (rate * m - fee p) ≤ g₀ + g₁ + g₂ + g₃

variable {i u v : PadicAlgCl p.val} {m : ℝ}

theorem Packet.to_fin (h : Packet p i u v m) :
    ∃ g : Fin 4 → ℝ, (∀ j, Point p i (rot i u j) v (g j)) ∧
      4 * (rate * m - fee p) ≤ ∑ j, g j := by
  obtain ⟨g₀, g₁, g₂, g₃, h₀, h₁, h₂, h₃, h⟩ := h
  refine ⟨![g₀,g₁,g₂,g₃], fun j ↦ ?_, ?_⟩
  · fin_cases j <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using h

theorem Packet.of_rot (hi : square.Root i) (h : Packet p i (i*u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  have he : i*(i*u) = -u := by
    simp [Root, e] at hi
    linear_combination u*hi
  rw [he] at h₁
  rw [he, neg_neg] at h₃
  exact ⟨_, _, _, _, h₃, h₀, h₁, h₂, by linarith⟩

theorem Packet.of_neg (h : Packet p i (-u) v m) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [mul_neg] at h₁ h₃
  rw [neg_neg] at h₂ h₃
  exact ⟨_, _, _, _, h₂, h₃, h₀, h₁, by linarith⟩

theorem Point.scale {g : ℝ} (h : Point p i u 1 g) (hv : VExact p.val v 0) :
    Point p i (u*v) v g := by
  have hnv : ‖v‖ = 1 := by simpa [VExact] using hv
  rw [Point, show A i (u*v) v = A i u 1 * v by unfold A; ring,
    show B (u*v) v = B u 1 * v by unfold B; ring, Good,
    mul_div_mul_right _ _ hv.ne]
  simpa only [Point, Good, padMin, padVal, norm_mul, hnv, mul_one] using h

theorem Packet.scale (h : Packet p i (u/v) 1 m) (hv : VExact p.val v 0) :
    Packet p i u v m := by
  obtain ⟨_, _, _, _, h₀, h₁, h₂, h₃, h⟩ := h
  rw [← div_mul_cancel₀ u hv.ne]
  refine ⟨_, _, _, _, h₀.scale hv, ?_, ?_, ?_, h⟩
  · rw [← mul_assoc]; exact h₁.scale hv
  · rw [← neg_mul]; exact h₂.scale hv
  · rw [← mul_assoc, ← neg_mul]; exact h₃.scale hv

theorem Good.inactive {a b : PadicAlgCl p.val} {r D c : ℝ}
    (h : JExact (a/b) r (r - D)) (hD : 0 ≤ D) (hD' : D ≤ e₂ p + |r|/3)
    (hc : min (padVal a) (padVal b) = c) (hc' : c ≤ e₂ p) :
    Good p a b (-fee p + 2/3 * c) := by
  rw [Good, padMin, hc, show (hex.n : ℝ) = 3 by norm_num [n], add_sub_cancel_right]
  refine ⟨.inactive h hD ?_, by unfold cap; gcongr⟩
  rw [vd_hex, wild_hex, show (hex.n : ℝ) = 3 by norm_num [n], fee]
  exact le_min (by linarith [(es p).1]) (by linarith)

theorem val_two (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (e₂ p) :=
  VExact.two

private theorem near {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j)
    {r : ℝ} (hr : 1 ≤ r) (hu : JExact (u - 1) r (r - 1)) :
    JBound (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) ∧
    min (padVal (A i (j*u) 1)) (padVal (B (j*u) 1)) = e₂ p / 2 := by
  have es := es p
  have hjs := hj
  simp [Root, e] at hjs
  have hv : VExact p.val (1 - j) (e₂ p / 2) := by
    have h := ((val_two p).mul hj.padicUnit).neg
    rw [show -(2*j) = (1-j)^2 by linear_combination -hjs, add_zero] at h
    exact_mod_cast h.of_pow (by decide)
  have hdiv := hu.div_loss (JExact.two_of (val_two p))
  let D := 1 + (1-j) * ((u-1)/2)
  have h₁ : JExact (1 : PadicAlgCl p.val) 0 (0 - 1) := JExact.one.mono (by norm_num)
  have hD : JExact D 0 (0 - 1) := by
    have h := ((h₁.bound.sub hj.loss.bound).exact hv).mul hdiv
    exact (h₁.add_of_lt h.bound (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hb : B (j*u) 1 = (j-1) * D := by
    unfold D B
    linear_combination (u-1)/2 * hjs
  have vb : VExact p.val (B (j*u) 1) (e₂ p / 2) := by
    rw [hb]; simpa using hv.neg.mul hD.val
  have eq : A i (j*u) 1 / B (j*u) 1 - ε b = i * (u-1) / D := by
    rw [sub_eq_iff_eq_add, div_eq_iff vb.ne, add_mul]
    have he : i * (u-1) / D * B (j*u) 1 = i * (u-1) * (j-1) := by
      rw [hb, mul_comm _ D, ← mul_assoc, div_mul_cancel₀ _ hD.val.ne]
    rw [he, hij]
    unfold A B
    linear_combination (ε b : PadicAlgCl p.val)*hjs
  have hjt : JExact (A i (j*u) 1 / B (j*u) 1 - ε b) r (r - 1) := by
    rw [eq]
    simpa only [zero_add, sub_zero] using (hi.loss.mul_loss hu).div_loss hD
  have va := (exact_eps p.val b).val.add_of_lt hjt.val.bound (by linarith)
  rw [add_sub_cancel] at va
  have va' := va.mul vb
  rw [div_mul_cancel₀ _ vb.ne, zero_add] at va'
  exact ⟨hjt.bound, by rw [va'.padVal, vb.padVal, min_self]⟩

def truncation (p : Nat.Primes) (m : ℝ) :=
  m - 3 * e₂ p - 9/4 * e₃ p

def coef (b : Bool) := score q (hex.weightLog b) 1 (2/3)

def activeGain (p : Nat.Primes) (m : ℝ) (b : Bool) :=
  2 * hex.vf p.val b + truncation p m * coef b + e₂ p / 3

private theorem trunc_nonneg (p : Nat.Primes) (hm : 3 ≤ m) : 0 ≤ truncation p m := by
  unfold truncation
  linarith [es p]

private theorem active {j : PadicAlgCl p.val} (b : Bool)
    (hi : square.Root i) (hj : square.Root j) (hij : i = ε b * j) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1)) :
    Point p i (j*u) 1 (activeGain p m b) := by
  have hes := es p
  obtain ⟨hn, hv⟩ := near b hi hj hij (by linarith) hu
  have hdepth : m - 2*e₂ p - 3/2 * e₃ p ≤ hex.depth p.val b (m - 2*e₂ p) := by
    have h := hex.vf_le p.val b
    rw [vd_hex] at h
    rw [depth, vd_hex, wild_hex]
    linarith
  rw [Point, Good, padMin, hv, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · refine Local.scaled b (truncation p m) (2/3) (coef b) hn
      (by rw [vd_hex, wild_hex]; linarith)
      (trunc_nonneg p hm) (by norm_num) (by norm_num)
      (by unfold truncation; linarith) (by unfold truncation; linarith)
      le_rfl ?_
    unfold activeGain
    linarith
  · unfold cap
    linarith

def inactiveGain (p : Nat.Primes) := -fee p + 2/3 * e₂ p

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
private theorem avg (p : Nat.Primes) (hm : 3 ≤ m) :
    4 * (rate * m - fee p) ≤
      inactiveGain p + activeGain p m true + inactiveGain p + activeGain p m false := by
  have hc : 4 * rate ≤ coef true + coef false := by
    simp only [rate, coef, score, q, weightLog]; exact (P.le (P.mul (P.natCast 4) (P.sci 2001 true 4)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) rfl) ⟨⟨2495372701923219187664097444045,1267650600228229401496703205376⟩,⟨2495372701923219187664097444046,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.div (P.natCast 2) (P.natCast 3) rfl) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.natCast 2) (P.natCast 3) rfl))) ⟨⟨1195152447462104318266281348852,1267650600228229401496703205376⟩,⟨1195152447462104318266281348853,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.div (P.natCast 31) (P.natCast 8) rfl) ⟨⟨2495372701923219187664097444045,1267650600228229401496703205376⟩,⟨2495372701923219187664097444046,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.div (P.natCast 2) (P.natCast 3) rfl) (P.sub (P.mul (P.natCast 2) P.one) (P.div (P.natCast 2) (P.natCast 3) rfl))) ⟨⟨1195152447462104318266281348852,1267650600228229401496703205376⟩,⟨1195152447462104318266281348853,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl)) rfl)
  have hh := mul_le_mul_of_nonneg_left hc (trunc_nonneg p hm)
  unfold activeGain inactiveGain fee
  rw [show hex.vf p.val false = 0 from rfl, show hex.vf p.val true = e₃ p / 2 from rfl]
  unfold truncation rate at hh ⊢
  linarith [es p]

private theorem inactive (hi : square.Root i) {a b : ℝ}
    (ha : JExact (u + 1) a (a - 1)) (hb : JExact (u - 1) b (b - 1))
    (hle : 1 ≤ e₂ p + |a - b| / 3) (he : min a b = e₂ p) :
    Point p i u 1 (inactiveGain p) := by
  have ha' : JExact (A i u 1) a (a - 1) := by
    simpa only [A, zero_add] using hi.loss.mul_loss ha
  exact Good.inactive (ha'.div_loss hb) (by norm_num) hle
    (by rw [ha'.padVal, B, hb.padVal, he]) le_rfl

private theorem packet_near (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u - 1) (m - 2*e₂ p) (m - 2*e₂ p - 1))
    (hv : JExact (u + 1) (e₂ p) (e₂ p - 1)) :
    Packet p i u 1 m := by
  have h : e₂ p ≤ m - 2*e₂ p := by linarith [es p]
  refine ⟨_, _, _, _, ?_, active true hi hi (by simp [ε]) hm hu, ?_, ?_, avg p hm⟩
  · exact inactive hi hv hu (by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith)
      (min_eq_left h)
  · refine inactive hi (a := m - 2*e₂ p) (b := e₂ p) ?_ ?_
      (by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) (min_eq_right h)
    · rw [show -u+1 = -(u-1) by ring]; exact hu.neg
    · rw [show -u-1 = -(u+1) by ring]; exact hv.neg
  · rw [← neg_mul]
    exact active false hi (by simpa [Root, e] using hi) (by simp [ε]) hm hu

private theorem packet_sq (hi : square.Root i) (hm : 3 ≤ m)
    (hu : JExact (u^2 - 1) (m - e₂ p) (m - e₂ p - 1)) :
    Packet p i u 1 m := by
  have hes := es p
  have h := hu.peel_sq_one (val_two p) (by linarith) (by linarith)
  rw [show m - e₂ p - e₂ p = m - 2*e₂ p by ring] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact packet_near hi hm ha hb
  · refine Packet.of_neg (packet_near hi hm ?_ ?_)
    · rw [show -u-1 = -(u+1) by ring]; exact ha.neg
    · rw [show -u+1 = -(u-1) by ring]; exact hb.neg

theorem packet_marked (hi : square.Root i) (hm : 3 ≤ m)
    (h : JExact (u^4 - v^4) m (m - 1)) (hv : JExact (v^4) 0 (0 - 1)) :
    Packet p i u v m := by
  apply Packet.scale _ (by simpa using hv.val.of_pow (by decide))
  have hu := h.div_loss hv
  rw [sub_zero, sub_div, div_self hv.val.ne, ← div_pow,
    show (u/v)^4 = ((u/v)^2)^2 by ring] at hu
  have hes := es p
  rcases hu.peel_sq_one (val_two p) (by linarith) (by linarith) with h₁|h₁
  · exact packet_sq hi hm h₁.1
  · refine Packet.of_rot hi (packet_sq hi hm ?_)
    rw [mul_pow, show i^2 = -1 by simp [Root,e] at hi; linear_combination hi,
      neg_one_mul, show -(u/v)^2 - 1 = -((u/v)^2+1) by ring]
    exact h₁.1.neg

private theorem unit_factors {a b : PadicAlgCl p.val}
    (h : VExact p.val (a*b) 0) (ha : VBound p.val a 0) (hb : VBound p.val b 0) :
    VExact p.val a 0 ∧ VExact p.val b 0 := by
  simp [VExact, VBound] at *
  exact ⟨ha.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hb),
    hb.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha)⟩

private theorem unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Point p i u v (-fee p) := by
  have hes := es p
  rw [show u^4 - v^4 = (u+v)*(u-v)*(u^2+v^2) by ring] at h
  have hplus := (hu.add hv).val
  have hminus := (hu.sub hv).val
  have hprod := (unit_factors h (by simpa only [add_zero] using hplus.mul hminus)
    (by simpa only [mul_zero] using (hu.val.pow 2).add (hv.val.pow 2))).1
  obtain ⟨ha, hb⟩ := unit_factors hprod hplus hminus
  have hj : JExact ((u+v)/(u-v)) 0 (0 - e₂ p) := by
    have hx := hv.div ((hu.sub hv).exact hb)
    simp only [neg_zero, mul_zero, sub_zero, zero_add, min_self] at hx
    have htwo : JBound (2 : PadicAlgCl p.val) (e₂ p) 0 :=
      (show JBound (2 : PadicAlgCl p.val) 0 0 by simpa using JBound.natCast (p:=p.val) 2).tighten
        (val_two p).bound
    have hh := JExact.one.bound.add_min (htwo.mul hx)
    rw [show 1 + 2 * (v/(u-v)) = (u+v)/(u-v) by field_simp [hb.ne]; ring] at hh
    exact (hh.exact (by simpa using ha.div hb : VExact p.val _ 0)).mono
      (le_min (by linarith) (le_min (by linarith) (by linarith)))
  have hi' : JExact i 0 (0 - e₂ p) := by
    simpa only [zero_sub, vd_square] using hi.jet
  rw [Point, A, B, show -fee p = -fee p + 2/3*0 by ring]
  refine Good.inactive (r:=0) (D:=e₂ p) ?_ hes.1 (by simp) ?_ hes.1
  · rw [mul_div_assoc]
    simpa only [add_zero] using hi'.mul_loss hj
  · rw [(hi.padicUnit.mul ha).padVal, hb.padVal, add_zero, min_self]

theorem packet_unmarked (hi : square.Root i)
    (h : VExact p.val (u^4 - v^4) 0)
    (hu : JBound u 0 (-2*e₂ p))
    (hv : JBound v 0 (-2*e₂ p)) :
    Packet p i u v 0 := by
  have hiu : JBound (i*u) 0 (-2*e₂ p) :=
    (hi.jet.bound.mul hu).mono (by simp)
      (le_min (by linarith) (by rw [vd_square]; linarith [es p]))
  have h' : VExact p.val ((i*u)^4 - v^4) 0 := by
    have eq : (i*u)^4 = u^4 := rot_pow i u hi 1
    rwa [eq]
  have even : Even (4:ℕ) := ⟨2,rfl⟩
  exact ⟨_, _, _, _, unmarked hi h hu hv, unmarked hi h' hiu hv,
    unmarked hi (by rwa [even.neg_pow]) hu.neg hv,
    unmarked hi (by rwa [even.neg_pow]) hiu.neg hv, by linarith⟩

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/LocalWitness.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

def bare (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : Flag where
  mat := M
  det := hM
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

private theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p)
    (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [VBound] using (JBound.intCast (p:=p) i).val)
  have hh (i) : ‖z i‖ ≤ ‖F.pivot z‖ := by
    conv_lhs => rw [F.coords z i]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (aux ..) ((aux ..).trans h))
  apply le_antisymm (max_le (hh 0) (hh 1))
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) (aux ..)

def Witness (s : Shape) {q : ℝ} (hq : 1 < q) (w z : PadicAlgCl p) (g : ℝ) : Prop :=
  s.corr w z ≤ s.vd p * log p ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (g * log p - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p ≠ s.n → ‖z ^ s.n - 1‖ = 1 → ‖z ^ s.n + 1‖ = 1 →
        g ≤ 0 ∧ (g = 0 → F.Null))

variable {s : Shape} {q : ℝ} {w z : PadicAlgCl p} {g a : ℝ}

theorem corr_eq {t b : ℝ} {F : Flag} (hz : VExact p z t)
    (hp : VExact p (F.pivot (s.row w z)) b)
    (hc : VBound p (F.cross (s.row w z)) b) :
    s.corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ (hc.trans hp.ge)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  · have ht := hz.bound_iff.mp (by simpa [VBound] using hz' : VBound p z 0)
    rw [max_eq_left hz', min_eq_left ht, log_one]
    linear_combination h
  · have ht := (VExact.one (K := PadicAlgCl p) (p:=p)).bound_iff.mp
      (hz.bound.of_norm_le (by simpa using hz'))
    rw [max_eq_right hz', min_eq_right ht]
    linear_combination h - h'

theorem Witness.zero (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hd : g - 2*a ≤ 0) (hs : JBound (F.slope (s.row w z)) 0 (g - 2*a)) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { bare F.mat F.det with
    d := (g - 2*a) * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  · change JBound (F.slope _) (0 / _) ((g - 2*a) * _ / _)
    rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  · exact Credible.zero hq _ rfl F'.d_le (by rw [hcorr]; dsimp [F']; exact le_of_eq (by ring))
  · intro hn _ _
    have h : s.vd p = 0 := by cases s <;> simp [vd, wild, hn]
    exact ⟨by linarith, fun hg ↦ ⟨rfl, rfl, mul_eq_zero_of_left (by linarith) _⟩⟩

theorem Witness.mark (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hn : F.cross (s.row w z) ≠ 0) (hσ : 0 ≤ s.penalty F)
    {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hs : JBound (F.slope (s.row w z)) c d)
    (hg : g ≤ 2*a + score q (s.penalty F) c d)
    (b : Bool) (hclose : ‖z ^ s.n - ε b‖ < 1) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { F with
    c := log p * c
    d := log p * d
    w := chosenW q (s.penalty F) (log p * c) (log p * d)
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg hl.le (hd.trans hc)
    d_le := by gcongr }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  · change JBound (F.slope _) (_ * c / _) (_ * d / _)
    rwa [mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  · apply Credible.chosen hq hσ rfl (mul_nonneg hl.le hd)
    change _ ≤ score q (s.penalty F) (log p * c) (log p * d)
    rw [hcorr, score_scale _ _ _ _ hl.le]
    linear_combination (log p) * hg
  · intro _ h₁ h₂
    exact (hclose.ne (by cases b <;> simpa [ε])).elim

end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/DegreeTwelveBound.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

variable {T N Q : ℕ} {X Y : ℤ}

private theorem signed (h : PrimitiveSum T N Q) :
    ∃ X Y : ℤ, X.natAbs = N ∧ Y.natAbs = Q ∧ X - Y = T := by
  rcases h.eqn with h|h|h
  · exact ⟨N, -(Q:ℤ), by omega⟩
  · exact ⟨N, Q, by omega⟩
  · exact ⟨-(N:ℤ), -(Q:ℤ), by omega⟩

private theorem int_exact (p : Nat.Primes) (hx : X.natAbs = N) (hn : 0 < N) :
    JExact (X : PadicAlgCl p.val) (N.factorization p.val)
      ((N.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

private theorem input_bound (p : Nat.Primes) (hx : X.natAbs = N)
    (hn : 0 < N) (fn : Full 4 N)
    {u : PadicAlgCl p.val} (hu : u^4 = X) :
    JBound u 0 (-2 * e₂ p) := by
  have h4 : VExact p.val ((4:ℕ) : PadicAlgCl p.val) (2 * e₂ p) := by
    rw [Nat.cast_ofNat, show (4:PadicAlgCl p.val) = 2*2 by norm_num, two_mul (e₂ p)]
    exact (val_two p).mul (val_two p)
  have he := int_exact p hx hn
  by_cases hd : p.val ∣ N
  · have hm : (4:ℝ) ≤ N.factorization p.val := by exact_mod_cast fn _ p.property hd
    rw [← hu] at he
    exact (he.of_pow h4).bound.mono (by positivity) (by push_cast; linarith)
  · have hm := he.val
    rw [Nat.factorization_eq_zero_of_not_dvd hd, Nat.cast_zero] at hm
    have hj : JExact (u^4) 0 (0 - 0) := by
      rw [hu, sub_self]
      exact (JBound.intCast X).exact hm
    exact (hj.of_pow h4).bound.mono (by positivity) (by linarith)

private theorem packet (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hdiff : X - Y = T)
    (p : Nat.Primes) {i u v : PadicAlgCl p.val}
    (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    Packet p i u v (T.factorization p.val) := by
  have ht : JExact (u^4 - v^4) (T.factorization p.val) ((T.factorization p.val : ℝ)-1) := by
    rw [hu, hv, ← Int.cast_sub]
    exact int_exact p (by omega) h.a_pos
  by_cases hp : p.val ∣ T
  · refine packet_marked hi (by exact_mod_cast fT _ p.property hp) ht ?_
    have hnv : ¬ p.val ∣ Q := by
      intro hd
      have := Nat.dvd_gcd hp hd
      rw [h.ac.gcd_eq_one] at this
      exact p.property.not_dvd_one this
    have he := int_exact p hy h.c_pos
    rwa [← hv, Nat.factorization_eq_zero_of_not_dvd hnv, Nat.cast_zero] at he
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at ht ⊢
    exact packet_unmarked hi ht.val (input_bound p hx h.b_pos fN hu)
      (input_bound p hy h.c_pos fQ hv)

def upper (N Q : ℕ) := log 2 + log (sqrt N + sqrt Q) / 3

private theorem arch (hn : 0 < N)
    (hx : X.natAbs = N) (hy : Y.natAbs = Q) (hne : X ≠ Y)
    {i u v : ℂ} (hi : square.Root i) (hu : u^4 = X) (hv : v^4 = Y) :
    log (‖A i u v‖ ^ ((2:ℝ)/hex.n) + ‖B u v‖ ^ ((2:ℝ)/hex.n)) ≤ upper N Q := by
  have hs {Z : ℤ} {z : ℂ} (hz : z^4 = Z) : ‖z‖^2 = sqrt Z.natAbs := by
    rw [← Real.sqrt_sq (sq_nonneg ‖z‖), ← pow_mul, ← norm_pow,
      show 2*2 = (4:ℕ) by decide, hz]
    simp
  have hh : 1/2 * ‖u+v‖^2 + 1/2 * ‖u-v‖^2 = sqrt N + sqrt Q := by
    rw [← mul_add, parallelogram_law_with_norm ℂ, hs hu, hs hv, hx, hy]
    ring
  have h := (concaveOn_rpow (p := (1:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (sq_nonneg ‖u+v‖)) (Set.mem_Ici.mpr (sq_nonneg ‖u-v‖))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, hh, ← rpow_natCast_mul (norm_nonneg _)] at h
  have hpos : 0 < ‖u-v‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    rintro rfl
    exact hne (Int.cast_injective (hu.symm.trans hv))
  rw [A, B, norm_mul, hi.norm, one_mul, upper,
    show log (sqrt N + sqrt Q) / 3 = 1/3 * log (sqrt N + sqrt Q) by ring,
    ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
  apply log_le_log (by positivity)
  rw [show (2:ℝ) / hex.n = ((2:ℕ):ℝ) * (1/3) by norm_num [n]]
  linear_combination 2 * h

private theorem tall (h : PrimitiveSum T N Q) (hHt : 60 ≤ logHt T N Q) :
    9 + 2/3 * log 2 ≤ upper N Q := by
  have hn := h.b_pos
  have ht := h.a_pos
  have hh : logHt T N Q ≤ ((2:ℕ):ℝ) * log (sqrt N + sqrt Q) := by
    rw [logHt, ← log_pow (n := 2)]
    apply log_le_log (by positivity)
    calc
      _ ≤ (N:ℝ) + Q := by
        have hm : max T (max N Q) ≤ N+Q := by have := h.a_le; omega
        exact_mod_cast hm
      _ ≤ _ := by
        rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  push_cast at hh
  unfold upper
  linarith [log_pos (show (1:ℝ) < 2 by norm_num)]

private theorem avoids {i r : Qbar} (hi : i^2 = -1) (hr : r^4 ≠ 1) :
    A i r 1 / B r 1 ≠ 0 ∧ A i r 1 / B r 1 ≠ 1 ∧ A i r 1 / B r 1 ≠ -1 := by
  have hb : r - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hr)
  have ha : i * (r+1) ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at hi)
    (by intro h; apply hr; rw [eq_neg_of_add_eq_zero_left h]; norm_num)
  have hs : ((i * (r+1)) / (r-1))^2 ≠ 1 := by
    rw [div_pow]
    intro he
    rw [div_eq_one_iff_eq (pow_ne_zero _ hb), mul_pow, hi] at he
    apply hr
    linear_combination -(r^2 - 1)/2 * he
  unfold A B
  exact ⟨div_ne_zero ha hb, fun h ↦ hs (by rw [h]; simp), fun h ↦ hs (by rw [h]; simp)⟩

private theorem inv_ratio {i : Qbar} (hi : i^2 = -1) (r : Qbar) :
    (A i r 1 / B r 1)⁻¹ = A (-i) (-r) 1 / B (-r) 1 := by
  have he : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by linear_combination -hi)
  unfold A B
  rw [mul_div_assoc, mul_inv, he, inv_div, mul_div_assoc,
    show -r+1 = -(r-1) by ring, show -r-1 = -(r+1) by ring, neg_div_neg_eq]

private theorem envelope (w : Qbar) (hne : X ≠ Y) (hy : Y ≠ 0) :
    ∃ R : Finset Qbar, R.card ≤ 8 ∧ inverseStable w R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) ∧
      (∀ (i u v : Qbar), square.Root i → u^4 = X → v^4 = Y → A i u v / B u v ∈ R) := by
  classical
  have hy' : (Y:Qbar) ≠ 0 := by exact_mod_cast hy
  let S := Polynomial.nthRootsFinset 2 (-1:Qbar)
  let U := Polynomial.nthRootsFinset 4 ((X:Qbar) / Y)
  let R := (S ×ˢ U).image (fun x ↦ A x.1 x.2 1 / B x.2 1)
  have mem (t) : t ∈ R ↔ ∃ i r : Qbar, (i^2 = -1 ∧ r^4 = (X:Qbar)/Y) ∧
      A i r 1 / B r 1 = t := by
    simp only [R, S, U, Finset.mem_image, Finset.mem_product, Prod.exists,
      Polynomial.mem_nthRootsFinset (show 0 < 2 by decide),
      Polynomial.mem_nthRootsFinset (show 0 < 4 by decide)]
  refine ⟨R, Finset.card_image_le.trans ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_product]
    have card (n : ℕ) (a : Qbar) : (Polynomial.nthRootsFinset n a).card ≤ n :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
    exact Nat.mul_le_mul (card ..) (card ..)
  · intro t ht σ
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    have hi' : (σ i)^2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
    have hr' : (σ r)^4 = (X:Qbar)/Y := by rw [← map_pow, hr]; simp
    rw [show σ (A i r 1 / B r 1) = A (σ i) (σ r) 1 / B (σ r) 1 by simp [A,B], inv_ratio hi']
    constructor
    · exact fun _ ↦ (mem _).mpr ⟨_, _, ⟨hi',hr'⟩, rfl⟩
    · exact fun _ ↦ (mem _).mpr ⟨-(σ i), -(σ r), ⟨by rwa [neg_sq],
        by rwa [(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow]⟩, rfl⟩
  · intro t ht
    obtain ⟨i, r, ⟨hi,hr⟩, rfl⟩ := (mem t).mp ht
    apply avoids hi
    rwa [hr, Ne, div_eq_one_iff_eq hy', Int.cast_inj]
  · intro i u v hi hu hv
    have hv' : v ≠ 0 := by rintro rfl; exact hy' (by rw [← hv]; norm_num)
    simp [Root, e] at hi
    refine (mem _).mpr ⟨i, u/v, ⟨by linear_combination hi, by rw [div_pow, hu, hv]⟩, ?_⟩
    rw [← mul_div_mul_right _ _ hv', A, B, mul_assoc, add_mul, sub_mul,
      div_mul_cancel₀ _ hv', one_mul]
    rfl

private theorem rot_map {K : Type} [Field K] (σ : Qbar →+* K) (i u : Qbar) (j : Fin 4) :
    σ (rot i u j) = rot (σ i) (σ u) j := by fin_cases j <;> simp [rot]

private theorem cost :
    log 2 + hex.delta + max 0 (log 12 + budget q) + (log 2 + log 3/2) ≤ 4.39 := by
  simp only [delta, e, budget, q]; exact (P.le (P.add (P.add (P.add (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow (P.natCast 1) 2)) ⟨⟨2195635245840476761639769790215,1267650600228229401496703205376⟩,⟨2195635245840476761639769790216,1267650600228229401496703205376⟩⟩ rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨648506231209374068436,1180591620717411303424⟩,⟨648506231209374068437,1180591620717411303424⟩⟩ rfl)) (P.max P.zero (P.add (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 31) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1599165259387061422049,1180591620717411303424⟩,⟨1599165259387061422051,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 31) (P.natCast 8) rfl) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl) (P.log (P.div (P.natCast 31) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1599165259387061422049,1180591620717411303424⟩,⟨1599165259387061422051,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1246766938254953744340,1180591620717411303424⟩,⟨1246766938254953744341,1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.add (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.div (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl))) (P.sci 439 true 2) rfl)

theorem via_global (hg : Global Shape.Local)
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (hHt : 60 ≤ logHt T N Q) :
    0.2001 * log T ≤ 4.39 + log (sqrt N + sqrt Q) / 3 := by
  obtain ⟨X,Y,hx,hy,hdiff⟩ := signed h
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := square.exists_root Qbar
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hne : X ≠ Y := by have := h.a_pos; omega
  obtain ⟨R, card, stable, avoid, mem⟩ := envelope w hne (by have := h.c_pos; omega)
  have gc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
  let g (p : Nat.Primes) := rate * T.factorization p.val - fee p
  have gs : HasPrimeSum g (rate * log T - (log 2 + log 3/2)) :=
    ((HasPrimeSum.factorization T).const_mul rate).sub
      (HasPrimeSum.two.add (HasPrimeSum.three.div_const 2))
  let a (j : Fin 4) := A i (rot i u j) v
  let b (j : Fin 4) := B (rot i u j) v
  have hpow (j) : rot i u j ^ 4 = X := (rot_pow i u hi j).trans hu
  have hmem (j) : a j / b j ∈ R := mem i _ v hi (hpow j) hv
  have hb : primeSum g ≤ upper N Q + hex.delta + max 0 (log 12 + budget q) := by
    refine (hg hex w R a b q (upper N Q) g cap hw stable avoid hmem (by norm_num [q])
      gs.fin gc.fin ?_ ?_ (by rw [gc.eq]; exact tall h hHt)).trans ?_
    · intro j σ
      simp only [a,b,A,B,map_mul,map_add,map_sub]
      exact arch h.b_pos hx hy hne (hi.map σ)
        (by rw [← map_pow, hpow, map_intCast]) (by rw [← map_pow, hv, map_intCast])
    · intro p σ
      have pkt := packet h fT fN fQ hx hy hdiff p (i:=σ i) (u:=σ u) (v:=σ v)
        (hi.map σ) (by rw [← map_pow, hu, map_intCast]) (by rw [← map_pow, hv, map_intCast])
      obtain ⟨d, hd, hsum⟩ := pkt.to_fin
      refine ⟨fun j ↦ d j - hex.padMin (σ (a j)) (σ (b j)), fun j ↦ ?_, ?_⟩
      · simp only [a,b,A,B,map_mul,map_add,map_sub,rot_map]
        exact hd j
      · simpa only [sub_add_cancel, Fintype.card_fin, Nat.cast_ofNat, g] using hsum
    · have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_, hmem 0⟩
      have hn := hex.n_pos
      gcongr
      have hcard : (R.card : ℝ) ≤ 8 := by exact_mod_cast card
      norm_num [n]
      linarith
  rw [gs.eq, upper, rate] at hb
  linear_combination hb + cost

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/Directions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

structure Content (M : PadicAlgCl p) (r δ : ℝ) : Prop where
  jet : JExact M r (2*r - δ - 1)
  sq : JExact (M^2) (2*r) (2*r - 1)

theorem Content.of_loss {M : PadicAlgCl p} {r δ : ℝ}
    (h : JExact M r (r - 1)) (hr : r ≤ δ) : Content M r δ := by
  refine ⟨h.mono (by linarith), ?_⟩
  exact_mod_cast h.pow_loss 2

theorem Content.rotate {M w : PadicAlgCl p} {r δ : ℝ}
    (h : Content M r δ) (hw : JExact w 0 (0 - 1)) (hr : r ≤ δ) :
    Content (w*M) r δ := by
  constructor
  · have hm := hw.mul h.jet
    rw [zero_add] at hm
    exact hm.mono (le_min (by linarith) (by linarith))
  · rw [mul_pow]
    simpa only [mul_zero, zero_add] using (hw.pow_loss 2).mul_loss h.sq

structure TargetRow (s : Shape) (w x : PadicAlgCl p) (b : Bool)
    (F : Flag) (M : PadicAlgCl p) : Prop where
  pow : x ^ s.n = ε b
  penalty : s.penalty F = s.weightLog b
  left : 1 - x = M * F.α 0
  right : w + s.vel w * x = M * F.α 1
  content : Content M (s.vf p b) (s.vd p)

def HasTarget (s : Shape) (w x : PadicAlgCl p) (b : Bool) : Prop :=
  ∃ F M, s.TargetRow w x b F M

variable {s : Shape} {w x : PadicAlgCl p} {b : Bool}

theorem HasTarget.step (h : s.HasTarget w x b) (hw : s.Root w) :
    s.HasTarget w (x * w^2) b := by
  obtain ⟨F, M, h⟩ := h
  let F' := bare (F.mat * !![-(s.e : ℤ), 1; -1, 0]) (by rw [Matrix.det_mul, F.det]; simp [Matrix.det_fin_two])
  have ha : F'.α 0 = F.α 0 * -s.e - F.α 1 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb : F'.α 1 = F.α 0 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨F', w*M, ?_, ?_, ?_, ?_, h.content.rotate hw.loss (s.vf_le p b)⟩
  · rw [mul_pow, h.pow, hw.rotate_pow, mul_one]
  · rw [← h.penalty]
    simp only [penalty, ha, hb]
    push_cast
    ring_nf
  · rw [ha]
    push_cast
    have hr := h.right
    unfold vel at hr
    unfold Root at hw
    linear_combination hw - w * (s.e : PadicAlgCl p) * h.left - w * hr
  · rw [hb]
    unfold vel
    unfold Root at hw
    linear_combination w * h.left + x*w * hw

theorem HasTarget.rotate (h : s.HasTarget w x b) (hw : s.Root w) (i : ℕ) :
    s.HasTarget w (x * (w^2)^i) b := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hw

private theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

private theorem short (hw : s.Root w) : s.HasTarget w 1 true := by
  refine ⟨bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), s.det w,
    by rw [one_pow]; rfl, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩
  · cases s <;> norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    · rw [log_div (by norm_num) (by norm_num), log_four_eq, log_sqrt (by norm_num)]
      ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, det]

private theorem long_hex (w : PadicAlgCl p) : hex.HasTarget w (-1) false := by
  refine ⟨bare !![2, -1; 1, 0] (by simp [Matrix.det_fin_two]), 1,
    by norm_num [n, ε], ?_, ?_, ?_,
    Content.of_loss (JExact.one.mono (by show (0:ℝ) - 1 ≤ 0; norm_num)) (hex.vd_nonneg p)⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq,
      log_sqrt (by norm_num)]
    ring
  · norm_num [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]

private theorem long_square (hw : square.Root w) : square.HasTarget w w false := by
  have hh := hw
  simp [Root, e] at hh
  refine ⟨bare !![1, -1; 0, 1] (by simp [Matrix.det_fin_two]), 1 - w,
    by simp [n, ε]; linear_combination hh, ?_, ?_, ?_, ?_⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]
    linear_combination hh
  · have hs : JExact ((1-w)^2) (square.vd p) (square.vd p - 1) := by
      have hi : (1-w)^2 = -(square.det w) := by
        simp [det, vel, e]; linear_combination hh
      rw [hi]
      exact hw.jet_det.neg
    change Content _ (square.vd p / 2) _
    constructor
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_self]
      apply (((JExact.one.mono (by norm_num)).bound).sub hw.loss.bound).exact
      simpa using hs.val.of_pow (by decide)
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hs

theorem exists_target (hw : s.Root w) (b : Bool) : ∃ x, s.HasTarget w x b := by
  cases b
  · cases s
    · exact ⟨_, long_square hw⟩
    · exact ⟨_, long_hex w⟩
  · exact ⟨_, short hw⟩

theorem exists_near_target {z : PadicAlgCl p} (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ x F M, s.TargetRow w x b F M ∧
      JBound (z - x) (m - s.wild p) (m - s.wild p - 1) := by
  obtain ⟨x, hx⟩ := exists_target hw b
  have hp : x ^ s.n = ε b := by obtain ⟨_, _, ht⟩ := hx; exact ht.pow
  obtain ⟨i, hi⟩ := nearest hw hp hz hm
  obtain ⟨F, M, ht⟩ := hx.rotate hw i
  exact ⟨_, F, M, ht, hi⟩

theorem weightLog_nonneg (s : Shape) (b : Bool) : 0 ≤ s.weightLog b := by
  cases s <;> cases b <;> simp only [weightLog] <;>
    first | exact le_rfl | exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/LocalInactive.lean -/
section
section
noncomputable section
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.of_wronskian {x y : PadicAlgCl p} {b d : ℝ}
    (hx : VExact p x b) (hy : VBound p y b)
    (hd : d ≤ 0)
    (h : ∀ j : Jet p, VBound p (x * j.D y - y * j.D x) (2*b+d)) :
    JBound (y / x) 0 d := by
  rw [div_eq_mul_inv]
  refine ⟨by simpa using hy.mul hx.inv.bound, fun j ↦ ?_⟩
  have hh := (j.proxy hy).mul ((j.proxy hx.bound).inv hx)
  rw [add_neg_cancel] at hh
  rw [hh.der_iff hd]
  have hf := (hx.coe.inv.pow 2).bound.mul (h j)
  rw [Nat.cast_ofNat, mul_neg, neg_add_cancel_left] at hf
  apply hf.congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := hx.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

namespace Cyclic.Shape

open Spectral

variable {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) (hne : z ^ s.n ≠ 1) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hne)
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p)
        (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h))
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

private theorem inactive_aux {q : ℝ} (hq : 1 < q) (hw : s.Root w)
    (hz : JExact z t (t - D)) (hne : z ^ s.n ≠ 1)
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|) :
    s.Witness hq w z g := by
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth hw hz.val hne
  have hd : g - 2*(b - min 0 t) ≤ 0 := by linarith [s.vd_nonneg p]
  have h (j : Jet p) := (wronskian hw hz hg hg' j).mono
    (show 2*b + (g - 2*(b - min 0 t)) ≤ _ by linarith)
  rcases he with he | he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 0 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rwa [hc])) bhi F he'.ne hd
    rw [Flag.slope, hc, hp]
    exact JBound.of_wronskian he hy hd h
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = -(s.row w z 0) := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rw [hc]; exact hx.neg)) bhi F he'.ne hd
    rw [Flag.slope, hc, hp, neg_div]
    exact (JBound.of_wronskian he hx hd (fun j ↦ by simpa using (h j).neg)).neg

theorem witness_inactive {q m : ℝ} (hq : 1 < q) (hw : s.Root w) (hne : z ^ s.n ≠ 1)
    (hz : JExact (z ^ s.n) m (m - D))
    (hg : g ≤ min (-s.vd p) (s.vd p - s.wild p - D + |m| / s.n)) :
    s.Witness hq w z g := by
  have h := hz.of_pow (s.val_n p)
  rw [sub_sub] at h
  obtain ⟨hg, hg'⟩ := le_min_iff.mp hg
  apply inactive_aux hq hw h hne hg
  rw [abs_div, Nat.abs_cast]
  linarith

end Cyclic.Shape
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/DegreeTwelveEstimate.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

open Real Shape

private theorem bits (hg : Global Shape.Local) {T N Q k : ℕ}
    (h : PrimitiveSum T N Q) (fT : Full 3 T) (fN : Full 4 N) (fQ : Full 4 Q)
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s)
    (ht : ((max T (max N Q) : ℕ) : ℝ) ≤ r * T)
    (hn : (N : ℝ) ≤ s^2 * ((max T (max N Q) : ℕ) : ℝ))
    (hk : 60 ≤ k * log 2)
    (hc : 4.39 + 0.2001 * log r + log (s + 1) / 3 < (0.2001 - 1/6) * (k * log 2)) :
    max T (max N Q) < 2^k := by
  by_contra! hm
  let M : ℝ := (max T (max N Q) : ℕ)
  have ht' := h.a_pos
  have hn' := h.b_pos
  have hp : 0 < M := by unfold M; positivity
  have ge : k * log 2 ≤ log M := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by unfold M; exact_mod_cast hm)
  have bd := via_global hg h fT fN fQ (hk.trans ge)
  have hi : sqrt N + sqrt Q ≤ (s + 1) * sqrt M := by
    have hh := sqrt_le_sqrt hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs] at hh
    rw [add_mul, one_mul]
    exact add_le_add hh (sqrt_le_sqrt (by unfold M; exact_mod_cast show Q ≤ max T (max N Q) by omega))
  have h₁ := log_le_log (by positivity) hi
  have h₂ := log_le_log hp ht
  rw [log_mul (by positivity) (by positivity), log_sqrt hp.le] at h₁
  rw [log_mul hr.ne' (by positivity)] at h₂
  linarith

end OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

namespace OAI.NumberTheory.Beal.Cyclic

theorem degreeTwelve_of_global (hg : Global Shape.Local) : DegreeTwelve where
  bound := DegreeTwelve.via_global hg
  lt {T N Q} h fT fN fQ ht := by
    refine DegreeTwelve.bits hg h fT fN fQ 2 1 (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; exact (P.le (P.natCast 60) (P.mul (P.natCast 206) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl)) rfl)) (by push_cast; exact (P.lt (P.add (P.add (P.sci 439 true 2) (P.mul (P.sci 2001 true 4) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl))) (P.div (P.log (P.add P.one P.one) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.natCast 3) rfl)) (P.mul (P.sub (P.sci 2001 true 4) (P.div P.one (P.natCast 6) rfl)) (P.mul (P.natCast 206) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl))) rfl))
    · exact_mod_cast show max T (max N Q) ≤ 2*T by omega
    · rw [one_pow, one_mul]
      exact_mod_cast show N ≤ max T (max N Q) by omega
  sharp {T N Q} h fT fN fQ hn := by
    refine DegreeTwelve.bits hg h fT fN fQ (256/255) (1/16) (by norm_num) (by norm_num) ?_ ?_
      (by push_cast; exact (P.le (P.natCast 60) (P.mul (P.natCast 191) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl)) rfl)) (by push_cast; exact (P.lt (P.add (P.add (P.sci 439 true 2) (P.mul (P.sci 2001 true 4) (P.log (P.div (P.natCast 256) (P.natCast 255) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨4620716742865114617,1180591620717411303424⟩,⟨4620716742865114618,1180591620717411303424⟩⟩ rfl))) (P.div (P.log (P.add (P.div P.one (P.natCast 16) rfl) P.one) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨71572920525644942383,1180591620717411303424⟩,⟨71572920525644942384,1180591620717411303424⟩⟩ rfl) (P.natCast 3) rfl)) (P.mul (P.sub (P.sci 2001 true 4) (P.div P.one (P.natCast 6) rfl)) (P.mul (P.natCast 191) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl))) rfl))
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := h.c_le
      exact_mod_cast show max T (max N Q) * 255 ≤ 256*T by omega
    · rw [show ((1:ℝ)/16)^2 = 1/256 by norm_num, one_div, le_inv_mul_iff₀ (by norm_num)]
      exact_mod_cast show 256*N ≤ max T (max N Q) by omega

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime] {s : Shape} {b : Bool}
  {w x z M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : s.TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (s.row w z) = s.det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M,
    ← h.left, ← h.right]
  ring

theorem pivot_err (h : s.TargetRow w x b F M) (hw : s.Root w)
    {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (s.row w z) - M) t (t - 1) := by
  have he : F.pivot (s.row w z) - M =
      (z - x) * (-(F.β 1 : PadicAlgCl p) - s.vel w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hv : JBound (s.vel w) 0 (0 - 1) :=
    hw.jet_vel.mono le_rfl (by linarith [s.vd_le p])
  have hr := hv.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : s.TargetRow w x b F M) (hw : s.Root w)
    {m : ℝ} (hz : JBound (z - x) (m - s.wild p) (m - s.wild p - 1))
    (ht : s.vd p < m - s.wild p) :
    JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (s.vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (s.det w)]
  exact (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1))
    (ht : s.vd p < m - s.wild p) (hne : z ^ s.n ≠ ε b) :
    s.corr w z = s.vf p b * log p ∧ ‖z ^ s.n - ε b‖ < 1 ∧
    ∃ F : Flag, s.penalty F = s.weightLog b ∧
      F.pivot (s.row w z) ≠ 0 ∧ F.cross (s.row w z) ≠ 0 ∧
      JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have ht' := (s.vd_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz (sub_pos.mp ht')
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((s.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (s.depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val (by linarith [s.wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro s p q hq w z t g hw he _ h₁ h₂ h
  subst t
  change s.Witness hq w z g
  have hn (b : Bool) : z ^ s.n ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz _ hg => exact witness_inactive hq hw h₁ hz hg
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (s.vf_le p.val b) F hp hne
      (hσ.ge.trans' (s.weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
  | light b hz ht hg =>
    obtain ⟨hcorr, _, F, _, hp, _, hs⟩ := active_slope hw hz ht (hn b)
    rw [← sub_le_iff_le_add', le_min_iff] at hg
    exact Witness.zero hq hcorr (s.vf_le p.val b) F hp hg.1
      (hs.mono (s.depth_pos p.val b ht).le hg.2)

end OAI.NumberTheory.Beal.Cyclic

end
end
end
