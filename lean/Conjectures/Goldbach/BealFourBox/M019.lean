import Mathlib.NumberTheory.Modular
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.Goldbach.BealFourBox.M000
import Conjectures.Goldbach.BealFourBox.M001
import Conjectures.Goldbach.BealFourBox.M002
import Conjectures.Goldbach.BealFourBox.M003
import Conjectures.Goldbach.BealFourBox.M004
import Conjectures.Goldbach.BealFourBox.M005
import Conjectures.Goldbach.BealFourBox.M006
import Conjectures.Goldbach.BealFourBox.M007
import Conjectures.Goldbach.BealFourBox.M008
import Conjectures.Goldbach.BealFourBox.M009
import Conjectures.Goldbach.BealFourBox.M010
import Conjectures.Goldbach.BealFourBox.M011
import Conjectures.Goldbach.BealFourBox.M012
import Conjectures.Goldbach.BealFourBox.M013
import Conjectures.Goldbach.BealFourBox.M014
import Conjectures.Goldbach.BealFourBox.M015
import Conjectures.Goldbach.BealFourBox.M016
import Conjectures.Goldbach.BealFourBox.M017
import Conjectures.Goldbach.BealFourBox.M018

/- OpenAI/math d8a83e95f2784780115951f4e26343f0de305676 (Apache-2.0).
   Mordell descent and certificate assembly. Adapted for 4.36 by cyanseek. -/


/- OAI.NumberTheory.Beal.Mordell.Reduction -/
section
/-!
# Reduction of binary cubic forms

Given a valid binary cubic over ℤ of (normalized) discriminant `z ≠ 0`, find a
basis normalizing the signs and shear, with first vector `p` satisfying
`3 H(p)² ≤ 4 |z|` and `27 F(p)⁴ ≤ 256 |z|`.

We use a positive definite metric of determinant `|z|` (a version of the Julia
quadratic): if `r` represents a real root, take

    (h(r,p)² + |z| det(r,p)²) / H(r).

We apply the dimension-two Hermite bound (using Mathlib's modular fundamental
domain), keeping the numerator to avoid division. Estimates are immediate from
the bracket identity.
-/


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

/- OAI.NumberTheory.Beal.Mordell.Descent -/
section
/-!
From a solution obtain a reduced binary cubic representing `|z| ^ m`.

This uses the classical binary cubic approach to Mordell's equation. To avoid
a large discriminant we treat most of the high-power summand as a square, to
get an equation `y² = x³ + z T²` with small `z`. We arrange a cubic with
`a = T, A = x, g = y`; then the syzygy gives `disc = z`. For integrality take
`b ≡ y/x mod T²`, so that `c = (b² - x)/T` and `B = (bx - y)/T` are multiples
of `T`, allowing us to set `d = (bc - 2B)/T`.

After reduction the first-vector constraints become constraints at some
primitive vector `t`.
-/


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

/- Source: OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   OAI.NumberTheory.Beal.Mordell.Certificate. Adapted for 4.36 by cyanseek. -/

/- Concatenate the 936 original checks by adjacent ranges. Each range is
   certified from its original tape using the ordinary arithmetic checker. -/
namespace OAI.NumberTheory.Beal.Mordell

theorem exclusion : Exclusion :=
  Chunk.all (Chunk.join (Chunk.join (Chunk.join (Chunk.join Band01.verified Band02.verified) (Chunk.join Band03.verified Band04.verified)) (Chunk.join (Chunk.join Band05.verified Band06.verified) (Chunk.join Band07.verified (Chunk.join Band08.verified Band09.verified)))) (Chunk.join (Chunk.join (Chunk.join Band10.verified Band11.verified) (Chunk.join Band12.verified Band13.verified)) (Chunk.join (Chunk.join Band14.verified Band15.verified) (Chunk.join Band16.verified (Chunk.join Band17.verified Band18.verified)))))

end OAI.NumberTheory.Beal.Mordell
