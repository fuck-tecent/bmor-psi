import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Fourier
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Rational


namespace FullMoment.Germ
open Dwork Finset
open scoped Classical
noncomputable section

structure Model (s : ℕ → ℤ) where
  G : Series
  H : Series
  g0 : PowerSeries.coeff 0 G = 1
  h0 : PowerSeries.coeff 0 H = 1
  entG : Ent G
  entH : Ent H
  zero : s 0 = 0
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j
  diff : LogDiff G H (PowerSeries.mk fun n => (s n : K))

namespace Model
variable {s : ℕ → ℤ}

def mult (M : Model s) := weight M.G M.H

lemma packet (M : Model s) (e : K →+* ℂ) : Nonempty (Packet s M.mult e) := by
  obtain ⟨B,hB,hb⟩ := M.bound
  exact packet_nonempty M.g0 M.h0 M.entG M.entH s M.zero hB hb M.diff e

lemma positive_powers (M : Model s) (e : K →+* ℂ) (h : ∀ z, z ≠ 0 → 0 ≤ M.mult z) :
    ∃ (m : ℕ) (a : Fin m → ℂ), (∀ j : ℕ, 0 < j → (s j : ℂ) = ∑ i, a i ^ j) ∧
    ∀ z : K, z ≠ 0 → 0 < M.mult z → ∃ i, a i = e (z⁻¹) := by
  obtain ⟨p⟩ := M.packet e
  refine ⟨_,p.pos,?_,p.detect⟩
  intro j hj
  have hn : ∑ z ∈ p.S, (-M.mult z).toNat = 0 :=
    sum_eq_zero fun z hz => Int.toNat_eq_zero.mpr (neg_nonpos.mpr (h z ((p.mem z).mp hz).1))
  have : IsEmpty (Fin (∑ z ∈ p.S, (-M.mult z).toNat)) := by rw [hn]; infer_instance
  have hne : (∑ i, p.neg i ^ j) = 0 := Fintype.sum_empty _
  rw [p.eqn j hj, hne, sub_zero]

section Families
variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {I : ι → Type} {J : κ → Type}
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    {w : ∀ i, I i → PosReal} {v : ∀ i, J i → PosReal}

def fromOperators (s : ℕ → ℤ) (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i))
    (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ j : ℕ, 0 < j → fdTrace V j - fdTrace U j = (s j : K)) : Model s where
  G := fdProduct U
  H := fdProduct V
  g0 := fdProduct_zero U
  h0 := fdProduct_zero V
  entG := fd_ent U hU
  entH := fd_ent V hV
  zero := hs
  bound := hb
  diff := by
    have he : (fun n => (s n : K)) = fun n => if n = 0 then 0 else fdTrace V n - fdTrace U n := by
      funext n
      by_cases hn : n = 0
      · simp [hn,hs]
      · rw [ite_eq_right hn, ht n (Nat.pos_of_ne_zero hn)]
    rw [he]
    exact fd_logDiff U V hU hV

lemma fromOperators_mult (s : ℕ → ℤ) (U : FredFamily w) (V : FredFamily v)
    (hU : ∀ i, IsNuclear (U i)) (hV : ∀ i, IsNuclear (V i))
    (hs : s 0 = 0) (hb : ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |(s j : ℝ)| ≤ B^j)
    (ht : ∀ j : ℕ, 0 < j → fdTrace V j - fdTrace U j = (s j : K))
    {z : K} (hz : z ≠ 0) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (fromOperators s U V hU hV hs hb ht).mult z =
      (fdRank V z k : ℤ) - fdRank U z k := by
  obtain ⟨a,ha⟩ := fd_hasOrder U hU hz
  obtain ⟨b,hb⟩ := fd_hasOrder V hV hz
  refine ⟨max a b,fun k hk => ?_⟩
  change (orderAt (fdProduct V) z : ℤ) - orderAt (fdProduct U) z = _
  rw [(hb k ((le_max_right _ _).trans hk)).1.order_eq hz,
    (ha k ((le_max_left _ _).trans hk)).1.order_eq hz]

end Families
end Model
end
end FullMoment.Germ

namespace FullMoment
open Finset FullMoment.Germ
open scoped Classical

theorem spectrum_from_operators {r : ℕ} (b : Fin (2*r) → Poly) (Δ : Poly) (e : K →+* ℂ)
    {s : ℕ → ℤ} (M : Model s) (A B : ℕ)
    (htrace : ∀ j : ℕ, 0 < j → (s j : ℂ) = (9:ℂ)^j * surface b Δ j)
    (hA : ∀ S : Finset K, (∀ z ∈ S, z ≠ 0) → ∑ z ∈ S, (M.mult z).toNat ≤ A)
    (hB : ∀ S : Finset K, (∀ z ∈ S, z ≠ 0) → ∑ z ∈ S, (-M.mult z).toNat ≤ B)
    (htwist : ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ), 0 < d ∧ ∃ (u : ℕ → ℤ) (T : Model u),
      (∀ z, z ≠ 0 → 0 ≤ T.mult z) ∧
      (∀ z, z ≠ 0 → 0 < M.mult z → 0 < T.mult ((z^k)^d)) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ (g : Fin k → GaloisField 3 (d*n) → GaloisField 3 (d*n))
        (c : GaloisField 3 (d*n)),
        (u n : ℂ) = (((9:ℂ)^k)^d)^n * chainDifference b Δ g c) :
    ∃ S : SurfaceSpectrum b Δ, S.npos ≤ A ∧ S.nneg ≤ B := by
  obtain ⟨p⟩ := M.packet e
  have hm : ∀ z ∈ p.S, z ≠ 0 := fun z hz => ((p.mem z).mp hz).1
  refine ⟨⟨_,_,fun i => p.pos i / 9, fun i => p.neg i / 9, ?_, ?_⟩, hA _ hm, hB _ hm⟩
  · intro j hj
    simp only [div_pow, ← sum_div, ← sub_div, ← p.eqn j hj, htrace j hj]
    field_simp
  · intro k hk
    obtain ⟨d,hd,u,T,hT,hp,ht⟩ := htwist k hk
    obtain ⟨m,a,ha,hit⟩ := T.positive_powers e hT
    refine ⟨d,hd,m,fun l => a l / ((9:ℂ)^k)^d,?_,?_⟩
    · intro i
      obtain ⟨z,hz,hpos,hi⟩ := p.locate i
      obtain ⟨l,hl⟩ := hit ((z^k)^d) (by positivity) (hp z hz hpos)
      exact ⟨l,by simp only [hl, hi, ← inv_pow, map_pow, div_pow]⟩
    · intro n hn
      obtain ⟨g,c,hgc⟩ := ht n hn
      refine ⟨g,c,?_⟩
      simp only [div_pow, ← sum_div, ← ha n hn, hgc]
      field_simp

end FullMoment
