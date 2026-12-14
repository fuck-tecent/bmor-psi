import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Matched
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.FirstScore
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.SecondScore
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.FourierScaled

/-! Selection on the first variable and averaged selection on its reflection. -/

namespace FixedCluster
open Finset Filter
noncomputable section

def cost (K : ℕ) : ℝ := (K:ℝ) * 2^K

structure Pass (X K k U B : ℕ) (C ε δ : ℝ) : Prop where
  r : RangeData X K B C ε
  u : U = (2*K).factorial
  geom : U*K ≤ X/100
  space : U*K < wh X
  hk : 1 ≤ k
  dim : k ≤ K
  hd : 0 < δ
  hd1 : δ ≤ 1
  cover : δ * cost K ≤ 1/4
  prec : 33*ε ≤ δ^2/1000
  big : 12 ≤ δ * scale X
  arc : Transfer X
  hI : (X:ℝ)^(39/40:ℝ) * ((Nat.log 2 (3*X):ℝ) + 2) ≤ (X:ℝ)^(98/100:ℝ)

namespace Pass
variable {X K k U B a b m : ℕ} {C ε δ : ℝ} {E : Finset ℕ}

theorem choose (p : Pass X K k U B C ε δ) (ha : a ∈ Icc X (2*X))
    (hb : b ∈ wheelShifts K (cut X) a)
    (q : Score X (cut X) (lev X) (PrimeMid.radius X) (leftRoots K U) C ε (100*k)) :
    ∃ (ι : Fin k ↪ Fin K) (g : ℕ → ℝ),
      (∀ n ∈ block X b, 0 ≤ g n ∧ g n ≤ q.f n) ∧
      (∀ n ∈ block X b, g n ≠ 0 → ∀ j : Fin k, (n + U*(ι j).val).Prime) ∧
      ((block X b).card : ℝ) ≤ cost K * ∑ n ∈ block X b, g n := by
  have hb' : b < wh X := wheelShifts_lt hb
  have hx := p.r.hx
  have hgeo := fun n (hn : n ∈ block X b) i =>
    shift_geometry p.u (lev_linear p.r.hs) p.geom hx (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
      rfl hb hn i
  have hε : 33 * ε ≤ 1/2 := by
    have hr := pow_le_pow_left₀ p.hd.le p.hd1 2
    linarith only [hr,p.prec]
  have hcost := mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) (block X b).card)
  refine first_score (S := block X b) (U := U) (fun _ => rfl) q (by omega) p.hk p.dim
    (fun n hn i => (hgeo n hn i).1)
    (fun n hn i => ⟨(hgeo n hn i).2.2.1,(hgeo n hn i).2.2.2.1⟩) ?_ ?_ ?_
  · have ht := (abs_le.mp (p.r.one hb' q.base (short_pos p.r.hx1) (short_le_full p.r.hx1))).2
    linarith only [ht, hcost, Nat.cast_nonneg (α := ℝ) (block X b).card]
  · intro i
    have ht := (abs_le.mp (p.r.one hb' (q.main i) p.r.fpos le_rfl)).1
    linarith only [ht,hcost]
  · intro i
    have ht := (Nat.mul_le_mul_left U i.isLt.le).trans p.geom
    exact p.arc.poly_interval_scaled p.r.hs p.hI hb' (by omega : U*i.val + 2*X/5 ≤ 3*X)
      (q.aux i) p.r.hD p.r.hsml

theorem budget (p : Pass X K k U B C ε δ) {g : ℕ → ℝ}
    (hg : ∀ n ∈ block X b, 0 ≤ g n)
    (hm : ((block X b).card : ℝ) ≤ cost K * ∑ n ∈ block X b, g n) (E : Finset ℕ) :
    δ * E.card * (block X b).card ≤ ((E.card : ℝ) * ∑ n ∈ block X b, g n)/4 := by
  have hδ := p.hd
  calc
    _ ≤ δ * E.card * (cost K * ∑ n ∈ block X b, g n) := by gcongr
    _ = δ * cost K * ((E.card:ℝ) * ∑ n ∈ block X b, g n) := by ring
    _ ≤ 1/4 * ((E.card:ℝ) * ∑ n ∈ block X b, g n) :=
      mul_le_mul_of_nonneg_right p.cover (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg hg))
    _ = _ := by ring

theorem reflect_sum (p : Pass X K k U B C ε δ)
    (hb : b ∈ wheelShifts K (cut X) a)
    (hE : E ⊆ Icc X (2*X)) (hz : (scale X)^998 ≤ (E.card:ℝ))
    (hmod : ∀ N ∈ E, N % wh X = a % wh X) (hm : 1 ≤ m)
    (q : Score X (cut X) (lev X) (PrimeMid.radius X) (leftRoots K U) C ε (100*k))
    (ι : Fin k ↪ Fin K)
    (w : Score X (cut X) (lev X) (PrimeMid.radius X) (rightRoots U ι) C ε (100*m))
    (g : ℕ → ℝ) (hg : ∀ n ∈ block X b, 0 ≤ g n ∧ g n ≤ q.f n)
    (hp : ∀ n ∈ block X b, g n ≠ 0 → ∀ i : Fin k, (n + U*(ι i).val).Prime)
    (hg' : ((block X b).card : ℝ) ≤ cost K * ∑ n ∈ block X b, g n) :
    (E.card:ℝ) * (∑ n ∈ block X b, g n) ≤
      (k:ℝ) * ∑ N ∈ E, ∑ n ∈ (block X b).filter (fun n => m ≤ (pairHits K U N n).card),
        g n * w.f ((N:ℤ)-n) := by
  have hb' : b < wh X := wheelShifts_lt hb
  have hx := p.r.hx
  have hgeo := fun N (hN : N ∈ E) n (hn : n ∈ block X b) (i : Fin k) =>
    shift_geometry p.u (lev_linear p.r.hs) p.geom hx (mem_Icc.mp (hE hN)).1
      (mem_Icc.mp (hE hN)).2 (hmod N hN) hb hn (ι i)
  have hmod' := fun N (hN : N ∈ E) M (hM : M ∈ E) => (hmod N hN).trans (hmod M hM).symm
  have hg0 : ∀ n ∈ block X b, 0 ≤ g n := fun n hn => (hg n hn).1
  have hT := mul_nonneg (Nat.cast_nonneg (α := ℝ) E.card) (sum_nonneg hg0)
  have he := p.budget hg0 hg' E
  have havg {F : ℤ → ℝ}
      (hf : Poly (cut X) (fullLevel X) (univ.image (rightRoots U ι)) C ε F) :=
    p.r.avg hb' ι p.geom p.space p.dim hE hz hmod' p.hd p.hd1 p.prec q.base hf hg
  refine second_score (ι := ι) w g (fun _ => rfl) (by omega) hm p.hk hE hg0 hp
    (fun N hN n hn i => (hgeo N hN n hn i).2.2.2.2) hT ?_ ?_ ?_
  · have hf := w.base.raise_level (le_trans (by norm_num) p.r.hC) (short_le_full p.r.hx1)
    have h := (abs_le.mp (havg hf)).2
    linarith only [hT, he, h]
  · intro i
    have h := (abs_le.mp (havg (w.main i))).1
    linarith only [hT, he, h]
  · intro i
    have hu (n) (hn : n ∈ block X b) : |g n| ≤ 3 * (lev X:ℝ)^4 := by
      rw [abs_of_nonneg (hg0 n hn)]
      exact (hg n hn).2.trans ((le_abs_self _).trans
        (q.base.abs_le p.r.lpos p.r.hD p.r.hsml _))
    have herr := p.arc.poly_bilinear_scaled p.r.hs p.hd p.big hb' hE hz
      (t := U*(ι i).val) (fun N hN n hn => (hgeo N hN n hn i).2.1)
      g hu (w.aux i) p.r.hD p.r.hsml
    exact herr.trans he

end Pass

end
end FixedCluster
