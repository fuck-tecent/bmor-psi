import Conjectures.LogRank.SzProduct.Marginals
import Conjectures.LogRank.SzProduct.TraceAsymp
import Conjectures.LogRank.SzProduct.PostStage
import Conjectures.LogRank.SzProduct.PostPick

/- Row iteration, stopping, and assembly of the uniform rank bound. -/

namespace SZC.Close
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder

variable {m l n d : ℕ} {p μ : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
  {W J D : Matrix (Fin d) (Fin d) ℝ}

def tol (n d : ℕ) :=
  ((Gram.cut d (Gram.levels d))^2)⁻¹ * (16*d*(n:ℝ)⁻¹^10)

def stepCost (n : ℕ) := Trace.fee n (Trace.k n)

def rowCost (n : ℕ) (s : Matrix (Fin m) (Fin d) ℝ) (W D : Matrix (Fin d) (Fin d) ℝ)
    (p μ : Fin m → ℝ) :=
  Post.charge (Trace.A d) (Trace.B n d)
    (Gram.potential (Trace.scale n (Trace.k n)) (Gram.levels d) (Gram.points s W) s μ D)
    (Post.KL μ p)

def Ready (n : ℕ) (s : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (μ : Fin m → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (P : ℕ → Fin m → Matrix (Fin d) (Fin d) ℝ)
    (j : ℕ) :=
  Gram.Selection (Trace.scale n (Trace.k n)) (Gram.levels d) (Gram.points s W) s μ D P j

def Target (n : ℕ) (s : Matrix (Fin m) (Fin d) ℝ) (v : Fin l → Fin d → ℝ)
    (p : Fin m → ℝ) (q : Fin l → ℝ) :=
  HasRect (paired s v) p q
    (Real.exp (-(8*(Trace.C d*Trace.B n d)+4*(Trace.C d*stepCost n)+12)))

lemma paired_rank (s : Matrix (Fin m) (Fin d) ℝ) (v : Fin l → Fin d → ℝ) :
    (paired s v).rank ≤ d := by
  have he : paired s v = s * (Matrix.of v)ᵀ := by ext i j; rfl
  rw [he]
  simpa using (rank_mul_le_left s (Matrix.of v)ᵀ).trans (rank_le_card_width s)

lemma B_pos (n d : ℕ) (hk : 1 ≤ Trace.k n) : 0 < Trace.B n d := by
  have ht := Trace.scale_one n hk
  have h : 0 < Real.log ((n:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht' := zero_lt_one.trans_le ht
  unfold Trace.B
  dsimp only
  positivity

end
end SZC.Close

namespace SZC.Close
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder

variable {m l n d : ℕ} {p μ : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
  {W J D : Matrix (Fin d) (Fin d) ℝ}

variable {P : ℕ → Fin m → Matrix (Fin d) (Fin d) ℝ} {j i : ℕ}

lemma choose (H : Anchors n (Trace.k n) p q s v σ W J)
    (hk : 1 ≤ Trace.k n) (hμ : Law μ) (hD : 1 ≤ D) :
    ∃ P j, Ready n s W μ D P j := by
  have hd : 0 < Fintype.card (Fin d) := by exact_mod_cast H.hd
  have he (x) : s x ⬝ᵥ s x = 1 := by
    simpa only [dotProduct,sq,Tensor.ns] using H.row x
  simpa only [Ready,Fintype.card_fin] using
    Gram.select _ (Trace.scale_one n hk) μ hμ.1 hμ.2 s H.inj he W D H.pd H.square_ge_one hD hd

lemma begin_cost (h : Ready n s W p D P j) (hp : Full p) : rowCost n s W D p p ≤ Trace.C d := by
  have hs := Gram.Selection.start h hp.law.1 hp.2
  have h0 := Gram.Selection.nonneg h hp.law.1
  rw [Fintype.card_fin] at hs
  have he : Post.KL p p = 0 := by simp [Post.KL,fun i => (hp.1 i).ne']
  rw [rowCost,Post.charge,he,zero_div,add_zero,Trace.C]
  have ha := Trace.A_nonneg d
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)
  unfold Trace.A
  dsimp only
  linarith only [hs]

lemma bounds (h : Ready n s W μ D P j) (hp : Full p) (hμ : Law μ)
    (hk : 1 ≤ Trace.k n) (hc : rowCost n s W D p μ + (i:ℝ) ≤ Trace.C d) :
    (i:ℝ) ≤ Trace.C d ∧ Post.KL μ p ≤ Trace.C d * Trace.B n d := by
  have hb := B_pos n d hk
  have hh := Gram.Selection.nonneg h hμ.1
  have ha := Trace.A_nonneg d
  have hl := Real.log_nonneg (le_add_of_nonneg_right hh : (1:ℝ) ≤ _)
  have hm := mul_nonneg (by positivity : 0 ≤ 40*(Trace.A d+4)) hl
  rw [rowCost,Post.charge] at hc
  constructor
  · linarith only [hc,hm,div_nonneg (Post.KL_nonneg hμ hp) hb.le]
  · rw [← div_le_iff₀ hb]
    linarith only [hc,hm,Nat.cast_nonneg (α := ℝ) i]

end
end SZC.Close

namespace SZC.Close
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder

variable {m l n d : ℕ} {p μ : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
  {W J D : Matrix (Fin d) (Fin d) ℝ}

variable {P : ℕ → Fin m → Matrix (Fin d) (Fin d) ℝ} {j i : ℕ}

structure Reach (n : ℕ) (s : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin m → ℝ) (q : Fin l → ℝ) (v : Fin l → Fin d → ℝ) (i : ℕ)
    (μ : Fin m → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) : Prop where
  law : Law μ
  inv : 1 ≤ D
  post : Post.Stage q v D (i * stepCost n) (d+i * tol n d)
  cost : rowCost n s W D p μ + (i:ℝ) ≤ Trace.C d

lemma initial (H : Anchors n (Trace.k n) p q s v σ W J) (hk : 1 ≤ Trace.k n) :
    Reach n s W p q v 0 p 1 := by
  obtain ⟨P,j,h⟩ := choose H hk H.left.law le_rfl
  refine ⟨H.left.law,le_rfl,?_,?_⟩
  · simpa using Post.Stage.start H.right H.gram
  · simpa using begin_cost h H.left

lemma success (H : Anchors n (Trace.k n) p q s v σ W J) (hk : 1 ≤ Trace.k n)
    (ht : Trace.C d * tol n d ≤ 1)
    (u : Reach n s W p q v i μ D) (h : Ready n s W μ D P j)
    (hg : 1/2 ≤ ∑ x ∈ univ.filter (fun x => P 0 x = 0), μ x) :
    Target n s v p q := by
  obtain ⟨hi,hk'⟩ := bounds h H.left u.law hk u.cost
  have hm : 0 ≤ stepCost n := Trace.fee_nonneg n (zero_le_one.trans hk)
  have ht' : 0 ≤ tol n d := by unfold tol; positivity
  have hx := (mul_le_mul_of_nonneg_right hi ht').trans ht
  have hu := u.post.mono (mul_le_mul_of_nonneg_right hi hm)
    (add_le_add le_rfl hx)
  have hd : 0 < d := by simpa using H.hd
  have hD : D.PosDef := by
    simpa using PosDef.one.add_posSemidef (Matrix.le_iff.mp u.inv)
  refine hu.finish d (paired s v) s p μ _ (Trace.C d * Trace.B n d) hD le_rfl
    H.sign hd (paired_rank _ _) H.left u.law hk' H.right hg (fun _ _ => rfl) ?_
  intro x hxx
  have hh := Gram.Selection.stop h (zero_lt_one.trans_le (Trace.scale_one n hk))
    (Gram.points_injective H.inj H.pd) u.inv x (mem_filter.mp hxx).2
  simpa only [Fintype.card_fin] using hh

end
end SZC.Close

namespace SZC.Close
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder

variable {m l n d : ℕ} {p μ : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
  {W J D : Matrix (Fin d) (Fin d) ℝ}

variable {P : ℕ → Fin m → Matrix (Fin d) (Fin d) ℝ} {j i : ℕ}

lemma advance (H : Anchors n (Trace.k n) p q s v σ W J)
    (hn : 3 ≤ n) (hm : m ≤ 2^n) (hl : l ≤ 2^n) (hd : d ≤ n+1)
    (hk : 1 ≤ Trace.k n) (hk2 : Trace.k n ^ 2 ≤ (n:ℝ)) (hk3 : 10^12*(n:ℝ) ≤ Trace.k n ^ 3)
    (u : Reach n s W p q v i μ D) (h : Ready n s W μ D P j)
    (hg : (∑ x ∈ univ.filter (fun x => P 0 x = 0), μ x) < 1/2) :
    ∃ ν D', Reach n s W p q v (i+1) ν D' := by
  have hd' : 0 < Fintype.card (Fin d) := by exact_mod_cast H.hd
  have ht := Trace.scale_one n hk
  have htt := zero_lt_one.trans_le ht
  have hz := Gram.points_injective H.inj H.pd
  obtain ⟨x,ν,hν,hc⟩ := Post.pick h (by omega : 2 ≤ n) (by simpa using hm)
    (by simpa using hd) hd' ht hz (Post.points_bound s W H.norm) u.law H.left u.inv hg
  let t := Trace.scale n (Trace.k n)
  let Z := Gram.points s W
  let L := Gram.levels d
  let D' := Gram.bump t L Z s D x
  rw [Fintype.card_fin] at hc
  change rowCost n s W D' p ν + 1 ≤ rowCost n s W D p μ at hc
  refine ⟨ν,D',hν,u.inv.trans (Gram.bump_ge htt hz L s D x),?_,?_⟩
  · obtain ⟨Y,hY,Q,pred,hi,he⟩ := H.localize hn hl hd hk hk2 hk3 x
    have hD : D.PosSemidef := (PosSemidef.one.nonneg.trans u.inv).posSemidef
    have hs := u.post.scale H.right hD (Gram.Jgram_psd htt hz s x)
      (by positivity : 0 ≤ ((Gram.cut d L)^2)⁻¹) Q pred hi he
    simp only [D',Gram.bump,Gram.increment,Fintype.card_fin,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,tol,stepCost,← add_assoc]
    exact hs
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [hc,u.cost]

theorem conclude (H : Anchors n (Trace.k n) p q s v σ W J)
    (hn : 3 ≤ n) (hm : m ≤ 2^n) (hl : l ≤ 2^n) (hd : d ≤ n+1)
    (hk : 1 ≤ Trace.k n) (hk2 : Trace.k n ^ 2 ≤ (n:ℝ)) (hk3 : 10^12*(n:ℝ) ≤ Trace.k n ^ 3)
    (ht : Trace.C d * tol n d ≤ 1) : Target n s v p q := by
  by_contra hf
  have ex (i : ℕ) : ∃ μ D, Reach n s W p q v i μ D := by
    induction i with
    | zero => exact ⟨_,_,initial H hk⟩
    | succ i ih =>
      obtain ⟨μ,D,u⟩ := ih
      obtain ⟨P,j,h⟩ := choose H hk u.law u.inv
      exact advance H hn hm hl hd hk hk2 hk3 u h
        (lt_of_not_ge fun hg => hf (success H hk ht u h hg))
  obtain ⟨i,hi⟩ := exists_nat_gt (Trace.C d)
  obtain ⟨μ,D,u⟩ := ex i
  obtain ⟨P,j,h⟩ := choose H hk u.law u.inv
  exact hi.not_ge (bounds h H.left u.law hk u.cost).1

end
end SZC.Close

namespace SZC.Close
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder

variable {m l n d : ℕ} {p μ : Fin m → ℝ} {q : Fin l → ℝ}
  {s : Matrix (Fin m) (Fin d) ℝ} {v : Fin l → Fin d → ℝ} {σ : Fin d → ℝ}
  {W J D : Matrix (Fin d) (Fin d) ℝ}

/-- A common constant independent of the sign rank and both alphabet sizes. -/
theorem large : Reduced := by
  obtain ⟨T,hT,ht⟩ := Trace.asymptotic
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ht
  refine ⟨T,N+1,hT,Nat.le_add_left _ _,?_⟩
  intro m l M hb hr hm hl _ _ p q hp hq
  let n := M.rank
  obtain ⟨hn,hk,hk2,hk3,hu⟩ := hN n (Nat.le_of_succ_le hr)
  let a := 140*Trace.k n*Real.log (2*(n:ℝ))
  let b := bound T n - 2*a - Real.log 2
  have hkn : Trace.k n ≤ (n:ℝ) := by nlinarith
  have he : Prepare n (Trace.k n) a := Reg.prepared (by exact_mod_cast hn) hk hkn
  have hh : Anchored n (Trace.k n) b := by
    intro m' l' d p' q' s v σ W J hm' hl' hd H
    have hd' : 0 < d := by simpa using H.hd
    obtain ⟨h1,h2⟩ := hu d hd' hd
    have r := conclude H (by omega) hm' hl' hd hk hk2 hk3 h1
    unfold Target stepCost at r
    apply r.mono
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    unfold b a
    linarith only [h2]
  have sol := from_sign (by omega : 0 < n) (zero_lt_one.trans_le hk) he hh
    M hb le_rfl hm hl p q hp hq
  have heq : 2*a + b + Real.log 2 = bound T M.rank := by unfold b n; ring
  rwa [heq] at sol

theorem solved : Product := reduce large

end
end SZC.Close
