import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Mathlib.Tactic.LinearCombination
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
section
noncomputable section
namespace CutSound.Split
open Finset Boxes Refined Node Long LogShort
def rowF (a b : ℤ) (g : ℕ → ℤ) (J : ℕ) : Box :=
  ⟨∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + b ≤ 3*(J:ℤ)), (3*((i:ℕ):ℤ) + a) * g i,
   ∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + a ≤ 3*(J:ℤ)), (3*((i:ℕ):ℤ) + b) * g i⟩
def shortF (g : ℕ → ℕ → ℤ) (J : ℕ) : Box :=
  sum (range 7) (fun m => times (coeff m) (rowF (lowOff (m+1)) (highOff (m+1)) (g (m+1)) J))
theorem shortBox_eq (q R M c J : ℕ) :
    shortBox q R M c J = shortF (fun k i => (cnt q (idx (B := cap) R M k) c i : ℤ)) J := rfl
theorem rowF_comb {a b : ℤ} {g g₁ g₂ g₃ : ℕ → ℤ} {α β γ δ : ℤ} (J : ℕ)
    (h : ∀ i, δ * g i = α * g₁ i + β * g₂ i + γ * g₃ i) :
    δ * (rowF a b g J).lo = α * (rowF a b g₁ J).lo + β * (rowF a b g₂ J).lo + γ * (rowF a b g₃ J).lo ∧
    δ * (rowF a b g J).hi = α * (rowF a b g₁ J).hi + β * (rowF a b g₂ J).hi + γ * (rowF a b g₃ J).hi := by
  simp only [rowF, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    linear_combination (3*((i:ℕ):ℤ) + a) * h i
  · apply Finset.sum_congr rfl
    intro i _
    linear_combination (3*((i:ℕ):ℤ) + b) * h i
theorem times_comb (z : ℤ) {b b₁ b₂ b₃ : Box} {α β γ δ : ℤ}
    (hl : δ * b.lo = α * b₁.lo + β * b₂.lo + γ * b₃.lo)
    (hh : δ * b.hi = α * b₁.hi + β * b₂.hi + γ * b₃.hi) :
    δ * (times z b).lo = α * (times z b₁).lo + β * (times z b₂).lo + γ * (times z b₃).lo ∧
    δ * (times z b).hi = α * (times z b₁).hi + β * (times z b₂).hi + γ * (times z b₃).hi := by
  unfold times
  split_ifs
  · dsimp only
    exact ⟨by linear_combination z * hl, by linear_combination z * hh⟩
  · dsimp only
    exact ⟨by linear_combination z * hh, by linear_combination z * hl⟩
theorem shortF_comb {g g₁ g₂ g₃ : ℕ → ℕ → ℤ} {α β γ δ : ℤ} (J : ℕ)
    (h : ∀ m < 7, ∀ i, δ * g (m+1) i = α * g₁ (m+1) i + β * g₂ (m+1) i + γ * g₃ (m+1) i) :
    δ * (shortF g J).lo = α * (shortF g₁ J).lo + β * (shortF g₂ J).lo + γ * (shortF g₃ J).lo ∧
    δ * (shortF g J).hi = α * (shortF g₁ J).hi + β * (shortF g₂ J).hi + γ * (shortF g₃ J).hi := by
  have hc (m : ℕ) (hm : m < 7) :=
    have r := rowF_comb (a := lowOff (m+1)) (b := highOff (m+1)) J (h m hm)
    times_comb (coeff m) r.1 r.2
  simp only [shortF, Boxes.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro m hm
    exact (hc m (mem_range.mp hm)).1
  · apply Finset.sum_congr rfl
    intro m hm
    exact (hc m (mem_range.mp hm)).2
theorem split_eq {q R M c J Ng wq : ℕ} {G P Mm : ℕ → ℕ → ℤ}
    (h : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i,
      (Ng:ℤ) * (cnt q (idx (B := cap) R M k) c i : ℤ) = G k i + (wq:ℤ) * (P k i + Mm k i)) :
    (Ng:ℤ) * (shortBox q R M c J).lo =
      1 * (shortF G J).lo + (wq:ℤ) * (shortF P J).lo + (wq:ℤ) * (shortF Mm J).lo ∧
    (Ng:ℤ) * (shortBox q R M c J).hi =
      1 * (shortF G J).hi + (wq:ℤ) * (shortF P J).hi + (wq:ℤ) * (shortF Mm J).hi := by
  rw [shortBox_eq]
  exact shortF_comb (g := fun k i => (cnt q (idx (B := cap) R M k) c i : ℤ))
    (g₁ := G) (g₂ := P) (g₃ := Mm) (α := 1) (β := (wq:ℤ)) (γ := (wq:ℤ)) (δ := (Ng:ℤ)) J
    (fun m hm i => by
      have hh := h (m+1) (by omega) (by omega) i
      try dsimp only
      linear_combination hh)
def boxGR (q R D c x J fg : ℕ) (G : ℕ → ℕ → ℤ) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let nz : ℤ := (nonzeroDivs cap x).card
  let s := shortF G J
  let cc := center R cap x J
  ⟨(fg:ℤ)*s.lo + (840*h*cc.lo - 840*f*nz*(D:ℤ)*(3*(J:ℤ)+1)),
   (fg:ℤ)*s.hi + (840*h*cc.hi + 840*f*(nz*(D:ℤ)+13)*(3*(J:ℤ)+1))⟩
theorem box_split {q R M D c x J Ng wq fg : ℕ} {G P Mm : ℕ → ℕ → ℤ} (hfg : fac q = Ng * fg)
    (h : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i,
      (Ng:ℤ) * (cnt q (idx (B := cap) R M k) c i : ℤ) = G k i + (wq:ℤ) * (P k i + Mm k i)) :
    (box q R M D c x J).lo =
      (boxGR q R D c x J fg G).lo + ((wq:ℤ) * (fg:ℤ)) * ((shortF P J).lo + (shortF Mm J).lo) ∧
    (box q R M D c x J).hi =
      (boxGR q R D c x J fg G).hi + ((wq:ℤ) * (fg:ℤ)) * ((shortF P J).hi + (shortF Mm J).hi) := by
  obtain ⟨e1, e2⟩ := split_eq (J := J) h
  have hz : ((fac q : ℕ) : ℤ) = (Ng:ℤ) * (fg:ℤ) := by
    rw [hfg]
    push_cast
    try ring
  simp only [box, boxGR]
  constructor
  · linear_combination (shortBox q R M c J).lo * hz + (fg:ℤ) * e1
  · linear_combination (shortBox q R M c J).hi * hz + (fg:ℤ) * e2
def upSplit (Phi dn R Th j l u hiGR th : ℤ) : Bool :=
  decide (Th*(Phi*hiGR - l*dn)*(3360*(j+1)) + Phi*th*dn*u*R ≤ Th*dn*Phi*l*R)
def loSplit (Phi dn R Th j Ji l u loGR th : ℤ) : Bool :=
  decide (Th*(u*dn - Phi*loGR)*(3360*(j+1))*(Ji+1) + Phi*th*dn*l*R*(j+1) ≤ Th*dn*Phi*l*R*(Ji+1))
theorem split_test {Phi dn f4 R Th j Ji Jt R3 l u lo hi loGR hiGR sPl sMl sPu sMu
      thPl thMl thPu thMu : ℤ}
    (hdn : dn = 10080*R*f4) (hJt : Jt = 3*(j+1)) (hR3 : R3 = 3*R)
    (hPhi : 0 ≤ Phi) (hf : 0 ≤ f4) (hTh : 0 < Th) (hj : 0 ≤ j) (hJi : 0 ≤ Ji)
    (eu : hi = hiGR + f4*(sPu + sMu)) (el : lo = loGR + f4*(sPl + sMl))
    (pu : Th*(j+1)*sPu ≤ thPu*3*R*R*u) (mu : Th*(j+1)*sMu ≤ thMu*3*R*R*u)
    (pl : -(thPl*3*R*R*l) ≤ Th*(Ji+1)*sPl) (ml : -(thMl*3*R*R*l) ≤ Th*(Ji+1)*sMl)
    (up : upSplit Phi dn R Th j l u hiGR (thPu+thMu) = true)
    (lw : loSplit Phi dn R Th j Ji l u loGR (thPl+thMl) = true) :
    cellTest Phi dn R3 Jt l u lo hi = true := by
  unfold upSplit at up
  unfold loSplit at lw
  have hu := of_decide_eq_true up
  have hl := of_decide_eq_true lw
  unfold cellTest
  apply decide_eq_true
  subst hdn hJt hR3
  have hj1 : (0:ℤ) ≤ j+1 := by linarith
  have hJi1 : (0:ℤ) < Ji+1 := by linarith
  have c1 : (0:ℤ) ≤ Phi*f4*10080 := mul_nonneg (mul_nonneg hPhi hf) (by norm_num)
  have c0 : (0:ℤ) ≤ Phi*f4*10080*(j+1) := mul_nonneg c1 hj1
  constructor
  · have s1 := mul_le_mul_of_nonneg_left (add_le_add pl ml) c0
    have e1 : Th*(Ji+1)*Phi*10080*(j+1)*lo =
        Th*(Ji+1)*Phi*10080*(j+1)*(loGR + f4*(sPl + sMl)) := by
      rw [el]
    have key : (Th*(Ji+1)) * ((u*(10080*R*f4) - Phi*lo)*(3360*(3*(j+1)))) ≤
        (Th*(Ji+1)) * ((10080*R*f4)*Phi*l*(3*R)) := by
      linarith
    exact le_of_mul_le_mul_left key (mul_pos hTh hJi1)
  · have s1 := mul_le_mul_of_nonneg_left (add_le_add pu mu) c1
    have e1 : Th*Phi*10080*(j+1)*hi = Th*Phi*10080*(j+1)*(hiGR + f4*(sPu + sMu)) := by
      rw [eu]
    have key : Th * ((Phi*hi - l*(10080*R*f4))*(3360*(3*(j+1)))) ≤
        Th * ((10080*R*f4)*Phi*l*(3*R)) := by
      linarith
    exact le_of_mul_le_mul_left key hTh
theorem cell_split {q R M D a l u Jl Ju Ng wq fg : ℕ} {Th thPl thMl thPu thMu : ℤ}
    {G P Mm : ℕ → ℕ → ℤ}
    (hq : q ∈ L25) (hR : 0 < R) (ha : a < q) (hc : a.Coprime q) (L : LongCert q D)
    (hl : 4 ≤ l) (hlu : l ≤ u) (hu : u ≤ 11000000000000)
    (jll : (Jl : ℝ) ≤ (R : ℝ) * Real.log l) (jlh : 3 * (R : ℝ) * Real.log l < 3 * (Jl : ℝ) + 1)
    (jul : (Ju : ℝ) ≤ (R : ℝ) * Real.log u) (juh : 3 * (R : ℝ) * Real.log u < 3 * (Ju : ℝ) + 1)
    (hw : Ng = 4 * wq) (hfg : fac q = Ng * fg) (hTh : 0 < Th)
    (hsplit : ∀ k, 1 ≤ k → k ≤ 7 → ∀ i,
      (Ng:ℤ) * (cnt q (idx (B := cap) R M k) a i : ℤ) = G k i + (wq:ℤ) * (P k i + Mm k i))
    (pu : Th*((Ju:ℤ)+1)*(shortF P Ju).hi ≤ thPu*3*(R:ℤ)*(R:ℤ)*(u:ℤ))
    (mu : Th*((Ju:ℤ)+1)*(shortF Mm Ju).hi ≤ thMu*3*(R:ℤ)*(R:ℤ)*(u:ℤ))
    (pl : -(thPl*3*(R:ℤ)*(R:ℤ)*(l:ℤ)) ≤ Th*((Jl:ℤ)+1)*(shortF P Jl).lo)
    (ml : -(thMl*3*(R:ℤ)*(R:ℤ)*(l:ℤ)) ≤ Th*((Jl:ℤ)+1)*(shortF Mm Jl).lo)
    (up : upSplit (q.totient : ℤ) (den q R : ℤ) (R : ℤ) Th (Ju : ℤ) (l : ℤ) (u : ℤ)
      (boxGR q R D a u Ju fg G).hi (thPu+thMu) = true)
    (lw : loSplit (q.totient : ℤ) (den q R : ℤ) (R : ℤ) Th (Ju : ℤ) (Jl : ℤ) (l : ℤ) (u : ℤ)
      (boxGR q R D a l Jl fg G).lo (thPl+thMl) = true) :
    CellBound q a l u := by
  have bu := (box_split (M := M) (D := D) (x := u) (J := Ju) hfg hsplit).2
  have bl := (box_split (M := M) (D := D) (x := l) (J := Jl) hfg hsplit).1
  have hdn : ((den q R : ℕ) : ℤ) = 10080 * (R:ℤ) * ((wq:ℤ) * (fg:ℤ)) := by
    unfold den
    rw [hfg, hw]
    push_cast
    ring
  have hJt : ((3*(Ju+1) : ℕ) : ℤ) = 3*((Ju:ℤ)+1) := by
    push_cast
    try ring
  have t := split_test (R3 := 3*(R:ℤ)) hdn hJt rfl (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hTh (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) bu bl pu mu pl ml up lw
  have hJr : 3 * (R : ℝ) * Real.log u ≤ ((3*(Ju+1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Cells.cell (M := M) (Jt := 3*(Ju+1)) hq hR ha hc L hl hlu hu jll jlh jul juh hJr t
end CutSound.Split
end
end
section
noncomputable section
namespace CutSound.Pages
open Finset Boxes Refined Split
def M0 (g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, g i
def M1 (g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, (i:ℤ) * g i
def sbOff : ℕ → ℕ
  | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 4 | _ => 0
def taOff : ℕ → ℕ
  | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 1 | 7 => 1 | _ => 0
theorem lo_set {b : ℤ} {sb J : ℕ} (hb : b = 3 * (sb:ℤ)) (hs : sb ≤ J) :
    (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + b ≤ 3*(J:ℤ)) = range (J - sb + 1) := by
  subst hb
  ext i
  simp only [mem_filter, mem_range]
  omega
theorem hi_set {a : ℤ} {ta J : ℕ} (ha1 : -3*(ta:ℤ) - 3 < a) (ha2 : a ≤ -3*(ta:ℤ)) (ht : ta ≤ 1) :
    (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + a ≤ 3*(J:ℤ)) = range (J + ta + 1) := by
  ext i
  simp only [mem_filter, mem_range]
  omega
theorem rowF_lo_eq {a b : ℤ} {sb J : ℕ} (g : ℕ → ℤ) (hb : b = 3 * (sb:ℤ)) (hs : sb ≤ J) :
    (rowF a b g J).lo = 3 * M1 g (J - sb + 1) + a * M0 g (J - sb + 1) := by
  simp only [rowF]
  rw [lo_set hb hs]
  simp only [M0, M1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem rowF_hi_eq {a b : ℤ} {ta J : ℕ} (g : ℕ → ℤ) (ha1 : -3*(ta:ℤ) - 3 < a)
    (ha2 : a ≤ -3*(ta:ℤ)) (ht : ta ≤ 1) :
    (rowF a b g J).hi = 3 * M1 g (J + ta + 1) + b * M0 g (J + ta + 1) := by
  simp only [rowF]
  rw [hi_set ha1 ha2 ht]
  simp only [M0, M1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem rowF_table {k J : ℕ} (g : ℕ → ℤ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hJ : 4 ≤ J) :
    (rowF (lowOff k) (highOff k) g J).lo =
        3 * M1 g (J - sbOff k + 1) + lowOff k * M0 g (J - sbOff k + 1) ∧
    (rowF (lowOff k) (highOff k) g J).hi =
        3 * M1 g (J + taOff k + 1) + highOff k * M0 g (J + taOff k + 1) := by
  have hs : sbOff k ≤ J := by
    interval_cases k <;> simp only [sbOff] <;> omega
  have hb : highOff k = 3 * ((sbOff k : ℕ) : ℤ) := by
    interval_cases k <;> simp only [highOff, sbOff] <;> norm_num
  have ha1 : -3*((taOff k : ℕ) : ℤ) - 3 < lowOff k := by
    interval_cases k <;> simp only [lowOff, taOff] <;> norm_num
  have ha2 : lowOff k ≤ -3*((taOff k : ℕ) : ℤ) := by
    interval_cases k <;> simp only [lowOff, taOff] <;> norm_num
  have ht : taOff k ≤ 1 := by
    interval_cases k <;> simp only [taOff] <;> omega
  exact ⟨rowF_lo_eq g hb hs, rowF_hi_eq g ha1 ha2 ht⟩
theorem M0_split (g : ℕ → ℤ) (w n : ℕ) : M0 g (w + n) = M0 g w + ∑ i ∈ range n, g (w + i) := by
  simp only [M0, Finset.sum_range_add]
theorem M1_split (g : ℕ → ℤ) (w n : ℕ) :
    M1 g (w + n) = M1 g w + ∑ i ∈ range n, ((w + i : ℕ) : ℤ) * g (w + i) := by
  simp only [M1, Finset.sum_range_add]
end CutSound.Pages
end
end
section
noncomputable section
namespace CutSound.PagesRows
open Finset CutSound.Word CutSound.ChainUW CutSound.PagesShort
def rowSum (gk : ℕ → ℤ) (e : ℤ) (N : ℕ) : ℤ := ∑ i ∈ range N, (3 * (i : ℤ) + e) * gk i
theorem rowSum_split (gk : ℕ → ℤ) (e : ℤ) (A B : ℕ) :
    rowSum gk e (A + B) - rowSum gk e A = ∑ L ∈ range B, (3 * ((A + L : ℕ) : ℤ) + e) * gk (A + L) := by
  unfold rowSum
  rw [Finset.sum_range_add]
  ring
theorem rowLo_sum (gk : ℕ → ℤ) (k J : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hJ : 4 ≤ J) (e : ℤ)
    (he : Refined.lowOff k = e) (N : ℕ) (hN : J - Pages.sbOff k + 1 = N) :
    (Split.rowF (Refined.lowOff k) (Refined.highOff k) gk J).lo = rowSum gk e N := by
  rw [(Pages.rowF_table gk hk1 hk7 hJ).1, he, hN]
  simp only [rowSum, Pages.M0, Pages.M1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem rowHi_sum (gk : ℕ → ℤ) (k J : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hJ : 4 ≤ J) (e : ℤ)
    (he : Refined.highOff k = e) (N : ℕ) (hN : J + Pages.taOff k + 1 = N) :
    (Split.rowF (Refined.lowOff k) (Refined.highOff k) gk J).hi = rowSum gk e N := by
  rw [(Pages.rowF_table gk hk1 hk7 hJ).2, he, hN]
  simp only [rowSum, Pages.M0, Pages.M1, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem times_lo_pos {z : ℤ} (b : Boxes.Box) (hz : 0 ≤ z) : (Boxes.times z b).lo = z * b.lo := by
  unfold Boxes.times
  rw [if_pos hz]
theorem times_lo_neg {z : ℤ} (b : Boxes.Box) (hz : ¬ 0 ≤ z) : (Boxes.times z b).lo = z * b.hi := by
  unfold Boxes.times
  rw [if_neg hz]
theorem times_hi_pos {z : ℤ} (b : Boxes.Box) (hz : 0 ≤ z) : (Boxes.times z b).hi = z * b.hi := by
  unfold Boxes.times
  rw [if_pos hz]
theorem times_hi_neg {z : ℤ} (b : Boxes.Box) (hz : ¬ 0 ≤ z) : (Boxes.times z b).hi = z * b.lo := by
  unfold Boxes.times
  rw [if_neg hz]
theorem shortF_lo (g : ℕ → ℕ → ℤ) (J : ℕ) :
    (Split.shortF g J).lo =
      840 * (Split.rowF (Refined.lowOff 1) (Refined.highOff 1) (g 1) J).lo -
      420 * (Split.rowF (Refined.lowOff 2) (Refined.highOff 2) (g 2) J).hi +
      280 * (Split.rowF (Refined.lowOff 3) (Refined.highOff 3) (g 3) J).lo -
      210 * (Split.rowF (Refined.lowOff 4) (Refined.highOff 4) (g 4) J).hi +
      168 * (Split.rowF (Refined.lowOff 5) (Refined.highOff 5) (g 5) J).lo -
      140 * (Split.rowF (Refined.lowOff 6) (Refined.highOff 6) (g 6) J).hi +
      120 * (Split.rowF (Refined.lowOff 7) (Refined.highOff 7) (g 7) J).lo := by
  have p0 : (0:ℤ) ≤ 840 := by norm_num
  have n1 : ¬ (0:ℤ) ≤ -420 := by norm_num
  have p2 : (0:ℤ) ≤ 280 := by norm_num
  have n3 : ¬ (0:ℤ) ≤ -210 := by norm_num
  have p4 : (0:ℤ) ≤ 168 := by norm_num
  have n5 : ¬ (0:ℤ) ≤ -140 := by norm_num
  have p6 : (0:ℤ) ≤ 120 := by norm_num
  simp only [Split.shortF, Boxes.sum, Finset.sum_range_succ, Finset.sum_range_zero, Node.coeff]
  rw [times_lo_pos _ p0, times_lo_neg _ n1, times_lo_pos _ p2, times_lo_neg _ n3, times_lo_pos _ p4,
    times_lo_neg _ n5, times_lo_pos _ p6]
  ring
theorem shortF_hi (g : ℕ → ℕ → ℤ) (J : ℕ) :
    (Split.shortF g J).hi =
      840 * (Split.rowF (Refined.lowOff 1) (Refined.highOff 1) (g 1) J).hi -
      420 * (Split.rowF (Refined.lowOff 2) (Refined.highOff 2) (g 2) J).lo +
      280 * (Split.rowF (Refined.lowOff 3) (Refined.highOff 3) (g 3) J).hi -
      210 * (Split.rowF (Refined.lowOff 4) (Refined.highOff 4) (g 4) J).lo +
      168 * (Split.rowF (Refined.lowOff 5) (Refined.highOff 5) (g 5) J).hi -
      140 * (Split.rowF (Refined.lowOff 6) (Refined.highOff 6) (g 6) J).lo +
      120 * (Split.rowF (Refined.lowOff 7) (Refined.highOff 7) (g 7) J).hi := by
  have p0 : (0:ℤ) ≤ 840 := by norm_num
  have n1 : ¬ (0:ℤ) ≤ -420 := by norm_num
  have p2 : (0:ℤ) ≤ 280 := by norm_num
  have n3 : ¬ (0:ℤ) ≤ -210 := by norm_num
  have p4 : (0:ℤ) ≤ 168 := by norm_num
  have n5 : ¬ (0:ℤ) ≤ -140 := by norm_num
  have p6 : (0:ℤ) ≤ 120 := by norm_num
  simp only [Split.shortF, Boxes.sum, Finset.sum_range_succ, Finset.sum_range_zero, Node.coeff]
  rw [times_hi_pos _ p0, times_hi_neg _ n1, times_hi_pos _ p2, times_hi_neg _ n3, times_hi_pos _ p4,
    times_hi_neg _ n5, times_hi_pos _ p6]
  ring
def termSum (n Wb : ℕ) (t : Pilot.Nodes.OTerm) (f : ℕ → ℕ) (m : ℕ) : ℤ :=
  ∑ L ∈ range m, (3 * ((Wb : ℤ) + L) * (((t.cp : ℤ) - (t.cn : ℤ)) * (mvF n t.up t.dn f L : ℤ)) +
    ((t.ep : ℤ) - (t.en : ℤ)) * (mvF n t.up t.dn f L : ℤ))
theorem pRun_nil (n Wb : ℕ) (fs : List (ℕ → ℕ)) (m : ℕ) : pRun n Wb [] fs m = 0 := by
  unfold pRun
  apply Finset.sum_eq_zero
  intro L _
  show 3 * ((Wb : ℤ) + L) * 0 + 0 = 0
  ring
theorem pRun_cons (n Wb : ℕ) (t : Pilot.Nodes.OTerm) (ts : List Pilot.Nodes.OTerm) (f : ℕ → ℕ)
    (fs : List (ℕ → ℕ)) (m : ℕ) :
    pRun n Wb (t :: ts) (f :: fs) m = pRun n Wb ts fs m + termSum n Wb t f m := by
  unfold pRun termSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro L _
  show 3 * ((Wb : ℤ) + L) * (comboL n false ts fs L + ((t.cp : ℤ) - (t.cn : ℤ)) * (mvF n t.up t.dn f L : ℤ)) +
      (comboL n true ts fs L + ((t.ep : ℤ) - (t.en : ℤ)) * (mvF n t.up t.dn f L : ℤ)) =
    3 * ((Wb : ℤ) + L) * comboL n false ts fs L + comboL n true ts fs L +
      (3 * ((Wb : ℤ) + L) * (((t.cp : ℤ) - (t.cn : ℤ)) * (mvF n t.up t.dn f L : ℤ)) +
        ((t.ep : ℤ) - (t.en : ℤ)) * (mvF n t.up t.dn f L : ℤ))
  ring
theorem termSum_eq (n Wb m up dn cp cn ep en : ℕ) (f : ℕ → ℕ) (gk : ℕ → ℤ) (c e : ℤ)
    (hud : up = 0 ∨ dn = 0) (hc : (cp : ℤ) - (cn : ℤ) = c)
    (hE : (ep : ℤ) - (en : ℤ) = c * (3 * ((dn : ℤ) - (up : ℤ)) + e))
    (hm : m + dn ≤ n) (hum : up ≤ m) (hf : ∀ L < n, (f L : ℤ) = gk (Wb + L))
    (N N0 : ℕ) (hN : Wb + dn + (m - up) = N) (hN0 : Wb + dn = N0) :
    termSum n Wb ⟨up, dn, cp, cn, ep, en⟩ f m = c * (rowSum gk e N - rowSum gk e N0) := by
  subst hN hN0
  rw [rowSum_split]
  have h1 : termSum n Wb ⟨up, dn, cp, cn, ep, en⟩ f m =
      ∑ L ∈ range m, c * ((3 * ((Wb : ℤ) + L) + 3 * ((dn : ℤ) - (up : ℤ)) + e) * (mvF n up dn f L : ℤ)) := by
    unfold termSum
    apply Finset.sum_congr rfl
    intro L _
    show 3 * ((Wb : ℤ) + L) * (((cp : ℤ) - (cn : ℤ)) * (mvF n up dn f L : ℤ)) +
        ((ep : ℤ) - (en : ℤ)) * (mvF n up dn f L : ℤ) = _
    rw [hc, hE]
    ring
  rw [h1, Finset.mul_sum]
  rcases hud with hu | hd
  · subst hu
    rw [Nat.sub_zero]
    apply Finset.sum_congr rfl
    intro L hL
    have hL' : L < m := Finset.mem_range.mp hL
    have hcnd : L + dn < n ∧ 0 ≤ L + dn := ⟨by omega, Nat.zero_le _⟩
    have hmv : mvF n 0 dn f L = f (L + dn) := by
      unfold mvF
      rw [if_pos hcnd, Nat.sub_zero]
    have e1 : Wb + (L + dn) = Wb + dn + L := by omega
    rw [hmv, hf (L + dn) (by omega), e1]
    push_cast
    ring
  · subst hd
    obtain ⟨k, rfl⟩ : ∃ k, m = up + k := ⟨m - up, by omega⟩
    rw [Nat.add_sub_cancel_left, Finset.sum_range_add]
    have h0 : ∑ L ∈ range up, c * ((3 * ((Wb : ℤ) + L) + 3 * (((0 : ℕ) : ℤ) - (up : ℤ)) + e) *
        (mvF n up 0 f L : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro L hL
      have hL' : L < up := Finset.mem_range.mp hL
      have hcnd : ¬ (L + 0 < n ∧ up ≤ L + 0) := fun hh => absurd hh.2 (by omega)
      have hmv : mvF n up 0 f L = 0 := by
        unfold mvF
        rw [if_neg hcnd]
      rw [hmv]
      simp
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro L hL
    have hL' : L < k := Finset.mem_range.mp hL
    have hcnd : up + L + 0 < n ∧ up ≤ up + L + 0 := ⟨by omega, by omega⟩
    have hmv : mvF n up 0 f (up + L) = f L := by
      unfold mvF
      rw [if_pos hcnd]
      congr 1
      omega
    rw [hmv, hf L (by omega), Nat.add_zero]
    push_cast
    ring
def wins7 (F : ℕ → ℕ → ℕ) : List (ℕ → ℕ) := [F 1, F 2, F 3, F 4, F 5, F 6, F 7]
def Klo (g : ℕ → ℕ → ℤ) (Wb : ℕ) : ℤ :=
  840 * rowSum (g 1) 0 Wb - 420 * rowSum (g 2) 3 (Wb + 1) + 280 * rowSum (g 3) (-2) Wb -
    210 * rowSum (g 4) 6 (Wb + 1) + 168 * rowSum (g 5) (-2) Wb - 140 * rowSum (g 6) 9 (Wb + 2) +
    120 * rowSum (g 7) (-3) Wb
def Khi (g : ℕ → ℕ → ℤ) (Wb : ℕ) : ℤ :=
  840 * rowSum (g 1) 3 (Wb + 1) - 420 * rowSum (g 2) (-1) Wb + 280 * rowSum (g 3) 6 (Wb + 1) -
    210 * rowSum (g 4) (-2) Wb + 168 * rowSum (g 5) 9 (Wb + 1) - 140 * rowSum (g 6) (-3) Wb +
    120 * rowSum (g 7) 12 (Wb + 2)
theorem shortLo_lanes (g : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℕ) (n Wb j : ℕ) (hj : j + 6 ≤ n)
    (hF : ∀ k L, L < n → (F k L : ℤ) = g k (Wb + L)) :
    Klo g Wb + pRun n Wb Pilot.Nodes.termsLo (wins7 F) (j + 4) = (Split.shortF g (Wb + 4 + j)).lo := by
  have hJ : 4 ≤ Wb + 4 + j := by omega
  simp only [Pilot.Nodes.termsLo, wins7, pRun_cons, pRun_nil]
  rw [termSum_eq n Wb (j + 4) 0 0 840 0 0 0 (F 1) (g 1) 840 0 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 1) (Wb + j + 4) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 1 0 420 0 2520 (F 2) (g 2) (-420) 3 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 2) (Wb + j + 5) (Wb + 1) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 1 0 280 0 0 1400 (F 3) (g 3) 280 (-2) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 3) (Wb + j + 3) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 1 0 210 0 1890 (F 4) (g 4) (-210) 6 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 4) (Wb + j + 5) (Wb + 1) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 2 0 168 0 0 1344 (F 5) (g 5) 168 (-2) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 5) (Wb + j + 2) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 2 0 140 0 2100 (F 6) (g 6) (-140) 9 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 6) (Wb + j + 6) (Wb + 2) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 3 0 120 0 0 1440 (F 7) (g 7) 120 (-3) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 7) (Wb + j + 1) Wb (by omega) (by omega)]
  rw [shortF_lo,
    rowLo_sum (g 1) 1 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 0 rfl (Wb + j + 4)
      (by have : Pages.sbOff 1 = 1 := rfl; omega),
    rowHi_sum (g 2) 2 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 3 rfl (Wb + j + 5)
      (by have : Pages.taOff 2 = 0 := rfl; omega),
    rowLo_sum (g 3) 3 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-2) rfl (Wb + j + 3)
      (by have : Pages.sbOff 3 = 2 := rfl; omega),
    rowHi_sum (g 4) 4 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 6 rfl (Wb + j + 5)
      (by have : Pages.taOff 4 = 0 := rfl; omega),
    rowLo_sum (g 5) 5 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-2) rfl (Wb + j + 2)
      (by have : Pages.sbOff 5 = 3 := rfl; omega),
    rowHi_sum (g 6) 6 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 9 rfl (Wb + j + 6)
      (by have : Pages.taOff 6 = 1 := rfl; omega),
    rowLo_sum (g 7) 7 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-3) rfl (Wb + j + 1)
      (by have : Pages.sbOff 7 = 4 := rfl; omega)]
  unfold Klo
  ring
theorem shortHi_lanes (g : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℕ) (n Wb j : ℕ) (hj : j + 6 ≤ n)
    (hF : ∀ k L, L < n → (F k L : ℤ) = g k (Wb + L)) :
    Khi g Wb + pRun n Wb Pilot.Nodes.termsHi (wins7 F) (j + 4) = (Split.shortF g (Wb + 4 + j)).hi := by
  have hJ : 4 ≤ Wb + 4 + j := by omega
  simp only [Pilot.Nodes.termsHi, wins7, pRun_cons, pRun_nil]
  rw [termSum_eq n Wb (j + 4) 0 1 840 0 5040 0 (F 1) (g 1) 840 3 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 1) (Wb + j + 5) (Wb + 1) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 0 0 420 420 0 (F 2) (g 2) (-420) (-1) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 2) (Wb + j + 4) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 1 280 0 2520 0 (F 3) (g 3) 280 6 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 3) (Wb + j + 5) (Wb + 1) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 1 0 0 210 1050 0 (F 4) (g 4) (-210) (-2) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 4) (Wb + j + 3) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 1 168 0 2016 0 (F 5) (g 5) 168 9 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 5) (Wb + j + 5) (Wb + 1) (by omega) (by omega),
    termSum_eq n Wb (j + 4) 2 0 0 140 1260 0 (F 6) (g 6) (-140) (-3) (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 6) (Wb + j + 2) Wb (by omega) (by omega),
    termSum_eq n Wb (j + 4) 0 2 120 0 2160 0 (F 7) (g 7) 120 12 (by decide) (by norm_num) (by norm_num)
      (by omega) (by omega) (hF 7) (Wb + j + 6) (Wb + 2) (by omega) (by omega)]
  rw [shortF_hi,
    rowHi_sum (g 1) 1 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 3 rfl (Wb + j + 5)
      (by have : Pages.taOff 1 = 0 := rfl; omega),
    rowLo_sum (g 2) 2 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-1) rfl (Wb + j + 4)
      (by have : Pages.sbOff 2 = 1 := rfl; omega),
    rowHi_sum (g 3) 3 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 6 rfl (Wb + j + 5)
      (by have : Pages.taOff 3 = 0 := rfl; omega),
    rowLo_sum (g 4) 4 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-2) rfl (Wb + j + 3)
      (by have : Pages.sbOff 4 = 2 := rfl; omega),
    rowHi_sum (g 5) 5 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 9 rfl (Wb + j + 5)
      (by have : Pages.taOff 5 = 0 := rfl; omega),
    rowLo_sum (g 6) 6 (Wb + 4 + j) (by norm_num) (by norm_num) hJ (-3) rfl (Wb + j + 2)
      (by have : Pages.sbOff 6 = 3 := rfl; omega),
    rowHi_sum (g 7) 7 (Wb + 4 + j) (by norm_num) (by norm_num) hJ 12 rfl (Wb + j + 6)
      (by have : Pages.taOff 7 = 1 := rfl; omega)]
  unfold Khi
  ring
theorem wins7_fits {w n : ℕ} (F : ℕ → ℕ → ℕ) (hFfit : ∀ k, Fits w n (F k)) : ∀ f ∈ wins7 F, Fits w n f := by
  intro f hf
  simp [wins7] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hFfit _
theorem sideLo_rep (w n h beta Wb Kp Kn : ℕ) (g : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℕ)
    (hw : 0 < w) (hn6 : 6 ≤ n) (hn : n ≤ 2^40) (hh : n ≤ 2^h)
    (hFfit : ∀ k, Fits w n (F k)) (hF : ∀ k L, L < n → (F k L : ℤ) = g k (Wb + L))
    (hK : (Kp : ℤ) - Kn = Klo g Wb)
    (hGb : ∀ L < n, 0 ≤ comboL n false Pilot.Nodes.termsLo (wins7 F) L + beta ∧
      comboL n false Pilot.Nodes.termsLo (wins7 F) L + beta < 2^w)
    (hP : ∀ m < n, -(2:ℤ)^(w-1) ≤ pRun n Wb Pilot.Nodes.termsLo (wins7 F) m ∧
      pRun n Wb Pilot.Nodes.termsLo (wins7 F) m < 2^(w-1)) :
    Rep w (n-5) (Pilot.Nodes.shortSide w n h beta Wb Kp Kn Pilot.Nodes.termsLo ((wins7 F).map (packed w n)))
      (fun j => (Split.shortF g (Wb + 4 + j)).lo) := by
  have h2 : ∀ t ∈ Pilot.Nodes.termsLo, t.dn ≤ 2 := by decide
  have hd : ∀ t ∈ Pilot.Nodes.termsLo, t.dn ≤ n := fun t ht => le_trans (h2 t ht) (by omega)
  have hR := shortSide_rep w n h beta Wb Kp Kn Pilot.Nodes.termsLo (wins7 F) hw (by omega) hn hh hd
    (wins7_fits F hFfit) hGb hP
  apply rep_congr (rep_mono (show n - 5 ≤ n - 4 by omega) hR)
  intro j hj
  show (Kp : ℤ) - Kn + pRun n Wb Pilot.Nodes.termsLo (wins7 F) (j + 4) = (Split.shortF g (Wb + 4 + j)).lo
  rw [hK]
  exact shortLo_lanes g F n Wb j (by omega) hF
theorem sideHi_rep (w n h beta Wb Kp Kn : ℕ) (g : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℕ)
    (hw : 0 < w) (hn6 : 6 ≤ n) (hn : n ≤ 2^40) (hh : n ≤ 2^h)
    (hFfit : ∀ k, Fits w n (F k)) (hF : ∀ k L, L < n → (F k L : ℤ) = g k (Wb + L))
    (hK : (Kp : ℤ) - Kn = Khi g Wb)
    (hGb : ∀ L < n, 0 ≤ comboL n false Pilot.Nodes.termsHi (wins7 F) L + beta ∧
      comboL n false Pilot.Nodes.termsHi (wins7 F) L + beta < 2^w)
    (hP : ∀ m < n, -(2:ℤ)^(w-1) ≤ pRun n Wb Pilot.Nodes.termsHi (wins7 F) m ∧
      pRun n Wb Pilot.Nodes.termsHi (wins7 F) m < 2^(w-1)) :
    Rep w (n-5) (Pilot.Nodes.shortSide w n h beta Wb Kp Kn Pilot.Nodes.termsHi ((wins7 F).map (packed w n)))
      (fun j => (Split.shortF g (Wb + 4 + j)).hi) := by
  have h2 : ∀ t ∈ Pilot.Nodes.termsHi, t.dn ≤ 2 := by decide
  have hd : ∀ t ∈ Pilot.Nodes.termsHi, t.dn ≤ n := fun t ht => le_trans (h2 t ht) (by omega)
  have hR := shortSide_rep w n h beta Wb Kp Kn Pilot.Nodes.termsHi (wins7 F) hw (by omega) hn hh hd
    (wins7_fits F hFfit) hGb hP
  apply rep_congr (rep_mono (show n - 5 ≤ n - 4 by omega) hR)
  intro j hj
  show (Kp : ℤ) - Kn + pRun n Wb Pilot.Nodes.termsHi (wins7 F) (j + 4) = (Split.shortF g (Wb + 4 + j)).hi
  rw [hK]
  exact shortHi_lanes g F n Wb j (by omega) hF
end CutSound.PagesRows
end
end
section
noncomputable section
namespace CutSound.PagesU5
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesRows CutSound.PagesU1 CutSound.PagesU1b
def A0 (g : ℕ → ℕ → ℕ → ℕ) (k s N : ℕ) : ℕ := ∑ b ∈ range N, 6 * g k b s
def A1 (g : ℕ → ℕ → ℕ → ℕ) (k s N : ℕ) : ℕ := ∑ b ∈ range N, b * (6 * g k b s)
def StOK (g : ℕ → ℕ → ℕ → ℕ) (St Wb : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 7 → ∀ s < 6,
    Pilot.NodesU.stA St k s 0 = A0 g k s Wb ∧ Pilot.NodesU.stA St k s 1 = A1 g k s Wb
theorem rowSum_eq (g : ℕ → ℕ → ℕ → ℕ) (k s : ℕ) (e : ℤ) (N : ℕ) :
    rowSum (fun i => ((6 * g k i s : ℕ) : ℤ)) e N = 3 * (A1 g k s N : ℤ) + e * (A0 g k s N : ℤ) := by
  unfold rowSum A0 A1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem fld_zero (wd i : ℕ) : Pilot.NodesU.fld wd i 0 = 0 := by
  simp [Pilot.NodesU.fld]
theorem mom_eq (g : ℕ → ℕ → ℕ → ℕ) {St Wb W k s : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) (hs : s < 6)
    (hSt : StOK g St Wb) (hW : ∀ L < 2, Pilot.NodesU.fld 96 L W = 6 * g k (Wb + L) s) {dn : ℕ} (hdn : dn ≤ 2) :
    Pilot.NodesU.mom St Wb W k s dn 0 = A0 g k s (Wb + dn) ∧
    Pilot.NodesU.mom St Wb W k s dn 1 = A1 g k s (Wb + dn) := by
  obtain ⟨h0, h1⟩ := hSt k hk1 hk7 s hs
  have w0 := hW 0 (by norm_num)
  have w1 := hW 1 (by norm_num)
  rw [Nat.add_zero] at w0
  have a01 : A0 g k s (Wb + 1) = A0 g k s Wb + 6 * g k Wb s := Finset.sum_range_succ _ _
  have a11 : A1 g k s (Wb + 1) = A1 g k s Wb + Wb * (6 * g k Wb s) := Finset.sum_range_succ _ _
  have a02 : A0 g k s (Wb + 2) = A0 g k s (Wb + 1) + 6 * g k (Wb + 1) s := Finset.sum_range_succ _ _
  have a12 : A1 g k s (Wb + 2) = A1 g k s (Wb + 1) + (Wb + 1) * (6 * g k (Wb + 1) s) := Finset.sum_range_succ _ _
  have n10 : ¬ ((1:ℕ) ≤ 0) := by norm_num
  have n20 : ¬ ((2:ℕ) ≤ 0) := by norm_num
  have n21 : ¬ ((2:ℕ) ≤ 1) := by norm_num
  have p11 : (1:ℕ) ≤ 1 := le_refl 1
  have p12 : (1:ℕ) ≤ 2 := by norm_num
  have p22 : (2:ℕ) ≤ 2 := le_refl 2
  have z0 : (0:ℕ) = 0 := rfl
  have z1 : ¬ ((1:ℕ) = 0) := by norm_num
  interval_cases dn
  · constructor
    · show Pilot.NodesU.stA St k s 0 + (if 1 ≤ 0 then (if (0:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 0 then (if (0:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A0 g k s (Wb + 0)
      rw [if_neg n10, if_neg n20, h0]
      all_goals ring
    · show Pilot.NodesU.stA St k s 1 + (if 1 ≤ 0 then (if (1:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 0 then (if (1:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A1 g k s (Wb + 0)
      rw [if_neg n10, if_neg n20, h1]
      all_goals ring
  · constructor
    · show Pilot.NodesU.stA St k s 0 + (if 1 ≤ 1 then (if (0:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 1 then (if (0:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A0 g k s (Wb + 1)
      rw [if_pos p11, if_pos z0, if_neg n21, h0, w0, a01]
      all_goals ring
    · show Pilot.NodesU.stA St k s 1 + (if 1 ≤ 1 then (if (1:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 1 then (if (1:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A1 g k s (Wb + 1)
      rw [if_pos p11, if_neg z1, if_neg n21, h1, w0, a11]
      all_goals ring
  · constructor
    · show Pilot.NodesU.stA St k s 0 + (if 1 ≤ 2 then (if (0:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 2 then (if (0:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A0 g k s (Wb + 2)
      rw [if_pos p12, if_pos z0, if_pos p22, if_pos z0, h0, w0, w1, a02, a01]
      all_goals ring
    · show Pilot.NodesU.stA St k s 1 + (if 1 ≤ 2 then (if (1:ℕ) = 0 then 1 else Wb) * Pilot.NodesU.fld 96 0 W else 0) +
        (if 2 ≤ 2 then (if (1:ℕ) = 0 then 1 else Wb + 1) * Pilot.NodesU.fld 96 1 W else 0) = A1 g k s (Wb + 2)
      rw [if_pos p12, if_neg z1, if_pos p22, if_neg z1, h1, w0, w1, a12, a11]
      all_goals ring
def gz6 (g : ℕ → ℕ → ℕ → ℕ) (s : ℕ) : ℕ → ℕ → ℤ := fun k i => ((6 * g k i s : ℕ) : ℤ)
theorem kLo_eq (g : ℕ → ℕ → ℕ → ℕ) {St Wb s W2 W3 W4 W5 W6 W7 : ℕ} (hs : s < 6) (hSt : StOK g St Wb)
    (h1 : ∀ L < 2, 6 * g 1 (Wb + L) s = 0)
    (hw2 : ∀ L < 2, Pilot.NodesU.fld 96 L W2 = 6 * g 2 (Wb + L) s)
    (hw3 : ∀ L < 2, Pilot.NodesU.fld 96 L W3 = 6 * g 3 (Wb + L) s)
    (hw4 : ∀ L < 2, Pilot.NodesU.fld 96 L W4 = 6 * g 4 (Wb + L) s)
    (hw5 : ∀ L < 2, Pilot.NodesU.fld 96 L W5 = 6 * g 5 (Wb + L) s)
    (hw6 : ∀ L < 2, Pilot.NodesU.fld 96 L W6 = 6 * g 6 (Wb + L) s)
    (hw7 : ∀ L < 2, Pilot.NodesU.fld 96 L W7 = 6 * g 7 (Wb + L) s) :
    ((Pilot.NodesU.kpLo St Wb s 0 W3 W5 W7 : ℕ) : ℤ) - (Pilot.NodesU.knLo St Wb s W2 W3 W4 W5 W6 W7 : ℕ) =
      Klo (gz6 g s) Wb := by
  have hw1 : ∀ L < 2, Pilot.NodesU.fld 96 L 0 = 6 * g 1 (Wb + L) s := fun L hL => by rw [h1 L hL, fld_zero]
  have m1 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 1) (by norm_num) (by norm_num) hs hSt hw1 hdn
  have m2 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 2) (by norm_num) (by norm_num) hs hSt hw2 hdn
  have m3 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 3) (by norm_num) (by norm_num) hs hSt hw3 hdn
  have m4 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 4) (by norm_num) (by norm_num) hs hSt hw4 hdn
  have m5 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 5) (by norm_num) (by norm_num) hs hSt hw5 hdn
  have m6 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 6) (by norm_num) (by norm_num) hs hSt hw6 hdn
  have m7 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 7) (by norm_num) (by norm_num) hs hSt hw7 hdn
  unfold Pilot.NodesU.kpLo Pilot.NodesU.knLo Klo gz6
  rw [(m1 0 (by norm_num)).2, (m3 0 (by norm_num)).2, (m5 0 (by norm_num)).2, (m7 0 (by norm_num)).2,
    (m2 1 (by norm_num)).2, (m2 1 (by norm_num)).1, (m3 0 (by norm_num)).1, (m4 1 (by norm_num)).2,
    (m4 1 (by norm_num)).1, (m5 0 (by norm_num)).1, (m6 2 (by norm_num)).2, (m6 2 (by norm_num)).1,
    (m7 0 (by norm_num)).1]
  simp only [rowSum_eq, Nat.add_zero]
  push_cast <;> ring
theorem kHi_eq (g : ℕ → ℕ → ℕ → ℕ) {St Wb s W2 W3 W4 W5 W6 W7 : ℕ} (hs : s < 6) (hSt : StOK g St Wb)
    (h1 : ∀ L < 2, 6 * g 1 (Wb + L) s = 0)
    (hw2 : ∀ L < 2, Pilot.NodesU.fld 96 L W2 = 6 * g 2 (Wb + L) s)
    (hw3 : ∀ L < 2, Pilot.NodesU.fld 96 L W3 = 6 * g 3 (Wb + L) s)
    (hw4 : ∀ L < 2, Pilot.NodesU.fld 96 L W4 = 6 * g 4 (Wb + L) s)
    (hw5 : ∀ L < 2, Pilot.NodesU.fld 96 L W5 = 6 * g 5 (Wb + L) s)
    (hw6 : ∀ L < 2, Pilot.NodesU.fld 96 L W6 = 6 * g 6 (Wb + L) s)
    (hw7 : ∀ L < 2, Pilot.NodesU.fld 96 L W7 = 6 * g 7 (Wb + L) s) :
    ((Pilot.NodesU.kpHi St Wb s 0 W2 W3 W4 W5 W6 W7 : ℕ) : ℤ) - (Pilot.NodesU.knHi St Wb s W2 W4 W6 : ℕ) =
      Khi (gz6 g s) Wb := by
  have hw1 : ∀ L < 2, Pilot.NodesU.fld 96 L 0 = 6 * g 1 (Wb + L) s := fun L hL => by rw [h1 L hL, fld_zero]
  have m1 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 1) (by norm_num) (by norm_num) hs hSt hw1 hdn
  have m2 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 2) (by norm_num) (by norm_num) hs hSt hw2 hdn
  have m3 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 3) (by norm_num) (by norm_num) hs hSt hw3 hdn
  have m4 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 4) (by norm_num) (by norm_num) hs hSt hw4 hdn
  have m5 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 5) (by norm_num) (by norm_num) hs hSt hw5 hdn
  have m6 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 6) (by norm_num) (by norm_num) hs hSt hw6 hdn
  have m7 := fun dn (hdn : dn ≤ 2) => mom_eq g (k := 7) (by norm_num) (by norm_num) hs hSt hw7 hdn
  unfold Pilot.NodesU.kpHi Pilot.NodesU.knHi Khi gz6
  rw [(m1 1 (by norm_num)).2, (m1 1 (by norm_num)).1, (m2 0 (by norm_num)).1, (m3 1 (by norm_num)).2,
    (m3 1 (by norm_num)).1, (m4 0 (by norm_num)).1, (m5 1 (by norm_num)).2, (m5 1 (by norm_num)).1,
    (m6 0 (by norm_num)).1, (m7 2 (by norm_num)).2, (m7 2 (by norm_num)).1, (m2 0 (by norm_num)).2,
    (m4 0 (by norm_num)).2, (m6 0 (by norm_num)).2]
  simp only [rowSum_eq, Nat.add_zero]
  push_cast <;> ring
def csum (e : Bool) (ts : List Pilot.Nodes.OTerm) : ℕ := (ts.map (fun t => coefP e t + coefN e t)).sum
theorem comboL_bound (n : ℕ) (e : Bool) (D : ℕ) : ∀ (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ)),
    (∀ f ∈ fs, ∀ L < n, f L ≤ D) → ∀ L,
      -((csum e ts : ℤ) * D) ≤ comboL n e ts fs L ∧ comboL n e ts fs L ≤ (csum e ts : ℤ) * D
  | [], _, _, L => by
    simp [comboL, csum]
  | t :: ts, [], _, L => by
    have : (0:ℤ) ≤ (csum e (t :: ts) : ℤ) * D := by positivity
    simp only [comboL]
    constructor <;> linarith
  | t :: ts, f :: fs, hf, L => by
    obtain ⟨i1, i2⟩ := comboL_bound n e D ts fs (fun g hg => hf g (by simp [hg])) L
    have hm0 : (0:ℤ) ≤ (mvF n t.up t.dn f L : ℤ) := Nat.cast_nonneg _
    have hmD : (mvF n t.up t.dn f L : ℤ) ≤ D := by
      have : mvF n t.up t.dn f L ≤ D := by
        unfold mvF
        split
        · next hc => exact hf f (by simp) _ (by omega)
        · exact Nat.zero_le _
      exact_mod_cast this
    have hcs : (csum e (t :: ts) : ℤ) = (coefP e t : ℤ) + (coefN e t : ℤ) + (csum e ts : ℤ) := by
      simp only [csum, List.map_cons, List.sum_cons]
      push_cast <;> ring
    have hp : (0:ℤ) ≤ coefP e t := Nat.cast_nonneg _
    have hq : (0:ℤ) ≤ coefN e t := Nat.cast_nonneg _
    show -((csum e (t :: ts) : ℤ) * D) ≤ comboL n e ts fs L + ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn f L : ℤ) ∧
      comboL n e ts fs L + ((coefP e t : ℤ) - (coefN e t : ℤ)) * (mvF n t.up t.dn f L : ℤ) ≤ (csum e (t :: ts) : ℤ) * D
    rw [hcs]
    constructor
    · nlinarith [mul_nonneg hp hm0, mul_nonneg hq hm0, mul_nonneg hp (sub_nonneg.mpr hmD),
        mul_nonneg hq (sub_nonneg.mpr hmD)]
    · nlinarith [mul_nonneg hp hm0, mul_nonneg hq hm0, mul_nonneg hp (sub_nonneg.mpr hmD),
        mul_nonneg hq (sub_nonneg.mpr hmD)]
theorem ySum_bound {n Wb m D L : ℕ} (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ))
    (hf : ∀ f ∈ fs, ∀ L < n, f L ≤ D) (hL : L < m) :
    -(((3 * (Wb + m) * csum false ts + csum true ts) * D : ℕ) : ℤ) ≤ ySum n Wb ts fs L ∧
      ySum n Wb ts fs L ≤ (((3 * (Wb + m) * csum false ts + csum true ts) * D : ℕ) : ℤ) := by
  obtain ⟨g1, g2⟩ := comboL_bound n false D ts fs hf L
  obtain ⟨e1, e2⟩ := comboL_bound n true D ts fs hf L
  unfold ySum
  have hX0 : (0:ℤ) ≤ 3 * ((Wb : ℤ) + L) := by positivity
  have hXm : 3 * ((Wb : ℤ) + L) ≤ 3 * ((Wb : ℤ) + m) := by
    have : (L : ℤ) ≤ m := by exact_mod_cast hL.le
    linarith
  have hB : (0:ℤ) ≤ (csum false ts : ℤ) * D := by positivity
  push_cast
  constructor
  · nlinarith [mul_nonneg hX0 (by linarith : (0:ℤ) ≤ comboL n false ts fs L + (csum false ts : ℤ) * D),
      mul_nonneg (by linarith : (0:ℤ) ≤ 3 * ((Wb : ℤ) + m) - 3 * ((Wb : ℤ) + L)) hB]
  · nlinarith [mul_nonneg hX0 (by linarith : (0:ℤ) ≤ (csum false ts : ℤ) * D - comboL n false ts fs L),
      mul_nonneg (by linarith : (0:ℤ) ≤ 3 * ((Wb : ℤ) + m) - 3 * ((Wb : ℤ) + L)) hB]
theorem pRun_bound {n Wb m D : ℕ} (ts : List Pilot.Nodes.OTerm) (fs : List (ℕ → ℕ))
    (hf : ∀ f ∈ fs, ∀ L < n, f L ≤ D) :
    -((m * ((3 * (Wb + m) * csum false ts + csum true ts) * D) : ℕ) : ℤ) ≤ pRun n Wb ts fs m ∧
      pRun n Wb ts fs m ≤ ((m * ((3 * (Wb + m) * csum false ts + csum true ts) * D) : ℕ) : ℤ) := by
  unfold pRun
  have hs : ∑ L ∈ range m, (((3 * (Wb + m) * csum false ts + csum true ts) * D : ℕ) : ℤ) =
      ((m * ((3 * (Wb + m) * csum false ts + csum true ts) * D) : ℕ) : ℤ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast <;> ring
  constructor
  · rw [← hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun L hL => (ySum_bound ts fs hf (Finset.mem_range.mp hL)).1)
  · rw [← hs]
    exact Finset.sum_le_sum (fun L hL => (ySum_bound ts fs hf (Finset.mem_range.mp hL)).2)
theorem csum_lo_false : csum false Pilot.Nodes.termsLo = 2178 := by decide
theorem csum_lo_true : csum true Pilot.Nodes.termsLo = 10694 := by decide
theorem csum_hi_false : csum false Pilot.Nodes.termsHi = 2178 := by decide
theorem csum_hi_true : csum true Pilot.Nodes.termsHi = 14466 := by decide
set_option maxRecDepth 8192 in
theorem run_num {Wb m : ℕ} (hm : m ≤ 2^16) (hWm : Wb + m ≤ 2^24) (ct : ℕ) (hct : ct ≤ 14466) :
    m * ((3 * (Wb + m) * 2178 + ct) * 2^33) < 2^90 := by
  have h1 : m * ((3 * (Wb + m) * 2178 + ct) * 2^33) ≤ 2^16 * ((3 * 2^24 * 2178 + 14466) * 2^33) := by
    gcongr
  calc _ ≤ 2^16 * ((3 * 2^24 * 2178 + 14466) * 2^33) := h1
    _ < 2^90 := by norm_num
theorem shortF_six (g : ℕ → ℕ → ℕ → ℕ) (s J : ℕ) :
    (Split.shortF (gz6 g s) J).lo = 6 * (Split.shortF (fun k i => (g k i s : ℤ)) J).lo ∧
    (Split.shortF (gz6 g s) J).hi = 6 * (Split.shortF (fun k i => (g k i s : ℤ)) J).hi := by
  have h := Split.shortF_comb (g := gz6 g s) (g₁ := fun k i => (g k i s : ℤ)) (g₂ := fun k i => (g k i s : ℤ))
    (g₃ := fun k i => (g k i s : ℤ)) (α := 6) (β := 0) (γ := 0) (δ := 1) J (fun m _ i => by
      simp only [gz6]
      push_cast <;> ring)
  constructor
  · linarith [h.1]
  · linarith [h.2]
end CutSound.PagesU5
end
end
section
noncomputable section
namespace CutSound.PagesU6
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesRows CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU5
def winF (g : ℕ → ℕ → ℕ → ℕ) (Wb s k L : ℕ) : ℕ := 6 * g k (Wb + L) s
set_option maxRecDepth 8192 in
theorem classOK_sound (g : ℕ → ℕ → ℕ → ℕ) {h Wb St cw tlW thW s : ℕ} (hs : s < 6) (hh : 3 ≤ h) (h16 : h ≤ 16)
    (hSt : StOK g St Wb)
    (hcw : ∀ i < 6, Pilot.NodesU.fld (96 * 2^h) (6 * i + s) cw = packed 96 (2^h) (winF g Wb s (i+2)))
    (h1 : ∀ L < 2^h, g 1 (Wb + L) s = 0)
    (hD : ∀ k L, L < 2^h → 6 * g k (Wb + L) s ≤ 2^33)
    (hWb : Wb + 2^h ≤ 2^24)
    (htl : ∀ j < 2^h - 5, laneE 96 j tlW < 2^90) (htlP : tlW = packed 96 (2^h - 5) (fun j => laneE 96 j tlW))
    (hth : ∀ j < 2^h - 5, laneE 96 j thW < 2^90) (hthP : thW = packed 96 (2^h - 5) (fun j => laneE 96 j thW))
    (hc : Pilot.NodesU.classOK h Wb St cw tlW thW s = true) :
    ∀ j < 2^h - 5, 6 * ((laneE 96 j tlW : ℤ) - 2^89) ≤ (Split.shortF (gz6 g s) (Wb + 4 + j)).lo ∧
      (Split.shortF (gz6 g s) (Wb + 4 + j)).hi ≤ 6 * ((laneE 96 j thW : ℤ) - 2^89) := by
  have hn8 : 8 ≤ 2^h := by
    calc 8 = 2^3 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hn16 : 2^h ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) h16
  have hn40 : 2^h ≤ 2^40 := le_trans hn16 (by norm_num)
  have e2 : Pilot.NodesU.fld (96 * 2^h) s cw = packed 96 (2^h) (winF g Wb s 2) := by
    have := hcw 0 (by norm_num)
    rwa [Nat.mul_zero, Nat.zero_add] at this
  have e3 : Pilot.NodesU.fld (96 * 2^h) (6 + s) cw = packed 96 (2^h) (winF g Wb s 3) := by
    have := hcw 1 (by norm_num)
    rwa [Nat.mul_one] at this
  have e4 : Pilot.NodesU.fld (96 * 2^h) (12 + s) cw = packed 96 (2^h) (winF g Wb s 4) := by
    have := hcw 2 (by norm_num)
    rwa [show 6 * 2 + s = 12 + s by ring] at this
  have e5 : Pilot.NodesU.fld (96 * 2^h) (18 + s) cw = packed 96 (2^h) (winF g Wb s 5) := by
    have := hcw 3 (by norm_num)
    rwa [show 6 * 3 + s = 18 + s by ring] at this
  have e6 : Pilot.NodesU.fld (96 * 2^h) (24 + s) cw = packed 96 (2^h) (winF g Wb s 6) := by
    have := hcw 4 (by norm_num)
    rwa [show 6 * 4 + s = 24 + s by ring] at this
  have e7 : Pilot.NodesU.fld (96 * 2^h) (30 + s) cw = packed 96 (2^h) (winF g Wb s 7) := by
    have := hcw 5 (by norm_num)
    rwa [show 6 * 5 + s = 30 + s by ring] at this
  unfold Pilot.NodesU.classOK at hc
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft, Bool.and_eq_true, Nat.blt_eq] at hc
  simp only [e2, e3, e4, e5, e6, e7] at hc
  obtain ⟨⟨⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩, hn1⟩, hn2⟩ := hc
  have hfit : ∀ k, Fits 96 (2^h) (winF g Wb s k) := fun k L hL =>
    lt_of_le_of_lt (hD k L hL) (by norm_num)
  have hw : ∀ k, ∀ L < 2, Pilot.NodesU.fld 96 L (packed 96 (2^h) (winF g Wb s k)) = 6 * g k (Wb + L) s :=
    fun k L hL => fld_packed (hfit k) (by omega)
  have h1' : ∀ L < 2, 6 * g 1 (Wb + L) s = 0 := fun L hL => by simp [h1 L (by omega)]
  have hKl := kLo_eq g hs hSt h1' (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7)
  have hKh := kHi_eq g hs hSt h1' (hw 2) (hw 3) (hw 4) (hw 5) (hw 6) (hw 7)
  have hz : packed 96 (2^h) (winF g Wb s 1) = 0 := by
    rw [pack_congr 96 (2^h) (f := winF g Wb s 1) (g := fun _ => 0) (fun L hL => by simp [winF, h1 L hL])]
    simp [packed, word]
  have hl : (wins7 (winF g Wb s)).map (packed 96 (2^h)) =
      [0, packed 96 (2^h) (winF g Wb s 2), packed 96 (2^h) (winF g Wb s 3), packed 96 (2^h) (winF g Wb s 4),
       packed 96 (2^h) (winF g Wb s 5), packed 96 (2^h) (winF g Wb s 6), packed 96 (2^h) (winF g Wb s 7)] := by
    simp only [wins7, List.map_cons, List.map_nil, hz]
  rw [← hl] at hn1 hn2
  have hFb : ∀ f ∈ wins7 (winF g Wb s), ∀ L < 2^h, f L ≤ 2^33 := by
    intro f hf L hL
    simp only [wins7, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hD _ L hL
  have hF : ∀ k L, L < 2^h → ((winF g Wb s k L : ℕ) : ℤ) = gz6 g s k (Wb + L) := fun k L _ => rfl
  have n1 : (2178:ℤ) * 2^33 < 2^95 := by norm_num
  have n2 : (2:ℤ)^96 = 2^95 + 2^95 := by norm_num
  have n3 : (2:ℤ)^90 ≤ 2^(96-1) := by norm_num
  have n4 : (2:ℤ)^(96-1) = 2^95 := by norm_num
  have n7 : (2:ℤ)^90 ≤ 2^95 := by norm_num
  have hGbL : ∀ L < 2^h, 0 ≤ comboL (2^h) false Pilot.Nodes.termsLo (wins7 (winF g Wb s)) L + ((2^95 : ℕ) : ℤ) ∧
      comboL (2^h) false Pilot.Nodes.termsLo (wins7 (winF g Wb s)) L + ((2^95 : ℕ) : ℤ) < 2^96 := by
    intro L _
    have hb := comboL_bound (2^h) false (2^33) Pilot.Nodes.termsLo (wins7 (winF g Wb s)) hFb L
    rw [csum_lo_false] at hb
    push_cast at hb ⊢
    first
      | exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      | (norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  have hGbH : ∀ L < 2^h, 0 ≤ comboL (2^h) false Pilot.Nodes.termsHi (wins7 (winF g Wb s)) L + ((2^95 : ℕ) : ℤ) ∧
      comboL (2^h) false Pilot.Nodes.termsHi (wins7 (winF g Wb s)) L + ((2^95 : ℕ) : ℤ) < 2^96 := by
    intro L _
    have hb := comboL_bound (2^h) false (2^33) Pilot.Nodes.termsHi (wins7 (winF g Wb s)) hFb L
    rw [csum_hi_false] at hb
    push_cast at hb ⊢
    first
      | exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      | (norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)
  have hPL : ∀ m ≤ 2^h, -(2:ℤ)^90 < pRun (2^h) Wb Pilot.Nodes.termsLo (wins7 (winF g Wb s)) m ∧
      pRun (2^h) Wb Pilot.Nodes.termsLo (wins7 (winF g Wb s)) m < 2^90 := by
    intro m hm
    have hb := pRun_bound (n := 2^h) (Wb := Wb) (m := m) (D := 2^33) Pilot.Nodes.termsLo (wins7 (winF g Wb s)) hFb
    rw [csum_lo_false, csum_lo_true] at hb
    have hnum := run_num (Wb := Wb) (m := m) (le_trans hm hn16) (by omega) 10694 (by decide)
    have hnum' : ((m * ((3 * (Wb + m) * 2178 + 10694) * 2^33) : ℕ) : ℤ) < 2^90 := by exact_mod_cast hnum
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hPH : ∀ m ≤ 2^h, -(2:ℤ)^90 < pRun (2^h) Wb Pilot.Nodes.termsHi (wins7 (winF g Wb s)) m ∧
      pRun (2^h) Wb Pilot.Nodes.termsHi (wins7 (winF g Wb s)) m < 2^90 := by
    intro m hm
    have hb := pRun_bound (n := 2^h) (Wb := Wb) (m := m) (D := 2^33) Pilot.Nodes.termsHi (wins7 (winF g Wb s)) hFb
    rw [csum_hi_false, csum_hi_true] at hb
    have hnum := run_num (Wb := Wb) (m := m) (le_trans hm hn16) (by omega) 14466 (le_refl 14466)
    have hnum' : ((m * ((3 * (Wb + m) * 2178 + 14466) * 2^33) : ℕ) : ℤ) < 2^90 := by exact_mod_cast hnum
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hrL := sideLo_rep 96 (2^h) h (2^95) Wb _ _ (gz6 g s) (winF g Wb s) (by norm_num) (by omega) hn40 le_rfl
    hfit hF hKl hGbL (fun m hm => ⟨by rw [n4]; linarith [(hPL m hm.le).1], by rw [n4]; linarith [(hPL m hm.le).2]⟩)
  have hrH := sideHi_rep 96 (2^h) h (2^95) Wb _ _ (gz6 g s) (winF g Wb s) (by norm_num) (by omega) hn40 le_rfl
    hfit hF hKh hGbH (fun m hm => ⟨by rw [n4]; linarith [(hPH m hm.le).1], by rw [n4]; linarith [(hPH m hm.le).2]⟩)
  have hrT6l : Rep 96 (2^h - 5) (6 * tlW) (fun j => 6 * (laneE 96 j tlW : ℤ)) := by
    have h0 := rep_packed 96 (2^h - 5) (fun j => 6 * laneE 96 j tlW)
    rw [← scale_pack, ← htlP] at h0
    exact rep_congr h0 (fun j _ => by push_cast <;> ring)
  have hrT6h : Rep 96 (2^h - 5) (6 * thW) (fun j => 6 * (laneE 96 j thW : ℤ)) := by
    have h0 := rep_packed 96 (2^h - 5) (fun j => 6 * laneE 96 j thW)
    rw [← scale_pack, ← hthP] at h0
    exact rep_congr h0 (fun j _ => by push_cast <;> ring)
  have hrB : Rep 96 (2^h - 5) (Pilot.ones 96 (2^h - 5) * (6 * 2^89)) (fun _ => (6 * 2^89 : ℤ)) :=
    rep_congr (rep_scal (6 * 2^89) (ones_rep 96 (2^h - 5) (by norm_num))) (fun _ _ => by push_cast <;> ring)
  have hrTl := subW_rep hrT6l hrB
  have hrTh := subW_rep hrT6h hrB
  have hdL := subW_rep hrL hrTl
  have hdH := subW_rep hrTh hrH
  have k1 : ((Pilot.NodesU.kpLo St Wb s 0 (packed 96 (2^h) (winF g Wb s 3)) (packed 96 (2^h) (winF g Wb s 5))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) < 2^92 := by exact_mod_cast hk1
  have k2 : ((Pilot.NodesU.knLo St Wb s (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 3))
      (packed 96 (2^h) (winF g Wb s 4)) (packed 96 (2^h) (winF g Wb s 5)) (packed 96 (2^h) (winF g Wb s 6))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) < 2^92 := by exact_mod_cast hk2
  have k3 : ((Pilot.NodesU.kpHi St Wb s 0 (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 3))
      (packed 96 (2^h) (winF g Wb s 4)) (packed 96 (2^h) (winF g Wb s 5)) (packed 96 (2^h) (winF g Wb s 6))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) < 2^92 := by exact_mod_cast hk3
  have k4 : ((Pilot.NodesU.knHi St Wb s (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 4))
      (packed 96 (2^h) (winF g Wb s 6)) : ℕ) : ℤ) < 2^92 := by exact_mod_cast hk4
  have n5 : (2:ℤ)^90 = 2 * 2^89 := by norm_num
  have n6 : (2:ℤ)^92 + 2^90 + 6 * 2^89 < 2^95 := by norm_num
  have hvL : ∀ j < 2^h - 5,
      -(2:ℤ)^(96-1) ≤ (Split.shortF (gz6 g s) (Wb + 4 + j)).lo - (6 * (laneE 96 j tlW : ℤ) - 6 * 2^89) ∧
      (Split.shortF (gz6 g s) (Wb + 4 + j)).lo - (6 * (laneE 96 j tlW : ℤ) - 6 * 2^89) < 2^(96-1) := by
    intro j hj
    have e := shortLo_lanes (gz6 g s) (winF g Wb s) (2^h) Wb j (by omega) hF
    rw [← hKl] at e
    have hp := hPL (j + 4) (by omega)
    have t1 : ((laneE 96 j tlW : ℕ) : ℤ) < 2^90 := by exact_mod_cast htl j hj
    have t0 : (0:ℤ) ≤ (laneE 96 j tlW : ℤ) := Nat.cast_nonneg _
    have c1 : (0:ℤ) ≤ ((Pilot.NodesU.kpLo St Wb s 0 (packed 96 (2^h) (winF g Wb s 3)) (packed 96 (2^h) (winF g Wb s 5))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) := Nat.cast_nonneg _
    have c2 : (0:ℤ) ≤ ((Pilot.NodesU.knLo St Wb s (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 3))
      (packed 96 (2^h) (winF g Wb s 4)) (packed 96 (2^h) (winF g Wb s 5)) (packed 96 (2^h) (winF g Wb s 6))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [n4]
    constructor <;> linarith [hp.1, hp.2]
  have hvH : ∀ j < 2^h - 5,
      -(2:ℤ)^(96-1) ≤ (6 * (laneE 96 j thW : ℤ) - 6 * 2^89) - (Split.shortF (gz6 g s) (Wb + 4 + j)).hi ∧
      (6 * (laneE 96 j thW : ℤ) - 6 * 2^89) - (Split.shortF (gz6 g s) (Wb + 4 + j)).hi < 2^(96-1) := by
    intro j hj
    have e := shortHi_lanes (gz6 g s) (winF g Wb s) (2^h) Wb j (by omega) hF
    rw [← hKh] at e
    have hp := hPH (j + 4) (by omega)
    have t1 : ((laneE 96 j thW : ℕ) : ℤ) < 2^90 := by exact_mod_cast hth j hj
    have t0 : (0:ℤ) ≤ (laneE 96 j thW : ℤ) := Nat.cast_nonneg _
    have c1 : (0:ℤ) ≤ ((Pilot.NodesU.kpHi St Wb s 0 (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 3))
      (packed 96 (2^h) (winF g Wb s 4)) (packed 96 (2^h) (winF g Wb s 5)) (packed 96 (2^h) (winF g Wb s 6))
      (packed 96 (2^h) (winF g Wb s 7)) : ℕ) : ℤ) := Nat.cast_nonneg _
    have c2 : (0:ℤ) ≤ ((Pilot.NodesU.knHi St Wb s (packed 96 (2^h) (winF g Wb s 2)) (packed 96 (2^h) (winF g Wb s 4))
      (packed 96 (2^h) (winF g Wb s 6)) : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [n4]
    constructor <;> linarith [hp.1, hp.2]
  have sL := lanesNonneg_spec (by norm_num) hdL hvL hn1
  have sH := lanesNonneg_spec (by norm_num) hdH hvH hn2
  intro j hj
  have a := sL j hj
  have b := sH j hj
  exact ⟨by linarith, by linarith⟩
theorem checkGroup_sound (g : ℕ → ℕ → ℕ → ℕ) {h Wb St cw tlW thW : ℕ} (hh : 3 ≤ h) (h16 : h ≤ 16)
    (hSt : StOK g St Wb)
    (hcw : ∀ i < 6, ∀ s < 6,
      Pilot.NodesU.fld (96 * 2^h) (6 * i + s) cw = packed 96 (2^h) (winF g Wb s (i+2)))
    (h1 : ∀ s < 6, ∀ L < 2^h, g 1 (Wb + L) s = 0)
    (hD : ∀ s < 6, ∀ k L, L < 2^h → 6 * g k (Wb + L) s ≤ 2^33)
    (hWb : Wb + 2^h ≤ 2^24)
    (hc : Pilot.NodesU.checkGroup h Wb St cw tlW thW = true) :
    ∀ s < 6, ∀ j < 2^h - 5,
      (laneE 96 j tlW : ℤ) - 2^89 ≤ (Split.shortF (fun k i => (g k i s : ℤ)) (Wb + 4 + j)).lo ∧
      (Split.shortF (fun k i => (g k i s : ℤ)) (Wb + 4 + j)).hi ≤ (laneE 96 j thW : ℤ) - 2^89 := by
  unfold Pilot.NodesU.checkGroup at hc
  simp only [Nat.one_shiftLeft, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, c0⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have htl := lanesBelow_spec (w := 96) (by norm_num) (by norm_num) hb1
  have hth := lanesBelow_spec (w := 96) (by norm_num) (by norm_num) hb2
  intro s hs j hj
  have hcs : Pilot.NodesU.classOK h Wb St cw tlW thW s = true := by
    interval_cases s
    exacts [c0, c1, c2, c3, c4, c5]
  obtain ⟨a, b⟩ := classOK_sound g hs hh h16 hSt (fun i hi => hcw i hi s hs) (h1 s hs) (hD s hs) hWb htl.2 htl.1
    hth.2 hth.1 hcs j hj
  have sc := shortF_six g s (Wb + 4 + j)
  rw [sc.1] at a
  rw [sc.2] at b
  exact ⟨by linarith, by linarith⟩
end CutSound.PagesU6
end
end
section
noncomputable section
namespace CutSound.PagesL2
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU2 CutSound.PagesL1 CutSound.PagesL1b
theorem lm_tb (n j : ℕ) : (Pilot.lowMask n).testBit j = decide (j < n) := by
  unfold Pilot.lowMask
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
theorem fld_low {wd m i : ℕ} (X : ℕ) (hi : i < m) :
    Pilot.NodesU.fld wd i (X &&& Pilot.lowMask (wd * m)) = Pilot.NodesU.fld wd i X := by
  unfold Pilot.NodesU.fld
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, lm_tb]
  by_cases hj : j < wd
  · have h1 : wd * (i + 1) ≤ wd * m := Nat.mul_le_mul_left wd hi
    have h2 : wd * (i + 1) = wd * i + wd := by ring
    have h3 : wd * i + j < wd * m := by omega
    simp [hj, h3]
  · simp [hj]
theorem fld_shr (wd m i X : ℕ) :
    Pilot.NodesU.fld wd i (X >>> (wd * m)) = Pilot.NodesU.fld wd (m + i) X := by
  unfold Pilot.NodesU.fld
  rw [← Nat.shiftRight_add, Nat.mul_add]
theorem unpack_eq {α : Type} (wd : ℕ) : ∀ (d X : ℕ) (k : List ℕ → α),
    Pilot.NodesL.unpack wd d X k = k ((List.range (2^d)).map (fun i => Pilot.NodesU.fld wd i X))
  | 0, X, k => by
    show Pilot.natStrict (X &&& Pilot.lowMask wd) (fun v => k [v]) = k [Pilot.NodesU.fld wd 0 X]
    rw [ChainUW.natStrict_eq]
    show k [X &&& Pilot.lowMask wd] = k [Pilot.NodesU.fld wd 0 X]
    unfold Pilot.NodesU.fld
    rw [Nat.mul_zero, Nat.shiftRight_zero]
  | d + 1, X, k => by
    simp only [Pilot.NodesL.unpack, ChainUW.natStrict_eq, unpack_eq wd d, Nat.one_shiftLeft]
    congr 1
    rw [pow_succ, Nat.mul_two, List.range_add, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left (fun i hi => fld_low X (List.mem_range.mp hi))
    · exact List.map_congr_left (fun i _ => fld_shr wd (2^d) i X)
theorem getD_map_lt {α β : Type} (g : α → β) (d : α) (d' : β) :
    ∀ (l : List α) (j : ℕ), j < l.length → (l.map g).getD j d' = g (l.getD j d)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by
    simp only [List.map_cons, List.getD_cons_zero]
  | _ :: l, j + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_lt g d d' l j (by simp only [List.length_cons] at h; omega)
theorem compWin_T (TW w h nW gb X e : ℕ) :
    Pilot.NodesL.compWin TW w h nW gb (0, X, e) =
      Pilot.NodesU.spreadW TW 96 h (Pilot.NodesU.cut TW gb (2^h) (Pilot.NodesU.fld (TW * nW + 256) e X)) := by
  unfold Pilot.NodesL.compWin
  rw [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  all_goals first | exact if_pos rfl | rfl
theorem compWin_C (TW w h nW gb kd X e : ℕ) (hk : kd ≠ 0) :
    Pilot.NodesL.compWin TW w h nW gb (kd, X, e) =
      Pilot.NodesU.spreadW w 96 h (Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) e X)) := by
  unfold Pilot.NodesL.compWin
  rw [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  all_goals first | exact if_neg hk | rfl
theorem compWin_packed_T {TW w h nW gb X e : ℕ} (hTW : TW ≤ 96) {f : ℕ → ℕ} (hf : Fits TW (2^h) f)
    (hc : Pilot.NodesU.cut TW gb (2^h) (Pilot.NodesU.fld (TW * nW + 256) e X) = packed TW (2^h) f) :
    Pilot.NodesL.compWin TW w h nW gb (0, X, e) = packed 96 (2^h) f := by
  rw [compWin_T, hc, PagesSpreadW.spreadW_packed hTW (by norm_num) f hf]
theorem compWin_packed_C {TW w h nW gb kd X e : ℕ} (hk : kd ≠ 0) (hw : w ≤ 96) {f : ℕ → ℕ}
    (hf : Fits w (2^h) f)
    (hc : Pilot.NodesU.cut w gb (2^h) (Pilot.NodesU.fld (w * nW + 768) e X) = packed w (2^h) f) :
    Pilot.NodesL.compWin TW w h nW gb (kd, X, e) = packed 96 (2^h) f := by
  rw [compWin_C TW w h nW gb kd X e hk, hc, PagesSpreadW.spreadW_packed hw (by norm_num) f hf]
theorem compWins_fld {TW w h nW gb : ℕ} {srcs : List (ℕ × ℕ × ℕ)} {d : ℕ → ℕ → ℕ}
    (hc : ∀ j < srcs.length, Pilot.NodesL.compWin TW w h nW gb (srcs.getD j (0, 0, 0)) = packed 96 (2^h) (d j))
    (hf : ∀ j < srcs.length, Fits 96 (2^h) (d j)) {j : ℕ} (hj : j < srcs.length) :
    Pilot.NodesU.fld (96 * 2^h) j (Pilot.NodesL.compWins TW w h nW gb srcs) = packed 96 (2^h) (d j) := by
  have hg : ∀ i < srcs.length, (srcs.map (Pilot.NodesL.compWin TW w h nW gb)).getD i 0 = packed 96 (2^h) (d i) :=
    fun i hi => (getD_map_lt _ (0, 0, 0) 0 srcs i hi).trans (hc i hi)
  have hl : (srcs.map (Pilot.NodesL.compWin TW w h nW gb)).length = srcs.length := by
    rw [List.length_map]
  have hfit : Fits (96 * 2^h) (srcs.map (Pilot.NodesL.compWin TW w h nW gb)).length
      (fun i => (srcs.map (Pilot.NodesL.compWin TW w h nW gb)).getD i 0) := by
    intro i hi
    rw [hl] at hi
    show (srcs.map (Pilot.NodesL.compWin TW w h nW gb)).getD i 0 < 2^(96 * 2^h)
    rw [hg i hi]
    exact packed_lt 96 (2^h) _ (hf i hi)
  unfold Pilot.NodesL.compWins
  rw [Nat.one_shiftLeft, catW_packed, fld_packed hfit (by rw [hl]; exact hj)]
  exact hg j hj
theorem clsW_packed {n beta : ℕ} {t : Pilot.NodesL.Tab} {x : ℕ} {Ds : List ℕ} {d : ℕ → ℕ → ℕ} {c : ℕ → ℕ}
    (hN : 0 < t.N) (hD : ∀ j < t.J, Ds.getD j 0 = packed 96 n (d j))
    (hF : ∀ L < n, ((t.N * c L : ℕ) : ℤ) = LaneG.wval t.J (fun j => (t.kA j x).toNat)
      (fun j => (-(t.kA j x)).toNat) (fun j => d j L)
      (∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta))
      (∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta))) :
    Pilot.NodesL.clsW n beta t x Ds = packed 96 n (fun L => 6 * c L) := by
  unfold Pilot.NodesL.clsW
  rw [classJ_packed (F := fun L => t.N * c L) hD hF, ← scale_pack 96 n c t.N, Nat.mul_div_cancel_left _ hN,
    scale_pack]
def wds (h dd : ℕ) (W : ℕ → ℕ) (a : ℕ) : List ℕ :=
  (List.range (2^dd)).map (fun j => Pilot.NodesU.fld (96 * 2^h) j (W a))
theorem wds6 (h dd : ℕ) (W : ℕ → ℕ) {a : ℕ} (ha : a < 6) :
    ([wds h dd W 0, wds h dd W 1, wds h dd W 2, wds h dd W 3, wds h dd W 4, wds h dd W 5] : List (List ℕ)).getD a [] =
      wds h dd W a := by
  interval_cases a <;> rfl
theorem classSlice_fld {h dd beta : ℕ} {t : Pilot.NodesL.Tab} {xs : List ℕ} {W : ℕ → ℕ}
    {d : ℕ → ℕ → ℕ → ℕ} {c : ℕ → ℕ → ℕ → ℕ} (hN : 0 < t.N) (hJ : t.J ≤ 2^dd)
    (hW : ∀ i < 6, ∀ j < t.J, Pilot.NodesU.fld (96 * 2^h) j (W i) = packed 96 (2^h) (d i j))
    (hF : ∀ i < 6, ∀ s < 6, ∀ L < 2^h, ((t.N * c i s L : ℕ) : ℤ) =
      LaneG.wval t.J (fun j => (t.kA j (xs.getD s 0)).toNat) (fun j => (-(t.kA j (xs.getD s 0))).toNat)
        (fun j => d i j L) (∑ j ∈ range t.J, (-(t.kA j (xs.getD s 0))).toNat * (t.biasA j * beta))
        (∑ j ∈ range t.J, (t.kA j (xs.getD s 0)).toNat * (t.biasA j * beta)))
    (hG : ∀ i < 6, ∀ s < 6, Fits 96 (2^h) (fun L => 6 * c i s L)) {i s : ℕ} (hi : i < 6) (hs : s < 6) :
    Pilot.NodesU.fld (96 * 2^h) (6 * i + s)
      (Pilot.NodesL.classSlice h dd beta t xs (W 0) (W 1) (W 2) (W 3) (W 4) (W 5)) =
      packed 96 (2^h) (fun L => 6 * c i s L) := by
  have hP : ∀ a < 6, ∀ b < 6, Pilot.NodesL.clsW (2^h) beta t (xs.getD b 0)
      (([wds h dd W 0, wds h dd W 1, wds h dd W 2, wds h dd W 3, wds h dd W 4, wds h dd W 5] :
        List (List ℕ)).getD a []) = packed 96 (2^h) (fun L => 6 * c a b L) := by
    intro a ha b hb
    rw [wds6 h dd W ha]
    exact clsW_packed hN (fun j hj => (getD_map_range _ _ (lt_of_lt_of_le hj hJ)).trans (hW a ha j hj))
      (hF a ha b hb)
  have hbnd : ∀ a < 6, ∀ b < 6, Pilot.NodesL.clsW (2^h) beta t (xs.getD b 0)
      (([wds h dd W 0, wds h dd W 1, wds h dd W 2, wds h dd W 3, wds h dd W 4, wds h dd W 5] :
        List (List ℕ)).getD a []) < 2^(96 * 2^h) := by
    intro a ha b hb
    rw [hP a ha b hb]
    exact packed_lt 96 (2^h) _ (hG a ha b hb)
  unfold Pilot.NodesL.classSlice
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft, unpack_eq]
  exact (fld_rows (wd := 96 * 2^h) (fun a b => Pilot.NodesL.clsW (2^h) beta t (xs.getD b 0)
    (([wds h dd W 0, wds h dd W 1, wds h dd W 2, wds h dd W 3, wds h dd W 4, wds h dd W 5] :
      List (List ℕ)).getD a [])) hbnd hi hs).trans (hP i hi s hs)
theorem slice_win {h dd beta Wb : ℕ} {t : Pilot.NodesL.Tab} {xs : List ℕ} {W : ℕ → ℕ}
    {d : ℕ → ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hN : 0 < t.N) (hJ : t.J ≤ 2^dd)
    (hW : ∀ i < 6, ∀ j < t.J, Pilot.NodesU.fld (96 * 2^h) j (W i) = packed 96 (2^h) (d i j))
    (hF : ∀ i < 6, ∀ s < 6, ∀ L < 2^h, ((t.N * g (i + 2) (Wb + L) s : ℕ) : ℤ) =
      LaneG.wval t.J (fun j => (t.kA j (xs.getD s 0)).toNat) (fun j => (-(t.kA j (xs.getD s 0))).toNat)
        (fun j => d i j L) (∑ j ∈ range t.J, (-(t.kA j (xs.getD s 0))).toNat * (t.biasA j * beta))
        (∑ j ∈ range t.J, (t.kA j (xs.getD s 0)).toNat * (t.biasA j * beta)))
    (hD : ∀ i < 6, ∀ s < 6, ∀ L < 2^h, 6 * g (i + 2) (Wb + L) s ≤ 2^33) :
    ∀ i < 6, ∀ s < 6, Pilot.NodesU.fld (96 * 2^h) (6 * i + s)
      (Pilot.NodesL.classSlice h dd beta t xs (W 0) (W 1) (W 2) (W 3) (W 4) (W 5)) =
      packed 96 (2^h) (PagesU6.winF g Wb s (i + 2)) := fun i hi s hs =>
  classSlice_fld (c := fun i s L => g (i + 2) (Wb + L) s) hN hJ hW hF
    (fun a ha b hb L hL => lt_of_le_of_lt (hD a ha b hb L hL) (by norm_num)) hi hs
theorem wval_of_laneF {t : Pilot.NodesL.Tab} {x0 : Fin t.nc} {cf : ℕ → ℤ} {bs n beta : ℕ}
    {X : ℕ → ℕ → ℕ → ℤ}
    (H : LaneG.LaneF (fun x : Fin t.nc => t.slA x.val) t.J t.N (fun j x => t.kA j x.val) cf x0 bs n X)
    {d : ℕ → ℕ → ℕ}
    (hd : ∀ j < t.J, ∀ l < n, (d j l : ℤ) = X j l (t.slA x0.val) + ((t.biasA j * beta : ℕ) : ℤ))
    {l : ℕ} (hl : l < n) :
    LaneG.wval t.J (fun j => (t.kA j x0.val).toNat) (fun j => (-(t.kA j x0.val)).toNat) (fun j => d j l)
      (∑ j ∈ range t.J, (-(t.kA j x0.val)).toNat * (t.biasA j * beta))
      (∑ j ∈ range t.J, (t.kA j x0.val).toNat * (t.biasA j * beta)) = (t.N : ℤ) * cf (bs + l) :=
  LaneG.word_lane (β := fun j => t.biasA j * beta) H (fun j _ => LaneG.toNat_pq _) hl
    (fun j hj => hd j hj l hl)
end CutSound.PagesL2
end
end
section
noncomputable section
namespace CutSound.PagesU7
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord CutSound.PagesShort
  CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU3 CutSound.PagesU4 CutSound.PagesU5 CutSound.PagesU6
theorem A0_add (g : ℕ → ℕ → ℕ → ℕ) (k s N d : ℕ) :
    A0 g k s (N + d) = A0 g k s N + ∑ L ∈ range d, winF g N s k L := by
  unfold A0 winF
  rw [Finset.sum_range_add]
theorem A1_add (g : ℕ → ℕ → ℕ → ℕ) (k s N d : ℕ) :
    A1 g k s (N + d) = A1 g k s N + N * ∑ L ∈ range d, winF g N s k L + ∑ L ∈ range d, L * winF g N s k L := by
  unfold A1 winF
  rw [Finset.sum_range_add, Finset.mul_sum, Nat.add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro L _
  ring
theorem stA_eq (St k s j : ℕ) :
    Pilot.NodesU.stA St k s j = Pilot.NodesU.fld 128 j (Pilot.NodesU.fld 256 (6 * (k - 1) + s) St) := rfl
set_option maxRecDepth 8192 in
theorem stNext_hi (g : ℕ → ℕ → ℕ → ℕ) {h Wb dl St cw : ℕ} (hdl : dl ≤ 2^h) (hdl16 : dl ≤ 2^16)
    (hSt : StOK g St Wb)
    (hcw : ∀ i < 6, ∀ s < 6, Pilot.NodesU.fld (96 * 2^h) (6 * i + s) cw = packed 96 (2^h) (winF g Wb s (i+2)))
    (hD : ∀ s < 6, ∀ k L, L < 2^h → 6 * g k (Wb + L) s ≤ 2^33)
    {k' s : ℕ} (hk1 : 1 ≤ k') (hk6 : k' ≤ 6) (hs : s < 6) :
    Pilot.NodesU.stNext h Wb dl St cw (6 * k' + s) =
      (A0 g (k' + 1) s Wb + ∑ L ∈ range dl, winF g Wb s (k' + 1) L) +
        ((A1 g (k' + 1) s Wb + Wb * ∑ L ∈ range dl, winF g Wb s (k' + 1) L +
          ∑ L ∈ range dl, L * winF g Wb s (k' + 1) L) <<< 128) := by
  have hfit : Fits 96 (2^h) (winF g Wb s (k' + 1)) := fun L hL =>
    lt_of_le_of_lt (hD s hs (k' + 1) L hL) (by norm_num)
  have hb : ∀ L < dl, winF g Wb s (k' + 1) L ≤ 2^33 := fun L hL => hD s hs (k' + 1) L (by omega)
  have hS0 := sum_le_mul hb
  have hS1 := msum_le hb
  have hdd : dl * (dl * 2^33) ≤ 2^16 * (2^16 * 2^33) := by gcongr
  have hd1 : dl * 2^33 ≤ 2^16 * 2^33 := by gcongr
  have n0 : 2^16 * 2^33 < 2^96 - 1 := by norm_num
  have n1 : 2^16 * (2^16 * 2^33) < 2^96 - 1 := by norm_num
  have n2 : 2^16 * (2^16 * 2^33) < 2^128 := by norm_num
  have b0 : ∑ L ∈ range dl, winF g Wb s (k' + 1) L < 2^96 - 1 := by omega
  have b1 : ∑ L ∈ range dl, L * winF g Wb s (k' + 1) L < 2^96 - 1 := by omega
  have c0 : ∑ L ∈ range dl, winF g Wb s (k' + 1) L < 2^128 := by omega
  have c1 : ∑ L ∈ range dl, L * winF g Wb s (k' + 1) L < 2^128 := by omega
  have hst := hSt (k' + 1) (by omega) (by omega) s hs
  have e0 : Pilot.NodesU.fld 128 0 (Pilot.NodesU.fld 256 (6 * k' + s) St) = A0 g (k' + 1) s Wb := by
    have := hst.1
    rwa [stA_eq, show 6 * (k' + 1 - 1) + s = 6 * k' + s by omega] at this
  have e1 : Pilot.NodesU.fld 128 1 (Pilot.NodesU.fld 256 (6 * k' + s) St) = A1 g (k' + 1) s Wb := by
    have := hst.2
    rwa [stA_eq, show 6 * (k' + 1 - 1) + s = 6 * k' + s by omega] at this
  have hw : Pilot.NodesU.fld (96 * 2^h) (6 * k' + s - 6) cw = packed 96 (2^h) (winF g Wb s (k' + 1)) := by
    have := hcw (k' - 1) (by omega) s hs
    rwa [show 6 * (k' - 1) + s = 6 * k' + s - 6 by omega, show k' - 1 + 2 = k' + 1 by omega] at this
  unfold Pilot.NodesU.stNext
  rw [if_neg (show ¬ (6 * k' + s < 6) by omega), if_pos (show 6 * k' + s < 42 by omega)]
  simp only [ChainUW.natStrict_eq, Nat.one_shiftLeft]
  rw [hw, low_packed hfit hdl, foldPair_packed (by norm_num) _ b0 b1, pair_fld0 c0, pair_fld1 c0 c1, e0, e1]
theorem nextState_ok (g : ℕ → ℕ → ℕ → ℕ) {h Wb dl St cw : ℕ} (hdl : dl ≤ 2^h) (hdl16 : dl ≤ 2^16)
    (hSt : StOK g St Wb)
    (hcw : ∀ i < 6, ∀ s < 6, Pilot.NodesU.fld (96 * 2^h) (6 * i + s) cw = packed 96 (2^h) (winF g Wb s (i+2)))
    (h1 : ∀ s < 6, ∀ L < dl, g 1 (Wb + L) s = 0)
    (hD : ∀ s < 6, ∀ k L, L < 2^h → 6 * g k (Wb + L) s ≤ 2^33)
    (hA : ∀ k, 1 ≤ k → k ≤ 7 → ∀ s < 6, A0 g k s (Wb + dl) < 2^128 ∧ A1 g k s (Wb + dl) < 2^128) :
    StOK g (Pilot.NodesU.nextState h Wb dl St cw) (Wb + dl) := by
  have hval : ∀ k', 1 ≤ k' → k' ≤ 6 → ∀ s < 6, Pilot.NodesU.stNext h Wb dl St cw (6 * k' + s) =
      A0 g (k' + 1) s (Wb + dl) + (A1 g (k' + 1) s (Wb + dl) <<< 128) := by
    intro k' hk1 hk6 s hs
    rw [stNext_hi g hdl hdl16 hSt hcw hD hk1 hk6 hs, A0_add, A1_add]
  have hlow : ∀ s < 6, Pilot.NodesU.stNext h Wb dl St cw s = Pilot.NodesU.fld 256 s St := by
    intro s hs
    unfold Pilot.NodesU.stNext
    rw [if_pos hs]
  have hbd : ∀ i < 2^6, Pilot.NodesU.stNext h Wb dl St cw i < 2^256 := by
    intro i hi
    by_cases h6 : i < 6
    · rw [hlow i h6, fld_eq]
      exact lane_lt 256 i St
    · by_cases h42 : i < 42
      · obtain ⟨k', s, hik, hs⟩ : ∃ k' s, i = 6 * k' + s ∧ s < 6 :=
          ⟨i / 6, _, (Nat.div_add_mod i 6).symm, Nat.mod_lt i (by norm_num)⟩
        subst hik
        rw [hval k' (by omega) (by omega) s hs]
        have hb := hA (k' + 1) (by omega) (by omega) s hs
        calc _ < 2^(128 + 128) := add_shl_lt hb.1 hb.2
          _ = 2^256 := by norm_num
      · unfold Pilot.NodesU.stNext
        rw [if_neg h6, if_neg h42]
        exact Nat.two_pow_pos _
  intro k hk1 hk7 s hs
  have hi : 6 * (k - 1) + s < 2^6 := by
    have : (2:ℕ)^6 = 64 := by norm_num
    omega
  rw [stA_eq, stA_eq]
  unfold Pilot.NodesU.nextState
  rw [fld_packTree hbd hi]
  by_cases hk : k = 1
  · subst hk
    have e : 6 * (1 - 1) + s = s := by omega
    rw [e, hlow s hs]
    have hst := hSt 1 (le_refl 1) (by norm_num) s hs
    simp only [stA_eq, e] at hst
    have z : ∑ L ∈ range dl, winF g Wb s 1 L = 0 :=
      Finset.sum_eq_zero (fun L hL => by simp [winF, h1 s hs L (Finset.mem_range.mp hL)])
    have zm : ∑ L ∈ range dl, L * winF g Wb s 1 L = 0 :=
      Finset.sum_eq_zero (fun L hL => by simp [winF, h1 s hs L (Finset.mem_range.mp hL)])
    rw [A0_add, A1_add, z, zm]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact hst
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e : 6 * (k' + 1 - 1) + s = 6 * k' + s := by omega
    rw [e, hval k' (by omega) (by omega) s hs]
    have hb := hA (k' + 1) hk1 hk7 s hs
    exact ⟨pair_fld0 hb.1, pair_fld1 hb.1 hb.2⟩
end CutSound.PagesU7
end
end
section
noncomputable section
namespace CutSound.PagesL3
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU3 CutSound.PagesU4 CutSound.PagesU5 CutSound.PagesU6
  CutSound.PagesU7 CutSound.PagesL1 CutSound.PagesL2
theorem sum_wval {J c : ℕ} {p q : ℕ → ℕ} {d : ℕ → ℕ → ℕ} {bp bq : ℕ} (w : ℕ → ℤ) :
    ∑ L ∈ range c, w L * LaneG.wval J p q (fun j => d j L) bp bq =
      ∑ j ∈ range J, ((p j : ℤ) - (q j : ℤ)) * ∑ L ∈ range c, w L * (d j L : ℤ) +
        (∑ L ∈ range c, w L) * ((bp : ℤ) - (bq : ℤ)) := by
  unfold LaneG.wval
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun L _ => ?_))
  ring
theorem fold_w {J c N : ℕ} {p q β : ℕ → ℕ} {d : ℕ → ℕ → ℕ} {cnt w F : ℕ → ℕ} {G S : ℕ}
    (hl : ∀ L < c, ((N * cnt L : ℕ) : ℤ) =
      LaneG.wval J p q (fun j => d j L) (∑ j ∈ range J, q j * β j) (∑ j ∈ range J, p j * β j))
    (hF : ∀ j < J, F j = ∑ L ∈ range c, w L * d j L) (hG : ∑ L ∈ range c, w L = G)
    (hS : ∑ L ∈ range c, w L * cnt L = S) :
    ((N * S : ℕ) : ℤ) =
      (((∑ j ∈ range J, p j * F j) + G * ∑ j ∈ range J, q j * β j : ℕ) : ℤ) -
      (((∑ j ∈ range J, q j * F j) + G * ∑ j ∈ range J, p j * β j : ℕ) : ℤ) := by
  subst hS
  have hs : ∑ L ∈ range c, (w L : ℤ) * ((N * cnt L : ℕ) : ℤ) =
      ∑ L ∈ range c, (w L : ℤ) * LaneG.wval J p q (fun j => d j L) (∑ j ∈ range J, q j * β j)
        (∑ j ∈ range J, p j * β j) :=
    Finset.sum_congr rfl (fun L hL => by rw [hl L (Finset.mem_range.mp hL)])
  rw [sum_wval] at hs
  have hF' : ∀ j ∈ range J, ((p j : ℤ) - (q j : ℤ)) * ∑ L ∈ range c, (w L : ℤ) * (d j L : ℤ) =
      ((p j : ℤ) - (q j : ℤ)) * (F j : ℤ) := fun j hj => by
    rw [hF j (Finset.mem_range.mp hj), Nat.cast_sum]
    simp only [Nat.cast_mul]
  have hG' : ∑ L ∈ range c, (w L : ℤ) = (G : ℤ) := by
    rw [← hG, Nat.cast_sum]
  rw [Finset.sum_congr rfl hF', hG'] at hs
  have hl' : ((N * ∑ L ∈ range c, w L * cnt L : ℕ) : ℤ) =
      ∑ L ∈ range c, (w L : ℤ) * ((N * cnt L : ℕ) : ℤ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    push_cast
    ring
  rw [hl', hs]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring
theorem stF_core {N S0 S1 A0 B0 A1 B1 bs : ℕ} (hN : 0 < N) (h0 : ((N * S0 : ℕ) : ℤ) = (A0 : ℤ) - (B0 : ℤ))
    (h1 : ((N * S1 : ℕ) : ℤ) = (A1 : ℤ) - (B1 : ℤ)) :
    6 * ((A0 - B0) / N) + ((bs * (6 * ((A0 - B0) / N)) + 6 * ((A1 - B1) / N)) <<< 128) =
      6 * S0 + ((bs * (6 * S0) + 6 * S1) <<< 128) := by
  have e0 : A0 - B0 = N * S0 := by
    have hle : B0 ≤ A0 := by
      have hnn : (0:ℤ) ≤ ((N * S0 : ℕ) : ℤ) := Nat.cast_nonneg _
      exact_mod_cast (show (B0 : ℤ) ≤ (A0 : ℤ) by linarith)
    have hc : ((A0 - B0 : ℕ) : ℤ) = ((N * S0 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]
      linarith
    exact Nat.cast_injective hc
  have e1 : A1 - B1 = N * S1 := by
    have hle : B1 ≤ A1 := by
      have hnn : (0:ℤ) ≤ ((N * S1 : ℕ) : ℤ) := Nat.cast_nonneg _
      exact_mod_cast (show (B1 : ℤ) ≤ (A1 : ℤ) by linarith)
    have hc : ((A1 - B1 : ℕ) : ℤ) = ((N * S1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]
      linarith
    exact Nat.cast_injective hc
  rw [e0, e1, Nat.mul_div_cancel_left _ hN, Nat.mul_div_cancel_left _ hN]
theorem stFieldL_eq {c bs beta : ℕ} {t : Pilot.NodesL.Tab} {x : ℕ} {fs : List (ℕ × ℕ)} {S0 S1 : ℕ}
    (hN : 0 < t.N)
    (h0 : ((t.N * S0 : ℕ) : ℤ) =
      (((∑ j ∈ range t.J, (t.kA j x).toNat * (fs.getD j (0, 0)).1) +
        c * ∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta) : ℕ) : ℤ) -
      (((∑ j ∈ range t.J, (-(t.kA j x)).toNat * (fs.getD j (0, 0)).1) +
        c * ∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta) : ℕ) : ℤ))
    (h1 : ((t.N * S1 : ℕ) : ℤ) =
      (((∑ j ∈ range t.J, (t.kA j x).toNat * (fs.getD j (0, 0)).2) +
        c * (c - 1) / 2 * ∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta) : ℕ) : ℤ) -
      (((∑ j ∈ range t.J, (-(t.kA j x)).toNat * (fs.getD j (0, 0)).2) +
        c * (c - 1) / 2 * ∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta) : ℕ) : ℤ)) :
    Pilot.NodesL.stFieldL c bs beta t x fs = 6 * S0 + ((bs * (6 * S0) + 6 * S1) <<< 128) := by
  unfold Pilot.NodesL.stFieldL
  simp only [ChainUW.natStrict_eq, natSum_eq]
  exact stF_core hN h0 h1
theorem A_win {g : ℕ → ℕ → ℕ → ℕ} {k s bs c : ℕ} (hz : ∀ b < bs, g k b s = 0) :
    A0 g k s (bs + c) = 6 * ∑ L ∈ range c, g k (bs + L) s ∧
    A1 g k s (bs + c) = bs * (6 * ∑ L ∈ range c, g k (bs + L) s) + 6 * ∑ L ∈ range c, L * g k (bs + L) s := by
  have z0 : A0 g k s bs = 0 := by
    unfold A0
    exact Finset.sum_eq_zero (fun b hb => by simp [hz b (Finset.mem_range.mp hb)])
  have z1 : A1 g k s bs = 0 := by
    unfold A1
    exact Finset.sum_eq_zero (fun b hb => by simp [hz b (Finset.mem_range.mp hb)])
  have e0 : ∑ L ∈ range c, winF g bs s k L = 6 * ∑ L ∈ range c, g k (bs + L) s := by
    rw [Finset.mul_sum]
    rfl
  have e1 : ∑ L ∈ range c, L * winF g bs s k L = 6 * ∑ L ∈ range c, L * g k (bs + L) s := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    unfold winF
    ring
  rw [A0_add, A1_add, z0, z1, e0, e1, Nat.zero_add, Nat.zero_add]
  exact ⟨rfl, rfl⟩
theorem stField_of {g : ℕ → ℕ → ℕ → ℕ} {k s c bs beta : ℕ} {t : Pilot.NodesL.Tab} {x : ℕ}
    {fs : List (ℕ × ℕ)} {d : ℕ → ℕ → ℕ} (hN : 0 < t.N)
    (hl : ∀ L < c, ((t.N * g k (bs + L) s : ℕ) : ℤ) = LaneG.wval t.J (fun j => (t.kA j x).toNat)
      (fun j => (-(t.kA j x)).toNat) (fun j => d j L)
      (∑ j ∈ range t.J, (-(t.kA j x)).toNat * (t.biasA j * beta))
      (∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta)))
    (hf : ∀ j < t.J, fs.getD j (0, 0) = (∑ L ∈ range c, d j L, ∑ L ∈ range c, L * d j L))
    (hz : ∀ b < bs, g k b s = 0) :
    Pilot.NodesL.stFieldL c bs beta t x fs = A0 g k s (bs + c) + (A1 g k s (bs + c) <<< 128) := by
  obtain ⟨a0, a1⟩ := A_win (g := g) (k := k) (s := s) (bs := bs) (c := c) hz
  rw [a0, a1]
  have hF0 : ∀ j < t.J, (fs.getD j (0, 0)).1 = ∑ L ∈ range c, 1 * d j L := by
    intro j hj
    rw [hf j hj]
    simp only [one_mul]
  have hF1 : ∀ j < t.J, (fs.getD j (0, 0)).2 = ∑ L ∈ range c, L * d j L := by
    intro j hj
    rw [hf j hj]
  have hG0 : ∑ L ∈ range c, (1 : ℕ) = c := by simp
  have hS0 : ∑ L ∈ range c, 1 * g k (bs + L) s = ∑ L ∈ range c, g k (bs + L) s := by
    simp only [one_mul]
  have f0 := fold_w (p := fun j => (t.kA j x).toNat) (q := fun j => (-(t.kA j x)).toNat)
    (β := fun j => t.biasA j * beta) (cnt := fun L => g k (bs + L) s) (w := fun _ => 1)
    (F := fun j => (fs.getD j (0, 0)).1) hl hF0 hG0 hS0
  have f1 := fold_w (p := fun j => (t.kA j x).toNat) (q := fun j => (-(t.kA j x)).toNat)
    (β := fun j => t.biasA j * beta) (cnt := fun L => g k (bs + L) s) (w := fun L => L)
    (F := fun j => (fs.getD j (0, 0)).2) (G := c * (c - 1) / 2)
    (S := ∑ L ∈ range c, L * g k (bs + L) s) hl hF1 (Finset.sum_range_id c) rfl
  exact stFieldL_eq hN f0 f1
theorem foldT_recT0 {c : ℕ} {f : ℕ → ℕ} (h0 : ∑ L ∈ range c, f L < 2^128) (h1 : ∑ L ∈ range c, L * f L < 2^128) :
    Pilot.NodesL.foldT (recT0 c f) = (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L) := by
  unfold Pilot.NodesL.foldT recT0
  rw [pair_fld0 h0, pair_fld1 h0 h1]
theorem foldC_recF {c : ℕ} {f : ℕ → ℕ} (hb : PB c f) :
    Pilot.NodesL.foldC (recF c f) = (∑ L ∈ range c, f L, ∑ L ∈ range c, L * f L) := by
  unfold Pilot.NodesL.foldC
  rw [m0_recF hb, mL_recF hb]
theorem fold_T_of {TW nW c m e X : ℕ} {tf : ℕ → ℕ} (hTW : 0 < TW)
    (hX : Pilot.NodesU.fld (TW * nW + 256) e X = Pilot.NodesU.recT TW nW c (packed TW m tf))
    (hf : Fits TW m tf) (hc : c ≤ m) (h0 : ∑ L ∈ range c, tf L < 2^TW - 1)
    (h1 : ∑ L ∈ range c, L * tf L < 2^TW - 1) (h0' : ∑ L ∈ range c, tf L < 2^128)
    (h1' : ∑ L ∈ range c, L * tf L < 2^128) :
    Pilot.NodesL.foldT (Pilot.NodesU.fld (TW * nW + 256) e X >>> (TW * nW)) =
      (∑ L ∈ range c, tf L, ∑ L ∈ range c, L * tf L) := by
  rw [hX, recT_low hTW hf hc h0 h1]
  exact foldT_recT0 h0' h1'
theorem fold_C_of {w nW c m e X V : ℕ} {bf : ℕ → ℕ} (hw : 0 < w)
    (hX : Pilot.NodesU.fld (w * nW + 768) e X = Pilot.NodesU.recC w nW c m V)
    (hdec : Pilot.ChainU.decodeB w m V = packed w m bf) (hf : Fits w m bf) (hc : c ≤ m)
    (h0 : ∀ p < 3, PS c p bf < 2^(3*w) - 1) (h1 : ∀ p < 3, PM c p bf < 2^(3*w) - 1) (hb : PB c bf) :
    Pilot.NodesL.foldC (Pilot.NodesU.fld (w * nW + 768) e X >>> (w * nW)) =
      (∑ L ∈ range c, bf L, ∑ L ∈ range c, L * bf L) := by
  rw [hX, recC_low hw hdec hf hc h0 h1]
  exact foldC_recF hb
theorem foldsOf_getD {TW w nW : ℕ} {srcs : List (ℕ × ℕ × ℕ)} {j : ℕ} (hj : j < srcs.length) :
    (Pilot.NodesL.foldsOf TW w nW srcs).getD j (0, 0) =
      (if (srcs.getD j (0, 0, 0)).1 = 0 then
        Pilot.NodesL.foldT (Pilot.NodesU.fld (TW * nW + 256) (srcs.getD j (0, 0, 0)).2.2
          (srcs.getD j (0, 0, 0)).2.1 >>> (TW * nW))
      else Pilot.NodesL.foldC (Pilot.NodesU.fld (w * nW + 768) (srcs.getD j (0, 0, 0)).2.2
          (srcs.getD j (0, 0, 0)).2.1 >>> (w * nW))) := by
  unfold Pilot.NodesL.foldsOf
  exact getD_map_lt _ (0, 0, 0) (0, 0) srcs j hj
def st0Fn (beta : ℕ) (t : Pilot.NodesL.Tab) (xs cs bss : List ℕ) (folds : List (List (ℕ × ℕ))) (i : ℕ) : ℕ :=
  if i < 42 then Pilot.NodesL.stFieldL (cs.getD (i / 6) 0) (bss.getD (i / 6) 0) beta t (xs.getD (Nat.mod i 6) 0)
    (folds.getD (i / 6) []) else 0
theorem st0L_eq (beta : ℕ) (t : Pilot.NodesL.Tab) (xs cs bss : List ℕ) (folds : List (List (ℕ × ℕ))) :
    Pilot.NodesL.st0L beta t xs cs bss folds = Pilot.packTree 256 (st0Fn beta t xs cs bss folds) 6 0 := rfl
theorem st0L_ok {g : ℕ → ℕ → ℕ → ℕ} {Wb beta : ℕ} {t : Pilot.NodesL.Tab} {xs cs bss : List ℕ}
    {folds : List (List (ℕ × ℕ))}
    (hF : ∀ k, 1 ≤ k → k ≤ 7 → ∀ s < 6,
      Pilot.NodesL.stFieldL (cs.getD (k - 1) 0) (bss.getD (k - 1) 0) beta t (xs.getD s 0) (folds.getD (k - 1) []) =
        A0 g k s Wb + (A1 g k s Wb <<< 128))
    (hA : ∀ k, 1 ≤ k → k ≤ 7 → ∀ s < 6, A0 g k s Wb < 2^128 ∧ A1 g k s Wb < 2^128) :
    StOK g (Pilot.NodesL.st0L beta t xs cs bss folds) Wb := by
  have hval : ∀ k, 1 ≤ k → k ≤ 7 → ∀ s < 6, st0Fn beta t xs cs bss folds (6 * (k - 1) + s) =
      A0 g k s Wb + (A1 g k s Wb <<< 128) := by
    intro k hk1 hk7 s hs
    unfold st0Fn
    have hd : (6 * (k - 1) + s) / 6 = k - 1 := by omega
    have hm : Nat.mod (6 * (k - 1) + s) 6 = s := by
      show HMod.hMod (6 * (k - 1) + s) 6 = s
      omega
    rw [if_pos (show 6 * (k - 1) + s < 42 by omega), hd, hm]
    exact hF k hk1 hk7 s hs
  have hbd : ∀ i < 2^6, st0Fn beta t xs cs bss folds i < 2^256 := by
    intro i hi
    by_cases h42 : i < 42
    · obtain ⟨k, s, hik, hk1, hk7, hs⟩ : ∃ k s, i = 6 * (k - 1) + s ∧ 1 ≤ k ∧ k ≤ 7 ∧ s < 6 :=
        ⟨i / 6 + 1, i - 6 * (i / 6), by omega, by omega, by omega, by omega⟩
      rw [hik, hval k hk1 hk7 s hs]
      have hb := hA k hk1 hk7 s hs
      calc _ < 2^(128 + 128) := add_shl_lt hb.1 hb.2
        _ = 2^256 := by norm_num
    · unfold st0Fn
      rw [if_neg h42]
      exact Nat.two_pow_pos _
  intro k hk1 hk7 s hs
  have hi : 6 * (k - 1) + s < 2^6 := by
    have : (2:ℕ)^6 = 64 := by norm_num
    omega
  rw [stA_eq, stA_eq, st0L_eq, fld_packTree hbd hi, hval k hk1 hk7 s hs]
  have hb := hA k hk1 hk7 s hs
  exact ⟨pair_fld0 hb.1, pair_fld1 hb.1 hb.2⟩
end CutSound.PagesL3
end
end
section
noncomputable section
namespace CutSound.PairTree
open Finset Polynomial AtomTuples LogShort Refined
abbrev Lanes (G : Type*) [CommMonoid G] := MonoidAlgebra ℕ G
def carry (r₁ r₂ : ℕ) : ℕ := if 2 ≤ r₁ + r₂ then 1 else 0
def phs (R : ℕ) {B : ℕ} (a : Atom B) : ℕ := Nat.mod (fineBin R (value a)) 3
theorem phs_lt (R : ℕ) {B : ℕ} (a : Atom B) : phs R a < 3 := nmod_lt _ (by decide)
theorem carry_split (f₁ f₂ : ℕ) :
    (f₁ + f₂ + 1) / 3 = f₁ / 3 + f₂ / 3 + carry (Nat.mod f₁ 3) (Nat.mod f₂ 3) := by
  have h1 := nmod_add_div f₁ 3
  have h2 := nmod_add_div f₂ 3
  have l1 : Nat.mod f₁ 3 < 3 := nmod_lt f₁ (by decide)
  have l2 : Nat.mod f₂ 3 < 3 := nmod_lt f₂ (by decide)
  unfold carry
  split_ifs <;> omega
theorem pairIdx_atoms (R : ℕ) {B : ℕ} (a b : Atom B) :
    pairIdx R (value a) (value b) =
      coarse R (value a) + coarse R (value b) + carry (phs R a) (phs R b) :=
  carry_split (fineBin R (value a)) (fineBin R (value b))
theorem product_coprime {B k : ℕ} (t : Tuple B k) : (product t).Coprime wheel :=
  Nat.Coprime.prod_left fun i _ => (t i).prop.2
section Ring
variable {G : Type*} [CommMonoid G]
def tupPoly (κ : ℕ → G) {B k : ℕ} (ix : Tuple B k → ℕ) : (Lanes G)[X] :=
  ∑ t : Tuple B k, C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ ix t
def arr (f : (Lanes G)[X]) (x : G) (j : ℕ) : ℕ := (f.coeff j).coeff x
def lshift (F : G → ℕ → ℕ) (x : G) (j : ℕ) : ℕ := if 1 ≤ j then F x (j - 1) else 0
def cconv [Fintype G] [DecidableEq G] (F H : G → ℕ → ℕ) (x : G) (j : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal j, ∑ yz ∈ univ.filter (fun yz : G × G => yz.1 * yz.2 = x),
    F yz.1 p.1 * H yz.2 p.2
abbrev MulAt (κ : ℕ → G) : Prop :=
  ∀ a b : ℕ, a.Coprime wheel → b.Coprime wheel → κ (a * b) = κ a * κ b
theorem arr_add (f g : (Lanes G)[X]) : arr (f + g) = fun x j => arr f x j + arr g x j := by
  funext x j
  show ((f + g).coeff j).coeff x = (f.coeff j).coeff x + (g.coeff j).coeff x
  rw [Polynomial.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply]
theorem arr_two (f : (Lanes G)[X]) : arr (2 * f) = fun x j => 2 * arr f x j := by
  rw [two_mul, arr_add]
  funext x j
  exact (two_mul _).symm
theorem arr_X_mul (f : (Lanes G)[X]) : arr (X * f) = lshift (arr f) := by
  funext x j
  cases j with
  | zero => simp [arr, lshift, Polynomial.coeff_X_mul_zero]
  | succ n =>
    show ((X * f).coeff (n + 1)).coeff x =
      if 1 ≤ n + 1 then (f.coeff (n + 1 - 1)).coeff x else 0
    rw [Polynomial.coeff_X_mul, if_pos (show 1 ≤ n + 1 by omega), Nat.add_sub_cancel]
theorem arr_mul [Fintype G] [DecidableEq G] (f g : (Lanes G)[X]) :
    arr (f * g) = cconv (arr f) (arr g) := by
  funext x j
  show ((f * g).coeff j).coeff x = ∑ p ∈ antidiagonal j,
    ∑ yz ∈ univ.filter (fun yz : G × G => yz.1 * yz.2 = x),
      (f.coeff p.1).coeff yz.1 * (g.coeff p.2).coeff yz.2
  rw [Polynomial.coeff_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact MonoidAlgebra.coeff_mul_antidiag _ _ _ _ (by simp)
theorem arr_sum {ι : Type*} (s : Finset ι) (f : ι → (Lanes G)[X]) (x : G) (j : ℕ) :
    arr (∑ t ∈ s, f t) x j = ∑ t ∈ s, arr (f t) x j := by
  unfold arr
  rw [Polynomial.finsetSum_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
theorem arr_zero (x : G) (j : ℕ) : arr (0 : (Lanes G)[X]) x j = 0 := by
  simp [arr]
theorem mono_arr [DecidableEq G] (y x : G) (e j : ℕ) :
    arr (C (MonoidAlgebra.of ℕ G y) * X ^ e) x j = if e = j ∧ y = x then 1 else 0 := by
  unfold arr
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : j = e
  · rw [if_pos h]
    show (Finsupp.single y 1 : G →₀ ℕ) x = _
    rw [Finsupp.single_apply]
    by_cases h2 : y = x
    · rw [if_pos h2, if_pos (And.intro h.symm h2)]
    · rw [if_neg h2, if_neg (fun e' : e = j ∧ y = x => h2 e'.2)]
  · have h' : ¬ (e = j ∧ y = x) := fun e' => h e'.1.symm
    simp [h, h']
theorem gcount [DecidableEq G] (κ : ℕ → G) {B k : ℕ} (ix : Tuple B k → ℕ) (x : G) (i : ℕ) :
    arr (tupPoly κ ix) x i =
      (univ.filter (fun t : Tuple B k => ix t = i ∧ κ (product t) = x)).card := by
  rw [Finset.card_filter]
  unfold tupPoly
  rw [arr_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mono_arr]
section Join
variable {B m n : ℕ}
theorem left_append (u : Tuple B m) (v : Tuple B n) : left (Fin.append u v) = u :=
  funext fun i => Fin.append_left u v i
theorem right_append (u : Tuple B m) (v : Tuple B n) : right (Fin.append u v) = v :=
  funext fun i => Fin.append_right u v i
theorem join_append (f : Tuple B m → ℕ) (g : Tuple B n → ℕ) (u : Tuple B m) (v : Tuple B n) :
    join f g (Fin.append u v) = f u + g v := by
  show f (left (Fin.append u v)) + g (right (Fin.append u v)) = f u + g v
  rw [left_append, right_append]
theorem product_append (u : Tuple B m) (v : Tuple B n) :
    product (Fin.append u v) = product u * product v := by
  simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
theorem tupPoly_join (κ : ℕ → G) (hκ : MulAt κ) (f : Tuple B m → ℕ) (g : Tuple B n → ℕ) :
    tupPoly κ (join f g) = tupPoly κ f * tupPoly κ g := by
  unfold tupPoly
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) m n)
      (fun t : Tuple B (m + n) => C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ join f g t),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change C (MonoidAlgebra.of ℕ G (κ (product (Fin.append u v)))) * X ^ join f g (Fin.append u v) = _
  rw [product_append, join_append, hκ _ _ (product_coprime u) (product_coprime v)]
  simp only [map_mul, pow_add]
  ring
end Join
theorem tree3 (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    tupPoly κ (idx (B := B) R M 3) =
      tupPoly κ (idx (B := B) R M 2) * tupPoly κ (mixT (B := B) R M) :=
  tupPoly_join κ hκ (pairT R) (mixT R M)
theorem tree4 (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    tupPoly κ (idx (B := B) R M 4) =
      tupPoly κ (idx (B := B) R M 2) * tupPoly κ (idx (B := B) R M 2) :=
  tupPoly_join κ hκ (pairT R) (pairT R)
theorem tree5 (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    tupPoly κ (idx (B := B) R M 5) =
      tupPoly κ (idx (B := B) R M 4) * tupPoly κ (idx (B := B) R M 1) :=
  tupPoly_join κ hκ (idx4 R) (coarseT R)
theorem tree6 (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    tupPoly κ (idx (B := B) R M 6) =
      tupPoly κ (idx (B := B) R M 4) * tupPoly κ (idx (B := B) R M 2) :=
  tupPoly_join κ hκ (idx4 R) (pairT R)
theorem tree7 (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    tupPoly κ (idx (B := B) R M 7) =
      tupPoly κ (idx (B := B) R M 5) * tupPoly κ (idx (B := B) R M 2) :=
  tupPoly_join κ hκ (idx5 R) (pairT R)
def coarseW (κ : ℕ → G) (R : ℕ) {B : ℕ} (a : Atom B) : (Lanes G)[X] :=
  C (MonoidAlgebra.of ℕ G (κ (value a))) * X ^ coarse R (value a)
def ph (κ : ℕ → G) (R B r : ℕ) : (Lanes G)[X] :=
  ∑ a : Atom B, if phs R a = r then coarseW κ R a else 0
def phLo (κ : ℕ → G) (R M B : ℕ) : (Lanes G)[X] :=
  ∑ a : Atom B, if phs R a = 2 ∧ ¬ M ≤ value a then coarseW κ R a else 0
def phHi (κ : ℕ → G) (R M B : ℕ) : (Lanes G)[X] :=
  ∑ a : Atom B, if phs R a = 2 ∧ M ≤ value a then coarseW κ R a else 0
def Pa (κ : ℕ → G) (R B r : ℕ) : G → ℕ → ℕ := arr (ph κ R B r)
theorem pair_sum (κ : ℕ → G) (R : ℕ) {B : ℕ} :
    tupPoly κ (pairT (B := B) R) = ∑ a : Atom B, ∑ b : Atom B,
      C (MonoidAlgebra.of ℕ G (κ (value a * value b))) * X ^ pairIdx R (value a) (value b) := by
  unfold tupPoly
  refine (Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 => Atom B)
    (fun t : Tuple B 2 => C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ pairT R t)
    (fun p : Atom B × Atom B => C (MonoidAlgebra.of ℕ G (κ (value p.1 * value p.2))) *
      X ^ pairIdx R (value p.1) (value p.2)) (fun t => ?_)).trans (Fintype.sum_prod_type _)
  show C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ pairIdx R (value (t 0)) (value (t 1)) =
    C (MonoidAlgebra.of ℕ G (κ (value (t 0) * value (t 1)))) *
      X ^ pairIdx R (value (t 0)) (value (t 1))
  rw [product_two]
theorem phase_sum (κ : ℕ → G) (R B : ℕ) (H : ℕ → (Lanes G)[X]) :
    ∑ a : Atom B, H (phs R a) * coarseW κ R a = ∑ r ∈ range 3, H r * ph κ R B r := by
  unfold ph
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (phs R a)]
  · rw [if_pos rfl]
  · intro r _ hne
    rw [if_neg (Ne.symm hne), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (phs_lt R a)) h
theorem double_phase (κ : ℕ → G) (R B : ℕ) (K : ℕ → ℕ → (Lanes G)[X]) :
    ∑ a : Atom B, ∑ b : Atom B, K (phs R a) (phs R b) * coarseW κ R a * coarseW κ R b =
      ∑ r ∈ range 3, ∑ s ∈ range 3, K r s * ph κ R B r * ph κ R B s := by
  have inner : ∀ a : Atom B,
      ∑ b : Atom B, K (phs R a) (phs R b) * coarseW κ R a * coarseW κ R b =
        (∑ s ∈ range 3, K (phs R a) s * ph κ R B s) * coarseW κ R a := by
    intro a
    rw [Finset.sum_mul]
    refine (phase_sum κ R B (fun s => K (phs R a) s * coarseW κ R a)).trans
      (Finset.sum_congr rfl fun s _ => ?_)
    show K (phs R a) s * coarseW κ R a * ph κ R B s = K (phs R a) s * ph κ R B s * coarseW κ R a
    ring
  simp only [inner]
  refine (phase_sum κ R B (fun r => ∑ s ∈ range 3, K r s * ph κ R B s)).trans
    (Finset.sum_congr rfl fun r _ => ?_)
  show (∑ s ∈ range 3, K r s * ph κ R B s) * ph κ R B r =
    ∑ s ∈ range 3, K r s * ph κ R B r * ph κ R B s
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
theorem pair_identity (κ : ℕ → G) (hκ : MulAt κ) (R B : ℕ) :
    tupPoly κ (pairT (B := B) R) =
      ph κ R B 0 * (ph κ R B 0 + 2 * ph κ R B 1 + 2 * (X * ph κ R B 2)) +
        (ph κ R B 1 + ph κ R B 2) * (X * (ph κ R B 1 + ph κ R B 2)) := by
  have step1 : tupPoly κ (pairT (B := B) R) =
      ∑ a : Atom B, ∑ b : Atom B,
        X ^ carry (phs R a) (phs R b) * coarseW κ R a * coarseW κ R b := by
    rw [pair_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hκ (value a) (value b) a.prop.2 b.prop.2]
    simp only [pairIdx_atoms, coarseW, map_mul, pow_add]
    ring
  rw [step1, double_phase κ R B (fun r s => X ^ carry r s)]
  have c00 : carry 0 0 = 0 := rfl
  have c01 : carry 0 1 = 0 := rfl
  have c02 : carry 0 2 = 1 := rfl
  have c10 : carry 1 0 = 0 := rfl
  have c11 : carry 1 1 = 1 := rfl
  have c12 : carry 1 2 = 1 := rfl
  have c20 : carry 2 0 = 1 := rfl
  have c21 : carry 2 1 = 1 := rfl
  have c22 : carry 2 2 = 1 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c00, c01, c02, c10, c11, c12,
    c20, c21, c22]
  ring
theorem one_sum (κ : ℕ → G) {B : ℕ} (ix : Tuple B 1 → ℕ) :
    tupPoly κ ix = ∑ a : Atom B,
      C (MonoidAlgebra.of ℕ G (κ (value a))) * X ^ ix (fun _ => a) := by
  unfold tupPoly
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Atom B))
    (fun t : Tuple B 1 => C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ ix t)
    (fun a : Atom B => C (MonoidAlgebra.of ℕ G (κ (value a))) * X ^ ix (fun _ => a))
    (fun t => ?_)
  have ht : (fun _ : Fin 1 => t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  show C (MonoidAlgebra.of ℕ G (κ (product t))) * X ^ ix t =
    C (MonoidAlgebra.of ℕ G (κ (value (t 0)))) * X ^ ix (fun _ => t 0)
  rw [product_one, ht]
theorem coarse_poly (κ : ℕ → G) (R B : ℕ) :
    tupPoly κ (coarseT (B := B) R) = ph κ R B 0 + ph κ R B 1 + ph κ R B 2 := by
  have h := phase_sum κ R B (fun _ => (1 : (Lanes G)[X]))
  simp only [one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [one_sum]
  exact h
theorem ph_two_split (κ : ℕ → G) (R M B : ℕ) : ph κ R B 2 = phLo κ R M B + phHi κ R M B := by
  unfold ph phLo phHi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp
theorem mix_poly (κ : ℕ → G) (R M B : ℕ) :
    tupPoly κ (mixT (B := B) R M) = ph κ R B 0 + ph κ R B 1 + phLo κ R M B + X * phHi κ R M B := by
  have e : ph κ R B 0 + ph κ R B 1 + phLo κ R M B + X * phHi κ R M B =
      ∑ a : Atom B, ((if phs R a = 0 then coarseW κ R a else 0) +
        (if phs R a = 1 then coarseW κ R a else 0) +
        (if phs R a = 2 ∧ ¬ M ≤ value a then coarseW κ R a else 0) +
        X * (if phs R a = 2 ∧ M ≤ value a then coarseW κ R a else 0)) := by
    unfold ph phLo phHi
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [one_sum, e]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hr := phs_lt R a
  show C (MonoidAlgebra.of ℕ G (κ (value a))) *
      X ^ (coarse R (value a) + (if phs R a = 2 ∧ M ≤ value a then 1 else 0)) = _
  split_ifs <;> first | (exfalso; omega) | (unfold coarseW; ring)
theorem ph_count [DecidableEq G] (κ : ℕ → G) (R B r : ℕ) (x : G) (j : ℕ) :
    Pa κ R B r x j = (univ.filter (fun a : Atom B =>
      phs R a = r ∧ coarse R (value a) = j ∧ κ (value a) = x)).card := by
  rw [Finset.card_filter]
  unfold Pa ph
  rw [arr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hr : phs R a = r
  · rw [if_pos hr]
    unfold coarseW
    rw [mono_arr]
    have key : (coarse R (value a) = j ∧ κ (value a) = x) ↔
        (phs R a = r ∧ coarse R (value a) = j ∧ κ (value a) = x) :=
      ⟨fun e => ⟨hr, e.1, e.2⟩, fun e => ⟨e.2.1, e.2.2⟩⟩
    exact if_congr key rfl rfl
  · rw [if_neg hr, if_neg (fun e : phs R a = r ∧ coarse R (value a) = j ∧ κ (value a) = x =>
      hr e.1)]
    exact arr_zero _ _
theorem pair_arr [Fintype G] [DecidableEq G] (κ : ℕ → G) (hκ : MulAt κ) (R B : ℕ) (x : G) (i : ℕ) :
    arr (tupPoly κ (pairT (B := B) R)) x i =
      cconv (Pa κ R B 0)
          (fun y j => Pa κ R B 0 y j + 2 * Pa κ R B 1 y j + 2 * lshift (Pa κ R B 2) y j) x i +
        cconv (fun y j => Pa κ R B 1 y j + Pa κ R B 2 y j)
          (lshift (fun y j => Pa κ R B 1 y j + Pa κ R B 2 y j)) x i := by
  rw [pair_identity κ hκ R B, arr_add, arr_mul, arr_mul, arr_add, arr_add, arr_add, arr_two,
    arr_two, arr_X_mul, arr_X_mul, arr_add] <;> rfl
theorem coarse_arr (κ : ℕ → G) (R M B : ℕ) (x : G) (i : ℕ) :
    arr (tupPoly κ (idx (B := B) R M 1)) x i = Pa κ R B 0 x i + Pa κ R B 1 x i + Pa κ R B 2 x i := by
  change arr (tupPoly κ (coarseT (B := B) R)) x i = _
  rw [coarse_poly, arr_add, arr_add] <;> rfl
theorem mix_arr (κ : ℕ → G) (R M B : ℕ) (x : G) (i : ℕ) :
    arr (tupPoly κ (mixT (B := B) R M)) x i =
      Pa κ R B 0 x i + Pa κ R B 1 x i + arr (phLo κ R M B) x i + lshift (arr (phHi κ R M B)) x i := by
  rw [mix_poly, arr_add, arr_add, arr_add, arr_X_mul] <;> rfl
end Ring
abbrev zc (q : ℕ) : ℕ → ZMod q := Nat.cast
theorem mulAt_zc (q : ℕ) : MulAt (zc q) := fun a b _ _ => Nat.cast_mul a b
theorem tupPoly_coeff (q : ℕ) {B k : ℕ} (ix : Tuple B k → ℕ) (c i : ℕ) :
    arr (tupPoly (zc q) ix) (c : ZMod q) i = cnt q ix c i := by
  rw [gcount, cnt]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  exact and_congr Iff.rfl (ZMod.natCast_eq_natCast_iff' _ _ _)
theorem cnt_join (q : ℕ) [NeZero q] {B m n : ℕ} (f : Tuple B m → ℕ) (g : Tuple B n → ℕ)
    (c i : ℕ) :
    cnt q (join f g) c i =
      cconv (fun x j => cnt q f (ZMod.val x) j) (fun x j => cnt q g (ZMod.val x) j) (c : ZMod q) i := by
  have hf : (fun (x : ZMod q) (j : ℕ) => cnt q f (ZMod.val x) j) = arr (tupPoly (zc q) f) := by
    funext x j
    rw [← tupPoly_coeff, ZMod.natCast_zmod_val]
  have hg : (fun (x : ZMod q) (j : ℕ) => cnt q g (ZMod.val x) j) = arr (tupPoly (zc q) g) := by
    funext x j
    rw [← tupPoly_coeff, ZMod.natCast_zmod_val]
  rw [hf, hg, ← tupPoly_coeff, tupPoly_join (zc q) (mulAt_zc q), arr_mul]
theorem cnt_tree3 (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 3) c i =
      cconv (fun x j => cnt q (idx (B := B) R M 2) (ZMod.val x) j)
        (fun x j => cnt q (mixT (B := B) R M) (ZMod.val x) j) (c : ZMod q) i :=
  cnt_join q (pairT R) (mixT R M) c i
theorem cnt_tree4 (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 4) c i =
      cconv (fun x j => cnt q (idx (B := B) R M 2) (ZMod.val x) j)
        (fun x j => cnt q (idx (B := B) R M 2) (ZMod.val x) j) (c : ZMod q) i :=
  cnt_join q (pairT R) (pairT R) c i
theorem cnt_tree5 (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 5) c i =
      cconv (fun x j => cnt q (idx (B := B) R M 4) (ZMod.val x) j)
        (fun x j => cnt q (idx (B := B) R M 1) (ZMod.val x) j) (c : ZMod q) i :=
  cnt_join q (idx4 R) (coarseT R) c i
theorem cnt_tree6 (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 6) c i =
      cconv (fun x j => cnt q (idx (B := B) R M 4) (ZMod.val x) j)
        (fun x j => cnt q (idx (B := B) R M 2) (ZMod.val x) j) (c : ZMod q) i :=
  cnt_join q (idx4 R) (pairT R) c i
theorem cnt_tree7 (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 7) c i =
      cconv (fun x j => cnt q (idx (B := B) R M 5) (ZMod.val x) j)
        (fun x j => cnt q (idx (B := B) R M 2) (ZMod.val x) j) (c : ZMod q) i :=
  cnt_join q (idx5 R) (pairT R) c i
theorem pair_cnt (q R M : ℕ) [NeZero q] {B : ℕ} (c i : ℕ) :
    cnt q (idx (B := B) R M 2) c i =
      cconv (Pa (zc q) R B 0)
          (fun x j => Pa (zc q) R B 0 x j + 2 * Pa (zc q) R B 1 x j + 2 * lshift (Pa (zc q) R B 2) x j)
          (c : ZMod q) i +
        cconv (fun x j => Pa (zc q) R B 1 x j + Pa (zc q) R B 2 x j)
          (lshift (fun x j => Pa (zc q) R B 1 x j + Pa (zc q) R B 2 x j)) (c : ZMod q) i := by
  rw [← tupPoly_coeff]
  exact pair_arr (zc q) (mulAt_zc q) R B _ i
theorem coarse_cnt (q R M B : ℕ) (c i : ℕ) :
    cnt q (idx (B := B) R M 1) c i =
      Pa (zc q) R B 0 (c : ZMod q) i + Pa (zc q) R B 1 (c : ZMod q) i +
        Pa (zc q) R B 2 (c : ZMod q) i := by
  rw [← tupPoly_coeff]
  exact coarse_arr (zc q) R M B _ i
theorem mix_cnt (q R M B : ℕ) (c i : ℕ) :
    cnt q (mixT (B := B) R M) c i =
      Pa (zc q) R B 0 (c : ZMod q) i + Pa (zc q) R B 1 (c : ZMod q) i +
        arr (phLo (zc q) R M B) (c : ZMod q) i + lshift (arr (phHi (zc q) R M B)) (c : ZMod q) i := by
  rw [← tupPoly_coeff]
  exact mix_arr (zc q) R M B _ i
theorem allowed_dvd {q : ℕ} (hm : GroupCyclic.Allowed q) : q ∣ wheel := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact modulus_dvd_wheel (by decide)
theorem atom_coprime {q : ℕ} (hq : q ∣ wheel) {B : ℕ} (a : Atom B) : (value a).Coprime q :=
  Nat.Coprime.coprime_dvd_right hq a.prop.2
theorem cls_join {q : ℕ} (hm : GroupCyclic.Allowed q) {B m n : ℕ} (f : Tuple B m → ℕ)
    (g : Tuple B n → ℕ) {c : ℕ} (hc : c < GroupCyclic.size q) :
    GroupCyclic.tpoly value q (join f g) c =
      ∑ d ∈ range (GroupCyclic.size q),
        GroupCyclic.tpoly value q f d * GroupCyclic.tpoly value q g (GroupCyclic.subClass q c d) :=
  GroupCyclic.poly_add value hm (fun a => atom_coprime (allowed_dvd hm) a) f g (join f g)
    (join_append f g) c hc
theorem cnt_cls {q : ℕ} (hm : GroupCyclic.Allowed q) {B k : ℕ} (ix : Tuple B k → ℕ) {c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q ix (GroupCyclic.res q c) i = (GroupCyclic.tpoly value q ix c).coeff i := by
  rw [GroupCyclic.poly_coeff, cnt_tuples]
  refine Finset.sum_congr rfl fun t _ => ?_
  have key : (ix t = i ∧ Nat.mod (product t) q = Nat.mod (GroupCyclic.res q c) q) ↔
      (ix t = i ∧ GroupCyclic.cls q (GroupCyclic.tprod value t) = c) :=
    and_congr Iff.rfl
      (GroupCyclic.cls_tuple_iff value hm (fun a => atom_coprime (allowed_dvd hm) a) t hc).symm
  exact if_congr key rfl rfl
theorem cnt_join_cls {q : ℕ} (hm : GroupCyclic.Allowed q) {B m n : ℕ} (f : Tuple B m → ℕ)
    (g : Tuple B n → ℕ) {c : ℕ} (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (join f g) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q f (GroupCyclic.res q d) p.1 *
          cnt q g (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 := by
  rw [cnt_cls hm (join f g) hc, cls_join hm f g hc, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < GroupCyclic.size q := Finset.mem_range.mp hd
  have hs : GroupCyclic.subClass q c d < GroupCyclic.size q :=
    nmod_lt _ (GroupCyclic.size_pos hm)
  rw [Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cnt_cls hm f hd', cnt_cls hm g hs]
theorem cls_tree3 {q : ℕ} (hm : GroupCyclic.Allowed q) (R M : ℕ) {B c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (idx (B := B) R M 3) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q (idx (B := B) R M 2) (GroupCyclic.res q d) p.1 *
          cnt q (mixT (B := B) R M) (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 :=
  cnt_join_cls hm (pairT R) (mixT R M) hc i
theorem cls_tree4 {q : ℕ} (hm : GroupCyclic.Allowed q) (R M : ℕ) {B c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (idx (B := B) R M 4) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q (idx (B := B) R M 2) (GroupCyclic.res q d) p.1 *
          cnt q (idx (B := B) R M 2) (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 :=
  cnt_join_cls hm (pairT R) (pairT R) hc i
theorem cls_tree5 {q : ℕ} (hm : GroupCyclic.Allowed q) (R M : ℕ) {B c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (idx (B := B) R M 5) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q (idx (B := B) R M 4) (GroupCyclic.res q d) p.1 *
          cnt q (idx (B := B) R M 1) (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 :=
  cnt_join_cls hm (idx4 R) (coarseT R) hc i
theorem cls_tree6 {q : ℕ} (hm : GroupCyclic.Allowed q) (R M : ℕ) {B c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (idx (B := B) R M 6) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q (idx (B := B) R M 4) (GroupCyclic.res q d) p.1 *
          cnt q (idx (B := B) R M 2) (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 :=
  cnt_join_cls hm (idx4 R) (pairT R) hc i
theorem cls_tree7 {q : ℕ} (hm : GroupCyclic.Allowed q) (R M : ℕ) {B c : ℕ}
    (hc : c < GroupCyclic.size q) (i : ℕ) :
    cnt q (idx (B := B) R M 7) (GroupCyclic.res q c) i =
      ∑ d ∈ range (GroupCyclic.size q), ∑ p ∈ antidiagonal i,
        cnt q (idx (B := B) R M 5) (GroupCyclic.res q d) p.1 *
          cnt q (idx (B := B) R M 2) (GroupCyclic.res q (GroupCyclic.subClass q c d)) p.2 :=
  cnt_join_cls hm (idx5 R) (pairT R) hc i
def ccnt (q : ℕ) {B k : ℕ} (ix : Tuple B k → ℕ) (s i : ℕ) : ℕ :=
  (univ.filter (fun t : Tuple B k => ix t = i ∧ GroupCyclic.cls q (product t) = s)).card
def cl9 (n : ℕ) : Multiplicative (ZMod 6) :=
  Multiplicative.ofAdd ((GroupCyclic.cls 9 n : ℕ) : ZMod 6)
theorem allowed9 : GroupCyclic.Allowed 9 := Or.inl rfl
theorem cl9_mul {a b : ℕ} (ha : a.Coprime wheel) (hb : b.Coprime wheel) :
    cl9 (a * b) = cl9 a * cl9 b := by
  have d9 : 9 ∣ wheel := allowed_dvd allowed9
  unfold cl9
  rw [GroupCyclic.cls_mul allowed9 (Nat.Coprime.coprime_dvd_right d9 ha)
    (Nat.Coprime.coprime_dvd_right d9 hb), ← ofAdd_add]
  congr 1
  exact (ZMod.natCast_mod _ 6).trans (Nat.cast_add _ _)
theorem mulAt9 : MulAt cl9 := fun _ _ ha hb => cl9_mul ha hb
theorem cl9_eq_iff {n s : ℕ} (hn : n.Coprime wheel) (hs : s < 6) :
    cl9 n = Multiplicative.ofAdd (s : ZMod 6) ↔ GroupCyclic.cls 9 n = s := by
  have hc : GroupCyclic.cls 9 n < 6 :=
    (GroupCyclic.cls_spec allowed9 (Nat.Coprime.coprime_dvd_right (allowed_dvd allowed9) hn)).1
  unfold cl9
  rw [Equiv.apply_eq_iff_eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hs]
theorem ccnt_arr {B k : ℕ} (ix : Tuple B k → ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    ccnt 9 ix s i = arr (tupPoly cl9 ix) (Multiplicative.ofAdd (s : ZMod 6)) i := by
  rw [gcount, ccnt]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  rw [cl9_eq_iff (product_coprime t) hs]
theorem Pab_arr (R B : ℕ) {r s : ℕ} (hr : r < 3) (hs : s < 6) (i : ℕ) :
    S1I.Pab 9 R B r i s = Pa cl9 R B r (Multiplicative.ofAdd (s : ZMod 6)) i := by
  rw [ph_count, S1I.Pab]
  congr 1
  refine Finset.filter_congr fun a _ => ?_
  rw [cl9_eq_iff (n := value a) a.prop.2 hs]
  have h1 := nmod_add_div (fineBin R (value a)) 3
  have h2 : Nat.mod (fineBin R (value a)) 3 < 3 := nmod_lt _ (by decide)
  show (fineBin R (value a) = 3 * i + r ∧ GroupCyclic.cls 9 (value a) = s) ↔
    (Nat.mod (fineBin R (value a)) 3 = r ∧ fineBin R (value a) / 3 = i ∧
      GroupCyclic.cls 9 (value a) = s)
  constructor
  · rintro ⟨e, c⟩
    exact ⟨by omega, by omega, c⟩
  · rintro ⟨e1, e2, c⟩
    exact ⟨by omega, c⟩
theorem ccnt_one (q : ℕ) {B : ℕ} (ix : Tuple B 1 → ℕ) (s i : ℕ) :
    ccnt q ix s i = (univ.filter (fun a : Atom B =>
      ix (fun _ => a) = i ∧ GroupCyclic.cls q (value a) = s)).card := by
  rw [ccnt, Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Atom B))
    (fun t : Tuple B 1 => if ix t = i ∧ GroupCyclic.cls q (product t) = s then 1 else 0)
    (fun a : Atom B => if ix (fun _ => a) = i ∧ GroupCyclic.cls q (value a) = s then 1 else 0)
    (fun t => ?_)
  have ht : (fun _ : Fin 1 => t 0) = t := funext fun j => congrArg t (Subsingleton.elim 0 j)
  show (if ix t = i ∧ GroupCyclic.cls q (product t) = s then 1 else 0) =
    (if ix (fun _ => t 0) = i ∧ GroupCyclic.cls q (value (t 0)) = s then 1 else 0)
  rw [product_one, ht]
theorem Mab_eq (q R M B s i : ℕ) : S1I.Mab q R M B i s = ccnt q (mixT (B := B) R M) s i :=
  (ccnt_one q (mixT R M) s i).symm
theorem filter_sum_group {H : Type*} [CommGroup H] [Fintype H] [DecidableEq H] (f g : H → ℤ)
    (x : H) :
    ∑ yz ∈ univ.filter (fun yz : H × H => yz.1 * yz.2 = x), f yz.1 * g yz.2 =
      ∑ y, f y * g (y⁻¹ * x) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  try dsimp only
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (y⁻¹ * x)]
  · rw [if_pos (mul_inv_cancel_left y x)]
  · intro z _ hz
    rw [if_neg (fun e : y * z = x => hz (eq_inv_mul_of_mul_eq e))]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem sum_C6 (φ : Multiplicative (ZMod 6) → ℤ) :
    ∑ y, φ y = ∑ d ∈ range 6, φ (Multiplicative.ofAdd (d : ZMod 6)) := by
  refine Finset.sum_nbij' (fun y => (Multiplicative.toAdd y).val)
    (fun d => Multiplicative.ofAdd (d : ZMod 6)) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro d _
    exact Finset.mem_univ _
  · intro y _
    show Multiplicative.ofAdd (((Multiplicative.toAdd y).val : ℕ) : ZMod 6) = y
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
  · intro d hd
    show (Multiplicative.toAdd (Multiplicative.ofAdd (d : ZMod 6))).val = d
    rw [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hd)]
  · intro y _
    show φ y = φ (Multiplicative.ofAdd (((Multiplicative.toAdd y).val : ℕ) : ZMod 6))
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
theorem inv_mul_C6 {s d : ℕ} (hd : d < 6) :
    (Multiplicative.ofAdd (d : ZMod 6))⁻¹ * Multiplicative.ofAdd (s : ZMod 6) =
      Multiplicative.ofAdd ((Nat.mod (s + 6 - d) 6 : ℕ) : ZMod 6) := by
  rw [← ofAdd_neg, ← ofAdd_add]
  congr 1
  have e : ((Nat.mod (s + 6 - d) 6 : ℕ) : ZMod 6) = ((s + 6 - d : ℕ) : ZMod 6) :=
    ZMod.natCast_mod _ 6
  rw [e, Nat.cast_sub (show d ≤ s + 6 by omega), Nat.cast_add, ZMod.natCast_self]
  ring
theorem sum6 (f g : Multiplicative (ZMod 6) → ℤ) (s : ℕ) :
    ∑ yz ∈ univ.filter (fun yz : Multiplicative (ZMod 6) × Multiplicative (ZMod 6) =>
        yz.1 * yz.2 = Multiplicative.ofAdd (s : ZMod 6)), f yz.1 * g yz.2 =
      ChainU.cy (fun d => f (Multiplicative.ofAdd (d : ZMod 6)))
        (fun d => g (Multiplicative.ofAdd (d : ZMod 6))) s := by
  rw [filter_sum_group, sum_C6]
  unfold ChainU.cy
  refine Finset.sum_congr rfl fun d hd => ?_
  show f (Multiplicative.ofAdd (d : ZMod 6)) *
      g ((Multiplicative.ofAdd (d : ZMod 6))⁻¹ * Multiplicative.ofAdd (s : ZMod 6)) =
    f (Multiplicative.ofAdd (d : ZMod 6)) *
      g (Multiplicative.ofAdd ((Nat.mod (s + 6 - d) 6 : ℕ) : ZMod 6))
  rw [inv_mul_C6 (Finset.mem_range.mp hd)]
theorem cconv6 (F H : Multiplicative (ZMod 6) → ℕ → ℕ) (s j : ℕ) :
    (cconv F H (Multiplicative.ofAdd (s : ZMod 6)) j : ℤ) =
      ∑ p ∈ antidiagonal j, ChainU.cy (fun d => (F (Multiplicative.ofAdd (d : ZMod 6)) p.1 : ℤ))
        (fun d => (H (Multiplicative.ofAdd (d : ZMod 6)) p.2 : ℤ)) s := by
  unfold cconv
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  exact sum6 (fun y => (F y p.1 : ℤ)) (fun z => (H z p.2 : ℤ)) s
theorem cy_congr {f f' g g' : ℕ → ℤ} (hf : ∀ d < 6, f d = f' d) (hg : ∀ d < 6, g d = g' d)
    (s : ℕ) : ChainU.cy f g s = ChainU.cy f' g' s := by
  unfold ChainU.cy
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hf d (Finset.mem_range.mp hd), hg (Nat.mod (s + 6 - d) 6) (nmod_lt _ (by decide))]
theorem c9_join {B m n : ℕ} (f : Tuple B m → ℕ) (g : Tuple B n → ℕ) {s : ℕ} (hs : s < 6)
    (i : ℕ) :
    (ccnt 9 (join f g) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 f d p.1 : ℤ)) (fun d => (ccnt 9 g d p.2 : ℤ)) s := by
  rw [ccnt_arr _ hs, tupPoly_join cl9 mulAt9, arr_mul, cconv6]
  refine Finset.sum_congr rfl fun p _ => cy_congr (fun d hd => ?_) (fun d hd => ?_) s
  · show (arr (tupPoly cl9 f) (Multiplicative.ofAdd (d : ZMod 6)) p.1 : ℤ) = (ccnt 9 f d p.1 : ℤ)
    rw [ccnt_arr f hd]
  · show (arr (tupPoly cl9 g) (Multiplicative.ofAdd (d : ZMod 6)) p.2 : ℤ) = (ccnt 9 g d p.2 : ℤ)
    rw [ccnt_arr g hd]
theorem c9_one (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    ccnt 9 (idx (B := B) R M 1) s i =
      S1I.Pab 9 R B 0 i s + S1I.Pab 9 R B 1 i s + S1I.Pab 9 R B 2 i s := by
  rw [ccnt_arr _ hs, Pab_arr R B (r := 0) (by decide) hs, Pab_arr R B (r := 1) (by decide) hs,
    Pab_arr R B (r := 2) (by decide) hs]
  exact coarse_arr cl9 R M B _ i
theorem c9_two (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 2) s i : ℤ) =
      ∑ p ∈ antidiagonal i, ChainU.cy (fun d => (S1I.Pab 9 R B 0 p.1 d : ℤ))
        (fun d => ((S1I.Pab 9 R B 0 p.2 d + 2 * S1I.Pab 9 R B 1 p.2 d +
          2 * (if 1 ≤ p.2 then S1I.Pab 9 R B 2 (p.2 - 1) d else 0) : ℕ) : ℤ)) s +
      ∑ p ∈ antidiagonal i,
        ChainU.cy (fun d => ((S1I.Pab 9 R B 1 p.1 d + S1I.Pab 9 R B 2 p.1 d : ℕ) : ℤ))
          (fun d => ((if 1 ≤ p.2 then S1I.Pab 9 R B 1 (p.2 - 1) d + S1I.Pab 9 R B 2 (p.2 - 1) d
            else 0 : ℕ) : ℤ)) s := by
  rw [ccnt_arr _ hs]
  change (arr (tupPoly cl9 (pairT (B := B) R)) (Multiplicative.ofAdd (s : ZMod 6)) i : ℤ) = _
  rw [pair_arr cl9 mulAt9 R B, Nat.cast_add, cconv6, cconv6]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => cy_congr (fun d hd => ?_) (fun d hd => ?_) s
    · show (Pa cl9 R B 0 (Multiplicative.ofAdd (d : ZMod 6)) p.1 : ℤ) = (S1I.Pab 9 R B 0 p.1 d : ℤ)
      rw [Pab_arr R B (r := 0) (by decide) hd]
    · show ((Pa cl9 R B 0 (Multiplicative.ofAdd (d : ZMod 6)) p.2 +
          2 * Pa cl9 R B 1 (Multiplicative.ofAdd (d : ZMod 6)) p.2 +
          2 * lshift (Pa cl9 R B 2) (Multiplicative.ofAdd (d : ZMod 6)) p.2 : ℕ) : ℤ) =
        ((S1I.Pab 9 R B 0 p.2 d + 2 * S1I.Pab 9 R B 1 p.2 d +
          2 * (if 1 ≤ p.2 then S1I.Pab 9 R B 2 (p.2 - 1) d else 0) : ℕ) : ℤ)
      rw [Pab_arr R B (r := 0) (by decide) hd, Pab_arr R B (r := 1) (by decide) hd,
        Pab_arr R B (r := 2) (by decide) hd] <;> rfl
  · refine Finset.sum_congr rfl fun p _ => cy_congr (fun d hd => ?_) (fun d hd => ?_) s
    · show ((Pa cl9 R B 1 (Multiplicative.ofAdd (d : ZMod 6)) p.1 +
          Pa cl9 R B 2 (Multiplicative.ofAdd (d : ZMod 6)) p.1 : ℕ) : ℤ) =
        ((S1I.Pab 9 R B 1 p.1 d + S1I.Pab 9 R B 2 p.1 d : ℕ) : ℤ)
      rw [Pab_arr R B (r := 1) (by decide) hd, Pab_arr R B (r := 2) (by decide) hd]
    · show ((lshift (fun y j => Pa cl9 R B 1 y j + Pa cl9 R B 2 y j)
          (Multiplicative.ofAdd (d : ZMod 6)) p.2 : ℕ) : ℤ) =
        ((if 1 ≤ p.2 then S1I.Pab 9 R B 1 (p.2 - 1) d + S1I.Pab 9 R B 2 (p.2 - 1) d
          else 0 : ℕ) : ℤ)
      rw [Pab_arr R B (r := 1) (by decide) hd, Pab_arr R B (r := 2) (by decide) hd] <;> rfl
theorem c9_tree3 (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 3) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 (idx (B := B) R M 2) d p.1 : ℤ))
        (fun d => (S1I.Mab 9 R M B p.2 d : ℤ)) s := by
  have h := c9_join (pairT (B := B) R) (mixT R M) hs i
  simp only [← Mab_eq] at h
  exact h
theorem c9_tree4 (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 4) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 (idx (B := B) R M 2) d p.1 : ℤ))
        (fun d => (ccnt 9 (idx (B := B) R M 2) d p.2 : ℤ)) s :=
  c9_join (pairT R) (pairT R) hs i
theorem c9_tree5 (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 5) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 (idx (B := B) R M 4) d p.1 : ℤ))
        (fun d => (ccnt 9 (idx (B := B) R M 1) d p.2 : ℤ)) s :=
  c9_join (idx4 R) (coarseT R) hs i
theorem c9_tree6 (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 6) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 (idx (B := B) R M 4) d p.1 : ℤ))
        (fun d => (ccnt 9 (idx (B := B) R M 2) d p.2 : ℤ)) s :=
  c9_join (idx4 R) (pairT R) hs i
theorem c9_tree7 (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    (ccnt 9 (idx (B := B) R M 7) s i : ℤ) = ∑ p ∈ antidiagonal i,
      ChainU.cy (fun d => (ccnt 9 (idx (B := B) R M 5) d p.1 : ℤ))
        (fun d => (ccnt 9 (idx (B := B) R M 2) d p.2 : ℤ)) s :=
  c9_join (idx5 R) (pairT R) hs i
end CutSound.PairTree
end
end
section
noncomputable section
namespace CutSound.BridgeCells
open Finset CutSound.Node CutSound.LogShort
theorem M0_lanes (g : ℕ → ℤ) (base n : ℕ) (hz : ∀ i < base, g i = 0) :
    Pages.M0 g (base + n) = ∑ L ∈ range n, g (base + L) := by
  rw [Pages.M0_split]
  have h0 : Pages.M0 g base = 0 := by
    unfold Pages.M0
    exact Finset.sum_eq_zero (fun i hi => hz i (Finset.mem_range.mp hi))
  rw [h0, zero_add]
theorem M1_lanes (g : ℕ → ℤ) (base n : ℕ) (hz : ∀ i < base, g i = 0) :
    Pages.M1 g (base + n) = ∑ L ∈ range n, ((base + L : ℕ) : ℤ) * g (base + L) := by
  rw [Pages.M1_split]
  have h0 : Pages.M1 g base = 0 := by
    unfold Pages.M1
    exact Finset.sum_eq_zero (fun i hi => by rw [hz i (Finset.mem_range.mp hi), mul_zero])
  rw [h0, zero_add]
structure Nodes (R N : ℕ) (node J : ℕ → ℕ) : Prop where
  x0 : node 0 ≤ 10^12
  xN : 10^13 ≤ node N
  edge : ∀ i ≤ N, node i = ⌈Real.exp ((J i : ℝ) / R)⌉₊
  big : ∀ i ≤ N, 3 * R + 1 ≤ node i
  four : ∀ i < N, 4 ≤ node i
  mono : ∀ i < N, node i ≤ node (i + 1)
  top : ∀ i < N, node (i + 1) ≤ 11000000000000
theorem lowCert_of_cells {q R M D N : ℕ} (node J Jt : ℕ → ℕ) (hq : q ∈ L25) (hR : 0 < R)
    (L : LongCert q D) (nd : Nodes R N node J) (hJt : ∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i)
    (ok : ∀ a < q, a.Coprime q → ∀ i < N, cellTest q.totient (den q R) (3*R) (Jt i) (node i) (node (i+1))
      (box q R M D a (node i) (J i)).lo (box q R M D a (node (i+1)) (J (i+1))).hi = true) :
    LowCert q := by
  refine ⟨node, N, nd.x0, nd.xN, fun a ha hc i hi => ?_⟩
  have wl := Cells.node_window hR (nd.edge i (by omega)) (nd.big i (by omega))
  have wu := Cells.node_window hR (nd.edge (i + 1) (by omega)) (nd.big (i + 1) (by omega))
  have hJ : 3 * (R : ℝ) * Real.log (node (i + 1)) ≤ (Jt i : ℝ) := by
    have h1 : ((3 * J (i + 1) + 1 : ℕ) : ℝ) ≤ (Jt i : ℝ) := by exact_mod_cast hJt i hi
    push_cast at h1
    linarith [wu.2]
  exact Cells.cell hq hR ha hc L (nd.four i hi) (nd.mono i hi) (nd.top i hi) wl.1 wl.2 wu.1 wu.2 hJ
    (ok a ha hc i hi)
end CutSound.BridgeCells
end
end
section
namespace CutSound.S1Gen
abbrev SegBox (sg : ℕ → ℕ → ℕ → ℕ → ℕ) : Type :=
  (h : ℕ) × (hu : ℕ) × (cmin : ℕ) × (j0 : ℕ) × {v : ℕ // v = sg h hu cmin j0}
def sgOf {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (x : SegBox sg) : ℕ := sg x.1 x.2.1 x.2.2.1 x.2.2.2.1
def dflt (sg : ℕ → ℕ → ℕ → ℕ → ℕ) : SegBox sg := ⟨0, 0, 0, 0, ⟨sg 0 0 0 0, rfl⟩⟩
theorem val_eq {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (x : SegBox sg) : x.2.2.2.2.val = sgOf x := x.2.2.2.2.property
theorem segbox_vals {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (S : List (SegBox sg)) :
    S.map (fun x => x.2.2.2.2.val) = S.map sgOf :=
  List.map_congr_left (fun x _ => val_eq x)
theorem segbox_flags {sg : ℕ → ℕ → ℕ → ℕ → ℕ} {okS : ℕ → ℕ → Bool} (S : List (SegBox sg))
    (h : S.all (fun x => okS x.1 x.2.2.2.2.val) = true) : ∀ x ∈ S, okS x.1 (sgOf x) = true := fun x hx => by
  have h1 : okS x.1 x.2.2.2.2.val = true := List.all_eq_true.mp h x hx
  rwa [val_eq] at h1
theorem getD_lt {α : Type} (S : List α) (d : α) {n : ℕ} (hn : n < S.length) : S.getD n d = S[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  rfl
theorem map_range_getD {α β : Type} (S : List α) (d : α) (f : α → β) :
    (List.range S.length).map (fun i => f (S.getD i d)) = S.map f := by
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, List.length_range]
  · intro n h1 h2
    have hn : n < S.length := by rw [List.length_map] at h2; exact h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, getD_lt S d hn]
theorem map_fst_range {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (S : List (SegBox sg)) (g : SegBox sg → ℕ × ℕ)
    (hg : ∀ x, (g x).1 = x.1) :
    ((List.range S.length).map (fun i => g (S.getD i (dflt sg)))).map Prod.fst = S.map (fun x => x.1) := by
  rw [List.map_map, ← map_range_getD S (dflt sg) (fun x => x.1)]
  apply List.map_congr_left
  intro i _
  exact hg _
theorem map_snd_range {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (S : List (SegBox sg)) (g : SegBox sg → ℕ × ℕ)
    (f : SegBox sg → ℕ) (hg : ∀ x, (g x).2 = f x) :
    ((List.range S.length).map (fun i => g (S.getD i (dflt sg)))).map Prod.snd = S.map f := by
  rw [List.map_map, ← map_range_getD S (dflt sg) f]
  apply List.map_congr_left
  intro i _
  exact hg _
theorem flags_of {sg : ℕ → ℕ → ℕ → ℕ → ℕ} {okS : ℕ → ℕ → Bool} (S : List (SegBox sg))
    (hok : S.all (fun x => okS x.1 x.2.2.2.2.val) = true) :
    ∀ i < S.length, okS (S.getD i (dflt sg)).1 (S.getD i (dflt sg)).2.2.2.2.val = true := fun i hi => by
  rw [getD_lt S (dflt sg) hi]
  exact List.all_eq_true.mp hok _ (List.getElem_mem hi)
theorem batch_of {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (S : List (SegBox sg)) (i : ℕ) :
    ((S.getD i (dflt sg)).1, (S.getD i (dflt sg)).2.2.2.2.val) =
      ((S.getD i (dflt sg)).1, sgOf (S.getD i (dflt sg))) := by
  rw [val_eq]
theorem wbox_of {sg : ℕ → ℕ → ℕ → ℕ → ℕ} {O : Type} {o : O} (S : List (SegBox sg))
    (asmW : List ℕ → List ℕ → O) (hw : o = asmW (S.map (fun x => x.1)) (S.map (fun x => x.2.2.2.2.val))) :
    o = (fun segs : List (ℕ × ℕ) => asmW (segs.map Prod.fst) (segs.map Prod.snd))
      ((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1, (S.getD i (dflt sg)).2.2.2.2.val))) := by
  show o = asmW (((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1,
      (S.getD i (dflt sg)).2.2.2.2.val))).map Prod.fst)
    (((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1, (S.getD i (dflt sg)).2.2.2.2.val))).map Prod.snd)
  rw [map_fst_range S (fun x => (x.1, x.2.2.2.2.val)) (fun _ => rfl),
    map_snd_range S (fun x => (x.1, x.2.2.2.2.val)) (fun x => x.2.2.2.2.val) (fun _ => rfl)]
  exact hw
theorem concat_of {sg : ℕ → ℕ → ℕ → ℕ → ℕ} {O : Type} (P : O → Prop) (S : List (SegBox sg))
    (asmW : List ℕ → List ℕ → O) (hc : P (asmW (S.map (fun x => x.1)) (S.map sgOf))) :
    P ((fun segs : List (ℕ × ℕ) => asmW (segs.map Prod.fst) (segs.map Prod.snd))
      ((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1, sgOf (S.getD i (dflt sg)))))) := by
  show P (asmW (((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1,
      sgOf (S.getD i (dflt sg))))).map Prod.fst)
    (((List.range S.length).map (fun i => ((S.getD i (dflt sg)).1, sgOf (S.getD i (dflt sg))))).map Prod.snd))
  rw [map_fst_range S (fun x => (x.1, sgOf x)) (fun _ => rfl), map_snd_range S (fun x => (x.1, sgOf x)) sgOf
    (fun _ => rfl)]
  exact hc
theorem vals_append {sg : ℕ → ℕ → ℕ → ℕ → ℕ} (S T : List (SegBox sg)) :
    (S ++ T).map (fun x => x.2.2.2.2.val) = S.map (fun x => x.2.2.2.2.val) ++ T.map (fun x => x.2.2.2.2.val) :=
  List.map_append
theorem all_append {α : Type} (P : α → Bool) (S T : List α) (hS : S.all P = true) (hT : T.all P = true) :
    (S ++ T).all P = true := by
  rw [List.all_append, hS, hT]
  all_goals rfl
end CutSound.S1Gen
end
