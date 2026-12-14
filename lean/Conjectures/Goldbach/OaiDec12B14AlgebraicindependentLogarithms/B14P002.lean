import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P001
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Adelic
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Galois
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Compiler
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Tensor.Sensor.Game
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

structure Game (L cost : ℝ) where
  defeated {K : Type} [Field K] [CharZero K] {p : Ports} (t r : ℝ) (M : Gate p K) : Prop
  mono {K : Type} [Field K] [CharZero K] {p : Ports} {t r t' r' : ℝ} {M : Gate p K} :
    t ≤ t' → r ≤ r' → defeated t' r' M → defeated t r M
  restrict {K : Type} [Field K] [CharZero K] {p q : Ports} {t r : ℝ} {M : Gate p K}
      (g : Restr p q K) :
    defeated t r M → defeated t r (g.act M)
  addRank {K : Type} [Field K] [CharZero K] {p : Ports} {t r d : ℝ} {M X : Gate p K} :
    defeated t (r+d) M → LowRank d X → defeated t r (M + X)
  map_iff {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {p : Ports}
      (φ : K →+* K') {t r : ℝ} {M : Gate p K} :
    defeated (p := p) t r (M.map φ) ↔ defeated t r M
  of_mem_zcl {K : Type} [Field K] [CharZero K] {p : Ports} {t r : ℝ} {M : Gate p K} :
    M.asFn ∈ zcl (Gate.asFn '' {N | defeated t r N}) → defeated t r M
  step {p : Ports} {t t' r : ℝ} {M : Gate p qbar} (H P : Emb qbar → ℝ)
      (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
      (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
      (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
      (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
      (hstep : ∀ v : Emb qbar, 0 < P v →
        ∃ N : Gate p _, defeated t' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    defeated t r M

structure Defender (s : Target) extends Game s.L (s.R ^ 100) where
  terminal {K : Type} [Field K] [CharZero K] {p : Ports} {M : Gate p K} {t r : ℝ} :
    t ≤ 1 → r ≤ s.rankBudget → Seam s M → defeated t r M
  good {M : Gate s.ports ℂ} :
    defeated 0 0 M → MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ) → False

class SensorPrinciple : Prop where
  defender (s : Target) : s.Valid → Nonempty (Defender s)

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

theorem increase_ineq (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost')
    {H : Emb qbar → ℝ} (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) :
    cost * (L + mean qbar H) ≤ cost' * (L' + mean qbar H) :=
  mul_le_mul hc' (add_le_add_left hL' _) (add_nonneg hL (Emb.mean_nonneg hH hH₀)) (hc.trans hc')

def increase (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost') :
    Game L' cost' where
  defeated := G.defeated
  mono := G.mono
  restrict := G.restrict
  addRank := G.addRank
  map_iff := G.map_iff
  of_mem_zcl := G.of_mem_zcl
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀
      ((increase_ineq hL hL' hc hc' hH hH₀).trans hcost)
      hheight hstep

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

theorem isClosed_defeated [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsClosed {M : Gate p K | G.defeated t r M} := by
  have hc : Continuous (Gate.asFn : Gate p K → _) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  convert (isClosed_zcl (Gate.asFn '' {M : Gate p K | G.defeated t r M})).preimage hc using 1
  ext M
  exact ⟨fun h => subset_zcl _ ⟨M,h,rfl⟩, G.of_mem_zcl⟩

section
variable {G}

theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

theorem defeated.map (h : G.defeated t r M) (φ : K →+* K') :
    G.defeated (p := p) t r (M.map φ) :=
  (G.map_iff φ).mpr h

theorem defeated.add_rank (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.addRank (h.mono le_rfl hr) hx

theorem defeated.near {F : Type} [NormedField F] [CharZero F] {a : ℝ}
    {A B : Gate p F} (h : G.defeated t r' B) (he : Near d a A B) (hr : r + d ≤ r') :
    ∃ C : Gate p F, G.defeated t r C ∧ MatSmall a (A - C) := by
  rcases he with ⟨Y,hY,hS⟩
  exact ⟨_, h.add_rank hY hr, by rwa [← sub_sub]⟩

end

variable {σ : Type}
open MvPolynomial

theorem defeated_eval_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x))) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_grid A.asFn s hs ?_ y
  exact fun x hx => ⟨_,h x hx,rfl⟩

theorem defeated_eval₂_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x)))
    (φ : K →+* K') (y : σ → K') :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_map_grid φ A.asFn s hs ?_ y
  exact fun x hx => ⟨_,(h x hx).map φ,rfl⟩

theorem step_poly (A : Gate p (MvPolynomial σ qbar)) (H P : Emb qbar → ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
    (hheight : ∀ (v : Emb qbar) (x), (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : ∀ (v : Emb qbar), 0 < P v → ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p _, G.defeated t' r N ∧
         MatSmall (-P v) (A.map (eval₂Hom v.cHom x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.defeated_eval₂_of_grid A (fun _ => {u | IsOfFinOrder u}) (fun _ => infinite_roots qbar)
  intro x hx
  have he (v : Emb qbar) : (A.map (eval x)).map v.cHom =
      A.map (eval₂Hom v.cHom (v.cHom ∘ x)) :=
    Matrix.ext fun i j => (map_eval v.cHom x (A i j)).trans (eval_map _ _ _)
  have hn (v : Emb qbar) (i : σ) : ‖(v.cHom ∘ x) i‖ ≤ 1 :=
    le_of_eq (v.cHom.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one
  refine G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost (fun v => ?_) (fun v hv => ?_)
  · rw [he]; exact hheight v _ (hn v)
  · rw [he]; exact hstep v hv _ (hn v)

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

-- Compiler.Spec
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

abbrev lost (G : Game l cost) (t r : ℝ) (M : Matrix (C × B) (A × W) K) : Prop :=
  G.defeated (p := ⟨A,W,C,B⟩) t r M

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

theorem warp (h : G.lost t r M) (L : Matrix C' C K) (R : Matrix A A' K) :
    G.lost t r (Compiler.warp L R M) := by
  classical
  rw [Compiler.warp_eq_kron]
  exact transform h _ _ _ _

theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]

theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr

theorem map (h : G.lost t r M) {K' : Type} [Field K'] [CharZero K']
    (φ : K →+* K') : G.lost t r (M.map φ) :=
  defeated.map h φ

theorem add_rank (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.add_rank h hx hr

theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr

end lost
end Tensor.Sensor.Game

namespace Compiler

open MumfordTate.L (layout)

structure Strategy (s : Setup) extends Game s.L s.cost where
  terminal {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ}
    {E : Expansion W (Y' × M') (Y × M)} {t r : ℝ} :
    s.Terminal E → t ≤ 1 → r ≤ s.budget →
      toGame.lost t r (layout E.mat)
  good {S Y M Y' M' : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {q r : ℝ} :
    s.Demonstration A q →
      Near r (-s.threshold q) N (layout A) →
        ¬ toGame.lost 0 r N

class Principle : Prop where
  strategy (s : Setup) : s.Valid → Nonempty (Strategy s)

theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
    {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
    (h : Expands W K A)
    (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
    (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
    (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
    (hc : Samples.Covered d g W) (hd : d ≤ s.b)
    (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
    (ht : t ≤ 1) (hr : r ≤ s.budget) :
    G.lost t r (layout A) := by
  obtain ⟨E, rfl, rfl⟩ := h.expansion
  exact G.terminal ⟨hs, hy, hy', ⟨n, hn, hk⟩, ha, ⟨d, hd, g, hg, hc⟩⟩ ht hr

def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose

theorem Expands.transpose {S D V U : Type} {W : S → D → ℂ}
    {A : Matrix (S × V) (S × U) ℂ} {K : Kernel D V U}
    (h : Expands W K A) : Expands W K.transpose A.transpose := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun t => (a t).transpose, fun t i j n => (ha t j i n).symm, fun i j u v => ?_⟩
  change A (j,v) (i,u) = ∑ t, a t j i * MvPolynomial.eval (W i) (K.ker t v u)
  rw [he]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : a t j i = 0
  · simp only [e, zero_mul]
  · rw [ha t j i e]

theorem Kernel.LowDeg.transpose {D V U : Type} {K : Kernel D V U} {n : ℕ}
    (h : K.LowDeg n) : K.transpose.LowDeg n :=
  fun t u v => h t v u

@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl

end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

-- Compiler.Slots.Spec
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Slots

open Tensor.Sensor MatrixApprox
open MumfordTate.L (layout)
open Fintype (card)

structure Scale where
  a : ℝ
  A : ℝ
  k : ℕ
  m : ℝ
  N : ℕ

namespace Scale

variable (p : Scale)

structure Valid (b h s : ℕ) : Prop where
  base_pos : 0 < b
  slot_pos : 0 < s
  base : (b : ℝ) ≤ p.a
  state : (h : ℝ) ≤ p.a
  slots : (s : ℝ) ≤ p.a
  plenty : 100 ≤ p.a
  allowance : Real.exp (p.a ^ 1000) ≤ p.A
  size : Real.exp (p.a ^ 1000) ≤ p.k
  length : (p.k : ℝ)^((b+h)*s+4) ≤ p.m
  idle_pos : 0 < p.N
  idle : (p.N : ℝ) ≤ Real.exp (p.a * p.m)

def mass (b h : ℕ) (z : ℝ) : ℝ :=
  z * (p.k : ℝ) ^ (b + 2*h)

def rank (b h : ℕ) (z : ℝ) : ℝ := p.mass b h z / p.A ^ 2

def cap (b s : ℕ) : ℝ :=
  p.a * p.N * (p.k : ℝ) ^ (b*s)

def fee (b h s : ℕ) : ℝ :=
  p.N * (p.k : ℝ) ^ (2*(b+h)*s) / p.A

def target : ℝ := p.A ^ 2 * p.m

def prec (v P : ℝ) : ℝ := P + p.A * (p.m + v)

abbrev Arena := Game (p.A * p.m) p.A

structure Fits (b h : ℕ) (Y M Y' M' : Type)
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] : Prop where
  state : (card Y : ℝ) ≤ p.a * (p.k : ℝ)^h
  state' : (card Y' : ℝ) ≤ p.a * (p.k : ℝ)^h
  mem : (card M : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)
  mem' : (card M' : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)

structure Chart (B H Y M Y' M' : Type) where
  y : Y → H →₀ ℕ
  x : M → B ⊕ H →₀ ℕ
  y' : Y' → H →₀ ℕ
  x' : M' → B ⊕ H →₀ ℕ
  state : Spans (p.k - 1) y
  memory : Spans (p.k - 1) x
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ BoundedDeg d y' ∧ BoundedDeg d x'

section

variable {B H Z Y M Y' M' A C : Type}
  [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
  [Fintype A] [Fintype C]

def Ready (e : p.Chart B H Y M Y' M') (pick : Z → (B → ℂ) → Prop)
    (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix (Z × Y') C ℂ) (R : Matrix A (Z × Y) ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Near (p.rank (card B) (card H) (card Z)) (-p.target)
      (warp L R T) (layout U) ∧
    MatSmall (p.a * p.m) (layout U) ∧
    ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w

structure Cheap (K : Kernel B (Y' × M') (Y × M)) : Prop where
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ K.LowDeg d
  alphabet : ∃ q : ℝ, (K.size : ℝ) ≤ Real.exp q ∧ 0 ≤ q ∧ q ^ 8 ≤ Real.log p.k

def Ends (h : ℕ) (P : ℝ) (K : Kernel B (Y' × M') (Y × M))
    (w : Z → B → ℂ) (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix C (Z × Y') ℂ) (R : Matrix (Z × Y) A ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Expands w K U ∧
    Near (p.rank (card B) h (card Z)) (-P)
      T (warp L R (layout U))

def Input (b h : ℕ) (z : ℝ) (A M : Type) [Fintype A] [Fintype M] : Prop :=
  (card (A × M) : ℝ) ≤ p.a ^ 2 * p.mass b h z

end

def Rich {Z D : Type} [Fintype D] (pick : Z → (D → ℂ) → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (f : I × J → Z) (w : I → J → D → ℂ),
    p.N ≤ card I ∧ Function.Injective f ∧
    (∀ i j, pick (f (i,j)) (w i j)) ∧
    (∀ i, Samples.Resolves (p.k - 1) p.m (w i)) ∧
    (∀ i j d, ‖w i j d‖ ≤ Real.exp (p.m / p.k))

end Scale

def CloseFrom {F : Type} [NormedField F] {A M C M' A' C' : Type}
    [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
    (r h : ℝ) (T : Matrix (C × M') (A × M) F)
    (U : Matrix (C' × M') (A' × M) F) : Prop :=
  ∃ L R, Near r h T (warp L R U)

def Falters {l cost : ℝ} (g : Game l cost) {F : Type} [NormedField F] [CharZero F]
    {A M C M' : Type} [Fintype A] [Fintype M] [Fintype C] [Fintype M']
    (t r P : ℝ) (T : Matrix (C × M') (A × M) F) : Prop :=
  ∃ D, g.lost t r D ∧ MatSmall (-P) (T - D)

def picks {X B S : Type} {Z : S → Type}
    (pick : X → ∀ i, Z i → (B → ℂ) → Prop) (z : X × (∀ i, Z i)) (w : B × S → ℂ) :
    Prop :=
  ∀ i, pick z.1 i (z.2 i) (fun b => w (b,i))

def points {X B S : Type} {Z : S → Type}
    (w : X → ∀ i, Z i → B → ℂ) (z : X × (∀ i, Z i)) (bs : B × S) : ℂ :=
  w z.1 bs.2 (z.2 bs.2) bs.1

structure Single (p : Scale) (B H : Type) [Fintype B] [Fintype H]
    (g : p.Arena) : Prop where
  good {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → Z → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (ready : ∀ x, p.Ready e (pick x) (T x))
      (rich : p.Rich (fun z : X × Z => pick z.1 z.2)) :
      ¬ g.lost 0 (p.fee (card B) (card H) 1) (stack T)
  terminal {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {P : ℝ}
      {K : Kernel B (Y' × M') (Y × M)}
      {w : X → Z → B → ℂ}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (cheap : p.Cheap K)
      (ends : ∀ x, p.Ends (card H) P K (w x) (T x))
      (thin : Samples.Thin p.a p.k (fun z : X × Z => w z.1 z.2)) :
      Falters g 1 (4 * p.fee (card B) (card H) 1) P (stack T)

structure Multi (p : Scale) (B H S : Type)
    [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] (g : p.Arena) :
    Prop where
  good {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → ∀ i, Z i → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (ready : ∀ x i, p.Ready e (pick x i) (T x i))
      (rich : p.Rich (picks pick)) :
      ¬ g.lost 0 (p.fee (card B) (card H) (card S)) (mount T)
  terminal {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {v P : ℝ}
      {K : S → Kernel B (Y' × M') (Y × M)}
      {w : X → ∀ i, Z i → B → ℂ}
      (hv : 0 ≤ v) (hP : 0 ≤ P)
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (card (Z i)) (A i) M)
      (cheap : ∀ i, p.Cheap (K i))
      (ends : ∀ x i, p.Ends (card H) (p.prec v P) (K i) (w x i) (T x i))
      (small : ∀ x i, MatSmall v (T x i))
      (thin : Samples.Thin p.a p.k (points w)) :
      Falters g 1 (4 * p.fee (card B) (card H) (card S)) P (mount T)
  bridge {F : Type} [NormedField F] [CharZero F]
      {X M M' : Type} {A C A' C' : S → Type}
      [Fintype X] [DecidableEq X]
      [Fintype M] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      [∀ i, Fintype (A' i)] [∀ i, Fintype (C' i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) F}
      {U : X → ∀ i, Matrix (C' i × M') (A' i × M) F}
      {z : S → ℝ} {v P ρ t r r' : ℝ}
      (hv : 0 ≤ v) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i)
      (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (z i) (A i) M)
      (small : ∀ x i, MatSmall v (T x i))
      (localStep : ∀ x i, CloseFrom (ρ * p.rank (card B) (card H) (z i))
        (-p.prec v P) (T x i) (U x i))
      (cost : r + ρ * p.fee (card B) (card H) (card S) ≤ r')
      (loss : g.lost t r' (mount U)) :
      Falters g t r P (mount T)

class PackingPrinciple : Prop where
  single (p : Scale) (B H : Type) [Fintype B] [Fintype H] :
    p.Valid (card B) (card H) 1 → ∃ g, Single p B H g
  multi (p : Scale) (B H S : Type)
      [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] :
    p.Valid (card B) (card H) (card S) → ∃ g, Multi p B H S g

end Slots

end OAI.NumberTheory.Transcendence.Compiler
end
end
end
