import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P001
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Defs
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Layout
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Matrix
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P054
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P002
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P057
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P003
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Tensor.Sensor.GateAPI
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

namespace Restr
open Matrix

variable {α β K : Type} {p q : Ports}

def Sparse [Zero K] (d : ℕ) (A : Matrix α β K) : Prop :=
  ∃ s : Finset (α × β), s.card ≤ d ∧ ∀ i j, (i, j) ∉ s → A i j = 0

theorem Sparse.map [Zero K] {L : Type} [Zero L] {d : ℕ} {A : Matrix α β K}
    (h : Sparse d A) {f : K → L} (hf : f 0 = 0) : Sparse d (A.map f) :=
  let ⟨s, hs, h⟩ := h
  ⟨s, hs, fun i j hij => by rw [Matrix.map_apply, h i j hij, hf]⟩

structure AllSparse [Zero K] (d : ℕ) (g : Restr p q K) : Prop where
  a : Sparse d g.a
  w : Sparse d g.w
  c : Sparse d g.c
  b : Sparse d g.b

section

variable [Field K]

theorem exists_sparse [Fintype α] [Fintype β] (F : Matrix α β K → Gate q K)
    (hadd : ∀ x y, F (x+y) = F x + F y)
    (hs : ∀ (c : K) x, F (c • x) = c • F x)
    (A : Matrix α β K) :
    ∃ B, F B = F A ∧ Sparse (Fintype.card q.Index) B := by
  classical
  let f : Matrix α β K →ₗ[K] Gate q K := ⟨⟨F, hadd⟩, hs⟩
  let e (i : α × β) := Matrix.single i.1 i.2 (A i.1 i.2)
  have he : ∑ i, e i = A := by
    rw [Fintype.sum_prod_type]
    exact (matrix_eq_sum_single A).symm
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' K (f ∘ e)
  let := Fintype.ofInjective a ha
  have h : f A ∈ Submodule.span K (Set.range ((f ∘ e) ∘ a)) := by
    rw [hspan, ← he, map_sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨∑ i, c i • e (a i), ?_, Finset.univ.image a, ?_, ?_⟩
  · change f _ = f A
    simp only [map_sum, map_smul]
    exact hc
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    simpa [Gate, Module.finrank_matrix, Ports.Index] using hli.fintype_card_le_finrank
  · intro i j hij
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Matrix.smul_apply]
    suffices e (a k) i j = 0 by rw [this, smul_zero]
    unfold e
    rw [Matrix.single_apply, ite_eq_right]
    exact fun h => hij (Finset.mem_image.mpr ⟨k, hk, Prod.ext h.1 h.2⟩)

theorem exists_allSparse (g : Restr p q K) (M : Gate p K) :
    ∃ k : Restr p q K, k.act M = g.act M ∧ AllSparse (Fintype.card q.Index) k := by
  obtain ⟨a, w, c, b⟩ := g
  have ha := exists_sparse (q := q) (fun z => act ⟨z, w, c, b⟩ M)
  obtain ⟨a', ea, sa⟩ := ha (by simp [act, kronecker, add_kronecker, Matrix.mul_add])
    (by simp [act, kronecker, smul_kronecker]) a
  have hw := exists_sparse (q := q) (fun z => act ⟨a', z, c, b⟩ M)
  obtain ⟨w', ew, sw⟩ := hw (by simp [act, kronecker, kronecker_add, Matrix.mul_add])
    (by simp [act, kronecker, kronecker_smul]) w
  have hc := exists_sparse (q := q) (fun z => act ⟨a', w', z, b⟩ M)
  obtain ⟨c', ec, sc⟩ := hc (by simp [act, kronecker, add_kronecker, Matrix.add_mul])
    (by simp [act, kronecker, smul_kronecker]) c
  have hb := exists_sparse (q := q) (fun z => act ⟨a', w', c', z⟩ M)
  obtain ⟨b', eb, sb⟩ := hb (by simp [act, kronecker, kronecker_add, Matrix.add_mul])
    (by simp [act, kronecker, kronecker_smul]) b
  exact ⟨⟨a', w', c', b'⟩, eb.trans (ec.trans (ew.trans ea)), sa, sw, sc, sb⟩

end

variable {γ δ : Type} {d d' : ℕ} {A : Matrix α β K}

theorem Sparse.transpose [Zero K] (h : Sparse d A) : Sparse d Aᵀ := by
  classical
  rcases h with ⟨s, hs, h⟩
  refine ⟨s.image Prod.swap, Finset.card_image_le.trans hs, fun i j hij =>
    h j i fun hji => hij ?_⟩
  exact Finset.mem_image.mpr ⟨_, hji, rfl⟩

theorem Sparse.kronecker [Semiring K] (h : Sparse d A)
    {B : Matrix γ δ K} (h' : Sparse d' B) :
    Sparse (d*d') (A.kronecker B) := by
  classical
  rcases h with ⟨s, hs, h⟩
  rcases h' with ⟨s', hs', h'⟩
  refine ⟨(s ×ˢ s').image fun z =>
    ((z.1.1, z.2.1), (z.1.2, z.2.2)), Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul hs hs'
  rintro ⟨i, k⟩ ⟨j, l⟩ hij
  change A i j * B k l = 0
  by_cases ha : (i, j) ∈ s
  · refine mul_eq_zero_of_right _ (h' k l fun hb => hij ?_)
    exact Finset.mem_image.mpr ⟨((i, j), (k, l)), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · rw [h i j ha, zero_mul]

theorem Sparse.exists_rows [Zero K] (h : Sparse d A) :
    ∃ s : Finset α, s.card ≤ d ∧ ∀ i ∉ s, ∀ j, A i j = 0 := by
  classical
  rcases h with ⟨s, hs, h⟩
  exact ⟨s.image Prod.fst, Finset.card_image_le.trans hs,
    fun i hi j => h i j fun hij => hi (Finset.mem_image.mpr ⟨_, hij, rfl⟩)⟩

end Restr

open MatrixApprox
variable {p q r : Ports} {K L : Type} {s : Target}

namespace Restr

def map (g : Restr p q K) (f : K → L) : Restr p q L :=
  ⟨g.a.map f, g.w.map f, g.c.map f, g.b.map f⟩

theorem AllSparse.map [Zero K] [Zero L] {d : ℕ} {g : Restr p q K}
    (h : AllSparse d g) {f : K → L} (hf : f 0 = 0) : AllSparse d (g.map f) :=
  ⟨h.a.map hf, h.w.map hf, h.c.map hf, h.b.map hf⟩

open Classical in
noncomputable def id (p : Ports) (K : Type) [Zero K] [One K] : Restr p p K :=
  ⟨1, 1, 1, 1⟩

section
variable [Semiring K]

@[simp]
theorem id_act (M : Gate p K) : (id p K).act M = M := by
  classical
  simp [id, act, Matrix.kronecker]

def comp (g : Restr q r K) (h : Restr p q K) : Restr p r K :=
  ⟨h.a * g.a, h.w * g.w, g.c * h.c, g.b * h.b⟩

@[simp]
theorem act_zero (g : Restr p q K) : g.act 0 = 0 := by simp [act]

theorem act_add (g : Restr p q K) (M N : Gate p K) :
    g.act (M+N) = g.act M + g.act N := by
  simp [act, Matrix.mul_add, Matrix.add_mul]

theorem act_sum {ι : Type*} (g : Restr p q K) (s : Finset ι) (M : ι → Gate p K) :
    g.act (∑ i ∈ s, M i) = ∑ i ∈ s, g.act (M i) := by
  simp [act, Matrix.mul_sum, Matrix.sum_mul]

theorem act_map [Semiring L] (g : Restr p q K) (M : Gate p K) (f : K →+* L) :
    (g.act M).map f = (g.map f).act (M.map f) := by
  ext
  simp [act, map, Matrix.mul_apply]

end

theorem act_sub [Ring K] (g : Restr p q K) (M N : Gate p K) :
    g.act (M-N) = g.act M - g.act N := by simp [act, Matrix.mul_sub, Matrix.sub_mul]

theorem act_lowRank [Field K] (g : Restr p q K) {M : Gate p K} {d : ℝ} (h : LowRank d M) :
    LowRank d (g.act M) :=
  (h.mul_left _).mul_right _

theorem comp_act [CommSemiring K] (g : Restr q r K) (h : Restr p q K) (M : Gate p K) :
    (g.comp h).act M = g.act (h.act M) := by
  simp [act, comp, Matrix.kronecker, Matrix.mul_kronecker_mul, Matrix.mul_assoc]

theorem act_smul [CommSemiring K] (g : Restr p q K) (c : K) (M : Gate p K) :
    g.act (c • M) = c • g.act M := by simp [act]

end Restr

structure CellData (p : Ports) (u : CellShape) (K : Type) where
  a : p.A → u.P → u.U → K
  c : p.C → u.P → u.U → K
  d : u.P → u.P → u.V → K
  e : p.B → p.W → u.U → u.U → u.V → K

variable {u : CellShape}

namespace CellData

def map (d : CellData p u K) (f : K → L) : CellData p u L where
  a a i x := f (d.a a i x)
  c c j y := f (d.c c j y)
  d i j v := f (d.d i j v)
  e b w x y v := f (d.e b w x y v)

def term [Mul K] (d : CellData p u K) (i j : u.P) (x y : u.U) (v : u.V) :
    Gate p K :=
  Matrix.of fun (c, b) (a, w) => d.a a i x * d.c c j y * d.d i j v * d.e b w x y v

def matrix [Semiring K] (d : CellData p u K) : Gate p K :=
  ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.term i j x y v

theorem matrix_apply [Semiring K] (d : CellData p u K) (c b a w) :
    d.matrix (c, b) (a, w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, d.a a i x * d.c c j y * d.d i j v * d.e b w x y v := by
  simp only [matrix, Matrix.sum_apply, term, Matrix.of_apply]

theorem matrix_cell [Semiring K] (d : CellData p u K) : IsCell u d.matrix :=
  ⟨_, _, _, _, d.matrix_apply⟩

theorem matrix_map [Semiring K] [Semiring L] (d : CellData p u K) (f : K →+* L) :
    d.matrix.map f = (d.map f).matrix := by
  apply Matrix.ext
  rintro ⟨c, b⟩ ⟨a, w⟩
  simp [matrix_apply, map]

variable [CommSemiring K]

def restrict (d : CellData p u K) (g : Restr p q K) : CellData q u K where
  a a i x := ∑ t, g.a t a * d.a t i x
  c c j y := ∑ t, g.c c t * d.c t j y
  d := d.d
  e b w x y v := ∑ t, ∑ k, g.w t w * g.b b k * d.e k t x y v

theorem term_restrict (d : CellData p u K) (g : Restr p q K) (i j x y v) :
    g.act (d.term i j x y v) = (d.restrict g).term i j x y v := by
  apply Matrix.ext
  rintro ⟨c, b⟩ ⟨a, w⟩
  simp only [Restr.act, term, restrict, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.of_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

theorem matrix_restrict (d : CellData p u K) (g : Restr p q K) :
    g.act d.matrix = (d.restrict g).matrix := by
  simp only [matrix, Restr.act_sum, term_restrict]

end CellData

theorem IsCell.exists_data [Semiring K] {M : Gate p K} (h : IsCell u M) :
    ∃ d : CellData p u K, M = d.matrix := by
  obtain ⟨a, c, d, e, h⟩ := h
  refine ⟨⟨a, c, d, e⟩, Matrix.ext ?_⟩
  rintro ⟨_, _⟩ ⟨_, _⟩
  rw [CellData.matrix_apply, h]

theorem IsCell.act [CommSemiring K] {M : Gate p K} (h : IsCell u M) (g : Restr p q K) :
    IsCell u (g.act M) := by
  obtain ⟨d, rfl⟩ := h.exists_data
  rw [CellData.matrix_restrict]
  exact CellData.matrix_cell _

theorem IsCell.map [Semiring K] [Semiring L] {M : Gate p K} (h : IsCell u M) (f : K →+* L) :
    IsCell (p := p) u (M.map f) := by
  obtain ⟨d, rfl⟩ := h.exists_data
  rw [CellData.matrix_map]
  exact CellData.matrix_cell _

theorem Seam.act [CommSemiring K] {M : Gate p K} (h : Seam s M) (g : Restr p q K) :
    Seam s (g.act M) := by
  obtain ⟨ι, inst, u, N, hu, hN, rfl⟩ := h
  exact ⟨ι, inst, u, _, hu, fun i => (hN i).act g, g.act_sum _ N⟩

theorem Seam.map [Semiring K] [Semiring L] {M : Gate p K} (h : Seam s M) (f : K →+* L) :
    Seam (p := p) s (M.map f) := by
  obtain ⟨ι, inst, u, N, hu, hN, rfl⟩ := h
  refine ⟨ι, inst, u, _, hu, fun i => (hN i).map f, ?_⟩
  ext; simp [Matrix.sum_apply]

namespace Target

structure Admissible (t : Target) : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L

theorem Valid.admissible (h : s.Valid) : s.Admissible :=
  { h with }

variable (s) in
theorem map_ideal [Semiring K] [Semiring L] (f : K →+* L) :
    (s.ideal K).map f = s.ideal L := by
  classical
  ext
  simp [ideal, apply_ite f]

variable (s)

theorem bits_I : bits s.I = s.bitI := bits_eq _
theorem bitI_nonneg : 0 ≤ s.bitI := s.bits_I ▸ bits_nonneg _

theorem bits_X : bits s.X = s.bitX := bits_eq _
theorem bitX_nonneg : 0 ≤ s.bitX := s.bits_X ▸ bits_nonneg _

theorem bits_Y : bits s.Y = s.bitY := bits_eq _
theorem bitY_nonneg : 0 ≤ s.bitY := s.bits_Y ▸ bits_nonneg _

theorem bits_Z : bits s.Z = s.bitZ := bits_eq _
theorem bitZ_nonneg : 0 ≤ s.bitZ := s.bits_Z ▸ bits_nonneg _

theorem bits_W_le : bits s.ports.W ≤ s.M := by
  cases isEmpty_or_nonempty s.X <;> cases isEmpty_or_nonempty s.Y
  all_goals try rw [bits_subsingleton]; exact add_nonneg s.bitX_nonneg s.bitY_nonneg
  simpa [ports, s.bits_X, s.bits_Y, M] using (bits_prod s.X s.Y).le

theorem M_nonneg : 0 ≤ s.M := add_nonneg s.bitX_nonneg s.bitY_nonneg
theorem M_le_N : s.M ≤ s.N := le_add_of_nonneg_left s.bitI_nonneg

namespace Admissible
variable {s} (h : s.Admissible)
include h

theorem z : Nonempty s.Z :=
  h.read.elim fun x => ⟨s.add x x⟩

theorem R_ge : 10 ≤ s.R := h.slack.trans h.slack_le
theorem R_pos : 0 < s.R := lt_of_lt_of_le (by norm_num) h.R_ge
theorem L_ge : 10 ≤ s.L := h.R_ge.trans h.excess_le
theorem L_pos : 0 < s.L := lt_of_lt_of_le (by norm_num) h.L_ge
theorem C_le_L : s.C ≤ s.L := h.slack_le.trans h.excess_le
theorem M_le_L : s.M ≤ s.L := s.M_le_N.trans h.state

theorem index : Nonempty s.ports.Index := by
  have := h.idle
  have := h.read
  have := h.swap
  have := h.z
  infer_instance

theorem bit_W : bits s.ports.W = s.M := by
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_X, s.bits_Y, M]

theorem bit_A : bits s.ports.A = s.N := by
  have := h.idle
  have := h.read
  have := h.swap
  simp [bits_prod, s.bits_I, s.bits_X, s.bits_Y, M, N]

theorem bit_C : bits s.ports.C = s.N := h.bit_A

theorem bit_B : bits s.ports.B ≤ s.M + s.C := by
  have := h.z
  have := h.swap
  simp only [bits_prod, s.bits_Z, s.bits_Y, M]
  linarith [h.expansion]

theorem card_columns :
    (Fintype.card (s.ports.A × s.ports.W) : ℝ) ≤ (2:ℝ) ^ (2*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  rw [← bits_le_iff, bits_prod, h.bit_A, h.bit_W]
  linarith [h.state, h.M_le_L]

theorem card_index :
    (Fintype.card s.ports.Index : ℝ) ≤ (2:ℝ) ^ (5*s.L) := by
  have := h.idle
  have := h.read
  have := h.swap
  have := h.z
  rw [← bits_le_iff]
  unfold Ports.Index
  rw [bits_prod, bits_prod, bits_prod s.ports.A s.ports.W, h.bit_C, h.bit_W]
  linarith [h.state, h.M_le_L, h.C_le_L, h.bit_B]

theorem cells_le : s.ν + 2*s.τ ≤ s.bitX + 2*s.bitY := by
  have hpos : 0 < s.bitX + 2*s.bitY - s.ν - 2*s.τ :=
    pos_of_mul_pos_right ((by linarith [h.slack] : 0 < 1000*s.C).trans_le h.gap) h.slope_pos.le
  linarith

theorem R_large : 5000 ≤ s.R := by
  calc
    5000 ≤ 1000*s.C / 2 := by linarith [h.slack]
    _ ≤ s.γ * (s.bitX + 2*s.bitY - s.ν - 2*s.τ) / 2 := by linarith [h.gap]
    _ ≤ s.γ * s.M := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by
        unfold M; linarith [s.bitX_nonneg, h.cells, h.slants]) h.slope_pos.le
    _ ≤ _ := h.excess

end Admissible
end Target

open OAI.NumberTheory.Transcendence.Tensor.Dual in

def Core (s : Target) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ f : (Fin n → s.ports.Index) → ℤ,
    (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (s.R ^ 20 * s.L * n)) ∧
    splitDot f 0 (s.ideal ℤ).asFn (s.ideal ℤ).asFn ≠ 0 ∧
    ∀ {K : Type} [Field K] [CharZero K] (M X B : Gate s.ports K),
      Seam s M → LowRank s.rankBudget X →
        PairVanishes f (1 / s.R ^ 5) (Gate.asFn (M + X)) B.asFn

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

-- Tensor.Sensor.Principle
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

theorem SensorPrinciple.assemblyStep [SensorStrong] : SensorPrinciple :=
  ⟨fun s h => SensorStrong.defender s h.admissible⟩

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end

-- Tensor.Sensor.RawPrice
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor.Target

open MatrixApprox

variable (t : Target)

def baseline : ℝ := 2 * t.N + 2 * (1 + t.γ) * t.M

def benchmark : ℝ :=
  t.baseline + t.γ * (t.bitX + 2 * t.bitY) - 4 * t.C

def ht : ℝ := √(2 * t.γ + t.γ^2)
def siteA : Plane := !₂[-1, 0]
def siteC : Plane := !₂[1, 0]
def siteB : Plane := !₂[0, t.ht]
def siteW : Plane := !₂[-2, 3 * t.ht]
def mid : Plane := !₂[0, 0]
def quarter : Plane := !₂[-1/2, 0]

private theorem coords (x y z w : ℝ) :
    dist (!₂[x, y] : Plane) !₂[z, w] ^ 2 = (x-z)^2 + (y-w)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem distAC : dist siteA siteC = 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, siteC, coords]; norm_num

theorem distMA : dist mid siteA = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteA, coords]; norm_num

theorem distMC : dist mid siteC = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), mid, siteC, coords]; norm_num

theorem distAQ : dist siteA quarter = 1/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteA, quarter, coords]; norm_num

theorem distCQ : dist siteC quarter = 3/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by norm_num), siteC, quarter, coords]; norm_num

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem ht_sq : t.ht ^ 2 = 2 * t.γ + t.γ ^ 2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (by norm_num) h.slope_pos.le) (sq_nonneg _))

theorem distBA : dist t.siteB siteA = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteA, coords]
  linear_combination h.ht_sq

theorem distBC : dist t.siteB siteC = 1 + t.γ := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteB, siteC, coords]
  linear_combination h.ht_sq

theorem distWB : dist t.siteW t.siteB = 2 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteB, coords]
  linear_combination 4 * h.ht_sq

theorem distWC : dist t.siteW siteC = 3 * (1 + t.γ) := by
  have := h.slope_pos
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), siteW, siteC, coords]
  linear_combination 9 * h.ht_sq

theorem distMB : dist mid t.siteB ≤ 2 * √t.γ := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt h.slope_pos.le,
    mid, siteB, coords]
  linarith [h.ht_sq, mul_le_mul_of_nonneg_left h.slope h.slope_pos.le, h.slope_pos]

theorem distBQ : dist t.siteB quarter ≤ 1/2 + 2*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteB, quarter, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem distWA : dist t.siteW siteA ≤ 1 + 9*t.γ := by
  have := h.slope_pos
  rw [← sq_le_sq₀ dist_nonneg (by positivity), siteW, siteA, coords]
  linarith [h.ht_sq, sq_nonneg t.γ]

theorem perimACB : perim3 siteA siteC t.siteB = 2 + t.γ := by
  rw [perim3, distAC, h.distBA, dist_comm, h.distBC]
  ring

theorem perimWCB : perim3 t.siteW siteC t.siteB = 3 * (1 + t.γ) := by
  rw [perim3, h.distWC, dist_comm, h.distBC, dist_comm, h.distWB]
  ring

theorem width3 : Width ({siteA, siteC, t.siteB} : Set Plane) (2 + t.γ) :=
  h.perimACB ▸ width_triangle _ _ _

theorem width4 : Width ({t.siteW, siteA, siteC, t.siteB} : Set Plane) 100 := by
  refine (width_quad _ _ _ _).mono ?_
  rw [distAC, dist_comm siteC, h.distBC, dist_comm t.siteB, h.distWB]
  linarith [h.distWA, h.slope]

theorem le_benchmark :
    t.baseline + t.γ * (t.ν + 2 * t.τ) + 996 * t.C ≤ t.benchmark := by
  unfold benchmark
  linarith [h.gap]

theorem baseline_le : t.baseline + 1000 ≤ t.benchmark := by
  refine le_trans ?_ h.le_benchmark
  linarith [h.slack, mul_nonneg h.slope_pos.le
    (add_nonneg h.cells (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.slants))]

end Admissible

def rawAt (w : Plane) : Layout Plane t.ports.Index :=
  ((Layout.atom siteC _).prod (Layout.atom t.siteB _)).prod
    ((Layout.atom siteA _).prod (Layout.atom w _))

abbrev raw := t.rawAt t.siteW
abbrev merged := t.rawAt t.siteB

theorem rawAt_supp (w) :
    (t.rawAt w).supp ⊆ {w, siteA, siteC, t.siteB} := by
  rintro s ⟨x,y,h⟩
  by_contra e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
  exact h (by simp [rawAt, e.1, e.2.1, e.2.2.1, e.2.2.2])

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem width_raw : Width t.raw.supp 100 :=
  h.width4.subset (t.rawAt_supp _)

theorem width_merged : Width t.merged.supp (2 + t.γ) :=
  h.width3.subset <| (t.rawAt_supp _).trans (by simp)

theorem send_memory {T : t.ports.Index → ℂ} {p : ℝ} (hT : TP t.merged T p) :
    TP t.raw T (p + 2 * (1 + t.γ) * t.M) := by
  have hl : (t.raw.prod (Layout.atom t.siteB t.ports.W)).Local t.merged
      (fun x => (x.1.1, x.1.2.1, x.2)) :=
    fun _ _ _ e => ⟨e.1.1, e.1.2.1, e.2⟩
  have ha : t.raw.At t.siteW (fun x => x.2.2) :=
    fun _ _ e => e.2.2 rfl
  rw [← h.bit_W, ← h.distWB]
  exact (hT.pull hl).send ha

end Admissible

theorem tp_factor {I : Type} [Fintype I] (F : Matrix (t.ports.C × t.ports.B) I ℂ)
    (G : Matrix I (t.ports.A × t.ports.W) ℂ) :
    TP t.raw (Gate.asFn (F * G))
      (dist siteC quarter * bits t.ports.C + dist t.siteB quarter * bits t.ports.B +
        dist siteA quarter * bits I + dist t.siteW siteA * bits t.ports.W) := by
  let L := t.raw.prod (Layout.atom siteA I)
  have hc : L.At siteC (fun x => x.1.1.1) := fun _ _ e => e.1.1.1 rfl
  have hb : L.At t.siteB (fun x => x.1.1.2) := fun _ _ e => e.1.1.2 rfl
  have ha : L.At siteA (fun x => x.1.2.1) := fun _ _ e => e.1.2.1 rfl
  have hw : L.At t.siteW (fun x => x.1.2.2) := fun _ _ e => e.1.2.2 rfl
  have hi : L.At siteA Prod.snd := fun _ _ e => e.2 rfl
  have f := (((hc.band_send quarter).prod (hb.band_send _)).prod
    (hi.band_send _)).tp fun p => F p.1 p.2
  have g := (hi.band.prod (ha.band.prod (hw.band_send _))).tp fun p => G p.1 p.2
  rw [zero_add, zero_add] at g
  exact (f.mul g).contract

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_lowRank {T : Gate t.ports ℂ} {d : ℝ}
    (hr : LowRank ((2:ℝ) ^ (t.N + t.M - d)) T) :
    TP t.raw T.asFn (t.baseline + 10 * t.R - d / 2) := by
  by_cases hz : T.rank = 0
  · have : LowRank 0 T := by simp [LowRank, hz]
    rw [this.eq_zero]
    exact TP.zero _ _
  obtain ⟨F,G,e⟩ := factor_rank T
  have q := t.tp_factor F G
  rw [e, distCQ, distAQ, h.bit_C, h.bit_W] at q
  apply q.mono
  have : NeZero T.rank := ⟨hz⟩
  have hi : bits (Fin T.rank) ≤ t.N + t.M - d := by
    rw [bits_le_iff, Fintype.card_fin]
    exact hr
  have hb : dist t.siteB quarter * bits t.ports.B ≤
      (1/2 + 2*t.γ) * (t.M + t.C) :=
    mul_le_mul h.distBQ h.bit_B (bits_nonneg _) (dist_nonneg.trans h.distBQ)
  have hy : (1/2 + 2*t.γ) * t.C ≤ t.R := calc
    _ ≤ 1 * t.C := mul_le_mul_of_nonneg_right (by linarith [h.slope]) (by linarith [h.slack])
    _ ≤ _ := by rw [one_mul]; exact h.slack_le
  unfold baseline
  linarith only [hi, hb, hy, mul_le_mul_of_nonneg_right h.distWA t.M_nonneg, h.excess]

theorem tp_all (T : t.ports.Index → ℂ) :
    TP t.raw T (t.benchmark + 10 * t.R) := by
  have := h.idle
  have := h.read
  have := h.swap
  let G : Gate t.ports ℂ := Matrix.of fun i j => T (i,j)
  have hr : LowRank ((2:ℝ) ^ (t.N + t.M - 0)) G := by
    rw [sub_zero, ← h.bit_A, ← h.bit_W, ← bits_prod, rpow_bits]
    exact LowRank.width _
  exact (h.tp_lowRank hr).mono (by linarith [h.baseline_le])

theorem tp_correction {T : Gate t.ports ℂ} (hr : LowRank t.rankBudget T) :
    TP t.raw T.asFn (t.benchmark - 1000) :=
  (h.tp_lowRank hr).mono (by linarith [h.baseline_le, h.R_pos])

end Admissible

namespace Admissible
variable {t} (h : t.Admissible)
include h

theorem tp_cell {s : CellShape} {T : Gate t.ports ℂ} (hT : IsCell s T) :
    TP t.merged T.asFn
      (2 * bits s.P + 2 * (1 + t.γ) * bits s.U + 2 * √t.γ * bits s.V) := by
  obtain ⟨a,c,d,e,hT⟩ := hT

  let Y := s.P × s.P × s.U × s.U × s.V
  let M : Layout Plane Y :=
    (Layout.atom mid _).prod <| (Layout.atom mid _).prod <|
      (Layout.atom t.siteB _).prod <| (Layout.atom t.siteB _).prod <| Layout.atom mid _
  let L := t.merged.prod M
  have hc : L.At siteC (fun z => z.1.1.1) := fun _ _ r => r.1.1.1 rfl
  have hb : L.At t.siteB (fun z => z.1.1.2) := fun _ _ r => r.1.1.2 rfl
  have ha : L.At siteA (fun z => z.1.2.1) := fun _ _ r => r.1.2.1 rfl
  have hw : L.At t.siteB (fun z => z.1.2.2) := fun _ _ r => r.1.2.2 rfl
  have hi : L.At mid (fun z => z.2.1) := fun _ _ r => r.2.1 rfl
  have hj : L.At mid (fun z => z.2.2.1) := fun _ _ r => r.2.2.1 rfl
  have hx : L.At t.siteB (fun z => z.2.2.2.1) := fun _ _ r => r.2.2.2.1 rfl
  have hy : L.At t.siteB (fun z => z.2.2.2.2.1) := fun _ _ r => r.2.2.2.2.1 rfl
  have hv : L.At mid (fun z => z.2.2.2.2.2) := fun _ _ r => r.2.2.2.2.2 rfl

  have pa := (ha.band.prod ((hi.band_send _).prod (hx.band_send _))).tp
    (fun z => a z.1 z.2.1 z.2.2)
  have pc := (hc.band.prod ((hj.band_send _).prod (hy.band_send _))).tp
    (fun z => c z.1 z.2.1 z.2.2)
  have pd := (hi.band.prod (hj.band.prod hv.band)).tp
    (fun z => d z.1 z.2.1 z.2.2)
  have pe := (hb.band.prod (hw.band.prod (hx.band.prod (hy.band.prod (hv.band_send _))))).tp
    (fun z => e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  refine ((((pa.mul pc).mul pd).mul pe).contract.congr ?_).mono ?_
  · rintro ⟨⟨_, _⟩, _, _⟩
    simp only [Y, Fintype.sum_prod_type, Gate.asFn, hT]
  · rw [distMA, h.distBA, distMC, h.distBC]
    linarith only [mul_le_mul_of_nonneg_right h.distMB (bits_nonneg s.V)]

omit h in

private theorem lengths {ι : Type} [Fintype ι] (s : ι → CellShape)
    (hs : CellBounds t s) :
    ∃ ℓ : ι → ℝ, (∑ i, (2:ℝ)^(-ℓ i)) ≤ 1 ∧ (∀ i, ℓ i ≤ t.ν + 1) ∧
      ∀ i, Nonempty (s i).P → Nonempty (s i).U →
        bits (s i).P + bits (s i).U + ℓ i ≤ t.N + t.C + 1 := by
  let p i : ℝ := (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U / 2^(t.N+t.C)
  have p0 i : 0 ≤ p i := by unfold p; positivity
  have sp : ∑ i, p i ≤ 1 := by
    simp only [p, ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hs.mass
  let q i := (p i + 1 / 2^t.ν) / 2
  have q0 i : 0 < q i := by have := p0 i; unfold q; positivity
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨fun i => -Real.logb 2 (q i), ?_, ?_, ?_⟩
  · simp_rw [neg_neg, Real.rpow_logb two (by norm_num) (q0 _)]
    simp only [q, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have sc : (Fintype.card ι : ℝ) / 2^t.ν ≤ 1 := (div_le_one (by positivity)).mpr hs.count
    linarith
  · intro i
    have h : 0 - t.ν - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_zero, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (p0 i)) two.le
    linarith
  · intro i _ _
    have h : bits (s i).P + bits (s i).U - (t.N+t.C) - 1 ≤ Real.logb 2 (q i) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (q0 i), Real.rpow_sub two,
        Real.rpow_sub two, Real.rpow_add two, rpow_bits, rpow_bits, Real.rpow_one]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) two.le
    linarith

theorem tp_merged {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.merged T.asFn (2 * t.N + t.γ * (t.ν + 2 * t.τ) + 4 * t.C) := by
  obtain ⟨ι, inst, s, G, hs, hG, rfl⟩ := hT
  obtain ⟨ℓ,hℓ,count,mass⟩ := lengths s hs
  have eq : Gate.asFn (∑ i, G i) = fun x => ∑ i, (G i).asFn x := by
    ext; exact Matrix.sum_apply ..
  rw [eq]
  apply tp_sum_length h.width_merged ℓ hℓ
  intro i
  rcases isEmpty_or_nonempty (s i).P with e | nep
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  rcases isEmpty_or_nonempty (s i).U with e | neu
  · obtain ⟨_,_,_,_,h⟩ := hG i
    refine (TP.zero _ _).congr ?_
    rintro ⟨⟨_,_⟩,_,_⟩
    simp [Gate.asFn, h]
  apply (h.tp_cell (hG i)).mono
  have sl : bits (s i).U ≤ t.τ := (bits_le_iff _ _).mpr (hs.slant i)
  rw [bits_eq (s i).V]
  linarith only [hs.vertical i, mass i nep neu,
    mul_le_mul_of_nonneg_left sl h.slope_pos.le,
    mul_le_mul_of_nonneg_left (count i) h.slope_pos.le, h.slope, h.slack]

theorem tp_seam {T : Gate t.ports ℂ} (hT : Seam t T) :
    TP t.raw T.asFn (t.benchmark - 1000) := by
  apply (h.send_memory (h.tp_merged hT)).mono
  have hle := h.le_benchmark
  unfold baseline at hle
  linarith [h.slack]

theorem tp_cheap {T X : Gate t.ports ℂ} (hT : Seam t T) (hX : LowRank t.rankBudget X) :
    TP t.raw (Gate.asFn (T + X)) (t.benchmark - 1) :=
  ((h.tp_seam hT).add (h.tp_correction hX) h.width_raw).mono (by rw [max_self]; linarith)

end Admissible

end OAI.NumberTheory.Transcendence.Tensor.Sensor.Target
end
end
end
