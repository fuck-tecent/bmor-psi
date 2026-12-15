import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportRowPhase

/- Research branch. Uses the local proof modules of Chowla02 only to test
the extension of the low frequency sum. This is separate from Task06Base. -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

/-- Data shared by all rows in one layer of the low frequency sum. -/
structure Frame where
  N : ℕ
  j : ℕ
  δ : ℕ
  l : ℕ
  w : ℕ
  z : ℕ
  M : R3
  L : R3
  p : R3
  q : R3
  a : R3
  b : R3
  χ : AddChar (V3 N) ℂ
  hm : M.Monic
  hp : p.Monic
  hq : q.Monic
  ha : a.natDegree ≤ N + M.natDegree
  hzw : z+1 = l+w
  hδ : δ ≤ z
  hN : N < δ+j

namespace Frame
variable (D : Frame)

def modulus := (D.p * (D.M * D.q^3))^2

theorem modulus_monic : D.modulus.Monic :=
  (D.hp.mul (D.hm.mul (D.hq.pow 3))).pow 2

theorem modulus_degree :
    D.modulus.natDegree = 2*(D.p.natDegree+D.M.natDegree+3*D.q.natDegree) := by
  rw [modulus, natDegree_pow, D.hp.natDegree_mul (D.hm.mul (D.hq.pow 3)),
    D.hm.natDegree_mul (D.hq.pow 3),natDegree_pow,add_assoc]

def cell (E F : R3) : Finset R3 × Finset R3 :=
  (boundFiber D.modulus (D.l+1) D.δ E, boundFiber D.modulus (D.w+1) D.δ F)

theorem fiber_same {R E E' : R3} (hR : R ≠ 0) {m δ : ℕ}
    (h : E ∈ boundFiber R m δ E') :
    boundFiber R m δ E = boundFiber R m δ E' := by
  obtain ⟨hc,ht⟩ := (boundFiber_mem hR _ _ _ _).mp h
  have he := (boundFiber_coeff m δ E' E).mp ht
  ext T
  rw [boundFiber_mem hR, boundFiber_mem hR, boundFiber_coeff, boundFiber_coeff]
  have hu : R ∣ (T-E')-(T-E) := by rwa [show T-E'-(T-E) = E-E' by ring]
  exact and_congr (dvd_iff_dvd_of_dvd_sub hu).symm
    ⟨fun hx i hi => (hx i hi).trans (he i hi), fun hx i hi => (hx i hi).trans (he i hi).symm⟩

theorem cell_same {E F E' F' : R3} (he : E ∈ boundFiber D.modulus (D.l+1) D.δ E')
    (hf : F ∈ boundFiber D.modulus (D.w+1) D.δ F') : D.cell E F = D.cell E' F' :=
  Prod.ext (fiber_same D.modulus_monic.ne_zero he) (fiber_same D.modulus_monic.ne_zero hf)

theorem cell_spec {E F E' F' : R3} (h : D.cell E F = D.cell E' F') :
    (D.modulus ∣ E-E' ∧ (E-E').degree < ↑(D.l+1-D.δ)) ∧
    (D.modulus ∣ F-F' ∧ (F-F').degree < ↑(D.w+1-D.δ)) := by
  have he : E ∈ (D.cell E F).1 := (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mpr (by simp)
  have hf : F ∈ (D.cell E F).2 := (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mpr (by simp)
  rw [h] at he hf
  exact ⟨(boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mp he,
    (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mp hf⟩

def size (Y : R3) := 2*(D.z+Y.natDegree)+(D.p*Y).natDegree

structure Limits (Y : R3) (t : R3 × R3) : Prop where
  hy : Y.Monic
  hc : IsCoprime D.p Y
  hs : D.δ+D.j < D.size Y
  h₁ : t.1 = 0 ∨ 3*t.1.natDegree+D.l+D.j < D.size Y
  h₂ : t.2 = 0 ∨ 3*t.2.natDegree+D.w+D.j < D.size Y

/-- The inverse A depends on the columns. It need only exist where
the original additive sum is evaluated. -/
structure Valid (Y E F A : R3) : Prop where
  hm : (W E F).Monic
  hd : (W E F).natDegree = D.z
  hl : E.natDegree ≤ D.l
  hw : F.natDegree ≤ D.w
  hc : IsCoprime (D.M*D.q^3) ((W E F*Y)^2*(D.p*Y))
  hi : (W E F*Y)^2 ∣ D.M*D.q^3*A-(D.M*X^D.N+D.a)

def hit (Y : R3) (t : R3 × R3) (E F : R3) :=
  D.p*Y ∣ basisValue E F t ∧
    resTest (W E F*Y) D.q (basisValue E F t /ₘ (D.p*Y)) D.χ

def front (Y : R3) (t : R3 × R3) (E F A : R3) :=
  crtFront (W E F) Y D.p A (basisValue E F t)

variable {Y E F A E' F' A' : R3} {t : R3 × R3}

/-- Only the Y-divisibility needs to be imposed at the second point.
The p-divisibility, frequency test and boundary phase then transfer. -/
theorem transport (hl : D.Limits Y t) (h : D.Valid Y E F A)
    (h' : D.Valid Y E' F' A') (heq : D.cell E F = D.cell E' F')
    (hh : D.hit Y t E F) (hy' : Y ∣ basisValue E' F' t) :
    D.hit Y t E' F' ∧ D.front Y t E F A = D.front Y t E' F' A' := by
  obtain ⟨⟨he,hde⟩,hf,hdf⟩ := D.cell_spec heq
  have hpm : D.p ∣ D.modulus :=
    dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0)
  have hqm : (D.M*D.q^3)^2 ∣ D.modulus := pow_dvd_pow_of_dvd (dvd_mul_left _ _) _
  have hv : D.p ∣ basisValue E F t := (dvd_mul_right _ _).trans hh.1
  have hv' : D.p*Y ∣ basisValue E' F' t :=
    hl.hc.mul_dvd ((boundJet_dvd_iff (hpm.trans he) (hpm.trans hf) t.1 t.2).mp hv) hy'
  have hb := boundary_columns hl.hy (D.hp.mul hl.hy) h.hm h'.hm h.hd h'.hd
    h.hl h.hw h'.hl h'.hw hde hdf (hqm.trans he) (hqm.trans hf)
    D.hzw D.hδ D.hN (show D.size Y = _ from rfl) hl.hs hl.h₁ hl.h₂
  obtain ⟨he',ht⟩ := boundary_joint (h.hm.mul hl.hy) (h'.hm.mul hl.hy)
    D.hm D.hq (D.hp.mul hl.hy) (D.hp.mul hl.hy) h.hc h'.hc h.hi h'.hi hh.1 hv' D.ha hb D.χ
  refine ⟨⟨hv',ht.mp hh.2⟩,?_⟩
  rw [front,front,crtFront,crtFront,he']

end Frame
end
end Chowla06.Dual
