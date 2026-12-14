import Conjectures.PlanarJacobian.DegreeWindowReduction.LineCut
import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion

namespace DegreeWindow.Chain
open Polynomial LaurentAudit AddMonoidAlgebra
variable {k : Type*} [Field k] {P Q : L k} {s : State} {r t ρ σ : ℤ}

def Clear (s : State) (r t : ℤ) (P Q : L k) : Prop :=
  ∀ z ∈ differences s P Q, 0 < z.2 → r*z.1 < t*z.2

def HeightCap (s : State) (P Q : L k) : Prop :=
  (∀ e ∈ P.coeff.support, e.2 ≤ 2*s.b) ∧ (∀ e ∈ Q.coeff.support, e.2 ≤ 3*s.b)

def Vertex (s : State) (P Q : L k) : Prop :=
  P.coeff (2*s.xcoord,2*s.b) ≠ 0 ∧ Q.coeff (3*s.xcoord,3*s.b) ≠ 0

structure Face (s : State) (P Q : L k) (ρ σ : ℤ) (d : ℕ) (a : k) (f : k[X]) : Prop where
  positive : 0 < ρ
  weight : ρ*s.xcoord + σ*s.b = d
  pos : 0 < d
  total : 0 < ρ+σ
  scale : a ≠ 0
  root : f ≠ 0
  degree : f.natDegree = s.b
  low : f.rootMultiplicity 0 < s.b
  grid : ∀ j ∈ f.support, ∃ i : ℤ, ρ*i+σ*j=d
  left : RowAt ρ σ P (2*d) (C a*f^2)
  right : RowAt ρ σ Q (3*d) (C a*f^3)

private theorem cut_positive (hb : 0 < s.b) (ha : s.a < s.b*s.ell)
    (hr : 0 < ρ) (h : ρ+σ < 5*(ρ*s.xcoord+σ*s.b)) :
    0 < ρ+σ ∧ 0 < ρ*s.xcoord+σ*s.b := by
  have lt : s.xcoord < s.b := by
    unfold State.xcoord
    have := (show (s.a:ℤ) < (s.b:ℤ)*s.ell by exact_mod_cast ha)
    rw [sub_mul,one_mul,mul_comm (s.ell:ℤ)]
    omega
  have pos : 0 < ρ+σ := by
    by_contra! ne
    have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 5*(s.b:ℤ)-1 by omega) ne
    have z := mul_pos hr (sub_pos.mpr lt)
    suffices (0:ℤ) < 0 by omega
    linear_combination h + 5*z + w
  exact ⟨pos,by omega⟩

theorem face_of_cut [CharZero k] [IsAlgClosed k] {c : k}
    (hb : 0 < s.b) (ha : s.a < s.b*s.ell)
    (hr : 0 < r) (prior : Cap s r t P Q) (top : Vertex s P Q)
    (hj : jac P Q = single (0,0) c) (hρ : 0 < ρ)
    (ord : r*σ < t*ρ ∨ HeightCap s P Q)
    (lt : ρ+σ < 5*(ρ*s.xcoord+σ*s.b)) (cap : Cap s ρ σ P Q)
    (hit : (σ,ρ) ∈ differences s P Q) :
    ∃ d a f, Face s P Q ρ σ d a f := by
  obtain ⟨tot,pos⟩ := cut_positive hb ha hρ lt
  obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [hd] at lt pos
  have hp := prior.1
  have hq := prior.2
  rw [show 2*(r*s.xcoord+t*s.b) = r*(2*s.xcoord)+t*((2*s.b:ℕ):ℤ) by push_cast; ring] at hp
  rw [show 3*(r*s.xcoord+t*s.b) = r*(3*s.xcoord)+t*((3*s.b:ℕ):ℤ) by push_cast; ring] at hq
  have p := cut_degree hr hρ hp (ord.imp_right And.left) top.1
  have q := cut_degree hr hρ hq (ord.imp_right And.right) top.2
  have u : ρ*(2*s.xcoord)+σ*((2*s.b:ℕ):ℤ) = 2*(d:ℤ) := by push_cast; linear_combination 2*hd
  have v : ρ*(3*s.xcoord)+σ*((3*s.b:ℕ):ℤ) = 3*(d:ℤ) := by push_cast; linear_combination 3*hd
  rw [u] at p
  rw [v] at q
  have low : (∃ j ∈ (topRow ρ σ (2*(d:ℤ)) P).support, j < 2*s.b) ∨
      (∃ j ∈ (topRow ρ σ (3*(d:ℤ)) Q).support, j < 3*s.b) := by
    rw [← u,← v]
    exact (Finset.mem_union.mp hit).imp (offsets_mem hρ) (offsets_mem hρ)
  obtain ⟨cp,cq⟩ := cap
  rw [hd] at cp cq
  have dp : 0 < d := by omega
  have comm := row_commute dp lt cp cq hj
  obtain ⟨f,a,deg,hc,ff,gg,low',grid⟩ := common_face_grid_at hb p q comm hd
    (topRow_grid _ _ _ _) (topRow_grid _ _ _ _) low
  have nf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  refine ⟨d,a,f,hρ,hd,dp,tot,hc,nf,deg,low',grid,
    ⟨?_,?_,mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ nf)⟩,
    ⟨?_,?_,mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ nf)⟩⟩
  · push_cast; exact cp
  · push_cast; exact ff
  · push_cast; exact cq
  · push_cast; exact gg

end DegreeWindow.Chain
