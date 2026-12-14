import Conjectures.PlanarJacobian.DegreeWindowReduction.FaceGap
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstPositive
import Conjectures.PlanarJacobian.DegreeWindowReduction.TotalFaceRow

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {ρ σ d a b : ℕ} {f w R : k[X]} {P Q : L k} {c : k}

omit [CharZero k] in
theorem power_of_unique_root (hr : R ≠ 0) (pos : 0 < R.natDegree)
    (h0 : R.eval 0 ≠ 0) (unique : ∀ a t, R.IsRoot a → R.IsRoot t → a = t) :
    ∃ α : k, α ≠ 0 ∧ R = C R.leadingCoeff * (X-C α)^R.natDegree := by
  classical
  have sp := IsAlgClosed.splits R
  have many : 0 < R.roots.card := sp.natDegree_eq_card_roots ▸ pos
  obtain ⟨α,hα⟩ := Multiset.card_pos_iff_exists_mem.mp many
  have ha := (mem_roots hr).mp hα
  have nz : α ≠ 0 := by intro h; subst α; exact h0 ha
  have all : R.roots = Multiset.replicate R.natDegree α := by
    rw [sp.natDegree_eq_card_roots]
    apply Multiset.eq_replicate_card.mpr
    intro t ht
    exact unique t α ((mem_roots hr).mp ht) ha
  refine ⟨α,nz,?_⟩
  have total := sp.eq_prod_roots
  rw [all, Multiset.map_replicate, Multiset.prod_replicate] at total
  exact total

theorem single_gap_binomial (hr : 1 < ρ) (hf : f ≠ 0)
    (deg : f.natDegree = b) (low : ∃ j ∈ f.support, j < b)
    (h0 : R.eval 0 ≠ 0) (shape : f = X^(f.rootMultiplicity 0) * R.comp (X^ρ))
    (hw : w ≠ 0) (small : w.natDegree ≤ ρ+1) (roots : ∀ z, f.IsRoot z → w.IsRoot z) :
    ∃ c α : k, ∃ j m : ℕ, c ≠ 0 ∧ α ≠ 0 ∧ 0 < m ∧ j+ρ*m=b ∧
      f = C c * X^j * (X^ρ-C α)^m := by
  have nr : R ≠ 0 := by intro z; simp [z] at h0
  have total := face_gap_degree hf deg shape
  have pos : 0 < R.natDegree := by
    obtain ⟨i,hi,lt⟩ := low
    have small₀ := natTrailingDegree_le_of_mem_supp i hi
    rw [← rootMultiplicity_eq_natTrailingDegree'] at small₀
    by_contra! bad
    rw [show R.natDegree = 0 by omega, Nat.mul_zero] at total
    omega
  obtain ⟨α,nz,fac⟩ := power_of_unique_root nr pos h0
    (fun _ _ => gap_unique_root hr h0 hw small shape roots)
  refine ⟨R.leadingCoeff, α, f.rootMultiplicity 0, R.natDegree, leadingCoeff_ne_zero.mpr nr,
    nz, pos, total, ?_⟩
  refine shape.trans ?_
  conv_lhs => rw [fac, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp]
  ring

/-- A positive first face with two support points has normal (ρ,1).
    Its polynomial is a monomial times a power of one binomial. -/
theorem positive_edge (hs : 0 < σ) (hlt : σ < ρ) (cop : Nat.Coprime ρ σ)
    (hd : d = ρ*a + σ*b) (hp : RowAt ρ σ P d f)
    (deg : f.natDegree = b) (low : ∃ j ∈ f.support, j < b)
    (hc : c ≠ 0) (hj : jac P Q = AddMonoidAlgebra.single (0,0) c) :
    a=0 ∧ σ=1 ∧ ∃ c α : k, ∃ j m : ℕ, c ≠ 0 ∧ α ≠ 0 ∧ 0 < m ∧ j+ρ*m=b ∧
      f = C c * X^j * (X^ρ-C α)^m := by
  have hr : 0 < ρ := by omega
  have hr' : (ρ : ℤ) ≠ 0 := by omega
  have hb : 0 < b := by obtain ⟨_,_,lt⟩ := low; omega
  have pd : 0 < d := by have := Nat.mul_pos hs hb; omega
  have grid : ∀ j ∈ f.support, ∃ x : ℤ, (ρ:ℤ)*x + σ*j = d := by
    rw [← hp.row]
    exact topRow_grid _ _ _ _
  have nz : topRow ρ σ d P ≠ 0 := by rw [hp.row]; exact hp.nz
  obtain ⟨W,eqn,i,hw⟩ := exists_companion hr' (by omega : (ρ:ℤ)+σ = ((ρ+σ:ℕ):ℤ))
    pd hp.cap nz c hc hj
  rw [hp.row] at eqn
  have nn : ((ρ:ℤ):k) ≠ 0 := Int.cast_ne_zero.mpr hr'
  obtain ⟨az,one,small⟩ := positive_edge_degree hs hlt cop hd deg low grid nn eqn hw
  obtain ⟨R,h0,shape⟩ := face_gap hr cop hp.nz grid
  have nw : W ≠ 0 := by intro z; simp [z] at small
  refine ⟨az,one,single_gap_binomial (by omega) hp.nz deg low h0 shape nw small.le ?_⟩
  exact fun _ h => companion_root hp.nz (by omega : 0 < ρ+σ) h eqn

end DegreeWindow

namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {ρ σ a b : ℕ} {P Q : Plane k}

private theorem corner_ordinate {x y : ℕ} (lt : σ < ρ)
    (le : x+y ≤ a+b) (eq : ρ*x+σ*y = ρ*a+σ*b) : y ≤ b := by
  by_contra! gt
  have left := Nat.mul_le_mul_left σ le
  rw [Nat.mul_add, Nat.mul_add] at left
  have right := Nat.mul_lt_mul_of_pos_left (show x < a by omega) (show 0 < ρ-σ by omega)
  have lx := Nat.mul_le_mul_right x lt.le
  have la := Nat.mul_le_mul_right a lt.le
  rw [Nat.sub_mul, Nat.sub_mul] at right
  omega

theorem Peak.weight_row (s : Peak P a b) (hlt : σ < ρ)
    (cap : ∀ e ∈ P.support, ρ*e 0 + σ*e 1 ≤ ρ*a + σ*b) :
    ∃ f : k[X], RowAt ρ σ (embed P) (ρ*a+σ*b) f ∧ f.natDegree = b := by
  let d := ρ*a+σ*b
  let f := topRow ρ σ d (embed P)
  have hr : (ρ:ℤ) ≠ 0 := by omega
  have bounded : capped ρ σ d (embed P) := by
    intro z hz
    rw [support_embed_eq] at hz
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    change (ρ:ℤ)*(e 0 : ℤ) + σ*e 1 ≤ (d:ℤ)
    exact_mod_cast cap e he
  have key : f.coeff b ≠ 0 := by
    obtain ⟨e,he,x,y⟩ := s.corner
    have wt : (ρ:ℤ)*(e 0 : ℤ) + σ*e 1 = d := by rw [x,y]; simp [d]
    unfold f
    rw [← y, topRow_embed_coeff (e := e) hr wt]
    exact MvPolynomial.mem_support_iff.mp he
  have nf : f ≠ 0 := by intro h; simp [h] at key
  refine ⟨f,⟨bounded,rfl,nf⟩,le_antisymm ?_ (le_natDegree_of_ne_zero key)⟩
  obtain ⟨e,he,y,eq⟩ := topRow_embed_mem (P := P) (σ := σ) (d := d) hr
    (natDegree_mem_support_of_ne_zero nf)
  rw [← y]
  apply corner_ordinate hlt ((support_total he).trans_eq s.degree)
  exact_mod_cast eq

theorem Peak.first_binomial [CharZero k] [IsAlgClosed k]
    (s : Peak P a b) (bad : ∃ e ∈ P.support, a < e 0) (hj : IsUnit (bracket P Q)) :
    a = 0 ∧ ∃ (r : ℕ) (c α : k) (j m : ℕ), 1 < r ∧ c ≠ 0 ∧ α ≠ 0 ∧
      0 < m ∧ j+r*m=b ∧ RowAt r 1 (embed P) b (C c * X^j * (X^r - C α)^m) := by
  obtain ⟨r,t,ht,htr,cop,cap,e,he,eq,lt⟩ := s.first_right bad
  obtain ⟨f,hf,deg⟩ := s.weight_row htr cap
  have low : ∃ j ∈ f.support, j < b := by
    refine ⟨e 1,mem_support_iff.mpr ?_,lt⟩
    have wt : (r:ℤ)*(e 0 : ℤ) + t*e 1 = ((r*a+t*b:ℕ):ℤ) := by exact_mod_cast eq
    rw [← hf.row, topRow_embed_coeff (e := e) (by omega) wt]
    exact MvPolynomial.mem_support_iff.mp he
  obtain ⟨u,nu,det⟩ := jac_embed_unit (P := P) (Q := Q) hj
  obtain ⟨az,one,c,α,j,m,hc,ha,hm,total,fac⟩ := positive_edge ht htr cop
    (a := a) (b := b) rfl hf deg low nu det
  subst a
  subst t
  refine ⟨rfl,r,c,α,j,m,htr,hc,ha,hm,total,?_⟩
  simpa only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.cast_one, fac] using hf

theorem partner_weight_bound [CharZero k] {r : ℕ} {f : k[X]}
    (s : MinimalPair P Q) (hr : 1 < r) (rb : r ≤ b)
    (hp : RowAt r 1 (embed P) b f) (deg : f.natDegree = b) :
    ∀ e ∈ Q.support, r*e 0 + e 1 ≤ Q.totalDegree := by
  intro e he
  by_contra! lt
  have pe : (embed Q).coeff ((e 0:ℤ),e 1) ≠ 0 := by
    change (embed Q).coeff (includeExp e) ≠ 0
    rw [embed_coeff_at]
    exact MvPolynomial.mem_support_iff.mp he
  have qpos : 0 < Q.totalDegree := by
    apply Nat.pos_of_ne_zero
    intro h
    have nz := s.jacobian.ne_zero
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h] at nz
    simp at nz
  have lo : ((Q.totalDegree+1:ℕ):ℤ) ≤ wt r 1 ((e 0:ℤ),e 1) := by
    simp only [wt, one_mul]
    exact_mod_cast (show Q.totalDegree+1 ≤ r*e 0+e 1 from lt)
  obtain ⟨n,g,hn,hg⟩ := rowAt_of_vertex (by omega) lo pe
  obtain ⟨c,_,jac⟩ := s.embed_jacobian
  have par := parallel_above (by omega) hp hg jac
  have bal := homogeneous_degree hp.nz hg.nz par
  rw [deg] at bal
  have dn := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) bal
  have mem := natDegree_mem_support_of_ne_zero hg.nz
  rw [← hg.row] at mem dn
  obtain ⟨u,hu,y,_⟩ := topRow_embed_mem (by omega) mem
  have := support_total hu
  omega

theorem Peak.first_right_shape [CharZero k] [IsAlgClosed k]
    (p : Peak P a b) (s : MinimalPair P Q) (bad : ∃ e ∈ P.support, a < e 0) :
    a = 0 ∧ ∃ (r : ℕ) (f : k[X]), 1 < r ∧ RowAt r 1 (embed P) b f ∧
      f.natDegree = b ∧ (∀ e ∈ Q.support, r*e 0+e 1 ≤ Q.totalDegree) ∧
      ∃ c α : k, ∃ j m : ℕ, c ≠ 0 ∧ α ≠ 0 ∧ 0 < m ∧ j+r*m=b ∧
        f = C c * X^j * (X^r-C α)^m := by
  obtain ⟨az,r,c,α,j,m,hr,hc,ha,hm,total,row⟩ := p.first_binomial bad
    (Q := Q) s.jacobian
  let f := C c * X^j * (X^r-C α)^m
  have nz : (X:k[X])^r - C α ≠ 0 := X_pow_sub_C_ne_zero (by omega) α
  have nf : C c * (X:k[X])^j ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have deg : f.natDegree = b := by
    unfold f
    rw [natDegree_mul nf (pow_ne_zero _ nz), natDegree_C_mul hc, natDegree_X_pow,
      natDegree_pow, natDegree_X_pow_sub_C, Nat.mul_comm m r]
    exact total
  have rb : r ≤ b := by have := Nat.le_mul_of_pos_right r hm; omega
  exact ⟨az,r,f,hr,row,deg,partner_weight_bound s hr rb row deg,c,α,j,m,hc,ha,hm,total,rfl⟩

end DegreeWindow
