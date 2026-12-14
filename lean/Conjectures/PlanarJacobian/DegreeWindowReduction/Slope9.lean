import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.CornerDenominator
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstSlope

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] {F G : L k} {ρ σ d : ℤ} {h : ℕ}
variable {P Q f : k[X]}

private theorem rowDegree9 {x : ℤ} {y : ℕ}
    (hr : ρ < 0) (hi : 3 * ρ + σ < 0) (hw : wt ρ σ (x, y) = d)
    (upper : capped (-1) 3 (-x + 3 * (y : ℤ)) F) (top : F.coeff (x,y) ≠ 0) :
    (topRow ρ σ d F).natDegree = y := by
  have key : (topRow ρ σ d F).coeff y ≠ 0 := by rw [topRow_coeff hr.ne hw]; exact top
  apply le_antisymm _ (le_natDegree_of_ne_zero key)
  let p := topRow ρ σ d F
  have nz : p ≠ 0 := by
    intro zero
    change p.coeff y ≠ 0 at key
    simp [zero] at key
  have mem := natDegree_mem_support_of_ne_zero nz
  obtain ⟨i, eq⟩ := topRow_grid ρ σ d F _ mem
  have present : (i, p.natDegree) ∈ F.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have he : wt ρ σ (i, p.natDegree) = d := eq
    rw [← topRow_coeff hr.ne he]
    exact mem_support_iff.mp mem
  have bound := upper _ present
  change -1 * i + 3 * (p.natDegree : ℤ) ≤ -x + 3 * (y : ℤ) at bound
  change ρ * x + σ * (y : ℤ) = d at hw
  change ρ * i + σ * (p.natDegree : ℤ) = d at eq
  change p.natDegree ≤ y
  by_contra bad
  have a := mul_nonpos_of_nonpos_of_nonneg hr.le
    (show 0 ≤ i - x - 3 * ((p.natDegree : ℤ) - y) by omega)
  have b := mul_neg_of_neg_of_pos hi (show (0 : ℤ) < (p.natDegree : ℤ) - y by omega)
  have z : ρ * (i - x - 3 * ((p.natDegree : ℤ) - y)) +
      (3 * ρ + σ) * ((p.natDegree : ℤ) - y) = 0 := by
    linear_combination eq - hw
  exact (add_neg_of_nonpos_of_neg a b).ne z

private theorem quotientGrid9 (dP : P.natDegree = 16) (ht : ρ * 21 + σ * 8 = h)
    (gp : ∀ j ∈ P.support, ∃ i : ℤ, ρ * i + σ * j = 2 * (h : ℤ))
    (gq : ∀ j ∈ Q.support, ∃ i : ℤ, ρ * i + σ * j = 3 * (h : ℤ))
    (fac : Q = P * f) :
    ∀ j ∈ f.support, ∃ i : ℤ, ρ * i + σ * j = h := by
  classical
  intro j hj
  by_contra bad
  let gaps := f.support.filter (fun t : ℕ => ¬ ∃ i : ℤ, ρ * i + σ * t = h)
  have nonempty : gaps.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, bad⟩⟩
  let n := gaps.max' nonempty
  obtain ⟨hn, off⟩ := Finset.mem_filter.mp (show n ∈ gaps from Finset.max'_mem _ _)
  have zero : Q.coeff (16 + n) = 0 := by
    by_contra ne
    obtain ⟨x, hx⟩ := gq _ (mem_support_iff.mpr ne)
    apply off
    refine ⟨x - 42, ?_⟩
    push_cast at hx
    linear_combination hx - 2 * ht
  have sole : (P * f).coeff (16 + n) = P.coeff 16 * f.coeff n := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (16, n) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨s, t⟩ hst ne
    have eq : s + t = 16 + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
    change P.coeff s * f.coeff t = 0
    by_contra nz
    obtain ⟨ps, ft⟩ := mul_ne_zero_iff.mp nz
    have st := le_natDegree_of_ne_zero ps
    have lt : n < t := by
      by_contra hle
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    have valid : ∃ i : ℤ, ρ * i + σ * t = h := by
      by_contra invalid
      have mem : t ∈ gaps := Finset.mem_filter.mpr ⟨mem_support_iff.mpr ft, invalid⟩
      exact lt.not_ge (Finset.le_max' gaps t mem)
    obtain ⟨u, hu⟩ := gp s (mem_support_iff.mpr ps)
    obtain ⟨v, hv⟩ := valid
    have sum : (s : ℤ) + t = 16 + n := by exact_mod_cast eq
    apply off
    refine ⟨u + v - 42, ?_⟩
    linear_combination hu + hv - 2 * ht - σ * sum
  have nzP : P ≠ 0 := by intro z; simp [z] at dP
  have top : P.coeff 16 ≠ 0 := by rw [← dP]; exact leadingCoeff_ne_zero.mpr nzP
  rw [fac, sole] at zero
  exact mul_ne_zero top (mem_support_iff.mp hn) zero

private theorem rootLow9 {a : k} (ha : a ≠ 0) (nf : f ≠ 0)
    (hp : P = C a * f ^ 2) (fac : Q = P * f)
    (other : (∃ j ∈ P.support, j < 16) ∨ (∃ j ∈ Q.support, j < 24)) :
    f.rootMultiplicity 0 < 8 := by
  have np : P ≠ 0 := hp.symm ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero 2 nf)
  have ord : P.rootMultiplicity 0 = f.rootMultiplicity 0 + f.rootMultiplicity 0 := by
    rw [hp, rootMultiplicity_C_mul ha, pow_two, rootMultiplicity_mul (mul_ne_zero nf nf)]
  rcases other with ⟨j, hj, lt⟩ | ⟨j, hj, lt⟩
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree'] at bound
    omega
  · have bound := natTrailingDegree_le_of_mem_supp j hj
    rw [← rootMultiplicity_eq_natTrailingDegree', fac, rootMultiplicity_mul (mul_ne_zero np nf)] at bound
    omega

private theorem touched9 {m : ℕ} (hr : ρ ≠ 0)
    (touch : ∃ e ∈ F.coeff.support, wt ρ σ e = d ∧ e.2 < m) :
    ∃ j ∈ (topRow ρ σ d F).support, j < m := by
  obtain ⟨⟨i,j⟩, h, hw, lt⟩ := touch
  refine ⟨j, mem_support_iff.mpr ?_, lt⟩
  rw [topRow_coeff hr hw]
  exact Finsupp.mem_support_iff.mp h


variable [CharZero k] [IsAlgClosed k]

private theorem twoFace9 (hf : f ≠ 0)
    (deg : f.natDegree = 8) (low : f.rootMultiplicity 0 < 8) (gap : f.coeff 7 = 0) :
    ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  classical
  have card : f.roots.card = 8 := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans deg
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < f.roots.card by omega)
  by_contra bad
  have all : f.roots = Multiset.replicate 8 x := by
    rw [← card]
    apply Multiset.eq_replicate_card.mpr
    intro y hy
    by_contra ne
    exact bad ⟨x, y, (mem_roots hf).mp hx, (mem_roots hf).mp hy, Ne.symm ne⟩
  have hn : f.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), deg]
    exact gap
  have s := (IsAlgClosed.splits f).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hn, all, Multiset.sum_replicate, nsmul_eq_mul] at s
  have hx0 : x = 0 := by
    simpa [leadingCoeff_ne_zero.mpr hf, show (8 : k) ≠ 0 by norm_num] using s.symm
  have total : f.rootMultiplicity 0 = 8 := by rw [← count_roots, all, hx0]; simp
  omega


private def loss9 (a : ℤ) (e : ℤ × ℕ) : ℤ × ℤ :=
  let x := 3*a + e.1 - 3*(e.2:ℤ)
  (x, 8*a - (e.2:ℤ) - x)

private def pool9 (F G : L k) : Finset (ℤ × ℤ) :=
  F.coeff.support.image (loss9 2) ∪ G.coeff.support.image (loss9 3)

private theorem lowEdge9 {u v : ℤ} {c : k}
    (up : capped (-1) 3 6 F) (uq : capped (-1) 3 9 G)
    (fp : F.coeff (42,16) ≠ 0) (fq : G.coeff (63,24) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0,0) c)
    (s : FirstSlope (pool9 F G) u v) : False := by
  let h := (3*v-5*u).toNat
  let D := (2*v+u).toNat
  let r := -(v+u)
  let t := 3*(v+u)-u
  have hu := s.positive
  have hv := s.interior
  have hval : (h:ℤ) = 3*v-5*u := by unfold h; omega
  have dval : (D:ℤ) = 2*v+u := by unfold D; omega
  have hr : r < 0 := by unfold r; omega
  have hi : 3*r+t < 0 := by unfold r t; omega
  have lt : 0 < 2*r+t := by unfold r t; omega
  have ht : r*21+t*8 = h := by unfold r t; omega
  have hs : r+t = D := by unfold r t; omega
  have hp : capped r t (2*(h:ℤ)) F := by
    intro e he
    have z := s.supports (loss9 2 e) (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ he)))
    norm_num [loss9] at z
    rw [hval]
    unfold wt r t
    linear_combination z
  have hq : capped r t (3*(h:ℤ)) G := by
    intro e he
    have z := s.supports (loss9 3 e) (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ he)))
    norm_num [loss9] at z
    rw [hval]
    unfold wt r t
    linear_combination z
  have pd := rowDegree9 hr hi (show wt r t (42,16) = 2*(h:ℤ) by norm_num [wt]; omega)
    (by norm_num; exact up) fp
  have qd := rowDegree9 hr hi (show wt r t (63,24) = 3*(h:ℤ) by norm_num [wt]; omega)
    (by norm_num; exact uq) fq
  have comm := row_commute (h := h) (by omega) (by omega) hp hq hj
  obtain ⟨f,a,deg,ha,ep,eq,fac⟩ := face_root_at 8 (by decide) pd qd comm
  have nf : f ≠ 0 := by intro hz; simp [hz] at deg
  have low : f.rootMultiplicity 0 < 8 := by
    apply rootLow9 ha nf ep fac
    rcases Finset.mem_union.mp s.touches with h' | h'
    · obtain ⟨e, he, e'⟩ := Finset.mem_image.mp h'
      simp only [loss9, Prod.mk.injEq] at e'
      left
      apply touched9 hr.ne
      refine ⟨e, he, ?_, by omega⟩
      rw [hval]
      unfold wt r t
      linear_combination -v*e'.1 + u*e'.2
    · obtain ⟨e, he, e'⟩ := Finset.mem_image.mp h'
      simp only [loss9, Prod.mk.injEq] at e'
      right
      apply touched9 hr.ne
      refine ⟨e, he, ?_, by omega⟩
      rw [hval]
      unfold wt r t
      linear_combination -v*e'.1 + u*e'.2
  have grid := quotientGrid9 pd ht (topRow_grid _ _ _ _) (topRow_grid _ _ _ _) fac
  have gap : f.coeff 7 = 0 := by
    by_contra ne
    obtain ⟨i,hg⟩ := grid 7 (mem_support_iff.mpr ne)
    norm_num at hg
    have h₁ : r*(i-18) < 0 := by
      rw [show r*(i-18) = 3*r+t by linear_combination hg - ht]
      exact hi
    have h₂ : 0 < r*(i-19) := by
      rw [show r*(i-19) = 2*r+t by linear_combination hg - ht]
      exact lt
    by_cases h' : i ≤ 18
    · exact h₁.not_ge (mul_nonneg_of_nonpos_of_nonpos hr.le (by omega))
    · exact h₂.not_ge (mul_nonpos_of_nonpos_of_nonneg hr.le (by omega))
  obtain ⟨x,y,hx,hy,ne⟩ := twoFace9 nf deg low gap
  have row : RowAt r t F (2*h) (C a * f^2) := by
    refine ⟨?_,?_,mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ nf)⟩
    · simpa using hp
    · simpa using ep
  obtain ⟨big,diva,divb⟩ := corner_denominator (a := 21) (b := 8) (l := 1)
    hr.ne hs (by omega : 0 < h) (by omega) (by simpa using ht) row deg hc hj hx hy ne
  have div := Nat.dvd_gcd diva divb
  rw [show Nat.gcd 21 8 = 1 by decide] at div
  exact big.not_ge (Nat.le_of_dvd (by decide) div)

theorem lowerLine9 {c : k}
    (up : capped (-1) 3 6 F) (uq : capped (-1) 3 9 G)
    (fp : F.coeff (42,16) ≠ 0) (fq : G.coeff (63,24) ≠ 0)
    (lp : ∀ e ∈ F.coeff.support, 3*(e.2:ℤ)-e.1 = 6 → 16 ≤ e.2)
    (lq : ∀ e ∈ G.coeff.support, 3*(e.2:ℤ)-e.1 = 9 → 24 ≤ e.2)
    (hc : c ≠ 0) (hj : jac F G = single (0,0) c) :
    ∀ e ∈ F.coeff.support, 8*(e.2:ℤ) ≤ 3*e.1+2 := by
  intro e he
  by_contra! bad
  have hit : ∃ p ∈ pool9 F G, 2*p.1 < p.2 := by
    refine ⟨loss9 2 e,Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ he)),?_⟩
    dsimp only [loss9]
    omega
  have upper : ∀ p ∈ pool9 F G, 0 ≤ p.1 ∧ (p.1 = 0 → p.2 ≤ 0) := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have := lp z hz
      have hh := up z hz
      dsimp only [wt,loss9] at hh ⊢
      omega
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have := lq z hz
      have hh := uq z hz
      dsimp only [wt,loss9] at hh ⊢
      omega
  obtain ⟨u,v,s⟩ := first_slope upper hit
  exact lowEdge9 up uq fp fq hc hj s

end DegreeWindow
