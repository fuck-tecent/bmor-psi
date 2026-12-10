import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuotientBlockTrace
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ScalarTraceMatrix

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

variable {Q X : Type*} [Group Q] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

omit [Fintype Q] [Fintype X] in
theorem quotient_block_one : quotientBlock (1:Q) (1:Matrix X X ℂ)=1 := by
  ext i j
  simp [quotientBlock,Matrix.one_apply,Prod.ext_iff,ite_and]

omit [DecidableEq X] in
theorem quotient_block_mul (q t : Q) (A B : Matrix X X ℂ) :
    quotientBlock q A * quotientBlock t B = quotientBlock (q*t) (A*B) := by
  classical
  ext i j
  simp only [Matrix.mul_apply,quotientBlock,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (t*j.1)]
  · by_cases h : i.1=q*(t*j.1) <;> simp [mul_assoc,h]
  · intro k _ hk; simp [hk]
  · simp

theorem quotient_block_adjoint (q : Q) (A : Matrix X X ℂ) :
    (quotientBlock q A).conjTranspose=quotientBlock q⁻¹ A.conjTranspose := by
  ext i j
  have he : j.1=q*i.1 ↔ i.1=q⁻¹*j.1 := by
    constructor
    · intro h; rw [h,inv_mul_cancel_left]
    · intro h; rw [h,mul_inv_cancel_left]
  by_cases h : j.1=q*i.1
  · simp only [quotientBlock,Matrix.conjTranspose_apply,ite_eq_left h,ite_eq_left (he.mp h)]
  · have hi : i.1≠q⁻¹*j.1 := fun ht => h (he.mpr ht)
    simp only [quotientBlock,Matrix.conjTranspose_apply,ite_eq_right h,ite_eq_right hi,star_zero]

noncomputable def quotientMatrixAction {G : Type*} [Group G] (π : G →* Q)
    (R : G →* Matrix X X ℂ) : G →* Matrix (Q × X) (Q × X) ℂ where
  toFun g := quotientBlock (π g) (R g)
  map_one' := by simp [quotient_block_one]
  map_mul' g h := by simp [quotient_block_mul]

noncomputable def matrixAction {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis X ℂ W) (σ : Representation ℂ G W) : G →* Matrix X X ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp σ

theorem matrix_action_apply {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis X ℂ W) (σ : Representation ℂ G W) (g : G) :
    matrixAction b σ g=LinearMap.toMatrix b b (σ g) := rfl

theorem representation_element_sum {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (k : MonoidAlgebra ℂ G) :
    σ.asAlgebraHom k=∑ g ∈ k.coeff.support,k.coeff g • σ g := by
  nth_rw 1 [← k.sum_coeff_single]
  simp only [Finsupp.sum,map_sum,Representation.asAlgebraHom_single]

theorem matrix_element_sum {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] (R : G →* Matrix Y Y ℂ)
    (k : MonoidAlgebra ℂ G) :
    MonoidAlgebra.lift ℂ _ G R k = ∑ g ∈ k.coeff.support,k.coeff g • R g := by
  nth_rw 1 [← k.sum_coeff_single]
  simp only [Finsupp.sum,map_sum,MonoidAlgebra.lift_single]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- The exact quotient in the progression count is needed for six alternating shifts. -/
theorem nonzero_product_pairs (d H B : ℕ) (s : Finset (ℤ × ℤ))
    (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B)
    (hs : ∀ u ∈ s, u.1 ∈ symmetricInterval H ∧ u.2 ∈ symmetricInterval H ∧ u.1*u.2 ≠ 0)
    (hc : ∀ u ∈ s, ∀ v ∈ s, (u.1*u.2) ≡ (v.1*v.2) [ZMOD d]) :
    s.card ≤ (2*H^2/d+1)*(2*B) := by
  let P (u : ℤ × ℤ) := u.1*u.2
  let W := s.image P
  have hw (w : ℤ) (h : w ∈ W) : w ≠ 0 ∧ w.natAbs ≤ H^2 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hy,hz⟩ := hs u hu
    exact ⟨hz, by simpa only [P,Int.natAbs_mul,sq] using Nat.mul_le_mul (symmetricInterval_iff.mp hx) (symmetricInterval_iff.mp hy)⟩
  have hW : W.card ≤ 2*H^2/d+1 := by
    apply same_class_card d (H^2) W (fun w h => symmetricInterval_iff.mpr (hw w h).2)
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact hc _ hu _ hv
  let enc (u : ℤ × ℤ) : Σ _ : ℤ, ℤ := ⟨P u,u.1⟩
  calc
    _ ≤ (W.sigma signedDivisors).card := by
      apply Finset.card_le_card_of_injOn enc
      · intro u hu
        exact Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem P hu, mem_signedDivisors (hs _ hu).2.2 (dvd_mul_right ..)⟩
      · intro u hu v _ he
        have hxy := congrArg Sigma.fst he
        have hx := congrArg (fun x : Σ _ : ℤ, ℤ => x.2) he
        change u.1 = v.1 at hx
        change u.1*u.2=v.1*v.2 at hxy
        rw [← hx] at hxy
        exact Prod.ext hx (mul_left_cancel₀ (mul_ne_zero_iff.mp (hs _ hu).2.2).1 hxy)
    _ = ∑ w ∈ W, (signedDivisors w).card := Finset.card_sigma _ _
    _ ≤ ∑ _w ∈ W, 2*B := Finset.sum_le_sum (fun w hw' => (card_signedDivisors w).trans
        (Nat.mul_le_mul_left _ (hB _ (Int.natAbs_pos.mpr (hw _ hw').1) (hw _ hw').2)))
    _ = W.card*(2*B) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hW

/-- Sum of gcds in a single primitive residue class, including composite divisors. -/
theorem primitive_class_gcd_sum (q d H : ℕ) (hq : 0 < q) (hdq : d ∣ q) (hH : H ≤ q) (s : Finset ℤ)
    (hs : s ⊆ symmetricInterval H) (hu : ∀ x ∈ s, d.Coprime x.natAbs)
    (hmod : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD d]) :
    (∑ x ∈ s, q.gcd x.natAbs) ≤ q.divisors.card*(3*(q/d)) := by
  have hd := Nat.pos_of_dvd_of_pos hdq hq
  have hde : d*(q/d)=q := Nat.mul_div_cancel' hdq
  have hpoint (x : ℤ) : q.gcd x.natAbs ≤ ∑ g ∈ q.divisors, if g ∣ x.natAbs then g else 0 := by
    have hg : q.gcd x.natAbs ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩
    simpa only [ite_eq_left (Nat.gcd_dvd_right q x.natAbs)] using
      (Finset.single_le_sum (s := q.divisors) (f := fun g => if g ∣ x.natAbs then g else 0) (fun _ _ => Nat.zero_le _) hg)
  have hcol (g : ℕ) (hg : g ∈ q.divisors) : (∑ x ∈ s, if g ∣ x.natAbs then g else 0) ≤ 3*(q/d) := by
    let T := s.filter fun x => g ∣ x.natAbs
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change T.card*g ≤ _
    obtain hz | hn := T.eq_empty_or_nonempty
    · simp [hz]
    obtain ⟨z,hz⟩ := hn
    have hcop : d.Coprime g := (hu z (Finset.mem_filter.mp hz).1).of_dvd_right (Finset.mem_filter.mp hz).2
    have hdg := hcop.mul_dvd_of_dvd_of_dvd hdq (Nat.dvd_of_mem_divisors hg)
    have hprod : d*g ≤ q := Nat.le_of_dvd hq hdg
    have hTc : T.card ≤ 2*H/(d*g)+1 := by
      apply same_class_card (d*g) H T (fun x hx => hs (Finset.mem_filter.mp hx).1)
      intro x hx y hy
      obtain ⟨hxs,hxg⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys,hyg⟩ := Finset.mem_filter.mp hy
      apply Int.modEq_iff_dvd.mpr
      apply Int.natCast_dvd.mpr
      apply hcop.mul_dvd_of_dvd_of_dvd
      · exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (hmod x hxs y hys))
      · exact Int.natCast_dvd.mp (dvd_sub (Int.natCast_dvd.mpr hyg) (Int.natCast_dvd.mpr hxg))
    apply Nat.le_of_mul_le_mul_right (c := d) _ hd
    calc
      T.card*g*d = T.card*(d*g) := by ring
      _ ≤ (2*H/(d*g)+1)*(d*g) := Nat.mul_le_mul_right _ hTc
      _ ≤ 2*H+d*g := by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
      _ ≤ 3*q := by omega
      _ = (3*(q/d))*d := by rw [show 3*(q/d)*d=3*(d*(q/d)) by ring,hde]
  calc
    _ ≤ ∑ x ∈ s, ∑ g ∈ q.divisors, if g ∣ x.natAbs then g else 0 := Finset.sum_le_sum fun x _ => hpoint x
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _g ∈ q.divisors, 3*(q/d) := Finset.sum_le_sum hcol
    _ = _ := by simp

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

abbrev ShiftPair := ℤ × ℤ
abbrev SixShifts := ShiftPair × ShiftPair × ShiftPair

def sixWordMatrix (q : ℕ) (z : SixShifts) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  stepMatrix (z.2.2.1 : ZMod q) * stepMatrix (z.2.1.1 : ZMod q) * stepMatrix (z.2.1.2 : ZMod q) *
  stepMatrix (z.2.2.2 : ZMod q) * stepMatrix (z.1.1 : ZMod q) * stepMatrix (z.1.2 : ZMod q)

def sixConditions (q : ℕ) (γ : ZMod q) (z : SixShifts) := let A := 1 - (z.2.1.1 : ZMod q)*(z.2.1.2 : ZMod q)
  A = γ*((z.1.1 : ZMod q)*(z.1.2 : ZMod q)-1) ∧
  (z.2.2.1 : ZMod q)*A+(z.2.1.2 : ZMod q) = γ*(z.1.1 : ZMod q) ∧
  (z.2.2.2 : ZMod q)*A+(z.2.1.1 : ZMod q) = γ*(z.1.2 : ZMod q)

def pairBox (H : ℕ) := symmetricInterval H ×ˢ symmetricInterval H
def sixBox (H : ℕ) := pairBox H ×ˢ (pairBox H ×ˢ pairBox H)

theorem six_scalar_relations (q : ℕ) (γ : ZMod q) (z : SixShifts)
    (h : sixWordMatrix q z = γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod q))) : sixConditions q γ z := by
  let X := (z.2.2.1 : ZMod q)
  let Y := (z.2.1.1 : ZMod q)
  let Z := (z.2.1.2 : ZMod q)
  let R := (z.2.2.2 : ZMod q)
  let U := (z.1.1 : ZMod q)
  let V := (z.1.2 : ZMod q)
  let A := stepMatrix X * stepMatrix Y * stepMatrix Z * stepMatrix R
  let B : Matrix (Fin 2) (Fin 2) (ZMod q) := !![-1,U;-V,U*V-1]
  have hB : stepMatrix U * stepMatrix V * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B,stepMatrix,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hh : A = γ • B := by
    calc
      A = A * (stepMatrix U * stepMatrix V * B) := by rw [hB,mul_one]
      _ = (A*stepMatrix U*stepMatrix V)*B := by simp only [mul_assoc]
      _ = _ := by change (sixWordMatrix q z)*B = _; rw [h,Matrix.smul_mul,one_mul]
  dsimp only [A] at hh
  rw [four_step_matrix] at hh
  have h01 := congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod q) => C 0 1) hh
  have h10 := congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod q) => C 1 0) hh
  have h11 := congrArg (fun C : Matrix (Fin 2) (Fin 2) (ZMod q) => C 1 1) hh
  simp [B] at h01 h10 h11
  change 1-Y*Z=γ*(U*V-1) ∧ X*(1-Y*Z)+Z=γ*U ∧ R*(1-Y*Z)+Y=γ*V
  exact ⟨h11, by linear_combination h01, by linear_combination -h10⟩

theorem six_box_pair {H : ℕ} {z : SixShifts} (hz : z ∈ sixBox H) :
    z.1 ∈ pairBox H ∧ z.2.1 ∈ pairBox H ∧ z.2.2 ∈ pairBox H := by simpa only [sixBox,Finset.mem_product] using hz

theorem six_factor_gcd {q : ℕ} [NeZero q] (v : ShiftPair) :
    (q.gcd (1-v.1*v.2).natAbs).Coprime v.1.natAbs := by
  let g := q.gcd (1-v.1*v.2).natAbs
  have hg : (g : ℤ) ∣ 1-v.1*v.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  let e := g.gcd v.1.natAbs
  have he1 : (e:ℤ) ∣ 1-v.1*v.2 := dvd_trans (by exact_mod_cast Nat.gcd_dvd_left g v.1.natAbs) hg
  have he2 : (e:ℤ) ∣ v.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have he3 : (e:ℤ) ∣ 1 := by simpa using dvd_add he1 (dvd_mul_of_dvd_left he2 v.2)
  exact Nat.dvd_one.mp (by exact_mod_cast he3 : e ∣ 1)

end BlomerPascadiResearch

end
