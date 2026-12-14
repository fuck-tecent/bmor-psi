import Conjectures.Goldbach.TgfqtLong.ReductionBounds

/-!
# Power sums with one sign over finite extensions

Construct the field lifts and the dual configuration, then transport the trace
identity to the complex numbers. Bound the number of terms using the rank data.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

abbrev Stone (p : ℕ) [Fact p.Prime] := ↥(padicValSubring p)
abbrev Resid (p : ℕ) [Fact p.Prime] := PadicResidueField p
abbrev inside (p : ℕ) [Fact p.Prime] := (padicValSubring p).subtype
def subFF (p d n : ℕ) [Fact p.Prime] : FF p d n →+* Resid p :=
  (padicResidueLift p).comp (FqSubfield p d n).subtype

theorem red_close {x : FF p d n} {y : Stone p}
    (h : subFF p d n x = padicRed p y) : ‖lift p d n x - inside p y‖ < 1 :=
  (padicRed_eq_iff p ⟨teichLift p x.val,norm_teichLift_le_one _⟩ y).mp
    ((padicRed_teichLift _).trans h)

open Topology Action

theorem radius_exists [Fintype I] [Fintype J] {a b : J → ℂ_[p]}
    (w : J → Index I) (h : ∀ j, ‖a j - b j‖ < 1) :
    ∃ r, (∀ j, good p r (total (w j))) ∧ near r a b w := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ j, t ^ (p * total (w j)) < maxDist p ∧
      ‖a j - b j‖ * t ^ (p * total (w j)) < 1 := by
    refine eventually_all.mpr fun j => ?_
    have h1 : Continuous fun t : ℝ => t ^ (p * total (w j)) := by fun_prop
    have h2 : Continuous fun t : ℝ => ‖a j - b j‖ * t ^ (p * total (w j)) := by fun_prop
    exact (h1.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high p))).and
      (h2.continuousWithinAt.eventually (gt_mem_nhds (by simpa using h j)))
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (hl.and hh).exists
  exact ⟨⟨t,ht⟩,fun j => (he j).1,fun j => (he j).2⟩

variable [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J] [Fintype U]
variable {A : Atlas p I J} {G : A.Geometry} (X : G.Tower)

include X in
theorem signed (hd : 0 < d) {a : U → ℂ_[p]} {w : U → I →₀ ℕ} (ha : Book.poly a w = A.whole)
    (x : I ⊕ U → FF p d 1) (hx : ∀ j, ‖lift p d 1 (x j) - Book.charges G.phase a j‖ < 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ (Fintype.card I + 1) *
      emb p (twisted x (Book.powers w) {none} n)) ((Fintype.card J).choose (Fintype.card I)) := by
  obtain ⟨r,hw,hb⟩ := radius_exists (Book.powers w) hx
  obtain ⟨l,h,hr⟩ := Book.reduction X ha r
  obtain ⟨k,hk,z,hz⟩ := (Wide.reduce h X.odd hd (x:=x) hw hb hr).traces
  rw [Fintype.card_option] at hz
  exact ⟨k,hk.trans (Book.quota_le G),z,hz⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

def psi (p d n : ℕ) [Fact p.Prime] : AddChar (FF p d n) ℂ where
  toFun x := emb p (EvalSum.add p d n x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul,map_mul]

theorem psi_apply (x : FF p d n) : psi p d n x = emb p (EvalSum.add p d n x) := rfl

theorem psi_prim (p d n : ℕ) [Fact p.Prime] : (psi p d n).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro h
  apply canonicalAddChar_ne_one p d n dworkTheta_one_pow_p dworkTheta_one_ne_one
  ext x
  apply (emb p).injective
  change psi p d n x = emb p 1
  rw [h,map_one];rfl

theorem odd_ff (ho : Odd p) (d n : ℕ) : Odd (Fintype.card (FF p d n)) := by
  obtain ⟨k,_,hk⟩ := FiniteField.card (FF p d n) p
  rw [hk];exact ho.pow

def gauss (p d n : ℕ) [Fact p.Prime] := Fourier.gauss (psi p d n)

def joint [Fintype I] (D : MvPolynomial I (FF p d 1)) (g : I → FF p d 1) (n : ℕ) :=
  ∑ x : I → FF p d n, (chi (eval₂Hom (fqSubfieldIncl p d n) x D):ℂ) *
    psi p d n (∑ i, fqSubfieldIncl p d n (g i) * x i)

variable [Fintype I]
def glyph (p : ℕ) [Fact p.Prime] (D : MvPolynomial I (Stone p)) (g : I → FF p d 1)
    (f : MvPolynomial I (FF p d 1)) : I ⊕ ↥D.support → FF p d 1 :=
  Sum.elim g (fun i => f.coeff i.val)

def stamp (R : Type) [CommSemiring R] (D : MvPolynomial I R) :
    I ⊕ ↥D.support → Book.Word I := Book.powers fun i => i.val

omit [Fintype I] in
theorem cp_poly (D : MvPolynomial I (Stone p)) :
    Book.poly (fun j : ↥D.support => inside p (D.coeff j.val)) (fun i => i.val) =
      MvPolynomial.map (inside p) D := by
  unfold Book.poly
  rw [← Finset.attach_eq_univ, sum_attach (f:=fun j => monomial j (inside p (D.coeff j)))]
  conv => rhs; rw [D.as_sum,map_sum]
  exact sum_congr rfl fun j _ => (map_monomial ..).symm

omit [Fintype I] in
theorem sup_poly {D : MvPolynomial I (Stone p)} {f : MvPolynomial I (FF p d 1)}
    (h : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) D) :
    f = ∑ j : ↥D.support, monomial j.val (f.coeff j.val) := by
  rw [← Finset.attach_eq_univ, sum_attach (f:=fun j => monomial j (f.coeff j))]
  conv => lhs; rw [f.as_sum]
  have hh (j : I →₀ ℕ) (hj : j ∈ f.support) : j ∈ D.support := by
    have he := congrArg (fun F : MvPolynomial I (Resid p) => F.coeff j) h
    simp only [coeff_map] at he
    exact mem_support_iff.mpr fun hn => mem_support_iff.mp hj ((subFF p d 1).injective
      (by rw [he,hn,map_zero,map_zero]))
  apply sum_subset hh
  intro j _ hj
  rw [notMem_support_iff.mp hj,map_zero]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

variable [Fintype I] {D : MvPolynomial I (Stone p)} {f : MvPolynomial I (FF p d 1)}
variable (h : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) D)
    (g : I → FF p d 1)

open EvalSum.Action

theorem coord_prod {K : Type} [CommMonoid K] (x : Option I → K) (i : I) :
    (∏ j, (x j)^(coord (some i) j)) = x (some i) := by
  rw [prod_eq_single (some i)]
  · simp [coord]
  · exact fun j _ hj => by simp [coord,hj]
  · simp

include h in
theorem glyph_poly (x : Option I → FF p d n) :
    EvalSum.poly (glyph p D g f) (stamp _ D) x =
      (∑ i, fqSubfieldIncl p d n (g i) * x (some i)) +
        eval₂Hom (fqSubfieldIncl p d n) (fun i => x (some i)) f * x none := by
  rw [EvalSum.poly,Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun i _ => congrArg (fqSubfieldIncl p d n (g i) * ·) (coord_prod x i)
  conv => rhs; rw [sup_poly h,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  change fqSubfieldIncl p d n (f.coeff j.val) * (∏ i, (x i)^(Book.pair 1 j.val i)) = _
  rw [Fintype.prod_option,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  change _ * (x none ^ 1 * ∏ i, (x (some i)) ^ (j.val i)) = _
  ring

include h in
theorem expand_twisted (n : ℕ) :
    emb p (twisted (glyph p D g f) (stamp _ D) {none} n) =
      ∑ x : I → FF p d n, ∑ v : FF p d n,
        (chi v:ℂ) * psi p d n ((∑ i, fqSubfieldIncl p d n (g i) * x i) +
          eval₂Hom (fqSubfieldIncl p d n) x f * v) := by
  rw [twisted,map_sum,sum_comm,← Fintype.sum_prod_type']
  let : DecidableEq (Option I) := Classical.typeDecidableEq _
  refine Fintype.sum_equiv (Equiv.piOptionEquivProd (β:=fun _ => FF p d n)) _ _ fun x => ?_
  rw [Equiv.piOptionEquivProd_apply,map_mul,glyph_poly h,Fintype.prod_option]
  simp [EvalSum.sign,chi,psi_apply]

include h in
theorem glyph_gauss (ho : Odd p) (n : ℕ) :
    emb p (twisted (glyph p D g f) (stamp _ D) {none} n) =
      joint f g n * gauss p d n := by
  rw [expand_twisted h,joint,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [gauss,mul_right_comm,Fourier.gauss_change (odd_ff ho d n),sum_mul]
  exact sum_congr rfl fun j _ => by rw [AddChar.map_add_eq_mul];ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

variable [Fintype I] {D : MvPolynomial I (Stone p)} {f : MvPolynomial I (FF p d 1)}
variable (h : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) D)
    (g : I → FF p d 1)

variable [Fintype J] [LinearOrder I] [LinearOrder J]
variable {A : Atlas p I J} {G : A.Geometry} (X : G.Tower)

include X h in
theorem as_powers (hd : 0 < d) (hD : MvPolynomial.map (inside p) D = A.whole)
    (hg : ∀ i, ‖lift p d 1 (g i) - G.phase i‖ < 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ (Fintype.card I + 1) * (joint f g n * gauss p d n))
      ((Fintype.card J).choose (Fintype.card I)) := by
  have he := (cp_poly D).trans hD
  have hv : ∀ j, ‖lift p d 1 (glyph p D g f j) -
      Book.charges G.phase (fun i : ↥D.support => inside p (D.coeff i.val)) j‖ < 1 := by
    rintro (i|i)
    · exact hg i
    have hh := congrArg (fun F : MvPolynomial I (Resid p) => F.coeff i.val) h
    simp only [coeff_map] at hh
    exact red_close hh
  obtain ⟨k,hk,z,hz⟩ := signed X hd he (glyph p D g f) hv
  exact ⟨k,hk,z,fun n hn => by dsimp only;rw [← glyph_gauss h g X.odd];exact hz n hn⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family

theorem supply_tower [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]
    {A : Atlas p I J} (G : A.Geometry) (ho : Odd p)
    {K : Type} [Field K] (v : J → I → K) (b : I → K)
    (hv : Submodule.span K (Set.range v) = ⊤)
    (hn : G.nodes = resonant K v b)
    (hi : ∀ S ∈ A.sets, LinearIndepOn K v (S:Set J)) : Nonempty G.Tower := by
  obtain ⟨H,P,hH,hP,hf,hk,he,hb,_⟩ := Family.active p v b hv
  rw [Module.finrank_pi] at hf
  rw [← hn] at hH hP hf hb
  have hu : G.raised := by
    intro S hs T ht hst
    rw [hn] at hs ⊢
    exact res_mem.mpr ⟨hi T ht,Family.mono K v hst (res_mem.mp hs).2⟩
  exact ⟨G.window_exists.some,⟨hu,H,P,hH,hP,hf,hk,he,hb⟩,ho⟩

def hollow (p : ℕ) [Fact p.Prime] : Atlas p (Fin 0) (Fin 0) where
  ℓ := 0
  good j := Fin.elim0 j
  ne j := Fin.elim0 j
  sets := univ
  coord _ := {
    L := 0
    back := 0
    good i := Fin.elim0 i
    rev i := Fin.elim0 i
    left i := Fin.elim0 i
    right i := Fin.elim0 i
    place := id
    orig := id
    mono := strictMono_id.strictMonoOn _
    valid _ _ := rfl
    corr _ _ := rfl
    outer j := Fin.elim0 j }
  reduce _ h := (h (mem_univ _)).elim

def still (p : ℕ) [Fact p.Prime] : (hollow p).Geometry where
  u := 0
  a := 0
  b := 0
  phase := 0
  slope := 0
  norm_u j := Fin.elim0 j
  norm_a _ i := Fin.elim0 i
  norm_b _ i := Fin.elim0 i
  norm_slope _ i := Fin.elim0 i
  dL _ i := Fin.elim0 i
  dell j := Fin.elim0 j
  dual _ i := Fin.elim0 i
  phase_eq i := Fin.elim0 i
  depend _ j := Fin.elim0 j

theorem blank (ho : Odd p) : Nonempty (still p).Tower := by
  let v : Fin 0 → Fin 0 → ℂ := 0
  have hi (S : Finset (Fin 0)) : LinearIndepOn ℂ v (S : Set (Fin 0)) := by
    exact linearIndependent_empty_type
  apply supply_tower (still p) ho v 0 _ _ (fun S _ => hi S)
  · exact Subsingleton.elim _ _
  ext S
  rw [res_mem,Atlas.Geometry.nodes,mem_filter]
  exact ⟨fun _ => ⟨hi S,Submodule.zero_mem _⟩,fun _ =>
    ⟨mem_univ _,mem_univ _,fun i => Fin.elim0 i⟩⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

theorem gauss_ne (ho : Odd p) (d n : ℕ) : gauss p d n ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [gauss,Fourier.gauss_product (odd_ff ho d n) (psi_prim ..)]
  positivity

theorem blank_traces (ho : Odd p) (hd : 0 < d) :
    Sign.Traces (fun n => -gauss p d n) 1 := by
  obtain ⟨X⟩ := blank ho
  let D : MvPolynomial (Fin 0) (Stone p) := 1
  let f : MvPolynomial (Fin 0) (FF p d 1) := 1
  have he : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) D := by
    simp [f,D]
  have h1 : MvPolynomial.map (inside p) D = (hollow p).whole := by simp [Atlas.whole,D]
  have hh := as_powers he (0 : Fin 0 → FF p d 1) X hd h1 (fun i => Fin.elim0 i)
  have hj (n) : joint f 0 n = 1 := by
    simp [f,joint,chi]
  simpa only [hj,one_mul,Fintype.card_fin,zero_add,pow_one,neg_one_mul,Nat.choose_zero_right] using hh

theorem hd_gauss (ho : Odd p) (hd : 0 < d) (hn : 0 < n) :
    -gauss p d n = (-gauss p d 1)^n := by
  obtain ⟨m,hm,y,hy⟩ := blank_traces ho hd
  interval_cases m
  · have he := hy 1 one_pos
    simp [Euler.tracePow,gauss_ne ho] at he
  have he : ∀ r, 0 < r → -gauss p d r = y 0 ^ r := by
    simpa [Euler.tracePow] using hy
  rw [he n hn,he 1 one_pos,pow_one]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

variable [Fintype I] {D : MvPolynomial I (Stone p)} {f : MvPolynomial I (FF p d 1)}
variable (h : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) D)
    (g : I → FF p d 1)

theorem divide_trace {s t : ℕ → ℂ} {y : ℂ} (hy : y ≠ 0) (ht : Sign.Traces t m)
    (hs : ∀ n, 0 < n → s n * y^n = t n) : Sign.Traces s m := by
  obtain ⟨k,hk,z,hz⟩ := ht
  refine ⟨k,hk,fun i => z i / y,fun r hr => ?_⟩
  simp only [Euler.tracePow,div_pow,← Finset.sum_div]
  exact (eq_div_iff (pow_ne_zero _ hy)).mpr ((hs r hr).trans (hz r hr))

variable [Fintype J] [LinearOrder I] [LinearOrder J]
variable {A : Atlas p I J} {G : A.Geometry} (X : G.Tower)

include X h in
theorem direct (hd : 0 < d) (hD : MvPolynomial.map (inside p) D = A.whole)
    (hg : ∀ i, ‖lift p d 1 (g i) - G.phase i‖ < 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ (Fintype.card I) * joint f g n)
      ((Fintype.card J).choose (Fintype.card I)) := by
  apply divide_trace (neg_ne_zero.mpr (gauss_ne X.odd d 1)) (as_powers h g X hd hD hg)
  intro r hr
  rw [← hd_gauss X.odd hd hr,pow_succ]
  ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix
variable [Fintype I] {R S : Type} [CommRing R] [CommRing S]

def plane (v : I → R) (a : R) : MvPolynomial I R :=
  C a + ∑ i, C (v i) * X i

theorem plane_map (σ : R →+* S) (v : I → R) (a : R) :
    MvPolynomial.map σ (plane v a) = plane (σ ∘ v) (σ a) := by
  simp [plane]

theorem plane_eval (σ : R →+* S) (v : I → R) (a : R) (x : I → S) :
    eval₂Hom σ x (plane v a) = σ a + (σ ∘ v) ⬝ᵥ x := by
  simp [plane,dotProduct]

theorem plane_bind (v : I → R) (a : R) (M : Matrix I I R) (b : I → R) :
    bind₁ (fun i => plane (M i) (b i)) (plane v a) =
      plane (v ᵥ* M) (a+v ⬝ᵥ b) := by
  simp only [plane,map_add,map_sum,map_mul,bind₁_C_right,bind₁_X_right,mul_add,mul_sum,
    sum_add_distrib,← mul_assoc,vecMul_apply,col_apply,dotProduct,sum_mul]
  rw [add_assoc, sum_comm (f:=fun i j => C (v i) * C (M i j) * X j)]

theorem plane_coord [DecidableEq I] (i : I) :
    plane ((1:Matrix I I R) i) 0 = X i := by
  simp [plane,Matrix.one_apply,ite_mul]

theorem plane_diff (v : I → R) (a : R) (i : I) :
    pderiv i (plane v a) = C (v i) := by
  simp [plane,Derivation.leibniz,pderiv_X,Pi.single_apply,mul_ite]

theorem plane_cut (T : Finset I) (v : I → ℂ_[p]) (a : ℂ_[p]) :
    remove T (plane v a) = plane (fun i => if i ∈ T then 0 else v i) a := by
  simp only [plane,remove,map_add,map_sum,map_mul,bind₁_C_right,bind₁_X_right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ T <;> simp [h]

theorem plane_zero {v : I → R} {a : R} (h : plane v a = 0) : v = 0 ∧ a = 0 := by
  have he : v = 0 := by
    funext i
    apply C_injective (σ:=I)
    rw [← plane_diff v a i,h,map_zero,Pi.zero_apply,map_zero]
  subst v
  exact ⟨rfl,by simpa [plane] using h⟩

theorem stone_le (x : Stone p) : ‖inside p x‖ ≤ 1 := x.property

theorem stone_unit {x : Stone p} (h : padicRed p x ≠ 0) : IsUnit x := by
  have he : ‖inside p x‖ = 1 :=
    (stone_le x).antisymm (not_lt.mp fun hl => h ((padicRed_eq_zero_iff p x).mpr hl))
  let y : Stone p := ⟨(inside p x)⁻¹,show ‖(inside p x)⁻¹‖ ≤ 1 by rw [norm_inv,he,inv_one]⟩
  refine IsUnit.of_mul_eq_one y ?_
  exact Subtype.ext (mul_inv_cancel₀ (show inside p x ≠ 0 from norm_ne_zero_iff.mp
    (by rw [he];exact one_ne_zero)))

def rows (σ : R →+* S) (v : J → I → R) := fun j i => σ (v j i)

theorem dot_map (σ : R →+* S) (a b : I → R) :
    σ (a ⬝ᵥ b) = (σ ∘ a) ⬝ᵥ (σ ∘ b) := by simp [dotProduct]

theorem vec_map (σ : R →+* S) (v : I → R) (M : Matrix I I R) :
    σ ∘ (v ᵥ* M) = (σ ∘ v) ᵥ* (M.map σ) := by
  funext i; simp [vecMul_apply,dotProduct]

omit [Fintype I] in
theorem row_map (σ : R →+* S) (M : Matrix I I R) (i : I) :
    σ ∘ M i = (M.map σ) i := rfl

theorem stone_rows (u : J → I → Stone p) (j : J) :
    ‖rows (inside p) u j‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => stone_le _

def panel (v : I → Stone p) (a : Stone p) :=
  plane (inside p ∘ v) (inside p a)

theorem panel_tame (v : I → Stone p) (a : Stone p) : Tame (panel v a) 1 1 := by
  refine (Tame.const (stone_le _)).add (Tame.tsum _ _ zero_le_one fun i _ => ?_)
  rw [← smul_eq_C_mul]
  exact (Tame.variable' i).scale (stone_le _)

theorem behind (v : I → Stone p) (a : Stone p) (M : Matrix I I (Stone p)) (b : I → Stone p) :
    bind₁ (fun i => panel (M i) (b i)) (panel v a) =
      panel (v ᵥ* M) (a+v ⬝ᵥ b) := by
  unfold panel
  simp_rw [row_map]
  rw [plane_bind,vec_map,map_add,dot_map];rfl

variable [LinearOrder I]

theorem turn {M N : Matrix I I (Stone p)} {b c : I → Stone p}
    (hm : M*N = 1) (hb : b+M *ᵥ c = 0) (i : I) :
    bind₁ (fun j => panel (N j) (c j)) (panel (M i) (b i)) = X i := by
  rw [behind]
  change panel ((M*N) i) ((b+M *ᵥ c) i) = _
  rw [hm,hb,panel,Pi.zero_apply,map_zero,row_map,Matrix.map_one,plane_coord] <;> simp

theorem dual_norm {M N : Matrix I I (Stone p)} (hm : M*N = 1) :
    paired (rows (inside p) M) (rows (inside p) N.transpose) univ univ := by
  intro i _ j _
  change (inside p ∘ M i) ⬝ᵥ (inside p ∘ N.col j) = _
  rw [← dot_map]
  change inside p ((M*N) i j) = _
  rw [hm,Matrix.one_apply,apply_ite (inside p),map_one,map_zero]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

omit [LinearOrder J] in
theorem row_span {M N : Matrix I I K} (hm : M*N = 1) (hn : N*M = 1)
    {j : J → I} (hj : ∀ s ∈ T, M (j s) = v s) (a : I → K) :
    a ∈ flat K v T ↔ ∀ i ∉ T.image j, (a ᵥ* N) i = 0 := by
  constructor
  · intro h i hi
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,hs,rfl⟩ := hx
      rw [← hj s hs]
      change (M*N) (j s) i = _
      rw [hm,Matrix.one_apply,ite_eq_right (fun e => hi (mem_image.mpr ⟨s,hs,e⟩))]
    | zero => rw [zero_vecMul];rfl
    | add x y _ _ hx hy => rw [add_vecMul,Pi.add_apply,hx,hy,add_zero]
    | smul c x _ hx => rw [smul_vecMul,Pi.smul_apply,hx,smul_zero]
  · intro he
    have ha : (a ᵥ* N) ᵥ* M = a := by rw [vecMul_vecMul,hn,vecMul_one]
    rw [← ha,vecMul_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ T.image j
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      rw [hj s hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v hs))
    rw [he _ hi,zero_smul]
    exact Submodule.zero_mem _

omit [LinearOrder J] in
theorem transport_span {M N : Matrix I I (Stone p)} (hm : M*N = 1) (hn : N*M = 1)
    {j : J → I} {u : J → I → Stone p} (hj : ∀ s ∈ T, M (j s) = u s)
    (σ : Stone p →+* K) (a : I → Stone p) :
    σ ∘ a ∈ flat K (rows σ u) T ↔ ∀ i ∉ T.image j, σ ((a ᵥ* N) i) = 0 := by
  have h1 : M.map σ * N.map σ = 1 := by rw [← Matrix.map_mul,hm,Matrix.map_one] <;> simp
  have h2 : N.map σ * M.map σ = 1 := by rw [← Matrix.map_mul,hn,Matrix.map_one] <;> simp
  have he (s) (hs : s ∈ T) : (M.map σ) (j s) = rows σ u s := by
    rw [← row_map,hj s hs];rfl
  rw [row_span h1 h2 he,← vec_map]
  rfl

omit [LinearOrder I] [LinearOrder J] [Fintype I] in
theorem small_iff (x : Stone p) :
    ‖inside p x‖ ≠ 1 ↔ padicRed p x = 0 := by
  rw [padicRed_eq_zero_iff]
  exact ⟨fun h => lt_of_le_of_ne (stone_le x) h,fun h => ne_of_lt h⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

structure Tile (u : J → I → Stone p) (T : Finset J) where
  orig : I → J
  slot : J → I
  mono : StrictMonoOn slot (T : Set J)
  link : ∀ j ∈ T, orig (slot j) = j
  MM : Matrix I I (Stone p)
  NN : Matrix I I (Stone p)
  tie : ∀ i, MM i = u (orig i)
  fw : MM * NN = 1
  bw : NN * MM = 1

theorem unit_of_rows {M : Matrix I I K} (h : LinearIndependent K M.row) :
    M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

theorem stone_matrix {M : Matrix I I (Stone p)}
    (h : LinearIndependent (Resid p) (M.map (padicRed p)).row) :
    IsUnit M.det := by
  apply stone_unit
  rw [RingHom.map_det]
  exact unit_of_rows h

variable [Fintype J]

omit [LinearOrder I] [LinearOrder J] in
theorem extend_index (hv : Submodule.span K (Set.range v) = ⊤)
    (ht : LinearIndepOn K v (T:Set J)) :
    ∃ B : Finset J, LinearIndepOn K v (B:Set J) ∧ T ⊆ B ∧ B.card = Fintype.card I := by
  have he : T ∈ resonant K v 0 := res_mem.mpr ⟨ht,Submodule.zero_mem _⟩
  obtain ⟨U,hU,h1,_,h2⟩ := expand_to he (subset_univ _) (by simpa [flat] using hv)
  rw [Module.finrank_pi] at h2
  exact ⟨U,(res_mem.mp hU).1,h1,h2⟩

theorem tile_exists [Nonempty I] {u : J → I → Stone p}
    (hu : Submodule.span (Resid p) (Set.range (rows (padicRed p) u)) = ⊤)
    (ht : LinearIndepOn (Resid p) (rows (padicRed p) u) (T:Set J)) :
    Nonempty (Tile u T) := by
  obtain ⟨B,hB,h1,h2⟩ := extend_index hu ht
  let e : I ≃o B := (Fintype.orderIsoFinOfCardEq I rfl).symm.trans (B.orderIsoOfFin h2)
  let i₀ : I := Classical.arbitrary _
  let slot (j : J) : I := if h : j ∈ B then e.symm ⟨j,h⟩ else i₀
  have he (j) (hj : j ∈ T) : slot j = e.symm ⟨j,h1 hj⟩ := dite_eq_left (h1 hj)
  let M := Matrix.of (fun i => u (e i).val)
  have hi : LinearIndependent (Resid p) (M.map (padicRed p)).row :=
    hB.linearIndependent.comp e e.injective
  have hm := stone_matrix hi
  refine ⟨fun i => (e i).val,slot,?_,?_,M,M⁻¹,fun _ => rfl,
    Matrix.mul_nonsing_inv M hm,Matrix.nonsing_inv_mul M hm⟩
  · intro x hx y hy hxy
    rw [he x hx,he y hy]
    exact e.symm.strictMono (show (⟨x,h1 hx⟩:B) < ⟨y,h1 hy⟩ from hxy)
  intro x hx
  rw [he x hx,e.apply_symm_apply]

end Glass

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

def clean (v : J → I → K) (b : J → K) :=
  ∀ (S : Finset J) (x : I → K), (∀ j ∈ S, b j + v j ⬝ᵥ x = 0) →
    LinearIndepOn K v (S : Set J)

def stable (u : J → I → Stone p) :=
  ∀ S : Finset J, LinearIndepOn ℂ_[p] (rows (inside p) u) (S : Set J) →
    LinearIndepOn (Resid p) (rows (padicRed p) u) (S : Set J)

def reaches (u : J → I → Stone p) :=
  Submodule.span (Resid p) (Set.range (rows (padicRed p) u)) = ⊤

def normal (u : J → I → Stone p) (b : J → Stone p) :=
  clean (rows (padicRed p) u) (padicRed p ∘ b)

def sheets (u : J → I → Stone p) (b : J → Stone p) := fun j => panel (u j) (b j)

namespace Tile
variable {u : J → I → Stone p} (E : Tile u T) (b : J → Stone p)

def stop := b ∘ E.orig
def start := - E.NN *ᵥ (E.stop b)

theorem start_zero : E.stop b + E.MM *ᵥ E.start b = 0 := by
  rw [start,neg_mulVec,mulVec_neg,mulVec_mulVec,E.fw,one_mulVec,add_neg_cancel]

theorem stop_zero : E.start b + E.NN *ᵥ E.stop b = 0 := by
  rw [start,neg_mulVec,neg_add_cancel]

theorem rule (j : J) (hj : j ∈ T) : E.MM (E.slot j) = u j := by
  rw [E.tie,E.link _ hj]

theorem stone_zero (j : J) (hj : j ∈ T) :
    b j + u j ⬝ᵥ E.start b = 0 := by
  have he := congrFun (E.start_zero b) (E.slot j)
  change b (E.orig (E.slot j)) + E.MM (E.slot j) ⬝ᵥ E.start b = 0 at he
  rw [E.rule j hj,E.link _ hj] at he
  exact he

theorem span_rule (σ : Stone p →+* K) (a : I → Stone p) :
    σ ∘ a ∈ flat K (rows σ u) T ↔ ∀ i ∉ T.image E.slot, σ ((a ᵥ* E.NN) i) = 0 :=
  transport_span E.fw E.bw E.rule σ a

include E in
theorem indep_at (σ : Stone p →+* K) :
    LinearIndepOn K (rows σ u) (T : Set J) := by
  have h : IsUnit (E.MM.map σ) :=
    IsUnit.of_mul_eq_one (E.NN.map σ) (by rw [← Matrix.map_mul,E.fw,Matrix.map_one] <;> simp)
  have hi := (Matrix.linearIndependent_row_iff_isUnit.mpr h).comp
    (fun j : (T:Set J) => E.slot j) (fun x y e =>
      Subtype.ext (E.mono.injOn x.property y.property e))
  have he : (E.MM.map σ).row ∘ (fun j : (T:Set J) => E.slot j) =
      fun j : (T:Set J) => rows σ u j := by
    funext j
    change σ ∘ E.MM (E.slot j) = _
    rw [E.rule _ j.property];rfl
  rw [he] at hi
  exact hi
end Tile

end Glass

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

namespace Tile
variable {u : J → I → Stone p} (E : Tile u T) (b : J → Stone p)

def front (i : I) := panel (E.MM i) (E.stop b i)
def back (i : I) := panel (E.NN i) (E.start b i)

theorem red_zero (j : J) (hj : j ∈ T) :
    padicRed p (b j) + rows (padicRed p) u j ⬝ᵥ (padicRed p ∘ E.start b) = 0 := by
  change _ + (padicRed p ∘ u j) ⬝ᵥ _ = 0
  rw [← dot_map,← map_add,E.stone_zero b _ hj,map_zero]

theorem detect (hn : normal u b) {j : J} (hj : j ∉ T)
    (hh : rows (padicRed p) u j ∈ flat (Resid p) (rows (padicRed p) u) T) :
    padicRed p (b j + u j ⬝ᵥ E.start b) ≠ 0 := by
  intro he
  have hi : LinearIndepOn (Resid p) (rows (padicRed p) u) (↑(insert j T) : Set J) := by
    refine hn _ (padicRed p ∘ E.start b) fun s hs => ?_
    rcases mem_insert.mp hs with rfl|h
    · rw [map_add,dot_map] at he
      exact he
    exact E.red_zero _ _ h
  rw [coe_insert] at hi
  exact ((linearIndepOn_insert (show j ∉ (T:Set J) from hj)).mp hi).2 hh

theorem outside (hn : normal u b) {j : J} (hj : j ∉ T) :
    remove (T.image E.slot) (bind₁ (E.back b) (sheets u b j)) ≠ 0 := by
  intro he
  unfold sheets back at he
  rw [behind,panel,plane_cut] at he
  obtain ⟨h,h'⟩ := plane_zero he
  have hi : rows (padicRed p) u j ∈ flat (Resid p) (rows (padicRed p) u) T := by
    apply (E.span_rule (padicRed p) (u j)).mpr
    intro i hi
    have hz := congrFun h i
    rw [ite_eq_right hi,Function.comp_apply] at hz
    have hz' : (u j ᵥ* E.NN) i = 0 := Subtype.ext hz
    rw [hz',map_zero]
  apply E.detect b hn hj hi
  rw [show b j + u j ⬝ᵥ E.start b = 0 from Subtype.ext h',map_zero]

def localize (hn : normal u b) : Locale (sheets u b) T where
  L := E.front b
  back := E.back b
  good _ := panel_tame ..
  rev _ := panel_tame ..
  left := turn E.bw (E.stop_zero b)
  right := turn E.fw (E.start_zero b)
  place := E.slot
  orig := E.orig
  mono := E.mono
  valid := E.link
  corr j h := by rw [front,E.rule _ h,stop,Function.comp_apply,E.link _ h];rfl
  outer _ h := E.outside b hn h

theorem reconstruct (v : I → Stone p) (c : Stone p) :
    bind₁ (E.front b) (panel (v ᵥ* E.NN) (c + v ⬝ᵥ E.start b)) = panel v c := by
  unfold front
  rw [behind,vecMul_vecMul,E.bw,vecMul_one,start,neg_mulVec,dotProduct_neg,
    dotProduct_mulVec,add_assoc,neg_add_cancel,add_zero]

theorem as_sum {j : J} (h : rows (inside p) u j ∈ flat ℂ_[p] (rows (inside p) u) T) :
    sheets u b j =
      C (inside p (b j + u j ⬝ᵥ E.start b)) +
        ∑ t ∈ T, inside p ((u j ᵥ* E.NN) (E.slot t)) • sheets u b t := by
  have hs := (E.span_rule (inside p) (u j)).mp h
  have he := E.reconstruct b (u j) (b j)
  conv => lhs; rw [sheets,← he]
  rw [panel,plane,map_add,map_sum,bind₁_C_right]
  congr 1
  rw [← sum_subset (subset_univ (T.image E.slot)) (by
    intro i _ hi;rw [Function.comp_apply,hs i hi,map_zero,zero_mul,map_zero]),
    sum_image E.mono.injOn]
  exact sum_congr rfl fun t ht => by
    rw [map_mul,bind₁_C_right,bind₁_X_right,front,E.rule t ht,stop,Function.comp_apply,
      Function.comp_apply,E.link t ht,smul_eq_C_mul];rfl

include E in
theorem settle (hn : normal u b) {j : J} (hj : j ∉ T)
    (hh : rows (padicRed p) u j ∈ flat (Resid p) (rows (padicRed p) u) T)
    (hc : rows (inside p) u j ∈ flat ℂ_[p] (rows (inside p) u) T) :
    ∃ c : J → ℂ_[p], (∀ k, ‖c k‖ ≤ 1) ∧
      ∑ k ∈ insert j T, c k • sheets u b k = 1 := by
  let d := b j + u j ⬝ᵥ E.start b
  obtain ⟨a,ha⟩ : ∃ a, a*d = 1 := by
    have h : IsUnit d := stone_unit (E.detect b hn hj hh)
    exact ⟨↑h.unit⁻¹,h.val_inv_mul⟩
  let c (k : J) := if k = j then 1 else -((u j ᵥ* E.NN) (E.slot k))
  refine ⟨fun k => inside p (a * c k),fun k => stone_le _,?_⟩
  simp only [map_mul,mul_smul,← Finset.smul_sum]
  rw [sum_insert hj,show c j = 1 from ite_eq_left rfl,map_one,one_smul,E.as_sum b hc]
  have he : ∑ k ∈ T, inside p (c k) • sheets u b k =
      -(∑ k ∈ T, inside p ((u j ᵥ* E.NN) (E.slot k)) • sheets u b k) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [show c k = _ from ite_eq_right (show k ≠ j by rintro rfl;exact hj hk),map_neg,neg_smul]
  rw [he,add_neg_cancel_right,smul_eq_C_mul,← map_mul,← map_mul,ha,map_one,map_one]

end Tile

end Glass

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

variable [Fintype J] [Nonempty I] {u : J → I → Stone p} {b : J → Stone p}

structure Garden (u : J → I → Stone p) (b : J → Stone p) : Prop where
  span : reaches u
  fixed : stable u
  neat : normal u b

namespace Garden
variable (H : Garden u b)

include H
theorem cp_mem (hi : LinearIndepOn (Resid p) (rows (padicRed p) u) (T:Set J))
    {j : J} (h : ¬LinearIndepOn (Resid p) (rows (padicRed p) u) (↑(insert j T) : Set J)) :
    rows (inside p) u j ∈ flat ℂ_[p] (rows (inside p) u) T := by
  by_contra hn
  apply h
  apply H.fixed
  rw [coe_insert]
  exact ((tile_exists H.span hi).some.indep_at (inside p)).insert hn

theorem cut (S : Finset J)
    (h : ¬LinearIndepOn (Resid p) (rows (padicRed p) u) (S : Set J)) :
    ∃ c : J → ℂ_[p], (∀ k, ‖c k‖ ≤ 1) ∧ ∑ k ∈ S, c k • sheets u b k = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    exact (h (by simp)).elim
  | @insert j T hj ih =>
    by_cases hi : LinearIndepOn (Resid p) (rows (padicRed p) u) (T : Set J)
    · have hh : rows (padicRed p) u j ∈ flat (Resid p) (rows (padicRed p) u) T := by
        by_contra hn
        apply h
        rw [coe_insert]
        exact hi.insert hn
      exact (tile_exists H.span hi).some.settle b H.neat hj hh (H.cp_mem hi h)
    obtain ⟨c,hc,he⟩ := ih hi
    refine ⟨fun i => if i = j then 0 else c i,fun i => ?_,?_⟩
    · dsimp only
      split
      next => simp
      next => exact hc _
    dsimp only
    rw [sum_insert hj,ite_eq_left rfl,zero_smul,zero_add,← he]
    refine sum_congr rfl fun i hi => ?_
    rw [ite_eq_right (show i ≠ j by rintro rfl;exact hj hi)]

theorem ne (j : J) : sheets u b j ≠ 0 := by
  have hi : LinearIndepOn (Resid p) (rows (padicRed p) u) (↑(∅:Finset J) : Set J) := by simp
  have he := (tile_exists H.span hi).some.outside b H.neat (notMem_empty j)
  intro h
  rw [h,map_zero,map_zero] at he
  exact he rfl
end Garden

end Glass

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

variable [Fintype J] [Nonempty I] {u : J → I → Stone p} {b : J → Stone p}

namespace Garden
variable (H : Garden u b)

def faces (u : J → I → Stone p) := univ.filter (fun T : Finset J =>
  LinearIndepOn (Resid p) (rows (padicRed p) u) (T:Set J))

omit [Nonempty I] [LinearOrder I] [Fintype I] [LinearOrder J] in
theorem mem_faces : T ∈ faces u ↔
    LinearIndepOn (Resid p) (rows (padicRed p) u) (T:Set J) := by simp [faces]

def block (s : ↥(faces u)) : Tile u s.val :=
  (tile_exists H.span (mem_faces.mp s.property)).some

def chart : Atlas p I J where
  ℓ := sheets u b
  good _ := panel_tame ..
  ne := H.ne
  sets := faces u
  coord s := (H.block s).localize b H.neat
  reduce T h := H.cut T (mt mem_faces.mpr h)

def surface (g : I → Stone p) : H.chart.Geometry where
  u := rows (inside p) u
  a s := rows (inside p) (H.block s).MM
  b s := rows (inside p) (H.block s).NN.transpose
  phase := inside p ∘ g
  slope s := inside p ∘ (g ᵥ* (H.block s).NN)
  norm_u := stone_rows _
  norm_a _ := stone_rows _
  norm_b _ := stone_rows _
  norm_slope _ _ := stone_le _
  dL _ _ _ := plane_diff ..
  dell _ _ := plane_diff ..
  dual s := dual_norm (H.block s).fw
  phase_eq i s := by
    let E := H.block s
    have he : (g ᵥ* E.NN) ᵥ* E.MM = g := by rw [vecMul_vecMul,E.bw,vecMul_one]
    have hh := congrArg (inside p) (congrFun he i)
    rw [vecMul_apply,dotProduct,map_sum] at hh
    exact hh.symm.trans (sum_congr rfl fun j _ => map_mul (inside p) _ _)
  depend s j h := H.cp_mem (mem_faces.mp s.property) (mt mem_faces.mpr h)

end Garden

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [LinearOrder I] [LinearOrder J]
variable {K : Type} [Field K] {v : J → I → K} {T : Finset J}

variable [Fintype J] [Nonempty I] {u : J → I → Stone p} {b : J → Stone p}

namespace Garden
variable (H : Garden u b)

theorem is_live (g : I → Stone p) (s : H.chart.Face) :
    (H.surface g).live s ↔ padicRed p ∘ g ∈ flat (Resid p) (rows (padicRed p) u) s.val := by
  rw [(H.block s).span_rule]
  exact forall_congr' fun i => forall_congr' fun _ => small_iff _

theorem nodes (g : I → Stone p) :
    (H.surface g).nodes = resonant (Resid p) (rows (padicRed p) u) (padicRed p ∘ g) := by
  ext T
  rw [Atlas.Geometry.nodes,mem_filter,res_mem]
  exact ⟨fun h => ⟨mem_faces.mp h.1,by
    obtain ⟨hs,hh⟩ := h.2
    exact (H.is_live g ⟨T,hs⟩).mp hh⟩,
    fun h => ⟨mem_faces.mpr h.1,mem_faces.mpr h.1,
      (H.is_live g ⟨T,mem_faces.mpr h.1⟩).mpr h.2⟩⟩

theorem solvable (ho : Odd p) (g : I → Stone p) : Nonempty (H.surface g).Tower :=
  supply_tower _ ho _ _ H.span (H.nodes g) (fun _ => mem_faces.mp)

def totalPoly (u : J → I → Stone p) (b : J → Stone p) := ∏ j, plane (u j) (b j)

theorem map_total : MvPolynomial.map (inside p) (totalPoly u b) = H.chart.whole := by
  rw [totalPoly,map_prod,Atlas.whole]
  exact prod_congr rfl fun _ _ => plane_map ..

include H in
theorem power_series (hd : 0 < d) (ho : Odd p)
    {f : MvPolynomial I (FF p d 1)}
    (hf : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map (padicRed p) (totalPoly u b))
    (g : I → FF p d 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ (Fintype.card I) * joint f g n)
      ((Fintype.card J).choose (Fintype.card I)) := by
  let y : I → Stone p := fun i => ⟨lift p d 1 (g i),lift_bound _⟩
  obtain ⟨X⟩ := H.solvable ho y
  apply direct hf g X hd H.map_total
  intro i
  change ‖lift p d 1 (g i) - lift p d 1 (g i)‖ < 1
  rw [sub_self,norm_zero];exact zero_lt_one

end Garden

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

theorem retract_field : ∃ ρ : L →+ K, (∀ a, ρ (σ a) = a) ∧
    ∀ a c, ρ (σ a * c) = a * ρ c := by
  let : Algebra K L := σ.toAlgebra
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
    (LinearMap.ker_eq_bot.mpr σ.injective)
  refine ⟨g.toAddMonoidHom,(fun a => DFunLike.congr_fun hg a),fun a c => ?_⟩
  exact g.map_smul a c

theorem carry (h : a ∈ flat K v T) : σ ∘ a ∈ flat L (rows σ v) T := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_image_of_mem (rows σ v) hj)
  | zero =>
    rw [show σ ∘ (0:I → K) = 0 by ext;simp]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y by ext;simp]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show σ ∘ (c • x) = σ c • σ ∘ x by ext;simp]
    exact Submodule.smul_mem _ _ hx

theorem carry_iff : σ ∘ a ∈ flat L (rows σ v) T ↔ a ∈ flat K v T := by
  refine ⟨fun h => ?_,carry σ⟩
  obtain ⟨ρ,hρ,hm⟩ := retract_field σ
  have step {x : I → L} (hx : x ∈ flat L (rows σ v) T) (c : L) :
      (fun i => ρ (c * x i)) ∈ flat K v T := by
    induction hx using Submodule.span_induction generalizing c with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      have he : (fun i => ρ (c * rows σ v j i)) = ρ c • v j := by
        funext i
        rw [rows,mul_comm,hm,Pi.smul_apply,smul_eq_mul,mul_comm]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v hj))
    | zero =>
      rw [show (fun i => ρ (c * (0:I → L) i)) = 0 by ext;simp]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show (fun i => ρ (c * (x+y) i)) =
        (fun i => ρ (c*x i)) + fun i => ρ (c*y i) by ext;simp [mul_add]]
      exact Submodule.add_mem _ (hx c) (hy c)
    | smul d x _ hx => simpa [mul_assoc] using hx (c*d)
  simpa [hρ] using step h 1

theorem carry_indep :
    LinearIndepOn L (rows σ v) (T:Set J) ↔ LinearIndepOn K v (T:Set J) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have hj' : j ∉ (T:Set J) := hj
    rw [coe_insert,linearIndepOn_insert hj',linearIndepOn_insert hj',ih]
    exact and_congr_right fun _ => not_congr (carry_iff σ (v:=v) (T:=T) (a:=v j))

variable [Fintype I]

theorem carry_full :
    flat L (rows σ v) T = ⊤ ↔ flat K v T = ⊤ := by
  constructor
  · intro he
    exact top_unique fun a _ => (carry_iff σ).mp (by rw [he]; exact Submodule.mem_top)
  intro he
  apply top_unique
  rw [← (Pi.basisFun L I).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have hi := carry σ (a:=Pi.single i (1:K)) (v:=v) (T:=T)
    (by rw [he]; exact Submodule.mem_top)
  rw [Pi.basisFun_apply]
  have hh : σ ∘ (Pi.single i (1:K)) = Pi.single i (1:L) := by
    funext j;by_cases h : j = i <;> simp [h]
  rw [hh] at hi
  exact hi

theorem carry_span [Fintype J] :
    Submodule.span L (Set.range (rows σ v)) = ⊤ ↔ Submodule.span K (Set.range v) = ⊤ := by
  simpa only [flat,coe_univ,Set.image_univ] using
    (carry_full σ (v:=v) (T:=univ))

theorem carry_clean (b : J → K) (h : clean v b) :
    clean (rows σ v) (σ ∘ b) := by
  obtain ⟨ρ,hρ,hm⟩ := retract_field σ
  intro S x hx
  apply (carry_indep σ).mpr
  refine h S (ρ ∘ x) fun j hj => ?_
  have hh := congrArg ρ (hx j hj)
  simpa only [Function.comp_apply,map_add,map_zero,hρ,dotProduct,map_sum,rows,hm] using hh

def transverse (v : J → I → K) (a : I → K) :=
  ∀ T, a ∈ flat K v T → flat K v T = ⊤

theorem carry_transverse :
    transverse (rows σ v) (σ ∘ a) ↔ transverse v a := by
  simp only [transverse,carry_iff,carry_full]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

open Module

def covers (v : J → I → K) : Prop := Submodule.span K (Set.range v) = ⊤

variable [Fintype I] [Fintype J]

theorem dual_dim (A : Matrix J I K) :
    finrank K (Submodule.span K (Set.range A.row)) + finrank K A.mulVecLin.ker =
      Fintype.card I := by
  rw [← Matrix.rank_eq_finrank_span_row,Matrix.rank,LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi]

theorem all_cols (A : Matrix J I K) : covers A.row ↔ A.mulVecLin.ker = ⊥ := by
  have h := dual_dim A
  unfold covers
  rw [← Submodule.finrank_eq_zero]
  constructor
  · intro he
    rw [he,finrank_top,Module.finrank_pi] at h
    omega
  intro he
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi];omega

theorem inj_cols (A : Matrix J I K) :
    covers A.row ↔ Function.Injective A.mulVec := by
  rw [all_cols,LinearMap.ker_eq_bot];rfl

theorem covers_iff : covers v ↔ ∀ x : I → K, (∀ j, v j ⬝ᵥ x = 0) → x = 0 := by
  rw [show covers v ↔ (Matrix.of v).mulVecLin.ker = ⊥ from all_cols _,LinearMap.ker_eq_bot']
  exact forall_congr' fun _ => imp_congr (funext_iff) Iff.rfl

omit [Fintype J] in
theorem flat_full : flat K v T = ⊤ ↔ ∀ x : I → K, (∀ j ∈ T, v j ⬝ᵥ x = 0) → x = 0 := by
  rw [flat,Set.image_eq_range,← show covers (fun j : (T:Set J) => v j) =
    (Submodule.span K (Set.range (fun j : (T:Set J) => v j)) = ⊤) from rfl,
    covers_iff]
  simp only [Subtype.forall,mem_coe]

omit [Fintype I] in
theorem across (A : Matrix J I K) :
    Submodule.span K (Set.range A.row) = A.transpose.mulVecLin.range :=
  (Matrix.range_mulVecLin _).symm

omit [Fintype I] in
theorem row_preimage (hv : covers v) (a : I → K) : ∃ y, y ᵥ* Matrix.of v = a := by
  have h : (Matrix.of v).transpose.mulVecLin.range = ⊤ := (across _).symm.trans hv
  obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp h a
  exact ⟨y,by rw [← Matrix.mulVec_transpose];exact hy⟩

theorem rank_cols (A : Matrix J I K) (ha : covers A.row) :
    Module.finrank K A.mulVecLin.range = Fintype.card I := by
  rw [← show A.rank = finrank K A.mulVecLin.range from rfl,A.rank_eq_finrank_span_row]
  unfold covers at ha
  rw [ha,finrank_top,Module.finrank_pi]

end Glass

end Forms

end TgfqtLongProof.Polar
end

section

open Finset Filter Dwork
open scoped Classical
noncomputable section
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

omit [Fintype I] in
theorem li_coeff :
    LinearIndepOn K v (T:Set J) ↔
      ∀ y : J → K, (∀ j ∉ T, y j = 0) → y ᵥ* Matrix.of v = 0 → y = 0 := by
  rw [linearIndepOn_finset_iff]
  have he (y : J → K) (hy : ∀ j ∉ T, y j = 0) :
      y ᵥ* Matrix.of v = ∑ j ∈ T, y j • v j := by
    rw [vecMul_eq_sum]
    exact (sum_subset (s₁:=T) (s₂:=univ) (f:=fun j => y j • v j)
      (subset_univ _) (fun j _ hj => by rw [hy j hj,zero_smul])).symm
  constructor
  · intro h y hy hz
    rw [he y hy] at hz
    funext j
    exact if hj : j ∈ T then h y hz j hj else hy j hj
  intro h y hy j hj
  let x (i : J) := if i ∈ T then y i else 0
  have hx (i) (hi : i ∉ T) : x i = 0 := ite_eq_right hi
  have hz : x ᵥ* Matrix.of v = 0 := by
    rw [he x hx,← hy]
    exact sum_congr rfl fun i hi => by rw [show x i = y i from ite_eq_left hi]
  exact (ite_eq_left hj (e:= (0:K)) (t:=y j)).symm.trans (congrFun (h x hx hz) j)

structure Gale (v : J → I → K) (w : J → U → K) : Prop where
  dim : Fintype.card I + Fintype.card U = Fintype.card J
  src : covers v
  tgt : covers w
  kill : (Matrix.of v).transpose * Matrix.of w = 0

namespace Gale
variable (e : Gale v w)

theorem swap (e : Gale v w) : Gale w v := by
  refine ⟨(Nat.add_comm _ _).trans e.dim,e.tgt,e.src,?_⟩
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using
    congrArg Matrix.transpose e.kill

theorem map (e : Gale v w) : Gale (rows σ v) (rows σ w) := by
  refine ⟨e.dim,(carry_span σ).mpr e.src,(carry_span σ).mpr e.tgt,?_⟩
  change (Matrix.of v).transpose.map σ * (Matrix.of w).map σ = _
  rw [← Matrix.map_mul,e.kill];ext;simp

theorem exact_space (e : Gale v w) :
    (Matrix.of w).mulVecLin.range = (Matrix.of v).transpose.mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨z,rfl⟩
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,e.kill,Matrix.zero_mulVec]
  have he := dual_dim (Matrix.of v).transpose
  rw [← Matrix.rank_eq_finrank_span_row,Matrix.rank_transpose,Matrix.rank,
    rank_cols (Matrix.of v) e.src] at he
  rw [rank_cols (Matrix.of w) e.tgt]
  have := e.dim;omega

theorem solve (e : Gale v w) {y : J → K} :
    y ᵥ* Matrix.of v = 0 ↔ ∃ z : U → K, (Matrix.of w) *ᵥ z = y := by
  rw [← Matrix.mulVec_transpose]
  change y ∈ (Matrix.of v).transpose.mulVecLin.ker ↔ y ∈ (Matrix.of w).mulVecLin.range
  rw [e.exact_space]

theorem annihilate (e : Gale v w) (z : U → K) :
    ((Matrix.of w) *ᵥ z) ᵥ* Matrix.of v = 0 :=
  e.solve.mpr ⟨z,rfl⟩

end Gale

end Glass

end Forms

end TgfqtLongProof.Polar

end

end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [DecidableEq J]

theorem Gale.indep (e : Gale v w) (T : Finset J) :
    LinearIndepOn K w (T:Set J) ↔ flat K v Tᶜ = ⊤ := by
  rw [li_coeff,flat_full]
  constructor
  · intro hi x hx
    have he : Matrix.of v *ᵥ x = 0 := hi _ (fun j hj => hx j (mem_compl.mpr hj))
      (e.swap.annihilate x)
    exact (inj_cols (Matrix.of v)).mp e.src (he.trans (mulVec_zero _).symm)
  intro hf y hy hz
  obtain ⟨x,rfl⟩ := e.swap.solve.mp hz
  rw [hf x (fun j hj => hy j (mem_compl.mp hj)),mulVec_zero]

omit [Fintype I] [DecidableEq J] in
theorem vec_member (y : J → K) (hy : ∀ j ∉ T, y j = 0) :
    y ᵥ* Matrix.of v ∈ flat K v T := by
  rw [vecMul_eq_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h : j ∈ T
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem v h))
  rw [hy j h,zero_smul];exact Submodule.zero_mem _

theorem Gale.clean (e : Gale v w) (ha : transverse v a) {b : J → K}
    (hb : b ᵥ* Matrix.of v = a) : clean w b := by
  intro S x hx
  rw [e.indep]
  apply ha
  have he : (b + Matrix.of w *ᵥ x) ᵥ* Matrix.of v = a := by
    rw [add_vecMul,e.annihilate,add_zero,hb]
  rw [← he]
  exact vec_member _ fun j hj => hx j (by simpa using hj)

omit [DecidableEq J] [Fintype I] [Fintype J] in
theorem transverse_neg : transverse v (-a) ↔ transverse v a := by
  simp only [transverse,Submodule.neg_mem_iff]

omit [DecidableEq J] in
theorem covers_dim (hv : covers v) :
    Fintype.card I ≤ Fintype.card J := by
  have he := Submodule.finrank_le (Matrix.of v).mulVecLin.range
  rw [rank_cols (Matrix.of v) hv] at he
  simpa using he

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

theorem kernel_dim (hv : covers v) :
    finrank K (Matrix.of v).transpose.mulVecLin.ker = Fintype.card J - Fintype.card I := by
  have he := dual_dim (Matrix.of v).transpose
  rw [← Matrix.rank_eq_finrank_span_row,Matrix.rank_transpose,Matrix.rank,
    rank_cols (Matrix.of v) hv] at he
  omega

theorem gale_of_ker (hv : covers v) (hc : Fintype.card I + Fintype.card U = Fintype.card J)
    (f : (U → K) →ₗ[K] (J → K)) (hf : Function.Injective f)
    (he : ∀ z, f z ᵥ* Matrix.of v = 0) :
    ∃ w : J → U → K, Gale v w ∧ ∀ z, (Matrix.of w) *ᵥ z = f z := by
  let W := LinearMap.toMatrix' f
  have hh (z : U → K) : W *ᵥ z = f z := LinearMap.toMatrix'_mulVec _ _
  have hw : covers W.row := (inj_cols W).mpr (fun x y e =>
    hf ((hh x).symm.trans (e.trans (hh y))))
  refine ⟨W.row,⟨hc,hv,hw,?_⟩,hh⟩
  change (Matrix.of v).transpose * W = 0
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec,hh,mulVec_transpose,he,zero_mulVec]

theorem exists_gale (hv : covers v) (hc : Fintype.card I + Fintype.card U = Fintype.card J) :
    ∃ w : J → U → K, Gale v w := by
  let D := (Matrix.of v).transpose.mulVecLin.ker
  have he : finrank K (U → K) = finrank K D := by
    rw [finrank_pi,kernel_dim hv];omega
  let f := LinearEquiv.ofFinrankEq _ _ he
  obtain ⟨w,hw,_⟩ := gale_of_ker hv hc (D.subtype.comp f.toLinearMap)
    (Subtype.val_injective.comp f.injective) (fun z => by
      rw [← Matrix.mulVec_transpose]; exact (f z).property)
  exact ⟨w,hw⟩

omit [Fintype I] in
theorem left_of_covers [DecidableEq I] (A : Matrix J I K) (hv : covers A.row) :
    ∃ B : Matrix I J K, B * A = 1 := by
  choose b hb using fun i => row_preimage hv ((1:Matrix I I K) i)
  exact ⟨Matrix.of b,Matrix.ext fun i j => congrFun (hb i) j⟩

omit [Fintype I] in
theorem covers_of_left [DecidableEq I] [Fintype I]
    {A : Matrix J I K} {B : Matrix I J K} (h : B * A = 1) :
    covers A.row := by
  apply (inj_cols _).mpr
  intro x y hxy
  have he := congrArg B.mulVec hxy
  rwa [mulVec_mulVec,mulVec_mulVec,h,one_mulVec,one_mulVec] at he

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

omit [Fintype I] [Fintype J] in
theorem red_onto (p : ℕ) [Fact p.Prime] : Function.Surjective (padicRed p) :=
  Ideal.Quotient.mk_surjective

omit [Fintype I] [Fintype J] in
theorem to_stone (A : Matrix J I (Resid p)) :
    ∃ B : Matrix J I (Stone p), B.map (padicRed p) = A := by
  choose b hb using fun i j => red_onto p (A i j)
  exact ⟨Matrix.of b,Matrix.ext hb⟩

theorem in_stone [DecidableEq I] {A : Matrix J I (Stone p)}
    (hv : covers (A.map (padicRed p)).row) : ∃ B : Matrix I J (Stone p), B * A = 1 := by
  obtain ⟨M,hM⟩ := left_of_covers _ hv
  obtain ⟨N,hN⟩ := to_stone M
  have he : IsUnit (N*A).det := by
    apply stone_unit
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [Matrix.map_mul,hN,hM,Matrix.det_one]
    exact one_ne_zero
  exact ⟨(N*A)⁻¹ * N,by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ he]⟩

theorem cp_covers {u : J → I → Stone p} (h : covers (rows (padicRed p) u)) :
    covers (rows (inside p) u) := by
  obtain ⟨M,hM⟩ := in_stone (A:=Matrix.of u) h
  exact covers_of_left (A:=(Matrix.of u).map (inside p)) (B:=M.map (inside p))
    (by rw [← Matrix.map_mul,hM,Matrix.map_one] <;> simp)

omit [Fintype U] in
theorem adjust_stone {A : Matrix J I (Stone p)} {B : Matrix I J (Stone p)}
    (h : B * A = 1) {W : Matrix J U (Resid p)} (he : (A.map (padicRed p)).transpose * W = 0) :
    ∃ Y : Matrix J U (Stone p), Y.map (padicRed p) = W ∧ A.transpose * Y = 0 := by
  obtain ⟨Z,hZ⟩ := to_stone W
  refine ⟨Z - B.transpose*(A.transpose*Z),?_,?_⟩
  · have hz : (A.transpose * Z).map (padicRed p) = 0 := by
      rw [Matrix.map_mul,hZ];exact he
    rw [Matrix.map_sub,Matrix.map_mul,hz,Matrix.mul_zero,sub_zero,hZ]; simp
  rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.transpose_mul,h,
    Matrix.transpose_one,Matrix.one_mul,sub_self]

theorem keep_gale {u : J → I → Stone p} {y : J → U → Resid p}
    (e : Gale (rows (padicRed p) u) y) :
    ∃ z : J → U → Stone p, rows (padicRed p) z = y ∧
      Gale (rows (inside p) u) (rows (inside p) z) := by
  obtain ⟨B,hB⟩ := in_stone (A:=Matrix.of u) e.src
  obtain ⟨Z,hZ,hk⟩ := adjust_stone hB (W:=Matrix.of y) e.kill
  have he : rows (padicRed p) Z.row = y := congrArg Matrix.row hZ
  refine ⟨Z.row,he,e.dim,cp_covers e.src,cp_covers (by rw [he];exact e.tgt),?_⟩
  change (Matrix.of u).transpose.map (inside p) * Z.map (inside p) = 0
  rw [← Matrix.map_mul,hk];ext;simp

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

structure Realizes (ι : K →+* Resid p) (v : J → I → K) (u : J → I → Stone p) : Prop where
  reduce : rows (padicRed p) u = rows ι v
  keep : ∀ T : Finset J, flat ℂ_[p] (rows (inside p) u) T = ⊤ → flat K v T = ⊤

def representable (ι : K →+* Resid p) (v : J → I → K) :=
  ∃ u, Realizes ι v u

omit [Fintype J] in
theorem Realizes.grow {ι : L →+* Resid p} {u : J → I → Stone p}
    (h : Realizes (ι.comp σ) v u) : Realizes ι (rows σ v) u :=
  ⟨h.reduce,fun T he => (carry_full σ).mpr (h.keep T he)⟩

theorem represent_gale {ι : K →+* Resid p} (hv : representable ι v) (e : Gale v w) :
    ∃ z : J → U → Stone p, rows (padicRed p) z = rows ι w ∧ stable z := by
  obtain ⟨u,hu⟩ := hv
  have h : Gale (rows (padicRed p) u) (rows ι w) := by
    rw [hu.reduce];exact e.map ι
  obtain ⟨z,hz,hc⟩ := keep_gale h
  refine ⟨z,hz,fun T ht => ?_⟩
  rw [hz,carry_indep,e.indep]
  exact hu.keep _ ((hc.indep T).mp ht)

theorem make_garden [Nonempty U] [LinearOrder J] [LinearOrder U]
    {ι : K →+* Resid p} (hv : representable ι v) (e : Gale v w)
    (ha : transverse v a) {b : J → K} (hb : b ᵥ* Matrix.of v = a) :
    ∃ (z : J → U → Stone p) (c : J → Stone p), rows (padicRed p) z = rows ι w ∧
      padicRed p ∘ c = ι ∘ b ∧ Garden z c := by
  obtain ⟨z,hz,hs⟩ := represent_gale hv e
  choose c hc using fun j => red_onto p (ι (b j))
  have he : padicRed p ∘ c = ι ∘ b := funext hc
  refine ⟨z,c,hz,he,?_,hs,?_⟩
  · rw [reaches,hz,carry_span];exact e.tgt
  rw [normal,hz,he]
  exact carry_clean ι b (e.clean ha hb)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

def fabric (v : J → I → K) (b : J → K) := ∏ j, plane (v j) (b j)

theorem fabric_map (b : J → K) :
    MvPolynomial.map σ (fabric v b) = fabric (rows σ v) (σ ∘ b) := by
  rw [fabric,map_prod,fabric]
  exact prod_congr rfl fun j _ => plane_map ..

theorem fabric_eval (b : J → K) (x : I → L) :
    eval₂Hom σ x (fabric v b) =
      ∏ j, (σ (b j) + rows σ v j ⬝ᵥ x) := by
  rw [fabric,map_prod]
  exact prod_congr rfl fun j _ => plane_eval ..

abbrev sorted (I : Type) [Fintype I] := LinearOrder.lift' (Fintype.equivFin I)
  (Fintype.equivFin I).injective

theorem dual_series [Nonempty U] {ι : K →+* Resid p} (τ : FF p d 1 →+* K)
    (hτ : ι.comp τ = subFF p d 1) (hd : 0 < d) (ho : Odd p)
    (hv : representable ι v) (e : Gale v w) (ha : transverse v a)
    {b : J → K} (hb : b ᵥ* Matrix.of v = a)
    {f : MvPolynomial U (FF p d 1)} (hf : MvPolynomial.map τ f = fabric w b)
    (g : U → FF p d 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ Fintype.card U * joint f g n)
      ((Fintype.card J).choose (Fintype.card U)) := by
  let : LinearOrder J := sorted J
  let : LinearOrder U := sorted U
  obtain ⟨z,c,hz,he,H⟩ := make_garden hv e ha hb
  apply H.power_series hd ho _ g
  have hh : MvPolynomial.map (subFF p d 1) f = MvPolynomial.map ι (MvPolynomial.map τ f) := by
    ext i
    rw [coeff_map,coeff_map,coeff_map,← hτ];rfl
  rw [hh,hf,fabric_map]
  unfold Garden.totalPoly
  rw [fabric,← hz,← he,map_prod]
  exact prod_congr rfl fun _ _ => (plane_map ..).symm

theorem split_series [Nonempty U] (hd : 0 < d) (ho : Odd p)
    {V : J → I → FF p d 1} {W : J → U → FF p d 1} {b : J → FF p d 1}
    (hv : representable (subFF p d 1) V) (e : Gale V W)
    (ha : transverse V (b ᵥ* Matrix.of V)) (g : U → FF p d 1) :
    Sign.Traces (fun n => (-1:ℂ) ^ Fintype.card U * joint (fabric W b) g n)
      ((Fintype.card J).choose (Fintype.card U)) := by
  apply dual_series (RingHom.id _) rfl hd ho hv e ha (b:=b) rfl _ g
  ext m;rw [coeff_map];rfl

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable [Fintype K] (ψ : AddChar K ℂ)

def shade (y : J → K) := ∏ j, (chi (y j) : ℂ)

def term (v : J → I → K) (b : J → K) (a x : I → K) :=
  shade (b+Matrix.of v *ᵥ x) * ψ (a ⬝ᵥ x)

def orbit (v : J → I → K) (b : J → K) (a : I → K) :=
  ∑ x, term ψ v b a x

theorem char_orth (hp : ψ.IsPrimitive) (a : I → K) :
    ∑ x : I → K, ψ (a ⬝ᵥ x) =
      if a = 0 then (Fintype.card K : ℂ)^Fintype.card I else 0 := by
  split
  next ha => simp [ha]
  next ha =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
    simp only [dotProduct,Sign.map_adds]
    rw [← Fintype.prod_sum (κ:=fun _ => K) (fun i y => ψ (a i*y))]
    exact prod_eq_zero (mem_univ j) (AddChar.sum_eq_zero_of_ne_one (hp hj))

theorem shade_fourier (ho : Odd (Fintype.card K)) (b : J → K) :
    shade b * Fourier.gauss ψ ^ Fintype.card J =
      ∑ y : J → K, shade y * ψ (y ⬝ᵥ b) := by
  have hg : (Fourier.gauss ψ)^Fintype.card J = ∏ _ : J, Fourier.gauss ψ := by simp
  rw [hg,shade,← prod_mul_distrib]
  simp_rw [Fourier.gauss_change ho]
  rw [Fintype.prod_sum (κ:=fun _ => K)]
  exact sum_congr rfl fun y _ => by
    rw [prod_mul_distrib,shade,dotProduct_comm,dotProduct,Sign.map_adds]

theorem orbit_fourier (hp : ψ.IsPrimitive) (ho : Odd (Fintype.card K))
    (b : J → K) (a : I → K) :
    orbit ψ v b a * Fourier.gauss ψ ^ Fintype.card J =
      (Fintype.card K:ℂ)^Fintype.card I *
        ∑ y : J → K, if y ᵥ* Matrix.of v = -a then shade y * ψ (y ⬝ᵥ b) else 0 := by
  have he (x : I → K) : term ψ v b a x * Fourier.gauss ψ ^ Fintype.card J =
      ∑ y : J → K, (shade y * ψ (y ⬝ᵥ b)) * ψ ((y ᵥ* Matrix.of v + a) ⬝ᵥ x) := by
    rw [term,mul_right_comm,shade_fourier ψ ho,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [dotProduct_add,Matrix.dotProduct_mulVec,add_dotProduct,AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul];ring
  rw [orbit,sum_mul]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,char_orth ψ hp]
  simp only [eq_neg_iff_add_eq_zero]
  split <;> simp [mul_comm]

theorem Gale.fiber_sum (e : Gale v w) (f : (J → K) → ℂ) (c : J → K) :
    (∑ y : J → K, if y ᵥ* Matrix.of v = c ᵥ* Matrix.of v then f y else 0) =
      ∑ x : U → K, f (c + Matrix.of w *ᵥ x) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => c + Matrix.of w *ᵥ x) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun x _ => mem_filter.mpr ⟨mem_univ _,
      by rw [add_vecMul,e.annihilate,add_zero]⟩
  · exact fun _ _ _ _ h => (inj_cols (Matrix.of w)).mp e.tgt (add_left_cancel h)
  intro y hy
  have hi : (y-c) ᵥ* Matrix.of v = 0 := by rw [sub_vecMul,(mem_filter.mp hy).2,sub_self]
  obtain ⟨x,hx⟩ := e.solve.mp hi
  exact ⟨x,mem_univ _,by rw [hx,add_sub_cancel]⟩

theorem Gale.fourier (e : Gale v w) (hp : ψ.IsPrimitive) (ho : Odd (Fintype.card K))
    (b : J → K) {c : J → K} (hc : c ᵥ* Matrix.of v = -a) :
    orbit ψ v b a * Fourier.gauss ψ ^ Fintype.card J =
      (Fintype.card K:ℂ)^Fintype.card I * ψ (c ⬝ᵥ b) *
        orbit ψ w c (b ᵥ* Matrix.of w) := by
  rw [orbit_fourier ψ hp ho,← hc,e.fiber_sum,orbit,mul_assoc,mul_sum _ _ (ψ _)]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [term,add_dotProduct,dotProduct_comm (Matrix.of w *ᵥ x) b,Matrix.dotProduct_mulVec,
    AddChar.map_add_eq_mul]
  ring

theorem chi_product (f : J → K) : (chi (∏ j, f j):ℂ) = shade f := by
  simp [shade,chi,map_prod]

theorem orbit_form (b : J → K) (a : I → K) :
    orbit ψ v b a =
      ∑ x : I → K, (chi (∏ j, (b j + v j ⬝ᵥ x)) : ℂ) * ψ (a ⬝ᵥ x) := by
  unfold orbit term
  exact sum_congr rfl fun x _ => by rw [chi_product];rfl

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

omit [Fintype I] in
theorem vm_map {K L : Type} [Field K] [Field L] (σ : K →+* L)
    (y : J → K) (M : Matrix J I K) :
    σ ∘ (y ᵥ* M) = (σ ∘ y) ᵥ* (M.map σ) := by
  funext i; simp [vecMul_apply,dotProduct]

def flight (v : J → I → FF p d 1) (b : J → FF p d 1) (a : I → FF p d 1) (n : ℕ) :=
  orbit (psi p d n) (rows (fqSubfieldIncl p d n) v)
    (fqSubfieldIncl p d n ∘ b) (fqSubfieldIncl p d n ∘ a)

theorem flight_joint (v : J → I → FF p d 1) (b : J → FF p d 1)
    (a : I → FF p d 1) (n : ℕ) :
    flight v b a n = joint (fabric v b) a n := by
  rw [flight,orbit_form,joint]
  refine sum_congr rfl fun x _ => ?_
  rw [fabric_eval,dotProduct]
  congr! 4

theorem char_power {K : Type} [Field K] (φ : AddChar K ℂ) (x : K) (n : ℕ) :
    φ (n • x) = (φ x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,AddChar.map_add_eq_mul,ih,pow_succ]

theorem psi_tower (x : FF p d 1) (hn : 0 < n) :
    psi p d n (fqSubfieldIncl p d n x) = (psi p d 1 x)^n := by
  rw [← char_power,psi_apply,psi_apply,EvalSum.add,EvalSum.add,
    canonicalAddChar_apply,canonicalAddChar_apply,map_nsmul,nsmul_eq_mul,
    fqTrace_tower (d:=d) (r:=1) le_rfl hn (one_dvd n) x _
      (fqSubfieldIncl_coe _ _ _ _).symm,Nat.div_one]

theorem flight_dual (ho : Odd p) (hd : 0 < d) (hn : 0 < n)
    (e : Gale v w) (b : J → FF p d 1) (hc : c ᵥ* Matrix.of v = -a) :
    flight v b a n * gauss p d n ^ Fintype.card J =
      (((p:ℂ)^d)^n) ^ Fintype.card I *
        (psi p d 1 (c ⬝ᵥ b))^n * flight w c (b ᵥ* Matrix.of w) n := by
  let σ := fqSubfieldIncl p d n
  have he : (σ ∘ c) ᵥ* Matrix.of (rows σ v) = -(σ ∘ a) := by
    change (σ ∘ c) ᵥ* (Matrix.of v).map σ = _
    rw [← vm_map,hc];funext i;simp
  have hh := (e.map σ).fourier (psi p d n) (psi_prim ..) (odd_ff ho d n) (σ ∘ b) he
  have hq : (Fintype.card (FF p d n):ℂ) = ((p:ℂ)^d)^n := by
    rw [card_fqSubfield p d n hd hn,Nat.cast_pow,pow_mul]
  rw [hq,← dot_map,psi_tower _ hn] at hh
  rw [flight,flight,vm_map,gauss]
  refine Eq.trans ?_ hh
  congr! 4

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

theorem scale_trace {s t : ℕ → ℂ} (ht : Sign.Traces t m)
    (y : ℂ) (hs : ∀ n, 0 < n → s n = y^n * t n) : Sign.Traces s m := by
  obtain ⟨k,hk,z,hz⟩ := ht
  refine ⟨k,hk,fun i => y * z i,fun r hr => ?_⟩
  rw [hs r hr,hz r hr]
  simp only [Euler.tracePow,mul_pow,mul_sum]

def source (v : J → I → FF p d 1) (b : J → FF p d 1) (a : I → FF p d 1) (n : ℕ) :=
  (-1:ℂ)^Fintype.card I * flight v b a n

theorem source_dual (ho : Odd p) (hd : 0 < d) (hn : 0 < n)
    (e : Gale v w) (b : J → FF p d 1) (hc : c ᵥ* Matrix.of v = -a) :
    source v b a n * ((-gauss p d 1)^Fintype.card J)^n =
      (((p:ℂ)^d)^Fintype.card I * psi p d 1 (c ⬝ᵥ b))^n *
        source w c (b ᵥ* Matrix.of w) n := by
  have he : (-1:ℂ)^Fintype.card J = (-1:ℂ)^Fintype.card I * (-1:ℂ)^Fintype.card U := by
    rw [← e.dim,pow_add]
  have h2 : ((-1:ℂ)^Fintype.card I)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
  rw [source,source,mul_pow,← pow_mul,mul_comm (Fintype.card J),pow_mul,
    ← hd_gauss ho hd hn,← pow_mul ((p:ℂ)^d),mul_comm (Fintype.card I),pow_mul,
    ← neg_one_mul (gauss p d n),mul_pow,he]
  have hh := flight_dual ho hd hn e b hc
  linear_combination
    ((-1:ℂ)^Fintype.card U) * hh +
    ((-1:ℂ)^Fintype.card U * flight v b a n * gauss p d n ^ Fintype.card J) * h2

theorem source_powers (ho : Odd p) (hd : 0 < d)
    (hj : Fintype.card I < Fintype.card J)
    (hv : representable (subFF p d 1) v) (hfull : covers v) (ha : transverse v a)
    (b : J → FF p d 1) :
    Sign.Traces (source v b a) ((Fintype.card J).choose (Fintype.card J - Fintype.card I)) := by
  let e := Fintype.card J - Fintype.card I
  have he : 0 < e := Nat.sub_pos_of_lt hj
  let : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  obtain ⟨w,hw⟩ := exists_gale (U:=Fin e) hfull (by rw [Fintype.card_fin];omega)
  obtain ⟨c,hc⟩ := row_preimage hfull (-a)
  have ht := split_series hd ho hv hw (b:=c)
    (by rw [hc,transverse_neg];exact ha) (b ᵥ* Matrix.of w)
  simp only [← flight_joint] at ht
  change Sign.Traces (source w c (b ᵥ* Matrix.of w)) _ at ht
  rw [Fintype.card_fin] at ht
  apply divide_trace (pow_ne_zero (Fintype.card J) (neg_ne_zero.mpr (gauss_ne ho d 1)))
    (scale_trace ht _ (fun _ _ => rfl))
  exact fun _ hn => source_dual ho hd hn hw b hc

end Glass

end Forms

end TgfqtLongProof.Polar
end
