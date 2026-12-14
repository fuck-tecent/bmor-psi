import Conjectures.Goldbach.FqMonicThreeIrreducibles.ClosingGeometryPart2
import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Mathlib
noncomputable section
namespace Fold17
open Polynomial Finset FqMonicThree.TracePolynomial
open scoped Classical
abbrev K := ZMod 2
abbrev F := Polynomial K
def mon (k : ℕ) (v : Fin k → K) : F :=
  X^k + ∑ i : Fin k, C (v i) * X^(i.val)
def top (f : F) (i : ℕ) := if i ≤ f.natDegree then f.coeff (f.natDegree-i) else 0
lemma coef (k : ℕ) (v : Fin k → K) (i : ℕ) :
    (mon k v).coeff i = if h : i < k then v ⟨i,h⟩ else if k = i then 1 else 0 := by
  rw [mon,coeff_add,finsetSum_coeff,coeff_X_pow]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hi : i < k
  · rw [dite_eq_left hi,ite_eq_right (show i ≠ k by omega),zero_add,
      sum_eq_single (⟨i,hi⟩ : Fin k)]
    · simp
    · intro b _ hb
      exact ite_eq_right (show i ≠ b.val from fun he => hb (Fin.ext he.symm))
    · simp
  · rw [dite_eq_right hi,sum_eq_zero (fun u _ => ite_eq_right (show i ≠ u.val by omega)),add_zero]
    simp only [eq_comm]

lemma good (k : ℕ) (v : Fin k → K) : (mon k v).Monic ∧ (mon k v).natDegree = k := by
  have htop : (mon k v).coeff k = 1 := by simp [coef]
  have hle : (mon k v).natDegree ≤ k := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coef,dite_eq_right (by omega),ite_eq_right (by omega)]
  have he := hle.antisymm (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic,leadingCoeff,he,htop], he⟩

lemma vec (k : ℕ) (p : F) (hp : p.Monic) (hd : p.natDegree=k) :
    mon k (fun i => p.coeff i.val) = p := by
  ext i
  rw [coef]
  split_ifs with h g
  · rfl
  · rw [← g,← hd,hp.coeff_natDegree]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma enum (n : ℕ) (w : F → ℂ) :
    (∑ v : Fin n → K, w (mon n v)) = ∑ x ∈ monicDegreePolys K n, w x := by
  apply sum_bij (fun v _ => mon n v)
  · exact fun v _ => (mem_monicDegreePolys_iff K n _).mpr (good n v)
  · intro v _ u _ h
    funext i
    have he := congrArg (fun p : F => p.coeff i.val) h
    simpa only [coef,dite_eq_left i.isLt] using he
  · intro p hp
    obtain ⟨hm,hd⟩ := (mem_monicDegreePolys_iff K n p).mp hp
    exact ⟨_,mem_univ _, vec n p hm hd⟩
  · intros; rfl
lemma cut (l : ℕ) (hl : 1 ≤ l) (f : F → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (h : ‖∑ x ∈ monicDegreePolys K l, (polyMangoldt K x : ℂ) * f x‖ ≤
      (l : ℝ) * Real.sqrt ((2:ℝ)^l)) :
    ‖∑ x ∈ monicDegreePolys K l, if Irreducible x then (l : ℂ) * f x else 0‖ ≤
      3 * (l:ℝ) * Real.sqrt ((2:ℝ)^l) := by
  let W := fun x : F => (polyMangoldt K x : ℂ)*f x
  let S := monicDegreePolys K l
  let B := S.filter (fun x => ¬Irreducible x)
  have hm : ‖∑ x ∈ B, W x‖ ≤ 2 * Real.sqrt ((2:ℝ)^l) := by
    calc
      _ ≤ ∑ x ∈ B, ‖W x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ B, (polyMangoldt K x : ℝ) := by
        apply sum_le_sum
        intro x _
        unfold W
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_of_le_one_right (by positivity) (hf x)
      _ ≤ 2 * (2:ℝ)^(l/2) := by
        have hb := (properPower_mass_lt_two K l hl).le
        rw [Nat.card_eq_fintype_card, ZMod.card] at hb
        exact_mod_cast hb
      _ ≤ _ := by
        gcongr
        apply Real.le_sqrt_of_sq_le
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : (∑ x ∈ S, if Irreducible x then (l : ℂ)*f x else 0) =
      (∑ x ∈ S, W x) - ∑ x ∈ B, W x := by
    unfold B
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx1,hx2⟩ := (mem_monicDegreePolys_iff K l x).mp hx
    by_cases hp : Irreducible x
    · simp [hp,W,polyMangoldt_eq_natDegree_of_irreducible hx1 hp,hx2]
    · simp [hp]
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add h hm).trans ?_)
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  nlinarith [Real.sqrt_nonneg ((2:ℝ)^l)]
open FqMonicThree.Jet GoldbachDesk.Hayes
abbrev G (g : F) (a : ℕ) := (AdjoinRoot g)ˣ × unitsAt K a
abbrev Good (g : F) := GoodPolynomial K g
def ray {g : F} (a : ℕ) (x : Good g) : G g a := mixedRayAt K a g x
lemma first {g : F} (a : ℕ) (x : Good g) :
    ((ray a x).1 : AdjoinRoot g) = AdjoinRoot.mk g x.val :=
  residueUnit_val K _ _ x.property.2
lemma lastJet {g : F} (a : ℕ) (x : Good g) :
    ((ray a x).2.val : TruncAt K a) = classAt K a x.val.reverse :=
  reciprocalAt_val K a _ x.property.1
lemma hit {g : F} (hg : g.Monic) (a : ℕ) (y : G g a) :
    ∃ x : Good g, ray a x = y ∧ x.val.natDegree = g.natDegree + a := by
  let z : hayesPrincipalGroup g a := ⟨(y.1,y.2.val),y.2.property⟩
  obtain ⟨P,hp,hd,h1,h2,_⟩ := exactMixedClassSurjection g 1 hg monic_one isCoprime_one_right
    a (g.natDegree+a) (by simp) z
  have hc : IsCoprime P g := ((coprimeIffResidueUnit g P).mpr (by rw [h1]; exact z.val.1.isUnit)).symm
  let x : Good g := ⟨P,hp,hc⟩
  refine ⟨x,?_,hd⟩
  apply Prod.ext
  · exact Units.ext ((first a x).trans h1)
  · exact Subtype.ext (Units.ext ((lastJet a x).trans h2))

lemma reverse_top (p : F) (i : ℕ) : p.reverse.coeff i = top p i := by
  rw [coeff_reverse,top]
  split_ifs with hi
  · rw [revAt_le hi]
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
def ClassInv (g : F) (a : ℕ) (f : F → ℂ) :=
  ∀ x y : F, x ≠ 0 → y ≠ 0 → g ∣ x-y →
    (∀ i, 1 ≤ i → i ≤ a → top x i = top y i) → f x = f y
lemma same {g : F} {a : ℕ} {f : F → ℂ} (hi : ClassInv g a f)
    {x y : Good g} (he : ray a x = ray a y) : f x.val = f y.val := by
  apply hi x.val y.val x.property.1.ne_zero y.property.1.ne_zero
  · apply AdjoinRoot.mk_eq_mk.mp
    rw [← first a x,← first a y,he]
  intro i _ hia
  rw [← reverse_top,← reverse_top,← coeff_classAt K a i hia,← coeff_classAt K a i hia y.val.reverse,
    ← lastJet a x,← lastJet a y,he]

def times {g : F} (x y : Good g) : Good g :=
  ⟨x.val*y.val,x.property.1.mul y.property.1,x.property.2.mul_left y.property.2⟩
lemma ray_mul {g : F} (a : ℕ) (x y : Good g) :
    ray a (times x y) = ray a x * ray a y := by
  apply Prod.ext
  · apply Units.ext
    rw [first,Prod.fst_mul,Units.val_mul,first,first]
    exact map_mul (AdjoinRoot.mk g) x.val y.val
  · apply Subtype.ext
    apply Units.ext
    rw [lastJet, Prod.snd_mul,Subgroup.coe_mul,Units.val_mul,lastJet,lastJet]
    simp only [times,reverse_mul_of_domain,map_mul]

lemma liftChar {g : F} (hg : g.Monic) (a : ℕ) (f : F → ℂ)
    (hi : ClassInv g a f) (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → f (x*y) = f x * f y)
    (h1 : f 1 = 1) :
    ∃ χ : G g a →* ℂˣ, ∀ x : Good g, (χ (ray a x) : ℂ) = f x.val := by
  choose s hs hd using hit hg a
  have mult (x y : G g a) :
      f (s (x*y)).val = f (s x).val * f (s y).val := by
    rw [← hm _ _ (s x).property.1.ne_zero (s y).property.1.ne_zero]
    exact same hi (x := s (x*y)) (y := times (s x) (s y)) (by rw [hs,ray_mul,hs,hs])
  let e : Good g := ⟨1,monic_one,isCoprime_one_left⟩
  have er : ray a e = 1 := by
    have he : times e e = e := Subtype.ext (one_mul _)
    have hh := ray_mul a e e
    rw [he] at hh
    exact mul_left_cancel (show ray a e * ray a e = ray a e * 1 by rw [← hh,mul_one])
  have hval : f (s 1).val = 1 := (same hi (x := s 1) (y := e) ((hs _).trans er.symm)).trans h1
  let φ : G g a →* ℂ := ⟨⟨fun x => f (s x).val, hval⟩,mult⟩
  exact ⟨φ.toHomUnits, fun x => same hi (x := s (ray a x)) (y := x) (hs _)⟩

lemma nontriv {g : F} (hg : g.Monic) (a : ℕ) (f : F → ℂ)
    (hz : ∀ x, ¬IsCoprime x g → f x = 0)
    (hs : ∑ x ∈ monicDegreePolys K (g.natDegree+a), f x = 0)
    (χ : G g a →* ℂˣ) (hχ : ∀ x : Good g, (χ (ray a x) : ℂ) = f x.val) : χ ≠ 1 := by
  intro he
  subst χ
  have hgood (x : Good g) : f x.val = 1 := (hχ x).symm
  obtain ⟨x,_,hd⟩ := hit hg a 1
  have hp : 0 < ∑ y ∈ monicDegreePolys K (g.natDegree+a), (f y).re := by
    apply Finset.sum_pos'
    · intro y hy
      by_cases h : IsCoprime y g
      · have hy' := ((mem_monicDegreePolys_iff K _ _).mp hy).1
        have h1 : f y = 1 := hgood ⟨y,hy',h⟩
        simp [h1]
      · simp [hz y h]
    · exact ⟨x.val,(mem_monicDegreePolys_iff K _ _).mpr ⟨x.property.1,hd⟩,by simp [hgood x]⟩
  rw [← Complex.re_sum,hs] at hp
  simp at hp
open FqMonicThree.RayApprox
lemma main_estimate (hh : HasMixedRootBound K) (g : F) (hg0 : g ≠ 0)
    (a l : ℕ) (hl : 1 ≤ l) (hr : g.natDegree+a ≤ l) (f : F → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hz : ∀ x, ¬ IsCoprime x g → f x = 0)
    (hi : ClassInv g a f) (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → f (x*y) = f x * f y)
    (hs : (∑ v : Fin (g.natDegree+a) → K, f (mon _ v)) = 0) :
    ‖∑ v : Fin l → K, if Irreducible (mon l v) then (l : ℂ)*f (mon l v) else 0‖ ≤
      3 * (l:ℝ) * Real.sqrt ((2:ℝ)^l) := by
  by_cases h1 : f 1 = 1
  case neg =>
    have hz' (x : F) (hx : x ≠ 0) : f x = 0 := by
      have he := hm 1 x one_ne_zero hx
      rw [one_mul] at he
      exact (mul_eq_zero.mp (show (f 1 - 1)*f x = 0 by rw [sub_mul,one_mul,← he,sub_self])).resolve_left
        (sub_ne_zero.mpr h1)
    have he (v : Fin l → K) := hz' _ (good l v).1.ne_zero
    simp only [he,mul_zero,ite_self,sum_const_zero,norm_zero]
    positivity
  have hg : g.Monic := by
    have ht := leadingCoeff_ne_zero.mpr hg0
    change g.leadingCoeff = 1
    revert ht
    generalize g.leadingCoeff = c
    exact (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) c
  obtain ⟨χ,hχ⟩ := liftChar hg a f hi hm h1
  rw [enum] at hs
  have hne := nontriv hg a f hz hs χ hχ
  let W := fun x : F => if Irreducible x then (l:ℂ)*f x else 0
  change ‖∑ v : Fin l → K, W (mon l v)‖ ≤ _
  rw [enum]
  apply cut l hl f hf
  have he : (∑ x ∈ monicDegreePolys K l, (polyMangoldt K x : ℂ)*f x) =
      mixedLambdaAt K g a l χ := by
    rw [mixedLambdaAt]
    let J := fun x : F => (polyMangoldt K x : ℂ)*f x
    calc
      _ = ∑ x ∈ (monicDegreePolys K l).filter (fun x => IsCoprime x g), J x := by
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro x hx hn
        have hb : ¬ IsCoprime x g := fun h => hn (mem_filter.mpr ⟨hx,h⟩)
        simp [J,hz x hb]
      _ = ∑ x ∈ goodDegree K g l, J x.val := (sum_good_degree K g l J).symm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        exact congrArg (fun z : ℂ => (polyMangoldt K x.val : ℂ)*z) (hχ x).symm
  rw [he]
  have hb := hh g hg a l hl χ hne
  have hk : Fintype.card K = 2 := ZMod.card 2
  rw [hk,Nat.cast_ofNat] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show g.natDegree+a-1 ≤ l by omega))
    (Real.sqrt_nonneg _))
open FqMonicThree.Twist
lemma sharp : HasMixedRootBound K := by
  let : IsAlgClosed (primeRowAmbient 2) := IsAlgClosure.isAlgClosed (ZMod 2)
  exact hasMixedRootBound_of_fixed_plane_rows (K:=ZMod 2) (Ω:=primeRowAmbient 2) 2
    (GoldbachDesk.Hayes.actualPrimeProjectedRows 2)

end Fold17
end



theorem Conjectures.Goldbach.Ff17HayesRh : (by
  classical
  exact
    let F := Polynomial (ZMod 2)
    let mon := fun (k : ℕ) (v : Fin k → ZMod 2) =>
      (Polynomial.X : F)^k + ∑ i : Fin k, Polynomial.C (v i) * Polynomial.X^(i.val)
    let top := fun (f : F) (i : ℕ) => if i ≤ f.natDegree then f.coeff (f.natDegree-i) else 0
    ∃ C : ℝ, 0 < C ∧ ∀ (g : F), g ≠ 0 → ∀ a l : ℕ,
      let r := g.natDegree + a
      1 ≤ l → r ≤ l → ∀ f : F → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      (∀ x, ¬ IsCoprime x g → f x = 0) →
      (∀ x y : F, x ≠ 0 → y ≠ 0 → g ∣ x-y → (∀ i, 1 ≤ i → i ≤ a → top x i = top y i) → f x = f y) →
      (∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x * f y) →
      (∑ v : Fin r → ZMod 2, f (mon r v)) = 0 →
      ‖∑ v : Fin l → ZMod 2, if Irreducible (mon l v) then (l : ℂ) * f (mon l v) else 0‖ ≤
        C * (l : ℝ) * Real.sqrt ((2 : ℝ)^l)) := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro g hg a l
  dsimp only
  intro hl hr f hf hz hi hm hs
  exact Fold17.main_estimate Fold17.sharp g hg a l hl hr f hf hz hi hm hs

