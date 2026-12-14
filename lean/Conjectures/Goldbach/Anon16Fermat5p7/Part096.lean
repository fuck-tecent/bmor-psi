import Conjectures.Goldbach.Anon16Fermat5p7.Part095
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

section
noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent
open scoped NumberField
local instance prime7 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩
abbrev O := 𝓞 C7Field
abbrev modBeta := O ⧸ Ideal.span {beta}
abbrev modTwo := O ⧸ Ideal.span {(2:O)}
abbrev reduce : O →+* modTwo := Ideal.Quotient.mk _
abbrev F := ZMod 2
abbrev p : F[X] := X^7
abbrev B := AdjoinRoot p
abbrev root : B := AdjoinRoot.root p

theorem card_beta : Nat.card modBeta = 2 := by
  unfold modBeta
  rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  rw [Ideal.absNorm_span_singleton]
  have h : Algebra.norm ℤ beta = 2 := by simpa using linearNorm beta_eq degree 0
  rw [h]; rfl

theorem card_two : Nat.card modTwo = 128 := by
  unfold modTwo
  rw [← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  rw [Ideal.absNorm_span_singleton]
  have h : Algebra.norm ℤ (2:O) = 2^7 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,degree] using
      Algebra.norm_natCast (R:=ℤ) (S:=O) 2
  rw [h]; rfl

theorem card_B : Nat.card B = 128 := by
  let : Module.Finite F B := (AdjoinRoot.powerBasis' (monic_X_pow 7 : p.Monic)).finite
  rw [Module.natCard_eq_pow_finrank (K:=F), Nat.card_eq_fintype_card, ZMod.card]
  have h : Module.finrank F B = 7 := finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow 7)
  rw [h]; rfl

theorem digit (x : O) : beta ∣ x ∨ beta ∣ x-1 := by
  let q : O →+* modBeta := Ideal.Quotient.mk _
  let : Finite modBeta := Nat.finite_of_card_ne_zero (by rw [card_beta]; decide)
  let : Nontrivial modBeta := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_beta]; decide)
  have hx : q x = 0 ∨ q x = 1 := by
    by_cases h : q x = 0
    · exact Or.inl h
    exact Or.inr (((Nat.card_eq_two_iff' (0:modBeta)).mp card_beta).unique h one_ne_zero)
  rcases hx with h|h
  · exact Or.inl (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  · have hz : q (x-1) = 0 := by rw [map_sub,map_one,h,sub_self]
    exact Or.inr (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))

theorem beta_nil : reduce beta ^ 7 = 0 := by
  rw [← map_pow, beta_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

local instance modTwoChar : CharP modTwo 2 := by
  let : Finite modTwo := Nat.finite_of_card_ne_zero (by rw [card_two]; decide)
  let : Nontrivial modTwo := Finite.one_lt_card_iff_nontrivial.mp (by rw [card_two]; decide)
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr
  have h := beta_nil
  rw [← map_pow,beta_eq,map_ofNat] at h
  exact h

def phi : B →+* modTwo := AdjoinRoot.lift (ZMod.castHom (dvd_refl 2) modTwo)
  (reduce beta) (by rw [p,eval₂_pow,eval₂_X,beta_nil])

theorem phi_root : phi root = reduce beta := AdjoinRoot.lift_root _

theorem digits (x : O) (n : ℕ) :
    ∃ a : B, ∃ b : O, reduce x = phi a + reduce beta ^ n * reduce b := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ n ih =>
    rcases digit x with ⟨y,hy⟩|⟨y,hy⟩
    · obtain ⟨a,b,he⟩ := ih y
      exact ⟨root*a,b,by rw [hy,map_mul,he,map_mul,phi_root,pow_succ];ring⟩
    · obtain ⟨a,b,he⟩ := ih y
      exact ⟨root*a+1,b,by rw [sub_eq_iff_eq_add.mp hy,map_add,map_mul,he,map_add,map_mul,
        phi_root,pow_succ,map_one,map_one];ring⟩

theorem phi_bijective : Function.Bijective phi := by
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [card_B]; decide)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [card_B,card_two]⟩
  intro z
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,b,h⟩ := digits x 7
  rw [beta_nil,zero_mul,add_zero] at h
  exact ⟨a,h.symm.trans hx⟩

def residue : O →+* B := (RingEquiv.ofBijective phi phi_bijective).symm.toRingHom.comp reduce

theorem residue_beta : residue beta = root := by
  apply phi_bijective.1
  rw [phi_root]
  exact (RingEquiv.ofBijective phi phi_bijective).apply_symm_apply _

end F57Residue
end
end

section
noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent
open scoped NumberField

def u1 : Oˣ := (IsUnit.of_mul_eq_one (a:=1+beta-beta^4)
  (beta^5-beta^3+beta^2+beta-1) (by linear_combination -(beta-1)*(beta+1)*beta_eq)).unit
def u2 : Oˣ := (IsUnit.of_mul_eq_one (a:=beta-1)
  (beta^6+beta^5+beta^4+beta^3+beta^2+beta+1) (by linear_combination beta_eq)).unit
def u3 : Oˣ := (IsUnit.of_mul_eq_one (a:=1+beta+beta^3+beta^5)
  (-beta^5-beta^4+beta^2+beta+1) (by linear_combination -beta*(beta^2+beta+1)*beta_eq)).unit

abbrev Bits := Bool × Bool × Bool
def select {M : Type*} [Monoid M] (b : Bool) (z : M) := if b then z else 1
def encode (b : Bits) := select b.1 u1 * select b.2.1 u2 * select b.2.2 u3
def encodePoly (b : Bits) : F[X] :=
  select b.1 (1+X-X^4) * select b.2.1 (X-1) * select b.2.2 (1+X+X^3+X^5)

theorem encoded (b : Bits) :
    residue (encode b : O) = AdjoinRoot.mk p (encodePoly b) := by
  have hu₁ : (u1:O) = 1+beta-beta^4 := rfl
  have hu₂ : (u2:O) = beta-1 := rfl
  have hu₃ : (u3:O) = 1+beta+beta^3+beta^5 := rfl
  rcases b with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [encode,select,encodePoly,hu₁,hu₂,hu₃,residue_beta,root]

theorem odd_zero {f : F[X]} (hs : IsSquare (AdjoinRoot.mk p f)) (i : ℕ)
    (hi : i < 7) (hodd : ¬2 ∣ i) : f.coeff i = 0 := by
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective (g:=p) v
  rw [← hg, ← map_pow,AdjoinRoot.mk_eq_mk] at hv
  have h := X_pow_dvd_iff.mp hv i hi
  rw [coeff_sub, ← map_frobenius_expand, coeff_map, coeff_expand (by decide : 0 < 2),
      ite_eq_right hodd, map_zero, sub_zero] at h
  exact h

theorem independent (b : Bits) (hs : IsSquare (residue (encode b : O))) :
    b = (false,false,false) := by
  rw [encoded] at hs
  have h1 := odd_zero hs 1 (by decide) (by decide)
  have h3 := odd_zero hs 3 (by decide) (by decide)
  have h5 := odd_zero hs 5 (by decide) (by decide)
  have h : ∀ e : Bits, (encodePoly e).coeff 1 = 0 → (encodePoly e).coeff 3 = 0 →
      (encodePoly e).coeff 5 = 0 → e = (false,false,false) := by
    rintro ⟨b₁,b₂,b₃⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;>
      simp only [encodePoly,select,Bool.false_eq_true,↓reduceIte,mul_one,one_mul] <;>
      ring_nf <;> simp [coeff_X_pow,coeff_one,coeff_X]
  exact h b h1 h3 h5

theorem selected {M : Type*} [CommMonoid M] (i j : Bool) (z : M) :
    select i z * select j z = select (i ^^ j) z * select (i && j) z ^ 2 := by
  cases i <;> cases j <;> simp [select,sq]

theorem separate (a b : Bits) (hs : IsSquare (residue ((encode a * encode b : Oˣ) : O))) :
    a=b := by
  let d : Bits := (a.1 ^^ b.1,a.2.1 ^^ b.2.1,a.2.2 ^^ b.2.2)
  let c : Bits := (a.1 && b.1,a.2.1 && b.2.1,a.2.2 && b.2.2)
  have he : encode a * encode b = encode d * encode c ^ 2 := by
    unfold encode
    calc
      _ = (select a.1 u1 * select b.1 u1) * (select a.2.1 u2 * select b.2.1 u2) *
          (select a.2.2 u3 * select b.2.2 u3) := by ac_rfl
      _ = _ := by rw [selected,selected,selected]; dsimp [c,d]; simp only [mul_pow]; ac_rfl
  have hv : IsSquare (residue (encode d : O)) := by
    have hsq : IsSquare (residue ((((encode c)⁻¹)^2 : Oˣ) : O)) := by
      rw [Units.val_pow_eq_pow_val,map_pow]
      exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
    have ht := hs.mul hsq
    rw [← map_mul,← Units.val_mul, he, mul_assoc,inv_pow,mul_inv_cancel,mul_one] at ht
    exact ht
  have h := independent d hv
  have r : ∀ i j : Bits, (i.1 ^^ j.1,i.2.1 ^^ j.2.1,i.2.2 ^^ j.2.2) =
      (false,false,false) → i=j := by decide
  exact r a b h

end F57Residue
end
end

section
noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent
open scoped NumberField
local instance irr7 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩
abbrev K := C7Field

theorem real_unique (f g : K →+* ℝ) : f = g := by
  have root_eq (r : K →+* ℝ) : 4 * r theta ^ 7 + 1 = 0 := by
    simpa only [map_add,map_mul,map_ofNat,map_pow,map_one,map_zero] using congrArg r theta_eq
  have h : f theta = g theta :=
    (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 7)).injective
      (by linarith [root_eq f,root_eq g])
  have h' : f.toRatAlgHom = g.toRatAlgHom := AdjoinRoot.algHom_ext h
  exact RingHom.ext fun x => DFunLike.congr_fun h' x

theorem rank_three : NumberField.Units.rank K = 3 := by
  classical
  have h : InfinitePlace.nrRealPlaces K ≤ 1 := by
    rw [← InfinitePlace.card_real_embeddings]
    apply Fintype.card_le_one_iff.mpr
    intro f g
    apply Subtype.ext
    apply RingHom.ext; intro x
    have he := real_unique f.property.embedding g.property.embedding
    exact ComplexEmbedding.IsReal.coe_embedding_apply f.property x |>.symm.trans
      ((congrArg (fun h : K →+* ℝ => (h x : ℂ)) he).trans
        (ComplexEmbedding.IsReal.coe_embedding_apply g.property x))
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have h' := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Fermat57.Septic.degree] at h'
  omega

abbrev I := Fin (NumberField.Units.rank K)
def reprU (u : Oˣ) := (NumberField.Units.exist_unique_eq_mul_prod K u).exists.choose
def code (u : Oˣ) (i : I) : F := ((reprU u).2 i : F)

theorem repr_eq (u : Oˣ) :
    u = (reprU u).1.val * ∏ i, NumberField.Units.fundSystem K i ^ (reprU u).2 i :=
  (NumberField.Units.exist_unique_eq_mul_prod K u).exists.choose_spec

theorem same_code {u v : Oˣ} (h : code u = code v) :
    ∃ w : Oˣ, u*v = w^2 ∨ u*v = -(w^2) := by
  have hdiv : ∀ i : I, ∃ z : ℤ, (reprU u).2 i + (reprU v).2 i = 2*z := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_add]
    change code u i + code v i = 0
    rw [h]
    exact (show ∀ a : F, a + a = 0 by decide) _
  choose a ha using hdiv
  let w := ∏ i : I, NumberField.Units.fundSystem K i ^ a i
  have hw : u*v = ((reprU u).1.val * (reprU v).1.val)*w^2 := by
    have hp : (∏ i, NumberField.Units.fundSystem K i ^ (reprU u).2 i) *
              (∏ i, NumberField.Units.fundSystem K i ^ (reprU v).2 i) = w^2 := by
      unfold w
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_add, ha, mul_comm (2:ℤ), zpow_mul]
      norm_num
    calc
      _ = ((reprU u).1.val * ∏ i, NumberField.Units.fundSystem K i ^ (reprU u).2 i) *
          ((reprU v).1.val * ∏ i, NumberField.Units.fundSystem K i ^ (reprU v).2 i) :=
            congrArg₂ (· * ·) (repr_eq u) (repr_eq v)
      _ = _ := by rw [← hp]; ac_rfl
  refine ⟨w,?_⟩
  have ho : Odd (Module.finrank ℚ K) := by rw [Fermat57.Septic.degree];decide
  have ht := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho
    ((reprU u).1 * (reprU v).1)
  rw [hw]
  change (reprU u).1.val * (reprU v).1.val = 1 ∨ (reprU u).1.val * (reprU v).1.val = -1 at ht
  rcases ht with ht|ht <;> simp [ht]

theorem residue_neg (z : O) : residue (-z) = residue z := by
  have h₂ : (2:B) = 0 := by
    have h := congrArg (AdjoinRoot.of p) (show (2:F) = 0 by decide)
    rw [map_ofNat,map_zero] at h; exact h
  rw [map_neg,neg_eq_iff_add_eq_zero,← two_mul,h₂,zero_mul]

theorem square_same {u v : Oˣ} (h : code u = code v) : IsSquare (residue ((u*v:Oˣ):O)) := by
  obtain ⟨w,hw⟩ := same_code h
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨residue (w:O),?_⟩
  rcases hw with hw|hw
  · rw [hw,Units.val_pow_eq_pow_val,map_pow]
  · rw [hw,Units.val_neg,residue_neg,Units.val_pow_eq_pow_val,map_pow]

theorem codes : Function.Bijective (fun a : Bits => code (encode a)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b he => separate a b (square_same he),?_⟩
  rw [Fintype.card_fun,Fintype.card_fin,rank_three]
  decide

theorem square_unit_sign (u : Oˣ) (hs : IsSquare (residue (u:O))) :
    ∃ w : Oˣ, u = w^2 ∨ u = -(w^2) := by
  obtain ⟨a,ha⟩ := codes.2 (code u)
  have hs' : IsSquare (residue (encode a:O)) := by
    have hi : IsSquare (residue ((u⁻¹^2:Oˣ):O)) := by
      rw [Units.val_pow_eq_pow_val,map_pow]
      exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
    have hh := ((square_same ha).mul hs).mul hi
    simpa only [← map_mul,← Units.val_mul,mul_assoc,← mul_assoc u u _,← sq u,inv_pow,
      mul_inv_cancel,mul_one] using hh
  have h0 := independent a hs'
  have hh := same_code ha
  have e0 : encode a = 1 := by simp [h0,encode,select]
  simpa only [e0,one_mul] using hh

theorem square_unit (u : Oˣ) (hs : IsSquare (residue (u:O)))
    (hn : IsSquare (Algebra.norm ℤ (u:O))) : IsSquare u := by
  obtain ⟨w,hw⟩ := square_unit_sign u hs
  rcases hw with hw|hw
  · exact (isSquare_iff_exists_sq _).mpr ⟨_,hw⟩
  have hminus : Algebra.norm ℤ (-1 : O) = -1 := by
    simpa only [map_neg,map_one,RingOfIntegers.rank,Fermat57.Septic.degree,show (-1:ℤ)^7 = -1 by norm_num]
      using Algebra.norm_algebraMap (R:=ℤ) (S:=O) (-1:ℤ)
  rw [hw,Units.val_neg,Units.val_pow_eq_pow_val,← neg_one_mul,map_mul,hminus,map_pow] at hn
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hn
  have hne := (w.isUnit.map (Algebra.norm ℤ)).ne_zero
  nlinarith [sq_pos_of_ne_zero hne,sq_nonneg r]

end F57Residue
end
end
