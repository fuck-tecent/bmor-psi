import Conjectures.Goldbach.Anon16Fermat5p11.Part046

noncomputable section
namespace F511Field
open NumberField Module F511Signature IsDedekindDomain
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K} {P : Places K}
private def rep (ht : g t = 0) (i : Bits) : U K := (product_unit ht i).unit

private theorem rep_val (ht : g t = 0) (i : Bits) :
    algebraMap (𝓞 K) K (rep ht i : 𝓞 K) = product (t:K) i :=
  product_map (algebraMap (𝓞 K) K) t i

private theorem coepow (z : U K) : ((z ^ 2 : U K) : 𝓞 K) = (z : 𝓞 K) ^ 2 := by simp [sq]

private theorem u_ne (z : U K) : algebraMap (𝓞 K) K (z : 𝓞 K) ≠ 0 :=
  (z.isUnit.map (algebraMap (𝓞 K) K)).ne_zero

theorem sign_span (hK : finrank ℚ K = 5) (ht : g t = 0)
    (hs : ∀ i, signs P (product (t:K) i) = signBits i) (x : U K) :
    ∃ i : Bits, ∃ z : U K, x = rep ht i * z^2 := by
  apply span32 hK
  intro i j z h
  apply signBits_inj
  have he := congrArg (fun v : U K => algebraMap (𝓞 K) K (v : 𝓞 K)) h
  simp only [Units.val_mul,coepow,map_mul,map_pow,rep_val] at he
  rw [← hs,← hs,he,signs_square P (u_ne z)]

def Allowed (s : Bits) : Prop :=
  s.1 = s.2.1 ∧ s.2.2.1 = s.2.2.2.1 ∧ s.2.2.2.2 = false

def candidates {R : Type*} [CommRing R] (t e : R) : Prop :=
  e = 1 ∨ e = t+1 ∨ e = t-1 ∨ e = (t+1)*(t-1)

theorem unit_class (hK : finrank ℚ K = 5) (ht : g t = 0)
    (hs : ∀ i, signs P (product (t:K) i) = signBits i) (x : U K)
    (hx : Allowed (signs P ((x:𝓞 K):K))) :
    ∃ e : 𝓞 K, candidates t e ∧ ∃ z : U K, (x : 𝓞 K) = e * (z:𝓞 K)^2 := by
  obtain ⟨⟨i,j,k,l,m⟩,z,hz⟩ := sign_span hK ht hs x
  change Allowed (signs P (algebraMap (𝓞 K) K (x:𝓞 K))) at hx
  rw [hz,Units.val_mul,coepow,map_mul,map_pow,rep_val,signs_square P (u_ne z),hs] at hx
  obtain ⟨rfl,rfl,rfl⟩ := real_allowed i j k l m hx.1 hx.2.1 hx.2.2
  refine ⟨product t (i,j,false,false,false),?_,z,?_⟩
  · cases i <;> cases j <;> simp [product,pick,candidates]
  · rw [hz,Units.val_mul,coepow]
    rfl

theorem global_class [IsPrincipalIdealRing (𝓞 K)] (hK : finrank ℚ K = 5) (ht : g t = 0)
    (hs : ∀ i, signs P (product (t:K) i) = signBits i)
    {x : K} (hx : x ≠ 0)
    (heven : ∀ v : HeightOneSpectrum (𝓞 K), ∃ z : K, v.valuation K x = v.valuation K z ^ 2)
    (hpos : Allowed (signs P x)) :
    ∃ e : 𝓞 K, candidates t e ∧ ∃ z : K, x = (e:K) * z ^ 2 := by
  obtain ⟨u,y,hy⟩ := unit_square (R := 𝓞 K) hx heven
  have hy0 : y ≠ 0 := by intro e; simp [hy,e] at hx
  rw [hy,signs_square P hy0] at hpos
  obtain ⟨e,he,z,hz⟩ := unit_class hK ht hs u hpos
  refine ⟨e,he,algebraMap (𝓞 K) K (z:𝓞 K) * y, ?_⟩
  rw [hy,hz,map_mul,map_pow,mul_pow,mul_assoc]

theorem all_positive [IsPrincipalIdealRing (𝓞 K)] (hK : finrank ℚ K = 5) (ht : g t = 0)
    (hs : ∀ i, signs P (product (t:K) i) = signBits i)
    {x : K} (hx : x ≠ 0)
    (heven : ∀ v : HeightOneSpectrum (𝓞 K), ∃ z : K, v.valuation K x = v.valuation K z ^ 2)
    (hpos : signs P x = (false,false,false,false,false)) :
    IsSquare x := by
  obtain ⟨u,y,hy⟩ := unit_square (R := 𝓞 K) hx heven
  have hy0 : y ≠ 0 := by intro e; simp [hy,e] at hx
  obtain ⟨⟨i,j,k,l,m⟩,z,hz⟩ := sign_span hK ht hs u
  rw [hy,signs_square P hy0,hz,Units.val_mul,coepow,map_mul,map_pow,rep_val,
    signs_square P (u_ne z),hs] at hpos
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := independent i j k l m hpos
  refine ⟨algebraMap (𝓞 K) K (z:𝓞 K) * y, ?_⟩
  rw [hy,hz,Units.val_mul,coepow,map_mul,map_pow,rep_val,← sq,mul_pow]
  simp [product,pick]

end F511Field
