import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FourthGramWords
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MixedAffineTranslations
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MixedFourCharacter

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem scaled_norm_sum {I : Type*} (s : Finset I) (f : I → ℂ) {K M : ℝ}
    (hK : 0≤K) (h : ∀ i∈s,K*‖f i‖≤M) :
    K*‖∑ i∈s,f i‖ ≤ s.card*M := by
  calc
    _ ≤ K*∑ i∈s,‖f i‖ := mul_le_mul_of_nonneg_left (norm_sum_le ..) hK
    _ = ∑ i∈s,K*‖f i‖ := Finset.mul_sum ..
    _ ≤ ∑ _i∈s,M := Finset.sum_le_sum h
    _ = _ := by simp

theorem restricted_fourth_moment {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (q d H : ℕ) [NeZero d], Squarefree q → (¬2∣q) → d.Coprime q →
      0<H → H^2≤d*q → (d:ℝ)≤((d*q:ℕ):ℝ)^(3/8:ℝ) →
      ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ), (∀ t∈tripleBox H,‖a t‖≤1) → (∀ r∈symmetricInterval H,‖w r‖≤1) →
      (d:ℝ)^2*‖restrictedWordMoment q d H a w‖ ≤ C*((d*q:ℕ):ℝ)^(15/8+η:ℝ) := by
  let δ := η/3
  have hδ : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨A,hA,hlevel⟩ := amplified_scalar_level hδ
  obtain ⟨B,hB,hτ⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  refine ⟨B^2*A,by positivity,?_⟩
  intro q d H _ hq ho hdq hH hs hsize a w ha hw
  let c := d*q
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hqpos := Nat.pos_of_ne_zero hq.ne_zero
  have hc : 0<c := Nat.mul_pos hd hqpos
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  let V := B*(c:ℝ)^δ
  let W := A*(c:ℝ)^(15/8+δ)
  have hV : 0≤V := by dsimp only [V]; positivity
  have hW : 0≤W := by dsimp only [W]; positivity
  have hnum : ((2:ℝ)^q.primeFactors.card) ≤ V := by
    have h₁ := prime_subsets_le_divisor_count hq.ne_zero
    have h₂ := Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne' (dvd_mul_left q d))
    apply le_trans _ (hτ c hc)
    exact_mod_cast h₁.trans h₂
  let S (s : Finset ℕ) := restrictedSubsetTerm (primeProduct (q.primeFactors \ s)) (primeProduct s) d H a w
  have hsub (s : Finset ℕ) (hh : s∈q.primeFactors.powerset) : (d:ℝ)^2*‖S s‖ ≤ V*W := by
    have hsub := Finset.mem_powerset.mp hh
    let k := primeProduct s
    let r := primeProduct (q.primeFactors \ s)
    have hsplit : k*r=q := split_prime_product hq hsub
    have hsf : Squarefree (k*r) := hsplit ▸ hq
    let : NeZero k := ⟨hsf.of_mul_left.ne_zero⟩
    let : NeZero r := ⟨hsf.of_mul_right.ne_zero⟩
    have hcop : d.Coprime (k*r) := hsplit ▸ hdq
    obtain ⟨hdk,hdr⟩ := Nat.coprime_mul_iff_right.mp hcop
    have hcop' : (d*k).Coprime r := Nat.coprime_mul_iff_left.mpr ⟨hdr,Nat.coprime_of_squarefree_mul hsf⟩
    have he : (d*k)*r=c := by dsimp only [c]; rw [mul_assoc,hsplit]
    have hodd : ¬2∣r := fun ht => ho (hsplit ▸ dvd_mul_of_dvd_right ht k)
    have hcnt : (scalarRoots k).card ≤ 2^q.primeFactors.card := by
      refine (scalar_roots_count hsf.of_mul_left).trans (Nat.pow_le_pow_right (by decide) ?_)
      rw [show k.primeFactors=s from Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp))]
      exact Finset.card_le_card hsub
    have hcntR : ((scalarRoots k).card:ℝ) ≤ V := (show ((scalarRoots k).card:ℝ) ≤ 2^q.primeFactors.card by exact_mod_cast hcnt).trans hnum
    change (d:ℝ)^2*‖restrictedSubsetTerm r k d H a w‖≤_
    rw [restricted_subset_roots hdk]
    apply (scaled_norm_sum _ _ (sq_nonneg (d:ℝ)) ?_).trans (mul_le_mul_of_nonneg_right hcntR hW)
    intro γ hγ
    let v := (ZMod.chineseRemainder hdk).symm (1,γ)
    have hγ' : v^2=1 := scalar_root_product hdk (Finset.mem_filter.mp hγ).2
    have hdk' : (d:ℝ)≤(d*k:ℕ) := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd (Nat.pos_of_ne_zero (NeZero.ne k))) (dvd_mul_right d k)
    have hrsize : (d:ℝ)≤(((d*k:ℕ):ℝ)*r)^(3/8:ℝ) := by simpa only [← Nat.cast_mul,he,c] using hsize
    have ht := hlevel r (d*k) H hsf.of_mul_right hodd hcop' hH (he ▸ hs) v hγ' a w ha hw d (Nat.cast_nonneg _) hdk' hrsize
    rw [← Nat.cast_mul (d*k) r,he] at ht
    rw [norm_mul,Complex.norm_natCast]
    change (d:ℝ)^2*((k:ℝ)*‖scalarLevelSum r (d*k) H v a w‖) ≤ W
    convert ht using 1
    push_cast; ring
  rw [restricted_word_expansion hq ho]
  have hpow : (q.primeFactors.powerset.card:ℝ) ≤ V := by simpa [Finset.card_powerset] using hnum
  calc
    _ ≤ (q.primeFactors.powerset.card:ℝ)*(V*W) := scaled_norm_sum _ S (sq_nonneg _) hsub
    _ ≤ V*(V*W) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hV hW)
    _ = _ := by
      have he : (c:ℝ)^δ*(c:ℝ)^δ*(c:ℝ)^(15/8+δ)=(c:ℝ)^(15/8+η) := by
        rw [← Real.rpow_add hcR,← Real.rpow_add hcR]
        congr 1; dsimp only [δ]; ring
      change (B*(c:ℝ)^δ)*((B*(c:ℝ)^δ)*(A*(c:ℝ)^(15/8+δ)))=B^2*A*(c:ℝ)^(15/8+η)
      rw [← he]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

variable {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    [Fintype (modulusHom (dvd_mul_left d q)).range] [DecidableEq (modulusHom (dvd_mul_left d q)).range]
    {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def mixedRegularGram (hq : Squarefree q) (b : Module.Basis I ℂ (supportedSpace (mixedEnd (d:=d) hq))) (H : ℕ) :=
  MonoidAlgebra.lift ℂ _ _ (quotientMatrixAction (modulusHom (dvd_mul_left d q)).rangeRestrict (matrixAction b (mixedRep hq)))
    (ringGramElement (q*d) H)

noncomputable def firstThreeWeight (H : ℕ) (t : ShiftTriple) : ℂ :=
  normalizedBoxWeight H t.1*normalizedBoxWeight H t.2.1*normalizedBoxWeight H t.2.2

theorem mixed_regular_fourth (hq : Squarefree q) (b : OrthonormalBasis I ℂ (supportedSpace (mixedEnd (d:=d) hq)))
    {H : ℕ} (hH : 0<H) :
    ((mixedRegularGram hq b.toBasis H)^2).trace =
      (Fintype.card (modulusHom (dvd_mul_left d q)).range:ℂ)*(Fintype.card (RingLine (ZMod d)):ℂ)*(H:ℂ)^4*
        restrictedWordMoment q d H (firstThreeWeight H) (normalizedBoxWeight H) := by
  let π := (modulusHom (dvd_mul_left d q)).rangeRestrict
  let R := matrixAction b.toBasis (mixedRep (d:=d) hq)
  let Q := (Fintype.card (modulusHom (dvd_mul_left d q)).range:ℂ)
  let D := (Fintype.card (RingLine (ZMod d)):ℂ)
  have hm (g : SL(2,ZMod (q*d))) : (R g).conjTranspose=R g⁻¹ :=
    orthonormal_action_star (mixedRep hq) (supported_isometry _ _ (mixed_end_adjoint hq)) b g
  have hnorm (v : Quadruple) : fourWeight H v=(H:ℂ)^4*(firstThreeWeight H (wordTriple v)*normalizedBoxWeight H v.2.2.2) := by
    have hn : (H:ℂ)≠0 := by exact_mod_cast hH.ne'
    dsimp only [fourWeight,firstThreeWeight,wordTriple,normalizedBoxWeight]
    field_simp
  have hb (g : SL(2,ZMod (q*d))) : ((quotientMatrixAction π R) g).trace =
      (if π g=1 then Q*(R g).trace else 0) := by
    have hh := quotient_block_trace (π g) (R g)
    by_cases he : π g=1 <;> simpa [quotientMatrixAction,he,Q] using hh
  rw [mixedRegularGram,gram_four_trace_expansion _ _ _ (lifted_star π R hm)]
  change (∑ v∈shiftBox H,fourWeight H v*((quotientMatrixAction π R) (fourGramWord (q*d) v)).trace)=
    Q*D*(H:ℂ)^4*restrictedWordMoment q d H (firstThreeWeight H) (normalizedBoxWeight H)
  rw [restrictedWordMoment,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  rw [hb]
  by_cases hs : scalarAt d 1 v
  · have hπ := (four_kernel_scalar (dvd_mul_left d q) v).mpr hs
    change π (fourGramWord (q*d) v)=1 at hπ
    simp only [hs,hπ,ite_true]
    have hχ : (R (fourGramWord (q*d) v)).trace=D*productWordTrace q v.1 v.2.1 v.2.2.1 v.2.2.2 :=
      (mixed_rep_trace hq b.toBasis _).trans (mixed_four_character hq v hπ)
    rw [hχ,hnorm]; ring
  · have hπ : π (fourGramWord (q*d) v)≠1 := fun h => hs ((four_kernel_scalar (dvd_mul_left d q) v).mp h)
    simp [hπ,hs]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem mixed_fourth_gate {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (q d H : ℕ) [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
       [Fintype (modulusHom (dvd_mul_left d q)).range] [DecidableEq (modulusHom (dvd_mul_left d q)).range]
       (hq : Squarefree q) {I : Type*} [Fintype I] [DecidableEq I] (b : OrthonormalBasis I ℂ (supportedSpace (mixedEnd (d:=d) hq))),
       (¬2∣q) → q.Coprime d → 0<H → H^2≤q*d → (d:ℝ)≤((q*d:ℕ):ℝ)^(3/8:ℝ) →
       let c := q*d
       (4*(c.divisors.card:ℝ)^2)^2*((((q*q.divisors.card)^2):ℕ):ℝ)*‖((mixedRegularGram hq b.toBasis H)^2).trace‖ ≤
         (c:ℝ)^2*(C*(c:ℝ)^(31/16+η:ℝ))^2 := by
  let δ := 2*η/9
  have hδ : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨A,hA,hmoment⟩ := restricted_fourth_moment hδ
  obtain ⟨B,hB,hτ⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  let C := max 1 (16*A*B^8)
  have hC : 1≤C := le_max_left _ _
  have hC2 : 16*A*B^8≤C^2 := (le_max_right ..).trans (le_self_pow₀ hC (by decide : (2:ℕ)≠0))
  refine ⟨C,by linarith,?_⟩
  intro q d H _ _ _ _ _ hq I _ _ b ho hcop hH hs hsize
  let c := q*d
  let T := (c.divisors.card:ℝ)
  let M := restrictedWordMoment q d H (firstThreeWeight H) (normalizedBoxWeight H)
  let Q := (Fintype.card (modulusHom (dvd_mul_left d q)).range:ℝ)
  let D := (Fintype.card (RingLine (ZMod d)):ℝ)
  let Z := (c:ℝ)^δ
  have hT : 0≤T := Nat.cast_nonneg _
  have hQ : 0≤Q := Nat.cast_nonneg _
  have hDn : 0≤D := Nat.cast_nonneg _
  have hc := Nat.mul_pos (Nat.pos_of_ne_zero hq.ne_zero) (Nat.pos_of_ne_zero (NeZero.ne d))
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have hcqd : ((q:ℝ)*d)=(c:ℝ) := (Nat.cast_mul q d).symm
  have hZ : 0≤Z := Real.rpow_nonneg hcR.le _
  have htq : (q.divisors.card:ℝ)≤T := by dsimp only [T,c]; exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne' (dvd_mul_right q d))
  have htd : (d.divisors.card:ℝ)≤T := by dsimp only [T,c]; exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne' (dvd_mul_left d q))
  have hq' : Q≤(d:ℝ)^3*T := by
    have hh := modulus_image_card (dvd_mul_left d q)
    rw [Nat.card_eq_fintype_card] at hh
    exact (show Q≤(d:ℝ)^3*d.divisors.card by dsimp only [Q]; exact_mod_cast hh).trans (mul_le_mul_of_nonneg_left htd (by positivity))
  have hd' : D≤(d:ℝ)*T := by
    have hh := ring_line_card d
    rw [Nat.card_eq_fintype_card] at hh
    exact (show D≤(d:ℝ)*d.divisors.card by dsimp only [D]; exact_mod_cast hh).trans (mul_le_mul_of_nonneg_left htd (by positivity))
  have h4 : (H:ℝ)^4≤(c:ℝ)^2 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (show (H:ℝ)^2≤c by exact_mod_cast hs) 2
  have ha (t : ShiftTriple) (_ : t∈tripleBox H) : ‖firstThreeWeight H t‖≤1 := by
    simp only [firstThreeWeight,norm_mul]
    calc
      _ ≤ (1:ℝ)*1*1 := by gcongr <;> exact box_weight_le_one hH _
      _ = _ := by norm_num
  have hm : (d:ℝ)^2*‖M‖ ≤ A*(c:ℝ)^(15/8+δ) := by
    simpa only [c,Nat.mul_comm d q] using hmoment q d H hq ho hcop.symm hH (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm]) _ _ ha (fun r _ => box_weight_le_one hH r)
  have htr : ‖((mixedRegularGram hq b.toBasis H)^2).trace‖=Q*D*(H:ℝ)^4*‖M‖ := by
    rw [mixed_regular_fourth hq b hH]
    simp only [norm_mul,norm_pow,Complex.norm_natCast,Q,D,M]
  have hτ' : T≤B*Z := hτ c hc
  have hexp : Z^8*(c:ℝ)^2*(c:ℝ)^(15/8+δ)=((c:ℝ)^(31/16+η))^2 := by
    dsimp only [Z]
    rw [← Real.rpow_mul_natCast hcR.le,← Real.rpow_natCast (c:ℝ) 2,← Real.rpow_add hcR,← Real.rpow_add hcR,← Real.rpow_mul_natCast hcR.le]
    congr 1; dsimp only [δ]; push_cast; ring
  change (4*T^2)^2*_*_ ≤ (c:ℝ)^2*_
  rw [htr]
  push_cast
  calc
    _ ≤ (4*T^2)^2*((q:ℝ)*T)^2*(((d:ℝ)^3*T)*((d:ℝ)*T)*(c:ℝ)^2*‖M‖) := by gcongr
    _ = ((q:ℝ)*d)^2*(16*T^8)*(c:ℝ)^2*((d:ℝ)^2*‖M‖) := by ring
    _ ≤ (c:ℝ)^2*(16*(B*Z)^8)*(c:ℝ)^2*(A*(c:ℝ)^(15/8+δ)) := by rw [hcqd]; gcongr
    _ = (c:ℝ)^2*((16*A*B^8)*(Z^8*(c:ℝ)^2*(c:ℝ)^(15/8+δ))) := by ring
    _ ≤ (c:ℝ)^2*(C^2*((c:ℝ)^(31/16+η))^2) := by rw [hexp]; gcongr
    _ = _ := by rw [mul_pow,hcqd]

end BlomerPascadiResearch

end
