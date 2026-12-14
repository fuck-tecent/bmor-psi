import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIMobiusHecke
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ray

open Filter NumberField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CMGold MaynardFiniteRay IsDedekindDomain
open scoped RestrictedProduct Classical nonZeroDivisors
noncomputable section

private abbrev algebraicDivisible : DivisibleBy (Additive (↥qbar)ˣ) ℕ := by
  apply divisibleByOfSMulRightSurj
  intro n hn z
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : (↥qbar)) (Nat.pos_of_ne_zero hn)
  have h0 : a ≠ 0 := by
    intro h
    exact z.toMul.ne_zero (by rw [←ha,h,zero_pow hn])
  refine ⟨Additive.ofMul (Units.mk0 a h0), ?_⟩
  apply Additive.toMul.injective
  change (Units.mk0 a h0)^n = z.toMul
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0,ha])

private theorem extend_group {H G : Type} [CommGroup H] [CommGroup G] (i : H →* G)
    (hi : Function.Injective i) (f : H →* (↥qbar)ˣ) : ∃ g : G →* (↥qbar)ˣ, ∀ x : H, g (i x) = f x := by
  let : DivisibleBy (Additive (↥qbar)ˣ) ℕ := algebraicDivisible
  let : DivisibleBy (Additive (↥qbar)ˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let : Module.Injective ℤ (Additive (↥qbar)ˣ) := (Module.Baer.of_divisible _).injective
  let j := (MonoidHom.toAdditive i).toIntLinearMap
  let L := (MonoidHom.toAdditive f).toIntLinearMap
  have hj : Function.Injective j := fun x y h => Additive.toMul.injective (hi h)
  obtain ⟨g,hg⟩ := Module.Injective.out j hj L
  exact ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom,fun x => hg (Additive.ofMul x)⟩

private theorem extend_monoid {M G : Type} [CommMonoid M] [CommGroup G]
    (i : M →* G) (f : M →* (↥qbar)ˣ) (h : ∀ a b, i a = i b → f a = f b) :
    ∃ g : G →* (↥qbar)ˣ, ∀ x : M, g (i x) = f x := by
  let H : Subgroup (G × (↥qbar)ˣ) := {
    carrier := {z | ∃ a b : M, z = (i a / i b, f a / f b)}
    one_mem' := ⟨1,1,by simp; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a*c,b*d,by simp only [map_mul,Prod.mk_mul_mk,div_mul_div_comm]⟩
    inv_mem' := by
      rintro _ ⟨a,b,rfl⟩
      exact ⟨b,a,by simp only [Prod.inv_mk,inv_div]⟩ }
  let π := (MonoidHom.fst G (↥qbar)ˣ).comp H.subtype
  let φ := (MonoidHom.snd G (↥qbar)ˣ).comp H.subtype
  have hi : Function.Injective π := by
    apply (injective_iff_map_eq_one π).mpr
    rintro ⟨z,hz⟩
    obtain ⟨a,b,he⟩ := hz
    subst z
    change i a / i b = 1 → _
    intro hab
    apply Subtype.ext
    change (i a / i b, f a / f b) = (1,1)
    rw [hab, h a b (div_eq_one.mp hab), show f b / f b = 1 from div_eq_one.mpr rfl]
  obtain ⟨g,hg⟩ := extend_group π hi φ
  refine ⟨g,fun a => ?_⟩
  have hm : (i a,f a) ∈ H := ⟨a,1,by rw [map_one,map_one,div_one,div_one]⟩
  exact hg ⟨(i a,f a),hm⟩

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
  {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

private def component (x : Idele K) (v : FinPlace K) : v.place.Completion :=
  (x (.fin v)).val

private def near (d : Ideal (𝓞 K)) (x : Idele K) : Prop :=
  ∀ v : FinPlace K, v.radius (d : FracIdeal K) ≠ 1 →
    ‖component x v - 1‖ ≤ v.radius (d : FracIdeal K)

private lemma radius_le (d : Ideal (𝓞 K)) (v : FinPlace K) : v.radius (d : FracIdeal K) ≤ 1 := by
  have hle : (d : FracIdeal K) ≤ (⊤ : Ideal (𝓞 K)) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr le_top
  simpa only [FractionalIdeal.coeIdeal_top, map_one] using v.radius_mono hle

private lemma near_mul {x y : Idele K} (hx : near d x) (hy : near d y) : near d (x*y) := by
  intro v hv
  have hx1 : ‖component x v‖ ≤ 1 := by
    have hm := IsUltrametricDist.norm_add_le_max (component x v - 1) 1
    rw [sub_add_cancel, norm_one] at hm
    exact hm.trans (max_le ((hx v hv).trans (radius_le d v)) le_rfl)
  change ‖component x v * component y v - 1‖ ≤ _
  rw [show component x v * component y v - 1 =
      component x v * (component y v - 1) + (component x v - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hx v hv))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx1).trans (hy v hv)

private def integralRay (d : Ideal (𝓞 K)) : Submonoid (Idele K × Ideal (𝓞 K)) where
  carrier := {p | (Idele.ideal p.1 : FracIdeal K) = p.2 ∧ p.2 ≠ 0 ∧ IsCoprime p.2 d ∧ near d p.1}
  one_mem' := by
    refine ⟨?_,one_ne_zero,isCoprime_one_left,?_⟩
    · change (Idele.ideal (1 : Idele K) : FracIdeal K) = (↑(1 : Ideal (𝓞 K)) : FracIdeal K)
      rw [map_one, Units.val_one, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
    · intro v _
      change ‖(1 : v.place.Completion) - 1‖ ≤ _
      rw [sub_self, norm_zero]; exact v.radius_nonneg _
  mul_mem' := by
    rintro ⟨x,I⟩ ⟨y,J⟩ ⟨hx,hi,hc,hn⟩ ⟨hy,hj,hd,hm⟩
    refine ⟨?_,mul_ne_zero hi hj,hc.mul_left hd,near_mul hn hm⟩
    change (Idele.ideal (x*y) : FracIdeal K) = (↑(I*J) : FracIdeal K)
    rw [map_mul, Units.val_mul, FractionalIdeal.coeIdeal_mul]
    exact congrArg₂ (· * ·) hx hy

private lemma congruence {x y : Idele K} {a : Kˣ} (he : x = Idele.diag a * y)
    (hx : near d x) (hy : near d y) {b c : 𝓞 K} (hcb : (c : K) = a.val * b) :
    Ideal.Quotient.mk d c = Ideal.Quotient.mk d b := by
  have hm : algebraMap (𝓞 K) K (c - b) ∈ (d : FracIdeal K) := by
    apply FinPlace.mem_iff_le_radius.mpr
    intro v
    by_cases hv : v.radius (d : FracIdeal K) = 1
    · rw [hv]; exact v.abv_le_one _
    change v.place.abv (algebraMap (𝓞 K) K (c - b)) ≤ _
    rw [← Place.norm_algebraMap (v := v.place), map_sub, map_sub]
    let f := algebraMap K v.place.Completion
    have hc : ‖f (c : K)‖ ≤ 1 := by unfold f; rw [Place.norm_algebraMap]; exact v.abv_le_one _
    have hb : ‖f (b : K)‖ ≤ 1 := by unfold f; rw [Place.norm_algebraMap]; exact v.abv_le_one _
    have hxy : component x v = f a.val * component y v := by
      rw [he]
      change ((Idele.diag a (.fin v)).val * component y v) = _
      rw [Idele.diag_apply_val]
    have heq : f (c : K) - f (b : K) = f (b : K) * (component x v - 1) +
        -(f (c : K) * (component y v - 1)) := by rw [hcb, map_mul, hxy]; ring
    change ‖f (c : K) - f (b : K)‖ ≤ _
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hx v hv)
    · rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hy v hv)
  obtain ⟨z,hz,heq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hm
  have hz' : z = c - b := Subtype.val_injective heq
  exact sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hz' ▸ hz)

omit [NumberField K] in
private lemma lift_unit {J : Ideal (𝓞 K)} (hj : J ≠ 0) (hc : IsCoprime J d) :
    ∃ b ∈ J, b ≠ 0 ∧ Ideal.Quotient.mk d b = 1 := by
  obtain ⟨b,hb,c,hc',hbc⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hb1 : Ideal.Quotient.mk d b = 1 := by
    have h := congrArg (Ideal.Quotient.mk d) hbc
    rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hc', add_zero, map_one] at h
  by_cases hb0 : b = 0
  · have hd : d = ⊤ := (Ideal.eq_top_iff_one d).mpr (by simpa [show c = 1 by simpa [hb0] using hbc] using hc')
    obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    refine ⟨z,hz,hz0,?_⟩
    rw [← hb1, Ideal.Quotient.eq, hd]; trivial
  exact ⟨b,hb,hb0,hb1⟩

private lemma consistent (hξ : Realizes χ ξ) (p q : integralRay d)
    (he : p.val.1 / q.val.1 ∈ (Idele.diag (K := K)).range) : ξ p.val.2 = ξ q.val.2 := by
  obtain ⟨a,ha⟩ := he
  have hxy' : p.val.1 = Idele.diag a * q.val.1 := (eq_div_iff_mul_eq'.mp ha).symm
  obtain ⟨hx,_,_,hn⟩ := p.property
  obtain ⟨hy,hj,hc,hm⟩ := q.property
  have hij : (↑p.val.2 : FracIdeal K) = FractionalIdeal.spanSingleton (𝓞 K)⁰ a.val * q.val.2 := by
    rw [← hx, hxy', map_mul, Units.val_mul, Idele.ideal_diag, coe_toPrincipalIdeal, hy]
  obtain ⟨b,hb,hb0,hb1⟩ := lift_unit hj hc
  have hab : a.val * (b : K) ∈ (↑p.val.2 : FracIdeal K) := by
    rw [hij]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mem_coeIdeal_of_mem _ hb)
  obtain ⟨c,_,heq⟩ := (FractionalIdeal.mem_coeIdeal _).mp hab
  have hc0 : c ≠ 0 := fun hh => (mul_ne_zero a.ne_zero (show (b : K) ≠ 0 from
    fun e => hb0 (Subtype.val_injective e))) (by rw [← heq,hh,map_zero])
  have hcb : spanI c * q.val.2 = spanI b * p.val.2 := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only [spanI]
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
      hij, heq, map_mul, mul_assoc, mul_left_comm]
  have ht := congrArg ξ hcb
  rw [map_mul, map_mul, hξ c hc0, hξ b hb0, congruence hxy' hn hm heq, hb1,
    map_one, one_mul, one_mul] at ht
  exact ht.symm

private lemma ray_character (hd : d ≠ 0) (hξ : Realizes χ ξ) :
    ∃ ψ : CFT.Hecke K, ∀ p : integralRay d, (ψ p.val.1 : ℂ) = ξ p.val.2 := by
  let : Finite (𝓞 K ⧸ d) := Ring.HasFiniteQuotients.finiteQuotient hd
  let val : integralRay d →* ℂ := ξ.toMonoidHom.comp ((MonoidHom.snd _ _).comp (integralRay d).subtype)
  have hn (p : integralRay d) : val p ≠ 0 := (hξ.support p.property.2.1).mpr p.property.2.2.1
  have halg (p : integralRay d) : val p ∈ qbar := by
    obtain ⟨z,hz,he⟩ := principal_power p.property.2.1
    change ξ p.val.2 ∈ qbar
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero (classNumber_ne_zero K))
    rw [← map_pow,he,hξ z hz]
    have hu : IsUnit (Ideal.Quotient.mk d z) := (unit_residue _).mpr (he ▸ p.property.2.2.1.pow_left)
    apply IsAlgebraic.of_pow (Nat.card_pos (α := (𝓞 K ⧸ d)ˣ))
    have hu' : (Ideal.Quotient.mk d z) ^ Nat.card (𝓞 K ⧸ d)ˣ = 1 :=
      congrArg Units.val (show hu.unit ^ Nat.card (𝓞 K ⧸ d)ˣ = 1 from pow_card_eq_one')
    rw [← map_pow,hu',map_one]; exact isAlgebraic_one
  let coeff := val.codRestrict qbar halg
  let lift : integralRay d →* (↥qbar)ˣ := {
    toFun p := Units.mk0 (coeff p) (fun h => hn p (congrArg Subtype.val h))
    map_one' := Units.ext (map_one coeff)
    map_mul' p q := Units.ext (map_mul coeff p q) }
  let quo := QuotientGroup.mk' (Idele.diag (K := K)).range
  let morph : integralRay d →* (Idele K ⧸ (Idele.diag (K := K)).range) :=
    quo.comp ((MonoidHom.fst _ _).comp (integralRay d).subtype)
  have hcompat (p q : integralRay d) (he : morph p = morph q) : lift p = lift q := by
    apply Units.ext
    apply Subtype.ext
    apply consistent hξ p q
    exact QuotientGroup.eq_iff_div_mem.mp he
  obtain ⟨ext,hext⟩ := extend_monoid (M := integralRay d)
    (G := Idele K ⧸ (Idele.diag (K := K)).range) morph lift hcompat
  let g := (Units.coeHom _).comp (ext.comp quo)
  have hg (p : integralRay d) : (g p.val.1 : ℂ) = ξ p.val.2 := by
    change ((ext (morph p) : qbar) : ℂ) = _
    rw [hext]; rfl
  have hopen : IsOpen (g.ker : Set (Idele K)) := by
    have hF : (d : FracIdeal K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hd
    let support : Set (FinPlace K) := {v | v.radius (d : FracIdeal K) ≠ 1}
    have hf : support.Finite := eventually_cofinite.mp (FinPlace.eventually_radius hF)
    let _ := hf.fintype
    let U := ⋂ v : support, {x : Idele K | ‖component x v - 1‖ <
      (v : FinPlace K).radius (d : FracIdeal K)}
    have ho : IsOpen U := by
      apply isOpen_iInter_of_finite
      intro v
      have hcont : Continuous fun x : Idele K => component x v :=
        Units.continuous_val.comp (Idele.continuous_eval (.fin v.val))
      exact isOpen_lt (hcont.sub continuous_const).norm continuous_const
    have hu : (1 : Idele K) ∈ U := Set.mem_iInter.mpr fun v => by
      change ‖(1 : v.val.place.Completion) - 1‖ < _
      rw [sub_self,norm_zero]; exact v.val.radius_pos hF
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    refine mem_of_superset (inter_mem (ho.mem_nhds hu)
      ((Idele.isOpen_level ∅).mem_nhds (Idele.level ∅).one_mem)) ?_
    rintro x ⟨hx,hx'⟩
    have hx1 : (Idele.ideal x : FracIdeal K) = (↑(1 : Ideal (𝓞 K)) : FracIdeal K) := by
      rw [(Idele.ideal_eq_one x).mpr hx', Units.val_one, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
    have hnear : near d x := fun v hv => (show ‖component x v - 1‖ < _ from
      Set.mem_iInter.mp hx ⟨v,hv⟩).le
    have h : (g x : ℂ) = ξ 1 := hg ⟨(x,1),hx1,one_ne_zero,isCoprime_one_left,hnear⟩
    exact MonoidHom.mem_ker.mpr (Subtype.ext (h.trans (map_one ξ)))
  have hp (a : Kˣ) : g (Idele.diag a) = 1 := by
    have h : quo (Idele.diag a) = 1 := QuotientGroup.eq_one_iff _ |>.mpr ⟨a,rfl⟩
    simp only [g,MonoidHom.comp_apply,h,map_one]
  exact ⟨{ toChar := ⟨g,hopen⟩, principal := hp },hg⟩

theorem ray_euler (hd : d ≠ 0) (hξ : Realizes χ ξ) :
    ∃ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)),
      (∀ v ∈ S, ξ v.asIdeal = 0) ∧ ∀ v ∉ S, (ψ.euler v : ℂ) = ξ v.asIdeal := by
  obtain ⟨ψ,hψ⟩ := ray_character hd hξ
  let support : Set (FinPlace K) := {v | ¬ IsCoprime v.asIdeal d}
  have hmem {v : FinPlace K} (hv : v ∈ support) : d ≤ v.asIdeal := by
    by_contra h
    have hmax := v.isMaximal
    have hlt : v.asIdeal < v.asIdeal ⊔ d := lt_of_le_not_ge le_sup_left (fun he => h (le_sup_right.trans he))
    exact hv (Ideal.isCoprime_iff_sup_eq.mpr (hmax.1.2 _ hlt))
  have hf : support.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) d.absNorm).subset
      fun _ hv => Nat.le_of_dvd (CMGold.absNorm_pos hd) (Ideal.absNorm_dvd_absNorm_of_le (hmem hv))
  refine ⟨ψ,hf.toFinset,?_,?_⟩
  · intro v hv
    exact not_ne_iff.mp fun h => (hf.mem_toFinset.mp hv) ((hξ.support v.ne_bot).mp h)
  intro v hv
  have hc : IsCoprime v.asIdeal d := by simpa [support] using hv
  have hr : v.radius (d : FracIdeal K) = 1 := by
    obtain ⟨b,hb,c,hc',hbc⟩ := Ideal.isCoprime_iff_exists.mp hc
    have hn : c ∉ v.asIdeal := fun h => v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr
      (hbc ▸ v.asIdeal.add_mem hb h))
    apply le_antisymm (radius_le d v)
    rw [← (v.abv_eq_one_iff c).mpr hn]
    exact v.abv_le_radius (FractionalIdeal.mem_coeIdeal_of_mem _ hc')
  have hs (y : v.place.Completionˣ) : near d (Idele.single (.fin v) y) := by
    intro w hw
    have hn : w ≠ v := fun he => hw (he.symm ▸ hr)
    unfold component
    rw [Idele.single_ne (mt Place.fin.inj hn) y, Units.val_one, sub_self, norm_zero]
    exact w.radius_nonneg _
  have hu : ψ.Unramified v := by
    intro y hy
    have hx : Idele.single (.fin v) y ∈ Idele.level (∅ : Set (Place K)) :=
      (Idele.single_mem_level y).mpr (fun _ => hy)
    have he : (Idele.ideal (Idele.single (.fin v) y) : FracIdeal K) =
        (↑(1 : Ideal (𝓞 K)) : FracIdeal K) := by
      rw [(Idele.ideal_eq_one _).mpr hx, Units.val_one, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]
    have ht : (ψ (Idele.single (.fin v) y) : ℂ) = ξ 1 :=
      hψ ⟨(_,1),he,one_ne_zero,isCoprime_one_left,hs y⟩
    exact Subtype.ext (ht.trans (map_one ξ))
  rw [hu.euler_eq,CFT.Hecke.component_apply]
  have he : (Idele.ideal (Idele.single (.fin v) v.uniformizer) : FracIdeal K) = v.asIdeal := by
    rw [Idele.ideal_single,v.ord_uniformizer,zpow_one,FractionalIdeal.coe_mk0]
  exact hψ ⟨(_,v.asIdeal),he,v.ne_bot,hc,hs _⟩

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ray
