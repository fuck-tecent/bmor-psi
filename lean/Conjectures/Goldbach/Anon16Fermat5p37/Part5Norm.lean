import Conjectures.Goldbach.Anon16Fermat5p37.Part5Table

/- A norm certificate is a short signed sum of the real cyclotomic traces.
All eighteen conjugates can be evaluated at 8 modulo Φ₃₇(8).
The complex absolute value bound removes the modular ambiguity. -/
noncomputable section
namespace F537Real.Table
open NumberField Cyclo Polynomial Module
open scoped NumberField
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem aux_root (i : Fin 18) :
    aeval ((lam*A i: R):K) f = 0 := by
  apply emb.toRatAlgHom.injective
  change emb.toRatAlgHom (aeval ((lam*A i:R):K) f) = emb.toRatAlgHom 0
  rw [map_zero,←aeval_algHom_apply emb.toRatAlgHom]
  have h := root (hw.pow_of_coprime (i.val+1) ((by decide :
    ∀ j : Fin 18, (j.val+1).Coprime 37) i))
  rw [← image] at h
  exact h

def σ (i : Fin 18) : K →ₐ[ℚ] K :=
  (AdjoinRoot.lift (f:=f) (algebraMap ℚ K) ((lam*A i:R):K)
    (by rw [←aeval_def];exact aux_root i)).toRatAlgHom

theorem σ_L (i : Fin 18) : σ i L = ((lam*A i:R):K) :=
  AdjoinRoot.lift_root (f:=f) (i:=algebraMap ℚ K) (a:=((lam*A i:R):K))
    (by rw [←aeval_def]; exact aux_root i)

theorem σ_bij : Function.Bijective σ := by
  have hinj : Function.Injective σ := by
    intro i j he
    have h := congrArg (fun g : K →ₐ[ℚ] K => g L) he
    change σ i L = σ j L at h
    rw [σ_L,σ_L] at h
    by_contra hn
    exact (diff_unit i j hn).ne_zero
      (sub_eq_zero.mpr (mul_left_cancel₀ lam_prime.ne_zero (RingOfIntegers.ext h)))
  apply hinj.bijective_of_nat_card_le
  rw [Nat.card_fin,←degree]
  exact card_algHom_le_finrank ℚ K K

def autos : Fin 18 ≃ (K ≃ₐ[ℚ] K) := (Equiv.ofBijective σ σ_bij).trans
  (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ K).symm

theorem galois : IsGalois ℚ K := IsGalois.of_card_aut_eq_finrank ℚ K
  (by rw [←Nat.card_congr autos,Nat.card_fin,degree])

def act (i : Fin 18) := RingOfIntegers.mapRingHom (autos i).toRingEquiv.toRingHom

theorem act_lam (i : Fin 18) : act i lam = lam*A i := by
  have h : (autos i).toAlgHom = σ i :=
    (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ K).apply_symm_apply _
  apply RingOfIntegers.ext
  change (autos i).toAlgHom L = _
  rw [h,σ_L]

theorem norm_act (i : Fin 18) (x : R) : Algebra.norm ℤ (act i x) = Algebra.norm ℤ x := by
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,Algebra.coe_norm_int]
  exact Algebra.norm_eq_of_algEquiv (autos i) _

theorem prod_act (x : R) : (Algebra.norm ℤ x : R) = ∏ i, act i x := by
  let _ := galois
  apply (IsFractionRing.injective R K)
  rw [map_prod,map_intCast]
  have e := Algebra.norm_eq_prod_automorphisms ℚ (x:K)
  rw [←Algebra.coe_norm_int,map_intCast,←Fintype.prod_equiv autos
    (fun i => autos i (x:K)) (fun g => g (x:K)) (fun _ => rfl)] at e
  exact e

def charTerm (d : ℕ) : R :=
  let a := if d % 19 = 0 then 1 else 2-lam*u (d % 19)
  if d < 19 then a else -a

def elt (s : List ℕ) : R := (s.map charTerm).sum

theorem trace_value (i : Fin 18) (n : ℕ) :
    inc (act i (2-lam*u n)) =
      w^((i.val+1)*n) + (w^((i.val+1)*n))⁻¹ := by
  rw [map_sub,map_ofNat,map_mul,act_lam,u,map_U,act_lam,map_sub,map_ofNat,map_mul,map_U]
  change 2-inc (lam*u (i.val+1))*U (inc (lam*u (i.val+1))) n = _
  rw [image,TU (pow_ne_zero _ (hw.ne_zero (by decide))),←pow_mul]
  unfold T
  ring

theorem small (x : R) (h : ∀ i, ∀ φ : E →+* ℂ, ‖φ (inc (act i x))‖ ≤ 20) :
    (Algebra.norm ℤ x).natAbs ≤ 20^18 := by
  let φ := Classical.choice (inferInstance : Nonempty (E →+* ℂ))
  have hn : ‖φ (inc ((Algebra.norm ℤ x):R))‖ ≤ (20:ℝ)^18 := by
    rw [prod_act,map_prod,map_prod,norm_prod]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun i _ => norm_nonneg (φ (inc (act i x)))) (fun i _ => h i φ)
  rw [map_intCast,map_intCast,Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs] at hn
  exact_mod_cast hn

set_option maxHeartbeats 1200000 in
theorem term_bound (i : Fin 18) (φ : E →+* ℂ) (d : ℕ) :
    ‖φ (inc (act i (charTerm d)))‖ ≤ 2 := by
  have h (n : ℕ) : ‖φ (inc (act i (2-lam*u n)))‖ ≤ 2 := by
    have hw' : ‖φ w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      (by rw [←map_pow,hw.pow_eq_one,map_one] : φ w ^37 = 1) (by decide)
    rw [trace_value,map_add,map_inv₀,map_pow]
    exact (norm_add_le _ _).trans (by rw [norm_inv,norm_pow,hw',one_pow];norm_num)
  unfold charTerm
  dsimp only
  split_ifs <;> try simp only [map_neg,norm_neg,map_one,norm_one]
  all_goals first | exact h _ | norm_num

theorem elt_bound (s : List ℕ) (hl : s.length ≤ 10) :
    (Algebra.norm ℤ (elt s)).natAbs ≤ 20^18 := by
  apply small
  intro i φ
  suffices ‖φ (inc (act i (elt s)))‖ ≤ 2*(s.length:ℝ) by
    have : (s.length:ℝ) ≤ 10 := by exact_mod_cast hl
    linarith
  clear hl
  induction s with
  | nil => simp [elt]
  | cons d s ih =>
    rw [show elt (d::s) = charTerm d + elt s by simp [elt],map_add,map_add,map_add]
    refine (norm_add_le _ _).trans ((add_le_add (term_bound i φ d) ih).trans ?_)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

local instance : NeZero M := ⟨by decide⟩
local instance : IsCyclotomicExtension {37} ℚ E := by
  have h := CyclotomicField.isCyclotomicExtension 37 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 37 ℚ) (DivisionRing.toRatAlgebra (R:=E))] at h
  exact h

theorem eval8 : ∃ ρ : 𝓞 E →+* ZMod M, ρ hw.toInteger = 8 := by
  have hy : aeval (8:ZMod M) (minpoly ℤ hw.integralPowerBasis.gen) = 0 := by
    rw [hw.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change aeval (8:ZMod M) (minpoly ℤ w) = 0
    have he : minpoly ℤ w = cyclotomic 37 ℤ := by
      convert (cyclotomic_eq_minpoly hw (by decide)).symm using 1
      congr 1
    rw [he,cyclotomic_prime]
    simp only [map_sum,map_pow,aeval_X]
    decide +kernel
  refine ⟨(hw.integralPowerBasis.lift 8 hy).toRingHom,?_⟩
  rw [← hw.integralPowerBasis_gen]
  exact PowerBasis.lift_gen _ _ _

theorem red_trace (ρ : 𝓞 E →+* ZMod M) (hρ : ρ hw.toInteger = 8)
    (i : Fin 18) (n : ℕ) :
    let a := ((i.val+1)*n) % 37
    ρ (RingOfIntegers.mapRingHom emb (act i (2-lam*u n))) = 8^a+8^(37-a) := by
  let a := ((i.val+1)*n) % 37
  have hm : w^((i.val+1)*n) = w^a := by
    rw [←Nat.mod_add_div ((i.val+1)*n) 37,pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  have ha : (w^a)⁻¹=w^(37-a) := by
    have hn := pow_ne_zero a (hw.ne_zero (by decide))
    rw [←mul_right_inj' hn,mul_inv_cancel₀ hn,←pow_add,Nat.add_sub_of_le
      (show a ≤ 37 by unfold a; omega),hw.pow_eq_one]
  have h : RingOfIntegers.mapRingHom emb (act i (2-lam*u n)) =
      hw.toInteger^a+hw.toInteger^(37-a) := by
    apply RingOfIntegers.ext
    change inc (act i (2-lam*u n)) = w^a+w^(37-a)
    rw [trace_value,hm,ha]
  dsimp only
  rw [h,map_add,map_pow,map_pow,hρ]

theorem red_term (ρ : 𝓞 E →+* ZMod M) (hρ : ρ hw.toInteger = 8)
    (i : Fin 18) (d : ℕ) :
    ρ (RingOfIntegers.mapRingHom emb (act i (charTerm d))) =
      ↑(wt (i.val+1) d) := by
  let n := d % 19
  let a := (i.val+1)*n % 37
  let v := if n=0 then 1 else 8^a+8^(37-a)
  have hle : v ≤ 2*M := by
    have hh : ∀ j : Fin 18, ∀ k : Fin 19,
        (if k.val = 0 then 1 else 8^((j.val+1)*k.val % 37)+
          8^(37-((j.val+1)*k.val % 37))) ≤ 2*M := by decide +kernel
    exact hh i ⟨n,Nat.mod_lt _ (by decide)⟩
  let z := if n=0 then (1:R) else 2-lam*u n
  have hz : ρ (RingOfIntegers.mapRingHom emb (act i z)) = (v:ZMod M) := by
    unfold z v
    split
    · simp
    · rw [red_trace ρ hρ,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  change ρ (RingOfIntegers.mapRingHom emb (act i (if d < 19 then z else -z))) =
    ↑(if d < 19 then v else 2*M-v)
  split
  · exact hz
  · rw [map_neg,map_neg,map_neg,hz,Nat.cast_sub hle,Nat.cast_mul,ZMod.natCast_self,
      mul_zero,zero_sub]

theorem residue (s : List ℕ) : (Algebra.norm ℤ (elt s) : ZMod M).val = run s := by
  obtain ⟨ρ,hρ⟩ := eval8
  let g := ρ.comp (RingOfIntegers.mapRingHom emb)
  have hv (i : Fin 18) :
      g (act i (elt s)) = ↑((s.map (wt (i.val+1))).sum) := by
    unfold elt
    induction s with
    | nil => simp
    | cons d s ih =>
      simp only [List.map_cons,List.sum_cons,map_add,ih,Nat.cast_add]
      rw [RingHom.comp_apply,red_term ρ hρ]
  let a := fun j => (s.map (wt (j+1))).sum
  have h : (Algebra.norm ℤ (elt s) : ZMod M) = ↑((List.range 18).map a).prod := by
    rw [←map_intCast g,prod_act,map_prod,←List.prod_toFinset a List.nodup_range,
      List.toFinset_range,Finset.prod_range,Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ => hv i
  rw [h,ZMod.val_natCast]
  rfl

theorem magnitude (s : List ℕ) (hl : s.length ≤ 10) :
    mag s = (Algebra.norm ℤ (elt s)).natAbs := by
  unfold mag
  rw [←residue]
  have h := elt_bound s hl
  generalize Algebra.norm ℤ (elt s) = z at *
  have hM : 2*20^18 < M := by decide
  rcases le_or_gt 0 z with hz|hz
  · rw [show (z : ZMod M) = ↑z.natAbs by rw [Nat.cast_natAbs,abs_of_nonneg hz],
      ZMod.val_natCast_of_lt (by omega)]
    dsimp only; omega
  · have hn : (z:ZMod M) = -(z.natAbs:ZMod M) := by
      rw [Nat.cast_natAbs,abs_of_neg hz,Int.cast_neg,neg_neg]
    have hval := ZMod.val_natCast_of_lt (n:=M) (a:=z.natAbs) (by omega)
    have : NeZero (z.natAbs:ZMod M) := ⟨fun he => by rw [he,ZMod.val_zero] at hval;omega⟩
    rw [hn,ZMod.val_neg_of_ne_zero,hval]
    dsimp only; omega

end F537Real.Table
