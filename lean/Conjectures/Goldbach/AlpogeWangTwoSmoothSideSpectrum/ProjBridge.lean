import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.Affine
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjAvg

/- ProjBridge -/
section SourceProjBridge

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

lemma mass_lower (q : ℕ) [NeZero q] :
    (q:ℝ) * q.totient ≤ mass q := by
  have hu :
      (∑ y : ZMod q, if IsUnit y then (1:ℝ) else 0) = (q.totient:ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite Complex.ofReal,
      Complex.ofReal_one,Complex.ofReal_zero]
    rw [sum_on_units _ (fun a ha => by by_contra hn; simp [hn] at ha)]
    simp only [Units.isUnit,ite_true,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one]
  rw [mass_def,Fintype.sum_prod_type]
  calc
    _ = ∑ _ : ZMod q, (q.totient:ℝ) := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      rw [← hu]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : IsUnit y
      · have hp : Primitive (x,y) := ⟨0,↑(hy.unit⁻¹),by simp only [zero_mul,zero_add]; exact Units.inv_mul hy.unit⟩
        simp [hy,hp]
      · simp only [hy,ite_false]
        split <;> norm_num

lemma energy_le_projSq {q : ℕ} [NeZero q] (F : ZMod q → ZMod q → ℂ) :
    energy (fun v : RPoint q => F v.1 v.2) ≤ projSq F := by
  have hp := NeZero.pos q
  have ht := Nat.totient_pos.mpr hp
  unfold energy projSq
  rw [Fintype.sum_prod_type,sum_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mass_lower q)

def zRat (x : ℚ) : ZPoint := (x.num,x.den)

lemma zRat_inj : Function.Injective zRat := by
  intro x y h
  have hx : x.num = y.num := congrArg Prod.fst h
  have hy : x.den = y.den := by exact_mod_cast (show (x.den:ℤ) = y.den from congrArg Prod.snd h)
  exact Rat.ext hx hy

lemma zRat_prim (x : ℚ) : prim (zRat x) := by
  unfold prim zRat
  rw [Int.isCoprime_iff_gcd_eq_one]
  simpa [Int.gcd] using x.reduced.gcd_eq_one

lemma sum_positive_range {R : Type*} [AddCommMonoid R] (Q : ℕ) (F : ℕ → R) :
    (∑ q ∈ Icc 1 Q, F q) = ∑ i ∈ range Q, F (i+1) := by
  symm
  apply sum_bij (fun i _ => i+1)
  · intro i hi
    simp only [mem_range] at hi
    exact mem_Icc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro q hq
    obtain ⟨_,_⟩ := mem_Icc.mp hq
    exact ⟨q-1,mem_range.mpr (by omega),by omega⟩
  · exact fun _ _ => rfl

def RectSieve : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q M L : ℕ, 1 ≤ Q → 1 ≤ M → 1 ≤ L →
    ∀ (A : Finset ZPoint), (∀ v ∈ A, prim v ∧ v.1.natAbs ≤ M ∧ 0 < v.2 ∧ v.2.natAbs ≤ L) →
    DirectBound (Icc 1 Q) A (C * ((Q:ℝ) * M * L)^ε * ((Q:ℝ)^2 + (M:ℝ)*L))

def shifted (F : (i : ℕ) → ZMod (i+1) → ZMod (i+1) → ℂ) : Family
  | 0 => fun _ => 0
  | i+1 => fun v => F i v.1 v.2

lemma projective_of_rect (h : RectSieve) : ProjectiveSieve := by
  intro ε hε
  obtain ⟨C,hC,H⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro Q M L hQ hM hL A F hA hF
  have hz : ∀ v ∈ A.image zRat, prim v ∧ v.1.natAbs ≤ M ∧ 0 < v.2 ∧ v.2.natAbs ≤ L := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨zRat_prim x,(hA x hx).1,by simpa [zRat] using x.den_pos,by simpa [zRat] using (hA x hx).2⟩
  have hd := (H Q M L hQ hM hL _ hz).dual (by positivity) (fun _ hq => (mem_Icc.mp hq).1)
    (fun v hv => (hz v hv).1)
  have hf : NewOn (Icc 1 Q) (shifted F) := by
    intro q hq hq'
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
    cases q with
    | zero => omega
    | succ i => exact (top_iff _).mpr (hF i (mem_range.mpr (by omega)))
  have he := hd (shifted F) hf
  rw [sum_image zRat_inj.injOn] at he
  simp only [acts,sum_positive_range,shifted,red,zRat,Int.cast_natCast,rowEnergy_eq] at he
  exact le_trans he (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => energy_le_projSq (F i)) (by positivity))

theorem rationalSieve_of_rect (h : RectSieve) : RationalSieve :=
  rationalSieve_of_projective (projective_of_rect h)

end

end WangSieve

end SourceProjBridge

/- ProjCounting -/
section SourceProjCounting

namespace WangSieve.RPoint

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

variable {q d : ℕ}

def shrinkAdd (h : d ∣ q) : RPoint q →+ RPoint d where
  toFun := shrink h
  map_zero' := by simp [shrink,-ZMod.castHom_apply]
  map_add' := shrink_add h

def multiple (d : ℕ) (v : RPoint q) : Prop := d ∣ v.1.val ∧ d ∣ v.2.val

lemma multiple_iff [NeZero q] (h : d ∣ q) (v : RPoint q) :
    multiple d v ↔ shrink h v = 0 := by
  have he (a : ZMod q) : ZMod.castHom h (ZMod d) a = (a.val : ZMod d) := by
    rw [← map_natCast (ZMod.castHom h (ZMod d)),ZMod.natCast_zmod_val]
  simp only [multiple,shrink,Prod.mk_eq_zero,he,ZMod.natCast_eq_zero_iff]

lemma multiple_count [NeZero q] [NeZero d] (h : d ∣ q) :
    (∑ v : RPoint q, if multiple d v then (1 : ℝ) else 0) =
      (q:ℝ)^2 * ((d:ℝ)⁻¹)^2 := by
  have hs : Function.Surjective (shrinkAdd h) := shrink_surjective h
  have hc := AddSubgroup.card_ker_mul_card_of_surjective hs
  have hc' : Nat.card (shrinkAdd h).ker * d^2 = q^2 := by
    simpa only [Fintype.card_prod,Nat.card_eq_fintype_card,ZMod.card,sq,RPoint] using hc
  have hk : Nat.card (shrinkAdd h).ker = #(univ.filter (multiple (q := q) d)) := by
    change Nat.card {v : RPoint q // shrink h v = 0} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    exact filter_congr fun x _ => (multiple_iff h x).symm
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← hk,inv_pow,← div_eq_mul_inv]
  rw [eq_div_iff (by have := NeZero.pos d; positivity)]
  exact_mod_cast hc'

lemma mobius_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d:ℝ)) = if n = 1 then 1 else 0 := by
  have he := ArithmeticFunction.coe_zeta_mul_apply (f := μ) (x := n)
  rw [mul_comm,moebius_mul_coe_zeta,ArithmeticFunction.one_apply] at he
  rw [← Int.cast_sum,← he]; split <;> simp

lemma multiple_mobius [NeZero q] (v : RPoint q) :
    (∑ d ∈ q.divisors, (μ d:ℝ) * (if multiple d v then 1 else 0)) =
      if Primitive v then 1 else 0 := by
  let g := (v.1.val.gcd v.2.val).gcd q
  have hg : g ≠ 0 := Nat.gcd_ne_zero_right (NeZero.ne q)
  have he : q.divisors.filter (fun d => multiple d v) = g.divisors := by
    ext d
    rw [Finset.mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    simp only [hg,NeZero.ne q,ne_eq,not_false_eq_true,and_true]
    unfold g multiple
    rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    tauto
  have hp : Primitive v ↔ g = 1 := by
    have hv := primitive_natCast_iff v.1.val v.2.val q
    simpa only [ZMod.natCast_zmod_val,Prod.mk.eta,Nat.coprime_iff_gcd_eq_one] using hv
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,he,mobius_sum]
  simp only [hp]

lemma mass_euler (q : ℕ) [NeZero q] :
    mass q = (q:ℝ)^2 * ∏ p ∈ q.primeFactors, (1 - ((p:ℝ)⁻¹)^2) := by
  let f : ArithmeticFunction ℝ := ⟨fun n => ((n:ℝ)⁻¹)^2,by simp⟩
  have hf (n : ℕ) : f n = ((n:ℝ)⁻¹)^2 := rfl
  have hu : f.IsMultiplicative := by
    refine ⟨by simp [hf],?_⟩
    intro m n _
    simp [hf,mul_pow]
    ring
  have hp := hu.prodPrimeFactors_one_sub f (NeZero.ne q)
  simp only [hf] at hp
  rw [hp]
  rw [mass_def]
  simp_rw [← multiple_mobius]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  rw [← mul_sum,multiple_count (Nat.dvd_of_mem_divisors hd)]
  ring

lemma psi_euler (q : ℕ) [NeZero q] :
    psi q = (q:ℝ) * ∏ p ∈ q.primeFactors, (1 + (p:ℝ)⁻¹) := by
  have hz : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have ht : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hu := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
    push_cast at hu
    exact hu
  rw [psi,div_eq_iff hz,ht,mass_euler,sq (q:ℝ),mul_mul_mul_comm (q:ℝ)
    (∏ p ∈ q.primeFactors, (1 + (p:ℝ)⁻¹)),← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun p _ => by ring

end

end WangSieve.RPoint

end SourceProjCounting

/- ProjArithmetic -/
section SourceProjArithmetic

namespace WangSieve.RPoint

open Finset
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

variable {m n p : ℕ}

@[simp] lemma psi_zero : psi 0 = 0 := by simp [psi,mass]

@[simp] lemma psi_one : psi 1 = 1 := by simp [psi_euler]

lemma psi_mul (h : m.Coprime n) : psi (m*n) = psi m * psi n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [psi_euler,psi_euler,psi_euler,Nat.primeFactors_mul hm hn,
    prod_union h.disjoint_primeFactors,Nat.cast_mul]
  ring

lemma psi_prime_pow (hp : p.Prime) (a : ℕ) :
    psi (p^(a+1)) = (p:ℝ)^a * (p+1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [psi_euler,Nat.primeFactors_pow_succ,hp.primeFactors,prod_singleton,Nat.cast_pow,pow_succ]
  field_simp

lemma psi_prime (hp : p.Prime) : psi p = (p:ℝ) + 1 := by
  simpa using psi_prime_pow hp 0

lemma congrKernel_dvd (n : ℕ) (D : ℤ) :
    congrKernel n D = if (n:ℤ) ∣ D then psi n else 0 := by
  simp only [congrKernel,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma congrKernel_mul (h : m.Coprime n) (D : ℤ) :
    congrKernel (m*n) D = congrKernel m D * congrKernel n D := by
  simp only [congrKernel_dvd,Nat.cast_mul,psi_mul h]
  have hd : (m:ℤ) * n ∣ D ↔ (m:ℤ) ∣ D ∧ (n:ℤ) ∣ D :=
    ⟨fun k => ⟨dvd_trans (dvd_mul_right _ _) k,dvd_trans (dvd_mul_left _ _) k⟩,
      fun k => (Nat.isCoprime_iff_coprime.mpr h).mul_dvd k.1 k.2⟩
  simp only [hd]
  by_cases hm : (m:ℤ) ∣ D <;> by_cases hn : (n:ℤ) ∣ D <;> simp [hm,hn]

def rawArithmetic (D : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun n => congrKernel n D,by simp [congrKernel_dvd]⟩

lemma raw_multiplicative (D : ℤ) : (rawArithmetic D).IsMultiplicative := by
  refine ⟨?_,fun {_ _} h => congrKernel_mul h D⟩
  change congrKernel 1 D = 1
  simp [congrKernel_dvd]

def topArithmetic (D : ℤ) : ArithmeticFunction ℝ :=
  (μ : ArithmeticFunction ℝ) * rawArithmetic D

lemma topArithmetic_apply (n : ℕ) (D : ℤ) : topArithmetic D n = kernel n D := by
  rw [topArithmetic,ArithmeticFunction.mul_apply]
  rfl

lemma top_multiplicative (D : ℤ) : (topArithmetic D).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.mul (raw_multiplicative D)

lemma kernel_mul (h : m.Coprime n) (D : ℤ) :
    kernel (m*n) D = kernel m D * kernel n D := by
  simp only [← topArithmetic_apply]
  exact (top_multiplicative D).map_mul_of_coprime h

@[simp] lemma kernel_one (D : ℤ) : kernel 1 D = 1 := by
  rw [← topArithmetic_apply]
  exact (top_multiplicative D).map_one

lemma kernel_prime_pow (hp : p.Prime) (a : ℕ) (D : ℤ) :
    kernel (p^(a+1)) D = congrKernel (p^(a+1)) D - congrKernel (p^a) D := by
  rw [← kernel_sum _ (pow_pos hp.pos (a+1)),← kernel_sum _ (pow_pos hp.pos a),
    Nat.sum_divisors_prime_pow hp,Nat.sum_divisors_prime_pow hp,sum_range_succ]
  ring

lemma kernel_prime (hp : p.Prime) (D : ℤ) :
    kernel p D = (if (p:ℤ) ∣ D then (p:ℝ)+1 else 0) - 1 := by
  simpa [congrKernel_dvd,psi_prime hp] using kernel_prime_pow hp 0 D

lemma kernel_dilate (h : m.Coprime n) (D : ℤ) :
    kernel m ((n:ℤ)*D) = kernel m D := by
  apply kernel_congr
  intro d hd
  have hdn : IsCoprime (d:ℤ) (n:ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.of_dvd_left hd h)
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨hdn.dvd_of_dvd_mul_left,fun he => he.mul_left _⟩

end

end WangSieve.RPoint

end SourceProjArithmetic

/- ProjPrime -/
section SourceProjPrime

namespace WangSieve.RPoint

open Finset
open scoped Classical

noncomputable section

variable {m n p : ℕ}

lemma prime_pow_indicator (hp : p.Prime) (a : ℕ) (D : ℤ) :
    congrKernel (p^(a+1)) ((p:ℤ)*D) =
      if ((p^a:ℕ):ℤ) ∣ D then (p:ℝ)^a*(p+1) else 0 := by
  have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : ((p^(a+1):ℕ):ℤ) ∣ (p:ℤ)*D ↔ ((p^a:ℕ):ℤ) ∣ D := by
    rw [pow_succ',Nat.cast_mul,mul_dvd_mul_iff_left hpz]
  simp only [congrKernel_dvd,he,psi_prime_pow hp]

lemma prime_pow_step (hp : p.Prime) (a : ℕ) (D : ℤ) :
    congrKernel (p^(a+1)) ((p:ℤ)*D) =
      p * congrKernel (p^a) D + if a = 0 then 1 else 0 := by
  rw [prime_pow_indicator hp,congrKernel_dvd]
  cases a with
  | zero => simp
  | succ a =>
    rw [psi_prime_pow hp]
    simp only [Nat.succ_ne_zero,ite_false,add_zero]
    split <;> ring

lemma prime_power_pair (hp : p.Prime) (a : ℕ) (D : ℤ) :
    kernel (p^(a+2)) ((p:ℤ)*D) =
      p * kernel (p^(a+1)) D - if a = 0 then 1 else 0 := by
  rw [kernel_prime_pow hp (a+1),prime_pow_step hp (a+1),prime_pow_step hp,kernel_prime_pow hp]
  simp only [Nat.succ_ne_zero,ite_false]
  ring

lemma prime_power_vanish (hp : p.Prime) (a : ℕ) {D : ℤ} (hd : ¬ (p:ℤ) ∣ D) :
    kernel (p^(a+2)) D = 0 := by
  have he (b : ℕ) : ¬ ((p^(b+1):ℕ):ℤ) ∣ D := by
    rw [pow_succ',Nat.cast_mul]
    exact fun h => hd (dvd_trans (dvd_mul_right _ _) h)
  rw [kernel_prime_pow hp (a+1),congrKernel_dvd,congrKernel_dvd,
    ite_eq_right (he (a+1)),ite_eq_right (he a),sub_zero]

lemma kernel_pair_vanish (hp : p.Prime) (hm : m ≠ 0) {D : ℤ} (hd : ¬ (p:ℤ) ∣ D) :
    kernel (p*(p*m)) D = 0 := by
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hpn := hp.coprime_iff_not_dvd.mpr hn
  rw [← mul_assoc p (p^a),← pow_succ',← mul_assoc,← pow_succ',
    kernel_mul (hpn.pow_left (a+2)),prime_power_vanish hp a hd,zero_mul]

lemma kernel_pair_multiple (hp : p.Prime) (hm : m ≠ 0) (D : ℤ) :
    kernel (p*(p*m)) ((p:ℤ)*D) = p * kernel (p*m) D -
      if p ∣ m then 0 else kernel m D := by
  obtain ⟨a,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hpn := hp.coprime_iff_not_dvd.mpr hn
  rw [← mul_assoc p (p^a),← pow_succ',← mul_assoc,← pow_succ',
    kernel_mul (hpn.pow_left (a+2)),prime_power_pair hp,kernel_dilate hpn.symm,
    kernel_mul (hpn.pow_left (a+1))]
  cases a with
  | zero =>
    simp only [ite_true,pow_zero,one_mul,hn,ite_false]
    ring
  | succ a =>
    have hd : p ∣ p^(a+1)*n := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    simp only [Nat.succ_ne_zero,ite_false,hd,ite_true]
    ring

lemma kernel_prime_lift (hp : p.Prime) (hm : ¬ p ∣ m) (D : ℤ) :
    kernel (p*m) D =
      (if (p:ℤ) ∣ D then ((p:ℝ)+1) * kernel m D else 0) - kernel m D := by
  rw [kernel_mul (hp.coprime_iff_not_dvd.mpr hm),kernel_prime hp,sub_mul,one_mul,ite_mul,zero_mul]

lemma kernel_prime_lift_main (hp : p.Prime) (hm : ¬ p ∣ m) (D : ℤ) :
    kernel (p*m) ((p:ℤ)*D) + kernel m ((p:ℤ)*D) = ((p:ℝ)+1)*kernel m D := by
  rw [kernel_prime_lift hp hm,sub_add_cancel,ite_eq_left (dvd_mul_right _ _),
    kernel_dilate (hp.coprime_iff_not_dvd.mpr hm).symm]

end

end WangSieve.RPoint

end SourceProjPrime

/- ProjShape -/
section SourceProjShape

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

structure Shape (N : ℝ) (A : Finset ZPoint) : Prop where
  primitive : ∀ v ∈ A, prim v
  separate : ∀ v ∈ A, ∀ w ∈ A, det v w = 0 → v = w
  diameter : ∀ v ∈ A, ∀ w ∈ A, |(det v w:ℝ)| ≤ N

variable {N M : ℝ} {A C : Finset ZPoint} {v w : ZPoint} {d : ℕ}

lemma Shape.subset (h : Shape N A) (hc : C ⊆ A) : Shape N C where
  primitive v hv := h.primitive v (hc hv)
  separate v hv w hw := h.separate v (hc hv) w (hc hw)
  diameter v hv w hw := h.diameter v (hc hv) w (hc hw)

lemma Shape.mono (h : Shape N A) (hm : N ≤ M) : Shape M A where
  primitive := h.primitive
  separate := h.separate
  diameter v hv w hw := le_trans (h.diameter v hv w hw) hm

def direction (d : ℕ) (v : ZPoint) : Set (RPoint d) :=
  Set.range (fun u : (ZMod d)ˣ => scaleP ↑u (red d v))

lemma dir_eq_iff (hv : prim v) (hw : prim w) (d : ℕ) :
    direction d v = direction d w ↔ (d:ℤ) ∣ det v w := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← red_cross,
    (hv.red_primitive d).crossP_zero_iff (hw.red_primitive d)]
  constructor
  · intro he
    change red d w ∈ direction d v
    rw [he]
    exact ⟨1,by simp⟩
  · rintro ⟨u,hu⟩
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨t*u⁻¹,?_⟩
      dsimp
      rw [← hu,← scaleP_mul,mul_assoc,Units.inv_mul,mul_one]
    · rintro ⟨t,rfl⟩
      exact ⟨t*u,by dsimp; rw [← hu,scaleP_mul]⟩

structure Compression (A : Finset ZPoint) (d : ℕ) (f : ZPoint → ZPoint) : Prop where
  primitive : ∀ v ∈ A, prim (f v)
  injective : Set.InjOn f A
  divides : ∀ v ∈ A, ∀ w ∈ A, det v w = d * det (f v) (f w)

lemma Compression.shape {f : ZPoint → ZPoint} (h : Compression A d f) (ha : Shape N A)
    (hd : 0 < d) : Shape (N/d) (A.image f) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact h.primitive v hv
  · intro x hx y hy he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact congrArg f (ha.separate v hv w hw (by rw [h.divides v hv w hw,he,mul_zero]))
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    apply (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr
    have hb := ha.diameter v hv w hw
    rw [h.divides v hv w hw,Int.cast_mul,Int.cast_natCast,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<d),mul_comm] at hb
    exact hb

lemma Shape.compress (ha : Shape N A) (d : ℕ)
    (hc : ∀ v ∈ A, ∀ w ∈ A, (d:ℤ) ∣ det v w) :
    ∃ f, Compression A d f := by
  by_cases he : A = ∅
  · exact ⟨id,⟨ha.primitive,Set.injOn_id _,by simp [he]⟩⟩
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨r,s,hr⟩ := ha.primitive u hu
  let f := fun v : ZPoint => (r*v.1+s*v.2, det u v / (d:ℤ))
  have hf (v) (hv : v ∈ A) : d * (f v).2 = det u v := Int.mul_ediv_cancel' (hc u hu v hv)
  have h1 (v) (hv : v ∈ A) : v.1 = (f v).1*u.1-s*(d*(f v).2) := by
    rw [hf v hv]
    simp only [f,det]
    linear_combination -v.1 * hr
  have h2 (v) (hv : v ∈ A) : v.2 = (f v).1*u.2+r*(d*(f v).2) := by
    rw [hf v hv]
    simp only [f,det]
    linear_combination -v.2 * hr
  refine ⟨f,?_⟩
  constructor
  · intro v hv
    obtain ⟨a,b,h⟩ := ha.primitive v hv
    rw [h1 v hv,h2 v hv] at h
    exact ⟨a*u.1+b*u.2,(b*r-a*s)*d,by linear_combination h⟩
  · intro v hv w hw heq
    apply Prod.ext
    · rw [h1 v hv,h1 w hw,heq]
    · rw [h2 v hv,h2 w hw,heq]
  · intro v hv w hw
    unfold det
    rw [h1 v hv,h2 v hv,h1 w hw,h2 w hw]
    linear_combination (d*((f v).1*(f w).2-(f v).2*(f w).1)) * hr

end

end WangSieve

end SourceProjShape

/- ProjFibers -/
section SourceProjFibers

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

variable {A : Finset ZPoint} {N : ℝ} {p d q : ℕ} {f : ZPoint → ZPoint}

def quad (A : Finset ZPoint) (b : ZPoint → ℂ) (K : ℤ → ℝ) : ℝ :=
  ∑ v ∈ A, ∑ w ∈ A, (conj (b v)*b w).re * K (det v w)

def part (A : Finset ZPoint) (d : ℕ) (j : Set (RPoint d)) :=
  A.filter fun v => direction d v = j

lemma part_subset (A : Finset ZPoint) (d : ℕ) (j : Set (RPoint d)) :
    part A d j ⊆ A := filter_subset _ _

lemma Shape.part_compression (ha : Shape N A) (d : ℕ) (j : Set (RPoint d)) :
    ∃ f, Compression (part A d j) d f := by
  apply (ha.subset (part_subset A d j)).compress
  intro v hv w hw
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  exact (dir_eq_iff (ha.primitive v hv) (ha.primitive w hw) d).mp (hv'.trans hw'.symm)

lemma quad_mul (A : Finset ZPoint) (b : ZPoint → ℂ) (K : ℤ → ℝ) (c : ℝ) :
    quad A b (fun D => c * K D) = c * quad A b K := by
  simp only [quad,mul_sum]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

lemma quad_sub (A : Finset ZPoint) (b : ZPoint → ℂ) (K L : ℤ → ℝ) :
    quad A b (fun D => K D - L D) = quad A b K - quad A b L := by
  simp only [quad,mul_sub,sum_sub_distrib]

lemma quad_partition (ha : ∀ v ∈ A, prim v) (b : ZPoint → ℂ) (K : ℤ → ℝ) (d : ℕ) :
    quad A b (fun D => if (d:ℤ) ∣ D then K D else 0) =
      ∑ j ∈ A.image (direction d), quad (part A d j) b K := by
  unfold quad part
  rw [← sum_fiberwise_of_maps_to (g := direction d) (t := A.image (direction d))
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun v hv => ?_
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  rw [sum_filter]
  refine sum_congr rfl fun w hw => ?_
  have he : (d:ℤ) ∣ det v w ↔ direction d w = j := by
    rw [← dir_eq_iff (ha v hv) (ha w hw) d,hv',eq_comm]
  simp only [he,mul_ite,mul_zero]

lemma sum_part (A : Finset ZPoint) (d : ℕ) (G : ZPoint → ℝ) :
    (∑ j ∈ A.image (direction d), ∑ v ∈ part A d j, G v) = ∑ v ∈ A, G v :=
  sum_fiberwise_of_maps_to (g := direction d) (fun _ h => mem_image_of_mem _ h) _

lemma Compression.pull (hf : Compression A d f) (b : ZPoint → ℂ) :
    ∃ c : ZPoint → ℂ, ∀ v ∈ A, c (f v) = b v := by
  let c := fun w => if h : ∃ v ∈ A, f v = w then b (Classical.choose h) else 0
  refine ⟨c,?_⟩
  intro v hv
  have hh : ∃ u ∈ A, f u = f v := ⟨v,hv,rfl⟩
  unfold c
  rw [dite_eq_left hh]
  exact congrArg b (hf.injective (Classical.choose_spec hh).1 hv (Classical.choose_spec hh).2)

lemma Compression.weights (hf : Compression A d f)
    {b c : ZPoint → ℂ} (hc : ∀ v ∈ A, c (f v) = b v) :
    (∑ u ∈ A.image f, ‖c u‖^2) = ∑ v ∈ A, ‖b v‖^2 := by
  rw [sum_image hf.injective]
  exact sum_congr rfl fun v hv => by rw [hc v hv]

lemma Compression.quad (hf : Compression A d f)
    {b c : ZPoint → ℂ} (hc : ∀ v ∈ A, c (f v) = b v) (K L : ℤ → ℝ)
    (hk : ∀ D, K ((d:ℤ)*D) = L D) :
    WangSieve.quad A b K = WangSieve.quad (A.image f) c L := by
  unfold WangSieve.quad
  rw [sum_image hf.injective]
  refine sum_congr rfl fun v hv => ?_
  rw [sum_image hf.injective]
  refine sum_congr rfl fun w hw => ?_
  rw [hc v hv,hc w hw,hf.divides v hv w hw,hk]

end

end WangSieve

end SourceProjFibers

/- ProjLocal -/
section SourceProjLocal

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

variable {A : Finset ZPoint} {N : ℝ} {p d m : ℕ}

def subKernel (p m : ℕ) (D : ℤ) : ℝ := kernel m (D / (p:ℤ))

def cost (p m : ℕ) : ℝ := if p ∣ m then p else (p:ℝ) + 1

lemma subKernel_cancel (hp : 0 < p) (m : ℕ) (D : ℤ) :
    subKernel p m ((p:ℤ)*D) = kernel m D := by
  have h : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [subKernel,Int.mul_ediv_cancel_left D h]

lemma compressed_quad_nonneg (ha : Shape N A) (hp : 0 < p)
    (b : ZPoint → ℂ) (m : ℕ) (j : Set (RPoint p)) :
    0 ≤ quad (part A p j) b (subKernel p m) := by
  obtain ⟨f,hf⟩ := ha.part_compression p j
  obtain ⟨c,hc⟩ := hf.pull b
  rw [hf.quad hc _ _ (subKernel_cancel hp m)]
  exact kform_nonneg (hf.shape (ha.subset (part_subset A p j)) hp).primitive c m

lemma prime_lift_out (ha : Shape N A) (hp : p.Prime) (hm : ¬ p ∣ m) (b : ZPoint → ℂ) :
    kform A b (p*m) ≤ ((p:ℝ)+1) * ∑ j ∈ A.image (direction p), quad (part A p j) b (subKernel p m) := by
  have he (D : ℤ) : kernel (p*m) D =
      ((p:ℝ)+1) * (if (p:ℤ) ∣ D then subKernel p m D else 0) - kernel m D := by
    rw [kernel_prime_lift hp hm]
    by_cases h : (p:ℤ) ∣ D
    · rw [ite_eq_left h,ite_eq_left h]
      obtain ⟨D,rfl⟩ := h
      rw [subKernel_cancel hp.pos,kernel_dilate (hp.coprime_iff_not_dvd.mpr hm).symm]
    · simp [h]
  change quad A b (kernel (p*m)) ≤ _
  rw [funext he,quad_sub,quad_mul,quad_partition ha.primitive]
  exact sub_le_self _ (kform_nonneg ha.primitive b _)

lemma prime_lift_in (ha : Shape N A) (hp : p.Prime) (hm : m ≠ 0) (b : ZPoint → ℂ) :
    kform A b (p*(p*m)) ≤ p * ∑ j ∈ A.image (direction p), quad (part A p j) b (subKernel p (p*m)) := by
  let L := if p ∣ m then fun _ : ℤ => (0:ℝ) else subKernel p m
  have he (D : ℤ) : kernel (p*(p*m)) D =
      if (p:ℤ) ∣ D then p * subKernel p (p*m) D - L D else 0 := by
    by_cases h : (p:ℤ) ∣ D
    · rw [ite_eq_left h]
      obtain ⟨D,rfl⟩ := h
      rw [kernel_pair_multiple hp hm,subKernel_cancel hp.pos]
      simp [L,subKernel_cancel hp.pos,ite_apply]
    · rw [ite_eq_right h,kernel_pair_vanish hp hm h]
  change quad A b (kernel (p*(p*m))) ≤ _
  rw [funext he,quad_partition ha.primitive,mul_sum]
  apply sum_le_sum
  intro j _
  rw [quad_sub,quad_mul]
  apply sub_le_self
  by_cases ht : p ∣ m
  · simp [L,ht,quad]
  · rw [show L = subKernel p m by simp [L,ht]]
    exact compressed_quad_nonneg ha hp.pos _ _ _

lemma cost_mono (p : ℕ) (h : d ∣ m) : cost p m ≤ cost p d := by
  unfold cost
  by_cases h0 : p ∣ d
  · simp [h0,dvd_trans h0 h]
  simp only [h0,ite_false]
  split <;> linarith

lemma cost_nonneg (p m : ℕ) : 0 ≤ cost p m := by
  unfold cost
  split <;> positivity

lemma prime_reduce (ha : Shape N A) (hp : p.Prime) (hm : 0 < m)
    (hd : d ∣ m) (b : ZPoint → ℂ) :
    kform A b (p*m) ≤ cost p d * ∑ j ∈ A.image (direction p), quad (part A p j) b (subKernel p m) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cost_mono p hd)
    (sum_nonneg fun j _ => compressed_quad_nonneg ha hp.pos b m j))
  by_cases ht : p ∣ m
  · rw [cost,ite_eq_left ht]
    obtain ⟨m,rfl⟩ := ht
    exact prime_lift_in ha hp (right_ne_zero_of_mul hm.ne') b
  rw [cost,ite_eq_right ht]
  exact prime_lift_out ha hp ht b

end

end WangSieve

end SourceProjLocal
