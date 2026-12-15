import Conjectures.Goldbach.Anon16Fermat5p53.RealField
import Conjectures.Goldbach.Anon16Fermat5p43.RPair
import Conjectures.Goldbach.Anon16Fermat5p43.RKernel

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Adapted from Anon16Fermat5p17.BClass. -/
noncomputable section
namespace F553Real
open NumberField Polynomial
set_option maxHeartbeats 4000000 in
private theorem f_deriv :
    aeval lam (derivative fZ) = 26*lam^25-1325*lam^24+31800*lam^23-477848*lam^22+5041784*lam^21-39704049*lam^20+242166540*lam^19-1171725060*lam^18+4569727734*lam^17-14516963357*lam^16+37811625488*lam^15-81024911760*lam^14+142946389040*lam^13-207272264108*lam^12+245993456304*lam^11-237362106960*lam^10+184436772300*lam^9-113916829950*lam^8+54969390960*lam^7-20251880880*lam^6+5523240240*lam^5-1068483975*lam^4+137868900*lam^3-10789740*lam^2+434070*lam-6201 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

set_option maxHeartbeats 5000000 in
theorem different : lam^25 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^25 = (1311953790868*lam^25-64557174467884*lam^24+1493501051652596*lam^23-21593714504567968*lam^22+218789373083931825*lam^21-1651025328327459651*lam^20+9627193640095972017*lam^19-44419384094495539948*lam^18+164733955016403589544*lam^17-496102413840383408695*lam^16+1220759445185718534187*lam^15-2461844271220866838544*lam^14+4069740312205099135051*lam^13-5502257379859124876103*lam^12+6054312593306861859465*lam^11-5380597227555779174820*lam^10+3820960554220827637200*lam^9-2136909772982460736260*lam^8+923162174995415734260*lam^7-300229185791709689760*lam^6+70981736549001863130*lam^5-11620059314835775050*lam^4+1226649484687912038*lam^3-74646753005639880*lam^2+2144118363040332*lam-18367353072152) * (26*lam^25-1325*lam^24+31800*lam^23-477848*lam^22+5041784*lam^21-39704049*lam^20+242166540*lam^19-1171725060*lam^18+4569727734*lam^17-14516963357*lam^16+37811625488*lam^15-81024911760*lam^14+142946389040*lam^13-207272264108*lam^12+245993456304*lam^11-237362106960*lam^10+184436772300*lam^9-113916829950*lam^8+54969390960*lam^7-20251880880*lam^6+5523240240*lam^5-1068483975*lam^4+137868900*lam^3-10789740*lam^2+434070*lam-6201) := by
    linear_combination (-34110798562568*lam^24+1608952985248980*lam^23-35618097748917656*lam^22+491850276612413096*lam^21-4749741870466969530*lam^20+34083659143138503549*lam^19-188516990014306278150*lam^18+822761550785066028318*lam^17-2877333269036529129008*lam^16+8142849082575972072035*lam^15-18755623392431094412698*lam^14+35247018017312062649870*lam^13-54021463982676874156046*lam^12+67313207579403280621581*lam^11-67788684386741706822630*lam^10+54682933251237240792150*lam^9-34894623264835492821600*lam^8+17319790581188776687860*lam^7-6536823955504578216600*lam^6+1819369197606027591720*lam^5-357899634043504016100*lam^4+46799724675173185950*lam^3-3699557316186049188*lam^2+149859773931954996*lam-2148980309441784)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 53^25 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

end F553Real
end
/- Pair inverse Hecke characters, retaining the real part of each Euler coefficient.
   Adapted from Anon16Fermat5p29.Part2Characters and Part2Detect. -/
noncomputable section
namespace F553Real
open NumberField Ideal IsDedekindDomain InfinitePlace
open Fermat529.HalfPlane Fermat543.Bounds Fermat543.Analytic
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

theorem logBound : Real.log |(discr K : ℝ)| ≤ 100 := by
  apply (Real.log_le_iff_le_exp (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))).mpr
  have h : |(discr K : ℝ)| ≤ 53^25 := by
    have h' : |discr K| ≤ 53^25 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discr_bound
    exact_mod_cast h'
  rw [show (100:ℝ) = (↑(100:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
  apply h.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (by linarith [Real.exp_one_gt_d9] : (2718:ℝ)/1000 ≤ Real.exp 1) 100)
  norm_num

theorem arch26 : commonArch K (11/10) ≤ 20 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -1.2 := by
    rw [archTerm,ite_eq_left (IsTotallyReal.isReal w)]
    have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
    linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
      log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_const,Finset.card_univ,card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero,add_zero,← IsTotallyReal.finrank,degree,nsmul_eq_mul] at hs
  unfold commonArch
  norm_num at hs
  linarith [logBound]

abbrev Small : Prop := ∀ {I : (Ideal R)⁰}, (I:Ideal R).IsPrime →
  Ideal.absNorm (I:Ideal R) ≤ 17326 → (I:Ideal R).IsPrincipal

variable {χ : ClassGroup R →* ℂˣ}

lemma weight_le (i : Powers K) : |weight χ i| ≤ 1 := by
  have hh := norm_value (Nat.card_pos (α:=ClassGroup R)) χ
    (fun c => by rw [pow_card_eq_one',map_one]) (ClassGroup.mk0 (powerIdeal i))
  exact (Complex.abs_re_le_norm _).trans hh.le

lemma initR {u v : ℝ}
    (hu : HasSum (fun i : Powers K => term i (11/10)) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i (11/10)) v) : 0 ≤ u + v := by
  apply (hu.add hv).nonneg
  intro i
  have h := (abs_le.mp (weight_le (χ:=χ) i)).1
  nlinarith [mul_le_mul_of_nonneg_right h (term_nonneg i (11/10))]

lemma diffR {F G : ℂ → ℂ} {x a u v : ℝ}
    (he : F x = ↑(a + 1 / (x-1) - u)) (he' : G x = ↑(a - v))
    (hu : HasSum (fun i : Powers K => term i x) u)
    (hv : HasSum (fun i : Powers K => weight χ i * term i x) v) :
    HasSum (fun i : Powers K => (1 - weight χ i) * term i x)
      ‖F x - G x - 1 / ((x:ℂ)-1)‖ := by
  have ht : HasSum (fun i : Powers K => (1 - weight χ i) * term i x) (u - v) := by
    simp only [sub_mul,one_mul]
    exact hu.sub hv
  have hp : 0 ≤ u - v := by
    apply ht.nonneg
    intro i
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (weight_le i)).2) (term_nonneg _ _)
  rw [he,he',show ((↑(a + 1 / (x-1) - u) : ℂ) - ↑(a - v) - 1 / ((x:ℂ)-1)) =
    -↑(u-v) by push_cast; ring,norm_neg,Complex.norm_of_nonneg hp]
  exact ht

lemma termR (hs : Small) (i : Powers K) {x : ℝ} (hx : 2 ≤ x) :
    Real.exp (Real.log 17326 * x) * ((1 - weight χ i) * term i x) ≤
    Real.exp (Real.log 17326 * 2) * ((1 - weight χ i) * term i 2) := by
  by_cases h : absNorm (powerIdeal i : Ideal R) ≤ 17326
  · let J : (Ideal R)⁰ := ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
    have hp : 0 < absNorm (J:Ideal R) := absNorm_pos_of_nonZeroDivisors J
    change absNorm ((J : Ideal R)^(i.2+1)) ≤ 17326 at h
    rw [map_pow] at h
    have hl := (Nat.le_self_pow (by omega : i.2+1 ≠ 0) (absNorm (J:Ideal R))).trans h
    have he : ClassGroup.mk0 J = 1 := (ClassGroup.mk0_eq_one_iff J.2).mpr (hs i.1.isPrime hl)
    have hh : weight χ i = 1 := by
      unfold weight twist
      change (χ (ClassGroup.mk0 (J^(i.2+1))) : ℂ).re = 1
      rw [map_pow,he,one_pow,map_one,Units.val_one,Complex.one_re]
    simp [hh]
  have hl : Real.log 17326 ≤ logNorm i := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast le_of_not_ge h
  have hp : 0 ≤ 1 - weight χ i := sub_nonneg.mpr (abs_le.mp (weight_le i)).2
  have hq : 1 ≤ i.1.asIdeal.absNorm :=
    absNorm_pos_of_nonZeroDivisors ⟨i.1.asIdeal, mem_nonZeroDivisors_of_ne_zero i.1.ne_bot⟩
  have hm : 0 ≤ Real.log (i.1.asIdeal.absNorm : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hq)
  have he (y : ℝ) : Real.exp (Real.log 17326 * y) * ((1 - weight χ i) * term i y) =
      ((1 - weight χ i) * Real.log (i.1.asIdeal.absNorm : ℝ)) *
        Real.exp ((Real.log 17326 - logNorm i) * y) := by
    unfold term
    rw [sub_mul (Real.log 17326), sub_eq_add_neg (Real.log 17326 * y), Real.exp_add]
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp hm)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hl))

set_option maxHeartbeats 1200000 in
theorem pid_of_small (small : Small) : IsPrincipalIdealRing R := by
  let := Fintype.ofFinite (ClassGroup R)
  apply card_classGroup_eq_one_iff.mp
  refine Fintype.card_eq_one_iff.mpr ⟨1,fun g => ?_⟩
  by_contra hne
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ClassGroup R) ℂ hne
  have hχ₀ : χ ≠ 1 := by rintro rfl; exact hχ rfl
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := Fermat543.Analytic.compare (Nat.card_pos (α:=ClassGroup R)) χ hχ₀
    (fun c => by rw [pow_card_eq_one',map_one])
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => weight χ i * term i x) v := by
    obtain ⟨v,hv,hv'⟩ := he' x hx
    refine ⟨_,v,?_,hv,(summable_term hx).hasSum,hv'⟩
    simpa [sign] using he x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleNR (n:=17326) (by decide) hf hg hu hv
  · have hp := (hf (11/10) (by norm_num)).2
    have hp' := (hg (11/10) (by norm_num)).2
    rw [hu,Complex.ofReal_re] at hp
    rw [hv,Complex.ofReal_re] at hp'
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 26/576)) (show 26/576*(24+3/5*50)^2 < Real.sqrt (17326:ℕ) by
        rw [Real.lt_sqrt (by norm_num)]; norm_num)
    · linarith
    · linarith [arch26,initR hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log 17326 * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  norm_num only [Nat.cast_ofNat]
  exact hasSum_le (fun i => termR small i hx)
    ((diffR huₓ hvₓ huₓ' hvₓ').mul_left _) ((diffR hu₂ hv₂ hu₂' hv₂').mul_left _)
end F553Real
end

/- Cyclic group-ring products evaluated by a radix certificate, adapted
from Anon16Fermat5p29.Part7CProof.  The relation here is b^53=1. -/
namespace F553Real.Cert
open Finset
def base : ℕ := 2^200
def modulus : ℕ := base^53-1
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 53) :
     Enc b ((c:R)*b^i) ((c:Z)*(base:Z)^i) c.natAbs
 | add {x y : R} {u v : Z} {n m : ℕ} :
     Enc b x u n → Enc b y v m → Enc b (x+y) (u+v) (n+m)
 | weaken {x : R} {u : Z} {n m : ℕ} : Enc b x u n → n ≤ m → Enc b x u m

theorem Enc.num (b : R) (p : ℕ) : Enc b (p:R) (p:Z) p := by
  simpa using Enc.atom (b:=b) (p:ℤ) 0 (by decide)

theorem Enc.neg (h : Enc b x u n) : Enc b (-x) (-u) n := by
  induction h with
  | atom c i hi => simpa using Enc.atom (b:=b) (-c) i hi
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb
  | weaken _ h ih => exact ih.weaken h

theorem Enc.sub (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x-y) (u-v) (n+m) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem base_pow : (base:Z)^53 = 1 := by
  rw [← Nat.cast_pow,show base^53 = modulus+1 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^53 = 1) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (2*n*m) := by
  induction h with
  | add _ _ ha hc =>
    rw [add_mul,add_mul,mul_add,add_mul]
    exact ha.add hc
  | weaken _ hl ih => exact ih.weaken (by gcongr)
  | atom c i hi =>
    induction k with
    | add _ _ ha hc =>
      rw [mul_add,mul_add,mul_add]
      exact ha.add hc
    | weaken _ hl ih => exact ih.weaken (by gcongr)
    | atom d j hj =>
      rw [mul_mul_mul_comm,←pow_add,mul_mul_mul_comm (c:Z),←pow_add,
        ← Int.cast_mul,← Int.cast_mul]
      by_cases ht : i+j < 53
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=53+(i+j-53) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        rw [mul_one,mul_one]
        apply (Enc.atom (c*d) _ (by omega)).weaken
        rw [Int.natAbs_mul,mul_assoc];omega

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 53, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 53, (f i:Z)*(base:Z)^i) = u := by
  induction h with
  | atom c j hj =>
    refine ⟨fun i => if j=i then c else 0, fun i => ?_,?_,?_⟩
    · dsimp only; split <;> simp
    · simp [ite_mul, hj]
    · simp [ite_mul, hj]
  | add _ _ ha hk =>
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,rfl⟩ := hk
    refine ⟨fun i => f i + g i,fun i =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)),?_,?_⟩ <;>
      simp [add_mul,Finset.sum_add_distrib]
  | weaken _ hl ih =>
    obtain ⟨f,hf,hx,hu⟩ := ih
    exact ⟨f,fun i => (hf i).trans hl,hx,hu⟩

def atBase (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * (base:ℤ)^i

theorem expand (f : ℕ → ℤ) (n : ℕ) :
    atBase f (n+1) = atBase (fun i => f (i+1)) n * base + f 0 := by
  simp [atBase,sum_range_succ',sum_mul,pow_succ,mul_assoc]

theorem tinyEnc (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^197) (n : ℕ) :
    2*(atBase f n).natAbs + 1 ≤ base^n := by
  induction n generalizing f with
  | zero => simp [atBase]
  | succ n ih =>
    rw [expand,pow_succ]
    have hl := Nat.mul_le_mul_right base (ih (fun i => f (i+1)) (fun i => hf _))
    apply le_trans _ hl
    have h := Int.natAbs_add_le (atBase (fun i => f (i+1)) n * base) (f 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have := hf 0
    unfold base at *
    omega

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^197) (n : ℕ)
    (he : atBase f n = 0) : (∑ i ∈ range n, (f i:R)*b^i) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [expand,add_eq_zero_iff_eq_neg'] at he
    have hd : (base:ℤ) ∣ f 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (lt_of_le_of_lt (hf 0) (by decide))
    rw [hz,eq_neg_iff_add_eq_zero,zero_add] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf _)
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rw [sum_range_succ',hz,Int.cast_zero,zero_mul,add_zero]
    simpa only [sum_mul,pow_succ,mul_assoc,zero_mul] using congrArg (· * b) hh

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^197) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 53 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tinyEnc f hl 53
  rw [show base^53 = modulus+1 by decide] at ht
  have hm : 2 < modulus := by decide
  omega


abbrev Terms := List (ℕ × ℤ)

def pack : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => modulus - ((n+1) % modulus)

def code (s : ℕ) (a : ℤ) : Terms → ℕ
  | [] => pack a
  | (i,c)::xs =>
    let m := (s*i) % 53
    pack c * (base^m + base^(53-m)) + code s a xs

def mass (a : ℤ) : Terms → ℕ
  | [] => a.natAbs
  | (_i,c)::xs => 2*c.natAbs + mass a xs

def orbitProd (a : ℤ) (xs : Terms) : ℕ → ℕ
  | 0 => 1
  | n+1 => (orbitProd a xs n * code (3^n) a xs) % modulus

def cert (q : ℕ) (a : ℤ) (xs : Terms) (d c : ℤ) : Bool :=
  d.natAbs == q &&
  2^(26:ℕ) * (mass a xs)^26 + d.natAbs + 53*c.natAbs ≤ 2^197 &&
  orbitProd a xs 26 == (pack d + pack c * (modulus/(base-1))) % modulus

end F553Real.Cert

namespace F553Real.Cert
open Finset
variable {E : Type*} [Field E] {u : E}

theorem pack_eq (d : ℤ) : (pack d : Z) = (d : Z) := by
  cases d with
  | ofNat n => simp [pack]
  | negSucc n =>
    have hm : 0 < modulus := by decide
    rw [pack,Nat.cast_sub (Nat.mod_lt _ hm).le,ZMod.natCast_mod,ZMod.natCast_self,
      zero_sub,Int.cast_negSucc]

def coord (u : E) (a : ℤ) : Terms → E
  | [] => a
  | (i,c)::xs => c * (u^i + (u^i)⁻¹) + coord u a xs

theorem enc_coord (ho : orderOf u = 53) (s : ℕ) (a : ℤ) (xs : Terms) :
    Enc u (coord (u^s) a xs) (code s a xs : Z) (mass a xs) := by
  have hu : u^53 = 1 := by rw [←ho,pow_orderOf_eq_one]
  have hn : u ≠ 0 := by intro hz; rw [hz,zero_pow (by decide : 53 ≠ 0)] at hu; exact zero_ne_one hu
  induction xs with
  | nil =>
    rw [coord,code,mass,pack_eq]
    simpa using (Enc.atom (b:=u) a 0 (by decide))
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    let m := (s*i) % 53
    have hm : m < 53 := by unfold m; omega
    have he : (u^s)^i = u^m := by
      unfold m
      rw [←ho,pow_mod_orderOf,pow_mul]
    have he' : (u^m)⁻¹ = u^(53-m) := by
      apply mul_right_cancel₀ (pow_ne_zero m hn)
      rw [inv_mul_cancel₀ (pow_ne_zero m hn),←pow_add,Nat.sub_add_cancel hm.le,hu]
    have hc : Enc u ((c:E)*u^(53-m)) ((c:Z)*(base:Z)^(53-m)) c.natAbs := by
      by_cases hj : m = 0
      · rw [hj,Nat.sub_zero,hu,base_pow]
        simpa using (Enc.atom (b:=u) c 0 (by decide))
      · exact Enc.atom c _ (by omega)
    rw [coord,he,he',code,Nat.cast_add,Nat.cast_mul,pack_eq,Nat.cast_add,Nat.cast_pow,
      Nat.cast_pow,mass,mul_add,mul_add,two_mul]
    exact ((Enc.atom c m hm).add hc).add ih

theorem orbit_eval (ho : orderOf u = 53) (a : ℤ) (xs : Terms) (n : ℕ) :
    Enc u (∏ i ∈ range n, coord (u^(3^i)) a xs) (orbitProd a xs n : Z)
      (2^n * mass a xs ^ n) := by
  induction n with
  | zero => simpa [orbitProd] using Enc.num u 1
  | succ n ih =>
    rw [orbitProd,ZMod.natCast_mod,Nat.cast_mul,prod_range_succ,pow_succ,pow_succ]
    rw [show (2^n*2)*(mass a xs^n*mass a xs) = 2*(2^n*mass a xs^n)*mass a xs by ring]
    exact ih.mul (by rw [←ho,pow_orderOf_eq_one]) (enc_coord ho _ _ _)

theorem geometric (u : E) (c : ℤ) (n : ℕ) (hn : n ≤ 53) :
    Enc u ((c:E)*∑ i ∈ range n, u^i) ((c:Z)*∑ i ∈ range n, (base:Z)^i)
      (n*c.natAbs) := by
  induction n with
  | zero => simpa using Enc.num u 0
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,mul_add,Nat.succ_mul]
    exact (ih (by omega)).add (Enc.atom c _ hn)

theorem cert_eval {q : ℕ} {a : ℤ} {xs : Terms} {d c : ℤ} (h : cert q a xs d c = true)
    (ho : orderOf u = 53) :
    d.natAbs = q ∧ (∏ i ∈ range 26, coord (u^(3^i)) a xs) = (d:E) := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hpr : IsPrimitiveRoot u 53 := by
    rw [←ho,IsPrimitiveRoot.iff_def]
    exact ⟨pow_orderOf_eq_one _,fun _ => orderOf_dvd_of_pow_eq_one⟩
  have hg := geometric u c 53 le_rfl
  have hh : (modulus/(base-1) : ℕ) = ∑ i ∈ range 53, base^i := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    apply Nat.cast_injective (R := ℤ)
    rw [modulus,Nat.cast_sub (by decide : 1 ≤ base^53),Nat.cast_mul,Nat.cast_sub (by decide : 1 ≤ base),
      Nat.cast_sum,Nat.cast_pow,Nat.cast_one]
    simp only [Nat.cast_pow,geom_sum_mul]
  have he := congrArg (fun x : ℕ => (x:Z)) h.2
  rw [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,pack_eq,pack_eq,hh,Nat.cast_sum] at he
  simp only [Nat.cast_pow] at he
  have ed : Enc u (d:E) (d:Z) d.natAbs := by
    simpa using Enc.atom (b:=u) d 0 (by decide)
  have H := ((orbit_eval ho a xs 26).sub ed).sub hg
  rw [he,add_sub_cancel_left,sub_self,hpr.geom_sum_eq_zero (by decide),mul_zero,sub_zero] at H
  exact ⟨h.1.1,sub_eq_zero.mp (H.sound h.1.2)⟩

end F553Real.Cert
/- Cyclotomic coordinates for the real subfield, following Anon16Fermat5p17.BClass. -/
noncomputable section
namespace F553Real.Cert
open NumberField Polynomial

private def Orbit {F : Type*} [Field F] (u : F) (n : ℕ) (a : F) : Prop :=
  u^(2*n+1)-1 = (u-1)*u^n*a

private theorem orbit_next {F : Type*} [Field F] {u t a b c : F} {n : ℕ}
    (hu : u^2+(t-2)*u+1=0) (ha : Orbit u n a) (hb : Orbit u (n+1) b)
    (hc : (2-t)*b-a=c) : Orbit u (n+2) c := by
  unfold Orbit at *
  rw [←hc]
  linear_combination (u^2+1) * hb - u^2 * ha + (u-1)*u^(n+1)*b*hu

def rel {F : Type*} [CommRing F] (t : F) : F := t^26-53*t^25+1325*t^24-20776*t^23+229172*t^22-1890669*t^21+12108327*t^20-61669740*t^19+253873763*t^18-853939021*t^17+2363226593*t^16-5401660784*t^15+10210456360*t^14-15944020316*t^13+20499454692*t^12-21578373360*t^11+18443677230*t^10-12657425550*t^9+6871173870*t^8-2893125840*t^7+920540040*t^6-213696795*t^5+34467225*t^4-3596580*t^3+217035*t^2-6201*t+53
set_option maxHeartbeats 12000000 in
theorem liftRoot {F : Type*} [Field F] [IsAlgClosed F] (t : F) (ht : rel t = 0)
    (hn : t ≠ 0) : ∃ u : F, u ≠ 0 ∧ t = 2-u-u⁻¹ ∧ orderOf u = 53 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (X^2+C (t-2)*X+1)
    (ne_of_gt (lt_of_lt_of_eq (by decide : (0:WithBot ℕ) < 2) (by symm; compute_degree!)))
  simp only [IsRoot.def,eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hu
  unfold rel at ht
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^53=1 := by
    have e0 : Orbit u 0 1 := by unfold Orbit; ring
    have e1 : Orbit u 1 (3-t) := by unfold Orbit; linear_combination (u-1)*hu
    have e2 := orbit_next (c := t^2-5*t+5) hu e0 e1 (by ring)
    have e3 := orbit_next (c := -t^3+7*t^2-14*t+7) hu e1 e2 (by ring)
    have e4 := orbit_next (c := t^4-9*t^3+27*t^2-30*t+9) hu e2 e3 (by ring)
    have e5 := orbit_next (c := -t^5+11*t^4-44*t^3+77*t^2-55*t+11) hu e3 e4 (by ring)
    have e6 := orbit_next (c := t^6-13*t^5+65*t^4-156*t^3+182*t^2-91*t+13) hu e4 e5 (by ring)
    have e7 := orbit_next (c := -t^7+15*t^6-90*t^5+275*t^4-450*t^3+378*t^2-140*t+15) hu e5 e6 (by ring)
    have e8 := orbit_next (c := t^8-17*t^7+119*t^6-442*t^5+935*t^4-1122*t^3+714*t^2-204*t+17) hu e6 e7 (by ring)
    have e9 := orbit_next (c := -t^9+19*t^8-152*t^7+665*t^6-1729*t^5+2717*t^4-2508*t^3+1254*t^2-285*t+19) hu e7 e8 (by ring)
    have e10 := orbit_next (c := t^10-21*t^9+189*t^8-952*t^7+2940*t^6-5733*t^5+7007*t^4-5148*t^3+2079*t^2-385*t+21) hu e8 e9 (by ring)
    have e11 := orbit_next (c := -t^11+23*t^10-230*t^9+1311*t^8-4692*t^7+10948*t^6-16744*t^5+16445*t^4-9867*t^3+3289*t^2-506*t+23) hu e9 e10 (by ring)
    have e12 := orbit_next (c := t^12-25*t^11+275*t^10-1750*t^9+7125*t^8-19380*t^7+35700*t^6-44200*t^5+35750*t^4-17875*t^3+5005*t^2-650*t+25) hu e10 e11 (by ring)
    have e13 := orbit_next (c := -t^13+27*t^12-324*t^11+2277*t^10-10395*t^9+32319*t^8-69768*t^7+104652*t^6-107406*t^5+72930*t^4-30888*t^3+7371*t^2-819*t+27) hu e11 e12 (by ring)
    have e14 := orbit_next (c := t^14-29*t^13+377*t^12-2900*t^11+14674*t^10-51359*t^9+127281*t^8-224808*t^7+281010*t^6-243542*t^5+140998*t^4-51272*t^3+10556*t^2-1015*t+29) hu e12 e13 (by ring)
    have e15 := orbit_next (c := -t^15+31*t^14-434*t^13+3627*t^12-20150*t^11+78430*t^10-219604*t^9+447051*t^8-660858*t^7+700910*t^6-520676*t^5+260338*t^4-82212*t^3+14756*t^2-1240*t+31) hu e13 e14 (by ring)
    have e16 := orbit_next (c := t^16-33*t^15+495*t^14-4466*t^13+27027*t^12-115830*t^11+361790*t^10-834900*t^9+1427679*t^8-1797818*t^7+1641486*t^6-1058148*t^5+461890*t^4-127908*t^3+20196*t^2-1496*t+33) hu e14 e15 (by ring)
    have e17 := orbit_next (c := -t^17+35*t^16-560*t^15+5425*t^14-35525*t^13+166257*t^12-573300*t^11+1480050*t^10-2877875*t^9+4206125*t^8-4576264*t^7+3640210*t^6-2057510*t^5+791350*t^4-193800*t^3+27132*t^2-1785*t+35) hu e15 e16 (by ring)
    have e18 := orbit_next (c := t^18-37*t^17+629*t^16-6512*t^15+45880*t^14-232841*t^13+878787*t^12-2510820*t^11+5476185*t^10-9126975*t^9+11560835*t^8-10994920*t^7+7696444*t^6-3848222*t^5+1314610*t^4-286824*t^3+35853*t^2-2109*t+37) hu e16 e17 (by ring)
    have e19 := orbit_next (c := -t^19+39*t^18-702*t^17+7735*t^16-58344*t^15+319176*t^14-1308944*t^13+4102137*t^12-9924525*t^11+18599295*t^10-26936910*t^9+29910465*t^8-25110020*t^7+15600900*t^6-6953544*t^5+2124694*t^4-415701*t^3+46683*t^2-2470*t+39) hu e17 e18 (by ring)
    have e20 := orbit_next (c := t^20-41*t^19+779*t^18-9102*t^17+73185*t^16-429352*t^15+1901416*t^14-6487184*t^13+17250012*t^12-35937525*t^11+58659315*t^10-74657310*t^9+73370115*t^8-54826020*t^7+30458900*t^6-12183560*t^5+3350479*t^4-591261*t^3+59983*t^2-2870*t+41) hu e18 e19 (by ring)
    have e21 := orbit_next (c := -t^21+43*t^20-860*t^19+10621*t^18-90687*t^17+567987*t^16-2701776*t^15+9970840*t^14-28915436*t^13+66335412*t^12-120609840*t^11+173376645*t^10-195747825*t^9+171655785*t^8-115000920*t^7+57500460*t^6-20764055*t^5+5167525*t^4-826804*t^3+76153*t^2-3311*t+43) hu e19 e20 (by ring)
    have e22 := orbit_next (c := t^22-45*t^21+945*t^20-12300*t^19+111150*t^18-740259*t^17+3764565*t^16-14945040*t^15+46955700*t^14-117679100*t^13+236030652*t^12-378658800*t^11+483841800*t^10-488494125*t^9+384942375*t^8-232676280*t^7+105306075*t^6-34512075*t^5+7811375*t^4-1138500*t^3+95634*t^2-3795*t+45) hu e20 e21 (by ring)
    have e23 := orbit_next (c := -t^23+47*t^22-1034*t^21+14147*t^20-134890*t^19+951938*t^18-5154396*t^17+21906183*t^16-74144004*t^15+201619660*t^14-442473416*t^13+784384692*t^12-1120549560*t^11+1282801080*t^10-1166182800*t^9+830905245*t^8-455657715*t^7+187623765*t^6-56071470*t^5+11593725*t^4-1545830*t^3+118910*t^2-4324*t+47) hu e21 e22 (by ring)
    have e24 := orbit_next (c := t^24-49*t^23+1127*t^22-16170*t^21+162239*t^20-1209418*t^19+6947122*t^18-31474716*t^17+114191805*t^16-334962628*t^15+798757036*t^14-1551652424*t^13+2453288292*t^12-3145241400*t^11+3247943160*t^10-2674776720*t^9+1732525830*t^8-866262915*t^7+326012925*t^6-89224590*t^5+16921905*t^4-2072070*t^3+146510*t^2-4900*t+49) hu e22 e23 (by ring)
    have e25 := orbit_next (c := -t^25+51*t^24-1224*t^23+18377*t^22-193545*t^21+1519749*t^20-9231068*t^19+44417022*t^18-171986841*t^17+541440055*t^16-1394538288*t^15+2947546836*t^14-5114119724*t^13+7267433292*t^12-8417876400*t^11+7887861960*t^10-5915896470*t^9+3500409330*t^8-1602881040*t^7+553626675*t^6-139299615*t^5+24322155*t^4-2744820*t^3+179010*t^2-5525*t+51) hu e23 e24 (by ring)
    have e26 := orbit_next (c := t^26-53*t^25+1325*t^24-20776*t^23+229172*t^22-1890669*t^21+12108327*t^20-61669740*t^19+253873763*t^18-853939021*t^17+2363226593*t^16-5401660784*t^15+10210456360*t^14-15944020316*t^13+20499454692*t^12-21578373360*t^11+18443677230*t^10-12657425550*t^9+6871173870*t^8-2893125840*t^7+920540040*t^6-213696795*t^5+34467225*t^4-3596580*t^3+217035*t^2-6201*t+53) hu e24 e25 (by ring)
    unfold Orbit at e26
    rw [ht,mul_zero] at e26
    exact sub_eq_zero.mp e26
  have hu1 : u ≠ 1 := by intro he; rw [he,inv_one] at htu; exact hn (by rw [htu];ring)
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact ⟨u,h0,htu,orderOf_eq_prime hpow hu1⟩

theorem tiny {F : Type*} [Field F] [Fintype F] (t : F)
    (ht : rel t = 0) (hn : t ≠ 0) :
    Fintype.card F % 53 = 1 ∨ Fintype.card F % 53 = 52 := by
  let E := AlgebraicClosure F
  let j := algebraMap F E
  obtain ⟨u,h0,htu,ho⟩ := liftRoot (j t)
    (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j ht)
    ((map_ne_zero j).mpr hn)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have h : σ u = u ∨ σ u * u = 1 := by
    have he := congrArg σ htu
    rw [σ.commutes,map_sub,map_sub,map_ofNat,map_inv₀,htu] at he
    have hn' := (map_ne_zero σ).mpr h0
    have hg : (σ u-u)*(σ u*u-1)=0 := by
      field_simp at he
      linear_combination he
    simpa only [sub_eq_zero,mul_eq_zero] using hg
  change u^(Fintype.card F) = u ∨ u^(Fintype.card F)*u = 1 at h
  rcases h with hh|hh
  · left
    have hd : 53 ∣ Fintype.card F-1 := by
      rw [←ho,orderOf_dvd_iff_pow_eq_one]
      rw [pow_sub₀ _ h0 (Fintype.card_pos_iff.mpr inferInstance),hh,pow_one,mul_inv_cancel₀ h0]
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  · right
    rw [←pow_succ,←orderOf_dvd_iff_pow_eq_one,ho] at hh
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega

set_option maxHeartbeats 4000000 in
theorem sigma_exists : ∃ σ : R ≃ₐ[ℤ] R, σ lam = lam^3-6*lam^2+9*lam := by
  have h : eval₂ (algebraMap ℚ K) (L^3-6*L^2+9*L) f=0 := by
    conv => lhs; arg 3; rw [f_rat]
    simp only [eval₂_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_X,eval₂_ofNat]
    linear_combination (L^52-103*L^51+5150*L^50-166552*L^49+3916569*L^48-71380263*L^47+1049434755*L^46-12791345671*L^45+131838653375*L^44-1166229343435*L^43+8956230765586*L^42-60256146361580*L^41+357737212622647*L^40-1885228840742865*L^39+8860884770333745*L^38-37290259376273061*L^37+140959505216641572*L^36-479824188006505554*L^35+1473795252326235573*L^34-4091066483160424131*L^33+10274900786608192812*L^32-23366530140356825334*L^31+48135825942961677678*L^30-89833666586395011606*L^29+151847400256105289382*L^28-232348075997387742622*L^27+321562527987820965002*L^26-402050594946389313146*L^25+453458860979938313318*L^24-460512840372684083446*L^23+420183645106946783342*L^22-343562993318191047702*L^21+250976371812761064876*L^20-163230177107731544328*L^19+94136468828677504586*L^18-47916855974141420014*L^17+21412563307662706844*L^16-8348692074723425432*L^15+2819903242443444136*L^14-818285732276991272*L^13+202023321147487056*L^12-41949675088870752*L^11+7226436217500549*L^10-1015731290525343*L^9+114138671807496*L^8-9994825479282*L^7+659944510134*L^6-31448334918*L^5+1017497481*L^4-20413107*L^3+218790*L^2-936*L+1)*L_eq
  let g := (AdjoinRoot.lift _ _ h).toRatAlgHom
  let σ := AlgEquiv.ofBijective g g.bijective
  refine ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv).toIntAlgEquiv,?_⟩
  apply Subtype.ext
  exact AdjoinRoot.lift_root h

end F553Real.Cert
end

namespace F553Real.Cert

def Covered (q : ℕ) : Prop := ∃ a xs d c, cert q a xs d c = true

def norms : List ℕ := [107, 211, 317, 529, 743, 953, 1061, 1483, 1697, 1801, 1907, 2333, 2437, 2543, 2861, 2969, 3181, 3391, 3499, 3709, 3923, 4027, 4133, 4241, 4451, 4663, 4877, 5087, 5407, 6043, 6359, 6361, 6571, 6679, 6889, 6997, 7103, 7207, 7949, 7951, 8161, 8269, 8693, 9011, 9221, 9433, 9539, 9857, 9859, 10069, 10177, 10601, 11131, 11447, 11449, 12401, 12613, 12721, 13037, 13249, 13463, 13567, 13781, 14627, 14629, 14947, 15053, 15263, 15581, 15583, 15901, 16007, 16111, 16217, 16747]

/- Real norm witnesses generated with PARI/GP and shortened by circular units. -/
theorem t107 : Covered 107 :=
  ⟨(1), [(4, -1), (10, -1), (13, -1), (21, -1)], (107), (177122270521655741614), by decide +kernel⟩

theorem t211 : Covered 211 :=
  ⟨(1), [(2, -1), (5, -1), (8, -1), (18, 1), (21, 1), (22, 1), (25, 1)], (211), (47959732606), by decide +kernel⟩

theorem t317 : Covered 317 :=
  ⟨(0), [(7, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1)], (317), (1509085449808162578066205186413079), by decide +kernel⟩

theorem t529 : Covered 529 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 1)], (-529), (71465570643516081684040573418), by decide +kernel⟩

theorem t743 : Covered 743 :=
  ⟨(-1), [(5, -1), (8, -1), (9, 1), (17, 1), (24, 1)], (743), (-14), by decide +kernel⟩

theorem t953 : Covered 953 :=
  ⟨(1), [(1, 1), (4, -1), (5, -1), (10, -1), (11, -1), (12, -1), (13, -1), (15, 1), (16, 1), (17, 1), (25, -1), (26, -1)], (-953), (177122270521655741634), by decide +kernel⟩

theorem t1061 : Covered 1061 :=
  ⟨(0), [(1, 1), (2, 1), (5, 1), (8, 1), (15, 1), (18, 1), (21, 1), (22, 1), (25, 1)], (-1061), (8181054071641054407367454839345), by decide +kernel⟩

theorem t1483 : Covered 1483 :=
  ⟨(1), [(6, -1), (8, -1), (11, -1), (25, -1)], (-1483), (177122270521655741644), by decide +kernel⟩

theorem t1697 : Covered 1697 :=
  ⟨(0), [(5, -1), (6, -1), (7, -1), (8, -1), (9, -1), (10, -1), (11, -1), (12, -1), (18, 1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -2)], (-1697), (116153199626550137939559892233966141), by decide +kernel⟩

theorem t1801 : Covered 1801 :=
  ⟨(1), [(1, -1), (4, -1), (5, -1), (6, 1), (7, -1), (11, -1), (13, -1), (16, -1), (19, -1), (22, -1), (25, -1)], (-1801), (1850955962451374347961748865090), by decide +kernel⟩

theorem t1907 : Covered 1907 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (14, -1)], (-1907), (71465570643516081684040573444), by decide +kernel⟩

theorem t2333 : Covered 2333 :=
  ⟨(0), [(2, -1), (4, 1), (14, -1)], (-2333), (1266249), by decide +kernel⟩

theorem t2437 : Covered 2437 :=
  ⟨(0), [(1, 1), (2, 1), (4, 1), (7, 1), (8, -1), (9, 1), (12, 1), (14, 1), (17, 1), (20, 1), (23, 1), (25, 1)], (2437), (126620498113207547169811320754671), by decide +kernel⟩

theorem t2543 : Covered 2543 :=
  ⟨(1), [(2, 1), (13, 1)], (2543), (28115398478957794), by decide +kernel⟩

theorem t2861 : Covered 2861 :=
  ⟨(1), [(10, 1), (13, 1)], (2861), (28115398478957788), by decide +kernel⟩

theorem t2969 : Covered 2969 :=
  ⟨(0), [(4, -1), (16, 1), (21, 1), (22, 1), (26, 1)], (2969), (3218523173199588779), by decide +kernel⟩

theorem t3181 : Covered 3181 :=
  ⟨(-1), [(5, -1), (10, -1), (15, -1), (17, -1), (18, -1), (20, -1), (23, -1), (25, -1)], (3181), (1850955962451374347961748864996), by decide +kernel⟩

theorem t3391 : Covered 3391 :=
  ⟨(0), [(7, -1), (8, -1), (10, 1), (12, -1), (13, -1), (22, 1), (24, -1), (25, -1)], (3391), (5702480281201081012701), by decide +kernel⟩

theorem t3499 : Covered 3499 :=
  ⟨(-2), [(1, -1), (2, -1), (3, -1), (5, -1), (14, -1), (15, -1), (16, -1), (17, -1), (18, -1), (19, -1), (20, -1), (24, 1), (26, 1)], (-3499), (126620498113207547169811320754783), by decide +kernel⟩

theorem t3709 : Covered 3709 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (8, 1), (19, -1), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1)], (-3709), (70), by decide +kernel⟩

theorem t3923 : Covered 3923 :=
  ⟨(0), [(1, 2), (3, 1), (4, 1), (6, 1), (8, 1), (9, 1), (18, -1), (20, -1), (21, -1), (23, -1), (25, -2)], (-3923), (1266279), by decide +kernel⟩

theorem t4027 : Covered 4027 :=
  ⟨(1), [(17, -1), (25, -1)], (4027), (47959732534), by decide +kernel⟩

theorem t4133 : Covered 4133 :=
  ⟨(2), [(1, 1), (4, 1), (10, 1), (11, 1), (12, -1), (17, 1), (18, 1), (19, 1), (21, 1), (25, 1)], (4133), (8181054071641054407367454839247), by decide +kernel⟩

theorem t4241 : Covered 4241 :=
  ⟨(1), [(1, -1), (2, -1), (12, -1), (15, -1), (17, 1), (20, 1), (23, 1)], (4241), (-80), by decide +kernel⟩

theorem t4451 : Covered 4451 :=
  ⟨(0), [(1, 1), (4, 1), (7, 1), (8, -1), (16, -1), (18, -1), (19, -1), (21, -1), (23, -1), (24, -1), (26, -1)], (-4451), (1886792452830188679245367), by decide +kernel⟩

theorem t4663 : Covered 4663 :=
  ⟨(0), [(5, 1), (7, 1), (16, 1)], (-4663), (3218523173199588923), by decide +kernel⟩

theorem t4877 : Covered 4877 :=
  ⟨(0), [(2, -1), (3, 1), (5, -1), (7, 1), (9, -1), (10, -1), (12, 1), (13, -1), (15, 1), (16, 1), (17, -1), (19, 1), (21, -1), (22, -1)], (4877), (84973577874823), by decide +kernel⟩

theorem t5087 : Covered 5087 :=
  ⟨(0), [(1, 1), (3, 1), (4, 1), (7, 1), (11, 1), (20, -1), (21, -1), (26, -1)], (-5087), (84973577875011), by decide +kernel⟩

theorem t5407 : Covered 5407 :=
  ⟨(0), [(1, 1), (3, 1), (4, 1), (6, 1), (10, 1), (13, 1), (15, -1), (21, -1), (23, -1), (25, -1)], (5407), (84973577874813), by decide +kernel⟩

theorem t6043 : Covered 6043 :=
  ⟨(1), [(1, -1), (2, -1), (6, -1), (13, -1), (17, -1), (22, -1), (24, -1)], (6043), (1730817550816388993554709622), by decide +kernel⟩

theorem t6359 : Covered 6359 :=
  ⟨(0), [(2, 1), (3, 1), (8, 1), (10, -1), (11, 1), (15, -1), (17, 1), (19, -1)], (-6359), (84973577875035), by decide +kernel⟩

theorem t6361 : Covered 6361 :=
  ⟨(0), [(1, 1), (3, 1), (7, 1), (9, -1), (10, 1), (13, -1), (16, -1), (18, -1), (19, -1), (21, -1), (23, -2), (25, -1), (26, -1)], (-6361), (215991433911099651985199765), by decide +kernel⟩

theorem t6571 : Covered 6571 :=
  ⟨(-1), [(3, -1), (6, -1), (9, -1), (10, 1), (11, -1), (21, 1), (22, -1), (23, 1)], (6571), (28115398478957718), by decide +kernel⟩

theorem t6679 : Covered 6679 :=
  ⟨(0), [(1, 1), (2, 1), (10, 2), (11, 1), (14, 1), (16, -1), (19, 1), (21, 1), (22, 1), (23, 1)], (-6679), (8181054071641054407367454839451), by decide +kernel⟩

theorem t6889 : Covered 6889 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (4, 1), (15, 1), (16, 1), (17, 2), (18, 1), (20, 1), (21, 1), (22, 1)], (-6889), (41895208476421001525420062946823538), by decide +kernel⟩

theorem t6997 : Covered 6997 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (5, 1), (9, 1), (10, -1), (21, -1), (23, -1), (24, -1), (25, -1), (26, -1)], (6997), (-132), by decide +kernel⟩

theorem t7103 : Covered 7103 :=
  ⟨(1), [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (11, -1), (14, -1), (17, -1), (18, -1), (20, -1), (21, -2), (22, -1), (23, -1), (24, -1), (25, -1), (26, -1)], (7103), (121907205457107043375946), by decide +kernel⟩

theorem t7207 : Covered 7207 :=
  ⟨(0), [(19, -1), (25, -1), (26, -1)], (-7207), (3218523173199588971), by decide +kernel⟩

theorem t7949 : Covered 7949 :=
  ⟨(-1), [(1, -1), (2, -1), (3, -1), (11, -1), (12, -1), (13, -1), (14, -1), (15, -1), (17, -1), (23, -1), (25, -1), (26, -1)], (-7949), (41895208476421001525420062946823558), by decide +kernel⟩

theorem t7951 : Covered 7951 :=
  ⟨(-1), [(2, -1), (4, -1), (6, -1), (9, -1), (11, -1), (12, 1), (13, -1), (17, -1)], (7951), (1730817550816388993554709586), by decide +kernel⟩

theorem t8161 : Covered 8161 :=
  ⟨(0), [(3, 1), (4, 1), (6, 1), (17, -1), (18, -1), (19, -1), (22, -1), (24, -1), (25, -1), (26, -1)], (8161), (5702480281201081012611), by decide +kernel⟩

theorem t8269 : Covered 8269 :=
  ⟨(-1), [(1, 1), (23, -1)], (8269), (-156), by decide +kernel⟩

theorem t8693 : Covered 8693 :=
  ⟨(1), [(3, -1), (5, -1), (12, -1), (18, 1), (20, 1), (24, 1), (25, 1), (26, 1)], (-8693), (28115398478958006), by decide +kernel⟩

theorem t9011 : Covered 9011 :=
  ⟨(-1), [(13, 1), (25, -1)], (9011), (-170), by decide +kernel⟩

theorem t9221 : Covered 9221 :=
  ⟨(1), [(1, 1), (3, 1), (5, 1), (8, 1), (10, 1), (12, 1), (16, 1), (20, -1), (21, 1), (22, -1)], (-9221), (1730817550816388993554709910), by decide +kernel⟩

theorem t9433 : Covered 9433 :=
  ⟨(0), [(4, 1), (9, 1), (17, 1), (24, 1)], (9433), (5702480281201081012587), by decide +kernel⟩

theorem t9539 : Covered 9539 :=
  ⟨(1), [(3, 1), (5, 1), (8, 1), (12, 1), (16, 1), (20, 1), (24, 1), (25, 1)], (-9539), (1850955962451374347961748865236), by decide +kernel⟩

theorem t9857 : Covered 9857 :=
  ⟨(-1), [(1, 1), (3, -1), (4, 1), (5, -1), (6, -2), (9, -1), (10, 1), (14, -2), (16, -1), (17, -1), (21, 1), (22, -1), (24, 1), (25, -2)], (-9857), (71465570643516081684040573594), by decide +kernel⟩

theorem t9859 : Covered 9859 :=
  ⟨(0), [(2, 2), (4, -1), (5, 1), (6, 1), (8, -1), (9, 2), (10, 1), (13, 1), (14, 1), (15, -1), (17, 1), (19, -1), (21, 2), (22, -1), (25, 1), (26, -1)], (-9859), (11886474363809004218928550615), by decide +kernel⟩

theorem t10069 : Covered 10069 :=
  ⟨(-1), [(2, 1), (11, 1)], (10069), (47959732420), by decide +kernel⟩

theorem t10177 : Covered 10177 :=
  ⟨(-1), [(2, -1), (3, -1), (4, -1), (5, -1), (7, -1), (8, -1), (10, -1), (13, -1), (15, -1), (20, -1), (24, 1)], (-10177), (33367045624091805682935520666786), by decide +kernel⟩

theorem t10601 : Covered 10601 :=
  ⟨(1), [(2, -1), (4, -1), (5, -2), (6, -1), (7, -1), (8, -1), (10, 1), (14, -1), (15, -1), (16, -1), (17, -1), (18, -1), (25, -1), (26, -1)], (10601), (41895208476421001525420062946823208), by decide +kernel⟩

theorem t11131 : Covered 11131 :=
  ⟨(1), [(1, 1), (5, 1), (6, 1), (12, 1), (15, 1), (16, 1), (20, 1), (21, 1), (26, 1)], (-11131), (33367045624091805682935520666804), by decide +kernel⟩

theorem t11447 : Covered 11447 :=
  ⟨(-1), [(2, -1), (9, -1), (14, 1), (20, -1), (21, 1), (26, -1)], (11447), (28115398478957626), by decide +kernel⟩

theorem t11449 : Covered 11449 :=
  ⟨(2), [(2, -1), (4, -1), (6, 1), (7, -2), (10, -1), (11, 3), (12, -1), (13, -1), (15, -1), (22, 1), (23, -1), (24, -1)], (-11449), (5702480281201081012981), by decide +kernel⟩

theorem t12401 : Covered 12401 :=
  ⟨(2), [(4, 1), (6, 1), (8, 1), (10, 1), (14, 1), (16, 1), (18, 1), (21, 1), (22, 1), (26, 1)], (12401), (1509085449808162578066205186412851), by decide +kernel⟩

theorem t12613 : Covered 12613 :=
  ⟨(1), [(3, 1), (4, 1), (5, 1), (6, 2), (7, 1), (15, 1), (16, 1), (20, -1), (21, -1), (23, -1), (24, -1)], (-12613), (121907205457107043376318), by decide +kernel⟩

theorem t12721 : Covered 12721 :=
  ⟨(0), [(6, -1), (15, -1), (16, -1), (17, -1)], (-12721), (5702480281201081013005), by decide +kernel⟩

theorem t13037 : Covered 13037 :=
  ⟨(0), [(18, 1), (24, -1), (26, -1)], (13037), (1265959), by decide +kernel⟩

theorem t13249 : Covered 13249 :=
  ⟨(1), [(13, 1), (14, 1), (19, -1)], (13249), (47959732360), by decide +kernel⟩

theorem t13463 : Covered 13463 :=
  ⟨(0), [(1, 1), (3, 1), (4, 1), (7, 1), (10, 1), (13, -1), (14, -1), (18, -1), (20, -1), (21, -1), (22, -1), (24, -1), (25, -1), (26, -1)], (-13463), (5702480281201081013019), by decide +kernel⟩

theorem t13567 : Covered 13567 :=
  ⟨(0), [(5, -1), (8, -1), (9, -1), (16, -1), (20, -1), (23, -1)], (13567), (215991433911099651985199389), by decide +kernel⟩

theorem t13781 : Covered 13781 :=
  ⟨(-1), [(19, 1), (22, 1), (23, 1), (24, 1), (26, 1)], (13781), (121907205457107043375820), by decide +kernel⟩

theorem t14627 : Covered 14627 :=
  ⟨(0), [(3, -1), (6, 1), (7, 1), (13, -1), (16, 1), (17, 1), (21, 1), (22, 1), (24, -1), (25, -1)], (-14627), (84973577875191), by decide +kernel⟩

theorem t14629 : Covered 14629 :=
  ⟨(1), [(1, 1), (18, 1), (20, 1)], (14629), (177122270521655741340), by decide +kernel⟩

theorem t14947 : Covered 14947 :=
  ⟨(0), [(1, -1), (2, 1), (4, -1), (15, 1), (19, 1), (23, 1), (25, 1)], (14947), (3218523173199588553), by decide +kernel⟩

theorem t15053 : Covered 15053 :=
  ⟨(1), [(1, 1), (4, 1), (5, 1), (8, 1), (10, 1), (14, 1), (21, 1), (22, -1)], (15053), (1730817550816388993554709452), by decide +kernel⟩

theorem t15263 : Covered 15263 :=
  ⟨(0), [(1, 1), (2, 1), (5, 1), (8, 1), (12, 1), (16, 1), (19, 1)], (15263), (11886474363809004218928550141), by decide +kernel⟩

theorem t15581 : Covered 15581 :=
  ⟨(0), [(8, -1), (9, -1), (14, -1), (17, -1), (18, -1), (19, -1)], (15581), (215991433911099651985199351), by decide +kernel⟩

theorem t15583 : Covered 15583 :=
  ⟨(0), [(1, 1), (2, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, -1)], (-15583), (1509085449808162578066205186413379), by decide +kernel⟩

theorem t15901 : Covered 15901 :=
  ⟨(1), [(1, -1), (11, -1), (12, 1), (17, 1), (22, 1), (26, 1)], (-15901), (28115398478958142), by decide +kernel⟩

theorem t16007 : Covered 16007 :=
  ⟨(0), [(1, 1), (2, -1), (7, 1), (19, 1)], (16007), (84973577874613), by decide +kernel⟩

theorem t16111 : Covered 16111 :=
  ⟨(0), [(6, 1), (13, 1), (22, 1)], (-16111), (3218523173199589139), by decide +kernel⟩

theorem t16217 : Covered 16217 :=
  ⟨(0), [(2, -1), (3, 1), (21, -1)], (16217), (1265899), by decide +kernel⟩

theorem t16747 : Covered 16747 :=
  ⟨(1), [(2, 1), (9, 1), (17, 1)], (-16747), (177122270521655741932), by decide +kernel⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem rows (q : ℕ) (h : q ∈ norms) : Covered q := by
  simp only [norms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t107
  · exact t211
  · exact t317
  · exact t529
  · exact t743
  · exact t953
  · exact t1061
  · exact t1483
  · exact t1697
  · exact t1801
  · exact t1907
  · exact t2333
  · exact t2437
  · exact t2543
  · exact t2861
  · exact t2969
  · exact t3181
  · exact t3391
  · exact t3499
  · exact t3709
  · exact t3923
  · exact t4027
  · exact t4133
  · exact t4241
  · exact t4451
  · exact t4663
  · exact t4877
  · exact t5087
  · exact t5407
  · exact t6043
  · exact t6359
  · exact t6361
  · exact t6571
  · exact t6679
  · exact t6889
  · exact t6997
  · exact t7103
  · exact t7207
  · exact t7949
  · exact t7951
  · exact t8161
  · exact t8269
  · exact t8693
  · exact t9011
  · exact t9221
  · exact t9433
  · exact t9539
  · exact t9857
  · exact t9859
  · exact t10069
  · exact t10177
  · exact t10601
  · exact t11131
  · exact t11447
  · exact t11449
  · exact t12401
  · exact t12613
  · exact t12721
  · exact t13037
  · exact t13249
  · exact t13463
  · exact t13567
  · exact t13781
  · exact t14627
  · exact t14629
  · exact t14947
  · exact t15053
  · exact t15263
  · exact t15581
  · exact t15583
  · exact t15901
  · exact t16007
  · exact t16111
  · exact t16217
  · exact t16747

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem coverage (q : ℕ) (hq : q ≤ 17326) (hp : IsPrimePow q)
    (h : q % 53 = 1 ∨ q % 53 = 52) : Covered q := by
  have aux : ∀ n : Fin 327, ∀ j : Fin 2,
      let m := n.val * 53 + (if j.val = 0 then 1 else 52)
      m ≤ 17326 → IsPrimePow m → m ∈ norms := by decide +kernel
  have he : q ∈ norms := by
    rcases h with h|h
    · have hs := aux ⟨q/53,by omega⟩ 0
      simp only [Fin.val_zero,ite_true] at hs
      rw [show q/53*53+1=q by omega] at hs
      exact hs hq hp
    · have hs := aux ⟨q/53,by omega⟩ 1
      simp only [Fin.val_one,ite_false,one_ne_zero] at hs
      rw [show q/53*53+52=q by omega] at hs
      exact hs hq hp
  exact rows q he
end F553Real.Cert
noncomputable section
namespace F553Real.Cert
open Finset NumberField

def tr : ℕ → R
  | 0 => 2
  | 1 => 2-lam
  | n+2 => (2-lam)*tr (n+1)-tr n

def elem (a : ℤ) : Terms → R
  | [] => a
  | (i,c)::xs => c * tr i + elem a xs

variable {E : Type*} [Field E] {u : E} {j : R →+* E}

theorem tr_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (i : ℕ) :
    j (tr i) = u^i + (u^i)⁻¹ := by
  induction i using Nat.twoStepInduction with
  | zero => rw [tr,map_ofNat,pow_zero,inv_one]; norm_num
  | one => rw [tr,map_sub,map_ofNat,hu,pow_one]; ring
  | more n h h' =>
    rw [tr,map_sub,map_mul,map_sub,map_ofNat,h,h',hu,pow_succ u (n+1),pow_succ]
    have hn := pow_ne_zero n h0
    field_simp
    ring

theorem elem_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) (a : ℤ) (xs : Terms) :
    j (elem a xs) = coord u a xs := by
  induction xs with
  | nil => rw [elem,coord,map_intCast]
  | cons x xs ih =>
    rw [elem,coord,map_add,map_mul,map_intCast,tr_map h0 hu,ih]

theorem iter_map (h0 : u ≠ 0) (hu : j lam = 2-u-u⁻¹) {σ : R ≃ₐ[ℤ] R}
    (hs : σ lam = lam^3-6*lam^2+9*lam) (n : ℕ) :
    j ((σ^n) lam) = 2-u^(3^n)-(u^(3^n))⁻¹ := by
  induction n with
  | zero => rw [pow_zero,AlgEquiv.one_apply,hu,pow_zero,pow_one]
  | succ n ih =>
    rw [pow_succ,AlgEquiv.mul_apply,hs]
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,ih]
    rw [pow_succ (3:ℕ) n, pow_mul]
    have hn := pow_ne_zero (3^n) h0
    field_simp
    ring

theorem certified_product {q : ℕ} (h : Covered q) :
    ∃ (σ : R ≃ₐ[ℤ] R) (g : R) (d : ℤ), d.natAbs = q ∧ (∏ i ∈ range 26, (σ^i) g) = (d:R) := by
  let E := AlgebraicClosure K
  let j := (algebraMap K E).comp (algebraMap R K)
  have hj : Function.Injective j := (algebraMap K E).injective.comp RingOfIntegers.coe_injective
  obtain ⟨u,h0,hu,ho⟩ := liftRoot (j lam)
    (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j lam_eq)
    (fun e => lam_prime.ne_zero (hj (e.trans (map_zero j).symm)))
  obtain ⟨σ,hs⟩ := sigma_exists
  obtain ⟨a,xs,d,c,hc⟩ := h
  obtain ⟨hd,he⟩ := cert_eval hc ho
  refine ⟨σ,elem a xs,d,hd,hj ?_⟩
  rw [map_prod,map_intCast,←he]
  apply prod_congr rfl
  intro i _
  exact elem_map (j:=j.comp (σ^i).toRingHom) (pow_ne_zero _ h0) (iter_map h0 hu hs i) _ _

theorem certified_principal {P : Ideal R} (hp : P.IsPrime)
    (hn : Ideal.absNorm P ≠ 0) (h : Covered (Ideal.absNorm P)) : P.IsPrincipal := by
  obtain ⟨σ,g,d,hd,he⟩ := certified_product h
  have hm : ∏ i ∈ range 26, (σ^i) g ∈ P := by
    rw [he]
    have ht := Ideal.absNorm_mem P
    rw [←hd,Nat.cast_natAbs] at ht
    rcases le_total 0 d with h|h
    · rwa [abs_of_nonneg h] at ht
    · rw [abs_of_nonpos h,Int.cast_neg] at ht
      exact P.neg_mem_iff.mp ht
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  have hnorm : (Algebra.norm ℤ g)^26 = d^26 := by
    have h := congrArg (Algebra.norm ℤ) he
    have hm : Algebra.norm ℤ (d:R) = d^26 := by
      change Algebra.norm ℤ (algebraMap ℤ R d) = d^26
      rw [Algebra.norm_algebraMap,RingOfIntegers.rank,degree]
    simpa only [map_prod,Algebra.norm_eq_of_algEquiv,prod_const,card_range,hm] using h
  have hg : Ideal.absNorm (Ideal.span {(σ^i) g}) = Ideal.absNorm P := by
    rw [Ideal.absNorm_span_singleton,Algebra.norm_eq_of_algEquiv,←hd]
    apply Nat.pow_left_injective (by decide : (26:ℕ) ≠ 0)
    simpa only [Int.natAbs_pow] using congrArg Int.natAbs hnorm
  refine ⟨(σ^i) g,?_⟩
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hi)
  rw [hA,map_mul] at hg
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hn (hg.trans (mul_one _).symm)
  change P = Ideal.span {(σ^i) g}
  rw [hA,he,Ideal.mul_top]

end F553Real.Cert

namespace F553Real
open NumberField Cert
open scoped nonZeroDivisors

theorem small_ideal {I : (Ideal R)⁰} (h : (I:Ideal R).IsPrime)
    (hb : Ideal.absNorm (I:Ideal R) ≤ 17326) : (I:Ideal R).IsPrincipal := by
  let P : Ideal R := I
  let hM := h.isMaximal (nonZeroDivisors.coe_ne_zero I)
  let _ := Ideal.Quotient.field P
  have hcard := Ideal.absNorm_eq_natCard P
  have hn : Ideal.absNorm P ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  let _ : Finite (R ⧸ P) := Nat.finite_of_card_ne_zero (by rw [← hcard]; exact hn)
  let _ := Fintype.ofFinite (R ⧸ P)
  rw [Nat.card_eq_fintype_card] at hcard
  let j := Ideal.Quotient.mk P
  by_cases h0 : j lam = 0
  · have hmem : lam ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hm := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le hm
    rw [lam_norm] at hd
    have he : Ideal.absNorm P = 53 := (Nat.dvd_prime (by decide : Nat.Prime 53)).mp hd
      |>.resolve_left (by rw [hcard];exact (FiniteField.isPrimePow_card _).ne_one)
    change P.IsPrincipal
    refine ⟨lam,?_⟩
    obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr hm
    have hl := lam_norm
    rw [hA,map_mul,←he] at hl
    have he' : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
      mul_left_cancel₀ hn (hl.trans (mul_one _).symm)
    change P = Ideal.span {lam}
    rw [hA,he',Ideal.mul_top]
  apply certified_principal (P:=P) h hn
  apply coverage _ hb
  · rw [hcard]; exact FiniteField.isPrimePow_card _
  · rw [hcard]
    exact tiny (j lam)
      (by simpa only [rel,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg j lam_eq) h0

end F553Real
end

namespace F553Real
theorem pid : IsPrincipalIdealRing R := pid_of_small (fun h hb => small_ideal h hb)
end F553Real
