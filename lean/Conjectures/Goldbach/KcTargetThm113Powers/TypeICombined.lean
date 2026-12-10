import Conjectures.Goldbach.KcTargetThm113Powers.TypeIWeights

namespace GoldbachPreparation.TypeICombined
open Finset Filter TypeIWeights TypeIRows TypeIMain TypeIBrun ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalRoughBounds KcOmegaTargetModmV2.PrincipalMuPhi
open ErdosStraus.PrimeEstimates.Mertens
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def sample (X lo hi : ℕ) := (Icc 1 X).filter (fun q => q.Prime ∧ lo < q ∧ q ≤ hi)

def rawI (N a Z U V lo hi : ℕ) : ℝ :=
  raw N a Z (N/a) (domain N Z U) (first N a lo hi) -
  raw N a Z (N/a) (support N Z U V) (second N lo hi (beta N Z U V))

lemma factor_eq (N a Z : ℕ) : (∏ p ∈ primes N a Z, (1-density p)) = E1 Z (N*a) := by
  have eq : primes N a Z = P1 Z (N*a) := by
    ext p
    simp only [primes,P1,Finset.mem_filter,mem_primesUpTo,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp,hz⟩,hnd⟩
      exact ⟨⟨hp.one_le,hz⟩,hp,hp.coprime_iff_not_dvd.mpr (by simpa [mul_comm] using hnd)⟩
    · rintro ⟨⟨_,hz⟩,hp,hpC⟩
      exact ⟨⟨hp,hz⟩,by simpa [mul_comm] using hp.coprime_iff_not_dvd.mp hpC⟩
  rw [eq]; rfl

lemma reindex (N Z U V : ℕ) :
    ∑ h ∈ support N Z U V, kernel h*beta N Z U V h =
    ∑ m ∈ domain N Z V, lam m * ∑ d ∈ (domain N Z U).filter (fun d => d.Coprime m), coeff d := by
  conv_lhs => arg 2; intro h; rw [mul_comm]
  rw [beta_ungroup]
  unfold pairSet
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  change (if d.Coprime m then ((μ d:ℝ)*vonMangoldt m)*kernel (d*m) else 0) =
    (if d.Coprime m then lam m*coeff d else 0)
  by_cases hc : d.Coprime m
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hc)),ite_eq_left_iff.mpr (fun hn => False.elim (hn hc))]
    simp only [kernel,lam,coeff,Nat.totient_mul hc,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  · simp [hc]

lemma test_to_sample (X lo hi : ℕ) (w f : ℕ → ℝ)
    (hin : ∀ q ∈ Icc 1 X, lo < q → q ≤ hi → w q=f q)
    (hout : ∀ q ∈ Icc 1 X, ¬(lo < q ∧ q ≤ hi) → w q=0) :
    testSum X w = ∑ q ∈ sample X lo hi, f q := by
  unfold testSum sample
  rw [← shift_sum X (fun q => w q*primeWeight q),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hp : q.Prime <;> by_cases hl : lo < q <;> by_cases hh : q ≤ hi <;>
    simp [primeWeight,hp,hl,hh,hin,hout,hq]

lemma exchange (s t : Finset ℕ) (f : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :
    ∑ h ∈ s, f h * ∑ q ∈ t, w h q = ∑ q ∈ t, ∑ h ∈ s, f h*w h q := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma central_principal {N a Z U V lo hi : ℕ} (hU : U ≤ N-a*hi) :
    (∑ h ∈ domain N Z U, kernel h*testSum (N/a) (first N a lo hi h)) -
    (∑ h ∈ support N Z U V, kernel h*testSum (N/a) (second N lo hi (beta N Z U V) h)) =
    ∑ q ∈ sample (N/a) lo hi, Real.log q * B N Z U V (N-a*q) := by
  let Q := sample (N/a) lo hi
  have qfacts (q) (hq : q ∈ Icc 1 (N/a)) : 1 ≤ q ∧ q ≤ N :=
    ⟨(Finset.mem_Icc.mp hq).1,(Finset.mem_Icc.mp hq).2.trans (Nat.div_le_self ..)⟩
  have s1 (h) (hh : h ∈ domain N Z U) :
      testSum (N/a) (first N a lo hi h) =
      ∑ q ∈ Q, (μ h:ℝ)*(Real.log q*(Real.log ((N-a*q:ℕ):ℝ)-Real.log h)) := by
    apply test_to_sample
    · intro q hq hl hr
      have h1 := domain_facts hh
      have hv : h ≤ N-a*q := h1.2.1.trans (hU.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left a hr) N))
      have cap := cap_eq (h1.1.trans hv) (Nat.sub_le N (a*q))
      have caph := cap_eq h1.1 (hv.trans (Nat.sub_le ..))
      have logle := Real.log_le_log (by exact_mod_cast h1.1 : (0:ℝ) < h) (show (h:ℝ) ≤ (N-a*q:ℕ) by exact_mod_cast hv)
      simp [first,left,right,hl,hr,cap,caph,cap_eq (qfacts q hq).1 (qfacts q hq).2,max_eq_right (sub_nonneg.mpr logle)]
    · intro q _ hn
      by_cases hl : lo < q
      · have hr : ¬q ≤ hi := fun e => hn ⟨hl,e⟩
        simp [first,right,hr]
      · simp [first,left,hl]
  have s2 (h) : testSum (N/a) (second N lo hi (beta N Z U V) h) =
      ∑ q ∈ Q, beta N Z U V h*Real.log q := by
    apply test_to_sample
    · intro q hq hl hr
      simp [second,left,upTo,hl,hr,cap_eq (qfacts q hq).1 (qfacts q hq).2]
    · intro q _ hn
      by_cases hl : lo < q
      · have hr : ¬q ≤ hi := fun e => hn ⟨hl,e⟩
        simp [second,upTo,hr]
      · simp [second,left,hl]
  rw [Finset.sum_congr rfl (fun h hh => congrArg (kernel h * ·) (s1 h hh)),
    Finset.sum_congr rfl (fun h _ => congrArg (kernel h * ·) (s2 h))]
  rw [exchange,exchange,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold B
  rw [← reindex, mul_sub, Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro h _; unfold kernel coeff; ring
  · apply Finset.sum_congr rfl; intro h _; ring

/-- Both surviving Type I prime rows, after the common-factor terms have
been removed, uniformly over an arbitrary family of marked multipliers.
The interval is expressed as lo(a) < q ≤ hi(a), so inclusive integer
windows can be encoded without an endpoint estimate. -/
theorem central_typeI (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ (U V : ℕ) (fam : Finset ℕ) (lo hi : ℕ → ℕ), Even N →
      (N:ℝ)^(3/100:ℝ) ≤ U → U ≤ ⌊(N:ℝ)^(23/50:ℝ)⌋₊ → V ≤ N →
      U*V ≤ ⌊(N:ℝ)^(23/50:ℝ)⌋₊ →
      (∀ a ∈ fam, 1 ≤ a ∧ (a:ℝ) ≤ (N:ℝ)^(1/100:ℝ) ∧ a.Coprime N ∧
        (∀ p ∈ a.primeFactors, p ≤ Z) ∧ U ≤ N-a*hi a ∧ a*hi a < N) →
      |(∑ a ∈ fam, rawI N a Z U V (lo a) (hi a)) -
       (∑ a ∈ fam, S0 (N*a) * ∑ q ∈ sample (N/a) (lo a) (hi a), Real.log q)| ≤
       C*(N:ℝ)*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) := by
  obtain ⟨C,hC,rows⟩ := effective_rows ζ A hζ hζ1 hA
  obtain ⟨D,hD,finalRows⟩ := family_principal ζ A hζ hζ1 hA
  refine ⟨2*C+D,by positivity,?_⟩
  filter_upwards [rows,finalRows,eventually_ge_atTop (2:ℕ)] with N hrow hf hN
  dsimp only
  intro U V fam lo hi he hlo hU hV hUV ha
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  let H := ⌊(N:ℝ)^(23/50:ℝ)⌋₊
  let Q a := sample (N/a) (lo a) (hi a)
  let T a := ∑ q ∈ Q a, Real.log q * E1 Z (N*a) * B N Z U V (N-a*q)
  have oneN : 1 ≤ N := by omega
  have oneR : 1 ≤ (N:ℝ) := by exact_mod_cast oneN
  have hHN : H ≤ N := by exact_mod_cast (Nat.floor_le (by positivity) :
    (H:ℝ) ≤ (N:ℝ)^(23/50:ℝ)).trans (Real.rpow_le_self_of_one_le oneR (by norm_num))
  have qfact (a q : ℕ) (hq : q ∈ Q a) :
      1 ≤ q ∧ q ≤ N ∧ q ≤ hi a := by
    have facts := Finset.mem_filter.mp hq
    have inc := Finset.mem_Icc.mp facts.1
    exact ⟨inc.1,inc.2.trans (Nat.div_le_self ..),facts.2.2.2⟩
  have hglob := hf U V fam Q (fun _ q => Real.log q) he hlo (hU.trans hHN) hV
      (fun a hm => ⟨(ha a hm).1,(ha a hm).2.2.1,(ha a hm).2.2.2.1⟩)
      (fun a hm q hq => by
        obtain ⟨hq1,hqn,hqh⟩ := qfact a q hq
        refine ⟨hq1,(Nat.mul_le_mul_left a hqh).trans_lt (ha a hm).2.2.2.2.2,?_⟩
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hq1))]
        exact Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqn))
  have one (a) (hm : a ∈ fam) : |rawI N a Z U V (lo a) (hi a) - T a| ≤
      2*C*N*L^(-A)*(1/(a:ℝ)) := by
    obtain ⟨ap,amax,ac,asmooth,hguard,ag⟩ := ha a hm
    let Dset := domain N Z U
    let S := support N Z U V
    let w := first N a (lo a) (hi a)
    let u := second N (lo a) (hi a) (beta N Z U V)
    have bd h (hd : h ∈ Dset) := domain_facts hd
    have bs h (hh : h ∈ S) := support_facts hh
    have firstB h := first_bounds oneN a (lo a) (hi a) h (N/a)
    have secondB h (hh : h ∈ S) := second_bounds oneN (lo a) (hi a) (beta N Z U V) h (N/a)
      ((beta_bound N Z U V h (bs h hh).1).trans
        (Real.log_le_log (by exact_mod_cast (bs h hh).1)
          (by exact_mod_cast ((bs h hh).2.1.trans (hUV.trans hHN)))))
    have r1 := hrow a Dset w ap amax
      (fun h hh => Finset.mem_Icc.mpr ⟨(bd h hh).1,(bd h hh).2.1.trans hU⟩)
      (fun h hh => ⟨(bd h hh).2.2.1,smooth_coprime ap (bd h hh).2.2.1 asmooth,(bd h hh).2.2.2,(firstB h).1⟩)
      (fun h _ q _ => (firstB h).2 q)
    have r2 := hrow a S u ap amax
      (fun h hh => Finset.mem_Icc.mpr ⟨(bs h hh).1,(bs h hh).2.1.trans hUV⟩)
      (fun h hh => ⟨(bs h hh).2.2.1,smooth_coprime ap (bs h hh).2.2.1 asmooth,(bs h hh).2.2.2,(secondB h hh).1⟩)
      (fun h hh q _ => (secondB h hh).2 q)
    let F := E1 Z (N*a)
    let m₁ := ∑ h ∈ Dset, kernel h*testSum (N/a) (w h)
    let m₂ := ∑ h ∈ S, kernel h*testSum (N/a) (u h)
    have eq : T a = F*(m₁-m₂) := by
      rw [show m₁-m₂ = ∑ q ∈ Q a, Real.log q*B N Z U V (N-a*q) from central_principal hguard,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by dsimp [F]; ring)
    rw [factor_eq] at r1 r2
    rw [eq]
    change |(raw N a Z (N/a) Dset w - raw N a Z (N/a) S u) - F*(m₁-m₂)| ≤ _
    rw [show (raw N a Z (N/a) Dset w - raw N a Z (N/a) S u) - F*(m₁-m₂) =
        (raw N a Z (N/a) Dset w-F*m₁) - (raw N a Z (N/a) S u-F*m₂) by ring]
    exact (abs_sub ..).trans ((add_le_add r1 r2).trans_eq (by ring))
  have hc : |(∑ a ∈ fam, rawI N a Z U V (lo a) (hi a)) - ∑ a ∈ fam, T a| ≤
      2*C*N*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum one)
  exact (abs_sub_le _ (∑ a ∈ fam, T a) _).trans ((add_le_add hc hglob).trans_eq (by ring))

def loCenter (N a : ℕ) := (N-1)/(4*a)
def hiCenter (N a : ℕ) := 3*N/(4*a)
def Ucut (N : ℕ) := ⌊(N:ℝ)^(3/50:ℝ)⌋₊
def Vcut (N : ℕ) := ⌊(N:ℝ)^(2/5:ℝ)⌋₊

lemma central_sample {N a q : ℕ} (ha : 0 < a) (hN : 0 < N) :
    q ∈ sample (N/a) (loCenter N a) (hiCenter N a) ↔
      q.Prime ∧ N ≤ 4*(a*q) ∧ 4*(a*q) ≤ 3*N := by
  have ap : 0 < 4*a := by positivity
  simp only [sample,Finset.mem_filter,Finset.mem_Icc,loCenter,hiCenter,
    Nat.div_lt_iff_lt_mul ap,Nat.le_div_iff_mul_le ap,Nat.le_div_iff_mul_le ha]
  have e : q*(4*a) = 4*(a*q) := by ring
  rw [e]
  constructor
  · rintro ⟨_,hp,hl,hr⟩; exact ⟨hp,by omega,hr⟩
  · rintro ⟨hp,hl,hr⟩
    refine ⟨⟨hp.one_le,?_⟩,hp,by omega,hr⟩
    rw [mul_comm]
    omega

lemma hi_center_bound (N a : ℕ) : 4*(a*hiCenter N a) ≤ 3*N := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_div_le .. 

lemma vaughan_cutoffs : ∀ᶠ N : ℕ in atTop, let H := ⌊(N:ℝ)^(23/50:ℝ)⌋₊
    (N:ℝ)^(3/100:ℝ) ≤ Ucut N ∧ Ucut N ≤ H ∧ Vcut N ≤ N ∧ Ucut N * Vcut N ≤ H ∧
    ∀ a : ℕ, 0 < a → Ucut N ≤ N-a*hiCenter N a ∧ a*hiCenter N a < N := by
  have grow (e : ℝ) (he : 0 < e) := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [(grow (3/100) (by norm_num)).eventually_ge_atTop 2,
      (grow (47/50) (by norm_num)).eventually_ge_atTop 4,eventually_ge_atTop (2:ℕ)] with N h1 h4 hN
  have real1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have rp : (0:ℝ) < N := by linarith
  change 2 ≤ (N:ℝ)^(3/100:ℝ) at h1
  change 4 ≤ (N:ℝ)^(47/50:ℝ) at h4
  have lo : (N:ℝ)^(3/100:ℝ) ≤ Ucut N := by
    have floor := Nat.lt_floor_add_one ((N:ℝ)^(3/50:ℝ))
    have square : (N:ℝ)^(3/50:ℝ) = ((N:ℝ)^(3/100:ℝ))^2 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul rp.le]; norm_num
    change _ ≤ (⌊(N:ℝ)^(3/50:ℝ)⌋₊:ℝ)
    nlinarith only [floor,square,h1,sq_nonneg ((N:ℝ)^(3/100:ℝ)-2)]
  have Ubd : (Ucut N:ℝ) ≤ (N:ℝ)^(3/50:ℝ) := Nat.floor_le (by positivity)
  have Vbd : (Vcut N:ℝ) ≤ (N:ℝ)^(2/5:ℝ) := Nat.floor_le (by positivity)
  refine ⟨lo,Nat.le_floor (Ubd.trans (Real.rpow_le_rpow_of_exponent_le real1 (by norm_num))),
    by exact_mod_cast Vbd.trans (Real.rpow_le_self_of_one_le real1 (by norm_num : (2/5:ℝ) ≤ 1)),?_,?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul Ubd Vbd (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add rp]; norm_num)
  · intro a ha
    have hi := hi_center_bound N a
    have ub : 4 * Ucut N ≤ N := by
      have eq : (N:ℝ)^(47/50:ℝ)*(N:ℝ)^(3/50:ℝ) = N := by rw [← Real.rpow_add rp]; norm_num
      exact_mod_cast (mul_le_mul (by norm_num : (4:ℝ) ≤ 4) Ubd (by positivity) (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq eq)
    omega

/-- The cutoff and interval choices of Lemma 16.9(ii). A logarithmic upper
bound a ≤ (log N)^D simultaneously implies the BV size hypotheses and that
every prime factor of a lies in the sieving range. -/
theorem vaughan_prime_rows (ζ A D : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A)
    (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ fam : Finset ℕ, Even N → (∀ a ∈ fam, 0 < a ∧ a.Coprime N ∧ (a:ℝ) ≤ L^D) →
      |(∑ a ∈ fam, rawI N a Z (Ucut N) (Vcut N) (loCenter N a) (hiCenter N a)) -
       (∑ a ∈ fam, S0 (N*a) * ∑ q ∈ sample (N/a) (loCenter N a) (hiCenter N a), Real.log q)| ≤
        C*(N:ℝ)*L^(-A)*(∑ a ∈ fam, 1/(a:ℝ)) := by
  obtain ⟨C,hC,r⟩ := central_typeI ζ A hζ hζ1 hA
  obtain ⟨L₀,hz⟩ := (Filter.eventually_atTop.1
    (TypeIDegenerate.eventually_log_power_le_cutoff D ζ hD hζ))
  have small := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ) < 1/100)).bound
      (by norm_num : (0:ℝ) < 1)
  have gr := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [r,vaughan_cutoffs,tendsto_natCast_atTop_atTop.eventually small,gr.eventually_ge_atTop L₀,
      gr.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hr hc hsm hz' hl hN
  dsimp only
  intro fam he hf
  change 1 ≤ Real.log (N:ℝ) at hl
  have sm : (Real.log (N:ℝ))^D ≤ (N:ℝ)^(1/100:ℝ) := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N:ℝ)) D),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (1/100:ℝ)),one_mul] at hsm
    exact hsm
  apply hr (Ucut N) (Vcut N) fam (loCenter N) (hiCenter N) he hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
  intro a hm
  obtain ⟨ap,ac,asc⟩ := hf a hm
  have zbd := hz (Real.log (N:ℝ)) hz'
  refine ⟨ap,asc.trans sm,ac,?_,hc.2.2.2.2 a ap⟩
  intro p hp
  have le : p ≤ a := Nat.le_of_dvd ap (Nat.dvd_of_mem_primeFactors hp)
  exact_mod_cast (show (p:ℝ) ≤ a by exact_mod_cast le).trans (asc.trans zbd)

end
end GoldbachPreparation.TypeICombined
