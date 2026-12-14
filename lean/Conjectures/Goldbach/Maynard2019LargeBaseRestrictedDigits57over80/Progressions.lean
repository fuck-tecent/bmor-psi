import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Major

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open ArithmeticFunction Maynard2019PrimesMissingDecimalDigit

def APControl (C : ℝ) : Prop :=
  0 < C ∧ ∀ d a N : ℕ, 0 < d → a.Coprime d → 2 ≤ N →
    |(∑ n ∈ (range (N + 1)).filter (fun n => n % d = a % d), vonMangoldt n) -
      (N:ℝ) / d.totient| ≤ C * Real.sqrt N * Real.log (2 * (d:ℝ) * N) ^ 2

def unitSet (d : ℕ) := (range d).filter (fun a => a.Coprime d)

def avgUnit (d : ℕ) (f : ℕ → ℂ) := (∑ a ∈ unitSet d, f a) / (d.totient:ℂ)

def roughΛ (L s : ℕ) := if isRough L s then vonMangoldt s else 0

def apErr (C : ℝ) (d N : ℕ) :=
  C * Real.sqrt N * Real.log (2 * (d:ℝ) * N) ^ 2 + 2 * Real.sqrt N * Real.log N

lemma unit_card (d : ℕ) : (unitSet d).card = d.totient := by
  rw [Nat.totient_eq_card_coprime,unitSet]
  congr 1
  ext a
  simp [Nat.coprime_comm]

lemma rough_coprime {L s d : ℕ} (hd : 0 < d) (hdl : d < L) (hs : isRough L s) :
    s.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hne
  exact hdl.not_ge ((hs p hp (dvd_trans hp' (Nat.gcd_dvd_left s d))).trans
    (Nat.le_of_dvd hd (dvd_trans hp' (Nat.gcd_dvd_right s d))))

lemma apErr_mono {C : ℝ} (hc : 0 < C) {d x y : ℕ} (hd : 0 < d) (hx : 1 ≤ x) (hxy : x ≤ y) :
    apErr C d x ≤ apErr C d y := by
  have hx' : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : (1:ℝ) ≤ 2 * (d:ℝ) * x := by nlinarith
  unfold apErr
  have := Real.log_nonneg hx1
  have := Real.log_nonneg hx'
  have := Real.log_nonneg (hx'.trans (Nat.cast_le.mpr hxy))
  gcongr

lemma interval_ap {C : ℝ} (hc : APControl C) {d L N a : ℕ}
    (hd : 0 < d) (ha : a ∈ unitSet d) (hL : 3 ≤ L) (hN : L ≤ N) :
    |(∑ n ∈ (Icc L N).filter (fun n => n % d = a), vonMangoldt n) -
      ((Icc L N).card:ℝ) / d.totient| ≤ 2 * apErr C d N := by
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  have ha0 := Nat.mod_eq_of_lt (mem_range.mp ha')
  have h1 (x : ℕ) (hx : 2 ≤ x) (hxn : x ≤ N) :
      |(∑ n ∈ (range (x+1)).filter (fun n => n % d = a), vonMangoldt n) -
        (x:ℝ) / d.totient| ≤ apErr C d N := by
    have h := hc.2 d a x hd ha'' hx
    rw [ha0] at h
    refine (h.trans ?_).trans (apErr_mono hc.1 hd (show 1 ≤ x by omega) hxn)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))))
  have hn := h1 N (by omega) le_rfl
  have hl := h1 (L-1) (by omega) (by omega)
  rw [show Icc L N = Ico L (N+1) by ext; simp, sum_filter,sum_Ico_eq_sub _ (by omega)]
  rw [sum_filter] at hn hl
  rw [show L-1+1=L by omega] at hl
  rw [Nat.card_Ico, Nat.cast_sub (by omega : L ≤ N+1),Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hl
  rw [show (N:ℝ)+1-L = N-(L-1) by ring, sub_div,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add hn hl).trans_eq (by ring))

lemma without_small_powers {C : ℝ} (hc : APControl C) {d L N a : ℕ}
    (hd : 0 < d) (ha : a ∈ unitSet d) (hL : 3 ≤ L) (hN : L ≤ N) :
    |(∑ n ∈ (Icc L N).filter (fun n => n % d = a), roughΛ L n) -
      ((Icc L N).card:ℝ) / d.totient| ≤ 3 * apErr C d N := by
  let T := (Icc L N).filter (fun n => n % d = a)
  have hsub : T.filter (fun n => ¬isRough L n) ⊆ (Ioc 0 N).filter (fun n => ¬n.Prime) := by
    intro n hn
    obtain ⟨ht,hr⟩ := mem_filter.mp hn
    obtain ⟨hnl,hnr⟩ := mem_Icc.mp (mem_filter.mp ht).1
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hnr⟩,fun hp => hr ?_⟩
    intro p hp' hdv
    rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hdv]
  have hh : (∑ n ∈ T, vonMangoldt n) - ∑ n ∈ T, roughΛ L n =
      ∑ n ∈ T.filter (fun n => ¬isRough L n), vonMangoldt n := by
    rw [← sum_sub_distrib, sum_filter (fun n => ¬isRough L n)]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : isRough L n <;> simp [roughΛ,h]
  have herr : |(∑ n ∈ T, vonMangoldt n) - ∑ n ∈ T, roughΛ L n| ≤ apErr C d N := by
    rw [hh,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg)]
    have ht := Chebyshev.psi_sub_theta_le (x:=(N:ℝ)) (by exact_mod_cast (show 1 ≤ N by omega))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at ht
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans
      (ht.trans (le_add_of_nonneg_left (by have := hc.1; positivity)))
  have h0 := interval_ap hc hd ha hL hN
  have h1 := abs_sub_le (∑ n ∈ T, roughΛ L n) (∑ n ∈ T, vonMangoldt n)
    (((Icc L N).card:ℝ) / d.totient)
  rw [abs_sub_comm (∑ n ∈ T, roughΛ L n) (∑ n ∈ T, vonMangoldt n)] at h1
  exact h1.trans ((add_le_add herr h0).trans_eq (by ring))

lemma mod_unit {d n : ℕ} (hd : 0 < d) (hn : n.Coprime d) : n % d ∈ unitSet d := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact hn.symm

lemma roughΛ_units {d L : ℕ} (hd : 0 < d) (hdl : d < L) (T : Finset ℕ)
    {f : ℕ → ℂ} (hf : ∀ n, f n = f (n % d)) :
    ∑ n ∈ T, (roughΛ L n:ℂ) * f n =
      ∑ a ∈ unitSet d, ((∑ n ∈ T.filter (fun n => n % d = a), roughΛ L n:ℝ):ℂ) * f a := by
  simp only [Complex.ofReal_sum, sum_mul, sum_filter]
  rw [sum_comm (s:=unitSet d)]
  refine sum_congr rfl fun n _ => ?_
  by_cases hs : isRough L n
  · rw [hf n, sum_eq_single_of_mem (n % d) (mod_unit hd (rough_coprime hd hdl hs))]
    · simp
    · intro b _ h
      simp [Ne.symm h]
  · simp [roughΛ,hs]

lemma apErr_pos {C : ℝ} (hc : 0 < C) (d N : ℕ) (hn : 1 ≤ N) : 0 ≤ apErr C d N := by
  have := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  unfold apErr
  positivity

theorem roughΛ_progression {C : ℝ} (hc : APControl C) {d L N : ℕ}
    (hd : 0 < d) (hdl : d < L) (hL : 3 ≤ L) (hN : L ≤ N) {f : ℕ → ℂ}
    (hf : ∀ n, f n = f (n % d)) (hb : ∀ n ∈ unitSet d, ‖f n‖ ≤ 1) :
    ‖∑ n ∈ Icc L N, ((roughΛ L n:ℂ) * f n - avgUnit d f)‖ ≤
      (d:ℝ) * (3 * apErr C d N) := by
  rw [sum_sub_distrib, roughΛ_units hd hdl _ hf,sum_const,nsmul_eq_mul,avgUnit,
    mul_div_left_comm,mul_comm (∑ a ∈ unitSet d, f a),mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hcnt : ((unitSet d).card:ℝ) ≤ d := by
    exact_mod_cast (show (unitSet d).card ≤ d by rw [unit_card]; exact Nat.totient_le d)
  apply le_trans _ (mul_le_mul_of_nonneg_right hcnt
    (mul_nonneg (by norm_num) (apErr_pos hc.1 d N (by omega))))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  rw [← sub_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hb a ha)).trans ?_
  have ht := without_small_powers hc hd ha hL hN
  simpa only [← Real.norm_eq_abs,← Complex.norm_real, Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_natCast] using ht

lemma unit_avg_le {d : ℕ} (hd : 0 < d) {f : ℕ → ℂ} (hf : ∀ n ∈ unitSet d, ‖f n‖ ≤ 1) :
    ‖avgUnit d f‖ ≤ 1 := by
  have ht := Nat.totient_pos.mpr hd
  rw [avgUnit,norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ (fun n => ‖f n‖) 1 hf).trans_eq
    (by rw [nsmul_eq_mul,mul_one,unit_card]))

lemma sum_mul_unit {d b : ℕ} (hd : 0 < d) (hb : b.Coprime d) (f : ℕ → ℂ)
    (hf : ∀ n, f n = f (n % d)) :
    (∑ a ∈ unitSet d, f (b*a)) = ∑ a ∈ unitSet d, f a := by
  have hi : Set.InjOn (fun a => b*a % d) ↑(unitSet d) := by
    intro a ha c hc h
    exact (Nat.ModEq.cancel_left_of_coprime hb.symm h).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hc).1)
  have he : (unitSet d).image (fun a => b*a % d) = unitSet d := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a ha =>
      mod_unit hd (hb.mul_left (mem_filter.mp ha).2)) ?_
    exact (card_image_of_injOn hi).ge
  conv_rhs => rw [← he, sum_image hi]
  exact sum_congr rfl fun a _ => hf _

lemma usable_le {q m : ℕ} (hmq : m ≤ q) : (usable q m).card ≤ q.totient := by
  rw [← unit_card]
  exact card_le_card (filter_subset_filter _ (range_mono hmq))

lemma radixBias_le {q m : ℕ} (hq : 0 < q) (hmq : m ≤ q) (n : ℕ) :
    ‖(radixBias q m n:ℂ)‖ ≤ 1 := by
  have ht := Nat.totient_pos.mpr hq
  have hh : (↑(usable q m).card:ℝ) / q.totient ≤ 1 :=
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (usable_le hmq))
  have hh' : 0 ≤ (↑(usable q m).card:ℝ) / q.totient := by positivity
  rw [Complex.norm_real, Real.norm_eq_abs,radixBias,indSet,abs_le]
  split <;> constructor <;> linarith

lemma radixBias_period (q m b n : ℕ) : radixBias q m (b*n) = radixBias q m (b*(n % q)) := by
  simp only [radixBias,Nat.mul_mod_mod]

lemma radixBias_avg {q m b : ℕ} (hq : 0 < q) (hmq : m ≤ q) (hb : b.Coprime q) :
    avgUnit q (fun a => (radixBias q m (b*a):ℂ)) = 0 := by
  have ht := Nat.totient_pos.mpr hq
  unfold avgUnit
  rw [sum_mul_unit hq hb (fun a => (radixBias q m a:ℂ))
    (fun n => by simp [radixBias])]
  suffices (∑ a ∈ unitSet q, radixBias q m a) = 0 by
    rw [← Complex.ofReal_sum, this, Complex.ofReal_zero,zero_div]
  have he : (unitSet q).filter (fun a => a % q ∈ range m) = usable q m := by
    ext a
    simp only [mem_filter,unitSet,usable,mem_range]
    by_cases h : a < q
    · rw [Nat.mod_eq_of_lt h]
      tauto
    · omega
  simp only [radixBias,indSet,sum_sub_distrib,← sum_filter,he,sum_const,
    nsmul_eq_mul,unit_card,mul_one]
  field_simp
  ring

def tone (d : ℕ) (u : ℤ) (n : ℕ) := e (-((u:ℝ)*n/d))

lemma tone_period {d : ℕ} (hd : 0 < d) (u : ℤ) (n : ℕ) : tone d u n = tone d u (n % d) := by
  have hn : (n:ℝ) = ↑(n % d:ℕ) + d * (↑(n/d:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div n d).symm
  unfold tone
  rw [show -((u:ℝ)*n/d) = -((u:ℝ)*↑(n % d:ℕ)/d) - ↑(u * ↑(n/d:ℕ):ℤ) by
    simp only [Int.cast_mul,Int.cast_natCast]
    field_simp
    linear_combination -u * hn,e_sub_int]

lemma add_base_unit {q a d k : ℕ} (ha : a.Coprime d) (hd : d ∣ q^k) :
    (a+q).Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hne
  have hpd := dvd_trans hp' (Nat.gcd_dvd_right _ _)
  have hpq := hp.dvd_of_dvd_pow (hpd.trans hd)
  have hpa := (Nat.dvd_add_iff_left hpq).mpr (dvd_trans hp' (Nat.gcd_dvd_left _ _))
  exact hp.not_dvd_one (by rw [← ha.gcd_eq_one]; exact Nat.dvd_gcd hpa hpd)

lemma tone_avg_zero {d q k : ℕ} {u : ℤ} (hd : 0 < d) (hdq : d ∣ q^k)
    (ho : ¬ (d:ℤ) ∣ u*q) : avgUnit d (tone d u) = 0 := by
  have hi : Set.InjOn (fun a => (a+q) % d) ↑(unitSet d) := by
    intro a ha c hc h
    have hh : a + q ≡ c + q [MOD d] := h
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hh).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hc).1)
  have he : (unitSet d).image (fun a => (a+q) % d) = unitSet d := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun a ha =>
      mod_unit hd (add_base_unit (mem_filter.mp ha).2 hdq)) ?_
    exact (card_image_of_injOn hi).ge
  have hneq : tone d u q ≠ 1 := by
    intro hh
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp hh
    have hπ : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have ht : ((-((u:ℝ)*q/d):ℝ):ℂ) = z := mul_left_cancel₀ hπ (by rw [hz];ring)
    have ht' : -((u:ℝ)*q/d) = z := by exact_mod_cast ht
    apply ho
    refine ⟨-z,?_⟩
    have he' : (u:ℝ)*q = d * (↑(-z:ℤ):ℝ) := by
      push_cast
      field_simp at ht'
      linarith
    exact_mod_cast he'
  let S := ∑ a ∈ unitSet d, tone d u a
  have hmul : S * tone d u q = S := by
    unfold S
    conv_rhs => rw [← he,sum_image hi]
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← tone_period hd]
    unfold tone
    rw [← e_add]
    push_cast
    congr 1
    ring
  have hz : S = 0 := (mul_eq_zero.mp (show S * (tone d u q - 1) = 0 by
    rw [mul_sub,hmul,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hneq)
  exact div_eq_zero_iff.mpr (Or.inl hz)

def slow (X : ℕ) (h : ℤ) (n : ℕ) := e (-((h:ℝ)*n/X))

lemma unit_average_mul {d b : ℕ} (hd : 0 < d) (hb : b.Coprime d) (f : ℕ → ℂ)
    (hf : ∀ n, f n = f (n % d)) :
    avgUnit d (fun n => f (b*n)) = avgUnit d f := by
  simp only [avgUnit, sum_mul_unit hd hb f hf]

lemma wave_split {X d a : ℕ} {u h : ℤ} (hx : 0 < X) (hd : 0 < d) (hdx : d ∣ X)
    (he : (a:ℤ) = (↑(X/d:ℕ):ℤ)*u+h) (n : ℕ) :
    wave X a n = tone d u n * slow X h n := by
  have ha : (a:ℝ) = (↑(X/d:ℕ):ℝ)*u+h := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using congrArg (Int.cast (R:=ℝ)) he
  have h1 : (d:ℝ) * (↑(X/d:ℕ):ℝ) = X := by exact_mod_cast Nat.mul_div_cancel' hdx
  unfold wave tone slow
  rw [← e_add,ha]
  congr 1
  field_simp
  linear_combination -u*n*h1

lemma at_radix {q k a : ℕ} (hq : 0 < q) (hk : 0 < k) (ha : a < q^k)
    {j : ℤ} (he : (q:ℤ)*a = (↑(q^k:ℕ):ℤ)*j) : a ∈ centers q k := by
  have he' : (a:ℤ) = ↑(q^(k-1):ℕ) * j := by
    apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
    rw [he,← mul_assoc,← Nat.cast_mul, mul_comm q (q^(k-1)),pow_sub_one_mul hk.ne']
  have hv : q^(k-1) ∣ a := by
    exact_mod_cast (show (↑(q^(k-1):ℕ):ℤ) ∣ (a:ℤ) from ⟨j,he'⟩)
  obtain ⟨b,hb⟩ := hv
  refine mem_image.mpr ⟨b, mem_range.mpr ?_,by rw [hb,mul_comm]⟩
  exact (Nat.mul_lt_mul_left (show 0 < q^(k-1) by positivity)).mp (by
    rw [← hb,pow_sub_one_mul hk.ne'];exact ha)

theorem smooth_structure {q k a B : ℕ} (hq : 0 < q) (hk : 0 < k)
    (ha : a ∈ complement q k) (hs : smoothArc q k B a) (hb : B ≤ 2^k) :
    ∃ d : ℕ, ∃ u h : ℤ, 1 ≤ d ∧ d ≤ B ∧ d ∣ q^k ∧ h.natAbs ≤ B ∧
      (∀ n, wave (q^k) a n = tone d u n * slow (q^k) h n) ∧
      (avgUnit d (tone d u) = 0 ∨ (h ≠ 0 ∧ nearRadix q k a h.natAbs)) := by
  obtain ⟨d,u,h,hd,hd',hdx,hb',he⟩ := smooth_shift hs hb
  refine ⟨d,u,h,hd,hd',hdx,(Nat.le_mul_of_pos_left h.natAbs hd).trans hb',
    wave_split (by positivity) hd hdx he,?_⟩
  by_cases hdiv : (d:ℤ) ∣ u*q
  · right
    obtain ⟨j,hj⟩ := hdiv
    have ht : (q:ℤ)*a = (↑(q^k:ℕ):ℤ)*j + (q:ℤ)*h := by
      rw [he,mul_add,mul_comm (q:ℤ) (_*_),mul_assoc,hj,← mul_assoc,
        ← Nat.cast_mul,Nat.div_mul_cancel hdx]
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    refine ⟨fun h0 => h2 (at_radix hq hk (mem_range.mp h1) (j:=j)
      (by simpa [h0] using ht)),j,?_⟩
    have hh : (q:ℝ)*a = (q:ℝ)^k*j+(q:ℝ)*h := by exact_mod_cast ht
    rw [hh,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ q)]
    exact le_of_eq (by rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast])
  · exact Or.inl (tone_avg_zero hd hdx hdiv)

lemma parts_eq {L N : ℕ} (h : L ≤ N) (f g : ℕ → ℂ) :
    ∑ i ∈ Icc L N, f i * g i =
      f N * (∑ i ∈ Icc L N, g i) +
        ∑ i ∈ Ico L N, (f i - f (i+1)) * (∑ j ∈ Icc L i, g j) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : L ≤ n + 1),ih,
      sum_Icc_succ_top (by omega : L ≤ n + 1),sum_Ico_succ_top hn]
    ring

lemma parts_norm {L N : ℕ} (h : L ≤ N) (f g : ℕ → ℂ) :
    ‖∑ i ∈ Icc L N, f i * g i‖ ≤
      ‖f N‖ * ‖∑ i ∈ Icc L N, g i‖ +
        ∑ i ∈ Ico L N, ‖f i - f (i+1)‖ * ‖∑ j ∈ Icc L i, g j‖ := by
  rw [parts_eq h]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add le_rfl ((norm_sum_le _ _).trans_eq (by simp only [norm_mul]))

lemma phase_lip (x y : ℝ) : ‖e x - e y‖ ≤ 8 * |x-y| := by
  rw [show e x - e y = e y * (e (x-y)-1) by rw [mul_sub,mul_one,← e_add,add_sub_cancel],
    norm_mul,norm_e,one_mul,← phase_eq,phase,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h : |Real.sin (2 * Real.pi * (x-y)/2)| ≤ |2 * Real.pi * (x-y)/2| := Real.abs_sin_le_abs
  rw [show 2*Real.pi*(x-y)/2 = Real.pi*(x-y) by ring] at h ⊢
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hp := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (x-y))
  linarith

def shiftWave (X b : ℕ) (h : ℤ) (n : ℕ) := slow X h (b*n)

lemma shift_lip {X b : ℕ} (h : ℤ) (n : ℕ) :
    ‖shiftWave X b h n - shiftWave X b h (n+1)‖ ≤
      8 * ((h.natAbs:ℝ)*b/X) := by
  unfold shiftWave slow
  apply (phase_lip _ _).trans
  push_cast
  rw [show -((h:ℝ)*((b:ℝ)*n)/X) - -((h:ℝ)*(b*(n+1))/X) = (h:ℝ)*b/X by ring,
    abs_div, abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ b),
    abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ X),← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]

lemma shift_unit (X b : ℕ) (h : ℤ) (n : ℕ) : ‖shiftWave X b h n‖ = 1 := norm_e _

lemma parts_wave {L N X b : ℕ} (hx : 0 < X) (hn : L ≤ N) (hb : b * N ≤ X)
    (h : ℤ) (g : ℕ → ℂ) {E : ℝ} (he : 0 ≤ E)
    (hg : ∀ t ∈ Icc L N, ‖∑ i ∈ Icc L t, g i‖ ≤ E) :
    ‖∑ i ∈ Icc L N, shiftWave X b h i * g i‖ ≤ (1+8*(h.natAbs:ℝ)) * E := by
  apply (parts_norm hn _ _).trans
  rw [shift_unit, add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hg N (mem_Icc.mpr ⟨hn,le_rfl⟩)) zero_le_one) ?_
  have h1 := sum_le_card_nsmul (Ico L N)
    (fun i => ‖shiftWave X b h i - shiftWave X b h (i+1)‖ * ‖∑ j ∈ Icc L i, g j‖)
    (8 * ((h.natAbs:ℝ)*b/X)*E) (fun i hi =>
      mul_le_mul (shift_lip h i) (hg i (Ico_subset_Icc_self hi)) (norm_nonneg _) (by positivity))
  refine h1.trans ?_
  rw [nsmul_eq_mul,Nat.card_Ico, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ he
  have hh : (↑(N-L:ℕ):ℝ) * b ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_right b (Nat.sub_le N L)).trans ((Nat.mul_comm N b).le.trans hb)
  have h0 : 0 < (X:ℝ) := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg h.natAbs)]

def waveErr (C : ℝ) (d B N : ℕ) := (1+8*(B:ℝ)) * (d * (3 * apErr C d N))

lemma waveErr_pos {C : ℝ} (hc : 0 < C) (d B N : ℕ) (hn : 1 ≤ N) :
    0 ≤ waveErr C d B N := by
  have := apErr_pos hc d N hn
  unfold waveErr
  positivity

lemma wave_control {C : ℝ} (hc : APControl C) {X b d L N B : ℕ} {h : ℤ}
    (hx : 0 < X) (hd : 0 < d) (hdl : d < L) (hL : 3 ≤ L) (_hN : L ≤ N) (hb : b*N ≤ X)
    (hh : h.natAbs ≤ B) {f : ℕ → ℂ} (hf : ∀ n, f n = f (n % d))
    (hnorm : ∀ n ∈ unitSet d, ‖f n‖ ≤ 1) (M : ℕ) (hM : M ∈ Icc L N) :
    ‖∑ n ∈ Icc L M, shiftWave X b h n * ((roughΛ L n:ℂ) * f n - avgUnit d f)‖ ≤
      waveErr C d B N := by
  obtain ⟨hl,hn⟩ := mem_Icc.mp hM
  have he := apErr_pos hc.1 d N (by omega)
  have he' : 0 ≤ (d:ℝ) * (3 * apErr C d N) := by positivity
  refine (parts_wave hx hl ((Nat.mul_le_mul_left b hn).trans hb) h _ he' ?_).trans ?_
  · intro t ht
    obtain ⟨hlt,htm⟩ := mem_Icc.mp ht
    refine (roughΛ_progression hc hd hdl hL hlt hf hnorm).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (apErr_mono hc.1 hd (by omega) (htm.trans hn)) (by norm_num)) (by positivity)
  · unfold waveErr
    exact mul_le_mul_of_nonneg_right (by gcongr) he'

end
end LargeBaseDigits
