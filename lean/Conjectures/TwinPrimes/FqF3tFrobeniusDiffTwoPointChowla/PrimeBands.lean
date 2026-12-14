import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Dilation
import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.Characters

/-
Choose three disjoint sets of primes using estimates for the number of monic irreducibles of
each degree. Apply the transfer inequality twice and group both sums by degree.
-/

section

open Polynomial Wave151A Finset
open FqMonicThree FqMonicThree.TrueL FqMonicThree.RayApprox FqMonicThree.TracePolynomial
open FqMonicThree.Jet FqMonicThree.Twist GoldbachDesk.Hayes
open scoped Classical

namespace F3Chowla

noncomputable section

def rack (r : ℕ) : Finset Poly := (MD r).filter Irreducible

def band (a b : ℕ) := (Ico a b).biUnion rack

variable {a b c d r : ℕ} {p : Poly}

theorem mem_rack : p ∈ rack r ↔ Atom p ∧ p.natDegree = r := by
  rw [rack,mem_filter,mem_MD,irreducible_iff_prime,Atom]
  tauto

theorem mem_band : p ∈ band a b ↔ Atom p ∧ a ≤ p.natDegree ∧ p.natDegree < b := by
  rw [band,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hp⟩
    obtain ⟨h,rfl⟩ := mem_rack.mp hp
    exact ⟨h,mem_Ico.mp hi⟩
  · exact fun ⟨h,hr⟩ => ⟨_,mem_Ico.mpr hr,mem_rack.mpr ⟨h,rfl⟩⟩

theorem band_pack (a b : ℕ) : Packet (band a b) := fun _ h => (mem_band.mp h).1

theorem band_disjoint (h : b ≤ c) : Disjoint (band a b) (band c d) :=
  disjoint_left.mpr fun _ hp hq =>
    (not_lt_of_ge (h.trans (mem_band.mp hq).2.1)) (mem_band.mp hp).2.2

theorem mass_band (a b : ℕ) : mass (band a b) = ∑ i ∈ Ico a b, mass (rack i) := by
  unfold mass band
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun p hi hj =>
    hij ((mem_rack.mp hi).2.symm.trans (mem_rack.mp hj).2)

theorem rack_mass (r : ℕ) : mass (rack r) = ((rack r).card:ℝ) * ((3:ℝ)^r)⁻¹ := by
  rw [mass]
  trans ∑ _p ∈ rack r, ((3:ℝ)^r)⁻¹
  · exact sum_congr rfl fun p hp => by rw [rho,(mem_rack.mp hp).2]
  rw [sum_const,nsmul_eq_mul]

theorem rack_id (hr : 0 < r) :
    ((rack r).card:ℝ) * r +
        ∑ P ∈ (MD (F:=Base) r).filter (fun P => ¬Irreducible P), (polyMangoldt Base P:ℝ)
      = (3:ℝ)^r := by
  have h := monic_mangoldt_mass Base r hr
  rw [md_eq, Nat.card_eq_fintype_card, show Fintype.card Base = 3 from ZMod.card 3] at h
  have hs : (∑ P ∈ MD r, (polyMangoldt Base P:ℝ)) = (3:ℝ)^r := by exact_mod_cast h
  rw [← hs,← sum_filter_add_sum_filter_not (MD r) Irreducible]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by
    rw [polyMangoldt_eq_natDegree_of_irreducible (mem_rack.mp hp).1.1 (mem_filter.mp hp).2,
      (mem_rack.mp hp).2]

theorem linear_square (hr : 6 ≤ r) : (2*(r:ℝ))^2 ≤ (3:ℝ)^r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (3:ℝ),Nat.cast_add,Nat.cast_one]
    have he : (6:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem rack_bounds (hr : 6 ≤ r) :
    1/2 ≤ mass (rack r) * r ∧ mass (rack r) * r ≤ 1 := by
  have h := rack_id (r:=r) (by omega)
  have h₁ := power_mass (n:=r) (by omega)
  have h₂ := sum_nonneg (s:=(MD (F:=Base) r).filter (fun P => ¬Irreducible P))
    (f:=fun P => (polyMangoldt Base P:ℝ)) (fun P _ => Nat.cast_nonneg _)
  have hp : 0 < (3:ℝ)^r := by positivity
  have ht : 2*(r:ℝ) ≤ Real.sqrt ((3:ℝ)^r) := (Real.le_sqrt (by positivity) hp.le).mpr
    (linear_square hr)
  have hu := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg ((3:ℝ)^r))
  rw [Real.mul_self_sqrt hp.le] at hu
  rw [rack_mass,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem band_bounds (ha : 6 ≤ a) (hab : a ≤ b) :
    (b:ℝ)-a ≤ 2 * mass (band a b) * b ∧ mass (band a b) * a ≤ (b:ℝ)-a := by
  have h : (∑ _i ∈ Ico a b, (1:ℝ)) = (b:ℝ)-a := by
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,Nat.cast_sub hab]
  rw [← h,mass_band,mul_assoc _ (∑ _ ∈ _, _),sum_mul,sum_mul,mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu.le) (mass_pos (rack i))
    linarith [(rack_bounds (ha.trans hl)).1]
  · refine sum_le_sum fun i hi => ?_
    have hl := (mem_Ico.mp hi).1
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (mass_pos _)).trans
      (rack_bounds (ha.trans hl)).2

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {k t m x a b J : ℕ} {u : ℝ}

theorem dyadic_band (hx : 6 ≤ x) (m : ℕ) :
    (m:ℝ)/4 ≤ mass (band x (2^m*x)) ∧ mass (band x (2^m*x)) ≤ m := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul,mass_band,Ico_self,sum_empty]
    norm_num
  | succ m ih =>
    have hh := Nat.le_mul_of_pos_left x (show 0 < 2^m by positivity)
    have he : 2^(m+1)*x = 2^m*x + 2^m*x := by ring
    have hp : 0 < ((2^m*x:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hi := band_bounds (hx.trans hh) (Nat.le_add_right (2^m*x) (2^m*x))
    rw [Nat.cast_add] at hi
    have hl : 1/4 ≤ mass (band (2^m*x) (2^m*x + 2^m*x)) := by
      apply le_of_mul_le_mul_right _ hp
      linarith [hi.1]
    have hu : mass (band (2^m*x) (2^m*x + 2^m*x)) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hp
      linarith [hi.2]
    rw [he,mass_band,← sum_Ico_consecutive _ hh (Nat.le_add_right _ _),← mass_band,
      ← mass_band,Nat.cast_succ]
    constructor <;> linarith

def strip (k t : ℕ) := band (k*t) ((k+1)*t)

theorem strip_bounds (hk : 1 ≤ k) (ht : 6 ≤ t) (hu : 4*((k:ℝ)+1)*u ≤ 1) :
    2*u ≤ mass (strip k t) ∧ mass (strip k t) ≤ 1/(k:ℝ) := by
  have h := band_bounds (ht.trans (Nat.le_mul_of_pos_left _ hk))
    (Nat.mul_le_mul_right t (Nat.le_succ k))
  simp only [Nat.cast_mul,Nat.cast_succ] at h
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold strip
  constructor
  · apply le_of_mul_le_mul_right _ (show 0 < ((k:ℝ)+1)*t by positivity)
    linarith only [h.1,mul_le_mul_of_nonneg_right hu ht'.le]
  rw [le_div_iff₀ hk']
  apply le_of_mul_le_mul_right _ ht'
  linarith only [h.2]

theorem band_rho (hp : ∀ p ∈ band a b, x ≤ p.natDegree) {p : Poly} (h : p ∈ band a b) :
    rho p ≤ ((3:ℝ)^x)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hp p h))

theorem strip_rich (hk : 1 ≤ k) (ht : 6 ≤ t) (hu : 4*((k:ℝ)+1)*u ≤ 1)
    (hx : x ≤ t) (hj : (J:ℝ) ≤ u*3^x) : Rich (strip k t) J u := by
  intro s hs hc
  have h0 := (strip_bounds hk ht hu).1
  have hh : mass s ≤ u := by
    calc
      _ ≤ ∑ _q ∈ s, ((3:ℝ)^x)⁻¹ := by
        exact sum_le_sum fun q hq => band_rho
          (fun p hp => hx.trans ((Nat.le_mul_of_pos_left _ hk).trans (mem_band.mp hp).2.1)) (hs hq)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
        exact (Nat.cast_le.mpr hc).trans hj
  rw [mass,sum_sdiff_eq_sub hs]
  change u ≤ mass (strip k t) - mass s
  linarith

theorem strip_slice (hk : 1 ≤ k) (ht : 6 ≤ t) (r : ℕ) :
    mass (slice (strip k t) r) * t ≤ 1 := by
  by_cases he : (slice (strip k t) r).Nonempty
  · obtain ⟨p,hp⟩ := he
    have hd := (mem_band.mp (mem_filter.mp hp).1).2.1
    rw [(mem_filter.mp hp).2] at hd
    have hr := (Nat.le_mul_of_pos_left _ hk).trans hd
    have hs : slice (strip k t) r ⊆ rack r := by
      intro q hq
      exact mem_rack.mpr ⟨(mem_band.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
    exact (mul_le_mul (mass_mono hs) (Nat.cast_le.mpr hr) (Nat.cast_nonneg _) (mass_pos _)).trans
      (rack_bounds (ht.trans hr)).2
  rw [not_nonempty_iff_eq_empty.mp he,mass,sum_empty,zero_mul]
  exact zero_le_one

theorem strip_disjoint (hk : 1 ≤ k) (x : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (strip k (2^i*x)) (strip k (2^j*x)) := by
  apply band_disjoint
  have he := Nat.pow_le_pow_right (n:=2) (by decide) (show i+1 ≤ j from hij)
  calc
    _ ≤ (k*2) * (2^i*x) := Nat.mul_le_mul_right _ (by omega)
    _ = k * (2^(i+1)*x) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem power_between (t : ℕ) (ht : 0 < t) : ∃ j : ℕ, t ≤ 2^(j+1) ∧ 2^(j+1) ≤ 2*t := by
  refine ⟨Nat.log 2 t,(Nat.lt_pow_succ_log_self (by decide) t).le,?_⟩
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ ht.ne')

theorem power_growth {B : ℕ} (hb : 6 ≤ B) (i : ℕ) {c : ℕ} (hc : c ≤ 6^i) (j : ℕ) :
    c * B^j ≤ B^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hb _))

theorem width_cost {B W m : ℕ} (hb : 6 ≤ B) (hw : 100 ≤ W) (hm : m ≤ 10*((B^4+B^4+4)*B)) :
    (B^4+1) * (m+1) ≤ (W*B^3+1) * (B^4+2)^2 := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right (B^3) hw)))
  have h₁ : B ≤ B^3 := Nat.le_self_pow (by decide) B
  have h₂ : B^5 ≤ B^7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : B^9 ≤ B^11 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith only [h₁,h₂,h₃,Nat.zero_le (B^3),Nat.zero_le (B^4),Nat.zero_le (B^7),
    Nat.zero_le (B^8),Nat.zero_le (B^11)]

theorem steps_cost {B m : ℕ} (hb : 6 ≤ B) (hm : m ≤ 10*((B^4+B^4+4)*B)) :
    m ≤ B^8 := by
  apply hm.trans
  apply le_trans _ (power_growth hb 3 (c:=60) (by decide) 5)
  have h : B ≤ B^5 := Nat.le_self_pow (by decide) B
  nlinarith

theorem depth_cost {B m : ℕ} (hb : 6 ≤ B) (hm : m ≤ B^8) :
    (Network.depth m + m) * B ≤ B^24 := by
  have h₁ : m^2 ≤ B^16 := (Nat.pow_le_pow_left hm 2).trans (by rw [← pow_mul])
  have h₂ : m ≤ B^16 := hm.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ : Network.depth m + m ≤ 1537 * B^16 := by unfold Network.depth; omega
  apply (Nat.mul_le_mul_right B h₃).trans
  rw [mul_assoc,← pow_succ]
  exact power_growth hb 7 (by decide) 17

theorem sizes_aux {A : Layout} {n W x : ℕ} {R : ℝ} (h : A.Valid)
    (hb : 6 ≤ A.B) (hw : 100 ≤ W) (hj : A.J = A.B^4) (hc : A.w = W*A.B^3)
    (hn : A.B^24 ≤ n) (hx : A.B^8 ≤ 3^x) (hpr : ∀ p ∈ A.P, x ≤ p.natDegree)
    (hm : mass A.P ≤ R^2) (hr : 1 ≤ R) :
    ∃ m j, A.Sized n m R ∧ 5*A.span ≤ m ∧ m = 2^(j+1) := by
  obtain ⟨j,hl,hu⟩ := power_between (5*A.span) (Nat.mul_pos (by decide) h.span_pos)
  rw [Layout.span,hj,← mul_assoc] at hu
  have hstep := steps_cost hb hu
  refine ⟨2^(j+1),j,⟨by omega,?_,?_,(depth_cost hb hstep).trans hn,?_,hm,hr⟩,hl,rfl⟩
  · rw [hj,hc]
    exact width_cost hb hw hu
  · exact (Nat.le_self_pow (by decide) A.B).trans hn
  intro p hp
  rw [rho,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (hstep.trans (hx.trans (Nat.pow_le_pow_right (by decide) (hpr p hp))))

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

structure Plan (e : ℝ) where
  k : ℕ
  K : ℕ
  W : ℕ
  M : ℕ
  u : ℝ
  d : ℝ
  k_ge : 1 ≤ k
  K_pos : 0 < K
  W_ge : 100 ≤ W
  M_ge : 1 ≤ M
  tol : 0 ≤ e
  u_pos : 0 < u
  d_le : d ≤ 1
  upper : 2/(k:ℝ) ≤ d
  lower : 4*((k:ℝ)+1)*u ≤ 1
  cap : 6 * (((k+1)*2^K:ℕ):ℝ) ≤ W*u
  variance : (4/u^6)^2 + 4*d*K ≤ e^2*K
  graph : 1056 * ((W:ℝ)+1) * M * (4/u^6) ≤ ((M:ℝ)^2 / 4) * e

namespace Plan

variable {e : ℝ}

theorem exists_plan (he : 0 < e) : Nonempty (Plan e) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (16/e^2))
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hk' := Nat.cast_pos.mp hk₀
  let d := 2/(k:ℝ)
  let u := 1/(4*((k:ℝ)+1))
  have hu : 0 < u := by unfold u; positivity
  have hd : 4*d ≤ e^2/2 := by
    rw [div_lt_iff₀ (by positivity)] at hk₂
    unfold d
    rw [← mul_div_assoc,div_le_iff₀ hk₀]
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt ((4/u^6)^2 / (e^2/2))
  have hK₀ : 0 < (K:ℝ) := lt_trans (by positivity) hK
  obtain ⟨W,hW⟩ := exists_nat_gt (max 100 (6 * (((k+1)*2^K:ℕ):ℝ)/u))
  obtain ⟨hW₁,hW₂⟩ := max_lt_iff.mp hW
  obtain ⟨M,hM⟩ := exists_nat_gt ((4 * 1056 * ((W:ℝ)+1) * (4/u^6))/e)
  have hM₀ : 0 < (M:ℝ) := lt_trans (by positivity) hM
  refine ⟨⟨k,K,W,M,u,d,hk',Nat.cast_pos.mp hK₀,?_,Nat.cast_pos.mp hM₀,he.le,hu,?_,le_rfl,
    ?_,?_,?_,?_⟩⟩
  · exact_mod_cast hW₁.le
  · exact (div_le_iff₀ hk₀).mpr (by linarith)
  · unfold u
    rw [← mul_div_assoc,mul_one,div_self (by positivity)]
  · exact ((div_lt_iff₀ hu).mp hW₂).le
  · have h₁ := (div_lt_iff₀ (by positivity)).mp hK
    linarith only [h₁,mul_le_mul_of_nonneg_right hd hK₀.le]
  · have h₁ := (div_lt_iff₀ he).mp hM
    linarith only [mul_lt_mul_of_pos_right h₁ hM₀]

variable (z : Plan e)

def Q : ℕ := (z.k+1)*2^z.K

def low := 4*z.Q

def high := 2^(z.M^2)*z.low

def size := z.Q * z.high

def primes (x : ℕ) := band (z.low*x) (z.high*x)

def model (x : ℕ) (H : Poly) (i : Fin z.K) : Layout where
  S := strip z.k (2^i.val*x)
  L := strip z.k (2^i.val*(z.high*x))
  P := z.primes x
  J := (z.size*x)^4
  B := z.size*x
  w := z.W*(z.size*x)^3
  H := H

theorem Q_pos : 0 < z.Q := by unfold Q; positivity

theorem low_pos : 0 < z.low := by unfold low; have := z.Q_pos; positivity

theorem low_high : z.low ≤ z.high := Nat.le_mul_of_pos_left _ (by positivity)

theorem high_size : z.high ≤ z.size := Nat.le_mul_of_pos_left _ z.Q_pos

theorem size_pos : 0 < z.size := z.low_pos.trans_le (z.low_high.trans z.high_size)

theorem to_low (x : ℕ) : x ≤ z.low*x := Nat.le_mul_of_pos_left _ z.low_pos

theorem to_high (x : ℕ) : x ≤ z.high*x := (z.to_low x).trans (Nat.mul_le_mul_right _ z.low_high)

theorem to_size (x : ℕ) : x ≤ z.size*x := Nat.le_mul_of_pos_left _ z.size_pos

theorem prime_mass {x : ℕ} (hx : 6 ≤ x) :
    (z.M:ℝ)^2 / 4 ≤ mass (z.primes x) ∧ mass (z.primes x) ≤ (z.M:ℝ)^2 := by
  rw [← Nat.cast_pow,primes, high,mul_assoc (2^(z.M^2)) z.low x]
  exact dyadic_band (hx.trans (z.to_low x)) (z.M^2)

theorem pos_mass {x : ℕ} (hx : 6 ≤ x) : 1/4 ≤ mass (z.primes x) := by
  have hm : 1 ≤ (z.M:ℝ) := by exact_mod_cast z.M_ge
  nlinarith [(z.prime_mass hx).1]

theorem mem {x : ℕ} {p : Poly} (hp : p ∈ z.primes x) :
    Atom p ∧ x ≤ p.natDegree ∧ p.natDegree ≤ z.size*x := by
  obtain ⟨ha,hb,hc⟩ := mem_band.mp hp
  exact ⟨ha,(z.to_low x).trans hb,hc.le.trans (Nat.mul_le_mul_right _ z.high_size)⟩

end Plan

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Plan

variable {e : ℝ} (z : Plan e) {x : ℕ} {H p : Poly}

theorem power_upper (i : Fin z.K) (x : ℕ) :
    (z.k+1)*(2^i.val*x) ≤ z.Q*x := by
  rw [Q,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) i.isLt.le))

theorem power_lower (i : Fin z.K) (x : ℕ) :
    x ≤ z.k*(2^i.val*x) :=
  (Nat.le_mul_of_pos_left _ (show 0 < 2^i.val by positivity)).trans (Nat.le_mul_of_pos_left _ z.k_ge)

theorem split_small (i : Fin z.K) (x : ℕ) :
    (z.k+1)*(2^i.val*x) ≤ z.low*x := by
  apply (z.power_upper i _).trans
  rw [low,mul_assoc]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem split_big (i : Fin z.K) (x : ℕ) :
    z.high*x ≤ z.k*(2^i.val*(z.high*x)) := z.power_lower i _

theorem cross (i j : Fin z.K) : Disjoint (z.model x H i).S (z.model x H j).L :=
  band_disjoint ((z.split_small i x).trans
    ((Nat.mul_le_mul_right _ z.low_high).trans (z.split_big j x)))

theorem disjoint (i j : Fin z.K) (h : i ≠ j) :
    Disjoint (z.model x H i).aux (z.model x H j).aux := by
  have he (x : ℕ) : Disjoint (strip z.k (2^i.val*x)) (strip z.k (2^j.val*x)) := by
    rcases lt_or_gt_of_ne h with hl | hr
    · exact strip_disjoint z.k_ge x hl
    · exact (strip_disjoint z.k_ge x (show j.val < i.val from hr)).symm
  rw [Layout.aux,Layout.aux,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨he x,z.cross i j⟩,⟨(z.cross j i).symm,he (z.high*x)⟩⟩

theorem aux_deg (i : Fin z.K) (hp : p ∈ (z.model x H i).aux) :
    x ≤ p.natDegree ∧ p.natDegree ≤ z.size*x := by
  rcases mem_union.mp hp with h|h
  · obtain ⟨_,hl,hu⟩ := mem_band.mp h
    exact ⟨(z.power_lower i x).trans hl,(hu.le.trans (z.split_small i x)).trans
      (Nat.mul_le_mul_right _ (z.low_high.trans z.high_size))⟩
  obtain ⟨_,hl,hu⟩ := mem_band.mp h
  refine ⟨(z.to_high x).trans ((z.split_big i x).trans hl),?_⟩
  rw [size,mul_assoc]
  exact hu.le.trans (z.power_upper i _)

theorem aux_mass (hx : 6 ≤ x) (H : Poly) (i : Fin z.K) :
    mass (z.model x H i).aux ≤ z.d := by
  have hm (t : ℕ) (ht : 6 ≤ t) : mass (strip z.k (2^i.val*t)) ≤ 1/(z.k:ℝ) :=
    (strip_bounds z.k_ge (ht.trans (Nat.le_mul_of_pos_left _ (by positivity))) z.lower).2
  rw [Layout.aux,mass,sum_union (z.cross i i)]
  change mass (strip z.k (2^i.val*x)) + mass (strip z.k (2^i.val*(z.high*x))) ≤ z.d
  refine (add_le_add (hm x hx) (hm _ (hx.trans (z.to_high x)))).trans ?_
  rw [← add_div,one_add_one_eq_two]
  exact z.upper

theorem no_factor (h : H.Monic) (hh : H.natDegree < x) (hp : x ≤ p.natDegree) : ¬p ∣ H :=
  fun ht => hh.not_ge (hp.trans (natDegree_le_of_dvd ht h.ne_zero))

theorem valid (hx : 6 ≤ x) (h : H.Monic) (hh : H.natDegree < x) (i : Fin z.K) :
    (z.model x H i).Valid := by
  have hx' := z.to_size x
  refine ⟨band_pack _ _,band_pack _ _,band_pack _ _,z.cross i i,?_,
    fun p hp => (z.aux_deg i hp).2,fun p hp => (z.mem hp).2.2,?_,h,
    hh.le.trans hx',fun p hp => no_factor h hh (z.mem hp).2.1,
    (z.aux_mass hx H i).trans (z.d_le.trans (by norm_num)),(by change 2 ≤ z.size*x; omega)⟩
  · rw [Layout.aux,disjoint_union_left]
    exact ⟨band_disjoint (z.split_small i x),(band_disjoint (z.split_big i x)).symm⟩
  refine ⟨z.Q*x,fun p hp => (mem_band.mp hp).2.2.le.trans (z.power_upper i x),?_⟩
  intro p hp
  apply lt_of_lt_of_le _ (mem_band.mp hp).2.1
  change 2 * (z.Q*x) < z.low*x
  have ho := Nat.le_mul_of_pos_left x z.Q_pos
  rw [low,mul_assoc]
  omega

end Plan

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem slice_cost {B t Q W : ℕ} {u m : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u)
    (ht : m*t ≤ 1) (hb : B ≤ Q*t) (h : 6*(Q:ℝ) ≤ W*u) :
    6*m*(↑(B^4):ℝ) ≤ ((↑(W*B^3):ℝ) + 1)*u := by
  have hb' : (B:ℝ) ≤ Q * (t:ℝ) := by exact_mod_cast hb
  have hi : m*B ≤ Q := by
    linarith only [mul_le_mul_of_nonneg_left hb' hm,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) Q)]
  have hl : 6*m*B ≤ W*u := by linarith
  simp only [Nat.cast_mul,Nat.cast_pow]
  linarith only [hu,mul_le_mul_of_nonneg_right hl (pow_nonneg (Nat.cast_nonneg (α:=ℝ) B) 3)]

theorem column_cost {B W : ℕ} :
    ((↑(W*B^3):ℝ)+1) * B ≤ ((W:ℝ)+1) * (↑(B^4)+1) := by
  have h : (B:ℝ) ≤ (B:ℝ)^4 := by exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) B)
  simp only [Nat.cast_mul,Nat.cast_pow]
  linarith [Nat.cast_nonneg (α:=ℝ) W]

namespace Plan

variable {e : ℝ} (z : Plan e) {x n : ℕ} {H : Poly}

theorem balanced (hx : 6 ≤ x) (h : H.Monic) (hh : H.natDegree < x)
    (hj : (((z.size*x)^4 + 6 : ℕ):ℝ) ≤ z.u*3^x) (i : Fin z.K) :
    (z.model x H i).Balanced z.u z.d ((z.W:ℝ)+1) := by
  have hp (a : ℕ) : a ≤ 2^i.val*a := Nat.le_mul_of_pos_left _ (by positivity)
  have ht := (z.to_high x).trans (hp (z.high*x))
  refine ⟨z.u_pos,z.d_le,z.aux_mass hx H i,strip_rich z.k_ge (hx.trans (hp x)) z.lower (hp x) hj,
    strip_rich z.k_ge (hx.trans ht) z.lower ht hj,?_,?_,column_cost,
    fun p hp => no_factor h hh (z.aux_deg i hp).1⟩
  · exact (Nat.le_self_pow (by decide : 3 ≠ 0) (z.size*x)).trans
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) z.W_ge))
  intro r _
  apply slice_cost (mass_pos _) z.u_pos.le (strip_slice z.k_ge (hx.trans ht) r) _ z.cap
  change z.size*x ≤ z.Q * (2^i.val*(z.high*x))
  rw [size,mul_assoc]
  exact Nat.mul_le_mul_left _ (hp _)

theorem transfer (hx : 6 ≤ x) (h : H.Monic) (hh : H.natDegree < x)
    (hj : (((z.size*x)^4 + 6 : ℕ):ℝ) ≤ z.u*3^x) (hs : (z.size*x)^8 ≤ 3^x)
    (hn : (z.size*x)^24 ≤ n) :
    |mass (z.primes x) * pairAvg n H -
      ∑ p ∈ z.primes x, rho p * pairAvg (n+p.natDegree) (p*H)| ≤ 3 * e * mass (z.primes x) := by
  have hb := hx.trans (z.to_size x)
  have hm : 1 ≤ (z.M:ℝ) := by exact_mod_cast z.M_ge
  have hy : 12*(z.size*x) ≤ n := by
    have ht := power_growth hb 2 (c:=12) (by decide) 1
    rw [pow_one] at ht
    exact ht.trans ((Nat.pow_le_pow_right (by omega) (show 2+1 ≤ 24 by decide)).trans hn)
  refine Family.transfer (A:=z.model x H) (B:=z.size*x) (u:=z.u) (d:=z.d) (C:=(z.W:ℝ)+1)
    (R:=z.M) ⟨z.valid hx h hh,z.balanced hx h hh hj,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      z.disjoint,hy,z.variance,z.graph.trans (mul_le_mul_of_nonneg_right (z.prime_mass hx).1 z.tol),
      z.K_pos,by positivity,z.tol⟩
  intro i
  exact sizes_aux (z.valid hx h hh i) hb z.W_ge rfl rfl hn hs
    (fun p hp => (z.mem hp).2.1) (z.prime_mass hx).2 hm

end Plan

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

namespace Plan

theorem sum_group (a b : ℕ) (f : Poly → ℝ) :
    ∑ p ∈ band a b, f p = ∑ i ∈ Ico a b, ∑ p ∈ rack i, f p := by
  unfold band
  apply sum_biUnion
  intro i _ j _ hij
  exact disjoint_left.mpr fun _ hp hq =>
    hij ((mem_rack.mp hp).2.symm.trans (mem_rack.mp hq).2)

theorem group_cancel {e m w a b c : ℝ} (hm : 0 < m) (hw : 0 < w)
    (h₁ : |m*a - b| ≤ 3*e*m) (h₂ : |w*b - c| ≤ 3*e*m*w)
    (h₃ : |c| ≤ e*m*w) : |a| ≤ 7*e := by
  rw [abs_le] at h₁ h₂ h₃ ⊢
  have hl := mul_le_mul_of_nonneg_left h₁.1 hw.le
  have hu := mul_le_mul_of_nonneg_left h₁.2 hw.le
  constructor <;> apply le_of_mul_le_mul_left _ (mul_pos hm hw) <;> linarith

variable {e : ℝ} (z : Plan e) {n x y : ℕ}

theorem group_degrees {k : ℕ} (hk : k ∈ Ico (z.low*x) (z.high*x)) :
    x ≤ k ∧ k < z.size*x := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  exact ⟨(z.to_low _).trans hl,hu.trans_le (Nat.mul_le_mul_right _ z.high_size)⟩

theorem group_pair
    (hpair : ∀ k l : ℕ, x ≤ k → k < z.size*x → y ≤ l → l < z.size*y →
      |∑ p ∈ rack k, rho p * ∑ q ∈ rack l, rho q * pairAvg (n+k+l) (p*q)| ≤
        e * mass (rack k) * mass (rack l)) :
    |∑ p ∈ z.primes x, rho p *
      ∑ q ∈ z.primes y, rho q * pairAvg (n+p.natDegree+q.natDegree) (q*p)| ≤
        e * mass (z.primes x) * mass (z.primes y) := by
  rw [primes,primes,sum_group,mass_band,mass_band,
    mul_sum (s:=Ico (z.low*x) (z.high*x)),sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k hk => ?_
  simp_rw [sum_group,mul_sum (s:=Ico (z.low*y) (z.high*y))]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun l hl => ?_
  obtain ⟨hkl,hku⟩ := z.group_degrees hk
  obtain ⟨hll,hlu⟩ := z.group_degrees hl
  refine le_trans (le_of_eq (congrArg abs ?_)) (hpair k l hkl hku hll hlu)
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_rack.mp hp).2]
  exact congrArg (rho p * ·) (sum_congr rfl fun q hq => by rw [(mem_rack.mp hq).2,mul_comm q p])

theorem group_next (hy : 6 ≤ y) (hxy : z.size*x ≤ y)
    (hjy : (((z.size*y)^4 + 6 : ℕ):ℝ) ≤ z.u*3^y)
    (hsy : (z.size*y)^8 ≤ 3^y) (hny : (z.size*y)^24 ≤ n) :
    |mass (z.primes y) * (∑ p ∈ z.primes x, rho p * pairAvg (n+p.natDegree) p) -
      ∑ p ∈ z.primes x, rho p *
        ∑ q ∈ z.primes y, rho q * pairAvg (n+p.natDegree+q.natDegree) (q*p)| ≤
      3*e*mass (z.primes x)*mass (z.primes y) := by
  rw [mul_sum,← sum_sub_distrib]
  conv_rhs => rw [mass,mul_sum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,_,hu⟩ := mem_band.mp hp
  have hdeg := hu.trans_le ((Nat.mul_le_mul_right _ z.high_size).trans hxy)
  have h := z.transfer hy ha.1 hdeg hjy hsy (hny.trans (Nat.le_add_right n p.natDegree))
  rw [mul_left_comm,← mul_sub,abs_mul,abs_of_pos (rho_pos p)]
  exact (mul_le_mul_of_nonneg_left h (rho_pos p).le).trans_eq (by ring)

theorem grouping (hx : 6 ≤ x) (hy : 6 ≤ y) (hxy : z.size*x ≤ y)
    (hjx : (((z.size*x)^4 + 6 : ℕ):ℝ) ≤ z.u*3^x)
    (hsx : (z.size*x)^8 ≤ 3^x) (hnx : (z.size*x)^24 ≤ n)
    (hjy : (((z.size*y)^4 + 6 : ℕ):ℝ) ≤ z.u*3^y)
    (hsy : (z.size*y)^8 ≤ 3^y) (hny : (z.size*y)^24 ≤ n)
    (hpair : ∀ k l : ℕ, x ≤ k → k < z.size*x → y ≤ l → l < z.size*y →
      |∑ p ∈ rack k, rho p * ∑ q ∈ rack l, rho q * pairAvg (n+k+l) (p*q)| ≤
        e * mass (rack k) * mass (rack l)) :
    |pairAvg n 1| ≤ 7 * e := by
  have h := z.transfer hx monic_one (by rw [natDegree_one]; omega) hjx hsx hnx
  simp only [mul_one] at h
  exact group_cancel (lt_of_lt_of_le (by norm_num) (z.pos_mass hx))
    (lt_of_lt_of_le (by norm_num) (z.pos_mass hy)) h (z.group_next hy hxy hjy hsy hny)
    (z.group_pair hpair)

end Plan

end

end F3Chowla

end
