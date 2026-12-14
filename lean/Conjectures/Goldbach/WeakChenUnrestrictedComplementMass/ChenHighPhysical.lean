import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighTwist
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenLowGeometry

/-!
Turn the three moving prime intervals into one R4 rectangle.
The prime pair may be the longer or the shorter side. Both sides have
bounded multiplicity, even when the two prime intervals overlap.
Uses Dyadic2kLitHighModulusGhClosure, Part011 (Goldbach-Proofs, Apache-2.0).
The centered-error conversion follows nnzphy's
PortWangSieveS1BaseCountLowerPremise/ArithmeticSums.lean, Rect.form_eq.
Upstream module by logtrusoul
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
-/
noncomputable section
namespace ChenBox
open Finset Filter Goldbach.Dyadic2k.HighModulus Dyadic2k.P3star
open scoped Classical

theorem prime_packet_mem {p D X : ℕ} (hD : 2 ≤ D) (hp : p ∈ primeInterval D X) :
    D < p ∧ p ≤ X ∧ p.Prime ∧ Odd p := by
  obtain ⟨hp,hpri⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
  exact ⟨h₁,h₂,hpri,hpri.odd_of_ne_two (by omega)⟩

theorem packet_weight {F : ℕ → ℝ} {H M i : ℕ}
    (hl : 2 ≤ Real.log (H:ℝ)) (hi : 0 < i) (hs : ∀ n, F n ≠ 0 → n ∈ Ioc M (2*M))
    (hb : ∀ n, |F n| ≤ 2) (n : ℕ) :
    |F n| ≤ (Real.log H * (n.divisors.card:ℝ))^i := by
  have hl' := Real.log_natCast_nonneg H
  by_cases hn : F n = 0
  · rw [hn,abs_zero]
    positivity
  have hp := Nat.zero_lt_of_lt (mem_Ioc.mp (hs n hn)).1
  have hc : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from
      card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hp.ne'⟩)
  have h₂ := hl.trans (le_mul_of_one_le_right hl' hc)
  exact (hb n).trans (h₂.trans (le_self_pow₀ (by linarith) hi.ne'))

namespace Box
variable {k L : ℕ} (B : Box k L)

def side12 : ArithmeticFunction ℝ := ⟨packet B.Q₁ B.Q₂, by
  by_contra hz
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness hz
  have h₁ := (prime_packet_mem B.lo₁ hp).2.2.1.pos
  have h₂ := (prime_packet_mem B.lo₂ hq).2.2.1.pos
  exact (Nat.mul_pos h₁ h₂).ne' h⟩

def side3 : ArithmeticFunction ℝ := ⟨packet {1} B.Q₃, by
  by_contra hz
  obtain ⟨p,hp,q,hq,h⟩ := packet_witness hz
  rw [mem_singleton.mp hp,one_mul] at h
  exact (prime_packet_mem B.lo₃ hq).2.2.1.ne_zero h⟩

def shorter := min (B.D₁*B.D₂) B.D₃
def longer := max (B.D₁*B.D₂) B.D₃
def aShort := if B.D₁*B.D₂ ≤ B.D₃ then B.side12 else B.side3
def bLong := if B.D₁*B.D₂ ≤ B.D₃ then B.side3 else B.side12

theorem pair_span : B.X₁*B.X₂ ≤ 2*(B.D₁*B.D₂) := by
  have h := Nat.mul_le_mul B.span₁ B.span₂
  nlinarith

private theorem pair_mem {p q : ℕ} (hp : p ∈ B.Q₁) (hq : q ∈ B.Q₂) :
    p*q ∈ Ioc (B.D₁*B.D₂) (2*(B.D₁*B.D₂)) ∧ Odd (p*q) := by
  obtain ⟨hd,hx,_,hop⟩ := prime_packet_mem B.lo₁ hp
  obtain ⟨he,hy,_,hoq⟩ := prime_packet_mem B.lo₂ hq
  exact ⟨mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_lt_of_lt hd he,
    (Nat.mul_le_mul hx hy).trans B.pair_span⟩,hop.mul hoq⟩

private theorem single_mem {p q : ℕ} (hp : p ∈ ({1} : Finset ℕ)) (hq : q ∈ B.Q₃) :
    p*q ∈ Ioc B.D₃ (2*B.D₃) ∧ Odd (p*q) := by
  obtain ⟨hd,hx,_,hoq⟩ := prime_packet_mem B.lo₃ hq
  have hs := B.span₃
  rw [mem_singleton.mp hp,one_mul]
  exact ⟨mem_Ioc.mpr ⟨hd,by omega⟩,hoq⟩

private theorem support12 {n : ℕ} (hn : B.side12 n ≠ 0) :
    n ∈ Ioc (B.D₁*B.D₂) (2*(B.D₁*B.D₂)) ∧ n ≤ B.X₁*B.X₂ := by
  obtain ⟨p,hp,q,hq,rfl⟩ := packet_witness (show packet B.Q₁ B.Q₂ n ≠ 0 from hn)
  exact ⟨(B.pair_mem hp hq).1,Nat.mul_le_mul
    (prime_packet_mem B.lo₁ hp).2.1 (prime_packet_mem B.lo₂ hq).2.1⟩

private theorem support3 {n : ℕ} (hn : B.side3 n ≠ 0) :
    n ∈ Ioc B.D₃ (2*B.D₃) ∧ n ≤ B.X₃ := by
  obtain ⟨p,hp,q,hq,rfl⟩ := packet_witness (show packet {1} B.Q₃ n ≠ 0 from hn)
  exact ⟨(B.single_mem hp hq).1,by
    rw [mem_singleton.mp hp,one_mul]; exact (prime_packet_mem B.lo₃ hq).2.1⟩

theorem long_support (m : ℕ) (hm : B.bLong m ≠ 0) :
    m ∈ Ioc B.longer (2*B.longer) := by
  unfold bLong at hm
  unfold longer
  split at hm
  · next h => rw [max_eq_right h]; exact (B.support3 hm).1
  · next h => rw [max_eq_left (le_of_not_ge h)]; exact (B.support12 hm).1

theorem short_support (n : ℕ) (hn : B.aShort n ≠ 0) :
    n ∈ Ioc B.shorter (2*B.shorter) := by
  unfold aShort at hn
  unfold shorter
  split at hn
  · next h => rw [min_eq_left h]; exact (B.support12 hn).1
  · next h => rw [min_eq_right (le_of_not_ge h)]; exact (B.support3 hn).1

theorem sides_inside (n m : ℕ) (hn : B.aShort n ≠ 0) (hm : B.bLong m ≠ 0) :
    m*n < L := by
  unfold aShort at hn
  unfold bLong at hm
  by_cases h : B.D₁*B.D₂ ≤ B.D₃
  · rw [ite_eq_left h] at hn hm
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul (B.support12 hn).2 (B.support3 hm).2) B.inside
  · rw [ite_eq_right h] at hn hm
    exact lt_of_le_of_lt (Nat.mul_le_mul (B.support12 hm).2 (B.support3 hn).2) B.inside

private theorem bound12 (n : ℕ) : |B.side12 n| ≤ 2 :=
  packet_bound (E := B.Q₁) (Q := B.Q₂)
    (.inr fun _ hp => (prime_packet_mem B.lo₁ hp).2.2.1)
    (fun _ hp => (prime_packet_mem B.lo₂ hp).2.2.1) n

private theorem bound3 (n : ℕ) : |B.side3 n| ≤ 2 :=
  packet_bound (E := {1}) (Q := B.Q₃) (.inl rfl)
    (fun _ hp => (prime_packet_mem B.lo₃ hp).2.2.1) n

theorem short_bound (n : ℕ) : |B.aShort n| ≤ 2 := by
  unfold aShort
  split
  · exact B.bound12 n
  · exact B.bound3 n

theorem long_bound (m : ℕ) : |B.bLong m| ≤ 2 := by
  unfold bLong
  split
  · exact B.bound3 m
  · exact B.bound12 m

private theorem lower_pair :
    ((2^k:ℕ):ℝ)^(333/1000:ℝ) ≤ (B.D₁*B.D₂:ℕ) := by
  have h : 1 ≤ B.D₁ := le_trans (by decide) B.lo₁
  exact B.size₂.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ h))

private theorem rough_short
    (hz : (ablRoughPrimeBound ((2^k:ℕ):ℝ):ℝ) ≤ ((2^k:ℕ):ℝ)^(9/100:ℝ))
    (n : ℕ) (hn : B.aShort n ≠ 0) (p : ℕ) (hp : p ∈ r3Primes (2^k)) : ¬p ∣ n := by
  obtain ⟨hp₀,hpp⟩ := Nat.mem_primesLE.mp hp
  have h₁ := (Nat.cast_le (α := ℝ)).mpr hp₀ |>.trans hz
  have h₂ := h₁.trans (Real.rpow_le_rpow_of_exponent_le (radius_one k)
    (by norm_num : (9/100:ℝ) ≤ 333/1000))
  have hd₁ : p ≤ B.D₁ := Nat.cast_le (α := ℝ) |>.mp (h₁.trans B.size₁)
  have hd₂ : p ≤ B.D₂ := Nat.cast_le (α := ℝ) |>.mp (h₂.trans B.size₂)
  have hd₃ : p ≤ B.D₃ := Nat.cast_le (α := ℝ) |>.mp (h₂.trans B.size₃)
  unfold aShort at hn
  split at hn
  · obtain ⟨a,ha,b,hb,rfl⟩ := packet_witness (show packet B.Q₁ B.Q₂ n ≠ 0 from hn)
    obtain ⟨ha,_,ha',_⟩ := prime_packet_mem B.lo₁ ha
    obtain ⟨hb,_,hb',_⟩ := prime_packet_mem B.lo₂ hb
    rw [hpp.dvd_mul, Nat.prime_dvd_prime_iff_eq hpp ha', Nat.prime_dvd_prime_iff_eq hpp hb']
    omega
  · obtain ⟨a,ha,b,hb,rfl⟩ := packet_witness (show packet {1} B.Q₃ n ≠ 0 from hn)
    obtain ⟨hb,_,hb',_⟩ := prime_packet_mem B.lo₃ hb
    rw [mem_singleton.mp ha, one_mul, Nat.prime_dvd_prime_iff_eq hpp hb']
    omega

theorem rough_cut : ∀ᶠ H : ℕ in atTop,
    (ablRoughPrimeBound (H:ℝ):ℝ) ≤ (H:ℝ)^(9/100:ℝ) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  filter_upwards [hl.eventually_ge_atTop 4, eventually_gt_atTop 0] with H h₄ hh
  change 4 ≤ Real.log (Real.log (H:ℝ)) at h₄
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hh
  refine (Nat.floor_le (Real.exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos hp, Real.exp_le_exp]
  have h₂ : 0 < Real.log (Real.log (H:ℝ)) := by linarith
  rw [div_le_iff₀ (by positivity), mul_assoc]
  apply le_mul_of_one_le_right (Real.log_natCast_nonneg H)
  nlinarith

theorem sizes_product : B.longer * B.shorter = B.D₁*B.D₂*B.D₃ := max_mul_min _ _

theorem sizes_cap : B.longer * B.shorter ≤ 2^k := by
  rw [B.sizes_product]
  exact (Nat.mul_le_mul (Nat.mul_le_mul B.ord₁ B.ord₂) B.ord₃).trans
    (B.inside.le.trans B.upper)

theorem physical : ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
    R4Physical (2^k) 6 B.longer B.shorter B.bLong B.aShort := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  have hl := Real.tendsto_log_atTop.comp hp
  filter_upwards [eventually_gt_atTop 0, ht.eventually rough_cut,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 333/1000) |>.comp hp).eventually_ge_atTop 4,
    hl.eventually_ge_atTop 2] with k hk hz hs hlo
  intro L B
  have hlog : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hlo
  have hn : 4 ≤ B.shorter :=
    le_min (by exact_mod_cast hs.trans B.lower_pair) (by exact_mod_cast hs.trans B.size₃)
  have hlower := B.thick
  have hm : ((B.longer:ℝ)*B.shorter) = (B.D₁:ℝ)*B.D₂*B.D₃ := by
    exact_mod_cast B.sizes_product
  have he := B.nu_bounds hk
  rw [B.nu_eq] at he
  refine ⟨hn,(min_le_left _ _).trans (le_max_left _ _),?_,B.sizes_cap,he,B.short_le,
    B.long_support,B.short_support,fun n m h h' => (B.sides_inside n m h h').trans_le B.upper,
    B.rough_short hz,packet_weight hlog (by decide) B.long_support B.long_bound,
    packet_weight hlog (by decide) B.short_support B.short_bound⟩
  rw [mul_assoc 4,hm]
  convert hlower using 1
  ring

theorem short_at (hgrh : DirichletGRH) (u J : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ L, ∀ B : Box k L, R4ShortAt (2^k) B.shorter u 3 J (fun n => (B.aShort n : ℂ)) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (packet_short hgrh u J)] with k hk
  intro L B
  unfold aShort shorter
  split
  · next h =>
      rw [min_eq_left h]
      exact hk B.Q₁ _ _ _ (fun p hp => (prime_packet_mem B.lo₁ hp).2.2.1.pos) B.lo₂ B.hi₂
        (B.size₂.trans (Nat.cast_le.mpr B.ord₂))
        ((Nat.mul_le_mul_right B.X₂ (primeInterval_card _ _)).trans B.pair_span)
  · next h =>
      rw [min_eq_right (le_of_not_ge h)]
      refine hk {1} _ _ _ (by simp) B.lo₃ B.hi₃ (B.size₃.trans (Nat.cast_le.mpr B.ord₃)) ?_
      rw [card_singleton,one_mul]
      have := B.span₃
      omega

theorem packet_rect {M N : ℕ} (E Q E' Q' : Finset ℕ) (r : ℕ)
    (h₁ : ∀ p ∈ E, ∀ q ∈ Q, p*q ∈ Ioc M (2*M) ∧ Odd (p*q))
    (h₂ : ∀ a ∈ E', ∀ b ∈ Q', a*b ∈ Ioc N (2*N) ∧ Odd (a*b)) :
    r4Rect L M N (packet E Q) (packet E' Q') r =
      ∑ p ∈ E, ∑ q ∈ Q, ∑ a ∈ E', ∑ b ∈ Q', hbKernel L r (p*q*(a*b)) := by
  calc
    _ = ∑ m ∈ (Ioc M (2*M)).filter Odd, packet E Q m *
        ∑ n ∈ Ioc N (2*N), packet E' Q' n * hbKernel L r (m*n) := by
      simp only [r4Rect,mul_sum,mul_assoc]
    _ = _ := by
      rw [packet_sum E Q _ (fun m => ∑ n ∈ Ioc N (2*N), packet E' Q' n *
        hbKernel L r (m*n)) (fun p hp q hq => mem_filter.mpr (h₁ p hp q hq))]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      exact packet_sum E' Q' _ (fun n => hbKernel L r (p*q*n)) (fun a ha b hb => (h₂ a ha b hb).1)

theorem rect_eq (r : ℕ) :
    r4Rect L B.longer B.shorter B.bLong B.aShort r = B.err r := by
  unfold longer shorter bLong aShort
  by_cases h : B.D₁*B.D₂ ≤ B.D₃
  · rw [max_eq_right h,min_eq_left h,ite_eq_left h,ite_eq_left h]
    refine (packet_rect (L := L) (M := B.D₃) (N := B.D₁*B.D₂) {1} B.Q₃ B.Q₁ B.Q₂ r
      (fun _ hp _ hq => B.single_mem hp hq) (fun _ hp _ hq => B.pair_mem hp hq)).trans ?_
    simp only [sum_singleton,one_mul,err]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun s _ => ?_
    rw [mul_comm s]
  · have he := le_of_not_ge h
    rw [max_eq_left he,min_eq_right he,ite_eq_right h,ite_eq_right h]
    refine (packet_rect (L := L) (M := B.D₁*B.D₂) (N := B.D₃) B.Q₁ B.Q₂ {1} B.Q₃ r
      (fun _ hp _ hq => B.pair_mem hp hq) (fun _ hp _ hq => B.single_mem hp hq)).trans ?_
    simp only [sum_singleton,one_mul,err]

theorem centered_eq (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.longer B.shorter B.bLong B.aShort) (r : ℕ) :
    hbCentered L r (B.bLong * B.aShort) = B.err r := by
  have hM : 4*B.longer ≤ 2^k :=
    (Nat.mul_le_mul_right _ hp.short).trans ((Nat.mul_comm _ _).trans_le hp.upper)
  have hN : 4*B.shorter ≤ 2^k := (Nat.mul_le_mul_left _ hp.order).trans hM
  have hlo := B.lower
  have ho : ∀ n, B.aShort n ≠ 0 → Odd n := fun n hn =>
    Nat.not_even_iff_odd.mp fun he => hp.rough n hn 2 h₂ (even_iff_two_dvd.mp he)
  exact (r4_rect_eq (by omega : 2*B.longer ≤ L) (by omega : 2*B.shorter ≤ L)
    hp.right hp.left ho B.sides_inside r).trans (B.rect_eq r)

end Box
end ChenBox
end
