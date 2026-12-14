import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Cube
import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.Signals

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Coupling.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## CouplingDefs -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery

abbrev Tuple := Pair × Pair × Pair

def unitQ (n : ℕ) (b : ℝ) := (n:ℝ)^(10^20*b)

def tops (n : ℕ) (w : ℤ → ℝ) (s : ℤ) (t : ℝ) := peaks n w (Cube.residue n s) t

def Align (z : Pair) (p q r s : ℝ) (ε : ℝ) : Prop :=
  NearZ ((z.1:ℝ)*(p+r)+(z.2:ℝ)*(s-q)) ε ∧
  NearZ ((z.2:ℝ)*(p-r)+(z.1:ℝ)*(q+s)) ε

structure Good (a f c : Vec n) (w : ℤ → ℝ) (t Q : ℝ) (u : Tuple) : Prop where
  slope : u.1 ∈ slopes n
  base : u.2.1 ∈ box ⌊1000*radius n⌋₊
  move : u.2.2 ∈ box ⌊1000*radius n⌋₊
  x : (label u.1 u.2.2).x ∈ side n
  y : (label u.1 u.2.2).y ∈ side n
  third : (label u.1 u.2.2).u ∈ side n
  fourth : (label u.1 (u.2.1+u.2.2)).v ∈ side (4*n)
  fixed : (label u.1 u.2.1).v ∈ side (4*n)
  witnesses :
    let z := u.1
    let d := u.2.2
    let m := (label z (u.2.1+d)).v
    let m' := (label z u.2.1).v
    ∃ p q r s s' : ℂ,
      p ∈ grid (100*n) ∧ q ∈ grid (100*n) ∧ r ∈ grid (100*n) ∧
      s ∈ tops n w m t ∧ s' ∈ tops n w m' t ∧
      n/Q ≤ ‖amb n (signal a) (label z d).x p‖ ∧
      n/Q ≤ ‖amb n (signal f) (label z d).y q‖ ∧
      n/Q ≤ ‖amb n (signal c) (label z d).u r‖ ∧
      n/Q ≤ ‖amb (2*n) (fun x => (w x:ℂ)) m s‖ ∧
      n/Q ≤ ‖amb (2*n) (fun x => (w x:ℂ)) m' s'‖ ∧
      Align z (turn p) (turn q) (turn r) (turn s'-turn s) (Q*K n/n)

def Result (n : ℕ) (a f c : Vec n) (w : ℤ → ℝ) (t Q : ℝ) : Prop :=
  0 ≤ Q ∧ ∃ S : Finset Tuple,
    K n ^2 * radius n ^4 / Q ≤ (S.card:ℝ) ∧
    ∀ u ∈ S, Good a f c w t Q u

def Goal : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/10^60 → ∀ᶠ n : ℕ in atTop,
    ∀ (a f c : Vec n) (w : ℤ → ℝ), Small a → Bounded f 1 → Bounded c 1 →
      let t := (n:ℝ)^(-(10^11*b))
      (∀ r, |w r| ≤ 1) → (∀ r ∉ side (2*n), w r = 0) →
      (∀ s, (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1) →
      (n:ℝ)^(-(10^10*b)) ≤ mixedTest a f c (dual n w t) →
      Result n a f c w t (unitQ n b)

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingParseval -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {m L : ℕ} {d : ℤ} {x : ℂ}

/-- Parseval with arbitrary labels and an injective integer frequency map. -/
theorem spectral_sum {α : Type} (s : Finset α) (a : α → ℤ) (f : α → ℂ)
    (hm : 2*L<m) (ha : ∀ i ∈ s, a i ∈ side L) (hi : Set.InjOn a s) :
    (∑ z ∈ grid m, ‖∑ i ∈ s, f i * z^(a i)‖^2) = m * ∑ i ∈ s, ‖f i‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul,map_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  simp only [mul_sum]
  rw [sum_comm,sum_eq_single_of_mem i hi']
  · have he (z : ℂ) : f i*z^(a i)*(conj (f i)*conj (z^(a i))) =
        f i*conj (f i)*(z^(a i)*conj (z^(a i))) := by ring
    simp_rw [he,← mul_sum]
    rw [window_ortho hm (ha i hi') (ha i hi'),ite_eq_left rfl,mul_comm]
  · intro j hj hneq
    have hne : a i ≠ a j := fun h => hneq (hi hi' hj h).symm
    have he (z : ℂ) : f i*z^(a i)*(conj (f j)*conj (z^(a j))) =
        f i*conj (f j)*(z^(a i)*conj (z^(a j))) := by ring
    simp_rw [he,← mul_sum]
    rw [window_ortho hm (ha i hi') (ha j hj),ite_eq_right hne,mul_zero]

theorem ft_parseval (hm : 2*(d.natAbs*(2*n)) < m) (hd : d ≠ 0) (hx : ‖x‖ = 1)
    (f : ℤ → ℂ) :
    (∑ z ∈ grid m, ‖Packet.ft n f (x*z^d)‖^2) =
      m*(∑ r ∈ side (2*n), ‖f r‖^2) / (n:ℝ)^2 := by
  have hr (r : ℤ) (hr : r ∈ side (2*n)) : d*r ∈ side (d.natAbs*(2*n)) := by
    refine mem_Icc.mpr (abs_le.mp ?_)
    rw [abs_mul,← Int.natCast_natAbs d,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (mem_Icc.mp hr)) (by positivity)
  have hs := spectral_sum (side (2*n)) (fun r => d*r) (fun r => f r*x^r)
    hm hr (fun _ _ _ _ he => mul_left_cancel₀ hd he)
  simp only [Packet.ft,mul_zpow,← zpow_mul,← mul_assoc,norm_div,Complex.norm_natCast,
    div_pow,← sum_div]
  rw [hs]
  simp only [norm_mul,norm_zpow,hx,one_zpow,mul_one]

theorem ft_bound {A : ℝ} (hn : 0<n) (hm : 2*(d.natAbs*(2*n)) < m)
    (hd : d ≠ 0) (hx : ‖x‖ = 1) {f : ℤ → ℂ}
    (hf : (∑ r ∈ side (2*n), ‖f r‖^2) ≤ n*A) :
    (∑ z ∈ grid m, ‖Packet.ft n f (x*z^d)‖^2) ≤ m*A/n := by
  rw [ft_parseval hm hd hx]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp


theorem grid_power (hm : 0<m) {z : ℂ} (hz : z ∈ grid m) (d : ℤ) : z^d ∈ grid m := by
  rw [grid_mem hm,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
    (grid_mem hm).mp hz,one_zpow]

theorem grid_kernel (hm : 0<m) {z : ℂ} (hz : z ∈ grid m)
    (hd : z^d=1) : z ∈ grid (d.natAbs.gcd m) := by
  have h1 : z^d.natAbs = 1 := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases le_or_gt 0 d with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h,zpow_neg,hd,inv_one]
  have h2 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
    (orderOf_dvd_of_pow_eq_one ((grid_mem hm).mp hz))
  apply (grid_mem (Nat.gcd_pos_of_pos_right _ hm)).mpr
  obtain ⟨k,hk⟩ := h2
  rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]

open Classical in
theorem power_fiber (hm : 0<m) (d : ℤ) (x : ℂ) :
    ((grid m).filter fun u : ℂ => u^d=x).card ≤ d.natAbs.gcd m := by
  classical
  let s := (grid m).filter fun u : ℂ => u^d=x
  by_cases h : s.Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    have hv0 := grid_ne hm hv
    have hh : Set.MapsTo (fun u => u/v) s (grid (d.natAbs.gcd m)) := by
      intro u hu
      obtain ⟨hu,hu'⟩ := mem_filter.mp hu
      apply grid_kernel hm
      · rw [grid_mem hm,div_pow,(grid_mem hm).mp hu,(grid_mem hm).mp hv,div_one]
      · rw [div_zpow,hu',← hv',div_self (zpow_ne_zero _ hv0)]
    have hi : Set.InjOn (fun u => u/v) s :=
      fun _ _ _ _ he => mul_right_cancel₀ (inv_ne_zero hv0) he
    exact (card_le_card_of_injOn _ hh hi).trans_eq (grid_card (Nat.gcd_pos_of_pos_right _ hm))
  · change s.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    positivity

theorem power_sum (hm : 0<m) (d : ℤ) (F : ℂ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ u ∈ grid m, F (u^d)) ≤ (d.natAbs.gcd m:ℝ)*(∑ x ∈ grid m, F x) := by
  classical
  have he (u : ℂ) (hu : u ∈ grid m) : F (u^d) =
      ∑ x ∈ grid m, if u^d=x then F x else 0 := by simp [grid_power hm hu d]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (power_fiber hm d x)) (hF x)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingContraction -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube

/-- Sum a pointwise product bound without retaining any phase choices. -/
theorem combine {α : Type} (s : Finset α) (F B C : α → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hB : ∀ z, 0 ≤ B z) (hC : ∀ z, 0 ≤ C z)
    (h : ∀ z ∈ s, (F z)^2 ≤ A*B z*C z) :
    (∑ z ∈ s, F z)^2 ≤ A*(∑ z ∈ s, B z)*(∑ z ∈ s, C z) := by
  have hp : |∑ z ∈ s, F z| ≤ ∑ z ∈ s, Real.sqrt (A*B z) * Real.sqrt (C z) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [← Real.sqrt_mul (mul_nonneg hA (hB z)),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h z hz)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hp 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [Real.sq_sqrt (mul_nonneg hA (hB _)),Real.sq_sqrt (hC _),← mul_sum]

variable {m d e : ℕ}

def orbit (L : ℕ) (f : ℂ → ℝ) (z : ℂ) := ∑ u ∈ grid L, f (u*z)

theorem orbit_total {L : ℕ} (hm : 0<m) (hl : 0<L) (hd : L∣m) (F : ℂ → ℝ) :
    (∑ z ∈ grid m, orbit L F z) = L * ∑ z ∈ grid m, F z := by
  unfold orbit
  rw [sum_comm]
  have h (u : ℂ) (hu : u ∈ grid L) := grid_shift hm (grid_incl hl hm hd hu) F
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,grid_card hl]

theorem orbit_bound (hd : 0<d) (he : 0<e) (A B C : ℂ → ℝ)
    (hb : Invariant d B) (hc : Invariant e C) (z : ℂ) {R : ℝ}
    (ha : orbit (d.lcm e) (fun x => A x ^2) z ≤ (d.lcm e:ℝ)*R) :
    (orbit (d.lcm e) (fun x => A x*B x*C x) z)^2 ≤
      R*orbit (d.lcm e) (fun x => B x ^2) z*orbit (d.lcm e) (fun x => C x ^2) z := by
  have hl := Nat.lcm_pos hd he
  have hb' : Invariant d (fun u => B (u*z)^2) := by
    intro u hu x
    simp only [mul_assoc,hb u hu]
  have hc' : Invariant e (fun u => C (u*z)^2) := by
    intro u hu x
    simp only [mul_assoc,hc u hu]
  have hs := periodic_product hl hd he (Nat.dvd_lcm_left d e) (Nat.dvd_lcm_right d e) hb' hc'
    (fun x _ => sq_nonneg _) (fun x _ => sq_nonneg _)
  have h0 : 0 ≤ R := by
    have hP : (0:ℝ)<d.lcm e := by exact_mod_cast hl
    have h1 : 0 ≤ (d.lcm e:ℝ)*R := le_trans (by unfold orbit; positivity) ha
    exact nonneg_of_mul_nonneg_right h1 hP
  unfold orbit at *
  simp only [mul_assoc]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [mul_pow]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hs h0)

theorem contraction (hm : 0<m) (hd : 0<d) (he : 0<e) (hdm : d∣m) (hem : e∣m)
    (A B C : ℂ → ℝ) (hb : Invariant d B) (hc : Invariant e C) {R : ℝ} (hr : 0 ≤ R)
    (ha : ∀ z ∈ grid m, orbit (d.lcm e) (fun x => A x ^2) z ≤ (d.lcm e:ℝ)*R) :
    (∑ z ∈ grid m, A z * B z * C z)^2 ≤
      R*(∑ z ∈ grid m, B z^2)*(∑ z ∈ grid m,C z^2) := by
  have hl := Nat.lcm_pos hd he
  have hu := Nat.lcm_dvd hdm hem
  have hp := combine (grid m) (orbit (d.lcm e) (fun x => A x*B x*C x))
    (orbit (d.lcm e) (fun x => B x^2)) (orbit (d.lcm e) (fun x => C x^2)) hr
    (fun _ => by unfold orbit; positivity) (fun _ => by unfold orbit; positivity)
    (fun z hz => orbit_bound hd he A B C hb hc z (ha z hz))
  simp only [orbit_total hm hl hu,mul_pow] at hp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (d.lcm e:ℝ)^2 by positivity)
  exact hp.trans_eq (by ring)

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingLocal -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {m : ℕ} {d a b c : ℤ} {ζ : ℂ} {Y : ℝ}

structure Direction (n m : ℕ) (d : ℤ) (Y : ℝ) : Prop where
  nonzero : d ≠ 0
  divides : d.natAbs ∣ m
  width : 2*(d.natAbs*(2*n)) < m
  good : K n^2 ≤ (d.natAbs:ℝ)*Y^30

def Tiny (n : ℕ) (Y : ℝ) (f : ℤ → ℂ) (m : ℕ) :=
  ∀ x : ℂ, ‖x‖ = 1 → Packet.energy n f m x ≤ (Y^1000)⁻¹

def Budget (n : ℕ) (Y : ℝ) (g : ℤ → ℂ) :=
  (∑ r ∈ side (2*n), ‖g r‖^2) ≤ n*Y^40

def mag (n : ℕ) (d : ℤ) (f : ℤ → ℂ) (x z : ℂ) :=
  ‖Packet.ft n f (x*z^d)‖

theorem mag_inv (n : ℕ) (hd : d ≠ 0) (f : ℤ → ℂ) (x : ℂ) :
    Invariant d.natAbs (mag n d f x) := by
  intro u hu z
  have hp := Int.natAbs_pos.mpr hd
  have he : u^d = 1 := by
    have h : u^(d.natAbs:ℤ) = 1 := by rw [zpow_natCast,(grid_mem hp).mp hu]
    by_cases h' : 0 ≤ d
    · rwa [Int.natCast_natAbs,abs_of_nonneg h'] at h
    · rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h')] at h
      rw [← neg_neg d,zpow_neg,h,inv_one]
  rw [mag,mag,mul_zpow,he,one_mul]

theorem mag_packet {f : ℤ → ℂ} {u v : ℕ} (hu : 0<u) (hv : 0<v) (d : ℤ)
    (hg : d.natAbs.gcd (u*v) ≤ 4)
    (hf : Tiny n Y f (u*v)) {x z : ℂ} (hx : ‖x‖=1) (hz : ‖z‖=1) :
    orbit (u.lcm v) (fun t => mag n d f x t ^2) z ≤
      (u.lcm v:ℝ)*(4*(Y^1000)⁻¹/(u.lcm v:ℝ)) := by
  have hl := Nat.lcm_pos hu hv
  have hp := Nat.mul_pos hu hv
  have hm := grid_incl hl hp (Nat.lcm_dvd (dvd_mul_right u v) (dvd_mul_left v u))
  let F (t : ℂ) := ‖Packet.ft n f ((x*z^d)*t)‖^2
  have he (t : ℂ) : mag n d f x (t*z) ^2 = F (t^d) := by
    unfold mag F
    rw [mul_zpow,mul_comm (t^d),mul_assoc]
  simp only [orbit,he]
  refine (sum_le_sum_of_subset_of_nonneg hm (fun t _ _ => sq_nonneg _)).trans ?_
  have hg' : (d.natAbs.gcd (u*v):ℝ) ≤ 4 := by exact_mod_cast hg
  have hx' : ‖x*z^d‖ = 1 := by rw [norm_mul,norm_zpow,hx,hz,one_zpow,one_mul]
  rw [mul_div_cancel₀ _ (by positivity : (u.lcm v:ℝ)≠0)]
  exact (power_sum hp d F (fun _ => sq_nonneg _)).trans
    (mul_le_mul hg' (hf _ hx') (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

theorem joint_lower (hy : 4 ≤ Y)
    (hb : Direction n m b Y) (hc : Direction n m c Y)
    (hg : b.natAbs.gcd c.natAbs ≤ 2) :
    (K n^2)^2 ≤ (b.natAbs.lcm c.natAbs:ℝ)*Y^61 := by
  have hy' : 0<Y := by linarith
  have he : (b.natAbs:ℝ)*c.natAbs =
      (b.natAbs.lcm c.natAbs:ℝ)*(b.natAbs.gcd c.natAbs:ℝ) := by
    exact_mod_cast (Nat.lcm_mul_gcd _ _).symm
  have hg' : (b.natAbs.gcd c.natAbs:ℝ) ≤ Y :=
    (show (b.natAbs.gcd c.natAbs:ℝ) ≤ 2 by exact_mod_cast hg).trans (by linarith)
  rw [sq (K n^2)]
  refine (mul_le_mul hb.good hc.good (sq_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,he]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)

theorem cost {P J : ℝ} (hn : 0<n) (hy : 4 ≤ Y)
    (hp : 0<P) (hj : 0<J) (hl : P^2 ≤ J*Y^61) :
    4*(Y^1000)⁻¹/J*((m:ℝ)*Y^40/n)*((m:ℝ)*Y^40/n) ≤
      ((m:ℝ)/(P*n*Y^100))^2 := by
  have hy0 : 0<Y := by linarith
  have hy1 : 1 ≤ Y := by linarith
  have h2 : 4*P^2 ≤ J*Y^720 := by
    calc
      _ ≤ Y*(J*Y^61) := mul_le_mul hy hl (sq_nonneg _) hy0.le
      _ = J*Y^62 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy1 (by decide : 62≤(720:ℕ))) hj.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (m:ℝ))]

theorem magnitude_bound (hn : 0<n) (hy : 4 ≤ Y)
    (hb : Direction n m b Y) (hc : Direction n m c Y)
    (hbc : b.natAbs.gcd c.natAbs ≤ 2)
    (ha : a.natAbs.gcd (b.natAbs*c.natAbs) ≤ 4)
    {f g k : ℤ → ℂ} (hf : Tiny n Y f (b.natAbs*c.natAbs))
    (hg : Budget n Y g) (hk : Budget n Y k)
    {x y z : ℂ} (hx : ‖x‖=1) (hy' : ‖y‖=1) (hz : ‖z‖=1) :
    (∑ u ∈ grid m, mag n a f x u * mag n b g y u * mag n c k z u) ≤
      (m:ℝ)/(K n^2*n*Y^100) := by
  have hy0 : 0 < Y := by linarith
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hb.width
  have h1 := Int.natAbs_pos.mpr hb.nonzero
  have h2 := Int.natAbs_pos.mpr hc.nonzero
  have h3 := Nat.lcm_pos h1 h2
  let R := 4*(Y^1000)⁻¹/(b.natAbs.lcm c.natAbs:ℝ)
  have hr : 0 ≤ R := by unfold R; positivity
  have ht := contraction hm h1 h2 hb.divides hc.divides
    (mag n a f x) (mag n b g y) (mag n c k z)
    (mag_inv _ hb.nonzero g y) (mag_inv _ hc.nonzero k z) hr
    (fun u hu => mag_packet h1 h2 a ha hf hx (grid_unit hm hu))
  apply le_of_sq_le_sq _ (by unfold K; positivity)
  refine ht.trans (le_trans ?_ (cost hn hy (by unfold K; positivity)
    (by positivity) (joint_lower hy hb hc hbc)))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (ft_bound hn hb.width hb.nonzero hy' hg) hr)
    (ft_bound hn hc.width hc.nonzero hz hk) (by positivity) (by positivity)

def triple (n m : ℕ) (a b c : ℤ) (f g k : ℤ → ℂ) (x y z : ℂ) :=
  ∑ u ∈ grid m, Packet.ft n f (x*u^a) * Packet.ft n g (y*u^b) * Packet.ft n k (z*u^c)

theorem triple_bound (hn : 0<n) (hy : 4 ≤ Y)
    (hb : Direction n m b Y) (hc : Direction n m c Y)
    (hbc : b.natAbs.gcd c.natAbs ≤ 2)
    (ha : a.natAbs.gcd (b.natAbs*c.natAbs) ≤ 4)
    {f g k : ℤ → ℂ} (hf : Tiny n Y f (b.natAbs*c.natAbs))
    (hg : Budget n Y g) (hk : Budget n Y k)
    {x y z : ℂ} (hx : ‖x‖=1) (hy' : ‖y‖=1) (hz : ‖z‖=1) :
    ‖triple n m a b c f g k x y z‖ ≤ (m:ℝ)/(K n^2*n*Y^100) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact magnitude_bound hn hy hb hc hbc ha hf hg hk hx hy' hz



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingPlane -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube

variable {m : ℕ} {a b c : ℤ}

def Short (n m : ℕ) (a b c : ℤ) : Prop :=
  ∀ i ∈ side (2*n), ∀ j ∈ side (2*n), ∀ k ∈ side (2*n), |a*i+b*j+c*k| < (m:ℤ)

def plane (n : ℕ) (a b c : ℤ) (f g h : ℤ → ℂ) (x y z : ℂ) :=
  ∑ i ∈ side (2*n), ∑ j ∈ side (2*n), ∑ k ∈ side (2*n),
    if a*i+b*j+c*k=0 then f i*x^i * (g j*y^j) * (h k*z^k) else 0

theorem short_ortho (hm : 0<m) {r : ℤ} (hr : |r| < (m:ℤ)) :
    ∑ z ∈ grid m, z^r = if r=0 then (m:ℂ) else 0 := by
  rw [grid_ortho hm]
  by_cases he : r=0
  · simp [he]
  · have h : ¬(m:ℤ) ∣ r :=
      fun hd => hr.not_ge (Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr hd))
    simp [h,he]

theorem ft_rewrite (hn : 0<n) (f : ℤ → ℂ) (x u : ℂ) (d : ℤ) :
    (n:ℂ)*Packet.ft n f (x*u^d) = ∑ i ∈ side (2*n), (f i*x^i)*u^(d*i) := by
  rw [Packet.ft,mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℂ)≠0)]
  simp only [mul_zpow,zpow_mul,mul_assoc]

theorem triple_rewrite {u : ℂ} (hn : 0<n) (hu : u≠(0:ℂ))
    (f g h : ℤ → ℂ) (x y z : ℂ) :
    (n:ℂ)^3*(Packet.ft n f (x*u^a)*Packet.ft n g (y*u^b)*Packet.ft n h (z*u^c)) =
      ∑ i ∈ side (2*n), ∑ j ∈ side (2*n), ∑ k ∈ side (2*n),
        (f i*x^i * (g j*y^j) * (h k*z^k))*u^(a*i+b*j+c*k) := by
  have he (A B C : ℂ) : (n:ℂ)^3*(A*B*C) = ((n:ℂ)*A)*((n:ℂ)*B)*((n:ℂ)*C) := by ring
  rw [he,ft_rewrite hn,ft_rewrite hn,ft_rewrite hn]
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [zpow_add₀ hu,zpow_add₀ hu]
  ring

theorem plane_identity (hn : 0<n) (hm : 0<m) (hshort : Short n m a b c)
    (f g h : ℤ → ℂ) (x y z : ℂ) :
    (n:ℂ)^3*triple n m a b c f g h x y z = (m:ℂ)*plane n a b c f g h x y z := by
  rw [triple,mul_sum]
  rw [sum_congr rfl (fun u hu => triple_rewrite (a:=a) (b:=b) (c:=c) hn
    (grid_ne hm hu) f g h x y z)]
  unfold plane
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← mul_sum,short_ortho hm (hshort i hi j hj k hk)]
  split <;> ring

def Contract (n m : ℕ) (a b c : ℤ) (f g h : ℤ → ℂ) (Y : ℝ) :=
  ∀ x y z : ℂ, ‖x‖=1 → ‖y‖=1 → ‖z‖=1 →
    ‖triple n m a b c f g h x y z‖ ≤ (m:ℝ)/(K n^2*n*Y^100)

variable {f g h : ℤ → ℂ} {Y : ℝ}

theorem Contract.swap (ht : Contract n m a b c f g h Y) : Contract n m b a c g f h Y := by
  intro x y z hx hy hz
  have he : triple n m b a c g f h x y z = triple n m a b c f g h y x z := by
    unfold triple
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact ht y x z hy hx hz

theorem Contract.cycle (ht : Contract n m a b c f g h Y) : Contract n m b c a g h f Y := by
  intro x y z hx hy hz
  have he : triple n m b c a g h f x y z = triple n m a b c f g h z x y := by
    unfold triple
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact ht z x y hz hx hy

theorem plane_bound (hn : 0<n) (hm : 0<m) (hshort : Short n m a b c)
    (ht : Contract n m a b c f g h Y) {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    ‖plane n a b c f g h x y z‖ ≤ radius n^2 / Y^100 := by
  have he := congrArg norm (plane_identity hn hm hshort f g h x y z)
  simp only [norm_mul,norm_pow,Complex.norm_natCast] at he
  have hp : 0 < K n := by unfold K; positivity
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<m)
  rw [← he]
  refine (mul_le_mul_of_nonneg_left (ht x y z hx hy hz) (by positivity)).trans_eq ?_
  have h2 : radius n = (n:ℝ)/K n := (eq_div_iff hp.ne').mpr (by rw [mul_comm,scale_product n hn])
  rw [h2]
  field_simp


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingLattice -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z l : Pair}

abbrev Coords := ℤ × ℤ × ℤ

def coord (z l : Pair) : Coords := ((label z l).x,(label z l).y,(label z l).u)
def back₁ (z : Pair) (i j : ℤ) := z.1*i-z.2*j
def back₂ (z : Pair) (i j : ℤ) := z.2*i+z.1*j
def align (z : Pair) (i j : ℤ) := D z*i+R z*j
def fits (z : Pair) (i j k : ℤ) :=
  (modulus z:ℤ) ∣ back₁ z i j ∧ (modulus z:ℤ) ∣ back₂ z i j ∧
    R z*i + (-D z)*j + (-E z)*k = 0

theorem back_first (z l : Pair) :
    back₁ z (label z l).x (label z l).y = (modulus z:ℤ)*l.1 := by
  simp only [back₁,modulus_int,label,Label.x,Label.y]
  ring

theorem back_second (z l : Pair) :
    back₂ z (label z l).x (label z l).y = (modulus z:ℤ)*l.2 := by
  simp only [back₂,modulus_int,label,Label.x,Label.y]
  ring

theorem align_formula (z l : Pair) :
    align z (label z l).x (label z l).y = (modulus z:ℤ)*(label z l).v := by
  simp only [align,D,R,modulus_int,label,Label.x,Label.y,Label.v]
  ring

theorem fits_coord (z l : Pair) : fits z (label z l).x (label z l).y (label z l).u := by
  refine ⟨⟨_,back_first z l⟩,⟨_,back_second z l⟩,?_⟩
  simp only [label,Label.x,Label.y,Label.u,D,E,R]
  ring

theorem coord_injective (hz : z ∈ slopes n) : Function.Injective (coord z) := by
  intro l l' he
  have hx : (label z l).x = (label z l').x := congrArg Prod.fst he
  have hy : (label z l).y = (label z l').y := congrArg (fun q : Coords => q.2.1) he
  have h0 : (modulus z:ℤ) ≠ 0 := by exact_mod_cast (slope_bounds hz).1.ne'
  apply Prod.ext
  · exact mul_left_cancel₀ h0 (by rw [← back_first,← back_first,hx,hy])
  · exact mul_left_cancel₀ h0 (by rw [← back_second,← back_second,hx,hy])

theorem coords_of_fits (hz : z ∈ slopes n) {i j k : ℤ} (h : fits z i j k) :
    ∃ l : Pair, coord z l = (i,j,k) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,h⟩ := h
  have h0 : (modulus z:ℤ) ≠ 0 := by exact_mod_cast (slope_bounds hz).1.ne'
  simp only [back₁,back₂] at hu hv
  rw [modulus_int] at h0 hu hv
  have hx : (label z (u,v)).x=i := by
    apply mul_left_cancel₀ h0
    simp only [label,Label.x]
    linear_combination -z.1 * hu - z.2 * hv
  have hy : (label z (u,v)).y=j := by
    apply mul_left_cancel₀ h0
    simp only [label,Label.y]
    linear_combination z.2 * hu - z.1 * hv
  have he : E z ≠ 0 := by unfold E; exact h0
  have ht := (fits_coord z (u,v)).2.2
  rw [hx,hy] at ht
  have hk : (label z (u,v)).u=k := by
    apply mul_left_cancel₀ he
    linarith only [h,ht]
  exact ⟨(u,v),by rw [coord,hx,hy,hk]⟩

theorem mem_real_side {r : ℝ} {x : ℤ} : x ∈ side ⌊r⌋₊ ↔ x.natAbs ≤ ⌊r⌋₊ :=
  mem_Icc.trans (by omega)

theorem in_side {r : ℝ} {x : ℤ} (hx : |(x:ℝ)|≤r) : x ∈ side ⌊r⌋₊ := by
  apply mem_real_side.mpr
  apply Nat.le_floor
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact hx

theorem lift_size (hn : 0<n) (hz : z ∈ slopes n)
    (hx : (label z l).x ∈ side (2*n)) (hy : (label z l).y ∈ side (2*n)) :
    l ∈ box ⌊3*radius n⌋₊ := by
  have hi (x : ℤ) (h : x ∈ side (2*n)) : (x:ℝ)^2 ≤ (2*(n:ℝ))^2 := by
    have h1 : |(x:ℝ)| ≤ 2*n := by exact_mod_cast abs_le.mpr (mem_Icc.mp h)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 _
  have hlo := (slope_bounds hz).2.1
  rw [modulus_real] at hlo
  have hnorm : lengthSq l ≤ (3*radius n)^2 := by
    apply le_of_mul_le_mul_left _ (by unfold K; positivity : 0 < K n^2)
    rw [show K n^2 * (3*radius n)^2 = 9*(K n*radius n)^2 by ring,scale_product n hn]
    linarith only [image_norm z l,hi _ hx,hi _ hy,
      mul_le_mul_of_nonneg_right hlo (show 0 ≤ lengthSq l by unfold lengthSq; positivity),
      sq_nonneg (n:ℝ)]
  refine mem_product.mpr ⟨in_side ?_,in_side ?_⟩
  · apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hnorm
  · apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hnorm

variable {f g h : ℤ → ℂ} {v W : ℂ}

def zone (n : ℕ) := box ⌊10*radius n⌋₊

def slots (n : ℕ) := side (2*n) ×ˢ side (2*n) ×ˢ side (2*n)

def onLift (z : Pair) (f g h : ℤ → ℂ) (v : ℂ) (l : Pair) :=
  f (label z l).x * g (label z l).y * h (label z l).u * v^(label z l).v

def mixed (n : ℕ) (z : Pair) (f g h : ℤ → ℂ) (v : ℂ) :=
  ∑ l ∈ zone n, onLift z f g h v l

open Classical in
def entry (z : Pair) (f g h : ℤ → ℂ) (W : ℂ) (q : Coords) :=
  if fits z q.1 q.2.1 q.2.2 then f q.1 * g q.2.1 * h q.2.2 * W^(align z q.1 q.2.1) else 0

theorem entry_coord (z : Pair) (f g h : ℤ → ℂ) (hw : W^(modulus z)=v) (l : Pair) :
    entry z f g h W (coord z l) = onLift z f g h v l := by
  rw [entry,coord,ite_eq_left (fits_coord z l),align_formula,zpow_mul,zpow_natCast,hw]
  rfl

theorem zone_contains {l : Pair} (h : l ∈ box ⌊3*radius n⌋₊) : l ∈ zone n := by
  have hs : side ⌊3*radius n⌋₊ ⊆ side ⌊10*radius n⌋₊ := by
    intro x hx
    rw [mem_real_side] at hx ⊢
    exact hx.trans (Nat.floor_mono (by linarith [show 0≤radius n by unfold radius; positivity]))
  exact product_subset_product hs hs h

theorem mixed_reindex (hn : 0<n) (hz : z ∈ slopes n)
    (hf : Recovery.Supported (2*n) f) (hg : Recovery.Supported (2*n) g)
    (hh : Recovery.Supported (2*n) h) (hw : W^(modulus z)=v) :
    mixed n z f g h v = ∑ q ∈ slots n, entry z f g h W q := by
  unfold mixed
  refine sum_bij_ne_zero (fun l _ _ => coord z l) ?_
    (fun _ _ _ _ _ _ he => coord_injective hz he) ?_
    (fun l _ _ => (entry_coord z f g h hw l).symm)
  · intro l _ hne
    refine mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩
    · change (label z l).x ∈ side (2*n)
      by_contra h'
      simp [onLift,hf _ h'] at hne
    · change (label z l).y ∈ side (2*n)
      by_contra h'
      simp [onLift,hg _ h'] at hne
    · change (label z l).u ∈ side (2*n)
      by_contra h'
      simp [onLift,hh _ h'] at hne
  · rintro ⟨i,j,k⟩ hijk hne
    have hs : fits z i j k := by
      by_contra h'
      simp [entry,h'] at hne
    obtain ⟨l,he⟩ := coords_of_fits hz hs
    rw [← he] at hijk hne
    rw [entry_coord _ _ _ _ hw] at hne
    exact ⟨l,zone_contains (lift_size hn hz (mem_product.mp hijk).1
      (mem_product.mp (mem_product.mp hijk).2).1),hne,he⟩



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingWindow -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

def strip (n : ℕ) := Ico (0:ℤ) n
def band (n : ℕ) (x : ℤ) := (strip n).filter fun r => x+r ∈ strip (2*n)
def mask (n : ℕ) (x : ℤ) := ((band n x).card:ℝ)/n

theorem strip_card (n : ℕ) : (strip n).card = n := by
  rw [strip,Int.card_Ico]
  omega

theorem band_card (n : ℕ) (x : ℤ) :
    (band n x).card = (min (n:ℤ) (2*n-x)-max 0 (-x)).toNat := by
  have he : band n x = Ico (max 0 (-x)) (min (n:ℤ) (2*n-x)) := by
    ext r
    simp only [band,strip,mem_filter,mem_Ico]
    omega
  rw [he,Int.card_Ico]

theorem mask_one (hn : 0<n) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ (n:ℤ)) :
    mask n x = 1 := by
  have he : (band n x).card = n := by rw [band_card]; omega
  rw [mask,he,div_self (by positivity)]

theorem mask_zero {x : ℤ} (hx : x ∉ side (2*n)) : mask n x = 0 := by
  have he : (band n x).card = 0 := by
    rw [band_card]
    simp only [side,mem_Icc] at hx
    omega
  rw [mask,he,Nat.cast_zero,zero_div]

theorem mask_nonneg (n : ℕ) (x : ℤ) : 0 ≤ mask n x := by unfold mask; positivity

theorem mask_le (n : ℕ) (x : ℤ) : mask n x ≤ 1 := by
  rcases n.eq_zero_or_pos with he|hn
  · simp [mask,he]
  rw [mask,div_le_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq (strip_card _))

theorem mask_lip (n : ℕ) (x y : ℤ) :
    |mask n x-mask n y| ≤ |((x-y:ℤ):ℝ)|/(n:ℝ) := by
  have ht : |((band n x).card:ℤ)-(band n y).card| ≤ |x-y| := by
    rw [band_card,band_card]
    have h1 := le_abs_self (x-y)
    have h2 := neg_le_abs (x-y)
    apply abs_le.mpr
    omega
  rw [mask,mask,← sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (Nat.cast_nonneg _)

theorem mask_sum {M : Type} [AddCommGroup M] (n : ℕ) (F : ℤ → M) :
    (∑ x ∈ side (2*n), (band n x).card • F x) =
      ∑ t ∈ strip n, ∑ y ∈ strip (2*n), F (y-t) := by
  have he (x : ℤ) : (band n x).card • F x =
      ∑ t ∈ strip n, if x+t ∈ strip (2*n) then F x else 0 := by
    rw [← sum_filter,sum_const]; rfl
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_filter]
  have hi : Set.InjOn (fun x => x+t) ((side (2*n)).filter fun x => x+t ∈ strip (2*n)) :=
    fun _ _ _ _ h => add_right_cancel h
  have he' : ((side (2*n)).filter fun x => x+t ∈ strip (2*n)).image (fun x => x+t) =
      strip (2*n) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      refine mem_image.mpr ⟨y-t,mem_filter.mpr ⟨?_,by rwa [sub_add_cancel]⟩,sub_add_cancel _ _⟩
      simp only [strip,side,mem_Icc,mem_Ico] at ht hy ⊢
      omega
  conv_rhs => rw [← he',sum_image hi]
  simp only [add_sub_cancel_right]

def window (n : ℕ) (z : ℂ) := ∑ x ∈ side (2*n), (mask n x:ℂ)*z^x

theorem window_split (hn : 0<n) {z : ℂ} (hz : z≠0) :
    window n z = ((∑ t ∈ strip n,z^(-t)) * (∑ y ∈ strip (2*n),z^y))/n := by
  rw [eq_div_iff (by exact_mod_cast hn.ne' : (n:ℂ)≠0),window,sum_mul]
  have he (x : ℤ) : (mask n x:ℂ)*z^x*n = (band n x).card • z^x := by
    rw [nsmul_eq_mul,mask,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  simp_rw [he]
  rw [mask_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [sub_eq_add_neg,zpow_add₀ hz,mul_comm]

variable {m : ℕ} {x : ℂ}

theorem strip_energy {L : ℕ} (d : ℤ) (hd : |d|=1) (hm : 2*L < m) (hx : ‖x‖ = 1) :
    (∑ z ∈ grid m, ‖∑ t ∈ strip L, (x*z)^(d*t)‖^2) = (m:ℝ)*L := by
  have h (t : ℤ) (ht : t ∈ strip L) : d*t ∈ side L := by
    have hi := mem_Ico.mp ht
    refine mem_Icc.mpr (abs_le.mp ?_)
    rw [abs_mul,hd,one_mul,abs_of_nonneg hi.1]
    exact hi.2.le
  have hd' : d≠0 := by rintro rfl; norm_num at hd
  simp only [mul_zpow]
  rw [spectral_sum _ _ _ hm h (fun _ _ _ _ he => mul_left_cancel₀ hd' he)]
  simp [norm_zpow,hx,strip_card]

theorem window_budget (hn : 0<n) (hm : 4*n<m) (hx : ‖x‖=1) :
    (∑ z ∈ grid m, ‖window n (x*z)‖) ≤ 2*m := by
  have h0 : 0<m := by omega
  have hx0 : x≠0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  let A (z : ℂ) := ‖∑ t ∈ strip n, (x*z)^(-t)‖
  let B (z : ℂ) := ‖∑ t ∈ strip (2*n), (x*z)^t‖
  have hA : (∑ z ∈ grid m, A z^2) = (m:ℝ)*n := by
    simpa only [A,neg_one_mul] using strip_energy (-1) (by norm_num) (by omega : 2*n<m) hx
  have hB : (∑ z ∈ grid m, B z^2) = (m:ℝ)*(2*n) := by
    simpa only [B,one_mul,Nat.cast_mul,Nat.cast_ofNat] using
      strip_energy 1 (by norm_num) (by omega : 2*(2*n)<m) hx
  have he (z : ℂ) (hz : z ∈ grid m) : ‖window n (x*z)‖ = A z*B z/n := by
    rw [window_split hn (mul_ne_zero hx0 (grid_ne h0 hz)),norm_div,norm_mul,
      Complex.norm_natCast]
  rw [sum_congr rfl he,← sum_div,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [hA,hB]
  nlinarith only [sq_nonneg ((m:ℝ)*n)]



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingGeometry -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z l t : Pair}

theorem radius_one (hn : 0<n) : 1 ≤ radius n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem real_side {r : ℝ} (hr : 0≤r) {a : ℤ} (ha : a ∈ side ⌊r⌋₊) :
    |(a:ℝ)| ≤ r := by
  have h := (Nat.cast_le.mpr (mem_real_side.mp ha) : (a.natAbs:ℝ) ≤ (⌊r⌋₊:ℝ))
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at h
  exact h.trans (Nat.floor_le hr)

theorem box_estimate {r : ℝ} (hr : 0 ≤ r) : ((box ⌊r⌋₊).card:ℝ) ≤ (2*r+1)^2 := by
  rw [box,card_product,side_card,Nat.cast_mul,← sq]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith only [Nat.floor_le hr]

theorem zone_estimate (hn : 0<n) : ((zone n).card:ℝ) ≤ 500*radius n^2 := by
  have hp := radius_one hn
  refine (box_estimate (by linarith : 0 ≤ 10*radius n)).trans ?_
  nlinarith only [hp,sq_nonneg (radius n-1)]

theorem small_zone (hn : 0<n) (hl : l ∈ box ⌊3*radius n⌋₊) (ht : t ∈ box 1) :
    l-t ∈ zone n := by
  have hp := radius_one hn
  have hi (x y : ℤ) (hx : x ∈ side ⌊3*radius n⌋₊) (hy : y ∈ side 1) :
      x-y ∈ side ⌊10*radius n⌋₊ := by
    apply in_side
    rw [Int.cast_sub]
    have h : |(y:ℝ)| ≤ 1 := by exact_mod_cast abs_le.mpr (mem_Icc.mp hy)
    exact (abs_sub _ _).trans (by linarith only [hp,h,real_side (by linarith) hx])
  exact mem_product.mpr ⟨hi _ _ (mem_product.mp hl).1 (mem_product.mp ht).1,
    hi _ _ (mem_product.mp hl).2 (mem_product.mp ht).2⟩

theorem x_add (z l t : Pair) : (label z (l+t)).x = (label z l).x+(label z t).x := by
  simp only [label,Label.x,Prod.fst_add,Prod.snd_add]; ring
theorem y_add (z l t : Pair) : (label z (l+t)).y = (label z l).y+(label z t).y := by
  simp only [label,Label.y,Prod.fst_add,Prod.snd_add]; ring
theorem u_add (z l t : Pair) : (label z (l+t)).u = (label z l).u+(label z t).u := by
  simp only [label,Label.u,Prod.fst_add,Prod.snd_add]; ring
theorem v_add (z l t : Pair) : (label z (l+t)).v = (label z l).v+(label z t).v := by
  simp only [label,Label.v,Prod.fst_add,Prod.snd_add]; ring

theorem increment (hz : z ∈ slopes n) (ht : t ∈ box 1) :
    |((label z t).x:ℝ)| ≤ 4*K n ∧ |((label z t).y:ℝ)| ≤ 4*K n ∧
    |((label z t).u:ℝ)| ≤ 4*K n := by
  obtain ⟨hk,hj⟩ := slope_sides hz
  have h (a x : ℤ) (ha : |(a:ℝ)| ≤ 2*K n) (hx : x ∈ side 1) :
      |(a:ℝ)*x| ≤ 2*K n := by
    rw [abs_mul]
    have h1 : |(x:ℝ)| ≤ 1 := by exact_mod_cast abs_le.mpr (mem_Icc.mp hx)
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans ha
  obtain ⟨hu,hv⟩ := mem_product.mp ht
  simp only [label,Label.x,Label.y,Label.u,Int.cast_add,Int.cast_mul,Int.cast_sub]
  refine ⟨(abs_add_le _ _).trans ?_,(abs_sub _ _).trans ?_,(abs_sub _ _).trans ?_⟩
  · linarith only [h _ _ hk hu,h _ _ hj hv]
  · linarith only [h _ _ hk hv,h _ _ hj hu]
  · linarith only [h _ _ hk hu,h _ _ hj hv]

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingMove -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z : Pair} {i : ℕ}

abbrev Draw := ℕ × ℕ
def stepCount (n : ℕ) := ⌊radius n/K n⌋₊
def draws (n : ℕ) := range (100*n) ×ˢ range (stepCount n)
def signed (n i : ℕ) : ℤ := if i < 50*n then (i:ℤ) else (i:ℤ)-100*n

theorem signed_bounds (hi : i ∈ range (100*n)) :
    -(50:ℤ)*n ≤ signed n i ∧ signed n i < 50*(n:ℤ) := by
  have h := mem_range.mp hi
  rw [signed]
  split <;> omega

theorem residue_signed (hi : i ∈ range (100*n)) : residue n (signed n i) = i := by
  have h := mem_range.mp hi
  rw [residue,signed]
  split_ifs <;> omega

theorem step_bounds (hn : 0<n) :
    0 < stepCount n ∧ (stepCount n:ℝ)*K n^2 ≤ n ∧
    radius n^2 ≤ 2*(n:ℝ)*stepCount n := by
  have hk : 0<K n := by unfold K; positivity
  have hρ : K n ≤ radius n :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have h1 : 1 ≤ radius n / K n := (one_le_div hk).mpr hρ
  have hp : 1 ≤ stepCount n := Nat.le_floor (by simpa using h1)
  have h2 : (stepCount n:ℝ)*K n ≤ radius n :=
    (le_div_iff₀ hk).mp (Nat.floor_le (by positivity))
  have h3 : radius n < ((stepCount n:ℝ)+1)*K n :=
    (div_lt_iff₀ hk).mp (Nat.lt_floor_add_one _)
  have h4 : radius n ≤ 2*stepCount n*K n := by
    have ht : (1:ℝ) ≤ stepCount n := by exact_mod_cast hp
    linarith only [h3,mul_le_mul_of_nonneg_right ht hk.le]
  refine ⟨hp,?_,?_⟩
  · rw [← scale_product n hn]
    linarith only [mul_le_mul_of_nonneg_right h2 hk.le]
  · rw [← scale_product n hn]
    linarith only [mul_le_mul_of_nonneg_right h4 (hk.le.trans hρ)]

theorem draw_card (hn : 0<n) : radius n^2 ≤ ((draws n).card:ℝ) := by
  rw [draws,card_product,card_range,card_range,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [(step_bounds hn).2.2,sq_nonneg (radius n)]

def base (z : Pair) (s : ℤ) : Pair :=
  (s*Int.gcdB z.1 z.2,s*Int.gcdA z.1 z.2)

def offset (z : Pair) (s : ℤ) (j : ℕ) :=
  (j:ℤ) - ((label z (base z s)).u / E z)

def along (z : Pair) (h : ℤ) : Pair := (z.1*h,-z.2*h)

def pick (n : ℕ) (z : Pair) (d : Draw) :=
  base z (signed n d.1)+along z (offset z (signed n d.1) d.2)

theorem pick_v (hz : z ∈ slopes n) (d : Draw) :
    (label z (pick n z d)).v = signed n d.1 := by
  classical
  have hg := Int.gcd_eq_gcd_ab z.1 z.2
  rw [(mem_filter.mp hz).2.2.1,Nat.cast_one] at hg
  rw [pick,v_add]
  simp only [label,Label.v,base,along]
  linear_combination -signed n d.1 * hg

theorem pick_u (n : ℕ) (z : Pair) (d : Draw) :
    (label z (pick n z d)).u =
      (label z (base z (signed n d.1))).u % E z + E z * d.2 := by
  have he (h : ℤ) : (label z (along z h)).u = E z*h := by
    simp only [label,Label.u,along,E]
    ring
  rw [pick,u_add,he,offset]
  linarith only [Int.emod_add_mul_ediv (label z (base z (signed n d.1))).u (E z)]

theorem pick_inj (hz : z ∈ slopes n) : Set.InjOn (pick n z) (draws n) := by
  intro d hd d' hd' he
  have ht := pick_v hz d
  rw [he,pick_v hz d'] at ht
  have h1 := residue_signed (mem_product.mp hd).1
  rw [← ht,residue_signed (mem_product.mp hd').1] at h1
  have hu := pick_u n z d
  rw [he,pick_u,← h1] at hu
  have h0 : E z≠0 := by
    rw [E,← modulus_int]
    exact_mod_cast (slope_bounds hz).1.ne'
  have h2 := mul_left_cancel₀ h0 (add_left_cancel hu)
  exact Prod.ext h1.symm (by exact_mod_cast h2.symm)

theorem pick_size (hn : 0<n) (hz : z ∈ slopes n) {d : Draw} (hd : d ∈ draws n) :
    pick n z d ∈ box ⌊60*radius n⌋₊ := by
  let l := pick n z d
  have ha : (0:ℤ)<E z := by rw [E,← modulus_int]; exact_mod_cast (slope_bounds hz).1
  have hu : |((label z l).u:ℝ)| ≤ 4*n := by
    have he : 0 ≤ (label z l).u ∧ (label z l).u ≤ E z*stepCount n := by
      unfold l
      rw [pick_u]
      have h0 := Int.emod_nonneg (label z (base z (signed n d.1))).u ha.ne'
      have h1 := Int.emod_lt_of_pos (label z (base z (signed n d.1))).u ha
      have hd' := mem_range.mp (mem_product.mp hd).2
      constructor
      · exact add_nonneg h0 (by positivity)
      · have h2 : (d.2:ℤ)+1 ≤ stepCount n := by omega
        linarith only [h1,mul_le_mul_of_nonneg_left h2 ha.le]
    rw [abs_of_nonneg (by exact_mod_cast he.1 : (0:ℝ) ≤ (label z l).u)]
    have he' : ((label z l).u:ℝ) ≤ (modulus z:ℝ)*stepCount n := by
      have h := he.2
      rw [E,← modulus_int] at h
      exact_mod_cast h
    linarith only [he',(step_bounds hn).2.1,
      mul_le_mul_of_nonneg_right (slope_bounds hz).2.2.le
      (Nat.cast_nonneg (stepCount n) : (0:ℝ) ≤ stepCount n)]
  have hv : |((label z l).v:ℝ)| ≤ 50*n := by
    unfold l
    rw [pick_v hz]
    have h := signed_bounds (mem_product.mp hd).1
    exact_mod_cast (show |signed n d.1| ≤ 50*(n:ℤ) from abs_le.mpr (by omega))
  have hs : ((label z l).u:ℝ)^2 + ((label z l).v:ℝ)^2 = lengthSq z * lengthSq l := by
    simp only [label,Label.u,Label.v,lengthSq]
    push_cast; ring
  have h0 := (slope_bounds hz).2.1
  rw [modulus_real] at h0
  have hl : lengthSq l ≤ (60*radius n)^2 := by
    apply le_of_mul_le_mul_left _ (by unfold K; positivity : 0<K n^2)
    rw [show K n^2*(60*radius n)^2 = 3600*(K n*radius n)^2 by ring,scale_product n hn]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at h1 h2
    linarith only [hs,h1,h2,sq_nonneg (n:ℝ),
      mul_le_mul_of_nonneg_right h0 (show 0 ≤ lengthSq l by unfold lengthSq; positivity)]
  refine mem_product.mpr ⟨in_side ?_,in_side ?_⟩
  · apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hl
  · apply le_of_sq_le_sq _ (by unfold radius; positivity)
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hl


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingPure -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {z l t : Pair}

def weight (n : ℕ) (z l : Pair) :=
  mask n (label z l).x * mask n (label z l).y * mask n (label z l).u

theorem weight_support (hn : 0<n) (hz : z ∈ slopes n) (h : weight n z l ≠ 0) :
    l ∈ box ⌊3*radius n⌋₊ := by
  apply lift_size hn hz
  · by_contra ht
    simp [weight,mask_zero ht] at h
  · by_contra ht
    simp [weight,mask_zero ht] at h

theorem diff_lemma {x x' y y' A B : ℝ}
    (hx : |x|≤1) (hy : |y'|≤1) (ha : |x-x'|≤A) (hb : |y-y'|≤B) :
    |x*y-x'*y'| ≤ A+B := by
  rw [show x*y-x'*y'=(x-x')*y'+x*(y-y') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy).trans ha)
    ((mul_le_of_le_one_left (abs_nonneg _) hx).trans hb)

theorem weight_inc (hz : z ∈ slopes n) (ht : t ∈ box 1) (l : Pair) :
    |weight n z l-weight n z (l+t)| ≤ 12*K n/n := by
  have hm (x : ℤ) : |mask n x|≤1 := by
    rw [abs_of_nonneg (mask_nonneg _ _)]
    exact mask_le _ _
  have hh (x y : ℤ) (hy : |(y:ℝ)| ≤ 4*K n) :
      |mask n x-mask n (x+y)| ≤ 4*K n/n := by
    refine (mask_lip _ _ _).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rwa [show x-(x+y) = -y by omega,Int.cast_neg,abs_neg]
  obtain ⟨hx,hy,hu⟩ := increment hz ht
  rw [weight,weight,x_add,y_add,u_add]
  refine (diff_lemma ?_ (hm _) (diff_lemma (hm _) (hm _) (hh _ _ hx) (hh _ _ hy))
    (hh _ _ hu)).trans_eq (by ring)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hm _)).trans (hm _)

theorem translate {G M : Type} [AddCommGroup G] [AddCommMonoid M]
    (s t : Finset G) (f : G → M) (x : G)
    (h : ∀ y : G, f y ≠ 0 → y ∈ t ∧ y-x ∈ s) :
    (∑ y ∈ s, f (y+x)) = ∑ y ∈ t, f y := by
  classical
  have hi : Set.InjOn (fun y : G => y+x) s := fun _ _ _ _ he => add_right_cancel he
  rw [← sum_image hi]
  trans ∑ y ∈ (s.image (fun y => y+x) ∪ t), f y
  · refine sum_subset subset_union_left ?_
    intro y _ hy
    by_contra he
    exact hy (mem_image.mpr ⟨y-x,(h y he).2,sub_add_cancel y x⟩)
  · symm
    refine sum_subset subset_union_right ?_
    intro y _ hy
    by_contra he
    exact hy (h y he).1

def form (α β : ℝ) (l : Pair) := (l.1:ℝ)*α + (l.2:ℝ)*β

def pureSum (n : ℕ) (z : Pair) (α β : ℝ) :=
  ∑ l ∈ zone n, (weight n z l:ℂ)*phase (form α β l)

theorem shift_identity (hn : 0<n) (hz : z ∈ slopes n) (ht : t ∈ box 1) (α β : ℝ) :
    (phase (form α β t)-1)*pureSum n z α β =
      ∑ l ∈ zone n, ((weight n z l:ℂ)-weight n z (l+t))*phase (form α β (l+t)) := by
  let F := fun l => (weight n z l:ℂ)*phase (form α β l)
  have he : pureSum n z α β = ∑ l ∈ zone n, F (l+t) := by
    symm
    apply translate
    intro l hl
    have h : weight n z l ≠ 0 := by intro h; simp [F,h] at hl
    have hh := weight_support hn hz h
    exact ⟨zone_contains hh,small_zone hn hh ht⟩
  rw [sub_mul,one_mul]
  conv_lhs => rhs; rw [he]
  rw [pureSum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hh : form α β (l+t) = form α β l+form α β t := by
    simp only [form,Prod.fst_add,Prod.snd_add,Int.cast_add]; ring
  unfold F
  rw [hh,phase_add]
  ring

theorem phase_bound (hn : 0<n) (hz : z ∈ slopes n) (ht : t ∈ box 1) (α β : ℝ) :
    ‖phase (form α β t)-1‖*‖pureSum n z α β‖ ≤ (6000*radius n^2)*(K n/n) := by
  rw [← norm_mul,shift_identity hn hz ht]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _l ∈ zone n, 12*K n/n := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul,phase_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact weight_inc hz ht l
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (zone_estimate hn) (by unfold K; positivity)).trans_eq ?_
      ring

theorem phase_close (hn : 0<n) (hz : z ∈ slopes n) (ht : t ∈ box 1) {α β Q : ℝ}
    (hQ : 0<Q) (h : 6000*radius n^2 ≤ Q*‖pureSum n z α β‖) :
    NearZ (form α β t) (Q*K n/n) := by
  have h1 : 0 < radius n := zero_lt_one.trans_le (radius_one hn)
  have h2 : 0 < ‖pureSum n z α β‖ := pos_of_mul_pos_right (lt_of_lt_of_le
    (by positivity : 0<6000*radius n^2) h) hQ.le
  refine ⟨round (form α β t),?_⟩
  apply le_of_mul_le_mul_right _ h2
  have h3 := (phase_chord (form α β t))
  have h4 : |form α β t-round (form α β t)| ≤ ‖phase (form α β t)-1‖ :=
    by linarith only [h3,abs_nonneg (form α β t-round (form α β t))]
  exact ((mul_le_mul_of_nonneg_right h4 h2.le).trans (phase_bound hn hz ht α β)).trans
    ((mul_le_mul_of_nonneg_right h (by unfold K; positivity)).trans_eq (by ring))

theorem two_phases (hn : 0<n) (hz : z ∈ slopes n) {α β Q : ℝ}
    (hQ : 0<Q) (h : 6000*radius n^2 ≤ Q*‖pureSum n z α β‖) :
    NearZ α (Q*K n/n) ∧ NearZ β (Q*K n/n) := by
  have h1 : ((1,0):Pair) ∈ box 1 := by simp [box,side]
  have h2 : ((0,1):Pair) ∈ box 1 := by simp [box,side]
  simpa only [form,Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,add_zero] using
    And.intro (phase_close hn hz h1 hQ h) (phase_close hn hz h2 hQ h)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingPartial -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {S : Finset ℂ} {f : ℤ → ℂ} {m : ℕ}

def amp (n : ℕ) (f : ℤ → ℂ) (z : ℂ) := freq (2*n) f z / ((100*n:ℕ):ℂ)
def part (n : ℕ) (f : ℤ → ℂ) (S : Finset ℂ) (x : ℤ) := ∑ z ∈ S, amp n f z * z^x
def smooth (n : ℕ) (f : ℤ → ℂ) (S : Finset ℂ) (x : ℤ) := (mask n x:ℂ)*part n f S x

theorem conj_zpow {z : ℂ} (hz : ‖z‖=1) (x : ℤ) : conj (z^x) = z^(-x) := by
  simpa using (Packet.shift_prod hz 0 x).symm

theorem freq_mass (hm : 2*(2*n) < m) (f : ℤ → ℂ) :
    (∑ z ∈ grid m, ‖freq (2*n) f z‖^2) = (m:ℝ)*size (2*n) f := by
  exact spectral_sum (side (2*n)) (fun x => -x) f hm
    (fun x hx => mem_Icc.mpr (by have := mem_Icc.mp hx; omega))
    (fun _ _ _ _ he => neg_injective he)

theorem amp_mass (hn : 0<n) (f : ℤ → ℂ) :
    ((100*n:ℕ):ℝ)*(∑ z ∈ grid (100*n), ‖amp n f z‖^2) = size (2*n) f := by
  simp only [amp,norm_div,Complex.norm_natCast,div_pow,← sum_div]
  rw [freq_mass (by omega : 2*(2*n)<100*n)]
  field_simp

theorem full_series (hn : 0<n) (f : ℤ → ℂ) {x : ℤ} (hx : x ∈ side (2*n)) :
    part n f (grid (100*n)) x = f x := by
  have hp : 0<100*n := by omega
  have hm : (0:ℂ) ≠ ((100*n:ℕ):ℂ) := by exact_mod_cast hp.ne
  simp only [part,amp,freq,div_mul_eq_mul_div,← sum_div]
  rw [div_eq_iff hm.symm]
  simp only [sum_mul,mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · rw [← mul_sum]
    have he (z : ℂ) (hz : z ∈ grid (100*n)) :
        z^(-x)*z^x = z^x*conj (z^x) := by rw [conj_zpow (grid_unit hp hz),mul_comm]
    rw [sum_congr rfl he,Cube.window_ortho (by omega : 2*(2*n)<100*n) hx hx,ite_eq_left rfl]
  · intro y hy hne
    rw [← mul_sum]
    have he (z : ℂ) (hz : z ∈ grid (100*n)) :
        z^(-y)*z^x = z^x*conj (z^y) := by rw [conj_zpow (grid_unit hp hz),mul_comm]
    rw [sum_congr rfl he,Cube.window_ortho (by omega : 2*(2*n)<100*n) hx hy,
      ite_eq_right hne.symm,mul_zero]

theorem part_identity (hn : 0<n) (f : ℤ → ℂ) (hS : S ⊆ grid (100*n)) :
    (size (2*n) (part n f S) : ℂ) =
      ∑ z ∈ S, conj (amp n f z)*freq (2*n) (part n f S) z := by
  have hp : 0<100*n := by omega
  simp only [size,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    freq,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rhs; rw [part,map_sum]
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [map_mul,conj_zpow (grid_unit hp (hS hz))]
  ring

theorem part_mass (hn : 0<n) (f : ℤ → ℂ) (hS : S ⊆ grid (100*n)) :
    size (2*n) (part n f S) ≤ size (2*n) f := by
  let g := part n f S
  have hg : 0 ≤ size (2*n) g := by unfold size; positivity
  have h1 : size (2*n) g ≤ ∑ z ∈ S, ‖amp n f z‖ * ‖freq (2*n) g z‖ := by
    have he := congrArg norm (part_identity hn f hS)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hg] at he
    refine he.le.trans ((norm_sum_le _ _).trans_eq ?_)
    simp only [norm_mul,RCLike.norm_conj,g]
  have h2 := (pow_le_pow_left₀ hg h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have h3 := h2.trans (mul_le_mul
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _))
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _))
    (by positivity) (by positivity))
  rw [freq_mass (by omega : 2*(2*n)<100*n),← mul_assoc,mul_comm _ ((100*n:ℕ):ℝ),
    amp_mass hn,sq] at h3
  rcases hg.eq_or_lt with he|h
  · change size (2*n) g ≤ _
    rw [← he]
    unfold size
    positivity
  · exact le_of_mul_le_mul_right h3 h

theorem smooth_mass (hn : 0<n) (f : ℤ → ℂ) (hS : S ⊆ grid (100*n)) :
    size (2*n) (smooth n f S) ≤ size (2*n) f := by
  refine le_trans ?_ (part_mass hn f hS)
  apply sum_le_sum
  intro x _
  rw [smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mask_nonneg _ _)]
  exact pow_le_pow_left₀ (mul_nonneg (mask_nonneg _ _) (norm_nonneg _)) (mul_le_of_le_one_left (norm_nonneg _) (mask_le _ _)) _

theorem smooth_supp (n : ℕ) (f : ℤ → ℂ) (S : Finset ℂ) :
    Supported (2*n) (smooth n f S) := by
  intro x hx
  simp [smooth,mask_zero hx]


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingResidual -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {S : Finset ℂ} {f : ℤ → ℂ} {τ : ℝ}

def kept (n : ℕ) (f : ℤ → ℂ) (τ : ℝ) :=
  (grid (100*n)).filter fun z => τ ≤ ‖amp n f z‖

def rest (n : ℕ) (f : ℤ → ℂ) (τ : ℝ) := grid (100*n) \ kept n f τ

def approx (n : ℕ) (f : ℤ → ℂ) (τ : ℝ) := smooth n f (kept n f τ)
def residual (n : ℕ) (f : ℤ → ℂ) (τ : ℝ) := smooth n f (rest n f τ)

theorem kept_mem {z : ℂ} (hz : z ∈ kept n f τ) :
    z ∈ grid (100*n) ∧ τ ≤ ‖amp n f z‖ := mem_filter.mp hz

theorem rest_mem {z : ℂ} (hz : z ∈ rest n f τ) :
    z ∈ grid (100*n) ∧ ‖amp n f z‖ < τ := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
  exact ⟨h1,lt_of_not_ge fun h => h2 (mem_filter.mpr ⟨h1,h⟩)⟩

def CompactI (n : ℕ) (f : ℤ → ℂ) := ∀ x, f x ≠ 0 → 0 < x ∧ x ≤ (n:ℤ)

theorem CompactI.supp (hf : CompactI n f) : Supported (2*n) f := by
  intro x hx
  by_contra h
  have ht := hf x h
  exact hx (mem_Icc.mpr (by omega))

theorem decomposition (hn : 0<n) (hf : CompactI n f) (τ : ℝ) (x : ℤ) :
    f x = approx n f τ x + residual n f τ x := by
  by_cases hx : x ∈ side (2*n)
  · rw [approx,residual,smooth,smooth,← mul_add,part,part,add_comm,rest,
      sum_sdiff (show kept n f τ ⊆ grid (100*n) from filter_subset _ _)]
    change f x = (mask n x:ℂ)*part n f (grid (100*n)) x
    rw [full_series hn f hx]
    by_cases he : f x = 0
    · rw [he,mul_zero]
    rw [mask_one hn (hf x he).1.le (hf x he).2,Complex.ofReal_one,one_mul]
  · rw [hf.supp x hx,approx,residual,smooth_supp _ _ _ x hx,smooth_supp _ _ _ x hx,zero_add]

theorem transform_smooth (n : ℕ) (f : ℤ → ℂ) (S : Finset ℂ) (x : ℂ) :
    Packet.ft n (smooth n f S) x = (∑ z ∈ S, amp n f z * window n (x*z))/n := by
  rw [Packet.ft]
  congr 1
  simp only [smooth,part,window,mul_sum,sum_mul,mul_zpow]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem residual_small (hn : 0<n) (f : ℤ → ℂ) (hτ : 0<τ) {x : ℂ} (hx : ‖x‖=1) :
    ‖Packet.ft n (residual n f τ) x‖ ≤ 200*τ := by
  rw [residual,transform_smooth,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  have h1 (z : ℂ) (hz : z ∈ rest n f τ) : ‖amp n f z * window n (x*z)‖ ≤ τ*‖window n (x*z)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (rest_mem hz).2.le (norm_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h2 : rest n f τ ⊆ grid (100*n) := sdiff_subset
  refine (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg h2
    (fun _ _ _ => norm_nonneg _)).trans (window_budget hn (by omega : 4*n<100*n) hx)) hτ.le).trans_eq ?_
  push_cast
  ring

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingFilters -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z : Pair} {f g h : ℤ → ℂ} {v W : ℂ}

def first (z : Pair) (W : ℂ) (p : ℂ × ℂ) := W^(D z) * p.1^(z.1) * p.2^(z.2)
def second (z : Pair) (W : ℂ) (p : ℂ × ℂ) := W^(R z) * p.1^(-z.2) * p.2^(z.1)

def term (z : Pair) (f g h : ℤ → ℂ) (W : ℂ) (p : ℂ × ℂ) (q : Coords) :=
  if R z*q.1 + (-D z)*q.2.1 + (-E z)*q.2.2 = 0 then
    f q.1*(first z W p)^q.1 * (g q.2.1*(second z W p)^q.2.1) * h q.2.2 else 0

def filters (z : Pair) := grid (modulus z) ×ˢ grid (modulus z)

theorem term_eq (z : Pair) (f g h : ℤ → ℂ) (hW : W≠0)
    {p : ℂ × ℂ} (hp : p ∈ filters z) (hm : 0<modulus z) (i j k : ℤ) :
    term z f g h W p (i,j,k) =
      if R z*i + (-D z)*j + (-E z)*k=0 then
        f i*g j*h k*W^(align z i j)*(p.1^(back₁ z i j)*p.2^(back₂ z i j)) else 0 := by
  have h1 := grid_ne hm (mem_product.mp hp).1
  have h2 := grid_ne hm (mem_product.mp hp).2
  simp only [term,first,second,align,back₁,back₂,sub_eq_add_neg,← neg_mul,
    zpow_add₀ hW,zpow_add₀ h1,zpow_add₀ h2,mul_zpow,← zpow_mul]
  split <;> ring

theorem term_sum (hm : 0<modulus z) (hW : W≠0) (f g h : ℤ → ℂ) (q : Coords) :
    (∑ p ∈ filters z, term z f g h W p q) =
      (modulus z:ℂ)^2 * entry z f g h W q := by
  classical
  obtain ⟨i,j,k⟩ := q
  rw [sum_congr rfl (fun p hp => term_eq z f g h hW hp hm i j k)]
  by_cases he : R z*i + (-D z)*j + (-E z)*k=0
  · simp only [ite_eq_left he,filters,sum_product,← mul_sum]
    simp only [← sum_mul,grid_ortho hm,entry,fits,he,and_true]
    split_ifs <;> first | tauto | ring
  · simp only [entry,fits,he,ite_false,sum_const_zero,and_false,mul_zero]

theorem terms_plane (z : Pair) (f g h : ℤ → ℂ) (W : ℂ) (p : ℂ × ℂ) :
    (∑ q ∈ slots n, term z f g h W p q) =
      plane n (R z) (-D z) (-E z) f g h (first z W p) (second z W p) 1 := by
  simp only [slots,sum_product,term,plane,one_zpow,mul_one]

theorem mixed_filter (hn : 0<n) (hz : z ∈ slopes n)
    (hf : Recovery.Supported (2*n) f) (hg : Recovery.Supported (2*n) g)
    (hh : Recovery.Supported (2*n) h) (hw : W^(modulus z)=v) (hW : W≠0) :
    (modulus z:ℂ)^2*mixed n z f g h v = ∑ p ∈ filters z,
      plane n (R z) (-D z) (-E z) f g h (first z W p) (second z W p) 1 := by
  simp_rw [← terms_plane,mixed_reindex hn hz hf hg hh hw,mul_sum,
    ← term_sum (slope_bounds hz).1 hW]
  rw [sum_comm]

theorem mixed_bound {m : ℕ} {Y : ℝ} (hn : 0<n) (hz : z ∈ slopes n)
    (hf : Recovery.Supported (2*n) f) (hg : Recovery.Supported (2*n) g)
    (hh : Recovery.Supported (2*n) h) (hv : ‖v‖=1)
    (hm : 0<m) (hs : Short n m (R z) (-D z) (-E z))
    (ht : Contract n m (R z) (-D z) (-E z) f g h Y) :
    ‖mixed n z f g h v‖ ≤ radius n^2 / Y^100 := by
  have hM := (slope_bounds hz).1
  let W := phase (Recovery.turn v / (modulus z:ℝ))
  have hW : ‖W‖ = 1 := phase_norm _
  have hpow : W ^ modulus z = v := by
    unfold W
    rw [← zpow_natCast,Recovery.phase_pow,Int.cast_natCast,mul_div_cancel₀ _ (by positivity),
      Recovery.phase_turn hv]
  have he := mixed_filter hn hz hf hg hh hpow (norm_ne_zero_iff.mp (by rw [hW]; norm_num))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(modulus z:ℝ)^2)
  rw [← Complex.norm_natCast,← norm_pow,← norm_mul,he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ filters z, radius n^2 / Y^100 := by
      refine sum_le_sum fun p hp => ?_
      have h1 := grid_unit hM (mem_product.mp hp).1
      have h2 := grid_unit hM (mem_product.mp hp).2
      exact plane_bound hn hm hs ht (by simp [first,norm_zpow,h1,h2,hW])
        (by simp [second,norm_zpow,h1,h2,hW]) norm_one
    _ = _ := by rw [sum_const,nsmul_eq_mul,filters,card_product,grid_card hM,Nat.cast_mul,norm_pow,Complex.norm_natCast,sq (modulus z:ℝ)]


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingDirections -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z : Pair} {d : ℤ} {Y : ℝ}

theorem diff_units (hz : z ∈ slopes n) :
    IsCoprime (R z) z.1 ∧ IsCoprime (R z) z.2 := by
  obtain ⟨⟨a,b,h1⟩,⟨c,d,h2⟩⟩ := slope_units hz
  rw [modulus_int] at h1 h2
  constructor
  · refine ⟨-a,b+2*a*z.1,?_⟩
    rw [R,← h1]
    ring
  · refine ⟨c,d+2*c*z.2,?_⟩
    rw [R,← h2]
    ring

theorem gcd_RD (hz : z ∈ slopes n) : (R z).natAbs.gcd (-D z).natAbs ≤ 2 := by
  rw [Int.natAbs_neg]
  let g := (R z).natAbs.gcd (D z).natAbs
  have h1 : (g:ℤ) ∣ R z :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have h2 : (g:ℤ) ∣ D z :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  obtain ⟨hk,hj⟩ := diff_units hz
  rw [D,mul_assoc] at h2
  have h3 := ((hk.mul_right hj).of_isCoprime_of_dvd_left h1).dvd_of_dvd_mul_right h2
  exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp
    (by exact_mod_cast h3 : (g:ℤ) ∣ ((2:ℕ):ℤ)))

theorem gcd_RE (hz : z ∈ slopes n) : (R z).natAbs.gcd (-E z).natAbs ≤ 2 := by
  rw [Int.natAbs_neg,absE]
  let g := (R z).natAbs.gcd (modulus z)
  have h1 : (g:ℤ) ∣ R z :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  have h2 : (g:ℤ) ∣ (modulus z:ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h3 := dvd_sub h2 h1
  rw [modulus_int,R,show z.1^2+z.2^2-(z.1^2-z.2^2) = 2*(z.2*z.2) by ring] at h3
  have hj := (slope_units hz).2
  have h4 := ((hj.mul_right hj).of_isCoprime_of_dvd_left h2).dvd_of_dvd_mul_right h3
  exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp
    (by exact_mod_cast h4 : (g:ℤ) ∣ ((2:ℕ):ℤ)))

theorem gcd_DE (hz : z ∈ slopes n) : (-D z).natAbs.gcd (-E z).natAbs ≤ 2 := by
  rw [Int.natAbs_neg,Int.natAbs_neg,absE]
  exact Packet.coprime_slope hz

theorem gcd_triple {a b c : ℤ} (ha : a ≠ 0)
    (hb : a.natAbs.gcd b.natAbs ≤ 2) (hc : a.natAbs.gcd c.natAbs ≤ 2) :
    a.natAbs.gcd (b.natAbs*c.natAbs) ≤ 4 :=
  (Packet.gcd_product (Int.natAbs_pos.mpr ha)).trans (Nat.mul_le_mul hb hc)

def order (z : Pair) := (R z).natAbs * ((-D z).natAbs * (-E z).natAbs)
def modulusM (n : ℕ) (z : Pair) := order z * (100*n)

def Regular (n : ℕ) (Y : ℝ) (z : Pair) :=
  K n ^2 ≤ (Packet.detDiff z:ℝ)*Y^30 ∧ K n ^2 ≤ (Packet.detProd z:ℝ)*Y^30

theorem order_pos (hk : 8 ≤ K n) (hz : z ∈ slopes n) : 0 < order z := by
  rw [order,Int.natAbs_neg,Int.natAbs_neg,absE]
  exact Nat.mul_pos (Packet.detDiff_pos hz)
    (Nat.mul_pos (Packet.detProd_pos hk hz) (slope_bounds hz).1)

theorem dirs (hn : 0<n) (hk : 8 ≤ K n) (hy : 4 ≤ Y)
    (hz : z ∈ slopes n) (hr : Regular n Y z) :
    Direction n (modulusM n z) (R z) Y ∧ Direction n (modulusM n z) (-D z) Y ∧
    Direction n (modulusM n z) (-E z) Y := by
  have hp := order_pos hk hz
  have hi (d : ℤ) (hd : d.natAbs ∣ order z) (hl : K n^2 ≤ (d.natAbs:ℝ)*Y^30) :
      Direction n (modulusM n z) d Y := by
    have hpos : d≠0 := Int.natAbs_pos.mp (Nat.pos_of_dvd_of_pos hd hp)
    refine ⟨hpos,hd.trans (dvd_mul_right _ _),?_,hl⟩
    have hle := Nat.mul_le_mul_right (2*n) (Nat.le_of_dvd hp hd)
    unfold modulusM
    nlinarith only [hle,show 0 < order z * n by positivity]
  refine ⟨hi _ (dvd_mul_right _ _) hr.1,
    hi _ (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)) ?_,
    hi _ (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)) ?_⟩
  · rw [Int.natAbs_neg]
    exact hr.2
  · rw [Int.natAbs_neg,absE]
    exact (slope_bounds hz).2.1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_pow₀ (by linarith)))

theorem short (hn : 0<n) (hk : 8 ≤ K n) (hz : z ∈ slopes n) :
    Short n (modulusM n z) (R z) (-D z) (-E z) := by
  have hp := order_pos hk hz
  have hi (d : ℤ) (hd : d.natAbs ∣ order z) (x : ℤ) (hx : x ∈ side (2*n)) :
      |d*x| ≤ (order z:ℤ)*(2*n) := by
    rw [abs_mul]
    have h1 : |d| ≤ (order z:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast Nat.le_of_dvd hp hd
    exact mul_le_mul h1 (by exact_mod_cast abs_le.mpr (mem_Icc.mp hx)) (abs_nonneg _) (by positivity)
  intro i hi' j hj k hk'
  have h1 := hi (R z) (dvd_mul_right _ _) i hi'
  have h2 := hi (-D z) (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)) j hj
  have h3 := hi (-E z) (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)) k hk'
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  unfold modulusM
  push_cast
  linarith only [abs_add_le (R z*i) (-D z*j),h1,h2,h3,
    show 0 < (order z:ℤ)*n by positivity]


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingBounds -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery

variable {Y τ : ℝ} {f : ℤ → ℂ} {z : Pair}

theorem Budget.approx (hf : Budget n Y f) (hn : 0<n) (τ : ℝ) :
    Budget n Y (Coupling.approx n f τ) :=
  (smooth_mass hn f (show kept n f τ ⊆ grid (100*n) from filter_subset _ _)).trans hf

theorem Budget.residual (hf : Budget n Y f) (hn : 0<n) (τ : ℝ) :
    Budget n Y (Coupling.residual n f τ) :=
  (smooth_mass hn f (show rest n f τ ⊆ grid (100*n) from sdiff_subset)).trans hf

theorem kept_mass (hn : 0<n) (hf : Budget n Y f) (ht : 0<τ) :
    (∑ z ∈ kept n f τ, ‖amp n f z‖) ≤ Y^40 / τ := by
  rw [le_div_iff₀ ht,sum_mul]
  have he : kept n f τ ⊆ grid (100*n) := filter_subset _ _
  have h1 : (∑ z ∈ kept n f τ, ‖amp n f z‖*τ) ≤
      ∑ z ∈ grid (100*n), ‖amp n f z‖^2 := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => sq_nonneg _))
    intro z hz
    rw [sq]
    exact mul_le_mul_of_nonneg_left (kept_mem hz).2 (norm_nonneg _)
  refine h1.trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ((100*n:ℕ):ℝ))
  rw [amp_mass hn,Nat.cast_mul,Nat.cast_ofNat]
  exact le_trans hf (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by positivity))

def threshold (Y : ℝ) := (Y^100000000)⁻¹

theorem threshold_pos (hy : 0 < Y) : 0 < threshold Y := by unfold threshold; positivity

theorem threshold_small (hy : 200 ≤ Y) :
    200*threshold Y ≤ ((Y^30)^1000000)⁻¹ := by
  have h0 : 1 ≤ Y := by linarith
  have h1 : 0 < Y := by linarith
  rw [threshold,← pow_mul,← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ h0 (by decide))

theorem kept_cost (hn : 0<n) (hy : 1 ≤ Y) (hf : Budget n Y f) (ht : 0<τ)
    (he : τ=threshold Y) :
    (∑ z ∈ kept n f τ, ‖amp n f z‖) ≤ Y^100000100 := by
  refine (kept_mass hn hf ht).trans ?_
  rw [he,threshold,div_inv_eq_mul,← pow_add]
  exact pow_le_pow_right₀ hy (by decide)

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingTelescope -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube Recovery
variable {z : Pair} {Y : ℝ} {f g h : ℤ → ℂ} {v : ℂ}

def orderA (z : Pair) := Packet.detProd z * modulus z
def orderB (z : Pair) := Packet.detDiff z * modulus z
def orderC (z : Pair) := Packet.detDiff z * Packet.detProd z

structure Clean (n : ℕ) (Y : ℝ) (m : ℕ) (f : ℤ → ℂ) : Prop where
  norm : Budget n Y f
  small : Tiny n Y (residual n f (threshold Y)) m

theorem mixed_split (hn : 0<n) (hf : CompactI n f) (hg : CompactI n g)
    (hh : CompactI n h) (z : Pair) (v : ℂ) (τ : ℝ) :
    mixed n z f g h v =
      mixed n z (approx n f τ) (approx n g τ) (approx n h τ) v +
      mixed n z (residual n f τ) g h v +
      mixed n z (approx n f τ) (residual n g τ) h v +
      mixed n z (approx n f τ) (approx n g τ) (residual n h τ) v := by
  simp only [mixed,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [onLift]
  rw [decomposition hn hf τ (label z l).x,decomposition hn hg τ (label z l).y,
    decomposition hn hh τ (label z l).u]
  ring

theorem simultaneous (hn : 0<n) (hk : 8 ≤ K n) (hy : 4 ≤ Y)
    (hz : z ∈ slopes n) (hr : Regular n Y z) (hv : ‖v‖=1)
    (hf : CompactI n f) (hg : CompactI n g) (hh : CompactI n h)
    (hA : Clean n Y (orderA z) f) (hB : Clean n Y (orderB z) g)
    (hC : Clean n Y (orderC z) h) :
    let τ := threshold Y
    ‖mixed n z f g h v‖ ≤
      ‖mixed n z (approx n f τ) (approx n g τ) (approx n h τ) v‖ + 3*(radius n^2 / Y^100) := by
  intro τ
  obtain ⟨h1,h2,h3⟩ := dirs hn hk hy hz hr
  have hm : 0 < modulusM n z := Nat.mul_pos (order_pos hk hz) (by omega)
  have hs := short hn hk hz
  have ha : Tiny n Y (residual n f τ) ((-D z).natAbs*(-E z).natAbs) := by
    rw [Int.natAbs_neg,Int.natAbs_neg,absE]
    exact hA.small
  have hb : Tiny n Y (residual n g τ) ((R z).natAbs*(-E z).natAbs) := by
    rw [Int.natAbs_neg,absE]
    exact hB.small
  have hc : Tiny n Y (residual n h τ) ((R z).natAbs*(-D z).natAbs) := by
    rw [Int.natAbs_neg]
    exact hC.small
  have t1 : Contract n (modulusM n z) (R z) (-D z) (-E z) (residual n f τ) g h Y :=
    fun _ _ _ hx hy' hz' => triple_bound hn hy h2 h3 (gcd_DE hz)
      (gcd_triple h1.nonzero (gcd_RD hz) (gcd_RE hz)) ha hB.norm hC.norm hx hy' hz'
  have t2 : Contract n (modulusM n z) (-D z) (R z) (-E z) (residual n g τ) (approx n f τ) h Y :=
    fun _ _ _ hx hy' hz' => triple_bound hn hy h1 h3 (gcd_RE hz)
      (gcd_triple h2.nonzero (by rw [Nat.gcd_comm]; exact gcd_RD hz) (gcd_DE hz))
      hb (hA.norm.approx hn τ) hC.norm hx hy' hz'
  have t3 : Contract n (modulusM n z) (-E z) (R z) (-D z)
      (residual n h τ) (approx n f τ) (approx n g τ) Y :=
    fun _ _ _ hx hy' hz' => triple_bound hn hy h1 h2 (gcd_RD hz)
      (gcd_triple h3.nonzero (by rw [Nat.gcd_comm]; exact gcd_RE hz)
        (by rw [Nat.gcd_comm]; exact gcd_DE hz))
      hc (hA.norm.approx hn τ) (hB.norm.approx hn τ) hx hy' hz'
  have hE1 := mixed_bound hn hz (smooth_supp _ _ _) hg.supp hh.supp hv hm hs t1
  have hE2 := mixed_bound hn hz (smooth_supp _ _ _) (smooth_supp _ _ _) hh.supp hv hm hs t2.swap
  have hE3 := mixed_bound hn hz (smooth_supp _ _ _) (smooth_supp _ _ _)
    (smooth_supp _ _ _) hv hm hs t3.cycle
  rw [mixed_split hn hf hg hh z v τ]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hE1)) hE2)) hE3).trans_eq ?_)
  ring


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingExpansion -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {z : Pair} {p q r : ℂ} {s : ℝ} {f g h : ℤ → ℂ} {τ Q : ℝ}

def H (z : Pair) (p q r : ℂ) (s : ℝ) :=
  (z.1:ℝ)*(turn p+turn r)+(z.2:ℝ)*(s-turn q)
def V (z : Pair) (p q r : ℂ) (s : ℝ) :=
  (z.2:ℝ)*(turn p-turn r)+(z.1:ℝ)*(turn q+s)
def tone (n : ℕ) (p : ℂ) (x : ℤ) := (mask n x:ℂ) * p^x

theorem tone_pure (n : ℕ) (z : Pair) (hp : ‖p‖=1) (hq : ‖q‖=1) (hr : ‖r‖=1) (s : ℝ) :
    mixed n z (tone n p) (tone n q) (tone n r) (phase s) =
      pureSum n z (H z p q r s) (V z p q r s) := by
  refine sum_congr rfl fun l _ => ?_
  have he : form (H z p q r s) (V z p q r s) l =
      ((label z l).x:ℝ)*turn p+((label z l).y:ℝ)*turn q+
      ((label z l).u:ℝ)*turn r+((label z l).v:ℝ)*s := by
    simp only [form,H,V,label,Label.x,Label.y,Label.u,Label.v]
    push_cast
    ring
  rw [he]
  simp only [onLift,tone,weight,Complex.ofReal_mul,phase_add,← phase_pow,phase_turn hp,
    phase_turn hq,phase_turn hr]
  ring

theorem approx_series (n : ℕ) (f : ℤ → ℂ) (τ : ℝ) (x : ℤ) :
    approx n f τ x = ∑ p ∈ kept n f τ, amp n f p * tone n p x := by
  rw [approx,smooth,part,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold tone; ring

theorem mixed_expansion (n : ℕ) (z : Pair) (f g h : ℤ → ℂ) (τ : ℝ) (v : ℂ) :
    mixed n z (approx n f τ) (approx n g τ) (approx n h τ) v =
      ∑ p ∈ kept n f τ, ∑ q ∈ kept n g τ, ∑ r ∈ kept n h τ,
        amp n f p * amp n g q * amp n h r *
          mixed n z (tone n p) (tone n q) (tone n r) v := by
  unfold mixed
  conv_rhs =>
    simp only [mul_sum]
    enter [2,p,2,q]
    rw [sum_comm]
  conv_rhs =>
    enter [2,p]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [onLift,approx_series,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem no_align (hn : 0<n) (hz : z ∈ slopes n) (hQ : 0<Q)
    (ha : ∀ p ∈ kept n f τ, ∀ q ∈ kept n g τ, ∀ r ∈ kept n h τ,
      ¬ Align z (turn p) (turn q) (turn r) s (Q*K n/n)) :
    ‖mixed n z (approx n f τ) (approx n g τ) (approx n h τ) (phase s)‖ ≤
      (∑ p ∈ kept n f τ, ‖amp n f p‖) * (∑ q ∈ kept n g τ, ‖amp n g q‖) *
        (∑ r ∈ kept n h τ, ‖amp n h r‖) * (6000*radius n^2/Q) := by
  rw [mixed_expansion]
  conv_rhs => simp only [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  conv_rhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
  rw [norm_mul,norm_mul,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hm : 0<100*n := by omega
  rw [tone_pure n z (grid_unit hm (kept_mem hp).1) (grid_unit hm (kept_mem hq).1)
    (grid_unit hm (kept_mem hr).1),le_div_iff₀ hQ,mul_comm]
  exact le_of_not_ge fun hh => ha p hp q hq r hr (two_phases hn hz hQ hh)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingLevels -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

variable {Y Q t : ℝ}

/-- Concrete parameter ranges used in the translation and simultaneous replacement. -/
structure Levels (n : ℕ) (Y Q t : ℝ) : Prop where
  y : 10^100 ≤ Y
  q : 0<Q
  tp : 0<t
  counts : Packet.RegularCounts n Y
  packet : Packet.RegularCounts n (Y^30)
  tq : 1 ≤ t*Q
  tq' : 1 ≤ threshold Y*Q
  scale : Y^100 ≤ Q
  costs : 6000*(Y^100000100)^3*Y^100 ≤ Q

theorem Levels.pos (l : Levels n Y Q t) : 0<Y := l.counts.pos
theorem Levels.hn (l : Levels n Y Q t) : 0<n := l.counts.npos
theorem Levels.hk (l : Levels n Y Q t) : 8≤K n := l.counts.k
theorem Levels.major (l : Levels n Y Q t) : 6000≤Y := by linarith only [l.y]

theorem levels_of_eq (hy : 10^100 ≤ Y) (hc : Packet.RegularCounts n Y)
    (hp : Packet.RegularCounts n (Y^30)) (ht : t = (Y^10)⁻¹)
    (hq : Q=Y^10000000000) : Levels n Y Q t := by
  have h0 := hc.pos
  have h1 := hc.one
  have ht' : 0<t := by rw [ht]; positivity
  have hq' : 0<Q := by rw [hq]; positivity
  have hq'' {d : ℕ} (hd : d≤10000000000) : 1 ≤ (Y^d)⁻¹*Q := by
    rw [inv_mul_eq_div,one_le_div (by positivity),hq]
    exact pow_le_pow_right₀ h1 hd
  refine ⟨hy,hq',ht',hc,hp,?_,hq'' (by decide : 100000000≤10000000000),?_,?_⟩
  · rw [ht]
    exact hq'' (by decide)
  · rw [hq]
    exact pow_le_pow_right₀ h1 (by decide)
  · rw [hq,← pow_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hy] : 6000 ≤ Y) (by positivity)) (by positivity)).trans ?_
    rw [← pow_succ',← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)

theorem levels_eventually {b : ℝ} (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop,
      Levels n ((n:ℝ)^(10^10*b)) (unitQ n b) ((n:ℝ)^(-(10^11*b))) := by
  have h0 : 0<10^10*b := by positivity
  have hy : Tendsto (fun n : ℕ => (n:ℝ)^(10^10*b)) atTop atTop :=
    (tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop
  filter_upwards [Packet.regular_counts h0,Packet.regular_counts
      (by positivity : 0<(10:ℝ)^10*b*(30:ℕ)),
    hy.eventually (eventually_ge_atTop (10^100))] with n hc hp ht
  have hn : (0:ℝ) ≤ n := by positivity
  rw [Real.rpow_mul_natCast hn] at hp
  refine levels_of_eq ht hc hp ?_ ?_
  · rw [Real.rpow_neg hn,← Real.rpow_mul_natCast hn]
    push_cast
    ring_nf
  · rw [unitQ,← Real.rpow_mul_natCast hn]
    push_cast
    ring_nf

set_option maxRecDepth 4096 in
theorem small_cost {A B C J M H X : ℝ} (hy : 6000≤Y) (hQ : 0<Q)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hH : 0<H)
    (ha : A≤X) (hb : B≤X) (hc : C≤X)
    (hs : 6000*X^3*Y^100 ≤ Q)
    (hJ : H^2/Y^10 ≤ J) (hM : J ≤ M+3*(H^2/Y^100))
    (he : M ≤ A*B*C*(6000*H^2/Q)) : False := by
  have h0 : 0<Y := by linarith
  have h1 : 1≤Y := by linarith
  have habc : 6000*(A*B*C)*Y^100 ≤ Q := by
    have hp : A*B*C ≤ X^3 := by
      have hx := hA.trans ha
      rw [pow_succ,sq]
      gcongr
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
      (by positivity)).trans hs
  have hM' : M ≤ H^2/Y^100 := by
    refine he.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ hQ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right habc (sq_nonneg H)]
  have h2 : 4*Y^10 < Y^100 := by
    calc
      _ < Y*Y^10 := by gcongr; linarith only [hy]
      _ = Y^11 := by ring
      _ ≤ Y^100 := pow_le_pow_right₀ h1 (by decide)
  have h3 : 4*(H^2/Y^100) < H^2/Y^10 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hH)]
  linarith only [hJ,hM,hM',h3]

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingExtract -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {z : Pair} {Y Q t : ℝ} {f g h : ℤ → ℂ} {s : ℝ}

theorem extract (L : Levels n Y Q t) (hz : z ∈ slopes n) (hr : Regular n Y z)
    (hf : CompactI n f) (hg : CompactI n g) (hh : CompactI n h)
    (hA : Clean n Y (orderA z) f) (hB : Clean n Y (orderB z) g)
    (hC : Clean n Y (orderC z) h)
    (hJ : radius n^2/Y^10 ≤ ‖mixed n z f g h (phase s)‖) :
    ∃ p ∈ kept n f (threshold Y), ∃ q ∈ kept n g (threshold Y), ∃ r ∈ kept n h (threshold Y),
      Align z (turn p) (turn q) (turn r) s (Q*K n/n) := by
  by_contra! ha
  have hM := simultaneous L.hn L.hk (by linarith only [L.major]) hz hr (phase_norm s)
    hf hg hh hA hB hC
  have he := no_align L.hn hz L.q ha
  dsimp only at hM
  generalize hτ : threshold Y = τ at hM he
  have ht : 0<τ := by
    rw [← hτ,threshold]
    have := L.pos
    positivity
  have h1 := kept_cost L.hn L.counts.one hA.norm ht hτ.symm
  have h2 := kept_cost L.hn L.counts.one hB.norm ht hτ.symm
  have h3 := kept_cost L.hn L.counts.one hC.norm ht hτ.symm
  exact small_cost L.major L.q (by positivity) (by positivity) (by positivity)
    (zero_lt_one.trans_le (radius_one L.hn)) h1 h2 h3 L.costs hJ hM he

def dx (a : Vec n) (s : ℤ) := diff (signal a) s

theorem dx_real (a : Vec n) (s x : ℤ) :
    dx a s x = (value a (x+s):ℂ)*(value a x:ℂ) := by simp [dx,diff,signal]

theorem dx_support (a : Vec n) (s : ℤ) : CompactI n (dx a s) := by
  intro x hx
  exact (support_or_zero a x).resolve_left fun he => hx (by rw [dx_real,he]; simp)

theorem dx_zero {s : ℤ} (hs : s ∉ side n) (a : Vec n) (x : ℤ) : dx a s x = 0 := by
  rw [dx_real]
  rcases support_or_zero a x with h|hx
  · simp [h]
  rcases support_or_zero a (x+s) with h|hy
  · simp [h]
  exact (hs (mem_Icc.mpr (by omega))).elim

theorem dx_freq (a : Vec n) (s : ℤ) (p : ℂ) :
    freq (2*n) (dx a s) p = amb n (signal a) s p := by
  symm
  exact sum_subset (show side n ⊆ side (2*n) from fun x hx => mem_Icc.mpr
    (by have := mem_Icc.mp hx; omega)) (fun x _ hx => by
      simp only [(signal_supp a).diff s x hx,zero_mul])

theorem lower_amp (L : Levels n Y Q t) {s : ℤ} {a : Vec n} {p : ℂ}
    (hp : p ∈ kept n (dx a s) (threshold Y)) :
    s ∈ side n ∧ p ∈ grid (100*n) ∧ n/Q ≤ ‖amb n (signal a) s p‖ := by
  obtain ⟨hp,ht⟩ := kept_mem hp
  rw [amp,dx_freq,norm_div,Complex.norm_natCast] at ht
  have hn := L.hn
  rw [le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat] at ht
  have he : (n:ℝ)/Q ≤ ‖amb n (signal a) s p‖ := by
    refine le_trans ?_ ht
    rw [div_le_iff₀ L.q]
    linarith only [mul_le_mul_of_nonneg_right L.tq' (Nat.cast_nonneg n : (0:ℝ)≤n),
      Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨?_,hp,he⟩
  by_contra h
  rw [← dx_freq] at he
  simp [freq,dx_zero h] at he
  exact (by have := L.q; positivity : (0:ℝ)<n/Q).not_ge he

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingSigned -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {w : ℤ → ℝ} {i : ℕ} {Y Q t : ℝ} {p : ℂ}

theorem cyclic_add (n : ℕ) (r : ℤ) (i : ℕ) :
    cyclicRep n (r+i) = cyclicRep n (r+signed n i) := by
  rw [cyclicRep,cyclicRep,signed]
  split
  · rfl
  · rw [show r+(i-100*(n:ℤ))+50*n = (r+i+50*n)-100*n by ring,
      Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod]

theorem cyclic_signal (hn : 0<n) (hw : ∀ r ∉ side (2*n), w r=0)
    (hi : i ∈ range (100*n)) {x : ℤ} (hx : x ∈ side (2*n)) :
    w (cyclicRep n (x+i)) = w (x+signed n i) := by
  rw [cyclic_add]
  let y := x+signed n i
  have hs := signed_bounds hi
  have hx' := mem_Icc.mp hx
  change w (cyclicRep n y) = w y
  by_cases he : y ∈ side (2*n)
  · have hy := mem_Icc.mp he
    rw [cyclicRep,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]
  · have hy : cyclicRep n y ∉ side (2*n) := by
      intro hy
      have h1 := mem_Icc.mp hy
      have h2 : ((100*n:ℕ):ℤ) ∣ y-cyclicRep n y := by
        refine ⟨(y+50*n)/(100*n),?_⟩
        rw [cyclicRep,Int.emod_def]
        push_cast
        ring
      have h3 : |y-cyclicRep n y| < ((100*n:ℕ):ℤ) := by
        have h4 : -52*(n:ℤ) ≤ y ∧ y ≤ 52*n := by unfold y; omega
        exact abs_lt.mpr (by omega)
      have h5 : y=cyclicRep n y := by
        by_contra hne
        exact h3.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne))
          ((dvd_abs _ _).mpr h2))
      exact he (h5.symm ▸ hy)
    rw [hw _ hy,hw _ he]

def fourth (w : ℤ → ℝ) (x : ℤ) := (w x:ℂ)

theorem fourth_coeff (hn : 0<n) (hw : ∀ r ∉ side (2*n), w r=0)
    (hi : i ∈ range (100*n)) (hp : ‖p‖=1) :
    conj (coeff n w i p) =
      amb (2*n) (fourth w) (signed n i) p / ((100*n:ℕ):ℂ) := by
  rw [coeff,shortFT,map_div₀,map_sum,map_natCast,amb,freq]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [map_mul,conj_zpow hp,derivative,cyclic_signal hn hw hi hx,diff,fourth,fourth]
  simp only [Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
  ring

theorem fourth_peak (L : Levels n Y Q t) (hw : ∀ r ∉ side (2*n), w r=0)
    (hi : i ∈ range (100*n)) (hp : p ∈ peaks n w i t) :
    signed n i ∈ side (4*n) ∧ p ∈ tops n w (signed n i) t ∧
    n/Q ≤ ‖amb (2*n) (fourth w) (signed n i) p‖ := by
  have h0 := L.hn
  have hm : 0<100*n := by omega
  have ht := (mem_filter.mp hp).2
  have hq := grid_unit hm (mem_filter.mp hp).1
  have he := congrArg norm (fourth_coeff h0 hw hi hq)
  rw [RCLike.norm_conj,norm_div,Complex.norm_natCast] at he
  rw [he,le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat] at ht
  have hh : (n:ℝ)/Q ≤ ‖amb (2*n) (fourth w) (signed n i) p‖ := by
    refine le_trans ?_ ht
    rw [div_le_iff₀ L.q]
    linarith only [mul_le_mul_of_nonneg_right L.tq (Nat.cast_nonneg n : (0:ℝ)≤n),
      Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨?_,by rw [tops,residue_signed hi]; exact hp,hh⟩
  by_contra hbad
  have hz : amb (2*n) (fourth w) (signed n i) p = 0 := by
    unfold amb freq
    refine sum_eq_zero fun x hx => ?_
    have hx' := mem_Icc.mp hx
    have hs : x + signed n i ∉ side (2*n) := by
      simp only [side,mem_Icc] at hbad ⊢
      omega
    simp [diff,fourth,hw _ hs]
  rw [hz,norm_zero] at hh
  exact (by have := L.q; positivity : (0:ℝ)<n/Q).not_ge hh

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingOrigin -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

variable {z l : Pair} {d : Draw} {a f c : Vec n}

def cover (n : ℕ) := box ⌊100*radius n⌋₊

theorem cover_card (hn : 0<n) : ((cover n).card:ℝ) ≤ 50000*radius n^2 := by
  have hp := radius_one hn
  refine (box_estimate (by linarith : 0 ≤ 100*radius n)).trans ?_
  nlinarith only [hp,sq_nonneg (radius n-1)]

theorem in_cover (hn : 0<n) (hz : z ∈ slopes n) (hd : d ∈ draws n) (hl : l ∈ lifts n) :
    l+pick n z d ∈ cover n := by
  have hρ : 0≤radius n := zero_le_one.trans (radius_one hn)
  have hi (x y : ℤ) (hx : |(x:ℝ)| ≤ 2*radius n) (hy : y ∈ side ⌊60*radius n⌋₊) :
      x+y ∈ side ⌊100*radius n⌋₊ := by
    apply in_side
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith only [hρ,hx,real_side (by positivity) hy])
  obtain ⟨h1,h2⟩ := sublift_square (Subset.refl (lifts n)) l hl
  obtain ⟨h3,h4⟩ := mem_product.mp (pick_size hn hz hd)
  exact mem_product.mpr ⟨hi _ _ h1 h3,hi _ _ h2 h4⟩

theorem lift_in_zone (hn : 0<n) (hl : l ∈ lifts n) : l ∈ zone n := by
  obtain ⟨h1,h2⟩ := sublift_square (Subset.refl (lifts n)) l hl
  have hρ := radius_one hn
  exact mem_product.mpr ⟨in_side (by linarith),in_side (by linarith)⟩

def initial (a f c : Vec n) (z l : Pair) :=
  value a (label z l).x * value f (label z l).y * value c (label z l).u

theorem initial_lift (hn : 0<n) (hz : z ∈ slopes n) (hi : initial a f c z l ≠ 0) :
    l ∈ lifts n := by
  have h (a : Vec n) (r : ℤ) (hr : value a r ≠ 0) : ∃ i : Fin n, r = root i := by
    obtain ⟨h1,h2⟩ := (support_or_zero a r).resolve_left hr
    exact ⟨⟨r.toNat-1,by omega⟩,by unfold root; simp; omega⟩
  obtain ⟨i,hi'⟩ := h a (label z l).x (by intro he; simp [initial,he] at hi)
  obtain ⟨j,hj⟩ := h f (label z l).y (by intro he; simp [initial,he] at hi)
  exact supported_lift hn hz hi' hj

def coef (n : ℕ) (w : ℤ → ℝ) (s : ℕ) (p : ℂ) :=
  conj (coeff n w s p) * ((‖coeff n w s p‖^2 : ℝ) : ℂ)

def packet (n : ℕ) (w : ℤ → ℝ) (t : ℝ) (s : ℕ) (r : ℤ) :=
  ∑ p ∈ peaks n w s t, coef n w s p * p^r

def atom (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) (z : Pair) (d : Draw) (l : Pair) :=
  (initial a f c z l:ℂ)*packet n w t d.1 (label z l).v

def channel (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) (z l : Pair) (d : Draw) :=
  atom a f c w t z d (l-pick n z d)

def field (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) (z l : Pair) :=
  ∑ d ∈ draws n, channel a f c w t z l d

def common (n : ℕ) (w : ℤ → ℝ) (z l : Pair) := w (cyclicRep n (label z l).v)

theorem dual_packet (n : ℕ) (w : ℤ → ℝ) (t : ℝ) (s : ℕ) (r : ℤ) :
    w (cyclicRep n (r+s)) * (packet n w t s r).re =
      ∑ p ∈ peaks n w s t, dualTerm n w s p r := by
  rw [packet,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [coef,dualTerm,show conj (coeff n w s p)*((‖coeff n w s p‖^2:ℝ):ℂ)*p^r =
    (p^r*conj (coeff n w s p))*((‖coeff n w s p‖^2:ℝ):ℂ) by ring]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_assoc]

theorem dual_draw (hn : 0<n) (w : ℤ → ℝ) (t : ℝ) (r : ℤ) :
    ((draws n).card:ℝ)*dual n w t r =
      ∑ d ∈ draws n, w (cyclicRep n (r+d.1)) * (packet n w t d.1 r).re := by
  rw [draws,sum_product,card_product,card_range,card_range,dual,Nat.cast_mul]
  simp only [sum_const,nsmul_eq_mul,card_range,dual_packet,← mul_sum]
  field_simp

theorem atom_test (hn : 0<n) (hz : z ∈ slopes n)
    (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) (l : Pair) :
    ((draws n).card:ℝ)*(initial a f c z l * dual n w t (label z l).v) =
      ∑ d ∈ draws n, common n w z (l+pick n z d) * (atom a f c w t z d l).re := by
  rw [mul_left_comm,dual_draw hn,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [atom,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    common,v_add,pick_v hz,← cyclic_add]
  ring

variable {w : ℤ → ℝ} {t Y Q : ℝ}

theorem channel_shift (hn : 0<n) (hz : z ∈ slopes n) (hd : d ∈ draws n)
    (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :
    (∑ l ∈ lifts n, common n w z (l+pick n z d) * (atom a f c w t z d l).re) =
      ∑ l ∈ cover n, common n w z l * (channel a f c w t z l d).re := by
  let F (l : Pair) := common n w z (l+pick n z d) * (atom a f c w t z d l).re
  have he : (∑ l ∈ cover n, F (l + -pick n z d)) = ∑ l ∈ lifts n, F l := by
    apply translate
    intro l hl
    have h : initial a f c z l ≠ 0 := by intro hh; simp [F,atom,hh] at hl
    have hi := initial_lift hn hz h
    exact ⟨hi,by rw [sub_neg_eq_add]; exact in_cover hn hz hd hi⟩
  simpa only [F,channel,← sub_eq_add_neg,sub_add_cancel] using he.symm

theorem channel_test (hn : 0<n) (hz : z ∈ slopes n)
    (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :
    ((draws n).card:ℝ) * (∑ l ∈ lifts n, initial a f c z l * dual n w t (label z l).v) =
      ∑ l ∈ cover n, common n w z l * (field a f c w t z l).re := by
  simp_rw [mul_sum,atom_test hn hz,field,Complex.re_sum,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ hd => channel_shift hn hz hd a f c w t

def volume (n : ℕ) := ((slopes n).card:ℝ)*(lifts n).card*(draws n).card

theorem translated_test (L : Levels n Y Q t)
    (a f c : Vec n) (w : ℤ → ℝ) :
    volume n * mixedTest a f c (dual n w t) =
      ∑ z ∈ slopes n, ∑ l ∈ cover n, common n w z l * (field a f c w t z l).re := by
  have hs := sample_positive L.hn L.hk L.pos.le L.counts.cap
  rw [volume,← Nat.cast_mul,← card_product,← card_map makeLabel,mixedTest,average]
  change ((sample n).card:ℝ)*(draws n).card*(_ / (sample n).card) = _
  rw [mul_comm _ ((draws n).card:ℝ),mul_assoc,mul_div_cancel₀ _ hs.ne',
    sample,sum_map,sum_product,mul_sum]
  exact sum_congr rfl fun _ hz => channel_test L.hn hz a f c w t

def total (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :=
  ∑ z ∈ slopes n, ∑ l ∈ cover n, ‖field a f c w t z l‖^2

theorem total_lower (L : Levels n Y Q t) (hw : ∀ r, |w r|≤1)
    (hm : Y⁻¹ ≤ mixedTest a f c (dual n w t)) :
    (volume n * Y⁻¹)^2 ≤ ((slopes n).card:ℝ)*(cover n).card*total a f c w t := by
  have hy := L.pos
  have h := mul_le_mul_of_nonneg_left hm (show 0≤volume n by unfold volume; positivity)
  rw [translated_test L] at h
  refine (pow_le_pow_left₀ (by unfold volume; positivity) h 2).trans ?_
  let s := slopes n ×ˢ cover n
  let A (p : Pair × Pair) := common n w p.1 p.2
  let B (p : Pair × Pair) := (field a f c w t p.1 p.2).re
  have h1 := sum_mul_sq_le_sq_mul_sq s A B
  have h2 : ∑ p ∈ s, A p^2 ≤ (s.card:ℝ) := by
    calc
      _ ≤ ∑ _p ∈ s, (1:ℝ) := by
        refine sum_le_sum fun p _ => ?_
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hw _) 2).trans_eq (one_pow _)
      _ = _ := by simp
  have h3 : ∑ p ∈ s, B p^2 ≤ total a f c w t := by
    rw [sum_product,total]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  have h4 := h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
  simpa only [A,B,s,sum_product,card_product,Nat.cast_mul] using h4



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingCross -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {a f c : Vec n} {w : ℤ → ℝ} {z : Pair} {t Y Q : ℝ}

abbrev PairDraw := Draw × Draw
def pairs (n : ℕ) := draws n ×ˢ draws n

def displacement (n : ℕ) (z : Pair) (d : PairDraw) :=
  pick n z d.1 - pick n z d.2

def cross (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) (z : Pair) (d : PairDraw) :=
  ∑ l ∈ cover n, conj (channel a f c w t z l d.1) * channel a f c w t z l d.2

theorem cross_total (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :
    total a f c w t ≤ ∑ z ∈ slopes n, ∑ d ∈ pairs n, ‖cross a f c w t z d‖ := by
  refine sum_le_sum fun z _ => ?_
  have he : (∑ l ∈ cover n, (‖field a f c w t z l‖^2:ℝ)) =
      (∑ d ∈ pairs n, cross a f c w t z d).re := by
    simp only [cross,pairs,sum_product]
    conv_rhs =>
      enter [1,2,d]
      rw [sum_comm]
    conv_rhs => enter [1]; rw [sum_comm]
    rw [Complex.re_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj,mul_comm]
    congr 1
    simp only [field,map_sum]
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [he]
  exact (Complex.re_le_norm _).trans (norm_sum_le _ _)

theorem cross_shift (hn : 0<n) (hz : z ∈ slopes n) {d : PairDraw} (hd : d ∈ pairs n)
    (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :
    cross a f c w t z d =
      ∑ l ∈ zone n, conj (atom a f c w t z d.1 l) *
        atom a f c w t z d.2 (l+displacement n z d) := by
  let F (l : Pair) := conj (atom a f c w t z d.1 l) *
    atom a f c w t z d.2 (l+displacement n z d)
  have he : (∑ l ∈ cover n, F (l + -pick n z d.1)) = ∑ l ∈ zone n, F l := by
    apply translate
    intro l hl
    have h : initial a f c z l ≠ 0 := by intro hh; simp [F,atom,hh] at hl
    have hi := initial_lift hn hz h
    exact ⟨lift_in_zone hn hi,by rw [sub_neg_eq_add]; exact in_cover hn hz (mem_product.mp hd).1 hi⟩
  refine Eq.trans ?_ he
  refine sum_congr rfl fun l _ => ?_
  have h1 : l + -pick n z d.1 + displacement n z d = l-pick n z d.2 := by
    unfold displacement; abel
  rw [channel,channel]
  unfold F
  rw [h1,sub_eq_add_neg]

def A (a : Vec n) (z d : Pair) := dx a (label z d).x
def B (f : Vec n) (z d : Pair) := dx f (label z d).y
def C (c : Vec n) (z d : Pair) := dx c (label z d).u

theorem initial_pair (a f c : Vec n) (z d l : Pair) :
    (initial a f c z l:ℂ)*initial a f c z (l+d) =
      A a z d (label z l).x * B f z d (label z l).y * C c z d (label z l).u := by
  simp only [initial,Complex.ofReal_mul,A,B,C,dx_real,x_add,y_add,u_add]
  ring

def J (a f c : Vec n) (z d : Pair) (p q : ℂ) :=
  mixed n z (A a z d) (B f z d) (C c z d) (phase (turn q-turn p))

theorem phase_ratio {p q : ℂ} (hp : ‖p‖=1) (hq : ‖q‖=1) (i : ℤ) :
    phase (turn q-turn p)^i = conj (p^i) * q^i := by
  rw [sub_eq_add_neg,phase_add,phase_neg,phase_turn hp,phase_turn hq,mul_zpow,
    map_zpow₀,mul_comm]

theorem atom_expansion (hn : 0<n) (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ)
    (z l : Pair) (d : PairDraw) (D : Pair) :
    conj (atom a f c w t z d.1 l)*atom a f c w t z d.2 (l+D) =
      ∑ p ∈ peaks n w d.1.1 t, ∑ q ∈ peaks n w d.2.1 t,
        (conj (coef n w d.1.1 p)*coef n w d.2.1 q*q^(label z D).v) *
          onLift z (A a z D) (B f z D) (C c z D) (phase (turn q-turn p)) l := by
  rw [atom,atom,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,initial_pair]
  simp only [packet,map_sum,sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hm : 0<100*n := by omega
  have hp' := grid_unit hm (mem_filter.mp hp).1
  have hq' := grid_unit hm (mem_filter.mp hq).1
  rw [onLift,phase_ratio hp' hq',map_mul,v_add,zpow_add₀ (grid_ne hm (mem_filter.mp hq).1)]
  ring

theorem cross_expansion (hn : 0<n) (hz : z ∈ slopes n) {d : PairDraw} (hd : d ∈ pairs n)
    (a f c : Vec n) (w : ℤ → ℝ) (t : ℝ) :
    cross a f c w t z d =
      ∑ p ∈ peaks n w d.1.1 t, ∑ q ∈ peaks n w d.2.1 t,
        (conj (coef n w d.1.1 p)*coef n w d.2.1 q*q^(label z (displacement n z d)).v) *
          J a f c z (displacement n z d) p q := by
  rw [cross_shift hn hz hd]
  simp_rw [atom_expansion hn]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  simp only [J,mixed,mul_sum]


theorem coef_norm (n : ℕ) (w : ℤ → ℝ) (i : ℕ) (p : ℂ) :
    ‖coef n w i p‖ = ‖coeff n w i p‖^3 := by
  rw [coef,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  ring

def CoefBound (n : ℕ) (w : ℤ → ℝ) (t : ℝ) :=
  ∀ s, (∑ z ∈ peaks n w s t, ‖coeff n w s z‖^3) ≤ 1

theorem cross_bound (hn : 0<n) (hz : z ∈ slopes n) {d : PairDraw} (hd : d ∈ pairs n)
    (hw : CoefBound n w t) {M : ℝ} (hm : 0≤M)
    (h : ∀ p ∈ peaks n w d.1.1 t, ∀ q ∈ peaks n w d.2.1 t,
      ‖J a f c z (displacement n z d) p q‖ ≤ M) :
    ‖cross a f c w t z d‖ ≤ M := by
  rw [cross_expansion hn hz hd]
  refine (norm_sum_le _ _).trans ?_
  let wgt (i : ℕ) (p : ℂ) := ‖coeff n w i p‖^3
  calc
    _ ≤ ∑ p ∈ peaks n w d.1.1 t, ∑ q ∈ peaks n w d.2.1 t,
        wgt d.1.1 p * (wgt d.2.1 q * M) := by
      refine sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      have hq' := grid_unit (by omega : 0<100*n) (mem_filter.mp hq).1
      simp only [norm_mul,norm_zpow,hq',one_zpow,one_mul,RCLike.norm_conj,coef_norm,wgt,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h p hp q hq)
        (by positivity)) (by positivity)
    _ ≤ _ := by
      simp only [← mul_sum,← sum_mul,wgt]
      exact (mul_le_of_le_one_left (by positivity) (hw _)).trans
        (mul_le_of_le_one_left hm (hw _))



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingBadDefs -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Classical

def Bads (n : ℕ) (Y : ℝ) :=
  (slopes n).filter fun z => ¬ Regular n Y z

def BadShift (n : ℕ) (Y : ℝ) (a : Vec n) (m : Pair → ℕ) :=
  (slopes n ×ˢ side n).filter fun p => ¬ Clean n Y (m p.1) (dx a p.2)

structure Counts (n : ℕ) (Y : ℝ) : Prop where
  slopes_bad : ((Bads n Y).card:ℝ) ≤ ((slopes n).card:ℝ)/Y^20
  shift_bad : ∀ (a : Vec n) (m : Pair → ℕ), Small a →
    (m=orderA ∨ m=orderB ∨ m=orderC) →
    ((BadShift n Y a m).card:ℝ) ≤ (n:ℝ)*(slopes n).card/Y^20

def CountsGoal := ∀ {n : ℕ} {Y Q t : ℝ}, Levels n Y Q t → Counts n Y

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingLine -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Cube
variable {z : Pair}

def Linear (n : ℕ) (g : Pair → ℤ) : Prop :=
  ∃ a b : ℤ, a.gcd b=1 ∧ K n^2 ≤ (a:ℝ)^2+(b:ℝ)^2 ∧
    ∀ l, g l = a*l.1+b*l.2

def axisX (z l : Pair) := (label z l).x
def axisY (z l : Pair) := (label z l).y
def axisU (z l : Pair) := (label z l).u

theorem linear_axes (hz : z ∈ slopes n) :
    Linear n (axisX z) ∧ Linear n (axisY z) ∧ Linear n (axisU z) := by
  classical
  have hg := (mem_filter.mp hz).2.2.1
  have hs := (slope_bounds hz).2.1
  rw [modulus_real,lengthSq] at hs
  refine ⟨⟨z.1,z.2,hg,hs,fun _ => rfl⟩,⟨-z.2,z.1,?_,?_,?_⟩,⟨z.1,-z.2,?_,?_,?_⟩⟩
  · rw [Int.gcd_comm]
    change z.1.natAbs.gcd (-z.2).natAbs = 1
    rw [Int.natAbs_neg]
    exact hg
  · rw [Int.cast_neg,neg_sq,add_comm]
    exact hs
  · intro l; simp only [axisY,label,Label.y]; ring
  · change z.1.natAbs.gcd (-z.2).natAbs = 1
    rw [Int.natAbs_neg]
    exact hg
  · rw [Int.cast_neg,neg_sq]
    exact hs
  · intro l; simp only [axisU,label,Label.u]; ring

theorem linear_count {α : Type} (hn : 0<n) {s : Finset α} {F : α → Pair}
    (hi : Set.InjOn F s) (hs : ∀ p ∈ s, F p ∈ box ⌊200*radius n⌋₊)
    {g : Pair → ℤ} (hg : Linear n g) {r : ℤ} (he : ∀ p ∈ s, g (F p)=r) :
    (s.card:ℝ)*K n ≤ 2000*radius n := by
  obtain ⟨a,b,hg,hk,hf⟩ := hg
  let R := 200*radius n
  let A := 800*radius n/K n
  have hp : 0<K n := by unfold K; positivity
  have hρ : K n ≤ radius n :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hA : 0≤A := by unfold A radius; positivity
  have hR : 0≤R := by unfold R radius; positivity
  have hh (p : α) (h : p ∈ s) :
      |((F p).1:ℝ)| ≤ R ∧ |((F p).2:ℝ)| ≤ R := by
    obtain ⟨h1,h2⟩ := mem_product.mp (hs p h)
    exact ⟨real_side hR h1,real_side hR h2⟩
  have hbig (a : ℤ) (ha : K n ≤ 2*|(a:ℝ)|) :
      a≠0 ∧ (1:ℝ)*(2*R) ≤ |(a:ℝ)| * A := by
    constructor
    · rintro rfl
      simp at ha
      linarith
    · unfold A R
      rw [← mul_div_assoc,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right ha (hp.le.trans hρ)]
  have hcost : (s.card:ℝ) ≤ 2*A+1 := by
    by_cases ha : K n ≤ 2*|(a:ℝ)|
    · obtain ⟨ha,hbig⟩ := hbig _ ha
      refine line_fiber (X:=fun p => (F p).1) (Y:=fun p => (F p).2) (b:=b) (r:=r)
        ha (fun _ hp _ hq h => hi hp hq h) (fun p h => (hf _).symm.trans (he p h))
        (fun p h => (hh p h).2) hA ?_
      rwa [hg,Nat.cast_one]
    · have hb : K n ≤ 2*|(b:ℝ)| := by
        by_contra! h
        have ht1 := pow_lt_pow_left₀ (lt_of_not_ge ha) (by positivity) (by decide : (2:ℕ)≠0)
        have ht2 := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ)≠0)
        rw [mul_pow,sq_abs] at ht1 ht2
        linarith only [hk,ht1,ht2,sq_nonneg (K n)]
      obtain ⟨hb,hbig⟩ := hbig _ hb
      refine line_fiber (X:=fun p => (F p).2) (Y:=fun p => (F p).1) (b:=a) (r:=r)
        hb (fun _ hp _ hq h => hi hp hq
          (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun p h => (add_comm _ _).trans ((hf _).symm.trans (he p h)))
        (fun p h => (hh p h).1) hA ?_
      rwa [Int.gcd_comm,hg,Nat.cast_one]
  have hA' : A*K n = 800*radius n := div_mul_cancel₀ _ hp.ne'
  linarith only [mul_le_mul_of_nonneg_right hcost hp.le,hA',hρ,hp]

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingPool -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

variable {z : Pair} {d : PairDraw} {Y Q t : ℝ}

abbrev Data := Pair × PairDraw
def pool (n : ℕ) := slopes n ×ˢ pairs n
def key (n : ℕ) (p : Data) : Tuple :=
  (p.1,pick n p.1 p.2.2,displacement n p.1 p.2)

theorem displacement_size (hn : 0<n) (hz : z ∈ slopes n) (hd : d ∈ pairs n) :
    displacement n z d ∈ box ⌊200*radius n⌋₊ := by
  have hρ := radius_one hn
  have hp : 0 ≤ 60*radius n := by linarith
  have hi (x y : ℤ) (hx : x ∈ side ⌊60*radius n⌋₊) (hy : y ∈ side ⌊60*radius n⌋₊) :
      x-y ∈ side ⌊200*radius n⌋₊ := by
    apply in_side
    rw [Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith only [hρ,real_side hp hx,real_side hp hy])
  obtain ⟨h1,h2⟩ := mem_product.mp (pick_size hn hz (mem_product.mp hd).1)
  obtain ⟨h3,h4⟩ := mem_product.mp (pick_size hn hz (mem_product.mp hd).2)
  exact mem_product.mpr ⟨hi _ _ h1 h3,hi _ _ h2 h4⟩

theorem key_inj (n : ℕ) : Set.InjOn (key n) (pool n) := by
  rintro ⟨z,d,e⟩ h ⟨z',d',e'⟩ h' he
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨rfl,he,hde⟩ := he
  obtain ⟨hz,h⟩ := mem_product.mp h
  obtain ⟨hd,hb⟩ := mem_product.mp h
  obtain ⟨hd',hb'⟩ := mem_product.mp (mem_product.mp h').2
  have h1 : e=e' := pick_inj hz hb hb' he
  subst e'
  have h2 : d=d' := pick_inj hz hd hd' (sub_left_inj.mp hde)
  rw [h2]

def lookup (n : ℕ) (g : Pair → Pair → ℤ) (p : Data) : (Pair × ℤ) × Draw :=
  ((p.1,g p.1 (displacement n p.1 p.2)),p.2.2)

def pre (n : ℕ) (g : Pair → Pair → ℤ) (T : Finset (Pair × ℤ)) : Finset Data :=
  (pool n).filter fun p => (lookup n g p).1 ∈ T

theorem pre_fiber {s : Finset Data} (hn : 0<n) (hs : s ⊆ pool n)
    {g : Pair → Pair → ℤ} (hg : ∀ z ∈ slopes n, Linear n (g z))
    (q : (Pair × ℤ) × Draw) :
    ((s.filter fun p => lookup n g p=q).card:ℝ) ≤ 2000*((draws n).card:ℝ)/n := by
  set T := s.filter fun p => lookup n g p=q
  by_cases hT : T.Nonempty
  · let F := fun p : Data => displacement n p.1 p.2
    have h1 (p : Data) (hp : p ∈ T) : p ∈ pool n ∧ p.1=q.1.1 ∧ p.2.2=q.2 ∧ g q.1.1 (F p)=q.1.2 := by
      have h := (mem_filter.mp hp).2
      rw [← h]
      exact ⟨hs (mem_filter.mp hp).1,rfl,rfl,rfl⟩
    have h2 (p : Data) (hp : p ∈ T) : q.1.1 ∈ slopes n := by
      rw [← (h1 p hp).2.1]
      exact (mem_product.mp (h1 p hp).1).1
    have hi : Set.InjOn F T := by
      intro p hp p' hp' he
      obtain ⟨hp0,hp1,hp2,_⟩ := h1 p hp
      obtain ⟨hp0',hp1',hp2',_⟩ := h1 p' hp'
      apply key_inj n hp0 hp0'
      exact Prod.ext (hp1.trans hp1'.symm)
        (Prod.ext (by change pick n p.1 p.2.2 = pick n p'.1 p'.2.2; rw [hp1,hp1',hp2,hp2']) he)
    have hsize (p : Data) (hp : p ∈ T) : F p ∈ box ⌊200*radius n⌋₊ :=
      displacement_size hn (mem_product.mp (h1 p hp).1).1 (mem_product.mp (h1 p hp).1).2
    obtain ⟨p₀,hp₀⟩ := hT
    have ht := linear_count hn hi hsize (hg _ (h2 p₀ hp₀)) (r:=q.1.2)
      (fun p hp => (h1 p hp).2.2.2)
    rw [le_div_iff₀ (by positivity),← scale_product n hn]
    linarith only [draw_card hn,mul_le_mul_of_nonneg_right ht
      (show 0≤radius n by unfold radius; positivity)]
  · rw [not_nonempty_iff_eq_empty.mp hT,card_empty,Nat.cast_zero]
    positivity

theorem pre_count (L : Levels n Y Q t)
    {g : Pair → Pair → ℤ} (hg : ∀ z ∈ slopes n, Linear n (g z))
    {T : Finset (Pair × ℤ)} (hT : (T.card:ℝ) ≤ (n:ℝ)*(slopes n).card/Y^20) :
    ((pre n g T).card:ℝ) ≤ 2000*((pool n).card:ℝ)/Y^20 := by
  let U : Finset ((Pair × ℤ) × Draw) := T ×ˢ draws n
  have hmap : Set.MapsTo (lookup n g) (pre n g T) U := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨h2,(mem_product.mp (mem_product.mp h1).2).2⟩
  have hn := L.hn
  have hy := L.pos
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ T ×ˢ draws n, 2000*((draws n).card:ℝ)/n :=
      sum_le_sum fun _ _ => pre_fiber hn (filter_subset _ _) hg _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT
        (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
      rw [pool,pairs,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
      field_simp

def missed (n : ℕ) (Y : ℝ) (a f c : Vec n) : Finset Data :=
  Bads n Y ×ˢ pairs n ∪ pre n axisX (BadShift n Y a orderA) ∪
    pre n axisY (BadShift n Y f orderB) ∪ pre n axisU (BadShift n Y c orderC)

theorem missed_card (L : Levels n Y Q t) (C : Counts n Y)
    {a f c : Vec n} (ha : Small a) (hf : Small f) (hc : Small c) :
    ((missed n Y a f c).card:ℝ) ≤ 6001*((pool n).card:ℝ)/Y^20 := by
  have hs : (((Bads n Y) ×ˢ pairs n).card:ℝ) ≤ ((pool n).card:ℝ)/Y^20 := by
    rw [pool,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right C.slopes_bad (Nat.cast_nonneg _)).trans_eq (by ring)
  have hA := pre_count L (g:=axisX) (fun _ h => (linear_axes h).1)
    (C.shift_bad a orderA ha (Or.inl rfl))
  have hB := pre_count L (g:=axisY) (fun _ h => (linear_axes h).2.1)
    (C.shift_bad f orderB hf (Or.inr (Or.inl rfl)))
  have hC := pre_count L (g:=axisU) (fun _ h => (linear_axes h).2.2)
    (C.shift_bad c orderC hc (Or.inr (Or.inr rfl)))
  have hU (s t : Finset Data) : ((s∪t).card:ℝ) ≤ (s.card:ℝ)+t.card :=
    by exact_mod_cast card_union_le s t
  unfold missed
  refine (hU _ _).trans ((add_le_add ((hU _ _).trans (add_le_add
    ((hU _ _).trans (add_le_add hs hA)) hB)) hC).trans_eq ?_)
  ring



end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingTrivial -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

open Recovery
variable {z : Pair} {a f c : Vec n} {w : ℤ → ℝ} {t : ℝ}

theorem dx_l1 (ha : Small a) (s : ℤ) : (∑ x ∈ side n, ‖dx a s x‖) ≤ n := by
  have hshift : (∑ x ∈ side n, ‖signal a (x+s)‖^2) ≤ n := by
    let v : Finset ℤ := (side n).image (fun x => x+s)
    have hi : Set.InjOn (fun x => x+s) (side n) := fun _ _ _ _ h => add_right_cancel h
    rw [← sum_image (f:=fun x => ‖signal a x‖^2) hi]
    have hu : (∑ x ∈ v∪side n, ‖signal a x‖^2) = size n (signal a) := by
      symm
      exact sum_subset subset_union_right fun x _ hx => by simp [signal_supp a x hx]
    exact (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)).trans
      (hu.le.trans (signal_size ha))
  have h1 : (∑ x ∈ side n, ‖dx a s x‖)^2 ≤ (n:ℝ)^2 := by
    simp only [dx,diff,norm_mul,RCLike.norm_conj]
    rw [sq (n:ℝ)]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul hshift (signal_size ha) (by positivity) (by positivity))
  exact le_of_sq_le_sq h1 (Nat.cast_nonneg _)

theorem dx_abs (hf : Bounded f 1) (s x : ℤ) : ‖dx f s x‖ ≤ 1 := by
  rw [dx_real,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (value_le hf x)).trans (value_le hf _)

theorem j_bound (hn : 0<n) (hz : z ∈ slopes n) (ha : Small a)
    (hf : Bounded f 1) (hc : Bounded c 1) (d : Pair) (p q : ℂ) :
    ‖J a f c z d p q‖ ≤ 2000*radius n^2 := by
  have hρ : 0 ≤ radius n := zero_le_one.trans (radius_one hn)
  have hk : 0<K n := by unfold K; positivity
  have hx := (linear_axes hz).1
  have hs (r : ℤ) : (((zone n).filter fun l => axisX z l = r).card:ℝ) ≤ 2000*radius n/K n := by
    rw [le_div_iff₀ hk]
    refine linear_count (F:=id) hn (fun _ _ _ _ h => h) ?_ hx (fun _ h => (mem_filter.mp h).2)
    intro l hl
    have hh := (mem_filter.mp hl).1
    have hsub : side ⌊10*radius n⌋₊ ⊆ side ⌊200*radius n⌋₊ := by
      intro x h
      rw [mem_real_side] at h ⊢
      exact h.trans (Nat.floor_mono (by linarith only [hρ]))
    exact product_subset_product hsub hsub hh
  have hb := Cube.flat_bound (zone n) (axisX z) hs (side n) (fun x => ‖A a z d x‖)
    (fun x _ => norm_nonneg _)
    (fun l _ h => by simp [A,dx,diff,signal_supp a _ h])
  rw [J,mixed]
  refine (norm_sum_le _ _).trans (le_trans ?_ (hb.trans ?_))
  · refine sum_le_sum fun l _ => ?_
    simp only [onLift,norm_mul,norm_zpow,phase_norm,one_zpow,mul_one]
    exact (mul_le_of_le_one_right (by positivity) (dx_abs hc _ _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (dx_abs hf _ _))
  · refine (mul_le_mul_of_nonneg_left (dx_l1 ha (label z d).x) (by positivity)).trans_eq ?_
    rw [← scale_product n hn]
    field_simp

theorem cross_trivial (hn : 0<n) (hz : z ∈ slopes n) {d : PairDraw} (hd : d ∈ pairs n)
    (ha : Small a) (hf : Bounded f 1) (hc : Bounded c 1) (hw : CoefBound n w t) :
    ‖cross a f c w t z d‖ ≤ 2000*radius n^2 :=
  cross_bound hn hz hd hw (by positivity) (fun p _ q _ => j_bound hn hz ha hf hc _ p q)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingSuccess -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

variable {a f c : Vec n} {w : ℤ → ℝ} {z : Pair} {Y Q t : ℝ}

theorem j_active {p q : ℂ} {d : Pair} (hJ : J a f c z d p q ≠ 0) :
    (label z d).x ∈ side n ∧ (label z d).y ∈ side n ∧ (label z d).u ∈ side n := by
  refine ⟨?_,?_,?_⟩
  · by_contra h
    simp [J,mixed,onLift,A,dx_zero h] at hJ
  · by_contra h
    simp [J,mixed,onLift,B,dx_zero h] at hJ
  · by_contra h
    simp [J,mixed,onLift,C,dx_zero h] at hJ

theorem push_box (hn : 0<n) {x : Pair} {r : ℝ} (hr : r≤1000)
    (h : x ∈ box ⌊r*radius n⌋₊) : x ∈ box ⌊1000*radius n⌋₊ := by
  have hi : side ⌊r*radius n⌋₊ ⊆ side ⌊1000*radius n⌋₊ := by
    intro x hx
    rw [mem_real_side] at hx ⊢
    exact hx.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hr
      (zero_le_one.trans (radius_one hn))))
  exact product_subset_product hi hi h

theorem good_j (L : Levels n Y Q t) (hw : ∀ r ∉ side (2*n), w r=0)
    (hz : z ∈ slopes n) {d : PairDraw} (hd : d ∈ pairs n)
    (hm : (z,d) ∉ missed n Y a f c)
    {p q : ℂ} (hp : p ∈ peaks n w d.1.1 t) (hq : q ∈ peaks n w d.2.1 t)
    (hJ : radius n^2/Y^10 < ‖J a f c z (displacement n z d) p q‖) :
    Good a f c w t Q (key n (z,d)) := by
  classical
  have hy := L.pos
  have hJ0 := norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hJ)
  obtain ⟨hx,hy',hu⟩ := j_active hJ0
  have hpool : (z,d) ∈ pool n := mem_product.mpr ⟨hz,hd⟩
  simp only [missed,mem_union,not_or] at hm
  have hr : Regular n Y z := by
    by_contra h'
    exact hm.1.1.1 (mem_product.mpr ⟨mem_filter.mpr ⟨hz,h'⟩,hd⟩)
  have hA : Clean n Y (orderA z) (A a z (displacement n z d)) := by
    by_contra h'
    exact hm.1.1.2 (mem_filter.mpr ⟨hpool,mem_filter.mpr ⟨mem_product.mpr ⟨hz,hx⟩,h'⟩⟩)
  have hB : Clean n Y (orderB z) (B f z (displacement n z d)) := by
    by_contra h'
    exact hm.1.2 (mem_filter.mpr ⟨hpool,mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy'⟩,h'⟩⟩)
  have hC : Clean n Y (orderC z) (C c z (displacement n z d)) := by
    by_contra h'
    exact hm.2 (mem_filter.mpr ⟨hpool,mem_filter.mpr ⟨mem_product.mpr ⟨hz,hu⟩,h'⟩⟩)
  obtain ⟨u,hu',v,hv,r,hr',hal⟩ := extract L hz hr (dx_support _ _) (dx_support _ _)
    (dx_support _ _) hA hB hC hJ.le
  obtain ⟨_,hu1,hu2⟩ := lower_amp L hu'
  obtain ⟨_,hv1,hv2⟩ := lower_amp L hv
  obtain ⟨_,hr1,hr2⟩ := lower_amp L hr'
  have h1 : (label z (pick n z d.2+displacement n z d)).v = signed n d.1.1 := by
    rw [displacement,add_sub_cancel,pick_v hz]
  have h2 := pick_v hz d.2
  obtain ⟨hp0,hp1,hp2⟩ := fourth_peak L hw (mem_product.mp (mem_product.mp hd).1).1 hp
  obtain ⟨hq0,hq1,hq2⟩ := fourth_peak L hw (mem_product.mp (mem_product.mp hd).2).1 hq
  refine ⟨hz,push_box L.hn (by norm_num : (60:ℝ) ≤ 1000)
    (pick_size L.hn hz (mem_product.mp hd).2),
    push_box L.hn (by norm_num : (200:ℝ)≤1000) (displacement_size L.hn hz hd),
    hx,hy',hu,?_,?_,?_⟩
  · simp only [key,h1,hp0]
  · simp only [key,h2,hq0]
  · dsimp only [key]
    rw [h1,h2]
    exact ⟨u,v,r,p,q,hu1,hv1,hr1,hp1,hq1,hu2,hv2,hr2,hp2,hq2,hal⟩

open Classical in
def winners (n : ℕ) (a f c : Vec n) (w : ℤ → ℝ) (t Q : ℝ) :=
  (pool n).filter fun p => Good a f c w t Q (key n p)

theorem cross_small (L : Levels n Y Q t) (hw : ∀ r ∉ side (2*n), w r=0)
    (hc : CoefBound n w t) {p : Data} (hp : p ∈ pool n)
    (hm : p ∉ missed n Y a f c) (hb : p ∉ winners n a f c w t Q) :
    ‖cross a f c w t p.1 p.2‖ ≤ radius n^2/Y^10 := by
  classical
  have hy := L.pos
  obtain ⟨hz,hd⟩ := mem_product.mp hp
  refine cross_bound L.hn hz hd hc (by positivity) ?_
  exact fun _ hp' _ hq' => le_of_not_gt fun hJ =>
    hb (mem_filter.mpr ⟨hp,good_j L hw hz hd hm hp' hq' hJ⟩)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingNumerical -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

theorem normalize {S P H V T C Y : ℝ} (hy : 50000 ≤ Y)
    (hs : 0<S) (hh : 0<H) (ht : 0≤T)
    (hc : C ≤ 50000*H^2) (hv : S*P*H^4 ≤ V^2) (hd : (V*Y⁻¹)^2 ≤ S*C*T) :
    P*H^2/Y^3 ≤ T := by
  have hy0 : 0<Y := by linarith
  have hc' : C ≤ Y*H^2 := hc.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))
  have h1 := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hs.le) ht)
  rw [← div_eq_mul_inv,div_pow,div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<S*H^2 by positivity)
  linarith only [hv,h1]

theorem winner_count {P H W M T Y : ℝ} (hy : 10^100 ≤ Y)
    (hp : 0<P) (hh : 0<H)
    (hm : M ≤ 6001*P/Y^20) (hl : P*H^2/Y^3 ≤ T)
    (hu : T ≤ P*(H^2/Y^10) + (W+M)*(2000*H^2)) :
    P/Y^4 ≤ W := by
  have hy0 : 0<Y := by linarith
  have hy1 : 1≤Y := by linarith
  by_contra! h
  have hm' : M ≤ 6001*P / Y^4 :=
    hm.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hy1 (by decide)))
  have ht : P*(H^2/Y^10) ≤ P*H^2/Y^4 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hy1 (by decide))
  have hc : T ≤ 13000000*P*H^2/Y^4 := by
    have hh' := mul_le_mul_of_nonneg_right (add_le_add h.le hm')
      (show 0≤2000*H^2 by positivity)
    refine hu.trans ((add_le_add ht hh').trans ?_)
    field_simp
    nlinarith only [show 0<P*H^2 by positivity]
  have h1 := hl.trans hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : 13000000<Y := by linarith only [hy]
  linarith only [h1,mul_lt_mul_of_pos_right h2 (show 0<P*H^2*Y^3 by positivity)]

set_option maxRecDepth 4096 in
theorem scale_final {K H S D Y Q : ℝ} (hy : 6000≤Y) (hs : 0≤S) (hd : H^2 ≤ D)
    (hk : K^2 ≤ 4*Y*S) (hq : Y^100 ≤ Q) :
    K^2*H^4/Q ≤ S*(D*D)/Y^4 := by
  have hy0 : 0 < Y := by linarith
  have hy1 : 1 ≤ Y := by linarith
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hd' : H^4 ≤ D*D := by
    rw [← sq,show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hd _
  have he : 4*Y*Y^4 ≤ Q := by
    calc
      _ ≤ Y*Y*Y^4 := by gcongr; linarith only [hy]
      _ = Y^6 := by ring
      _ ≤ Y^100 := pow_le_pow_right₀ hy1 (by decide)
      _ ≤ Q := hq
  rw [div_le_div_iff₀ hq0 (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hk hd' (by positivity) (by positivity))
    (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ S*(D*D) by
    exact mul_nonneg hs (mul_self_nonneg D))]

end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingBadOrders -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

/-! Q4. Use the translated grid bound on every slope at each fixed shift. -/

open Classical
variable {n : ℕ} {Y Q t : ℝ} {m : Pair → ℕ}

theorem regular_most (h : Levels n Y Q t) :
    ((Bads n Y).card:ℝ) ≤ ((slopes n).card:ℝ)/Y^20 := by
  have hy := h.pos
  have ht : 0 < Y^30 := by positivity
  have hx := Packet.small_count h.counts (f:=Packet.detDiff) (.inr (.inl rfl)) ht
  have hz := Packet.small_count h.counts (f:=Packet.detProd) (.inl rfl) ht
  have he : ((Bads n Y).card:ℝ)*Y^30 ≤ 80*Y^3*(slopes n).card := by
    refine (mul_le_mul_of_nonneg_right (Packet.filter_split
      (q:=fun z => (Packet.detDiff z:ℝ)*Y^30 < K n^2)
      (r:=fun z => (Packet.detProd z:ℝ)*Y^30 < K n^2) ?_) ht.le).trans ?_
    · intro z _ hh
      unfold Regular at hh
      by_contra! h'
      exact hh h'
    · linarith only [hx,hz]
  have hh : 80*Y^3 ≤ Y^10 := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.y] : 80 ≤ Y) (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h.counts.one (by decide)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Y^10)
  linarith only [he,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (slopes n).card)]

theorem packet_orders (h : Levels n Y Q t) (hm : m=orderA ∨ m=orderB ∨ m=orderC) :
    Packet.Conclusion n (slopes n) m (Y^30) := by
  have hp (f g : Pair → ℕ) (hf : Packet.Elementary f) (hg : Packet.Elementary g) :
      Packet.Conclusion n (slopes n) (fun z => f z*g z) (Y^30) :=
    Packet.recovery_packet h.packet hf hg (fun _ hz => Nat.mul_pos
      (Packet.elementary_range hf h.hk hz).1 (Packet.elementary_range hg h.hk hz).1)
      (fun _ _ => dvd_refl _)
  rcases hm with rfl | rfl | rfl
  · exact hp Packet.detProd modulus (.inl rfl) (.inr (.inr rfl))
  · exact hp Packet.detDiff modulus (.inr (.inl rfl)) (.inr (.inr rfl))
  · exact hp Packet.detDiff Packet.detProd (.inr (.inl rfl)) (.inl rfl)

def dirty (n : ℕ) (Y : ℝ) (m : Pair → ℕ) (f : ℤ → ℂ) :=
  (slopes n).filter fun z => ¬ Clean n Y (m z) f

theorem packet_arith {A C : ℝ} (h : Levels n Y Q t) (ha : 0 ≤ A)
    (he : A*(Y^1000)⁻¹ ≤ C/(Y^30)^100) : A*Y^30 ≤ C := by
  have hy := h.pos
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),← pow_mul] at he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Y^1000)
  rw [mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.counts.one
    (by decide : 30+1000 ≤ (30*100:ℕ))) ha).trans he

theorem residual_uniform (hn : 0 < n) (f : ℤ → ℂ) {τ B : ℝ} (hτ : 0 < τ)
    (hb : 200*τ ≤ B) :
    ∀ z : ℂ, ‖z‖=1 → ‖Packet.ft n (residual n f τ) z‖ ≤ B :=
  fun _ hz => (residual_small hn f hτ hz).trans hb

theorem for_threshold (h : Levels n Y Q t) (f : ℤ → ℂ) :
    ∀ z : ℂ, ‖z‖=1 →
      ‖Packet.ft n (residual n f (threshold Y)) z‖ ≤ ((Y^30)^1000000)⁻¹ := by
  have hy := h.pos
  have hy' : 200 ≤ Y := by linarith only [h.y]
  refine @residual_uniform n h.hn f (threshold Y) (((Y^30)^1000000)⁻¹) ?_ ?_
  · unfold threshold
    positivity
  · exact threshold_small hy'

-- The binder-name linter unfolds the 100000000th power at this declaration.
set_option maxRecDepth 100000 in
theorem clean_most (h : Levels n Y Q t) (hm : m=orderA ∨ m=orderB ∨ m=orderC)
    {f : ℤ → ℂ} (hf : Budget n Y f) :
    ((dirty n Y m f).card:ℝ)*Y^30 ≤ (slopes n).card := by
  let g := residual n f (threshold Y)
  have hex (z : Pair) : ∃ x : ℂ, ‖x‖=1 ∧
      (z ∈ dirty n Y m f → (Y^1000)⁻¹ ≤ Packet.energy n g (m z) x) := by
    by_cases h' : z ∈ dirty n Y m f
    · have he : ¬ Tiny n Y g (m z) := fun he => (mem_filter.mp h').2 ⟨hf,he⟩
      unfold Tiny at he
      push Not at he
      obtain ⟨x,hx,he⟩ := he
      exact ⟨x,hx,fun _ => he.le⟩
    · exact ⟨1,norm_one,fun h'' => (h' h'').elim⟩
  choose x hu he using hex
  have hb : (∑ r ∈ side (2*n), ‖g r‖^2) ≤ n*(Y^30)^2 := by
    refine (hf.residual h.hn _).trans ?_
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.counts.one (by decide)) (Nat.cast_nonneg _)
  have hh := packet_orders h hm g hb (for_threshold h f) x hu
  apply packet_arith h (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hh)


end IndependentPowerAudit.Coupling

end

end

/-! ## CouplingBad -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

/-! Q4. Count failures of the norm and residual requirements jointly. -/

open Classical Recovery
variable {n : ℕ} {Y Q t : ℝ} {m : Pair → ℕ}

theorem clean_or_charge (h : Levels n Y Q t) (hm : m=orderA ∨ m=orderB ∨ m=orderC)
    (f : ℤ → ℂ) :
    ((dirty n Y m f).card:ℝ)*Y^30*n ≤ ((slopes n).card:ℝ)*(n+size (2*n) f) := by
  have hy := h.pos
  have hh : 0 ≤ size (2*n) f := by unfold size; positivity
  by_cases hf : Budget n Y f
  · exact (mul_le_mul_of_nonneg_right (clean_most h hm hf) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) (Nat.cast_nonneg _))
  · have hq : n*Y^40 ≤ size (2*n) f := le_of_not_ge hf
    have he : Y^30*n ≤ size (2*n) f := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.counts.one
        (by decide : 30 ≤ (40:ℕ))) (Nat.cast_nonneg _)).trans hq
    rw [mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (he.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by positivity) (Nat.cast_nonneg _)

theorem dx_sum {a : Vec n} (ha : Small a) :
    ∑ s ∈ side n, size (2*n) (dx a s) ≤ (5*(n:ℝ))^2 := by
  have hs : side n ⊆ side (4*n) := fun _ hx => by
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  exact (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => by unfold size; positivity)).trans (diff_total (input_signal ha))

theorem shift_count (h : Levels n Y Q t) (hm : m=orderA ∨ m=orderB ∨ m=orderC)
    {a : Vec n} (ha : Small a) :
    ((BadShift n Y a m).card:ℝ) ≤ (n:ℝ)*(slopes n).card/Y^20 := by
  have hy := h.pos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h.hn
  have he : ((BadShift n Y a m).card:ℝ) =
      ∑ s ∈ side n, ((dirty n Y m (dx a s)).card:ℝ) := by
    simp only [BadShift,dirty,← sum_boole,sum_product]
    rw [sum_comm]
  have hb := sum_le_sum (s:=side n) (fun s _ => clean_or_charge h hm (dx a s))
  rw [← sum_mul,← sum_mul,← he,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,side_card] at hb
  push_cast at hb
  have hx : (2*(n:ℝ)+1)*n + (∑ s ∈ side n, size (2*n) (dx a s)) ≤ 28*(n:ℝ)^2 := by
    nlinarith only [dx_sum ha,hn]
  have hq : 28 ≤ Y^10 := by
    exact (show 28 ≤ Y by linarith only [h.y]).trans (le_self_pow₀ h.counts.one (by decide))
  have h1 := hb.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Y^10*(n:ℝ))
  linarith only [h1,mul_le_mul_of_nonneg_right hq
    (show 0 ≤ (n:ℝ)^2*(slopes n).card by positivity)]

theorem counts : CountsGoal := by
  intro n Y Q t h
  exact ⟨regular_most h,fun _ _ ha hm => shift_count h hm ha⟩


end IndependentPowerAudit.Coupling

end

end

/-! ## Coupling -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Coupling

variable {n : ℕ}

variable {Y Q t : ℝ} {a f c : Vec n} {w : ℤ → ℝ}

theorem sum_if_cost {α : Type} [DecidableEq α] (s T : Finset α)
    {x : ℝ} (hx : 0≤x) :
    (∑ p ∈ s, if p∈T then x else 0) ≤ T.card*x := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hp => (mem_filter.mp hp).2))) hx

theorem total_upper (L : Levels n Y Q t) (ha : Small a) (hf : Bounded f 1)
    (hc : Bounded c 1) (hs : ∀ r ∉ side (2*n), w r=0)
    (hw : CoefBound n w t) :
    total a f c w t ≤ (pool n).card*(radius n^2/Y^10) +
      (((winners n a f c w t Q).card:ℝ)+(missed n Y a f c).card)*(2000*radius n^2) := by
  let W := winners n a f c w t Q
  let M := missed n Y a f c
  let B := 2000*radius n^2
  have hb : 0≤B := by unfold B; positivity
  have hy := L.pos
  have he (p : Data) (hp : p ∈ pool n) :
      ‖cross a f c w t p.1 p.2‖ ≤ radius n^2/Y^10 +
        ((if p∈W then B else 0) + (if p∈M then B else 0)) := by
    have h1 := cross_trivial L.hn (mem_product.mp hp).1 (mem_product.mp hp).2 ha hf hc hw
    change _ ≤ B at h1
    by_cases hW : p∈W
    · rw [ite_eq_left hW]
      exact le_add_of_nonneg_of_le (by positivity)
        (le_add_of_le_of_nonneg h1 (by split <;> positivity))
    rw [ite_eq_right hW,zero_add]
    by_cases hM : p∈M
    · rw [ite_eq_left hM]
      exact le_add_of_nonneg_of_le (by positivity) h1
    rw [ite_eq_right hM,add_zero]
    exact cross_small L hs hw hp hM hW
  have h := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hpool : (∑ z ∈ slopes n, ∑ d ∈ pairs n, ‖cross a f c w t z d‖) =
      ∑ p ∈ pool n, ‖cross a f c w t p.1 p.2‖ := by rw [pool,sum_product]
  refine ((cross_total a f c w t).trans_eq hpool).trans (h.trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (add_le_add (sum_if_cost _ W hb) (sum_if_cost _ M hb))

theorem pool_estimate (L : Levels n Y Q t) :
    (0:ℝ)<(slopes n).card ∧ (0:ℝ)<(pool n).card ∧
    K n^2 * radius n^4/Q ≤ ((pool n).card:ℝ)/Y^4 := by
  have hk := slopes_lower n L.hn L.hk L.pos.le L.counts.cap
  have hd := draw_card L.hn
  have hh : 0 < radius n := zero_lt_one.trans_le (radius_one L.hn)
  have hs := pos_of_mul_pos_right ((show 0<K n^2 by
    have := L.hk; exact sq_pos_of_pos (by linarith)).trans_le hk)
    (mul_nonneg (by norm_num) L.pos.le)
  have he : ((pool n).card:ℝ) = ((slopes n).card:ℝ)*((draws n).card*(draws n).card:ℝ) := by
    rw [pool,pairs,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  rw [he]
  have hd' := (sq_pos_of_pos hh).trans_le hd
  exact ⟨hs,by positivity,scale_final L.major hs.le hd hk L.scale⟩

theorem normalized_total (L : Levels n Y Q t) (hw : ∀ r, |w r|≤1)
    (hm : Y⁻¹ ≤ mixedTest a f c (dual n w t)) :
    ((pool n).card:ℝ)*radius n^2/Y^3 ≤ total a f c w t := by
  have hV : ((slopes n).card:ℝ)*(pool n).card*radius n^4 ≤ volume n^2 := by
    rw [pool,pairs,card_product,card_product,Nat.cast_mul,Nat.cast_mul,volume]
    have h1 := pow_le_pow_left₀ (sq_nonneg _) (Cube.many_lifts' n) 2
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤((slopes n).card:ℝ)^2*
      ((draws n).card:ℝ)^2 by positivity)]
  exact normalize (by linarith only [L.y]) (pool_estimate L).1
    (zero_lt_one.trans_le (radius_one L.hn)) (by unfold total; positivity)
    (cover_card L.hn) hV (total_lower L hw hm)

theorem result (L : Levels n Y Q t) (C : Counts n Y) (ha : Small a) (hf : Bounded f 1)
    (hc : Bounded c 1) (hw : ∀ r, |w r|≤1) (hs : ∀ r ∉ side (2*n), w r=0)
    (hb : CoefBound n w t) (hm : Y⁻¹ ≤ mixedTest a f c (dual n w t)) :
    Result n a f c w t Q := by
  classical
  let W := winners n a f c w t Q
  have hW : W ⊆ pool n := filter_subset _ _
  have hi : Set.InjOn (key n) W := (key_inj n).mono hW
  have hmiss := missed_card L C ha (bounded_small hf) (bounded_small hc)
  have hl := normalized_total L hw hm
  have hu := total_upper L ha hf hc hs hb
  obtain ⟨_,hp,hq⟩ := pool_estimate L
  refine ⟨L.q.le,W.image (key n),?_,?_⟩
  · rw [card_image_of_injOn hi]
    exact hq.trans (winner_count L.y hp (zero_lt_one.trans_le (radius_one L.hn)) hmiss hl hu)
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hp).2

theorem from_counts (C : CountsGoal) : Goal := by
  intro b hb _
  filter_upwards [levels_eventually hb] with n L
  intro a f c w ha hf hc t hw hs hpeaks hm
  rw [Real.rpow_neg (Nat.cast_nonneg n)] at hm
  exact result L (C L) ha hf hc hw hs hpeaks hm


theorem coupling_goal : Goal := from_counts counts

end IndependentPowerAudit.Coupling

end

end
