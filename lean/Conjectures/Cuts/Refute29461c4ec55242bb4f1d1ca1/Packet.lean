import Conjectures.Cuts.Refute29461c4ec55242bb4f1d1ca1.AuditB

/-! Adapted from github.com/GitDrippin/Erdos773 (Apache License 2.0, author Tyler Holland),
file Unconditional773/Packet.lean. Changes: module and visibility markers, diagnostic commands and
local irreducibility hints written with seal; modulo operators spaced; long files split. -/


/-! ## PacketDefs -/

section

/-! Definitions shared by the two applications of the packet estimate. -/

noncomputable section
open Finset Filter
namespace IndependentPowerAudit.Packet

def ft (n : ℕ) (w : ℤ → ℂ) (z : ℂ) : ℂ :=
  (∑ r ∈ side (2*n), w r * z^r) / (n:ℂ)

def energy (n : ℕ) (w : ℤ → ℂ) (m : ℕ) (z : ℂ) : ℝ :=
  ∑ ξ ∈ grid m, ‖ft n w (z*ξ)‖^2

def detProd (z : Pair) : ℕ := (2*z.1*z.2).natAbs
def detDiff (z : Pair) : ℕ := (z.1^2-z.2^2).natAbs
def cubeOrder (z : Pair × Pair) : ℕ :=
  (detProd z.1 * modulus z.1) * (detProd z.2 * modulus z.2)

def Conclusion {ι : Type} (n : ℕ) (s : Finset ι) (m : ι → ℕ) (Y : ℝ) : Prop :=
  ∀ w : ℤ → ℂ, (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2 →
    (∀ z : ℂ, ‖z‖ = 1 → ‖ft n w z‖ ≤ (Y^1000000)⁻¹) →
    ∀ θ : ι → ℂ, (∀ i, ‖θ i‖ = 1) →
      (∑ i ∈ s, energy n w (m i) (θ i)) ≤ (s.card:ℝ) / Y^100

def CubePacket : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/10^8 →
    ∀ᶠ n : ℕ in atTop, Conclusion n (slopes n ×ˢ slopes n) cubeOrder ((n:ℝ)^a)

end IndependentPowerAudit.Packet

end

end

/-! ## PacketGoodDefs -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

def Good (n : ℕ) (Y : ℝ) (p : Pair × Pair) : Prop :=
  let z := p.1
  let w := p.2
  let P := K n^2
  P ≤ (detDiff z:ℝ)*Y^50 ∧ P ≤ (detDiff w:ℝ)*Y^50 ∧
  P ≤ (detProd z:ℝ)*Y^50 ∧ P ≤ (detProd w:ℝ)*Y^50 ∧
  ((detDiff z).gcd (detDiff w):ℝ) ≤ Y^50 ∧
  ((detProd z * modulus z).gcd (detProd w * modulus w):ℝ) ≤ Y^200

open Classical in
def GoodGoal : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 1/10^10 → ∀ᶠ n : ℕ in atTop,
    let S := slopes n ×ˢ slopes n
    let Y := (n:ℝ)^a
    ((S.filter (fun p => ¬Good n Y p)).card:ℝ) ≤ (S.card:ℝ)/Y^40

end IndependentPowerAudit.Packet

end

end

/-! ## PacketArithmetic -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Distribution of the three elementary orders on primitive slopes. -/

theorem coprime_slope {n : ℕ} {z : Pair} (hz : z ∈ slopes n) :
    (detProd z).gcd (modulus z) ≤ 2 := by
  let g := (detProd z).gcd (modulus z)
  have h1 : (g:ℤ) ∣ ↑(modulus z) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h2 : (g:ℤ) ∣ (2*z.1*z.2) :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _))
  obtain ⟨hk,hj⟩ := slope_units hz
  rw [mul_assoc] at h2
  have h3 := ((hk.mul_right hj).of_isCoprime_of_dvd_left h1).dvd_of_dvd_mul_right h2
  exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp
    (by exact_mod_cast h3 : (g:ℤ) ∣ ((2:ℕ):ℤ)))

theorem detProd_pos {n : ℕ} {z : Pair} (hk : 8 ≤ K n) (hz : z ∈ slopes n) :
    0 < detProd z := by
  classical
  have hj := (mem_filter.mp hz).2.1.1
  have h : z.1 ≠ 0 := by
    intro he
    have hc := (mem_filter.mp hz).2.2.1
    have hl := (mem_filter.mp hz).2.2.2.1
    have hj' : z.2.natAbs = 1 := by simpa [he] using hc
    have hd : z.2 = 1 ∨ z.2 = -1 := by omega
    rcases hd with h|h <;> norm_num [lengthSq,he,h] at hl <;> linarith [le_abs_self (K n)]
  exact Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) h) hj)

theorem detDiff_pos {n : ℕ} {z : Pair} (hz : z ∈ slopes n) :
    0 < detDiff z := by
  classical
  have h := (mem_filter.mp hz).2.1
  apply Int.natAbs_pos.mpr
  rw [sq_sub_sq,mul_comm]
  exact mul_ne_zero (sub_ne_zero.mpr h.2.1) (by
    intro he
    apply h.2.2
    linarith)

theorem detProd_le (z : Pair) : detProd z ≤ modulus z := by
  have h : |2*z.1*z.2| ≤ (modulus z:ℤ) := by
    rw [modulus_int,abs_le]
    constructor <;> nlinarith [sq_nonneg (z.1-z.2),sq_nonneg (z.1+z.2)]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem detDiff_le (z : Pair) : detDiff z ≤ modulus z := by
  have h : |z.1^2-z.2^2| ≤ (modulus z:ℤ) := by
    rw [modulus_int,abs_le]
    constructor <;> linarith [sq_nonneg z.1,sq_nonneg z.2]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

def Elementary (f : Pair → ℕ) : Prop :=
  f = detProd ∨ f = detDiff ∨ f = modulus

theorem elementary_range {n : ℕ} {z : Pair} {f : Pair → ℕ} (hf : Elementary f)
    (hk : 8 ≤ K n) (hz : z ∈ slopes n) : 0 < f z ∧ f z ≤ limitQ n := by
  rcases hf with rfl|rfl|rfl
  · exact ⟨detProd_pos hk hz,(detProd_le z).trans (modulus_le hz)⟩
  · exact ⟨detDiff_pos hz,(detDiff_le z).trans (modulus_le hz)⟩
  · exact ⟨(slope_bounds hz).1,modulus_le hz⟩

theorem factor_card (n : ℕ) {f : Pair → ℕ} (g : Pair → Pair)
    (hi : Function.Injective g) (he : ∀ z, ((g z).1*(g z).2).natAbs = f z)
    {m : ℕ} (hm : 0 < m) :
    ((slopes n).filter fun z => f z = m).card ≤ (signedFactors (m:ℤ)).card^2 := by
  let t := signedFactors (m:ℤ)
  let s := (slopes n).filter fun z => f z = m
  have hmap : Set.MapsTo g s (t ×ˢ t : Finset Pair) := by
    intro z hz
    have h : ((g z).1*(g z).2).natAbs = m := (he z).trans (mem_filter.mp hz).2
    apply mem_product.mpr
    constructor
    · apply mem_signed _ (by omega)
      rw [← h]
      exact Int.dvd_natAbs.mpr (dvd_mul_right _ _)
    · apply mem_signed _ (by omega)
      rw [← h]
      exact Int.dvd_natAbs.mpr (dvd_mul_left _ _)
  simpa only [card_product,sq] using card_le_card_of_injOn g hmap hi.injOn

theorem elementary_count {n m : ℕ} {f : Pair → ℕ} (hf : Elementary f)
    {U : ℝ} (hu : 1 ≤ U) (hc : Cap n U) (hm : 0 < m) (hmn : m ≤ 2*n) :
    (((slopes n).filter fun z => f z = m).card:ℝ) ≤ 10*U^2 := by
  have hd : ((signedFactors (m:ℤ)).card:ℝ) ≤ 2*U :=
    signed_bound hc (by omega) (by simpa)
  have h : ((signedFactors (m:ℤ)).card:ℝ)^2 ≤ 10*U^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hd 2]
  rw [← Nat.cast_pow] at h
  rcases hf with rfl|rfl|rfl
  · refine le_trans (Nat.cast_le.mpr ?_) h
    apply factor_card n (f := detProd) (fun z => (2*z.1,z.2)) _ _ hm
    · intro z w he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.2
    · intro z; rfl
  · refine le_trans (Nat.cast_le.mpr ?_) h
    apply factor_card n (f := detDiff) (fun z => (z.1-z.2,z.1+z.2)) _ _ hm
    · intro z w he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) (by omega)
    · intro z
      simp only [detDiff,sq_sub_sq,mul_comm]
  · have hm' := hc m hm hmn
    apply (Nat.cast_le.mpr (norm_card hm n)).trans
    push_cast
    nlinarith


theorem gcd_product {k a b : ℕ} (hk : 0 < k) :
    k.gcd (a*b) ≤ k.gcd a * k.gcd b := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hk) (Nat.gcd_pos_of_pos_left _ hk))
  have h := Nat.gcd_dvd_left k (a*b)
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (Nat.gcd_dvd_right k (a*b))).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left _ h) (Nat.gcd_dvd_gcd_of_dvd_left _ h))

theorem gcd_product_real {k a b : ℕ} (hk : 0 < k) :
    (k.gcd (a*b):ℝ) ≤ (k.gcd a:ℝ)*(k.gcd b:ℝ) := by
  exact_mod_cast gcd_product hk

structure RegularCounts (n : ℕ) (Y : ℝ) : Prop where
  large : 20000 ≤ Y
  k : 8 ≤ K n
  cap : Cap n Y
  size : limitQ n ^ 8 ≤ n

theorem regular_counts {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, RegularCounts n ((n:ℝ)^a) := by
  have he : ((1/1000:ℝ)*(2:ℕ))*(8:ℕ) < (1:ℝ) := by norm_num
  have ht : Tendsto K atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ)<1/1000 by norm_num)).comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 8),hy.eventually (eventually_ge_atTop 20000),
    cap_eventually ha,absorb (4^8) he] with n hk hy hc h
  refine ⟨hy,hk,hc,?_⟩
  have h0 : 0 ≤ (n:ℝ) := by positivity
  rw [Real.rpow_mul_natCast h0,Real.rpow_mul_natCast h0,Real.rpow_one, ← mul_pow] at h
  have hq : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  exact_mod_cast (pow_le_pow_left₀ (by positivity) hq 8).trans h

variable {n : ℕ} {Y : ℝ}

theorem RegularCounts.one (h : RegularCounts n Y) : 1 ≤ Y := by linarith [h.large]

theorem RegularCounts.pos (h : RegularCounts n Y) : 0 < Y := by linarith [h.large]

theorem RegularCounts.qle (h : RegularCounts n Y) : limitQ n ≤ n :=
  (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans h.size

theorem RegularCounts.npos (h : RegularCounts n Y) : 0 < n := by
  have hk := h.k
  by_contra! hn
  have he : n = 0 := by omega
  rw [he,K,Nat.cast_zero,Real.zero_rpow (by norm_num : (1/1000:ℝ) ≠ 0)] at hk
  norm_num at hk

theorem RegularCounts.qbound (h : RegularCounts n Y) :
    (limitQ n:ℝ) ≤ 16*Y*((slopes n).card:ℝ) := by
  have hq : (limitQ n:ℝ) ≤ 4*K n^2 := Nat.floor_le (by positivity)
  linarith only [hq,slopes_lower n h.npos h.k h.pos.le h.cap]

theorem multiples_count (h : RegularCounts n Y) {f : Pair → ℕ} (hf : Elementary f)
    {d : ℕ} (hd : 0 < d) :
    (d:ℝ) * (((slopes n).filter fun z => d ∣ f z).card:ℝ) ≤ 10*Y^2*limitQ n := by
  let s := (slopes n).filter fun z => d ∣ f z
  let t := Icc 1 (limitQ n / d)
  let g (z : Pair) := f z / d
  have aux (z : Pair) (hz : z ∈ s) : 0 < f z ∧ f z ≤ limitQ n ∧ d ∣ f z := by
    obtain ⟨hs,he⟩ := mem_filter.mp hz
    have h0 := elementary_range hf h.k hs
    exact ⟨h0.1,h0.2,he⟩
  have he (z : Pair) (hz : z ∈ s) : d*g z = f z := Nat.mul_div_cancel' (aux z hz).2.2
  have hmap : Set.MapsTo g (s : Set Pair) (t : Set ℕ) := by
    intro z hz
    obtain ⟨hm,hl,hv⟩ := aux z hz
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hv) hd,Nat.div_le_div_right hl⟩
  have hcard : (s.card:ℝ) ≤ (t.card:ℝ) * (10*Y^2) := by
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
    apply (sum_le_card_nsmul t _ (10*Y^2) ?_).trans (by rw [nsmul_eq_mul])
    intro j hj
    have hp : 0 < d*j := Nat.mul_pos hd (mem_Icc.mp hj).1
    have hl : d*j ≤ limitQ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hj).2
    have hsub : (s.filter fun z => g z = j) ⊆ (slopes n).filter fun z => f z = d*j := by
      intro z hz
      obtain ⟨hs,hg⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_filter.mp hs).1,by rw [← hg,he z hs]⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (elementary_count hf h.one h.cap hp (hl.trans (by have := h.qle; omega)))
  have ht : d*t.card ≤ limitQ n := by
    simp only [t,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  calc
    _ ≤ (d:ℝ)*((t.card:ℝ)*(10*Y^2)) := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = 10*Y^2*((d:ℝ)*t.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)


end IndependentPowerAudit.Packet

end

end

/-! ## PacketTail -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Uniform estimates for exceptional labels. -/

variable {n : ℕ} {Y : ℝ}

theorem gcd_sum (h : RegularCounts n Y) {f : Pair → ℕ} (hf : Elementary f)
    {M : ℕ} (hm : 0 < M) (hm' : M ≤ n) :
    (∑ z ∈ slopes n, (M.gcd (f z):ℝ)) ≤ 160*Y^4*((slopes n).card:ℝ) := by
  let g (z : Pair) := M.gcd (f z)
  have hmap (z : Pair) (_ : z ∈ slopes n) : g z ∈ M.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hm.ne'⟩
  change (∑ z ∈ slopes n, (g z:ℝ)) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap]
  have hy := h.pos
  calc
    _ ≤ ∑ _d ∈ M.divisors, 10*Y^2*limitQ n := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      let t := (slopes n).filter fun z => g z = d
      have hsub : t ⊆ (slopes n).filter fun z => d ∣ f z := by
        intro z hz
        obtain ⟨hs,he⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hs,by rw [← he]; exact Nat.gcd_dvd_right M (f z)⟩
      calc
        _ = ∑ _z ∈ t, (d:ℝ) := sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
        _ = (d:ℝ) * (t.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
          (Nat.cast_nonneg d)).trans (multiples_count h hf hd0)
    _ = (M.divisors.card:ℝ) * (10*Y^2*limitQ n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ Y * (10*Y^2*(16*Y*((slopes n).card:ℝ))) :=
      mul_le_mul (h.cap M hm (by omega)) (mul_le_mul_of_nonneg_left h.qbound (by positivity))
        (by positivity) hy.le
    _ = _ := by ring

theorem small_count (h : RegularCounts n Y) {f : Pair → ℕ} (hf : Elementary f)
    {T : ℝ} (ht : 0 < T) :
    (((slopes n).filter fun z => (f z:ℝ)*T < K n^2).card:ℝ)*T ≤
      40*Y^3*((slopes n).card:ℝ) := by
  let s := (slopes n).filter fun z => (f z:ℝ)*T < K n^2
  let t := Icc 1 ⌊K n^2/T⌋₊
  have hmap : Set.MapsTo f s t := by
    intro z hz
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    exact mem_Icc.mpr ⟨(elementary_range hf h.k hz).1,
      Nat.le_floor ((lt_div_iff₀ ht).mpr hl).le⟩
  have hb : (s.card:ℝ) ≤ (t.card:ℝ) * (10*Y^2) := by
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
    apply (sum_le_card_nsmul t _ (10*Y^2) ?_).trans (by rw [nsmul_eq_mul])
    intro j hj
    by_cases hne : (s.filter fun z => f z = j).Nonempty
    · obtain ⟨z,hz⟩ := hne
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      have h0 := elementary_range hf h.k (mem_filter.mp hs).1
      have hsub : s.filter (fun z => f z = j) ⊆ (slopes n).filter (fun z => f z = j) :=
        fun _ hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      have hq := h.qle
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans
        (elementary_count hf h.one h.cap (mem_Icc.mp hj).1 (by omega))
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
      positivity
  have ht' : (t.card:ℝ)*T ≤ K n^2 := by
    simp only [t,Nat.card_Icc,Nat.add_sub_cancel]
    exact (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hs := slopes_lower n h.npos h.k h.pos.le h.cap
  refine (mul_le_mul_of_nonneg_right hb ht.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (ht'.trans hs) (sq_nonneg Y)]

theorem large_gcd (h : RegularCounts n Y) {f : Pair → ℕ} (hf : Elementary f)
    {M : ℕ} (hm : 0 < M) (hm' : M ≤ n) (T : ℝ) :
    (((slopes n).filter fun z => T < (M.gcd (f z):ℝ)).card:ℝ)*T ≤
      160*Y^4*((slopes n).card:ℝ) := by
  refine le_trans ?_ (gcd_sum h hf hm hm')
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun z hz => (mem_filter.mp hz).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))

theorem filter_split {ι : Type} {s : Finset ι} {p q r : ι → Prop}
    [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h : ∀ i ∈ s, p i → q i ∨ r i) :
    ((s.filter p).card:ℝ) ≤ ((s.filter q).card:ℝ) + ((s.filter r).card:ℝ) := by
  classical
  have hsub : s.filter p ⊆ s.filter q ∪ s.filter r := by
    intro i hi
    obtain ⟨his,hp⟩ := mem_filter.mp hi
    exact mem_union.mpr ((h i his hp).imp (fun hq => mem_filter.mpr ⟨his,hq⟩)
      (fun hr => mem_filter.mpr ⟨his,hr⟩))
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

theorem gcd_or {k a b : ℕ} (hk : 0 < k) {T : ℝ}
    (h : T^2 < (k.gcd (a*b):ℝ)) :
    T < (k.gcd a:ℝ) ∨ T < (k.gcd b:ℝ) := by
  by_contra! he
  rw [sq] at h
  have ht : 0 ≤ T := (Nat.cast_nonneg _).trans he.1
  exact h.not_ge ((gcd_product_real hk).trans (mul_le_mul he.1 he.2 (by positivity) ht))

theorem product_bad (h : RegularCounts n Y) {f g : Pair → ℕ} (hf : Elementary f)
    (hg : Elementary g) {M : ℕ} (hm : 0 < M) (hm' : M ≤ n) {T : ℝ} (ht : 0 ≤ T) :
    (((slopes n).filter fun z => T^2 < (M.gcd (f z*g z):ℝ)).card:ℝ)*T ≤
      320*Y^4*((slopes n).card:ℝ) := by
  have hx := large_gcd h hf hm hm' T
  have hy := large_gcd h hg hm hm' T
  refine (mul_le_mul_of_nonneg_right (filter_split
    (q := fun z => T < (M.gcd (f z):ℝ)) (r := fun z => T < (M.gcd (g z):ℝ))
    (fun _ _ hz => gcd_or hm hz)) ht).trans ?_
  linarith only [hx,hy]


end IndependentPowerAudit.Packet

end

end

/-! ## PacketPairs -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Counting on the full product measure. -/

variable {n : ℕ} {Y : ℝ}

theorem pair_count {ι : Type} (s : Finset ι) (p : ι × ι → Prop) [DecidablePred p]
    {T C : ℝ} (h : ∀ i ∈ s, ((s.filter fun j => p (i,j)).card:ℝ)*T ≤ C*s.card) :
    (((s ×ˢ s).filter p).card:ℝ)*T ≤ C*((s ×ˢ s).card:ℝ) := by
  have he : (((s ×ˢ s).filter p).card:ℝ) =
      ∑ i ∈ s, ((s.filter fun j => p (i,j)).card:ℝ) := by
    simp only [← sum_boole,sum_product]
  rw [he,sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem either_count {ι : Type} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    {T C : ℝ} (ht : 0 ≤ T) (h : ((s.filter p).card:ℝ)*T ≤ C*s.card) :
    (((s ×ˢ s).filter fun z => p z.1 ∨ p z.2).card:ℝ)*T ≤ 2*C*((s ×ˢ s).card:ℝ) := by
  classical
  have he : (s ×ˢ s).filter (fun z => p z.1 ∨ p z.2) ⊆
      (s.filter p ×ˢ s) ∪ (s ×ˢ s.filter p) := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    rcases hz' with h'|h'
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨h1,h'⟩,h2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨h1,mem_filter.mpr ⟨h2,h'⟩⟩)
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  refine (mul_le_mul_of_nonneg_right hc ht).trans ?_
  simp only [card_product,Nat.cast_add,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]

theorem cube_range (h : RegularCounts n Y) {p : Pair × Pair}
    (hp : p ∈ slopes n ×ˢ slopes n) :
    0 < cubeOrder p ∧ cubeOrder p ≤ limitQ n ^ 4 := by
  obtain ⟨hz,hw⟩ := mem_product.mp hp
  have hp1 := elementary_range (f:=detProd) (.inl rfl) h.k hz
  have hp2 := elementary_range (f:=detProd) (.inl rfl) h.k hw
  have hr1 := elementary_range (f:=modulus) (.inr (.inr rfl)) h.k hz
  have hr2 := elementary_range (f:=modulus) (.inr (.inr rfl)) h.k hw
  unfold cubeOrder
  constructor
  · exact Nat.mul_pos (Nat.mul_pos hp1.1 hr1.1) (Nat.mul_pos hp2.1 hr2.1)
  · rw [show 4 = (2:ℕ)+2 by decide,pow_add,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul hp1.2 hr1.2) (Nat.mul_le_mul hp2.2 hr2.2)

theorem RegularCounts.qpow (h : RegularCounts n Y) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 8) :
    limitQ n ^ i ≤ n := by
  by_cases hp : limitQ n = 0
  · simp [hp,zero_pow hi.ne']
  · exact (Nat.pow_le_pow_right (by omega : 0 < limitQ n) hi').trans h.size

theorem cube_bad (h : RegularCounts n Y) {M : ℕ} (hm : 0 < M) (hm' : M ≤ n)
    {T : ℝ} (ht : 0 < T) :
    ((((slopes n ×ˢ slopes n).filter fun p => T^4 < (M.gcd (cubeOrder p):ℝ)).card:ℝ)*T) ≤
       (640*Y^4)*((slopes n ×ˢ slopes n).card:ℝ) := by
  have h1 := product_bad h (f:=detProd) (g:=modulus) (.inl rfl) (.inr (.inr rfl)) hm hm' ht.le
  have h2 := either_count (slopes n)
    (fun z => T^2 < (M.gcd (detProd z * modulus z):ℝ)) ht.le h1
  have hsub : (slopes n ×ˢ slopes n).filter (fun p => T^4 < (M.gcd (cubeOrder p):ℝ)) ⊆
      (slopes n ×ˢ slopes n).filter (fun p => T^2 < (M.gcd (detProd p.1 * modulus p.1):ℝ) ∨
        T^2 < (M.gcd (detProd p.2 * modulus p.2):ℝ)) := by
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    rw [show T^4 = (T^2)^2 by ring] at he
    exact mem_filter.mpr ⟨hs,gcd_or hm he⟩
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) ht.le).trans ?_
  linarith only [h2]

theorem small_pair (h : RegularCounts n Y) :
    (((slopes n).filter fun z => (detDiff z:ℝ)*Y^50 < K n^2 ∨
      (detProd z:ℝ)*Y^50 < K n^2).card:ℝ)*Y^50 ≤ 80*Y^3*((slopes n).card:ℝ) := by
  have hY := h.pos
  have hp : 0 < Y^50 := by positivity
  have ha := small_count h (f:=detDiff) (.inr (.inl rfl)) hp
  have hb := small_count h (f:=detProd) (.inl rfl) hp
  refine (mul_le_mul_of_nonneg_right (filter_split
    (q:=fun z => (detDiff z:ℝ)*Y^50 < K n^2) (r:=fun z => (detProd z:ℝ)*Y^50 < K n^2)
    (fun _ _ hz => hz)) hp.le).trans ?_
  linarith only [ha,hb]

theorem large_pair (h : RegularCounts n Y) :
    ((((slopes n ×ˢ slopes n).filter fun p => Y^50 < ((detDiff p.1).gcd (detDiff p.2):ℝ) ∨
      Y^200 < ((detProd p.1 * modulus p.1).gcd (detProd p.2 * modulus p.2):ℝ)).card:ℝ)*Y^50)
      ≤ 480*Y^4*((slopes n ×ˢ slopes n).card:ℝ) := by
  have hY := h.pos
  have hp : 0 < Y^50 := by positivity
  apply pair_count
  intro z hz
  have hd := elementary_range (f:=detDiff) (.inr (.inl rfl)) h.k hz
  have he := elementary_range (f:=detProd) (.inl rfl) h.k hz
  have hm := elementary_range (f:=modulus) (.inr (.inr rfl)) h.k hz
  have hc := large_gcd h (f:=detDiff) (.inr (.inl rfl)) hd.1 (hd.2.trans h.qle) (Y^50)
  have hl : detProd z * modulus z ≤ n := (Nat.mul_le_mul he.2 hm.2).trans
    (by rw [← sq]; exact h.qpow 2 (by decide) (by decide))
  have hg := product_bad h (f:=detProd) (g:=modulus) (.inl rfl) (.inr (.inr rfl))
    (Nat.mul_pos he.1 hm.1) hl (by positivity : 0 ≤ Y^100)
  rw [← pow_mul,show 100*2=(200:ℕ) by decide] at hg
  have hg' := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one
    (by decide : 50 ≤ (100:ℕ))) (Nat.cast_nonneg _)).trans hg
  refine (mul_le_mul_of_nonneg_right (filter_split
    (q:=fun w => Y^50 < ((detDiff z).gcd (detDiff w):ℝ))
    (r:=fun w => Y^200 < ((detProd z * modulus z).gcd (detProd w * modulus w):ℝ))
    (fun _ _ hx => hx)) hp.le).trans ?_
  linarith only [hc,hg']

theorem combine_ineq {S A B C : ℝ} (hS : 0 ≤ S) (hy : 1 ≤ Y)
    (h : A ≤ B + C)
    (hb : B * Y^50 ≤ 2 * (80*Y^3) * S)
    (hc : C * Y^50 ≤ 480*Y^4*S) :
    A * Y^50 ≤ 640*Y^4*S := by
  have hq := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy (by decide : 3 ≤ (4:ℕ))) hS
  have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Y^50)
  linarith only [h',hb,hc,hq]

theorem combine_pair {ι : Type} (S : Finset ι) (p : ι → Prop) (q : ι × ι → Prop)
    [DecidablePred p] [DecidablePred q] (hy : 1 ≤ Y)
    (hs : ((S.filter p).card:ℝ)*Y^50 ≤ 80*Y^3*S.card)
    (hl : (((S ×ˢ S).filter q).card:ℝ)*Y^50 ≤ 480*Y^4*(S ×ˢ S).card) :
    (((S ×ˢ S).filter fun z => p z.1 ∨ p z.2 ∨ q z).card:ℝ)*Y^50 ≤
      640*Y^4*(S ×ˢ S).card := by
  have hp : 0 ≤ Y^50 := by positivity
  exact combine_ineq (Nat.cast_nonneg _) hy
    (filter_split (s:=S ×ˢ S) (p:=fun z => p z.1 ∨ p z.2 ∨ q z)
      (q:=fun z => p z.1 ∨ p z.2) (r:=q) (fun _ _ hx => or_assoc.mpr hx))
    (either_count S p hp hs) hl

theorem good_exceptions (h : RegularCounts n Y) :
    let s := slopes n ×ˢ slopes n
    let P := K n^2
    (((s.filter fun p =>
      ((detDiff p.1:ℝ)*Y^50 < P ∨ (detProd p.1:ℝ)*Y^50 < P) ∨
      ((detDiff p.2:ℝ)*Y^50 < P ∨ (detProd p.2:ℝ)*Y^50 < P) ∨
      (Y^50 < ((detDiff p.1).gcd (detDiff p.2):ℝ) ∨
      Y^200 < ((detProd p.1 * modulus p.1).gcd (detProd p.2 * modulus p.2):ℝ))).card:ℝ)*Y^50)
        ≤ (640*Y^4)*(s.card:ℝ) := by
  exact combine_pair (slopes n)
    (fun z => (detDiff z:ℝ)*Y^50 < K n^2 ∨ (detProd z:ℝ)*Y^50 < K n^2)
    (fun p => Y^50 < ((detDiff p.1).gcd (detDiff p.2):ℝ) ∨
      Y^200 < ((detProd p.1 * modulus p.1).gcd (detProd p.2 * modulus p.2):ℝ))
    h.one (small_pair h) (large_pair h)


theorem tail_algebra {T : ℝ} (h : RegularCounts n Y) {A S : ℝ} (hs : 0 ≤ S)
    (ht : 0 < T) (he : A*(Y^10*T) ≤ 640*Y^4*S) :
    A ≤ S/T := by
  have hy := h.pos
  have hq : 640*Y^4 ≤ Y^10 := by
    calc
      _ ≤ Y*Y^4 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
      _ = Y^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h.one (by decide)
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Y^10)
  linarith only [he,mul_le_mul_of_nonneg_right hq hs]

theorem good_eventually : GoodGoal := by
  classical
  intro a ha _
  filter_upwards [regular_counts ha] with n h
  let Y := (n:ℝ)^a
  have hy : 0 < Y := h.pos
  let s := slopes n ×ˢ slopes n
  have hs := good_exceptions h
  apply tail_algebra h (Nat.cast_nonneg _) (by positivity : 0 < Y^40)
  rw [← pow_add,show 10+40=(50:ℕ) by decide]
  refine le_trans ?_ hs
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hh,hb⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨hh,?_⟩
  by_contra! hbad
  apply hb
  exact ⟨hbad.1.1,hbad.2.1.1,hbad.1.2,hbad.2.1.2,hbad.2.2.1,hbad.2.2.2⟩


end IndependentPowerAudit.Packet

end

end

/-! ## PacketKernel -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Double interval kernel for the varying grid estimate. -/

def kernel (n : ℕ) (u v : ℂ) : ℝ :=
  ‖∑ x ∈ side (3*n), u^x * conj (v^x)‖^2

theorem kernel_nonneg (n : ℕ) (u v : ℂ) : 0 ≤ kernel n u v := sq_nonneg _

theorem kernel_swap (n : ℕ) (u v : ℂ) : kernel n u v = kernel n v u := by
  unfold kernel
  rw [← Complex.norm_conj (∑ x ∈ side (3*n), u^x * conj (v^x)),map_sum]
  simp only [map_mul,starRingEnd_apply,star_star,mul_comm]

theorem shift_prod {u : ℂ} (h : ‖u‖ = 1) (x y : ℤ) :
    u^(x-y) = u^x * conj (u^y) := by
  have hp : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  have he : u^y * conj (u^y) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zpow,h]; simp
  calc
    _ = u^(x-y) * (u^y * conj (u^y)) := by rw [he,mul_one]
    _ = _ := by rw [← mul_assoc,← zpow_add₀ hp,sub_add_cancel]

theorem kernel_eq (n : ℕ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (kernel n u v:ℂ) =
    ∑ x ∈ side (3*n), ∑ y ∈ side (3*n), u^(x-y) * conj (v^(x-y)) := by
  rw [kernel,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [shift_prod hu,shift_prod hv,map_mul,map_mul,starRingEnd_self_apply]
  ring

theorem grid_dbl (n : ℕ) {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ((∑ ξ ∈ grid m, ∑ η ∈ grid d, kernel n (u*ξ) (v*η) : ℝ):ℂ) =
      ∑ x ∈ side (3*n), ∑ y ∈ side (3*n),
        (u^(x-y) * (∑ ξ ∈ grid m, ξ^(x-y))) *
          conj (v^(x-y) * (∑ η ∈ grid d, η^(x-y))) := by
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum]
  have h (ξ : ℂ) (hξ : ξ ∈ grid m) : ∑ η ∈ grid d, (kernel n (u*ξ) (v*η):ℂ) =
      ∑ x ∈ side (3*n), ∑ y ∈ side (3*n),
        (u^(x-y)*ξ^(x-y)) * conj (v^(x-y) * (∑ η ∈ grid d, η^(x-y))) := by
    calc
      _ = ∑ η ∈ grid d, ∑ x ∈ side (3*n), ∑ y ∈ side (3*n),
          (u*ξ)^(x-y)*conj ((v*η)^(x-y)) :=
        sum_congr rfl fun η hη => kernel_eq n
          (by rw [norm_mul,hu,grid_unit hm hξ,one_mul])
          (by rw [norm_mul,hv,grid_unit hd hη,one_mul])
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        simp_rw [mul_zpow,← mul_sum,← map_sum,← mul_sum]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,← mul_sum]


theorem count_multiples {n L : ℕ} (hL : 0 < L) {x : ℤ} (hx : x ∈ side (3*n)) :
    ((side (3*n)).filter fun y => (L:ℤ) ∣ x-y).card ≤ 2*(6*n / L)+1 := by
  let s := (side (3*n)).filter fun y => (L:ℤ) ∣ x-y
  let f (y : ℤ) := (x-y)/L
  have hf (y : ℤ) (hy : y ∈ s) : f y * L = x-y :=
    Int.ediv_mul_cancel (mem_filter.mp hy).2
  have hmap : Set.MapsTo f s (side (6*n/L)) := by
    intro y hy
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp (mem_filter.mp hy).1
    have ha : (x-y).natAbs ≤ 6*n := by omega
    have h : (f y).natAbs ≤ 6*n/L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      have h1 := congrArg Int.natAbs (hf y hy)
      rw [Int.natAbs_mul,Int.natAbs_natCast] at h1
      exact h1.trans_le ha
    apply mem_Icc.mpr
    omega
  have hi : Set.InjOn f s := by
    intro y hy z hz he
    have h1 := hf y hy
    rw [he,hf z hz] at h1
    omega
  exact (card_le_card_of_injOn f hmap hi).trans_eq (side_card _)

theorem count_cost {n m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hle : m*d ≤ n)
    {x : ℤ} (hx : x ∈ side (3*n)) :
    ((side (3*n)).filter fun y => ((m.lcm d:ℕ):ℤ) ∣ x-y).card * (m*d) ≤
      13*n*(m.gcd d) := by
  have h1 := Nat.lcm_pos hm hd
  have h2 : m.lcm d ≤ n := (Nat.le_of_dvd (Nat.mul_pos hm hd)
    (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans hle
  have h3 := Nat.mul_le_mul_right (m.lcm d) (count_multiples h1 hx)
  rw [add_mul,one_mul,mul_assoc] at h3
  have h4 := Nat.div_mul_le_self (6*n) (m.lcm d)
  rw [← Nat.lcm_mul_gcd m d,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem cross_cost {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (r : ℤ) :
    ‖(u^r * (∑ ξ ∈ grid m, ξ^r)) * conj (v^r * (∑ η ∈ grid d, η^r))‖ ≤
      if ((m.lcm d:ℕ):ℤ) ∣ r then ((m*d:ℕ):ℝ) else 0 := by
  rw [grid_ortho hm,grid_ortho hd,norm_mul,Complex.norm_conj,norm_mul,norm_mul,
    norm_zpow,norm_zpow,hu,hv,one_zpow,one_mul,one_mul]
  by_cases h : (m:ℤ) ∣ r
  · by_cases h' : (d:ℤ) ∣ r
    · have hl : ((m.lcm d:ℕ):ℤ) ∣ r := by
        apply Int.dvd_natAbs.mp
        apply Int.natCast_dvd_natCast.mpr
        exact Nat.lcm_dvd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h))
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h'))
      simp [h,h',hl]
    · rw [ite_eq_right h',norm_zero,mul_zero]
      split <;> positivity
  · rw [ite_eq_right h,norm_zero,zero_mul]
    split <;> positivity

theorem kernel_total {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hle : m*d ≤ n) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∑ ξ ∈ grid m, ∑ η ∈ grid d, kernel n (u*ξ) (v*η)) ≤
      91*(n:ℝ)^2*(m.gcd d:ℝ) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,grid_dbl n hm hd hu hv]
  refine (norm_sum_le _ _).trans ?_
  trans ∑ _x ∈ side (3*n), ((13*n*(m.gcd d):ℕ):ℝ)
  · refine sum_le_sum fun x hx => ?_
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun y _ => cross_cost hm hd hu hv (x-y))).trans ?_)
    rw [← sum_filter,sum_const,nsmul_eq_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (count_cost hm hd hle hx)
  · rw [sum_const,nsmul_eq_mul,side_card]
    have h : (((2*(3*n)+1:ℕ)):ℝ) ≤ 7*(n:ℝ) := by exact_mod_cast (show 2*(3*n)+1 ≤ 7*n by omega)
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((13*n*(m.gcd d):ℕ):ℝ))).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem kernel_row {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hle : d ≤ n)
    {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∑ η ∈ grid d, kernel n u (v*η)) ≤ 91*(n:ℝ)^2 := by
  have he : grid 1 = {1} := by
    ext z
    rw [grid_mem (by decide : 0 < 1),pow_one,mem_singleton]
  simpa [he] using kernel_total hn (by decide : 0 < 1) hd (by simpa) hu hv


end IndependentPowerAudit.Packet

end

end

/-! ## PacketDual -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Synthesis on a single translated grid. -/

def sqMass (n : ℕ) (v : ℤ → ℂ) : ℝ :=
  ∑ x ∈ side (3*n), ∑ y ∈ side (3*n), ‖v (x-y)‖^2

def gram (n : ℕ) (v w : ℤ → ℂ) : ℂ :=
  ∑ x ∈ side (3*n), ∑ y ∈ side (3*n), v (x-y)*conj (w (x-y))

def synth (m : ℕ) (u : ℂ) (a : ℂ → ℂ) (r : ℤ) : ℂ :=
  ∑ ξ ∈ grid m, a ξ * (u * ξ)^r

theorem gram_self (n : ℕ) (v : ℤ → ℂ) : gram n v v = (sqMass n v:ℂ) := by
  simp only [gram,sqMass,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem mass_nonneg (n : ℕ) (v : ℤ → ℂ) : 0 ≤ sqMass n v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem gram_bound (n : ℕ) (v w : ℤ → ℂ) :
    ‖gram n v w‖ ≤ (sqMass n v + sqMass n w) / 2 := by
  unfold gram sqMass
  rw [← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro x _
  rw [← sum_add_distrib,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro y _
  rw [norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖v (x-y)‖ - ‖w (x-y)‖)]

theorem gram_left {ι : Type} (n : ℕ) (s : Finset ι) (v : ι → ℤ → ℂ) (w : ℤ → ℂ) :
    gram n (fun r => ∑ i ∈ s, v i r) w = ∑ i ∈ s, gram n (v i) w := by
  unfold gram
  simp_rw [sum_mul]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem gram_right {ι : Type} (n : ℕ) (s : Finset ι) (v : ℤ → ℂ) (w : ι → ℤ → ℂ) :
    gram n v (fun r => ∑ i ∈ s, w i r) = ∑ i ∈ s, gram n v (w i) := by
  unfold gram
  simp_rw [map_sum,mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]

theorem gram_synth {n m d : ℕ} (hm : 0 < m) (hd : 0 < d) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℂ → ℂ) :
    ‖gram n (synth m u a) (synth d v b)‖ ≤
      ∑ ξ ∈ grid m, ∑ η ∈ grid d, ‖a ξ‖ * ‖b η‖ * kernel n (u*ξ) (v*η) := by
  rw [show synth m u a = fun r => ∑ ξ ∈ grid m, a ξ * (u*ξ)^r from rfl]
  rw [gram_left n (grid m) (fun ξ r => a ξ * (u*ξ)^r)]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro ξ hξ
  rw [show synth d v b = fun r => ∑ η ∈ grid d, b η * (v*η)^r from rfl]
  rw [gram_right n (grid d) _ (fun η r => b η * (v*η)^r)]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro η hη
  have hx : ‖u*ξ‖ = 1 := by rw [norm_mul,hu,grid_unit hm hξ,one_mul]
  have hy : ‖v*η‖ = 1 := by rw [norm_mul,hv,grid_unit hd hη,one_mul]
  have he : gram n (fun r => a ξ * (u*ξ)^r) (fun r => b η * (v*η)^r) =
      a ξ * conj (b η) * (kernel n (u*ξ) (v*η):ℂ) := by
    rw [kernel_eq n hx hy,gram,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul]
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (kernel_nonneg _ _ _)]

theorem synth_mass {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hle : m ≤ n)
    {u : ℂ} (hu : ‖u‖ = 1) (a : ℂ → ℂ) :
    sqMass n (synth m u a) ≤ 91*(n:ℝ)^2 * ∑ ξ ∈ grid m, ‖a ξ‖^2 := by
  have h := gram_synth (n:=n) hm hm hu hu a a
  rw [gram_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)] at h
  let F (x y : ℂ) := ‖a x‖^2 * kernel n (u*x) (u*y)
  have hF : (∑ x ∈ grid m, ∑ y ∈ grid m, F x y) ≤ 91*(n:ℝ)^2 * ∑ x ∈ grid m, ‖a x‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    unfold F
    rw [← mul_sum,mul_comm (91*(n:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (kernel_row hn hm hle
      (by rw [norm_mul,hu,grid_unit hm hx,one_mul]) hu) (sq_nonneg _)
  have hs : (∑ x ∈ grid m, ∑ y ∈ grid m, (F x y + F y x)/2) =
      ∑ x ∈ grid m, ∑ y ∈ grid m, F x y := by
    simp only [← sum_div,sum_add_distrib]
    rw [sum_comm (f := fun x y => F y x)]
    ring
  refine h.trans (le_trans ?_ hF)
  rw [← hs]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  unfold F
  rw [kernel_swap n (u*y) (u*x)]
  have hxy : ‖a x‖*‖a y‖ ≤ (‖a x‖^2 + ‖a y‖^2)/2 :=
    by nlinarith only [sq_nonneg (‖a x‖ - ‖a y‖)]
  refine (mul_le_mul_of_nonneg_right hxy (kernel_nonneg n (u*x) (u*y))).trans ?_
  exact le_of_eq (by ring)

theorem window_bound (n : ℕ) (v : ℤ → ℂ) :
    (n:ℝ) * (∑ r ∈ side (2*n), ‖v r‖^2) ≤ sqMass n v := by
  let W := ∑ r ∈ side (2*n), ‖v r‖^2
  have hW : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  have h (y : ℤ) (hy : y ∈ side n) :
      W ≤ ∑ x ∈ side (3*n), ‖v (x-y)‖^2 := by
    let g (r : ℤ) := r+y
    have hi : Set.InjOn g (↑(side (2*n))) := fun _ _ _ _ he => add_right_cancel he
    have hsub : (side (2*n)).image g ⊆ side (3*n) := by
      apply image_subset_iff.mpr
      intro r hr
      have h1 := mem_Icc.mp hr
      have h2 := mem_Icc.mp hy
      apply mem_Icc.mpr
      unfold g
      omega
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun x => ‖v (x-y)‖^2)
      hsub (fun _ _ _ => sq_nonneg _)
    rw [sum_image hi] at h1
    simpa only [g,add_sub_cancel_right] using h1
  have hsub : side n ⊆ side (3*n) := by
    intro r hr
    have h1 := mem_Icc.mp hr
    apply mem_Icc.mpr
    omega
  unfold sqMass
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul,side_card]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hW

def waveSum (n : ℕ) (w : ℤ → ℂ) (m : ℕ) (u : ℂ) :=
  synth m u (fun ξ => conj (ft n w (u*ξ)))

theorem ft_dot {n : ℕ} (hn : 0 < n) (w : ℤ → ℂ) (m : ℕ) (z : ℂ) :
    (∑ r ∈ side (2*n), w r * waveSum n w m z r) = ((n:ℝ)*energy n w m z:ℝ) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [waveSum,synth,mul_sum,energy,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => ?_
  have ht : (∑ r ∈ side (2*n), w r * (z*ξ)^r) = (n:ℂ)*ft n w (z*ξ) := by
    rw [ft,mul_div_cancel₀ _ hp]
  calc
    _ = (∑ r ∈ side (2*n), w r * (z*ξ)^r) * conj (ft n w (z*ξ)) := by
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      ring
    _ = _ := by
      rw [ht,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem energy_mass {n : ℕ} {w : ℤ → ℂ} {Y : ℝ}
    (hw : (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2)
    {E : ℝ} (v : ℤ → ℂ)
    (hdot : (∑ r ∈ side (2*n), w r * v r) = (((n:ℝ)*E:ℝ):ℂ)) :
    (n:ℝ)^2 * E^2 ≤ Y^2 * sqMass n v := by
  have hc := sum_mul_sq_le_sq_mul_sq (side (2*n)) (fun r => ‖w r‖) (fun r => ‖v r‖)
  have ha := norm_sum_le (side (2*n)) (fun r => w r * v r)
  rw [hdot,Complex.norm_real,Real.norm_eq_abs] at ha
  simp only [norm_mul] at ha
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,mul_pow] at hb
  refine hb.trans (hc.trans ?_)
  calc
    _ ≤ (n*Y^2) * (∑ r ∈ side (2*n), ‖v r‖^2) :=
      mul_le_mul_of_nonneg_right hw (sum_nonneg fun _ _ => sq_nonneg _)
    _ = Y^2 * (n*(∑ r ∈ side (2*n), ‖v r‖^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (window_bound n v) (sq_nonneg _)

theorem wave_mass {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hle : m ≤ n)
    {u : ℂ} (hu : ‖u‖ = 1) (w : ℤ → ℂ) :
    sqMass n (waveSum n w m u) ≤ 91*(n:ℝ)^2 * energy n w m u := by
  simpa only [waveSum,energy,Complex.norm_conj] using synth_mass hn hm hle hu
    (fun ξ => conj (ft n w (u*ξ)))

theorem individual {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hle : m ≤ n)
    {u : ℂ} (hu : ‖u‖ = 1) {w : ℤ → ℂ} {Y : ℝ}
    (hw : (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2) :
    energy n w m u ≤ 91*Y^2 := by
  have hs := (energy_mass hw _ (ft_dot hn w m u)).trans
    (mul_le_mul_of_nonneg_left (wave_mass hn hm hle hu w) (sq_nonneg _))
  by_cases he : 0 < energy n w m u
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2 * energy n w m u)
    linarith only [hs]
  · exact (le_of_not_gt he).trans (by positivity)


end IndependentPowerAudit.Packet

end

end

/-! ## PacketFamily -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! The packet inequality for an abstract family of orders. -/

theorem cross_good {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hle : m*d ≤ n) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {w : ℤ → ℂ} {B G : ℝ} (hB : 0 ≤ B)
    (hw : ∀ z, ‖z‖ = 1 → ‖ft n w z‖ ≤ B)
    (hg : (m.gcd d:ℝ) ≤ G) :
    ‖gram n (waveSum n w m u) (waveSum n w d v)‖ ≤ (n:ℝ)^2 * (91*B^2*G) := by
  unfold waveSum
  refine (gram_synth hm hd hu hv _ _).trans ?_
  calc
    _ ≤ B^2 * ∑ ξ ∈ grid m, ∑ η ∈ grid d, kernel n (u*ξ) (v*η) := by
      rw [mul_sum]
      refine sum_le_sum fun ξ hξ => ?_
      rw [mul_sum]
      refine sum_le_sum fun η hη => ?_
      rw [Complex.norm_conj,Complex.norm_conj,sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hw _ (by rw [norm_mul,hu,grid_unit hm hξ,one_mul]))
          (hw _ (by rw [norm_mul,hv,grid_unit hd hη,one_mul])) (norm_nonneg _) hB)
        (kernel_nonneg _ _ _)
    _ ≤ B^2 * (91*(n:ℝ)^2 * G) := mul_le_mul_of_nonneg_left
      ((kernel_total hn hm hd hle hu hv).trans (mul_le_mul_of_nonneg_left hg (by positivity)))
      (sq_nonneg _)
    _ = _ := by ring

theorem cross_all {n m d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (hmn : m ≤ n) (hdn : d ≤ n) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {w : ℤ → ℂ} {Y : ℝ} (hw : (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2) :
    ‖gram n (waveSum n w m u) (waveSum n w d v)‖ ≤ (n:ℝ)^2 * (91^2*Y^2) := by
  have h1 := (wave_mass hn hm hmn hu w).trans (mul_le_mul_of_nonneg_left
    (individual hn hm hmn hu hw) (by positivity))
  have h2 := (wave_mass hn hd hdn hv w).trans (mul_le_mul_of_nonneg_left
    (individual hn hd hdn hv hw) (by positivity))
  refine (gram_bound n _ _).trans ?_
  linarith only [h1,h2]

theorem total_mass {ι : Type} (n : ℕ) (s : Finset ι) (v : ι → ℤ → ℂ) :
    sqMass n (fun r => ∑ i ∈ s, v i r) ≤
    ∑ i ∈ s, ∑ j ∈ s, ‖gram n (v i) (v j)‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← gram_self,gram_left]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [gram_right]
  exact norm_sum_le _ _

theorem gram_cost {ι : Type} (n : ℕ) (s : Finset ι) (v : ι → ℤ → ℂ)
    (bad : ι → ι → Prop) [∀ i, DecidablePred (bad i)] {F A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hbad : ∀ i ∈ s, ((s.filter (bad i)).card:ℝ) ≤ s.card*F)
    (hall : ∀ i ∈ s, ∀ j ∈ s, ‖gram n (v i) (v j)‖ ≤ (n:ℝ)^2*B)
    (hok : ∀ i ∈ s, ∀ j ∈ s, ¬bad i j → ‖gram n (v i) (v j)‖ ≤ (n:ℝ)^2*A) :
    sqMass n (fun r => ∑ i ∈ s, v i r) ≤
      (n:ℝ)^2*(s.card:ℝ)^2*(A+F*B) := by
  refine (total_mass _ _ _).trans ?_
  trans ∑ _i ∈ s, ((s.card:ℝ) * ((n:ℝ)^2*A) + s.card*F*((n:ℝ)^2*B))
  · refine sum_le_sum fun i hi => ?_
    have h (j : ι) (hj : j ∈ s) : ‖gram n (v i) (v j)‖ ≤
        (n:ℝ)^2*A + (if bad i j then (n:ℝ)^2*B else 0) := by
      split
      · exact le_add_of_nonneg_of_le (by positivity) (hall i hi j hj)
      · rename_i h
        rw [add_zero]
        exact hok i hi j hj h
    refine (sum_le_sum h).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hbad i hi) (by positivity))
  · rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem energy_total {ι : Type} {n : ℕ} (hn : 0 < n) (s : Finset ι)
    (m : ι → ℕ) (θ : ι → ℂ) {w : ℤ → ℂ} {Y : ℝ}
    (hw : (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2) :
    (n:ℝ)^2 * (∑ i ∈ s, energy n w (m i) (θ i))^2 ≤
      Y^2 * sqMass n (fun r => ∑ i ∈ s, waveSum n w (m i) (θ i) r) := by
  apply energy_mass hw
  simp only [mul_sum]
  rw [sum_comm,Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => ft_dot hn w _ _

theorem packet_at {ι : Type} {n : ℕ} (hn : 0 < n) (s : Finset ι)
    (m : ι → ℕ) (θ : ι → ℂ) (hθ : ∀ i, ‖θ i‖ = 1)
    (hm : ∀ i ∈ s, 0 < m i) (hmn : ∀ i ∈ s, ∀ j ∈ s, m i*m j ≤ n)
    {Y G F B : ℝ} (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hbad : ∀ i ∈ s, ((s.filter fun j => G < ((m i).gcd (m j):ℝ)).card:ℝ) ≤ s.card*F)
    {w : ℤ → ℂ} (hw : (∑ r ∈ side (2*n), ‖w r‖^2) ≤ n*Y^2)
    (hft : ∀ z, ‖z‖ = 1 → ‖ft n w z‖ ≤ B) :
    (∑ i ∈ s, energy n w (m i) (θ i))^2 ≤
      (s.card:ℝ)^2*(Y^2*(91*B^2*G+F*(91^2*Y^2))) := by
  have hle (i : ι) (hi : i ∈ s) : m i ≤ n :=
    (Nat.le_mul_of_pos_right _ (hm i hi)).trans (hmn i hi i hi)
  have ht := gram_cost n s (fun i => waveSum n w (m i) (θ i))
    (fun i j => G < ((m i).gcd (m j):ℝ))
    (by positivity : 0 ≤ 91*B^2*G) (by positivity : 0 ≤ 91^2*Y^2)
    hbad
    (fun i hi j hj => cross_all hn (hm i hi) (hm j hj) (hle i hi) (hle j hj) (hθ i) (hθ j) hw)
    (fun i hi j hj h => cross_good hn (hm i hi) (hm j hj) (hmn i hi j hj)
      (hθ i) (hθ j) hB hft (le_of_not_gt h))
  have he := (energy_total hn s m θ hw).trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^2)
  exact he.trans (le_of_eq (by ring))


theorem packet_margin {Y : ℝ} (hy : 20000 ≤ Y) :
    Y^2*(91*((Y^1000000)⁻¹)^2*Y^4000+(Y^500)⁻¹*(91^2*Y^2)) ≤
      ((Y^100)⁻¹)^2 := by
  have hy0 : 0 < Y := by linarith
  have hy1 : 1 ≤ Y := by linarith
  have h (A : ℝ) (hA : 2*A ≤ Y) (p q : ℕ) (he : 1+p+200 ≤ q) :
      A * Y^p * (Y^q)⁻¹ ≤ (Y^200)⁻¹/2 := by
    have h1 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ Y^p * Y^200)
    have h2 := pow_le_pow_right₀ hy1 he
    rw [pow_add,pow_add,pow_one] at h2
    rw [← div_eq_mul_inv,le_div_iff₀ (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith only [h1,h2]
  have h1 := h 91 (by linarith) 4002 2000000 (by decide)
  have h2 := h (91^2) (by linarith) 4 500 (by decide)
  rw [inv_pow,← pow_mul,inv_pow,← pow_mul]
  rw [show 1000000*2 = (2000000:ℕ) by decide,show 100*2 = (200:ℕ) by decide]
  rw [show (4002:ℕ) = 2 + 4000 by decide,pow_add Y 2 4000] at h1
  linarith only [h1,h2]

theorem conclusion_of_counts {ι : Type} {n : ℕ} (hn : 0 < n) (s : Finset ι)
    (m : ι → ℕ) {Y : ℝ} (hy : 20000 ≤ Y)
    (hm : ∀ i ∈ s, 0 < m i) (hmn : ∀ i ∈ s, ∀ j ∈ s, m i*m j ≤ n)
    (hbad : ∀ i ∈ s, ((s.filter fun j => Y^4000 < ((m i).gcd (m j):ℝ)).card:ℝ) ≤
      s.card*(Y^500)⁻¹) : Conclusion n s m Y := by
  have hy0 : 0 < Y := by linarith
  intro w hw hft θ hθ
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_eq_mul_inv,mul_pow]
  have h := packet_at hn s m θ hθ hm hmn (by positivity : 0 ≤ Y^4000)
    (by positivity : 0 ≤ (Y^1000000)⁻¹) hbad hw hft
  exact h.trans (mul_le_mul_of_nonneg_left (packet_margin hy) (sq_nonneg _))


end IndependentPowerAudit.Packet

end

end

/-! ## Packet -/

section

open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace IndependentPowerAudit.Packet

/-! Q2 for all orders used in the bounded cube and in simultaneous replacement. -/

variable {n : ℕ} {Y : ℝ}

theorem cube_packet (h : RegularCounts n Y) :
    Conclusion n (slopes n ×ˢ slopes n) cubeOrder Y := by
  apply conclusion_of_counts h.npos _ _ h.large (fun _ hp => (cube_range h hp).1)
  · intro i hi j hj
    refine (Nat.mul_le_mul (cube_range h hi).2 (cube_range h hj).2).trans ?_
    rw [← pow_add]
    exact h.size
  · intro i hi
    obtain ⟨hm,hq⟩ := cube_range h hi
    have hmn := hq.trans (h.qpow 4 (by decide) (by decide))
    have hy := h.pos
    have ht := cube_bad h hm hmn (by positivity : 0 < Y^1000)
    rw [← pow_mul,show 1000*4 = (4000:ℕ) by decide] at ht
    rw [← div_eq_mul_inv]
    apply tail_algebra h (Nat.cast_nonneg _) (by positivity)
    rw [← pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 10+500 ≤ (1000:ℕ)))
      (Nat.cast_nonneg _)).trans ht

theorem cube_packet_eventually : CubePacket := by
  intro a ha _
  filter_upwards [regular_counts ha] with n h
  exact cube_packet h

theorem gcd_subset {f g m : Pair → ℕ} (hd : ∀ z ∈ slopes n, m z ∣ f z*g z)
    {M : ℕ} (hm : 0 < M) (T : ℝ) :
    ((slopes n).filter fun j => T < (M.gcd (m j):ℝ)) ⊆
        (slopes n).filter (fun j => T < (M.gcd (f j*g j):ℝ)) := by
  intro j hj
  obtain ⟨hj,hlt⟩ := mem_filter.mp hj
  have he : M.gcd (m j) ≤ M.gcd (f j*g j) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (hd j hj)))
  exact mem_filter.mpr ⟨hj,lt_of_lt_of_le hlt (Nat.cast_le.mpr he)⟩

theorem recovery_packet (h : RegularCounts n Y) {f g : Pair → ℕ}
    (hf : Elementary f) (hg : Elementary g) {m : Pair → ℕ} (hm : ∀ z ∈ slopes n, 0 < m z)
    (hd : ∀ z ∈ slopes n, m z ∣ f z*g z) : Conclusion n (slopes n) m Y := by
  have hq (z : Pair) (hz : z ∈ slopes n) : m z ≤ limitQ n ^ 2 := by
    obtain ⟨h₁,h₁'⟩ := elementary_range hf h.k hz
    obtain ⟨h₂,h₂'⟩ := elementary_range hg h.k hz
    rw [sq]
    exact (Nat.le_of_dvd (Nat.mul_pos h₁ h₂) (hd z hz)).trans (Nat.mul_le_mul h₁' h₂')
  apply conclusion_of_counts h.npos _ _ h.large hm
  · intro i hi j hj
    refine (Nat.mul_le_mul (hq i hi) (hq j hj)).trans ?_
    rw [← pow_add]
    exact h.qpow 4 (by decide) (by decide)
  · intro i hi
    have hmn := (hq i hi).trans (h.qpow 2 (by decide) (by decide))
    have hy := h.pos
    have ht := product_bad h hf hg (hm i hi) hmn (by positivity : 0 ≤ Y^2000)
    rw [← pow_mul,show 2000*2=(4000:ℕ) by decide] at ht
    have hsub := gcd_subset hd (hm i hi) (Y^4000)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [← div_eq_mul_inv]
    apply tail_algebra h (Nat.cast_nonneg _) (by positivity)
    rw [← pow_add]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one
      (by decide : 10+500 ≤ (2000:ℕ))) (Nat.cast_nonneg _)).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)


end IndependentPowerAudit.Packet

end

end
