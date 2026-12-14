import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchOuterFinish
import Conjectures.TwinPrimes.RefinedChenCount1715218.TriplePack002

open Filter Finset Real ChenSwitch
open scoped Classical Topology

namespace Chen1715.Cover

noncomputable section

def zCut : ℝ := 21 / 200
def beta : ℝ := 208 / 625

def sourceShape (X : ℕ) (high : Bool) (w : PrimeTriple) : Prop :=
  w.1.Prime ∧ w.2.1.Prime ∧ w.2.2.Prime ∧ w.1 < w.2.1 ∧ w.2.1 < w.2.2 ∧
  zCut ≤ exponent X w.1 ∧ beta ≤ exponent X w.2.1 ∧
  (if high then beta ≤ exponent X w.1 else exponent X w.1 < beta)

def sourcePrimes (X : ℕ) (high : Bool) : Finset ℕ :=
  (range (X+1)).filter (fun p => p.Prime ∧
    ∃ w : PrimeTriple, sourceShape X high w ∧ p+2 = tripleProduct w)

def live (X : ℕ) (high : Bool) (w : PrimeTriple) : Prop :=
  sourceShape X high w ∧ InWindow X 0 w

def active (ρ : ℝ) (X : ℕ) (high : Bool) : Finset PrimeTriple :=
  (geoIndices ρ X).filter (fun i => ∃ w, live X high w ∧ tripleKey ρ w = i)

def chosen (ρ : ℝ) (i : PrimeTriple) : Finset PrimeTriple :=
  (geoBox ρ i).filter (fun w => w.1 < w.2.2 ∧ (tripleProduct w-2).Prime)

theorem active_witness {ρ : ℝ} (hρ : 1 < ρ) {X : ℕ} {high : Bool} {i : PrimeTriple}
    (hi : i ∈ active ρ X high) :
    ∃ w ∈ geoBox ρ i, live X high w :=
  by
    obtain ⟨_,w,hw,hkey⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr,hs,ht,_⟩ := hw.1
    exact ⟨w, (mem_geoBox hρ).mpr ⟨hr,hs,ht,hkey⟩, hw⟩

def endpoint (u : ℝ) : ℕ := ⌈u⌉₊ - 1

theorem endpoint_bounds {u : ℝ} (hu : 0 < u) :
    u-1 ≤ (endpoint u : ℝ) ∧ (endpoint u : ℝ) < u := by
  have h : 1 ≤ ⌈u⌉₊ := Nat.ceil_pos.mpr hu
  unfold endpoint
  rw [Nat.cast_sub h, Nat.cast_one]
  constructor
  · linarith only [Nat.le_ceil u]
  · linarith only [Nat.ceil_lt_add_one hu.le]

theorem geo_endpoints {ρ : ℝ} (hρ : 1 < ρ) (i : ℕ) :
    geoPrimes ρ i =
      (Ioc (endpoint (geoBase ρ i)) (endpoint (ρ*geoBase ρ i))).filter Nat.Prime := by
  ext p
  rw [mem_geoPrimes hρ, Finset.mem_filter, Finset.mem_Ioc]
  have hi : 0 < geoBase ρ i := exp_pos _
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hl : 1 ≤ ⌈geoBase ρ i⌉₊ := Nat.ceil_pos.mpr hi
  have hu : 1 ≤ ⌈ρ*geoBase ρ i⌉₊ := Nat.ceil_pos.mpr (mul_pos hρ₀ hi)
  have he (hpos : 0 < p) :
      geoKey ρ p = i ↔ geoBase ρ i ≤ (p:ℝ) ∧ (p:ℝ) < ρ*geoBase ρ i := by
    constructor
    · intro hp
      simpa only [hp] using geoKey_bounds hρ hpos
    · rintro ⟨hp,hp'⟩
      have hpos : 0 < p := Nat.cast_pos.mp (hi.trans_le hp)
      obtain ⟨ha,hb⟩ := geoKey_log_bounds hρ hpos
      have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hpos
      have hlog₀ := log_pos hρ
      have h₁ := (log_le_log hi hp)
      have h₂ := (log_lt_log hp₀ hp')
      rw [geoBase, log_exp] at h₁
      rw [log_mul hρ₀.ne' hi.ne', geoBase, log_exp] at h₂
      have h₃ : (i:ℝ) < (geoKey ρ p : ℝ) + 1 := by
        apply lt_of_mul_lt_mul_right _ hlog₀.le
        exact h₁.trans_lt hb
      have h₄ : (geoKey ρ p : ℝ) < (i:ℝ) + 1 := by
        apply lt_of_mul_lt_mul_right _ hlog₀.le
        rw [add_mul,one_mul,add_comm]
        exact ha.trans_lt h₂
      exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h₄))
        (Nat.lt_succ_iff.mp (by exact_mod_cast h₃))
  rw [endpoint, endpoint]
  constructor
  · rintro ⟨hp, hkey⟩
    have h := (he hp.pos).mp hkey
    have h₁ := Nat.ceil_le.mpr h.1
    have h₂ := Nat.lt_ceil.mpr h.2
    exact ⟨⟨by omega, by omega⟩, hp⟩
  · rintro ⟨⟨h₁,h₂⟩, hp⟩
    exact ⟨hp, (he hp.pos).mpr ⟨Nat.ceil_le.mp (by omega),Nat.lt_ceil.mp (by omega)⟩⟩

def middleLower (ρ : ℝ) (i : PrimeTriple) : ℕ := endpoint (geoBase ρ i.2.1)
def middleUpper (ρ : ℝ) (i : PrimeTriple) : ℕ := endpoint (ρ*geoBase ρ i.2.1)
def cofactorLower (ρ : ℝ) (i : PrimeTriple) : ℕ := ⌊geoBase ρ i.1 * geoBase ρ i.2.2⌋₊
def smallLower (ρ : ℝ) (i : PrimeTriple) : ℕ := endpoint (geoBase ρ i.1)

def cofactorSet (ρ : ℝ) (i : PrimeTriple) : Finset ℕ :=
  (geoPrimes ρ i.1 ×ˢ geoPrimes ρ i.2.2).image (fun rt => rt.1 * rt.2)

def rectangleSelected (N V : ℕ) (J : Finset ℕ) : Finset (ℕ × ℕ) :=
  (((Ioc N V).filter Nat.Prime) ×ˢ J).filter (fun nm => (nm.1 * nm.2 - 2).Prime)

theorem box_count {ρ : ℝ} (hρ : 1 < ρ) (i : PrimeTriple) :
    (chosen ρ i).card ≤
      (rectangleSelected (middleLower ρ i) (middleUpper ρ i) (cofactorSet ρ i)).card := by
  classical
  let f : PrimeTriple → ℕ × ℕ := fun w => (w.2.1, w.1 * w.2.2)
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    obtain ⟨hbox,_,hp⟩ := Finset.mem_filter.mp hw
    obtain ⟨hr,hs,ht⟩ := by
      simpa only [geoBox, Finset.mem_product] using hbox
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
    · simpa only [f, middleLower, middleUpper, ← geo_endpoints hρ] using hs
    · exact Finset.mem_image.mpr ⟨(w.1,w.2.2),Finset.mem_product.mpr ⟨hr,ht⟩,rfl⟩
    · simpa only [f, tripleProduct, mul_left_comm, mul_assoc] using hp
  · rintro ⟨r,s,t⟩ hw ⟨r',s',t'⟩ hw' he
    obtain ⟨hb, hrt, _⟩ := Finset.mem_filter.mp hw
    obtain ⟨hb', hrt', _⟩ := Finset.mem_filter.mp hw'
    obtain ⟨hr,_,ht,_⟩ := (mem_geoBox hρ).mp hb
    obtain ⟨hr',_,ht',_⟩ := (mem_geoBox hρ).mp hb'
    change (s, r*t) = (s', r'*t') at he
    obtain ⟨hs,hrtEq⟩ := by simpa only [Prod.mk.injEq] using he
    have h₁ := hr.dvd_mul.mp (show r ∣ r'*t' from hrtEq ▸ dvd_mul_right r t)
    have h₂ := hr'.dvd_mul.mp (show r' ∣ r*t from hrtEq.symm ▸ dvd_mul_right r' t')
    have heq : r = r' := by
      rcases h₁ with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hr hr').mp h
      rcases h₂ with h' | h'
      · exact ((Nat.prime_dvd_prime_iff_eq hr' hr).mp h').symm
      have h₃ := (Nat.prime_dvd_prime_iff_eq hr ht').mp h
      have h₄ := (Nat.prime_dvd_prime_iff_eq hr' ht).mp h'
      change r = t' at h₃
      change r' = t at h₄
      change r < t at hrt
      change r' < t' at hrt'
      omega
    subst r'
    have hrpos : 0 < r := hr.pos
    have heq' : t = t' := Nat.eq_of_mul_eq_mul_left hrpos hrtEq
    subst s'
    subst t'
    rfl

theorem raw_box_count (ρ : ℝ) (i : PrimeTriple) :
    (geoPrimes ρ i.2.1).card * (cofactorSet ρ i).card ≤ (geoBox ρ i).card := by
  unfold geoBox cofactorSet
  rw [Finset.card_product, Finset.card_product]
  have h := Finset.card_image_le (f := fun rt : ℕ × ℕ => rt.1 * rt.2)
    (s := geoPrimes ρ i.1 ×ˢ geoPrimes ρ i.2.2)
  rw [Finset.card_product] at h
  refine (Nat.mul_le_mul_left _ h).trans_eq ?_
  ring

end
end Chen1715.Cover
