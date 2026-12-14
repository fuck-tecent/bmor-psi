import Conjectures.Goldbach.PcErhPrimeMobiusFourier.Prime

noncomputable section
open Finset
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
namespace PCFourier

def units (r : ℕ) : Finset ℕ := (Icc 1 r).filter (fun u => u.Coprime r)

theorem find_unit {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : a.natAbs.Coprime q) :
    ∃ u ∈ units q, ∃ k : ℤ, a + u = (q:ℤ) * k := by
  have hq' : (0:ℤ) < q := by omega
  let u := q - (a % (q:ℤ)).toNat
  let k := a / (q:ℤ) + 1
  have h0 := Int.emod_nonneg a hq'.ne'
  have h1 := Int.emod_lt_of_pos a hq'
  have hu : (u:ℤ) = (q:ℤ) - a % (q:ℤ) := by unfold u; omega
  have he : a + (u:ℤ) = (q:ℤ)*k := by
    rw [hu, show k = a / (q:ℤ) + 1 from rfl, mul_add, mul_one]
    linarith [Int.emod_add_mul_ediv a (q:ℤ)]
  have hcop : IsCoprime a (q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha)
  obtain ⟨x,y,hxy⟩ := hcop
  have hco : IsCoprime (u:ℤ) (q:ℤ) := by
    refine ⟨-x,y+x*k,?_⟩
    linear_combination hxy - x * he
  refine ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,k,he⟩
  simpa using Int.isCoprime_iff_nat_coprime.mp hco

theorem uniq_residue {u v r : ℕ} (hu : u ∈ units r) (hv : v ∈ units r)
    (h : (r:ℤ) ∣ (u:ℤ) - v) : u = v := by
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp (mem_filter.mp hu).1
  obtain ⟨hv1,hv2⟩ := mem_Icc.mp (mem_filter.mp hv).1
  have hd := Int.natCast_dvd.mp h
  by_contra hn
  have hm := Nat.le_of_dvd (show 0 < ((u:ℤ)-v).natAbs by omega) hd
  omega

theorem match_unit {q r u v : ℕ} {a k l : ℤ} (ha : a.natAbs.Coprime q)
    (hu : u ∈ units r) (hv : v ∈ units q) (he : a + v = (q:ℤ) * k)
    (h : a * r + (q:ℤ) * u = q * r * l) : r = q ∧ u = v := by
  have h1 : IsCoprime (q:ℤ) a := (Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha.symm))
  have h2 : IsCoprime (r:ℤ) (u:ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using (mem_filter.mp hu).2.symm)
  have hqr : (q:ℤ) ∣ (r:ℤ) := h1.dvd_of_dvd_mul_left ⟨r*l-u,by linarith only [h]⟩
  have hrq : (r:ℤ) ∣ (q:ℤ) := h2.dvd_of_dvd_mul_right ⟨q*l-a,by linarith only [h]⟩
  have hr := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hrq) (Int.natCast_dvd_natCast.mp hqr)
  subst r
  have hq : (q:ℤ) ≠ 0 := by
    have := mem_Icc.mp (mem_filter.mp hv).1
    omega
  have h3 : a + (u:ℤ) = (q:ℤ) * l := by
    apply mul_left_cancel₀ hq
    linarith only [h]
  exact ⟨rfl,uniq_residue hu hv ⟨l-k,by linarith only [h3,he]⟩⟩


def shift (x : ℝ) := x - round x

theorem int_gap {z : ℤ} (hz : z ≠ 0) : (1:ℝ) ≤ |(z:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hz; omega)

theorem shift_unique {r u v : ℕ} (hr : 1 ≤ r) (hu : u ∈ units r) (hv : v ∈ units r)
    (θ : ℝ) (h₁ : 2 * (r:ℝ) * |shift (θ + (u:ℝ)/r)| < 1)
    (h₂ : 2 * (r:ℝ) * |shift (θ + (v:ℝ)/r)| < 1) : u = v := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  let x := θ + (u:ℝ)/r
  let y := θ + (v:ℝ)/r
  let z := (u:ℤ) - v - r * (round x - round y)
  have he : (z:ℝ) = (r:ℝ) * (shift x - shift y) := by
    dsimp [shift,z,x,y]
    push_cast
    field_simp
    ring
  by_contra h
  have hn : z ≠ 0 := fun hz => h (uniq_residue hu hv ⟨round x - round y, sub_eq_zero.mp hz⟩)
  have hb := int_gap hn
  rw [he, abs_mul, abs_of_pos hr'] at hb
  have hm := mul_le_mul_of_nonneg_left (abs_sub (shift x) (shift y)) hr'.le
  change 2 * (r:ℝ) * |shift x| < 1 at h₁
  change 2 * (r:ℝ) * |shift y| < 1 at h₂
  linarith only [h₁,h₂,hb,hm]

theorem shift_gap {q r u v J : ℕ} {a k : ℤ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : a.natAbs.Coprime q) (hu : u ∈ units r) (hv : v ∈ units q)
    (he : a + v = (q:ℤ) * k) (hne : ¬(r = q ∧ u = v)) (hrJ : 2*r ≤ J)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J)) :
    1 ≤ 2 * ((q:ℝ) * r) * |shift ((a:ℝ)/q + β + (u:ℝ)/r)| := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hJ' : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  let x := (a:ℝ)/q + β + (u:ℝ)/r
  let z := a * r + (q:ℤ)*u - q*r*round x
  have hn : z ≠ 0 := fun hz => hne (match_unit ha hu hv he (sub_eq_zero.mp hz))
  have heq : (z:ℝ) = ((q:ℝ) * r) * (shift x - β) := by
    dsimp [z,shift,x]
    push_cast
    field_simp
    ring
  have hb := int_gap hn
  rw [heq, abs_mul, abs_of_pos (mul_pos hq' hr')] at hb
  have h1 := hb.trans (mul_le_mul_of_nonneg_left (abs_sub (shift x) β) (by positivity))
  have h2 : 2 * ((q:ℝ) * r) * |β| ≤ 1 := by
    calc
      _ ≤ ((q:ℝ) * J) * |β| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have : (2:ℝ) * r ≤ J := by exact_mod_cast hrJ
        nlinarith
      _ ≤ _ := by linarith [(le_div_iff₀ (mul_pos hq' hJ')).mp hβ]
  change 1 ≤ 2 * ((q:ℝ) * r) * |shift x|
  linarith only [h1,h2]

theorem geom_period (A B : ℕ) (x : ℝ) (z : ℤ) : geom A B (x + z) = geom A B x := by
  refine sum_congr rfl fun n _ => ?_
  rw [add_mul,ee_add,show (z:ℝ) * n = ((z * (n:ℤ) : ℤ):ℝ) by push_cast; rfl,ee_int,mul_one]

theorem geom_bound (A B : ℕ) (x M : ℝ) (h : 1 ≤ 2 * M * |shift x|) :
    ‖geom A B x‖ ≤ M := by
  have hp : 0 < |shift x| := lt_of_le_of_ne (abs_nonneg _) (fun he => by
    rw [← he, mul_zero] at h
    norm_num at h)
  have he : geom A B x = geom A B (shift x) := by
    simpa only [shift, sub_add_cancel] using geom_period A B (shift x) (round x)
  rw [he]
  exact (norm_sum_Ioc_ee_le A B hp (abs_sub_round x)).trans
    ((div_le_iff₀ (by positivity)).mpr (by linarith only [h]))

theorem geom_size (A B : ℕ) (x : ℝ) : ‖geom A B x‖ ≤ (B : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ee, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.sub_le B A

theorem sum_except (A B : ℕ) {q r v J : ℕ} {a k : ℤ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : a.natAbs.Coprime q) (hv : v ∈ units q)
    (he : a + v = (q:ℤ) * k) (hrJ : 2*r ≤ J)
    {β : ℝ} (hβ : |β| ≤ 1 / ((q:ℝ) * J))
    (s : Finset ℕ) (hs : s ⊆ units r) (hne : ∀ u ∈ s, ¬(r = q ∧ u = v)) :
    ‖∑ u ∈ s, geom A B ((a:ℝ)/q + β + (u:ℝ)/r)‖ ≤ (q:ℝ)*r + (r:ℝ)*r := by
  let θ := (a:ℝ)/q + β
  let near := fun u : ℕ => 2 * (r:ℝ) * |shift (θ + (u:ℝ)/r)| < 1
  let G := fun u : ℕ => geom A B (θ + (u:ℝ)/r)
  have hcard : (s.filter near).card ≤ 1 := by
    rw [card_le_one_iff]
    intro u w hu hw
    rw [mem_filter] at hu hw
    exact shift_unique hr (hs hu.1) (hs hw.1) θ hu.2 hw.2
  have hcard' : (s.filter (fun u => ¬ near u)).card ≤ r := by
    have hsub : s.filter (fun u => ¬ near u) ⊆ Icc 1 r :=
      (filter_subset _ _).trans (hs.trans (filter_subset _ _))
    have h := card_le_card hsub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h
  change ‖∑ u ∈ s, G u‖ ≤ _
  rw [← sum_filter_add_sum_filter_not s near G]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u ∈ s.filter near, (q:ℝ)*r := by
        apply sum_le_sum
        intro u hu
        have h := (mem_filter.mp hu).1
        exact geom_bound A B _ _ (shift_gap hq hr ha (hs h) hv he (hne u h) hrJ hβ)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcard)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _u ∈ s.filter (fun u => ¬ near u), (r:ℝ) := by
        apply sum_le_sum
        intro u hu
        exact geom_bound A B _ _ (not_lt.mp (mem_filter.mp hu).2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard') (by positivity)

end PCFourier
