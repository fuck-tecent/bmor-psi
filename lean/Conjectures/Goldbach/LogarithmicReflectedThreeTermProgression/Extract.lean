import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Select

/-!
The support of the local prime weight lies in the first quarter of the
cyclic group. Thus the sums of the two endpoints and of the two copies
of the centre coincide as integers. The resulting positive step is a
multiple of the wheel. In a window over a bad target only the zero step
can contribute, and one copy of the weight is retained for averaging.
-/

noncomputable section
namespace ShortAP
open Filter Finset
open scoped BigOperators Classical

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ} {ω : ℕ × ℕ}

private theorem prime_of_f {x : ℤ} (hx : f X x ≠ 0) : x.toNat.Prime := by
  by_contra h
  exact hx (by simp [f,PrimeMid.w,h])

section
variable [NeZero q] {x y z d : ZMod q}

omit [NeZero q] in
private theorem F_support (hz : F X ω z ≠ 0) :
    z.val < q / 4 ∧ (ω.2 + W X * z.val).Prime ∧
      (ω.1 - (ω.2 + W X * z.val)).Prime := by
  rw [F] at hz
  split at hz
  next h =>
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hz
    have ha := prime_of_f hl
    have hb := prime_of_f hr
    rw [coord, ← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast] at ha
    rw [coord, ← Int.natCast_mul, ← Int.natCast_add] at hb
    have hsub (m n : ℕ) : ((m:ℤ)-n).toNat = m-n := by omega
    rw [hsub] at hb
    exact ⟨h,ha,hb⟩
  next => exact (hz rfl).elim

private theorem AP_unwrap (hx : x.val < q / 4) (hy : y.val < q / 4) (hz : z.val < q / 4)
    (he : x + y = z + z) : x.val + y.val = z.val + z.val := by
  have hc : (((x.val+y.val:ℕ):ZMod q)) = ((z.val+z.val:ℕ):ZMod q) := by
    simp only [Nat.cast_add, ZMod.natCast_zmod_val, he]
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  change (x.val + y.val) % q = (z.val + z.val) % q at h
  rwa [Nat.mod_eq_of_lt (show x.val+y.val < q by omega),
       Nat.mod_eq_of_lt (show z.val+z.val < q by omega)] at h

private theorem AP_ordered (hs : Sample X A q a b N₀ E)
    (h6 : 6 ∣ W X) (hH : 100 * H X ≤ X) (hω : ω ∈ windows X b E)
    (hx : F X ω x ≠ 0) (hz : F X ω z ≠ 0) (hy : F X ω y ≠ 0)
    (he : x.val + y.val = z.val + z.val) (hlt : x.val < z.val) : ok X ω.1 := by
  let e := z.val - x.val
  have he₁ : z.val = x.val + e := by unfold e; omega
  have he₂ : y.val = x.val + 2 * e := by unfold e; omega
  let p := ω.2 + W X * x.val
  let r := W X * e
  have hp₁ : p + r = ω.2 + W X * z.val := by
    rw [he₁]
    unfold p r
    ring
  have hp₂ : p + 2 * r = ω.2 + W X * y.val := by
    rw [he₂]
    unfold p r
    ring
  have hr : 0 < r := Nat.mul_pos (W_pos _) (Nat.sub_pos_of_lt hlt)
  have hr' : r ≤ H X := by
    have heq : e ≤ q := (Nat.sub_le _ _).trans z.val_lt.le
    rw [show r = e * W X by exact Nat.mul_comm _ _]
    exact (Nat.mul_le_mul_right _ (heq.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 20)))).trans hs.upper
  obtain ⟨hlo,hhi,hleft,-⟩ := hs.coord_raw hω x
  have hright := (hs.coord_raw hω y).2.2.2
  have hpos := (W_pos X).trans_le hs.W_le_H
  change X/3 < p at hleft
  refine ⟨p,r,by omega,hr,dvd_mul_of_dvd_left h6 _,hr',by omega,by omega,?_⟩
  intro i hi
  interval_cases i
  · rw [zero_mul, add_zero]
    exact (F_support hx).2
  · rw [one_mul, hp₁]
    exact (F_support hz).2
  · rw [hp₂]
    exact (F_support hy).2

theorem ok_of_nontrivial (hs : Sample X A q a b N₀ E)
    (h6 : 6 ∣ W X) (hH : 100 * H X ≤ X) (hω : ω ∈ windows X b E)
    (hd : d ≠ 0) (hz : F X ω z ≠ 0) (hp : F X ω (z+d) ≠ 0)
    (hm : F X ω (z-d) ≠ 0) : ok X ω.1 := by
  have he := AP_unwrap (F_support hp).1 (F_support hm).1 (F_support hz).1 (by abel)
  have hne : (z+d).val ≠ z.val := by
    intro h
    have hx : z+d = z := by
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun i : ℕ => (i:ZMod q)) h
    exact hd (add_left_cancel (hx.trans (add_zero z).symm))
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact AP_ordered hs h6 hH hω hp hz hm he hl
  · exact AP_ordered hs h6 hH hω hm hz hp ((Nat.add_comm _ _).trans he) (by omega)

private theorem AP_bad_point (hs : Sample X A q a b N₀ E)
    (hbad : E ⊆ bad X) (h6 : 6 ∣ W X) (hH : 100 * H X ≤ X) (hω : ω ∈ windows X b E)
    (z : ZMod q) :
    F X ω z * P (F X ω) z = F X ω z * (F X ω z * F X ω z / q) := by
  by_cases hz : F X ω z = 0
  · rw [hz, zero_mul, zero_mul]
  have hn : ¬ ok X ω.1 := (mem_filter.mp (hbad (mem_product.mp hω).1)).2.2
  rw [P, expect_eq_sum_div_card, card_univ, ZMod.card,
    sum_eq_single_of_mem 0 (mem_univ _), add_zero, sub_zero]
  intro d _ hd
  by_contra h
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp h
  exact hn (ok_of_nontrivial hs h6 hH hω hd hz hp hm)

private theorem AP_bad_window (hs : Sample X A q a b N₀ E) (hν : Sieve X ν)
    (hbad : E ⊆ bad X) (h6 : 6 ∣ W X) (hH : 100 * H X ≤ X) (hω : ω ∈ windows X b E) :
    countAP (F (q:=q) X ω) ≤
      (40 * (L X:ℝ))^4 / q * density (wt (q:=q) X ν ω) := by
  rw [countAP, density, mul_expect]
  apply expect_le_expect
  intro z _
  obtain ⟨h0,hf,hw⟩ := hs.f_le hH hν hω z
  rw [AP_bad_point hs hbad h6 hH hω]
  calc
    _ ≤ wt X ν ω z * (((40 * (L X:ℝ))^2) * ((40 * (L X:ℝ))^2) / q) := by
      have hu := hf.trans hw
      exact mul_le_mul hf (div_le_div_of_nonneg_right
        (mul_le_mul hu hu h0 (by positivity)) (Nat.cast_nonneg _))
        (div_nonneg (mul_nonneg h0 h0) (Nat.cast_nonneg _)) (h0.trans hf)
    _ = _ := by ring

theorem count_bad (hs : Sample X A q a b N₀ E) (hν : Sieve X ν)
    (hbad : E ⊆ bad X) (h6 : 6 ∣ W X) (hH : 100 * H X ≤ X)
    (hw : (𝔼 ω ∈ windows X b E, density (wt (q:=q) X ν ω)) ≤ 2) :
    (𝔼 ω ∈ windows X b E, countAP (F (q:=q) X ω)) ≤ 2 * (40 * (L X:ℝ))^4 / q := by
  refine (expect_le_expect (fun ω hω => AP_bad_window hs hν hbad h6 hH hω)).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (40 * (L X:ℝ))^4 / q)).trans_eq
    (by ring)

end

def PositiveCounts : Prop :=
  ∀ A : ℕ, ∃ v : ℝ, 0 < v ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q] (a b N₀ : ℕ) (E : Finset ℕ),
      Sample X A q a b N₀ E → ∃ ν : ℤ → ℝ, Sieve X ν ∧
        (𝔼 ω ∈ windows X b E, density (wt (q:=q) X ν ω)) ≤ 2 ∧
        v ≤ (𝔼 ω ∈ windows X b E, countAP (F (q:=q) X ω))

theorem bad_bound (hp : PositiveCounts) :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((bad X).card : ℝ) * ((Nat.log 2 X : ℕ) : ℝ) ^ A ≤ C * (X : ℝ) := by
  intro A
  obtain ⟨v,hv,hcount⟩ := hp A
  have hfinal : ∀ᶠ X : ℕ in atTop, 4 ≤ X ∧
      ((bad X).card : ℝ) * (L X:ℝ)^A ≤ (X:ℝ) := by
    filter_upwards [eventually_ge_atTop 4, select_bad A, eventually_six_dvd_W,
      eventually_H_le, hcount, eventually_count_small hv] with X hX hsel h6 hH hc hsmall
    refine ⟨hX, le_of_not_gt fun h => ?_⟩
    obtain ⟨q,a,b,N₀,E,hs,hbad⟩ := hsel h
    let : NeZero q := ⟨hs.prime.ne_zero⟩
    obtain ⟨ν,hν,hw,hv'⟩ := hc q a b N₀ E hs
    exact (hsmall q hs.lower).not_ge (hv'.trans (count_bad hs hν hbad h6 hH hw))
  obtain ⟨x,hx⟩ := eventually_atTop.1 hfinal
  exact ⟨1,one_pos,x,(hx x le_rfl).1,fun X hX => by rw [one_mul]; exact (hx X hX).2⟩

end ShortAP
