import Conjectures.Goldbach.Hx1454MeanSquare.Part002
import Conjectures.Goldbach.Hx1454MeanSquare.Part036
import Conjectures.Goldbach.Hx1454MeanSquare.Part039
import Conjectures.Goldbach.Hx1454MeanSquare.Part040

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.RichEdge -/
section
namespace HXMS19.RichEdge

open Finset

noncomputable def W (A α : ℝ) (q h : ℤ) : ℝ :=
  (q : ℝ) + |A * ((q : ℝ) * α - h)|

theorem W_pos {A α : ℝ} {q h : ℤ} (hq : 0 < q) : 0 < W A α q h := by
  unfold W
  positivity

def edgeIndex (t q₀ h₀ q h : ℤ) : ℤ := (q₀ * h - h₀ * q) / t

variable {s t j q₀ h₀ q h i : ℤ} {S A F T α : ℝ}

theorem edgeIndex_spec {x₀ x : ℤ} (hst : IsCoprime s t)
    (he₀ : s * h₀ - t * x₀ = q₀ * j) (he : s * h - t * x = q * j) :
    q₀ * h - h₀ * q = t * edgeIndex t q₀ h₀ q h := by
  unfold edgeIndex
  rw [mul_comm h₀ q, mul_comm t, Int.ediv_mul_cancel (PathArithmetic.edge_index hst he₀ he)]

theorem fixed_edge_indices {Q : Finset ℤ} {num : ℤ → ℤ} (hst : IsCoprime s t)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hq : ∀ r ∈ Q, 0 < r) (href : q₀ ∈ Q) (hmax : ∀ r ∈ Q, r ≤ q₀)
    (hred : IsCoprime (num q₀) q₀) :
    let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
    (∀ r ∈ Q, q₀ * num r - num q₀ * r = t * J r) ∧ Set.InjOn J Q ∧ J q₀ = 0 := by
  obtain ⟨x₀, he₀⟩ := he q₀ href
  let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
  have hJ (r : ℤ) (hr : r ∈ Q) : q₀ * num r - num q₀ * r = t * J r := by
    obtain ⟨x, hx⟩ := he r hr
    exact edgeIndex_spec hst he₀ hx
  refine ⟨hJ, ?_, by simp [edgeIndex, mul_comm q₀]⟩
  intro a ha b hb hab
  have hd : q₀ * num a - num q₀ * a = q₀ * num b - num q₀ * b := by
    rw [hJ a ha, hJ b hb, show J a = J b from hab]
  obtain ⟨m, ⟨hm, _⟩, _⟩ := PathArithmetic.determinant_fiber hred.symm hd
  have hdvd : q₀ ∣ a - b := ⟨m, hm⟩
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  have ha' := hq a ha
  have hb' := hq b hb
  have hma := hmax a ha
  have hmb := hmax b hb
  omega

theorem index_weight_bound (α : ℝ) (hA : 0 ≤ A) (ht : 0 ≤ (t : ℝ))
    (hq₀ : 0 < q₀) (hq : 0 < q) (he : q₀ * h - h₀ * q = t * i) :
    A * (t : ℝ) * |(i : ℝ)| ≤ W A α q₀ h₀ * W A α q h := by
  have hq₀' : 0 ≤ (q₀ : ℝ) := by positivity
  have hq' : 0 ≤ (q : ℝ) := by positivity
  have he' : (q₀ : ℝ) * h - (h₀ : ℝ) * q = (t : ℝ) * i := by exact_mod_cast he
  let d₀ := A * ((q₀ : ℝ) * α - h₀)
  let d := A * ((q : ℝ) * α - h)
  have hid : A * (t : ℝ) * i = (q : ℝ) * d₀ - (q₀ : ℝ) * d := by
    unfold d₀ d
    linear_combination -A * he'
  calc
    _ = |A * (t : ℝ) * i| := by rw [abs_mul, abs_of_nonneg (mul_nonneg hA ht)]
    _ ≤ |(q : ℝ) * d₀| + |(q₀ : ℝ) * d| := hid ▸ abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul (q₀ : ℝ), abs_of_nonneg hq₀', abs_of_nonneg hq']
      change _ ≤ ((q₀ : ℝ) + |d₀|) * ((q : ℝ) + |d|)
      nlinarith only [mul_nonneg hq₀' hq', mul_nonneg (abs_nonneg d₀) (abs_nonneg d)]

private theorem sqrt_step {x : ℝ} (hx : 1 ≤ x) :
    1 / √x ≤ 2 * (√x - √(x - 1)) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hx')).mpr
  nlinarith only [Real.sq_sqrt hx'.le, Real.sq_sqrt (sub_nonneg.mpr hx),
    sq_nonneg (√x - √(x - 1))]

variable {ι : Type*} {I : Finset ι} {J : ι → ℤ} {L : ℝ}

theorem sum_inv_sqrt_pos (hinj : Set.InjOn J I) (hpos : ∀ a ∈ I, 0 < J a)
    (hle : ∀ a ∈ I, (J a : ℝ) ≤ L) :
    ∑ a ∈ I, 1 / √(J a : ℝ) ≤ 2 * √L := by
  classical
  induction I using Finset.strongInductionOn generalizing L with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty]
      positivity
    obtain ⟨a, ha, hm⟩ := exists_max_image I J h
    have hrest (b : ι) (hb : b ∈ I.erase a) : (J b : ℝ) ≤ (J a : ℝ) - 1 := by
      obtain ⟨hne, hb'⟩ := mem_erase.mp hb
      have hne' : J b ≠ J a := fun he => hne (hinj hb' ha he)
      have hba := hm b hb'
      exact_mod_cast (show J b ≤ J a - 1 by omega)
    have hsum := ih (I.erase a) (erase_ssubset ha)
      (fun _ hb _ hc => hinj (mem_of_mem_erase hb) (mem_of_mem_erase hc))
      (fun b hb => hpos b (mem_of_mem_erase hb)) hrest
    have h1 : 1 ≤ (J a : ℝ) := by exact_mod_cast (show 1 ≤ J a from hpos a ha)
    rw [← sum_erase_add _ _ ha]
    linarith only [hsum, sqrt_step h1, Real.sqrt_le_sqrt (hle a ha)]

theorem sum_inv_sqrt_abs (hinj : Set.InjOn J I) (hne : ∀ a ∈ I, J a ≠ 0)
    (hle : ∀ a ∈ I, |(J a : ℝ)| ≤ L) :
    ∑ a ∈ I, 1 / √|(J a : ℝ)| ≤ 4 * √L := by
  let P := I.filter fun a => 0 < J a
  let N := I.filter fun a => ¬ 0 < J a
  have hp (a : ι) (ha : a ∈ P) : 0 < J a := (mem_filter.mp ha).2
  have hn (a : ι) (ha : a ∈ N) : 0 < -J a := by
    obtain ⟨ha', hna⟩ := mem_filter.mp ha
    have h := hne a ha'
    omega
  have hP : ∑ a ∈ P, 1 / √|(J a : ℝ)| ≤ 2 * √L := by
    calc
      _ = ∑ a ∈ P, 1 / √(J a : ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        rw [abs_of_pos (show 0 < (J a : ℝ) by exact_mod_cast hp a ha)]
      _ ≤ _ := sum_inv_sqrt_pos
        (fun _ ha _ hb => hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1) hp
        (fun a ha => (le_abs_self _).trans (hle a (mem_filter.mp ha).1))
  have hN : ∑ a ∈ N, 1 / √|(J a : ℝ)| ≤ 2 * √L := by
    calc
      _ = ∑ a ∈ N, 1 / √((-J a : ℤ) : ℝ) := by
        refine sum_congr rfl fun a ha => ?_
        rw [Int.cast_neg, abs_of_nonpos (show (J a : ℝ) ≤ 0 by
          exact_mod_cast le_of_not_gt (mem_filter.mp ha).2)]
      _ ≤ _ := by
        apply sum_inv_sqrt_pos (J := fun a => -J a) _ hn
        · intro a ha
          rw [Int.cast_neg]
          exact (neg_le_abs _).trans (hle a (mem_filter.mp ha).1)
        · intro a ha b hb hab
          exact hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (neg_injective hab)
  rw [← sum_filter_add_sum_filter_not I (fun a => 0 < J a)]
  exact (add_le_add hP hN).trans_eq (by ring)

theorem weighted_nonzero_sum {w : ι → ℝ} {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    (hinj : Set.InjOn J I) (hne : ∀ a ∈ I, J a ≠ 0)
    (hw : ∀ a ∈ I, 0 < w a ∧ w a ≤ B)
    (hsize : ∀ a ∈ I, D * |(J a : ℝ)| ≤ B * w a) :
    ∑ a ∈ I, 1 / √(w a) ≤ 4 * B ^ (3 / 2 : ℝ) / D := by
  let R := B / D
  have hR : 0 < R := div_pos hB hD
  have hJ (a : ι) (ha : a ∈ I) : |(J a : ℝ)| ≤ R * w a := by
    unfold R
    rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_comm]
    exact hsize a ha
  have hsum := sum_inv_sqrt_abs hinj hne fun a ha =>
    (hJ a ha).trans (mul_le_mul_of_nonneg_left (hw a ha).2 hR.le)
  calc
    _ ≤ ∑ a ∈ I, √R * (1 / √|(J a : ℝ)|) := by
      refine sum_le_sum fun a ha => ?_
      have hj : 0 < |(J a : ℝ)| := abs_pos.mpr (by exact_mod_cast hne a ha)
      rw [← mul_div_assoc, mul_one,
        div_le_div_iff₀ (Real.sqrt_pos.mpr (hw a ha).1) (Real.sqrt_pos.mpr hj), one_mul,
        ← Real.sqrt_mul hR.le]
      exact Real.sqrt_le_sqrt (hJ a ha)
    _ ≤ √R * (4 * √(R * B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = 4 * (√R * √R) * √B := by rw [Real.sqrt_mul hR.le]; ring
    _ = _ := by
      rw [Real.mul_self_sqrt hR.le, Real.sqrt_eq_rpow,
        show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hB, Real.rpow_one]
      unfold R
      ring

theorem fixed_edge_sum {Q : Finset ℤ} {num : ℤ → ℤ}
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F) (hT : 0 < T)
    (ht : S ≤ (t : ℝ)) (hst : IsCoprime s t)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hlo : ∀ r ∈ Q, T / 13 ≤ W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F) :
    ∑ r ∈ Q, 1 / √(W A α r (num r)) ≤
      √(13 / T) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A) := by
  rcases Q.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨q₀, href, hmax⟩ := exists_max_image Q id h
  let J := fun r => edgeIndex t q₀ (num q₀) r (num r)
  let w := fun r => W A α r (num r)
  obtain ⟨hdet, hinj, hzero⟩ := fixed_edge_indices hst he hq href hmax (hred q₀ href)
  have hw (r : ℤ) (hr : r ∈ Q) : 0 < w r := W_pos (hq r hr)
  have hbase : 1 / √(w q₀) ≤ √(13 / T) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (hw q₀ href) hT).mpr
    change (1 : ℝ) * T ≤ 13 * W A α q₀ (num q₀)
    linarith only [hlo q₀ href]
  have hsize (r : ℤ) (hr : r ∈ Q) : S * A * |(J r : ℝ)| ≤ 13 * F * w r := by
    calc
      _ ≤ A * (t : ℝ) * |(J r : ℝ)| := by
        rw [mul_comm S A]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA.le) (abs_nonneg _)
      _ ≤ w q₀ * w r := index_weight_bound α hA.le (hS.le.trans ht)
        (hq q₀ href) (hq r hr) (hdet r hr)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hhi q₀ href) (hw r hr).le
  rw [← sum_erase_add _ _ href, add_comm]
  refine add_le_add hbase (weighted_nonzero_sum (J := J) (w := w) (by positivity)
    (mul_pos hS hA) ?_ ?_ ?_ ?_)
  · exact fun _ ha _ hb => hinj (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  · intro r hr heq
    obtain ⟨hne, hr'⟩ := mem_erase.mp hr
    exact hne (hinj hr' href (heq.trans hzero.symm))
  · exact fun r hr => ⟨hw r (mem_of_mem_erase hr), hhi r (mem_of_mem_erase hr)⟩
  · exact fun r hr => hsize r (mem_of_mem_erase hr)

variable {Q : Finset ℤ} {num : ℤ → ℤ}

theorem fixed_edge_sum_cube
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F)
    (ht : S ≤ (t : ℝ)) (hst : IsCoprime s t)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (he : ∀ r ∈ Q, ∃ x : ℤ, s * num r - t * x = r * j)
    (hlo : ∀ r ∈ Q, S ^ 3 / 13 < W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F) :
    ∑ r ∈ Q, W A α r (num r) ^ (-1 / 2 : ℝ) ≤
      √(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A) := by
  refine le_trans (le_of_eq ?_) (fixed_edge_sum (T := S ^ 3) hS hA hF (by positivity)
    ht hst hq hred he (fun r hr => (hlo r hr).le) hhi)
  refine sum_congr rfl fun r hr => ?_
  rw [neg_div, Real.rpow_neg (W_pos (hq r hr)).le, ← Real.sqrt_eq_rpow, one_div]

open scoped Classical

theorem degree_sum {E : Finset ι} {row : ℤ → Finset ι} {w : ℤ → ℝ} {C : ℝ}
    (hrow : ∀ r ∈ Q, row r ⊆ E)
    (hedge : ∀ e ∈ E, ∑ r ∈ Q with e ∈ row r, w r ≤ C) :
    ∑ r ∈ Q, ((row r).card : ℝ) * w r ≤ (E.card : ℝ) * C := by
  calc
    _ = ∑ r ∈ Q, ∑ e ∈ E with e ∈ row r, w r := by
      refine sum_congr rfl fun r hr => ?_
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hrow r hr), sum_const, nsmul_eq_mul]
    _ = ∑ e ∈ E, ∑ r ∈ Q with e ∈ row r, w r := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ E, C := sum_le_sum hedge
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem through_sum {E : Finset ι} {row : ℤ → Finset ι} {M : ℤ → ℕ} {G Z : ℝ}
    (hS : 0 < S) (hA : 0 < A) (hF : 0 < F) (hGZ : 0 ≤ G * Z)
    (hq : ∀ r ∈ Q, 0 < r) (hred : ∀ r ∈ Q, IsCoprime (num r) r)
    (hlo : ∀ r ∈ Q, S ^ 3 / 13 < W A α r (num r))
    (hhi : ∀ r ∈ Q, W A α r (num r) ≤ 13 * F)
    (hrow : ∀ r ∈ Q, row r ⊆ E)
    (he : ∀ e ∈ E, ∃ s t j : ℤ, S ≤ (t : ℝ) ∧ IsCoprime s t ∧
      ∀ r ∈ Q, e ∈ row r → ∃ x : ℤ, s * num r - t * x = r * j)
    (hM : ∀ r ∈ Q, (M r : ℝ) ≤ 2 ^ 38 * (row r).card * S ^ 2 *
      √(G * Z / W A α r (num r))) :
    ∑ r ∈ Q, (M r : ℝ) ≤ 2 ^ 38 * S ^ 2 * √(G * Z) * E.card *
      (√(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A)) := by
  let w := fun r => 1 / √(W A α r (num r))
  let C := √(13 / S ^ 3) + 4 * (13 * F) ^ (3 / 2 : ℝ) / (S * A)
  have hb (e : ι) (he' : e ∈ E) : ∑ r ∈ Q with e ∈ row r, w r ≤ C := by
    obtain ⟨s, t, j, ht, hst, hex⟩ := he e he'
    exact fixed_edge_sum (T := S ^ 3) (j := j) hS hA hF (by positivity) ht hst
      (fun r hr => hq r (mem_filter.mp hr).1)
      (fun r hr => hred r (mem_filter.mp hr).1)
      (fun r hr => hex r (mem_filter.mp hr).1 (mem_filter.mp hr).2)
      (fun r hr => (hlo r (mem_filter.mp hr).1).le)
      (fun r hr => hhi r (mem_filter.mp hr).1)
  let c := 2 ^ 38 * S ^ 2 * √(G * Z)
  calc
    _ ≤ ∑ r ∈ Q, c * ((row r).card * w r) := by
      refine sum_le_sum fun r hr => (hM r hr).trans_eq ?_
      unfold c w
      rw [Real.sqrt_div hGZ]
      ring
    _ ≤ c * ((E.card : ℝ) * C) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (degree_sum hrow hb) (by unfold c; positivity)
    _ = _ := (mul_assoc _ _ _).symm

end HXMS19.RichEdge
end

/- Goldbach19.RichSum -/
section
namespace HXMS19.Rich.RichGraph

open Finset GraphBounds
open scoped Classical

variable {V : Type*} {g : RichGraph V} {P : Finset (Route V)} {n : V × V → Plane}

private theorem sum_at_middle (z : V) (Q : Finset ℤ) (hq : ∀ q ∈ Q, 0 < q)
    (hr : ∀ q : ℤ, 0 < q → RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q)
      (g.W q) g.S g.F (g.S ^ 3) g.K g.G) :
    ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) ≤
      2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * (g.out z).card *
        (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  let U := Q.filter fun q => 0 < (through (g.part P n q) z).card
  have pos (q : ℤ) (hu : q ∈ U) : 0 < q := hq q (mem_filter.mp hu).1
  have active (q : ℤ) (hu : q ∈ U) := RichRotate.fixed_q
    (α := g.α) (num := g.num q) (A := g.A) (Z := g.Z) (z := z)
    (hr q (pos q hu)) (pos q hu) (fun _ _ => rfl) rfl g.gpos g.kpos rfl (mem_filter.mp hu).2
  have hGZ : 0 ≤ g.G * g.Z := mul_nonneg g.gpos (div_nonneg (by positivity) g.kpos.le)
  have hsum : (∑ q ∈ U, ((through (g.part P n q) z).card : ℝ)) =
      ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) := by
    refine sum_subset (filter_subset ..) fun q hmem hmiss => ?_
    apply Nat.cast_eq_zero.mpr
    by_contra hn
    exact hmiss (mem_filter.mpr ⟨hmem, Nat.pos_of_ne_zero hn⟩)
  rw [← hsum]
  refine RichEdge.through_sum (α := g.α z) (num := fun q => g.num q z)
    (row := fun q => g.row q z) (M := fun q => (through (g.part P n q) z).card)
    (E := g.out z) (G := g.G) (Z := g.Z) g.spos g.apos g.fpos hGZ pos
    (fun q hu => (mem_filter.mp (active q hu).1).2.1) (fun q hu => (active q hu).2.1)
    (fun q hu => (active q hu).2.2.1) (fun _ _ => filter_subset ..) ?_
    (fun q hu => (active q hu).2.2.2.2.2)
  rintro ⟨v, s, t⟩ he
  obtain ⟨hs, ht, hne, _⟩ := g.edge he
  refine ⟨s, t, g.j z v s t, by simpa only [Int.cast_natCast] using ht.lower,
    ((Nat.coprime_primes hs.prime ht.prime).mpr hne).isCoprime, ?_⟩
  intro q _ hrow
  exact ⟨g.num q v, (mem_filter.mp hrow).2.2.2⟩

theorem kept_upper (l : g.Ledger (pairs P) (mass P) n)
    (hr : ∀ q : ℤ, 0 < q → RichRotate.RowHyp (g.vertices q) (g.row q) (g.part P n q)
      (g.W q) g.S g.F (g.S ^ 3) g.K g.G) :
    ((g.kept P n).card : ℝ) ≤ 2 ^ 38 * g.S ^ 2 * Real.sqrt (g.G * g.Z) * g.E *
      (Real.sqrt (13 / g.S ^ 3) + 4 * (13 * g.F) ^ (3 / 2 : ℝ) / (g.S * g.A)) := by
  let d := fun p : Route V => (n (ends p)).q
  let Q := (g.kept P n).image d
  have hq : ∀ q ∈ Q, 0 < q := by
    intro q h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact l.qpos _ (mem_image_of_mem ends (mem_filter.mp hp).1)
  have hd : (g.kept P n).card = ∑ q ∈ Q, (g.part P n q).card :=
    card_eq_sum_card_fiberwise (s := g.kept P n) (t := Q) (f := d)
      (fun _ hp => mem_image_of_mem d hp)
  have hz (q : ℤ) (h : q ∈ Q) : (g.part P n q).card =
      ∑ z ∈ g.X, (through (g.part P n q) z).card :=
    card_eq_sum_card_fiberwise (s := g.part P n q) (t := g.X) (f := GraphBounds.Path.z)
      (fun p hp => (mem_filter.mp ((hr q (hq q h)).middle p hp)).1)
  rw [hd, Nat.cast_sum, E, mul_sum, sum_mul]
  calc
    _ = ∑ q ∈ Q, ∑ z ∈ g.X, ((through (g.part P n q) z).card : ℝ) := by
      refine sum_congr rfl fun q h => ?_
      rw [hz q h, Nat.cast_sum]
    _ = ∑ z ∈ g.X, ∑ q ∈ Q, ((through (g.part P n q) z).card : ℝ) := sum_comm
    _ ≤ _ := sum_le_sum fun z _ => sum_at_middle z Q hq hr

end HXMS19.Rich.RichGraph
end

/- Goldbach19.RichUnreduced -/
section
namespace HXMS19.Rich.RichGraph

open Finset
open scoped Classical

variable {V : Type*} {g : RichGraph V} {R : Finset (V × V)}
  {m : V × V → ℝ} {n : V × V → Plane}

private theorem foldedCap (g : RichGraph V) :
    RichDen.RowCap g.X g.α g.A (2 * (49 * g.F)) g.G := by
  intro T hT q hq L hL hwidth hw
  rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [card_empty, Nat.cast_zero]
    exact mul_nonneg g.gpos hL
  obtain ⟨u, hu⟩ := hw y hy
  refine le_trans ?_ (g.count q hq L ((RichDen.W_pos _ _ _ hq).trans_le hu)
    (by linarith only [hwidth]))
  exact Nat.cast_le.mpr (card_le_card fun z hz => mem_filter.mpr ⟨hT hz, hw z hz⟩)

private theorem Ledger.unreduced_row (h : g.Ledger R m n) {T : Finset (V × V)}
    {x : V} {q u : ℤ} (hq : 0 < q) (hu : g.w x q u ≤ g.F)
    (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ (n e).q = q ∧ ¬ IsCoprime (n e).y (n e).q) :
    (∑ e ∈ T, m e) ≤ 147 * 2 ^ 22 * g.G * g.S ^ 3 := by
  let w := g.w x q u
  have hw : 0 < w := RichDen.W_pos _ _ _ hq
  have uniq (e) (he : e ∈ T) : g.wx n e = w := by
    obtain ⟨heR, hex, heq, -⟩ := ht e he
    have hb := (h.xbudget e heR).1
    unfold wx at hb ⊢
    rw [hex, heq] at hb ⊢
    have hn := RichDen.numerator_unique g.apos (by linarith only [g.width, g.fpos]) hq hb hu
    rw [hn]
  have hi : Set.InjOn Prod.snd (T : Set (V × V)) := by
    intro e he f hf hef
    exact Prod.ext ((ht e he).2.1.trans (ht f hf).2.1.symm) hef
  have hqS : (q : ℝ) < g.S ^ 4 :=
    ((RichDen.le_W ..).trans hu).trans_lt (by linarith only [g.small, g.fpos])
  
  let L := min (49 * w) g.F
  have hL : 0 ≤ L := le_min (by positivity) g.fpos.le
  have hcard : (T.card : ℝ) ≤ 3 * g.G * L / g.S := by
    rw [← card_image_of_injOn hi]
    apply RichDen.card_unreduced (foldedCap g) g.scales.one_le g.gpos hq hqS hL
      (by linarith only [show L ≤ g.F from min_le_right _ _, g.fpos])
    · intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      exact (h.mem e (ht e he).1).2
    · intro y hy
      obtain ⟨e, he, rfl⟩ := mem_image.mp hy
      obtain ⟨heR, _, heq, hbad⟩ := ht e he
      obtain ⟨p, hp, hSp, hpq, hpy⟩ := h.ybad e heR hbad
      have hwy := (h.compare e heR).2
      rw [uniq e he] at hwy
      have hb : g.wy n e ≤ L := le_min hwy (h.ybudget e heR).1
      rw [← heq]
      exact ⟨(n e).y, hb, p, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hpq, (Int.natAbs_pos.mpr (h.qpos e heR).ne').ne'⟩, hSp⟩, hpy⟩
  have hs := g.spos
  have hg := g.gpos
  have hc : (T.card : ℝ) ≤ 3 * g.G * (49 * w) / g.S :=
    hcard.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hs.le)
  apply (mul_le_mul_iff_left₀ hw).mp
  calc
    _ = ∑ e ∈ T, m e * w := sum_mul ..
    _ ≤ ∑ _e ∈ T, 2 ^ 22 * g.S ^ 4 := by
      refine sum_le_sum fun e he => ?_
      rw [← uniq e he]
      exact (h.xbudget e (ht e he).1).2
    _ = (T.card : ℝ) * (2 ^ 22 * g.S ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * g.G * (49 * w) / g.S * (2 ^ 22 * g.S ^ 4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp; ring

private theorem Ledger.unreduced_at (h : g.Ledger R m n) {x : V} (hx : x ∈ g.X)
    {T : Finset (V × V)} (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ ¬ IsCoprime (n e).y (n e).q) :
    (∑ e ∈ T, m e) ≤ 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge := by
  let d (e : V × V) := (n e).q
  let Q := T.image d
  have den (q) (hq : q ∈ Q) : 0 < q ∧ ∃ u : ℤ, RichDen.W g.A (g.α x) q u ≤ g.F := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    obtain ⟨heR, hex, -⟩ := ht e he
    refine ⟨h.qpos e heR, (n e).x, ?_⟩
    rw [← hex]
    exact (h.xbudget e heR).1
  have hc : (Q.card : ℝ) ≤ g.charge :=
    RichDen.card_denominators Q g.apos g.hpos g.fpos.le (g.height x hx) den
  have hmap : ∀ e ∈ T, d e ∈ Q := fun _ he => mem_image_of_mem d he
  rw [← sum_fiberwise_of_maps_to hmap m]
  let C := 147 * 2 ^ 22 * g.G * g.S ^ 3
  calc
    _ ≤ ∑ _q ∈ Q, C := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0, u, hu⟩ := den q hq
      apply h.unreduced_row (x := x) hq0 hu
      intro e he
      obtain ⟨heT, heq⟩ := mem_filter.mp he
      obtain ⟨heR, hex, hbad⟩ := ht e heT
      exact ⟨heR, hex, heq, hbad⟩
    _ = C * (Q.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by have := g.spos; have := g.gpos; positivity)

theorem Ledger.unreduced (h : g.Ledger R m n) :
    (∑ e ∈ R.filter (fun e => ¬ IsCoprime (n e).y (n e).q), m e) ≤
      (g.X.card : ℝ) * (147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge) := by
  let T := R.filter fun e => ¬ IsCoprime (n e).y (n e).q
  have hm : ∀ e ∈ T, e.1 ∈ g.X := fun e he => (h.mem e (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm m, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => h.unreduced_at hx ?_
  intro e he
  obtain ⟨heT, hex⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp heT).1, hex, (mem_filter.mp heT).2⟩

end HXMS19.Rich.RichGraph
end

/- Goldbach19.RichDenKept -/
section
namespace HXMS19.RichDen

open Finset Rich
open scoped Classical

variable {V : Type*} {g : Rich.RichGraph V} {R : Finset (V × V)}
  {m : V × V → ℝ} {n : V × V → Plane} {P : Finset (Route V)}

private theorem small_at (l : g.Ledger R m n) {x : V} {T : Finset (V × V)}
    (ht : ∀ e ∈ T, e ∈ R ∧ e.1 = x ∧ IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3) :
    (∑ e ∈ T, m e) ≤ 49 * 2 ^ 22 * g.G * g.S ^ 4 := by
  have hg := g.gpos
  rcases T.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · rw [sum_empty]; positivity
  obtain ⟨hbR, hbx, hbc, hbw⟩ := ht b hb
  let w := g.wx n b
  have hw : 0 < w := W_pos _ _ _ (l.qpos b hbR)
  have same (e) (he : e ∈ T) : (n e).q = (n b).q ∧ g.wx n e = w := by
    obtain ⟨heR, hex, hec, hew⟩ := ht e he
    have hfirst := hex.trans hbx.symm
    unfold Rich.RichGraph.wx at hew
    rw [hfirst] at hew
    obtain ⟨hq, hh⟩ := small_unique (cubic_threshold g.spos.le g.fine g.shift)
      (l.qpos e heR) (l.qpos b hbR) hec hbc hew hbw
    refine ⟨hq, ?_⟩
    unfold w Rich.RichGraph.wx
    rw [hfirst, hq, hh]
  have hi : Set.InjOn Prod.snd (T : Set (V × V)) := by
    intro e he f hf hef
    exact Prod.ext ((ht e he).2.1.trans (ht f hf).2.1.symm) hef
  have hc : (T.card : ℝ) ≤ g.G * (49 * w) := by
    rw [← card_image_of_injOn hi]
    refine le_trans ?_ (g.count _ (l.qpos b hbR) _ (by positivity)
      (mul_le_mul_of_nonneg_left (l.xbudget b hbR).1 (by norm_num)))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    have heR := (ht e he).1
    refine mem_filter.mpr ⟨(l.mem e heR).2, (n e).y, ?_⟩
    rw [← (same e he).1, ← (same e he).2]
    exact (l.compare e heR).2
  apply (mul_le_mul_iff_left₀ hw).mp
  calc
    _ = ∑ e ∈ T, m e * w := sum_mul ..
    _ ≤ ∑ _e ∈ T, 2 ^ 22 * g.S ^ 4 := by
      refine sum_le_sum fun e he => ?_
      rw [← (same e he).2]
      exact (l.xbudget e (ht e he).1).2
    _ = (T.card : ℝ) * (2 ^ 22 * g.S ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ g.G * (49 * w) * (2 ^ 22 * g.S ^ 4) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem small_loss (l : g.Ledger R m n) :
    (∑ e ∈ R with IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3, m e) ≤
      (g.X.card : ℝ) * (49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  let T := R.filter fun e => IsCoprime (n e).x (n e).q ∧ g.wx n e ≤ g.S ^ 3
  have hm : ∀ e ∈ T, e.1 ∈ g.X := fun e he => (l.mem e (mem_filter.mp he).1).1
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) hm m, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => small_at (x := x) l ?_
  intro e he
  obtain ⟨heT, hex⟩ := mem_filter.mp he
  exact ⟨(mem_filter.mp heT).1, hex, (mem_filter.mp heT).2⟩

private def rev (n : V × V → Plane) (e : V × V) : Plane :=
  ⟨(n e.swap).q, (n e.swap).y, (n e.swap).x⟩

private theorem reverse_ledger (l : g.Ledger R m n) :
    g.Ledger (R.image Prod.swap) (m ∘ Prod.swap) (rev n) := by
  have hs (e) (he : e ∈ R.image Prod.swap) : e.swap ∈ R := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    simpa using ha
  exact ⟨fun e he => (l.mem _ (hs e he)).symm, fun e he => l.qpos _ (hs e he),
    fun e he => l.mpos _ (hs e he), fun e he => l.ybudget _ (hs e he),
    fun e he => l.xbudget _ (hs e he), fun e he => (l.compare _ (hs e he)).symm,
    fun e he => l.ybad _ (hs e he), fun e he => l.xbad _ (hs e he)⟩

private theorem other_losses (l : g.Ledger R m n) :
    (∑ e ∈ R with ¬ IsCoprime (n e).x (n e).q, m e) ≤
      (g.X.card : ℝ) * (147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge) ∧
    (∑ e ∈ R with IsCoprime (n e).y (n e).q ∧ g.wy n e ≤ g.S ^ 3, m e) ≤
      (g.X.card : ℝ) * (49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  have hs := reverse_ledger l
  have hi : Set.InjOn Prod.swap (R : Set (V × V)) := Prod.swap_injective.injOn
  have hu := hs.unreduced
  have hw := small_loss hs
  rw [sum_filter, sum_image hi] at hu hw
  constructor
  · rw [sum_filter]
    simpa only [rev, Function.comp_apply, Prod.swap_swap] using hu
  · rw [sum_filter]
    refine le_trans (le_of_eq ?_) hw
    refine sum_congr rfl fun e _ => ?_
    simp only [rev, Function.comp_apply, Prod.swap_swap, Rich.RichGraph.wx, Rich.RichGraph.wy,
      Prod.fst_swap]
    split_ifs with h
    · exact ite_eq_left h
    · exact ite_eq_right h

theorem deletion_loss (l : g.Ledger R m n) :
    (∑ e ∈ R, m e) ≤ (∑ e ∈ R with g.good n e, m e) + (g.X.card : ℝ) *
      (2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge + 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4) := by
  obtain ⟨h₁, h₂⟩ := other_losses l
  have hu := l.unreduced
  have hs := small_loss l
  have hsum := add_le_add (add_le_add h₁ hu) (add_le_add hs h₂)
  apply le_trans _ ((add_le_add (le_refl (∑ e ∈ R with g.good n e, m e)) hsum).trans_eq
    (by ring))
  rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  have hm := l.mpos e he
  unfold Rich.RichGraph.good
  by_cases hx : IsCoprime (n e).x (n e).q <;> by_cases hy : IsCoprime (n e).y (n e).q <;>
    by_cases hu : g.wx n e ≤ g.S ^ 3 <;> by_cases hv : g.wy n e ≤ g.S ^ 3 <;>
    simp [hx, hy, ← not_le, hu, hv] <;> linarith only [hm]

theorem kept_mass (g : Rich.RichGraph V) (P : Finset (Route V)) (n : V × V → Plane) :
    (∑ e ∈ pairs P with g.good n e, mass P e) = ((g.kept P n).card : ℝ) := by
  have hm : ∀ p ∈ P, ends p ∈ pairs P := fun _ hp => mem_image_of_mem ends hp
  let f (e : V × V) : ℝ := if g.good n e then 1 else 0
  calc
    _ = ∑ e ∈ pairs P, ∑ _p ∈ P with ends _p = e, f e := by
      rw [sum_filter]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_const, nsmul_eq_mul]
      unfold f mass fiber
      split <;> simp
    _ = ∑ p ∈ P, f (ends p) := sum_fiberwise_of_maps_to' hm f
    _ = _ := by
      unfold f Rich.RichGraph.kept
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem pairs_mass (P : Finset (Route V)) : (∑ e ∈ pairs P, mass P e) = (P.card : ℝ) := by
  have hm : Set.MapsTo ends (P : Set (Route V)) (pairs P : Set (V × V)) :=
    fun _ hp => mem_image_of_mem ends hp
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  rfl

theorem kept_lower (h : g.Selected P) (l : g.Ledger (pairs P) (mass P) n)
    (hu : 2 * 147 * 2 ^ 22 * g.G * g.S ^ 3 * g.charge ≤ g.D ^ 2 / 16)
    (hs : 2 * 49 * 2 ^ 22 * g.G * g.S ^ 4 ≤ g.D ^ 2 / 16) :
    g.E * g.D / 8 ≤ ((g.kept P n).card : ℝ) := by
  have ht := deletion_loss l
  rw [pairs_mass, kept_mass] at ht
  have hid : (g.X.card : ℝ) * g.D ^ 2 = g.E * g.D := by
    unfold Rich.RichGraph.D
    by_cases hX : (g.X.card : ℝ) = 0
    · simp [hX]
    field_simp
  have hb := mul_le_mul_of_nonneg_left (add_le_add hu hs) (Nat.cast_nonneg (α := ℝ) g.X.card)
  linarith only [ht, hid, hb, h.total]

end HXMS19.RichDen
end
