import Mathlib

namespace GoldbachStrip

open Finset

private theorem bucket_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x⌋₊ = ⌊y⌋₊) : |x-y| < 1 := by
  have hx₀ := Nat.floor_le hx
  have hy₀ := Nat.floor_le hy
  have hx₁ := Nat.lt_floor_add_one x
  have hy₁ := Nat.lt_floor_add_one y
  rw [← h] at hy₀ hy₁
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On one signed sector of the normalized square, slopes occupy distinct mesh cells.
The determinant separation and the radial bound imply the packing estimate independently
of the radial distribution of the points. -/
theorem sector_count {ι : Type*} [Fintype ι] (a b : ι → ℝ) {d : ℝ}
    (hd : 0 < d) (ha : ∀ i, 0 < a i) (ha₁ : ∀ i, a i ≤ 1)
    (hb : ∀ i, |b i| ≤ a i)
    (hdet : ∀ i j, i ≠ j → d ≤ |a i * b j - a j * b i|) :
    (Fintype.card ι : ℝ) ≤ 2 / d + 1 := by
  let s : ι → ℝ := fun i => b i / a i
  have hs i : |s i| ≤ 1 := by
    dsimp [s]; rw [abs_div, abs_of_pos (ha i), div_le_one (ha i)]; exact hb i
  let k : ι → ℝ := fun i => (s i + 1) / d
  have hk i : 0 ≤ k i := div_nonneg (by linarith [(abs_le.mp (hs i)).1]) hd.le
  have hk₁ i : k i ≤ 2 / d := by
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hs i)).2]) hd.le
  let bin (i : ι) : Fin (⌊2 / d⌋₊ + 1) := ⟨⌊k i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hk₁ i))⟩
  have hinj : Function.Injective bin := by
    intro i j h
    by_contra hne
    have hclose := bucket_close (hk i) (hk j) (congrArg Fin.val h)
    have hid : k i - k j = (s i - s j) / d := by dsimp [k]; ring
    rw [hid, abs_div, abs_of_pos hd, div_lt_one hd] at hclose
    have hprod : a i * a j ≤ 1 := by
      calc a i * a j ≤ 1 * 1 := mul_le_mul (ha₁ i) (ha₁ j) (ha j).le zero_le_one
           _ = 1 := one_mul _
    have hidentity : a i * b j - a j * b i = -(a i * a j) * (s i - s j) := by
      dsimp [s]; field_simp [(ha i).ne', (ha j).ne']; ring
    have hbound := hdet i j hne
    rw [hidentity, abs_mul, abs_neg, abs_of_pos (mul_pos (ha i) (ha j))] at hbound
    exact (not_lt_of_ge hbound) (lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hprod) hclose)
  have hc := Fintype.card_le_of_injective bin hinj
  rw [Fintype.card_fin] at hc
  calc (Fintype.card ι : ℝ) ≤ (⌊2 / d⌋₊ + 1 : ℕ) := by exact_mod_cast hc
       _ ≤ _ := by push_cast; linarith [Nat.floor_le (show 0 ≤ 2 / d by positivity)]

set_option maxHeartbeats 1300000 in
/-- Projection onto the four sides of a square gives an explicit primitive-direction
packing bound. The hypothesis on zero determinants allows antipodal points. -/
theorem square_count {ι : Type*} [Fintype ι] (x y : ι → ℝ) {d : ℝ}
    (hd : 0 < d) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hne : ∀ i, x i ≠ 0 ∨ y i ≠ 0)
    (hcol : ∀ i j, x i*y j-x j*y i = 0 → i = j ∨ (x i = -x j ∧ y i = -y j))
    (hsep : ∀ i j, x i*y j-x j*y i ≠ 0 → d ≤ |x i*y j-x j*y i|) :
    (Fintype.card ι : ℝ) ≤ 2 + 12 / d := by
  classical
  let swap (i : ι) := decide (|x i| < |y i|)
  let u (i : ι) := if swap i then y i else x i
  let v (i : ι) := if swap i then x i else y i
  have hu i : u i ≠ 0 := by
    by_cases h : |x i| < |y i|
    · simp only [u, swap, decide_eq_true h, ite_true]; exact abs_pos.mp ((abs_nonneg _).trans_lt h)
    · simp only [u, swap, decide_eq_false h, Bool.false_eq_true, ite_false]
      rcases hne i with hxi | hyi
      · exact hxi
      · exact abs_pos.mp ((abs_pos.mpr hyi).trans_le (le_of_not_gt h))
  have huv i : |v i| ≤ |u i| := by by_cases h : |x i| < |y i| <;> simp [u,v,swap,h] <;> linarith
  have hu₁ i : |u i| ≤ 1 := by cases hs : swap i <;> simp [u,hs,hx,hy]
  let tag (i : ι) := (swap i, decide (0 < u i))
  have hsrow (z : Bool × Bool) : ((Fintype.card {i // tag i = z}) : ℝ) ≤ 2 / d + 1 := by
    apply sector_count (ι := {i // tag i = z}) (fun i => |u i.val|) (fun i => v i.val) hd (fun i => abs_pos.mpr (hu _))
      (fun i => hu₁ _) (fun i => huv _)
    intro i j hij
    have ht : tag i.val = tag j.val := i.property.trans j.property.symm
    have hsw : swap i.val = swap j.val := congrArg Prod.fst ht
    have hsi : 0 < u i.val ↔ 0 < u j.val := by simpa [tag] using congrArg Prod.snd ht
    have hsign : abs (|u i.val| * v j.val - |u j.val| * v i.val) =
        |u i.val*v j.val-u j.val*v i.val| := by
      by_cases h : 0 < u i.val
      · rw [abs_of_pos h, abs_of_pos (hsi.mp h)]
      · rw [abs_of_nonpos (le_of_not_gt h), abs_of_nonpos (le_of_not_gt (fun hj => h (hsi.mpr hj)))]
        exact congrArg abs (by ring : -u i.val * v j.val - -u j.val * v i.val = -(u i.val*v j.val-u j.val*v i.val)) |>.trans (abs_neg _)
    have hdet : |u i.val*v j.val-u j.val*v i.val| = |x i.val*y j.val-x j.val*y i.val| := by
      cases h : swap j.val <;> simp only [u,v,hsw,h,Bool.false_eq_true,ite_false,ite_true]
      exact (congrArg abs (by ring : y i.val*x j.val-y j.val*x i.val = -(x i.val*y j.val-x j.val*y i.val))).trans (abs_neg _)
    rw [hsign,hdet]
    apply hsep
    intro heq
    rcases hcol _ _ heq with h | ⟨h₁,h₂⟩
    · exact hij (Subtype.ext h)
    · have hop : u i.val = -u j.val := by cases h : swap j.val <;> simp [u,hsw,h,h₁,h₂]
      rcases lt_or_gt_of_ne (hu i.val) with hn | hp
      · exact (not_lt_of_ge hn.le) (hsi.mpr (by linarith))
      · linarith [hsi.mp hp]
  have hcard : Fintype.card ι = ∑ z, Fintype.card {i // tag i = z} := by
    simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.sigmaFiberEquiv tag)).symm
  by_cases hsmall : d ≤ 2
  · have htot : (Fintype.card ι : ℝ) ≤ 4 * (2 / d + 1) := by
      rw [hcard, Nat.cast_sum]
      simpa [mul_add] using (Finset.sum_le_sum fun z (_ : z ∈ (univ : Finset (Bool × Bool))) => hsrow z)
    apply htot.trans
    field_simp [hd.ne']
    linarith
  · have hall (i j : ι) : x i*y j-x j*y i = 0 := by
      by_contra hn
      have hprod (a b : ι) : |x a * y b| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul (hx a) (hy b) (abs_nonneg _) zero_le_one
      have hl := hsep i j hn
      linarith [abs_sub (x i*y j) (x j*y i), hprod i j, hprod j i]
    have htwo : Fintype.card ι ≤ 2 := by
      by_cases hι : Nonempty ι
      · let i := Classical.choice hι
        let f (j : ι) := decide (j = i)
        have hxy (j : ι) (hj : j ≠ i) := (hcol j i (hall j i)).resolve_left hj
        have hinj : Function.Injective f := by
          intro j k h
          by_cases hj : j = i
          · exact hj.trans (show k = i by simpa [f,hj] using h.symm).symm
          · have hk : k ≠ i := by simpa [f,hj] using h.symm
            rcases hcol j k (hall j k) with heq | hop
            · exact heq
            · have hj' := hxy j hj; have hk' := hxy k hk
              rcases hne i with hn | hn
              · exact (hn (by linarith [hop.1,hj'.1,hk'.1])).elim
              · exact (hn (by linarith [hop.2,hj'.2,hk'.2])).elim
        simpa using Fintype.card_le_of_injective f hinj
      · have : IsEmpty ι := not_nonempty_iff.mp hι; simp
    have hreal : (Fintype.card ι : ℝ) ≤ 2 := by exact_mod_cast htwo
    exact hreal.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) hd.le))

private lemma primitive_collinear (j u k v : ℤ) (hp : IsCoprime j u)
    (hq : IsCoprime k v) (h : j*v-k*u = 0) :
    (j = k ∧ u = v) ∨ (j = -k ∧ u = -v) := by
  obtain ⟨a,b,hp⟩ := hp
  obtain ⟨a',b',hq⟩ := hq
  let c := a*k+b*v
  have hj : c*j = k := by dsimp [c]; linear_combination k * hp + b * h
  have hu : c*u = v := by dsimp [c]; linear_combination v * hp - a * h
  have hc : c*(a'*j + b'*u) = 1 := by linear_combination a' * hj + b' * hu + hq
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hc with he | he
  · left; simpa [he] using And.intro hj hu
  · right; rw [he] at hj hu; constructor <;> omega

/-- Primitive strip count. Here `hmul` is the determinant divisibility of a lattice
of index `m`. This proves a constant 192 where Lemma C.3 uses 512. -/
theorem primitive_strip {m : ℤ} {U α : ℝ} (hm : 0 < m) (hU : 0 < U)
    (S : Finset (ℤ × ℤ)) (hprim : ∀ p ∈ S, IsCoprime p.1 p.2)
    (hstrip : ∀ p ∈ S, |(p.1 : ℝ) + p.2 * α| ≤ 16 ∧ |(p.2 : ℝ)| ≤ U)
    (hmul : ∀ p ∈ S, ∀ q ∈ S, m ∣ p.1*q.2-q.1*p.2) :
    (S.card : ℝ) ≤ 2 + 192 * U / m := by
  classical
  let x (p : ↥S) : ℝ := ((p.val.1 : ℝ) + p.val.2 * α) / 16
  let y (p : ↥S) : ℝ := (p.val.2 : ℝ) / U
  let det (p q : ↥S) := p.val.1*q.val.2-q.val.1*p.val.2
  have hden : 0 < 16*U := by positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdet (p q : ↥S) : x p*y q-x q*y p = (det p q : ℝ) / (16*U) := by
    dsimp [x,y,det]; push_cast; field_simp; ring
  have hx (p : ↥S) : |x p| ≤ 1 := by
    dsimp [x]; rw [abs_div]; norm_num; linarith [(hstrip p.val p.property).1]
  have hy (p : ↥S) : |y p| ≤ 1 := by
    dsimp [y]; rw [abs_div,abs_of_pos hU, div_le_one hU]; exact (hstrip _ p.property).2
  have hne (p : ↥S) : x p ≠ 0 ∨ y p ≠ 0 := by
    by_contra! hh
    have hu : p.val.2 = 0 := by
      have hz := hh.2; dsimp [y] at hz; rcases div_eq_zero_iff.mp hz with h | h
      · exact_mod_cast h
      · exact (hU.ne' h).elim
    have hj : p.val.1 = 0 := by simpa [x,hu] using hh.1
    obtain ⟨a,b,h⟩ := hprim _ p.property
    simp [hu,hj] at h
  have hcol (p q : ↥S) (h : x p*y q-x q*y p = 0) :
      p=q ∨ (x p = -x q ∧ y p = -y q) := by
    rw [hdet] at h
    have hz : det p q = 0 := by
      exact_mod_cast (div_eq_zero_iff.mp h).resolve_right hden.ne'
    rcases primitive_collinear _ _ _ _ (hprim _ p.property) (hprim _ q.property) hz with h | h
    · exact Or.inl (Subtype.ext (Prod.ext h.1 h.2))
    · right; dsimp [x,y]; rw [h.1,h.2]; push_cast; constructor <;> ring
  have hsep (p q : ↥S) (h : x p*y q-x q*y p ≠ 0) :
      (m : ℝ)/(16*U) ≤ |x p*y q-x q*y p| := by
    obtain ⟨k,hk⟩ := hmul p.val p.property q.val q.property
    change det p q = m*k at hk
    rw [hdet,hk] at h ⊢
    have hkn : k ≠ 0 := by rintro rfl; simp at h
    have hka : (1 : ℝ) ≤ |(k : ℝ)| := by
      have hkabs : (1 : ℤ) ≤ |k| := by
        rcases lt_or_gt_of_ne hkn with ht | ht
        · rw [abs_of_neg ht]; omega
        · rw [abs_of_pos ht]; omega
      exact_mod_cast hkabs
    rw [abs_div,abs_of_pos hden,Int.cast_mul,abs_mul,abs_of_pos hm']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hm'.le hka) hden.le
  have h := square_count x y (div_pos hm' hden) hx hy hne hcol hsep
  rw [Fintype.card_coe] at h
  calc (↑S.card : ℝ) ≤ 2 + 12 / ((m : ℝ) / (16*U)) := h
       _ = 2 + 192 * U / m := by field_simp; ring

private lemma card_le_span (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ)-b| ≤ D) : (S.card : ℝ) ≤ 1+D := by
  by_cases hS : S.Nonempty
  · let lo := S.min' hS
    let hi := S.max' hS
    have hlo : lo ∈ S := S.min'_mem hS
    have hhi : hi ∈ S := S.max'_mem hS
    have hll : lo ≤ hi := S.min'_le _ hhi
    have hh := h hi hhi lo hlo
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hll))] at hh
    have hsub : S ⊆ Icc lo hi := fun n hn => mem_Icc.mpr ⟨S.min'_le _ hn, S.le_max' _ hn⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have : S.card + lo ≤ hi+1 := by omega
    have hreal : (S.card : ℝ)+(lo : ℝ) ≤ hi+1 := by exact_mod_cast this
    linarith
  · simp [not_nonempty_iff_eq_empty.mp hS]; linarith

/-- A fiber of (C.21), with fixed frame position and fixed `e'`. The strong
Diophantine test supplies the lower bound against integer translates; all allowable
values of `s` then lie in an interval of the required length. -/
theorem small_coordinate_fiber (j u e : ℤ) (e' : ℕ) (α₀ Y G H : ℝ)
    (S : Finset ℕ) (he : 0 < e) (he' : (e : ℝ)/2 < e') (hY : 0 < Y)
    (hu : |(u : ℝ)| ≤ Y ^ (39/100 : ℝ))
    (hgood : ∀ n : ℤ, Y ^ (-(51/100) : ℝ) < |(u : ℝ) * (e * α₀) - n|)
    (hframe : ∀ s ∈ S, ∃ τv : ℝ, 1/16 ≤ τv ∧ τv ≤ 16 ∧
      (u : ℝ)*τv = G-H + (1-(j+u*α₀)) * e * e' * s) :
    (S.card : ℝ) ≤ 1 + 32 * Y ^ (9/10 : ℝ) / e := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have he'R : (0 : ℝ) < e' := by linarith
  let a : ℝ := (1-((j : ℝ)+u*α₀))*e
  have ha : Y ^ (-(51/100) : ℝ) < |a| := by
    specialize hgood (e*(1-j))
    have hi : (u : ℝ)*(e*α₀)-(e*(1-j) : ℤ) = -a := by dsimp [a]; push_cast; ring
    rw [hi,abs_neg] at hgood; exact hgood
  have hapos : 0 < |a| := (Real.rpow_pos_of_pos hY _).trans ha
  have hpows : Y ^ (39/100 : ℝ) = Y ^ (9/10 : ℝ) * Y ^ (-(51/100) : ℝ) := by
    rw [← Real.rpow_add hY]; norm_num
  apply card_le_span S (by positivity)
  intro s hs t ht
  obtain ⟨v, hv₁, hv₂, hv⟩ := hframe s hs
  obtain ⟨w, hw₁, hw₂, hw⟩ := hframe t ht
  change (u : ℝ)*v = G-H+a*e'*s at hv
  change (u : ℝ)*w = G-H+a*e'*t at hw
  have hd : a*e'*((s : ℝ)-t) = u*(v-w) := by linear_combination hw-hv
  have hwidth : |a| * e' * |(s : ℝ)-t| ≤ 16 * Y ^ (39/100 : ℝ) := by
    simpa only [abs_mul, abs_of_nonneg he'R.le] using
      (show |a*e'*((s : ℝ)-t)| ≤ _ from calc
        _ = |(u : ℝ)| * |v-w| := by rw [hd, abs_mul]
        _ ≤ Y^(39/100 : ℝ)*16 := mul_le_mul hu (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) (by positivity)
        _ = _ := by ring)
  apply (le_div_iff₀ heR).mpr
  have hcoef : Y ^ (-(51/100) : ℝ) * (e : ℝ) ≤ 2 * (|a| * e') := by
    calc _ ≤ |a| * (2 * (e' : ℝ)) := mul_le_mul ha.le (by linarith) heR.le hapos.le
         _ = _ := by ring
  have hb := mul_le_mul_of_nonneg_right hcoef (abs_nonneg ((s : ℝ)-t))
  apply (mul_le_mul_iff_right₀ (show 0 < Y ^ (-(51/100) : ℝ) from Real.rpow_pos_of_pos hY _)).mp
  rw [hpows] at hwidth
  linarith only [hb, hwidth]

/-- The entire small-coordinate contribution (C.26) in the different-shared-part
edge count. Each admissible pair is specified by a position `(j,u)` and `(e',s)`.
The two coordinate-dependent constants in (C.21) are `e*b*τz` and `e'*b'`. -/
theorem small_coordinate_edges (e b b' : ℕ) {m : ℤ} (Y α₀ : ℝ)
    (S : Finset (ℤ × ℤ)) (fiber : (ℤ × ℤ) → ℕ → Finset ℕ)
    (he : 0 < e) (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hscale : 192 * Y ^ (39/100 : ℝ) < Y)
    (hprim : ∀ z ∈ S, IsCoprime z.1 z.2)
    (hstrip : ∀ z ∈ S, |(z.1 : ℝ) + z.2 * α₀| ≤ 16 ∧ |(z.2 : ℝ)| ≤ Y^(39/100 : ℝ))
    (hmul : ∀ z ∈ S, ∀ z' ∈ S, m ∣ z.1*z'.2-z'.1*z.2)
    (hgood : ∀ z ∈ S, ∀ n : ℤ,
      Y ^ (-(51/100) : ℝ) < |(z.2 : ℝ) * (e * α₀) - n|)
    (hframe : ∀ z ∈ S, ∀ e' ∈ Icc 1 (2*e), ∀ s ∈ fiber z e',
      (e : ℝ)/2 < e' ∧ ∃ τv : ℝ, 1/16 ≤ τv ∧ τv ≤ 16 ∧
      (z.2 : ℝ)*τv = (e : ℝ)*b*(z.1+z.2*α₀)-e'*b' + (1-(z.1+z.2*α₀))*e*e'*s) :
    (∑ z ∈ S, ∑ e' ∈ Icc 1 (2*e), ((fiber z e').card : ℝ)) ≤
      4*(e : ℝ) + 128 * Y ^ (9/10 : ℝ) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hmR := hY.trans_le hm
  have hmI : 0 < m := by exact_mod_cast hmR
  have hsc := primitive_strip hmI (Real.rpow_pos_of_pos hY _) S hprim hstrip hmul
  have hc : (S.card : ℝ) ≤ 2 := by
    have : (S.card : ℝ) < 3 := by
      linarith [(div_lt_one hmR).mpr (hscale.trans_le hm)]
    have hn : S.card < 3 := by exact_mod_cast this
    exact_mod_cast (by omega : S.card ≤ 2)
  let K : ℝ := 1+32 * Y^(9/10 : ℝ)/e
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hfib z (hz : z ∈ S) e' (he' : e' ∈ Icc 1 (2*e)) : ((fiber z e').card : ℝ) ≤ K := by
    by_cases hem : (fiber z e').Nonempty
    · obtain ⟨s,hs⟩ := hem
      have hp := (hframe _ hz _ he' _ hs).1
      apply small_coordinate_fiber z.1 z.2 (e : ℤ) e' α₀ Y ((e : ℝ)*b*(z.1+z.2*α₀))
        ((e' : ℝ)*b') (fiber z e') (by exact_mod_cast he) (by simpa only [Int.cast_natCast] using hp) hY (hstrip _ hz).2
      · simpa using hgood _ hz
      · intro s hs; simpa using (hframe _ hz _ he' _ hs).2
    · simpa [not_nonempty_iff_eq_empty.mp hem] using hK
  calc (∑ z ∈ S, ∑ e' ∈ Icc 1 (2*e), ((fiber z e').card : ℝ))
      ≤ ∑ z ∈ S, ∑ _e' ∈ Icc 1 (2*e), K := sum_le_sum fun z hz => sum_le_sum (hfib z hz)
    _ = (S.card : ℝ) * (2*e*K) := by simp [nsmul_eq_mul]
    _ ≤ 2*(2*e*K) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by dsimp [K]; field_simp; ring

end GoldbachStrip
